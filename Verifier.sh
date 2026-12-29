#!/usr/bin/env bash
# THEORIE_VERIFIER_LAKE_V1
set -euo pipefail
ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
cd "$ROOT"
TEMP="$ROOT/temp"
mkdir -p "$TEMP"
mode="${1:-}"
case "$mode" in ''|--full|--clean|--check|--audit) ;; *) echo 'Usage: Verifier.sh [--full|--clean|--check|--audit]'; exit 2;; esac
if [[ $# -gt 1 ]]; then exit 2; fi
# Only delete our own build directory. Never clean shared packages.
if [[ "$mode" == --clean || "$mode" == --full ]]; then
  if [[ -L .lake || -L .lake/build ]]; then echo 'Lien inattendu dans le cache ; arret.'; exit 1; fi
  rm -rf -- .lake/build
  echo 'Cache local supprime ; dependances partagees conservees.'
  [[ "$mode" != --clean ]] || exit 0
fi
# Validate the locked shared checkout before asking Lake to do anything.
python3 - <<'PY'
from pathlib import Path
import json,subprocess
root=Path.cwd(); manifest=json.loads((root/'lake-manifest.json').read_text())
assert (root/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.1'
assert manifest['packagesDir']=='.lake/packages'
for pkg in manifest['packages']:
    path=root/'.lake/packages'/pkg['name']
    assert path.is_dir(), f'Dependance manquante : {path}'
    head=subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
    assert head==pkg['rev'], f'Dependance modifiee : {path} ; arret avant Lake'
assert next(x['rev'] for x in manifest['packages'] if x['name']=='mathlib')=='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
assert (root/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean').is_file(), 'Cache Mathlib absent'
PY
lean --version
if [[ "$mode" == --check ]]; then
  lake --keep-toolchain --no-ansi --no-build build
  echo 'CACHE_A_JOUR=OUI'
  exit 0
fi
LOG=$(mktemp "$TEMP/lake-build.XXXXXXXX")
AUDIT=$(mktemp "$TEMP/AuditXXXXXXXX.lean")
AUDLOG=$(mktemp "$TEMP/lake-audit.XXXXXXXX")
trap 'rm -f -- "$LOG" "$AUDIT" "$AUDLOG"' EXIT
start=$SECONDS
if lake --keep-toolchain --no-ansi build >"$LOG" 2>&1; then
  # Lake can replay old info messages; omit the verbose axioms here.
  grep -Ei '(^.*warning:|^.*error:|Build completed|Built (Fondations|Graphes|Cartes|Matroides|Reseaux|Pavages|Interfaces|Constructions|Exemples|Certification))' "$LOG" || true
  echo "LAKE_BUILD=OK ($((SECONDS-start))s)"
else
  tail -n 100 "$LOG"
  echo 'LAKE_BUILD=ECHEC'
  exit 1
fi
if [[ "$mode" == --audit ]]; then
  python3 - "$AUDIT" <<'PY'
from pathlib import Path
import sys,re
sys.path.insert(0,'Outils')
import theorie
files=theorie.sources()
names=theorie.selected(files)
Path(sys.argv[1]).write_text(''.join('import '+m+'\n' for m in theorie.module_order(files))+'\n'+''.join('#print axioms '+n+'\n' for n in sorted(names)),encoding='utf-8')
PY
  if ! lake --keep-toolchain env lean "$AUDIT" >"$AUDLOG" 2>&1; then cat "$AUDLOG"; exit 1; fi
  python3 - "$AUDIT" "$AUDLOG" <<'PY'
from pathlib import Path
import re,sys
expected=set(re.findall(r'^#print axioms (.+)$',Path(sys.argv[1]).read_text(),re.M))
log=Path(sys.argv[2]).read_text()
a={n:{x.strip() for x in ax.split(',') if x.strip()} for n,ax in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.M)}
a.update({n:set() for n in re.findall(r"^'([^']+)' does not depend on any axioms",log,re.M)})
allowed={'propext','Classical.choice','Quot.sound'}
bad={n:a.get(n) for n in expected if n not in a or not a[n]<=allowed}
if bad: print('AUDIT_ECHEC',bad); sys.exit(1)
print(f'AUDIT=OK : {len(expected)} declarations, axiomes usuels uniquement.')
PY
fi
