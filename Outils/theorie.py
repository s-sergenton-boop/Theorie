#!/usr/bin/env python3
"""Theorie 134. Inventaire et comparaison sur demande."""
import sys,os,subprocess as sp,hashlib,json,re,time,tempfile,collections,shutil
from pathlib import Path as P
ROOT=P(__file__).resolve().parents[1]
os.chdir(ROOT)
os.environ.update(LEAN_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0')
dirs=['Fondations', 'Graphes', 'Cartes', 'Matroides', 'Reseaux', 'Pavages', 'Interfaces', 'Constructions', 'Exemples', 'Certification']
technical=list(map(P,['lakefile.toml','lake-manifest.json','lean-toolchain','Verifier.sh','.gitignore']))
allowed={'propext','Classical.choice','Quot.sound'}
latest=P('temp/dernier-controle.json')
def require(test,msg):
    if not test: raise ValueError(msg)
def dump(f,x): f.write_text(json.dumps(x,ensure_ascii=False,indent=1,sort_keys=True)+'\n')
def load(f): return json.loads(P(f).read_text())
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def group(files):
    return hashlib.sha256(''.join(sha(p)+'  '+str(p)+'\n' for p in sorted(files)).encode()).hexdigest()
def layout(): return load('Outils/Architecture161.json')
def module_order(mods):
    inv={v:k for k,v in layout()['old_to_new'].items()}
    return sorted(mods,key=lambda m:inv.get(m,m))
def private_pairs():
    return [(v,k) for k,v in layout()['old_to_new'].items() if k!=v]
def sources():
    return {'.'.join(p.with_suffix('').parts):p for d in dirs for p in sorted(P(d).rglob('*.lean'))}
def state():
    return dict(sources=group(sources().values()),technique=group(technical),
        outils=group([P('Outils/theorie.py'),P('Outils/Inspection.lean.in'),P('Outils/Architecture161.json'),P('Outils/Migration161.py')]),
        documents=group(p for d in ['.',*dirs,'Outils','Documentation'] for p in (P(d).rglob('*.md') if d!='.' else P(d).glob('*.md'))))
def locked():
    require(group(technical)=='75222506b438e4d0ce155050694652669e6466e610829d30b81b50131d815f11','configuration ou Verifier.sh différent du verrou 161')
    libs={}
    base=P('.lake/packages')
    for pkg in load('lake-manifest.json')['packages']:
        d=base/pkg['name']
        def git(*args):return sp.check_output(['git','-C',str(d),*args],text=True).strip()
        require(git('rev-parse','HEAD')==pkg['rev'] and not git('status','--porcelain'),str(d)+' différent ou modifié')
        libs[pkg['name']]=[pkg['rev'],str(d.resolve())]
    require((base/'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file(),'Cache Mathlib absent')
    v=sp.check_output(['lean','--version'],text=True).strip()
    require('version 4.37.1,' in v and '6be762c4573d467cf3159beda61a8e74cc269a36' in v,v)
    return dict(packages=libs,lean=v,lake=sp.check_output(['lake','--version'],text=True).strip())
def selected(files):
    names={'Theorie.Pavages.'+x for x in ['Square.area_pos','Square.interior_subset_carrier','Tiling.tile_subset','Tiling.side_ne','Tiling.order_pos']}
    inverse={v:k for k,v in layout()['old_to_new'].items()}
    for m,p in files.items():
        src=p.read_text()
        prefixes=set(re.findall(r'^namespace (Theorie\.\w+)(?:\s|$)',src,re.M))
        prefix='Theorie.'+inverse[m].split('.')[0] if m in inverse else (next(iter(prefixes)) if len(prefixes)==1 else None)
        for n in re.findall(r'^#print axioms\s+([^\s]+)\s*$',p.read_text(),re.M):
            if n.startswith("_root_."):
                qualified=n[len("_root_."):]
                require("." in qualified and all(qualified.split(".")), "Qualification absolue invalide : "+m+" "+n)
                names.add(qualified)
                continue
            require(n.startswith('Theorie.') or prefix is not None,'Namespace audit ambigu : '+m+' '+n)
            names.add(n if n.startswith('Theorie.') else prefix+'.'+n)
    return names
def graph(files):
    g={}
    for m,p in files.items():
        lines=[l for l in p.read_text().splitlines() if re.match(r'^\s*(?:(?:public|meta)\s+)*import\b',l)]
        require(lines and all(re.fullmatch(r'import [\w.]+\s*',l) for l in lines),'Import à examiner '+m)
        g[m]={l.split()[1] for l in lines}
        require(all(y in files or y.split('.')[0]=='Mathlib' for y in g[m]),'Module absent '+m)
    reach={}
    def walk(m,seen):
        require(m not in seen,'Cycle '+m)
        if m not in reach:
            reach[m]=set(g.get(m,()))
            for n in g.get(m,()): reach[m].update(walk(n,seen|{m}))
        return reach[m]
    for m in g:walk(m,set())
    out={}
    rules=layout()
    legacy={v:k for k,v in rules['old_to_new'].items()}
    for m in g:
        via={n:sorted(x for x in g[m]-{n} if n in reach[x]) for n in g[m]}
        out[m]=dict(direct=sorted(g[m]),closure=sorted(reach[m]),dependents=sorted(y for y in g if m in reach[y]),
            redundant={k:v for k,v in via.items() if v},globalMathlib='Mathlib' in reach[m])
        if m in legacy and not legacy[m].startswith('Pavages.'):
            require(not any(legacy.get(x,x).startswith('Pavages.') for x in reach[m]),'Retour vers la famille historique Pavages '+m)
        if not m.startswith('Exemples.'):
            for key,edges in [('example_direct',g[m]),('example_closure',reach[m])]:
                require({x for x in edges if x.startswith('Exemples.')} <= set(rules[key].get(m,[])), 'Nouvelle dépendance vers Exemples : '+m+' '+key)
    return out
def run(folder,label,args,env=None):
    f=folder/(label+'.log')
    t=time.monotonic()
    print('Début',label,flush=True)
    with f.open('w') as stream:
        proc=sp.Popen(args,stdout=stream,stderr=sp.STDOUT,env=env)
        _,status,usage=os.wait4(proc.pid,0)
        proc.returncode=os.waitstatus_to_exitcode(status)
    rec=dict(seconds=round(time.monotonic()-t,2),rssKiB=usage.ru_maxrss,code=proc.returncode,bytes=f.stat().st_size)
    print(label,rec,flush=True)
    with (folder/'mesures.jsonl').open('a') as h:h.write(json.dumps({label:rec})+'\n')
    if proc.returncode:
        lines=[l[:300] for l in f.read_text(errors='replace').splitlines() if not l.startswith('T134 ')]
        errors=[l for l in lines if 'error' in l.lower() or 'failed' in l.lower()]
        print(*((errors[:15]+lines[-5:]) if len(lines)>30 else lines),sep='\n')
        raise ValueError(str(f))
    return f
def inspect_file(dest,mods,names):
    order=module_order(mods)
    pairs='['+', '.join('('+json.dumps('_private.'+a)+', '+json.dumps('_private.'+b)+')' for a,b in private_pairs())+']'
    body=P('Outils/Inspection.lean.in').read_text().replace('@@MODULES@@',json.dumps(order)).replace('@@PRIVATE_MAP@@',pairs)
    dest.write_text('import Lean\n'+''.join('import '+m+'\n' for m in order)+body+
        ''.join('#print axioms '+n+'\n' for n in sorted(names)))
def parse(lines,mods):
    counts={}; rows={}; end=None; occurrences={}
    for line in lines:
        if not line.startswith('T134 '):continue
        require(end is None,'Données après fin')
        x=json.loads(line[5:])
        if 'end' in x:end=x;continue
        m=x['module']
        require(m in mods,'Module inconnu '+m)
        if 'count' in x:
            require(m not in counts and type(x['count']) is int and x['count']>0,'Module double ou vide '+m)
            counts[m]=x['count'];continue
        n=x['name']
        require(n and (m,n) not in occurrences and m in counts and x['signature'] and x['kind'] and x['typeHash'],'Entrée invalide '+n)
        for k in ('typeHash','normalTypeHash','bodyHash','normalBodyHash'):
            require(k in x and ((k in ('bodyHash','normalBodyHash') and not x['body'] and x[k] is None) or (isinstance(x[k],str) and x[k].isdigit())), 'Empreinte invalide '+k+' '+n)
        for k in ('axioms','typeDeps','bodyDeps','extra'):
            require(isinstance(x[k],list) and all(type(a) is str and a for a in x[k]),k)
        for k in ('private','located','instance','structure','body','sameType','sameBody'):require(type(x[k]) is bool,k)
        require('doc' in x and (x['doc'] is None or isinstance(x['doc'],str)),'Documentation absente')
        x.update(namespace=n.rpartition('.')[0],file=m.replace('.','/')+'.lean')
        x['generated']='certain' if x['kind'] in ['constructor','recursor'] else ('possible' if not x['located'] or '._' in n else 'indéterminé')
        require(isinstance(x['owner'],str) and x['chosenKind'],'Métadonnées de provenance absentes')
        occurrences[m,n]=x
    require(set(counts)==set(mods) and counts==dict(collections.Counter(x['module'] for x in occurrences.values())),'Modules ou effectifs incomplets')
    require(occurrences and end and end['end']==len(occurrences) and end['loaded']>=len(mods) and 0<=end['axiomsMs']<=end['elapsedMs'],'Fin ou compteurs invalides')
    byname=collections.defaultdict(list)
    for x in occurrences.values():byname[x['name']].append(x)
    for n,items in byname.items():
        owner=items[0]['owner']
        require(all(v['owner']==owner and v['chosenKind']==items[0]['chosenKind'] and set(v['axioms'])==set(items[0]['axioms']) for v in items),'Résolution instable '+n)
        chosen=next((v for v in items if v['module']==owner),None)
        require(chosen is not None or owner not in mods,'Occurrence du module retenu absente '+n+' '+owner)
        x=dict(chosen or items[0])
        x['occurrences']=sorted(v['module'] for v in items)
        x['variants']=items if len(items)>1 or not chosen or not x['sameBody'] or not x['sameType'] else []
        if x['variants']:x['generated']='possible'
        rows[n]=x
    end.update(distinct=len(rows),multiple=sum(len(x['occurrences'])>1 for x in rows.values()),
               external=sum(x['owner'] not in mods for x in rows.values()),
               differentBodies=sum(not x['sameBody'] for x in occurrences.values()))
    return rows,end
def issues(rows):
    bad={}
    for n,x in rows.items():
        for v in x['variants'] or [x]:
            ax=set(v['axioms'])|set(v['extra'])
            if (ax-allowed or v['kind']=='axiom' or v['chosenKind']!=v['kind'] or not v['owner']
                or not v['sameType'] or (v['kind'] in ('def','abbrev','theorem','opaque') and not v['body'])):
                bad[n]=sorted(set(bad.get(n,[]))|ax)
    return bad
def provenance(folder,rows):
    data={n:dict(owner=x['owner'],modules=x['occurrences'],types=[v['sameType'] for v in x['variants']],
                bodies=[v['sameBody'] for v in x['variants']]) for n,x in rows.items() if x['variants']}
    dump(folder/'origines.json',data)
    key='Theorie.Pavages.Square.area.eq_1'
    if key in rows:print(key,'Lean',rows[key]['owner'],'tables',rows[key]['occurrences'][:12])
    print('Origines à signaler',len(data),list(data)[:4])
def oldcheck(log,names,rows):
    found={}
    for n,a in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log,re.M):
        require(n not in found,'Doublon historique '+n)
        found[n]={s.strip() for s in a.split(',') if s.strip()}
    require(names and set(found)==names,'Différence de sélection '+str(sorted(set(found)^names)[:12]))
    return sorted(n for n in names if n not in rows or found[n]!=set(rows[n]['axioms']) or found[n]-allowed)
def malformed(lines,mods):
    data=[l for l in lines if l.startswith('T134 ')]
    for case in ([],data[:-1],data[1:],data[:2]+data[1:],data[:-2]+data[-1:],data+[data[-1]]):
        try:parse(case,mods)
        except (ValueError,KeyError):continue
        raise ValueError('Sortie invalide acceptée')
def tests(folder):
    with tempfile.TemporaryDirectory(dir=folder) as tmp:
        d=P(tmp).resolve()
        src=d/'Witness134.lean'
        src.write_text("""import Lean
namespace Test134
theorem clean : True := True.intro
noncomputable def pick : Nat := Classical.choice (show Nonempty Nat from ⟨0⟩)
axiom isolated : False
axiom bad : False
private theorem hidden : False := bad
theorem indirect : False := hidden
theorem gap : False := by sorry
end Test134
""")
        run(folder,'temoin',['lean','-j1','--root='+str(d),'-o',str(src.with_suffix('.olean')),str(src)])
        probe=d/'Test.lean'
        inspect_file(probe,['Witness134'],['Test134.pick'])
        f=run(folder,'test-inspection',['lean','-j1',str(probe)],dict(os.environ,LEAN_PATH=str(d)))
        lines=f.read_text().split('\n')
        print('Témoin, lignes JSON',sum(l.startswith('T134 ') for l in lines))
        print(*[l[:180] for l in lines if l and not l.startswith('T134 ')][:4],sep='\n')
        rows,_=parse(lines,{'Witness134'})
        bad=issues(rows)
        require('Test134.clean' in rows and 'Test134.clean' not in bad and not rows['Test134.clean']['axioms']
            and 'Test134.isolated' in bad and 'Test134.bad' in bad.get('Test134.indirect',[])
            and 'sorryAx' in bad.get('Test134.gap',[]) and any(x['private'] and 'Test134.bad' in bad.get(n,[]) for n,x in rows.items()),'Témoins invalides '+str(bad)[:500])
        require(not oldcheck(f.read_text(),{'Test134.pick'},rows) and set(rows['Test134.pick']['axioms'])=={'Classical.choice'},'Affichage des univers ou contrôle de choice')
        malformed(lines,{'Witness134'})
        duplicate_test(lines)
        print('TESTS=OK sain, isolé, privé, transitif, sorryAx, choice, variantes, 6 sorties invalides')
def duplicate_test(lines):
    data=[json.loads(l[5:]) for l in lines if l.startswith('T134 ')]
    a=next(x for x in data if x.get('name')=='Test134.clean')
    b=dict(a,module='Second',sameBody=False,extra=['Test134.bad'])
    def trial():
        events=data[:-1]+[dict(module='Second',count=1),b,dict(data[-1],end=data[-1]['end']+1)]
        return parse(['T134 '+json.dumps(v) for v in events],{'Witness134','Second'})[0]
    require('Test134.bad' in issues(trial()).get('Test134.clean',[]),'Variante non contrôlée')
    b.update(sameBody=True,extra=[])
    require('Test134.clean' not in issues(trial()),'Double occurrence compatible rejetée')
def reports(folder,rows,names):
    seen=set(names); todo=list(names)
    while todo:
        x=rows[todo.pop()]
        if x['owner']!=x['module'] or not x['sameBody']:continue
        for n in x['typeDeps']+x['bodyDeps']:
            if n in rows and n not in seen:seen.add(n);todo.append(n)
    groups=collections.Counter()
    with (folder/'inventaire.jsonl').open('w') as f,(folder/'index.tsv').open('w') as idx:
        idx.write('nom\tmodule\tnature\tancien\n')
        for n,x in sorted(rows.items()):
            x['ancien']='direct' if n in names else ('référence transitive' if n in seen else 'non retrouvé')
            x['nature']='structure' if x['structure'] else ('instance' if x['instance'] else x['kind'])
            x['candidate']=x['owner']==x['module'] and x['located'] and not x['private'] and x['generated']!='certain' and '._' not in n
            for k in ['ensemble',x['nature'],'privé' if x['private'] else 'public','génération '+x['generated']]+(['candidats publics localisés'] if x['candidate'] else []):
                groups[k,x['ancien']]+=1
            if x['candidate'] or n in names:idx.write('\t'.join([n,x['module'],x['nature'],x['ancien']])+'\n')
            f.write(json.dumps(x,ensure_ascii=False)+'\n')
    cov={k:{a:groups[k,a] for a in ('direct','référence transitive','non retrouvé')} for k in sorted({k for k,a in groups})}
    dump(folder/'couverture.json',cov)
    for k in ('ensemble','privé','candidats publics localisés','theorem'): print(k,cov.get(k,{}))
    print('Inventaire octets',(folder/'inventaire.jsonl').stat().st_size)
def validate(guard=None):
    require(guard is not None or not P('temp/migration161-pending.json').exists(),'Migration 161 en attente : reprendre le contrôle comparatif dédié')
    P('temp').mkdir(exist_ok=True)
    folder=P(tempfile.mkdtemp(prefix='controle134-',dir='temp'))
    print('DOSSIER',folder,flush=True)
    initial=state(); env=locked()
    files=sources(); names=selected(files)
    require(files and names,'Aucune donnée')
    g=graph(files);dump(folder/'imports.json',g)
    print('Modules',len(g),'imports',sum(len(x['direct']) for x in g.values()),'redondances',sum(len(x['redundant']) for x in g.values()))
    dump(folder/'depart.json',dict(initial,**env))
    tests(folder)
    old=run(folder,'historique',['bash','Verifier.sh','--audit']).read_text()
    require('LAKE_BUILD=OK' in old and re.findall(r'^AUDIT=OK : (\d+) declarations, axiomes usuels uniquement\.$',old,re.M)==[str(len(names))],'Audit historique incohérent')
    warnings=[l for l in old.splitlines() if 'warning:' in l]
    print(*[l for l in old.splitlines() if l.startswith(('LAKE_BUILD','AUDIT=','Build completed'))],sep='\n')
    print('Historique',len(names),'avertissements à examiner',len(warnings),*warnings[:5],sep=' ')
    require(initial==state(),'Dérive après build')
    src=folder/'Controle.lean'
    inspect_file(src,files,names)
    f=run(folder,'inspection',['lake','--keep-toolchain','env','lean','-j1',str(src)])
    log=f.read_text()
    print('Messages inspection',*[l[:180] for l in log.splitlines() if not l.startswith(('T134 ',"'")) and ('warning:' in l or 'error' in l)][:8])
    rows,summary=parse(log.split('\n'),files)
    print('Inspection',summary,dict(collections.Counter(x['kind'] for x in rows.values())))
    provenance(folder,rows)
    bad=issues(rows)
    dump(folder/'anomalies.json', {n:rows[n] for n in bad})
    if bad:print('Détails',[(n,rows[n]['sameType'],rows[n]['owner'],rows[n]['chosenKind'],rows[n]['kind'],bad[n]) for n in list(bad)[:5]])
    diff=oldcheck(log,names,rows)
    dump(folder/'ecarts.json',dict(anomalies=bad,divergences=diff))
    print('Anomalies',len(bad),[(n,rows[n]['kind'],rows[n]['body'],bad[n]) for n in list(bad)[:8]],'Divergences',len(diff),diff[:6])
    require(not bad and not diff,'Voir ecarts.json')
    reports(folder,rows,names)
    require(not warnings and not any('warning:' in l for l in log.splitlines() if not l.startswith('T134 ')),'Avertissements à examiner avant promotion')
    require(env==locked() and initial==state(),'État modifié en cours de contrôle')
    if guard is not None:guard(folder,rows,initial,env)
    report=dict(initial,**env,folder=str(folder),modules=len(files),historique=len(names),inspection=summary,
        dateUTC=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),
        hashes={p.name:sha(p) for p in folder.iterdir() if p.is_file()})
    dump(folder/'rapport.json',report)
    tmp=folder/'pointeur.tmp';dump(tmp,dict(path=str(folder/'rapport.json'),sha256=sha(folder/'rapport.json')))
    tmp.replace(latest)
    print('CONTROLE_134b=OK',folder,'constantes',len(rows),'sélection historique',len(names))
    return folder
def inventory(folder):
    p=P(folder)/'inventaire.jsonl'
    require(sha(p)==load(p.parent/'rapport.json')['hashes'][p.name],'Inventaire modifié')
    with p.open() as stream:return {x['name']:x for x in map(json.loads,stream)}
def main(args):
    if args==['controle']:validate();return
    if args and args[0]=='imports':
        g=graph(sources())
        for m,x in g.items():
            if len(args)==1 or args[1] in m:print(m,x if len(args)>1 else len(x['dependents']),flush=True)
        return
    if len(args)==3 and args[0]=='diff':
        a,b=map(inventory,args[1:])
        plus=b.keys()-a.keys();minus=a.keys()-b.keys()
        for n in sorted(plus):print('+',n)
        for n in sorted(minus):
            print('-',n,'rapprochements possibles',[k for k in plus if a[n]['typeHash']==b[k]['typeHash']][:6])
        for n in sorted(a.keys()&b.keys()):
            for k in ['module','signature','typeHash','bodyHash','kind','axioms']:
                if a[n].get(k)!=b[n].get(k):print(k,n,a[n].get(k),'=>',b[n].get(k))
        return
    require(args==['etat'] or len(args)==2 and args[0]=='chercher','Usage : controle | etat | chercher MOT | imports [MODULE] | diff DOSSIER1 DOSSIER2')
    require(latest.is_file(),'Aucun contrôle consolidé enregistré')
    pointer=load(latest);p=P(pointer['path']);require(sha(p)==pointer['sha256'],'Rapport modifié')
    r=load(p)
    keys=[k for k,v in state().items() if r[k]!=v]
    print('Dernier succès',r['dateUTC'],r['folder'],'écarts locaux',keys)
    if args==['etat']:
        require(all(r[k]==v for k,v in locked().items()),'Dépendances ou versions différentes')
        require(all(sha(p.parent/k)==v for k,v in r['hashes'].items()),'Pièces du rapport modifiées')
        print('Comparaison des empreintes terminée, sans relancer Lean sur les sources')
    else:
        for n,x in inventory(r['folder']).items():
            if args[1].casefold() in (n+' '+' '.join(x['occurrences'])+' '+x['namespace']).casefold():
                print(n,x['module'],x['nature'],x['signature'],x['doc'] or '',sep='\n')
if __name__=='__main__':
    try:main(sys.argv[1:])
    except Exception as e:print('ECHEC',type(e).__name__,e);sys.exit(1)
