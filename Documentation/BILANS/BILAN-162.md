# Bilan 162 — Réorganisation architecturale des sources Lean

## Statut et périmètre
Migration 161 approuvée, sauvegarde intégrale préalable confirmée, installation et contrôle consolidé réussis. Clôture documentaire 162 sans compilation. Aucun résultat scientifique nouveau ; IX.G reste clôturée, IX.H reste approuvée. Le candidat 160 n’a pas été installé. Voir [plan](../ARCHITECTURE-161.md) et [navigation](../../LISTING.md).

| Domaine | Modules |
| --- | ---: |
| Fondations | 12 |
| Graphes | 27 |
| Reseaux | 65 |
| Pavages | 37 |
| Interfaces | 50 |
| Constructions | 19 |
| Exemples | 44 |
| Certification | 14 |
| Total | 268 |

184 déplacements, 84 modules maintenus, 294 lignes d’import réécrites ; feuilles de fichiers et namespaces inchangés. Reseaux/GroupesCritiques : 18 modules. Exemples : Rectangle32x33 (13), Carre112x112 (13), Rectangle130x79 (11), 7 autres. Table exhaustive Outils/Architecture161.json. Les appartenances secondaires et ambiguïtés sont détaillées dans le plan.

## Contrôle comparatif
Ancienne référence : temp/controle134-3hw88hto (158a), puis documents 159. Inspection enrichie de référence : temp/migration161-rxgplalv (cache vérifié, 26,91 s d’inspection). Après installation, reconstruction intégrale du seul cache local ; dépendances et versions conservées. Rapport promu : temp/controle134-y8vg115v. Build : 3130 jobs, 569 s ; étape historique 572,88 s, inspection 18,96 s.

| Indicateur | Avant | Après |
| --- | ---: | ---: |
| Modules | 268 | 268 |
| Imports directs | 569 | 569 |
| Redondances | 25 | 25 |
| Sélection historique | 2792 | 2792 |
| Constantes distinctes | 4487 | 4487 |
| Occurrences | 4512 | 4512 |
| Origines multiples | 16 | 16 |
| Origines externes | 1 | 1 |
| Occurrences à corps différent de la constante résolue (dans un même environnement) | 1 | 1 |
| Avertissements à examiner | 0 | 0 |
| Anomalies / divergences | 0 | 0 |

Tests historiques réussis, axiomes usuels uniquement. Graphe des imports (directs, fermetures, dépendances inverses et redondances) égal modulo renommage. Comparaison individuelle des occurrences : zéro écart après normalisation des noms privés produits par Lean ; mêmes signatures, natures, propriétaires transportés, ensembles d’axiomes et de dépendances, empreintes structurales des types et corps normalisées. Les deux particularités déjà signalées (widePair.eq_def et Submodule.quotEquivOfEq.congr_simp) sont maintenues ; il ne s’agit pas de nouvelles anomalies. L’inspection compare des empreintes structurelles de Lean, non des preuves cryptographiques d’identité ; de plus les textes sources sont identiques hors cibles d’imports.

### Six différences brutes
Les six occurrences suivantes figurent dans le rapport comparatif promu. La colonne « empreintes » indique ce qui varie avant normalisation ; les empreintes normalisées concordent avec celles de référence pour chacune.

| Occurrence (nom historique) | Module ancien → nouveau | Empreintes brutes |
| --- | --- | --- |
| `Theorie.Pavages.Tiling.normalized_levels_rational` | `Pavages.Rational` → `Interfaces.Rational` | corps |
| `Theorie.Pavages.widePair.eq_def` | `Pavages.WideExample2` → `Exemples.Rectangle130x79.WideExample2` | corps |
| `Theorie.Pavages.widePair.eq_def` | `Pavages.WideExample4` → `Exemples.WideExample4` | corps |
| `Theorie.Reseaux.Network.transpose_incidence_mulVec` | `Reseaux.Incidence` → `Graphes.Incidence` | corps |
| `Theorie.Reseaux.finIntDet.eq_def` | `Reseaux.IntegerCertificates` → `Certification.IntegerCertificates` | corps |
| `Theorie.Reseaux.PermutationOrbits.forward.eq_def` | `Reseaux.OrbitCertificates` → `Certification.OrbitCertificates` | corps |

## Dépendances et limites
Aucune nouvelle dépendance du fait de la migration. Les deux imports directs de l’exemple 32×33 par Pavages.Existence et Pavages.OrderSpectrum et les 20 modules à dépendance transitive historique sont conservés. Une règle de contrôle des nouvelles dépendances vers Exemples accompagne désormais le contrôle de l’ancien périmètre. Certaines familles scientifiques demeurent liées entre elles ; aucune exigence d’indépendance artificielle des dossiers. Les références aux chemins dans les bilans et archives historiques ne sont pas réécrites.

Les contrôles n’établissent pas l’adéquation mathématique de la bibliothèque, ni une classification optimale, ni l’identité cryptographique des expressions Lean. Ils établissent la conservation textuelle des développements et l’accord des données formelles inspectées sous le renommage approuvé. Les rapports, logs et sauvegarde ciblée restent disponibles. Aucun changement de Mathlib ou de Lean. La documentation seule est actualisée en 162.

## Suite
Reprendre IX.H.1 en adaptant le candidat 160, sans reprendre ses anciens chemins ni ses anciennes empreintes ; utiliser Graphes pour les développements de rang et d’indépendance. T15 et T16 restent les objectifs de long terme.
