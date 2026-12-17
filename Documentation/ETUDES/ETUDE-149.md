# Étude 149 — IX.E.4 : interprétation générale de m et exemples

## Preuve et portée
Soit un pavage primitif de dimensions naturelles w,h, doté d'une présentation compatible connexe au sol. En 146–147, τ=mw et F=mh pour le même entier m>0 ; en 148b, le groupe critique K a cardinal τ et la classe polaire p a ordre w. Le théorème cardinal-indice donne w[K:<p>]=mw. Comme w>0, m est exactement l'indice ; toutes les formules de 146 sont transportées. Il n'est pas nécessaire que le réseau soit celui des niveaux : le résultat s'applique aux composantes et aux présentations explicites. Le quotient par le sous-groupe cyclique engendré par p a cardinal m. La génération polaire est équivalente à m=1, par AddSubgroup.index_eq_one (API [Index](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Index.html), à confirmer sur version verrouillée). Si m>1, seul p n'est pas générateur ; la non-cyclicité du groupe lui-même n'en résulte pas.

## Exemples exacts
Les données et les preuves de courant/divergence/connexité sont celles des lots VIII. Les potentiels entiers, les courants de pièces et la primitivité établissent l'ordre exact par 148b ; les mineurs déjà certifiés donnent les cardinaux. La transposition préserve les côtés et la primitivité.

| Pavage | Ordres polaires horiz./vert. | Cardinaux critiques horiz./vert. | Index m (les deux) | Facteur k (les deux) |
|---|---:|---:|---:|---:|
| 32×33 | 32 / 33 | 64 / 66 | 2 | 2 |
| 112×112 | 112 / 112 | 37632 / 37632 | 336 | 37632 |
| 130×79 | 130 / 79 | 130 / 79 | 1 | 1 |

Pour le carré, le facteur k est 112 fois l'index. Pour le rectangle large, les deux groupes sont engendrés par leur classe polaire. Ces conclusions concernent les réseaux explicites originaux, non les complétions. Les indices ne déterminent pas seuls les invariants de Smith ni les isomorphismes entre groupes. Aucun résultat de classification anticipé.

## Livraison candidate
5 modules et 29 noms, 230 modules et 2638 noms au total. Branches générale et exemples ; compilation ciblée séquentielle, puis contrôle consolidé. Pas de Lean local, versions inchangées.

## Validation 149
149 : compilation ciblée et globale (3087 jobs), audit des 2638 noms, aucun avertissement, anomalie ou divergence ; 230 modules, 4105 constantes distinctes, 4128 occurrences, 480 imports, 25 redondances, 15 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-t03iquk6, sources a416062a214f3dfc959ecec8605683581717acf2bd1d722977c16117ca991c0e.
