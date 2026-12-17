# Étude 165 — Suppression et contraction, rang et arbres (IX.H.2)

## Cadre
IX.H.1 validée en 164a. Continuation de la théorie du rang graphique à partir des résultats d’incidence et de chemins, de la lecture préparatoire B25 déjà rapportée, et du plan IX.H approuvé. Pas de nouvelle revendication de lecture intégrale. Conserver les indices parallèles et les sommets isolés.

## Démonstrations préparatoires
1. La suppression d’un indice conserve tous les sommets. Pour e∈S, l’insertion inverse dans S−e est neutre si et seulement si les extrémités sont déjà reliées ; sinon l’incrément est de un. Sur l’ensemble vide, seuls les sommets égaux sont reliés. Donc r({e}) vaut 0 pour une boucle et 1 sinon.
2. La contraction identifie head e à tail e ; choisir les représentants v≠head e ou v=tail e. Si e est une boucle tous les sommets sont conservés ; sinon exactement head e est retiré. Le réseau contractNetwork garde les labels pour comparer les rangs de parties, le véritable mineur contractEdge supprime ensuite e. Les chemins de S∪{e} descendent en remplaçant e par un chemin réflexif. Les chemins après contraction se relèvent entre représentants en joignant chaque extrémité à son représentant via l’arête e lorsqu’il le faut.
3. Par l’équivalence d’accessibilité, les potentiels constants par composante s’identifient linéairement : tirer en arrière par contractVertex, inverse par restriction aux représentants. L’espace de ces potentiels est le noyau de l’incidence transposée. Rang-nullité et différence du cardinal des sommets donnent r_contract(S)+r({e})=r(S∪{e}). Pour une boucle, c’est r_contract(S)=r(S) ; pour une non-boucle et e∉S, l’indépendance dans le contracté équivaut à celle de S∪{e}. Le transport du rang d’une double restriction à l’image des indices permet d’obtenir l’identité pour les véritables mineurs, sans fusionner les indices devenus parallèles.
4. Si un réseau est connexe à une racine a, ses bases de univ conservent cette connexité et leur cardinal vaut |V|−1. Réciproquement, le critère cardinal des arbres couvrants déjà démontré implique indépendance et rang plein. Les familles finies sont donc égales, et leurs cardinaux coïncident. On ne suppose pas de racine en général dans les notions de base ou de contraction.

## Limites
Ne pas confondre contractNetwork (labels conservés pour les comparaisons) et le mineur contractEdge (un indice retiré). Pas encore de définition de Tutte ni de théorème de suppression-contraction du polynôme. Les deux racines séparées et le mineur polaire feront l’objet du raccordement suivant. Les nouvelles preuves sont candidates ; la compilation locale reste nécessaire. Lot groupé conformément à 116, les branches indépendantes sont essayées ensemble et le contrôle global n’est lancé qu’après leur compilation.
## Installation 165a
Le premier installateur a été rejeté par le contrôle des empreintes : une substitution textuelle du chemin du rapport de référence avait aussi modifié la mention historique du rapport 161 dans ETAT-REFERENCE.md. Correction de la génération du script, sans changement des sources Lean ; conservation de la référence historique.

## Correction 165b
Installation 165a réussie. GraphicContraction et GraphicTreeBases compilés sans avertissement. GraphicDeletion : deux occurrences du nom absent Finset.not_mem_empty remplacées par simplification de la preuve d’appartenance à l’ensemble vide. Énoncés inchangés ; trois cibles restantes et contrôle consolidé groupés.

## Correction 165c
165b : la simplification sur la projection f.property a réduit l’hypothèse à True au lieu de produire la contradiction. On décompose explicitement le sous-type en indice ordinaire i et preuve hi : i ∈ ∅ avant simplification de hi. Les énoncés demeurent inchangés.

## Correction 165d
165c : GraphicDeletion compilé sans avertissement. GraphicContractionRank : ordre du commentaire de déclaration et de omit corrigé, sans changement de la preuve ni des hypothèses. Les trois modules compilés sont conservés ; deux cibles restantes et contrôle global.

## Validation 165d
165d : 279 modules, 2878 noms historiques, 4621 constantes distinctes, 4646 occurrences, 586 imports, 25 redondances, zéro avertissement, anomalie ou divergence. Rapport promu temp/controle134-dl_dw6xz. Les cinq modules de IX.H.2 sont validés.
