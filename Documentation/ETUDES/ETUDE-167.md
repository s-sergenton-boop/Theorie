# Étude 167 — Dualité de Tutte et mineurs polaires (IX.H.5–6)

## Cadre
Prolongement direct de 165d et 166a, et des bijections de TreeDuality et PolarTreeDuality. Hypothèses explicites de dualité d’incidence sur indices communs. Aucune nouvelle lecture intégrale revendiquée.

## Preuves préparatoires
1. Pour deux réseaux incidence-duaux G et D, les bases de leurs ensembles complets sont les arbres couvrants, et leur complémentation les échange. Fixer S, choisir une base B de D sur S, l’étendre à une base J de D. C=E\J est une base de G. Partitionner C en P=C∩S et Q=C\S. B et P sont disjoints et dans S, donc |B|+|P|≤|S|. Q indépendant dans G et contenu dans E\S, donc |Q|≤r_G(E\S). Addition : r_D(S)+r_G(E)≤|S|+r_G(E\S). Appliquer l’inégalité symétrique à E\S ; r_D(E)+r_G(E)=|E| donne l’inégalité inverse. Pas de soustraction naturelle dans l’égalité principale.
2. En dériver que la nullité de S dans D est le corang de E\S dans G, et son corang la nullité complémentaire. Les sommes génératrices se correspondent par la bijection A↦Aᶜ, avec échange des deux variables. Après translation, l’égalité vaut dans l’anneau des polynômes bivariés ou pour toute évaluation commutative.
3. Dans la complétion polaire, l’image par some des parties originales a même rang (les colonnes d’incidence sont inchangées) et même cardinal. Les sous-ensembles de l’image sont exactement les images de sous-ensembles originaux, inverse eraseNone. Donc le polynôme de la suppression de none coïncide à toute évaluation avec celui du réseau original. Si le réseau est connexe, sa valeur (1,1) compte les arbres.
4. Si les pôles sont distincts et le réseau original connexe, none n’est ni une boucle ni un pont. La loi de suppression-contraction de Tutte à (1,1) donne la somme des deux valeurs des mineurs. Le comptage déjà établi des arbres de la complétion vaut τ+F. Par annulation additive dans un anneau, la valeur du mineur contracté vaut F. Ceff et Reff sont les rapports de ces valeurs, positives dans ℝ. Pour deux complétions incidence-duales, l’échange des arbres et forêts donne les identités croisées des évaluations.

## Périmètre
Dualité sur les réseaux satisfaisant IsIncidenceDual, pas sur tous les graphes abstraits ni sur toutes les présentations possibles. Les calculs des exemples certifiés sont différés à IX.H.7. Les preuves sont candidates ; compilation et contrôle global requis.

## Retour 167 et nettoyage 168
Les trois modules de 167 compilent. Audit des 2930 noms réussi (axiomes usuels), 4693 constantes distinctes, zéro anomalie ou divergence ; promotion refusée pour un unique conseil de linter : remplacer simpa using hh par simp at hh dans PolarTutte. Le lot 168 inclut ce retrait sans changer l’énoncé, suivi de trois modules d’exemples indépendants. Le rapport 166a reste promu jusqu’au contrôle global.

## Validation 168a
168a : 288 modules, 2981 noms historiques audités, axiomes usuels uniquement, 4750 constantes distinctes, 4775 occurrences, 608 imports et 25 redondances, build global 3150 jobs. Zéro avertissement, anomalie ou divergence. Tests témoins réussis. Rapport promu temp/controle134-07ohmir8/rapport.json.
