# Étude 168 — Valeurs et dualité de Tutte dans les trois pavages (IX.H.7)

## Cadre
Réutilisation des certificats de déterminant, d’accessibilité et de dualité des exemples 32×33, 112×112 et 130×79. Suppression du seul avertissement de 167 dans le même lot (116/125). Pas de nouvelle lecture intégrale.

## Valeurs cibles
Chaque ligne donne T(1,1) de la suppression puis de la contraction polaire. Les deux valeurs sont additionnées pour la complétion. Les rapports donnent les conductances, suivant la convention largeur/hauteur horizontale.

| Pavage | H suppression | H contraction | V suppression | V contraction | Complétion H/V | T(2,2) original | T(2,2) complété |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32×33 | 64 | 66 | 66 | 64 | 130 | 512 | 1024 |
| 112×112 | 37632 | 37632 | 37632 | 37632 | 75264 | 2097152 | 4194304 |
| 130×79 | 130 | 79 | 79 | 130 | 209 | 1024 | 2048 |

Les completions verticales certifiées utilisent le sens 0→sommet supérieur. Pour appliquer PolarTutte dans le sens effectif de cette arête, tout sommet rejoint le sommet supérieur via le sommet 0 ; la famille des arbres est indépendante de la racine et la frontière non ordonnée {0,haut}={haut,0}. Les valeurs polaires (1,1) sont établies dans tout anneau commutatif ; les valeurs (2,2) sont données dans ℤ. Les certificats de dualité existants donnent vCompleted.tutteValue univ x y = hCompleted.tutteValue univ y x, y compris pour les indéterminées du polynôme. Les rapports réels des évaluations sont comparés aux conductances déjà certifiées.

## Périmètre
Il s’agit de spécialisations exactes et d’une identité symbolique de dualité, pas d’une expansion complète des coefficients des six polynômes. On évite l’énumération de toutes les parties du carré de 21 arêtes. Les nouveaux modules n’introduisent aucune dépendance d’une théorie générale vers un exemple. Compilation et audit requis avant promotion.

## Correction 168a
PolarTutte compile désormais sans avertissement. Dans les trois modules d’exemples, norm_num sur les valeurs des mineurs simplifie univ du sous-type en attach avant l’application des résultats généraux. On isole explicitement l’étape de transport vers le cardinal par calc et n’applique norm_num qu’aux cardinaux numériques. Même séparation dans les égalités finales de conductance. Les autres preuves, énoncés et valeurs restent inchangés. Trois cibles indépendantes, puis contrôle global groupé.

## Validation 168a
168a : 288 modules, 2981 noms historiques audités, axiomes usuels uniquement, 4750 constantes distinctes, 4775 occurrences, 608 imports et 25 redondances, build global 3150 jobs. Zéro avertissement, anomalie ou divergence. Tests témoins réussis. Rapport promu temp/controle134-07ohmir8/rapport.json.
