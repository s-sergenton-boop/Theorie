# Bilan 117 — Séparateurs et simplicité

117b : retour utilisateur, 4 modules compilés, build 8837 jobs (18 s), AUDIT=OK : 1196 déclarations, axiomes usuels ; 129 modules (74 Pavages, 53 Reseaux, 2 Topologie). 260 déclarations depuis 112b. 115b : 66 ; 116e : 150 ; 117b : 44. Aucune nouvelle validation par ce bilan.

## Résultat central
Sous perfection, la composition est équivalente à l’existence d’une résolution horizontale des croisements dont le réseau complété indexé a une séparation avec au moins deux arêtes dans chaque partie et au plus deux sommets communs. La direction composition vers séparation n’exige pas la perfection. Pour un pavage parfait non trivial, la simplicité équivaut à l’absence de carré de pleine hauteur et à la 3-connexité des supports simples complétés de toutes les résolutions. En l’absence de croisement, la résolution vide suffit. Voir notamment simple_iff_all_partial_no_edgeSeparation, simple_iff_no_full_height_and_all_partial_three_connected, simple_iff_empty_three_connected_of_no_crossings. Pas d’identification naïve du support simple et du réseau indexé.

## Portée
Le contre-exemple du 32×33 prolongé par un carré de côté 33 reste justifié sur papier (ETUDE-114) ; sa certification explicite n’est pas nécessaire à la caractérisation et est proposée au report. Aucune prétention de validation Lean de son isomorphisme. La suite approuvée est la planéité, les cartes et leurs liens avec la dualité ; reconstruction différée. Ne pas traiter la classification 3.5 sans accord. Les archives conservent les détails des états et corrections.
