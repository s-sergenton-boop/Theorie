# Étude 164 — bases, connexité et forêts (IX.H.1)

Prolongement de l’étude 163 et de la lecture ciblée B25 déjà rapportée. Aucune nouvelle lecture intégrale revendiquée.

## Preuves préparatoires
1. Construire une extension d’un indépendant I dans I∪T par induction sur T. Si l’arête ajoutée est neutre pour la base courante B, elle est neutre pour I∪T (monotonie de la neutralité démontrée en 163b). Sinon son insertion accroît le rang de B exactement de un ; B reste indépendant, et les bornes monotone et d’insertion imposent l’égalité de rang au nouvel ensemble. En spécialisant I=∅, on obtient une base de tout ensemble fini. La maximalité caractérise les bases par extension ; aucune hypothèse de connexité ni d’existence de sommets.
2. Pour S⊆T, le noyau de l’incidence transposée de T est inclus dans celui de S. Rang-nullité identifie l’égalité de rang à l’égalité de dimension de ces noyaux, donc à leur égalité. Les potentiels constants sur les composantes séparent les composantes : si a et b sont séparés dans S, l’indicatrice de la composante de a prend deux valeurs différentes. Elle appartient au noyau de S mais non à celui de T si a et b sont reliés dans T. Réciproquement, l’égalité des relations d’accessibilité impose l’égalité des noyaux. Une arête est neutre à l’insertion si et seulement si ses extrémités sont déjà reliées ; utiliser le transport de chemins lorsqu’elle peut être remplacée par un chemin existant.
3. Un indépendant ne contient aucun e dont les extrémités restent reliées après suppression : la neutralité de la réinsertion contredirait la différence de cardinal des deux indépendants emboîtés. Inversement, prendre une base B de S. Si e∈S−B, l’égalité de rang implique que ses extrémités sont reliées dans B, donc dans S−e, contradiction avec la condition de pont. Ainsi B=S et S est indépendant. Les bases sont donc des forêts couvrantes, conservant chaque composante, y compris les sommets isolés. Les boucles et deux arêtes parallèles, de même orientation ou opposée, sont exclues par le critère de pont.

## Périmètre
18 noms, trois modules, définitions B⊆S et forêt sur Finset E. Pas de suppression de sommets isolés, ni de passage au graphe simple pour les indices d’arêtes. Aucun énoncé de dualité matroïdale, de contraction, de Tutte ou de bijection avec matroïdes Mathlib ajouté ici. La connexion à spanningTrees et aux forêts à deux racines du projet pourra accompagner les mineurs polaires. Correction du seul avertissement de 163b incluse (116/125).

## Retour 164 et correction 164a
GraphicIndependence, GraphicBases et GraphicBasisExtension compilent sans avertissement. L’équivalence rang-connexité et la neutralité d’insertion ne produisent pas d’erreur ; seule la preuve finale de l’incrément de rang échoue. Typage explicite de la non-égalité, déduction de l’inégalité stricte par monotonie, puis bornes arithmétiques. Reprendre uniquement GraphicRankConnectivity et GraphicForests, contrôle consolidé ensuite.

## Validation 164a
164a : 274 modules, 2837 noms historiques audités, 4559 constantes distinctes, 4584 occurrences, 579 imports, 25 redondances, zéro avertissement, anomalie ou divergence. Rapport promu temp/controle134-udw6wh9c. IX.H.1 validée : rang, indépendance, extension et maximalité des bases, conservation de connexité, forêts couvrantes.
