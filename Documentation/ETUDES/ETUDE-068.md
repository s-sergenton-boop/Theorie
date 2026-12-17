# Quels ordres pour les rectangles parfaits ?

**Étude 068 · 13 décembre 2026 · Projet Theorie**  
Reprise critique après 067. Proposition à discuter. Aucun changement de définition, aucune nouvelle déclaration Lean et aucune décision d’orientation dans cette étude.

## 1. Deux problèmes d’existence

La question « quels rectangles ? » fixe W et H et fait varier le nombre n de carrés. La question « quels ordres ? » fixe n et laisse choisir W et H. La distinction change profondément les preuves. On suppose toujours W,H strictement positifs, des carrés parallèles aux axes et un nombre fini de pièces. La convention historique impose n > 1 en plus de l’injectivité des côtés.

| Question | Ce que le projet fournit | Ce qui manque |
|---|---|---|
| Dimensions prescrites, ordre libre | Nécessité de W/H rationnel pour tout pavage | Suffisance avec tailles distinctes, puis évitement de tailles |
| Ordre prescrit, dimensions libres | Témoin 32 × 33 d’ordre 9 | Borne inférieure et construction pour tout n ≥ 9 |
| Carré extérieur imposé | Témoin 112 × 112 d’ordre 21 | Exclusion des ordres inférieurs pour les carrés |
| Ordre et rapport prescrits | Finitude à ordre fixé modulo équivalence | Critère effectif et exhaustivité |
| Simplicité imposée | Définition par sous-famille rectangulaire | Résultats de structure et préservation sous équivalence |

**Recommandation.** Étudier d’abord le spectre des ordres des rectangles parfaits non triviaux. Les §§4–6 donnent une preuve mathématique complète proposée pour cet objectif. Sa partie difficile se ramène à un lemme sur les symétries de petits réseaux unitaires. Elle réutilise la bibliothèque et conduit à une conséquence de simplicité. La question des dimensions prescrites reste un objectif indépendant et prioritaire pour la suite.

## 2. Ce que garantissent les sources et les journaux

L’archive fournie passe le contrôle CRC. L’annexe inventorie les 64 fichiers Lean dans les trois bibliothèques et leurs 94 imports internes directs. Le graphe d’imports est acyclique et chaque cible interne est présente. Vérification statique des déclarations et imports, avec lecture ciblée de preuves. Je n’ai pas relu chaque ligne de preuve. Le journal temp/theorie-066b.log rapporte Lean 4.33.1, LAKE_BUILD=OK et AUDIT=OK pour 486 déclarations. La sélection recalculée suivant Verifier.sh retrouve 486 noms distincts, y compris les cinq de Pavages/Basic. Ces contrôles ne prouvent ni l’identité historique de tous les fichiers avec ceux compilés, ni une nouvelle compilation. Le cache transmis est incomplet. La révision Mathlib du manifeste est 0df444a360eaa60ab8c11dca51a86af692955474.

### Lecture critique par dépendance

- **Géométrie.** Basic définit le recouvrement par équivalence d’appartenance et la disjonction des intérieurs. Les contacts sur les bords restent possibles. Bounds borne chaque côté par les deux dimensions. Certificate justifie le passage d’un certificat d’aire et de séparation au recouvrement, en exploitant la fermeture. Les deux exemples fournissent existence et primitivité. Une liste d’aires seule ne déterminerait pas une disposition.
- **Rationalité.** Rational obtient les données horizontales par transposition après l’étude verticale. Tiling.normalized_rational divise toutes les coordonnées et longueurs par H. Les longueurs absolues peuvent être irrationnelles par homothétie. Primitive fixe le PGCD des pièces. L’unicité du facteur pour un pavage fixé ne choisit pas une orientation ni un étiquetage canoniques.
- **Réseaux.** LevelNetwork agrège par hauteur. HorizontalSides et ComponentNetwork utilisent les composantes de côtés fermés. LevelProjection somme les divergences sur les fibres. L’agrégation suffit pour une condition nécessaire reposant sur les courants. Elle perd la séparation horizontale entre segments disjoints de même hauteur. Aucun ordre cyclique autour des sommets n’entre dans Network.
- **Électricité.** Network.Adj oublie le sens et peut être réflexive si une boucle existe. La divergence compte les indices d’arêtes. Identifier ces indices à des paires non ordonnées exige deux preuves, absence de boucle et injectivité. Les lois de Kirchhoff seules n’interdisent pas deux branches de même courant. La relation courant = différence de potentiel avec conductance unité apporte la rigidité utilisée au §4.
- **Déterminants.** ForestEnumeration traite des mineurs principaux. Pour C = τ/F, chaque sommet doit atteindre un des pôles distincts. Pour R = F/τ, il faut en plus relier les pôles. Deux composantes séparées contenant chacune un pôle illustrent la différence. Les déterminants contrôlent les dimensions primitives. Une valeur globale de C n’identifie pas les courants individuels.
- **Classification.** TilingFiniteness code les primitifs indexés et utilise une surjection vers les classes. Equivalent est engendrée par homothétie, réindexation, réflexion et transposition. Les ensembles de tailles ne suffisent pas à classer les dispositions (B02 §7). Le théorème de finitude ne donne aucune procédure d’inversion du code.

Les lignes initiales des registres datant de 024 restent historiques. En particulier, le volet principal unitaire de T07 et une partie du programme des composantes sont acquis. Les mineurs non principaux, la dualité des plongements et les critères de perfection de B02 §6 conservent leurs propres obligations.

## 3. Comparaison des voies scientifiques

| Voie | Résultat visé et réemploi | Difficulté déterminante | Appréciation |
|---|---|---|---|
| Coupures et symétries | Obstacles à la perfection, borne 9. Energy, Dirichlet, LevelNetwork | Passer des indices aux arêtes simples et prouver le petit lemme combinatoire | Priorité proposée, résultat général réutilisable |
| Assemblage géométrique | Tout ordre ≥ 9, extraction de sous-pavages. Bounds, Simple, Example32x33 | Transport des familles et des bords fermés | Complément direct de la borne |
| Substitution et évitement | Tout rapport rationnel. Scaling, Reindex, Example112x112 | Produire assez de familles sans collision de tailles | Meilleur choix si l’on privilégie les dimensions fixées |
| Arithmétique des courants | Tests de perfection. Déterminants, forêts et comatrice | Relier la normalisation des courants entiers de B02 aux côtés primitifs | Important pour les critères, portée à préciser |
| Dualité et reconstruction | Théorie inverse et classification. Composantes et incidence | Faces, ordre local, pôles, courants nuls, croisements | Travail fondateur plus long |
| Recherche exhaustive | Classer l’ordre 9, puis étudier les carrés. Certificats, finitude | Preuve de complétude, symétries et élagage certifié | À séparer de la simple borne |
| Bornes quantitatives | Resserrer la borne exponentielle. Forêts et TU | Planéité pour B19 ou seconde représentation pour B20 | Gain indirect pour la perfection |

### Points où une confusion changerait le programme

**Coupure d’arêtes et séparation par sommets.** Pour un ensemble non vide S sans pôle dans un réseau connexe, sommer Kirchhoff sur S annule les termes internes. C’est Network.sum_mul_divergence avec l’indicatrice de S. À courants strictement positifs, il faut au moins une arête dans chaque sens. Deux arêtes imposeraient des courants égaux. Il en faut donc au moins trois si les courants sont distincts. Cela concerne les arêtes traversantes de B02 (5.22). Un sous-réseau attaché en deux sommets, comme en (5.21), est un objet différent. Aucune équivalence avec IsComposite n’est utilisée.

**Croisements et région extérieure.** Correction du résumé initial de cette reprise. Chez Biggs §4, r compte les régions du graphe des contours, extérieure comprise, comme le confirme v−e+r=2. Pour N pièces, r=N+1. Une grille 2 × 2 a v=9, e=12, r=5, trois coupures de chaque direction avant scission et un croisement. Après scission horizontale, (4−1)+(3−1)=5. L’exemple n’est pas parfait et illustre seulement la convention. La relation (4.5) ne se transpose pas telle quelle à deux familles de composantes fermées.

**Arithmétique.** Pour un pavage primitif, écrivons F pour le déterminant à deux racines et τ pour celui à une racine d’un même réseau. On a H ∣ F et τ/F = W/H. Donc F=dH et τ=dW pour un même entier d>0. Il s’ensuit que pgcd(τ,F)=d·pgcd(W,H). Ce calcul sur papier montre précisément pourquoi la coprimalité des dimensions primitives ne suffit pas à identifier les données entières de B02 (6.15). Il reste à comparer les conventions de réseau et de réduction. Un test global de perfection ne découle pas de ce calcul seul.

## 4. Lemme général proposé sur les réseaux

**Énoncé sur papier.** Soit G un graphe simple fini connexe, muni de deux sommets distincts a et b et d’un potentiel réel u harmonique hors de ces deux sommets. Pour toute arête xy, posons l(xy)=|u(x)−u(y)|. Si ces nombres sont non nuls et deux à deux distincts, le nombre m d’arêtes vaut 1 ou est au moins 9. Aucune hypothèse de planéité. La simplicité du graphe signifie ici absence de boucles et d’arêtes multiples.

**Preuve.** Supposons qu’il existe un contre-exemple et choisissons-en un de taille m minimale entre 2 et 8. L’harmonicité signifie que la somme des différences u(x)−u(y) sur les voisins y de x vaut zéro pour tout sommet intérieur x. Un sommet intérieur a degré au moins trois. Le degré zéro contredit la connexité, le degré un donne une chute nulle et le degré deux donne deux chutes absolues égales. Il existe un sommet intérieur car deux sommets ne portent qu’une arête au plus. On a donc m ≥ 3.

**Réduction des pôles.** Si a est une feuille, soit x son unique voisin. Si x=b, la fonction constante u(b) sur le graphe privé de a est l’unique solution harmonique avec la valeur prescrite en b. En effet, ce graphe reste connexe et toutes ses équations hors de b sont inchangées. Cela annule au moins une chute. Si x≠b, retirons a et prenons x et b pour pôles. La connexité subsiste car une feuille ne peut être interne à un chemin simple. Toutes les équations exigées subsistent, les chutes aussi. Le réseau obtenu a m−1 ≥ 2 arêtes, en contradiction avec la minimalité. Même raisonnement pour b. On n’a pas supposé que le nouveau réseau représente un pavage.

**Symétries.** Un automorphisme σ préservant la paire de pôles conserve les chutes absolues. S’il fixe les deux pôles, comparer u et u∘σ. S’il les échange, comparer u et u(a)+u(b)−u∘σ. Dans les deux cas, les sommes sur les voisins se transportent par bijection, les valeurs au bord coïncident et l’unicité de Dirichlet conclut. Par injectivité de l, σ doit fixer chaque arête comme paire non ordonnée. Il suffit donc de trouver une symétrie qui déplace une arête. L’orientation électrique n’est pas imposée à σ.

**Décompte.** Notons k le nombre de sommets intérieurs. La somme des degrés donne 3k+4 ≤ 2m ≤ 16, donc k ≤ 4. On a k ≥ 2, car un seul sommet intérieur aurait au plus deux voisins. Chaque sommet intérieur a au moins un voisin intérieur. On garde la possibilité d’une arête ab.

| k | Graphe induit par les sommets intérieurs | Symétrie interdite |
|---|---|---|
| 2 | Une arête | Chaque extrémité touche les deux pôles. Échanger ces sommets déplace une arête incidente à a. |
| 3 | Chemin de longueur deux | Les deux extrémités touchent les deux pôles. Les échanger fixe le milieu et déplace une arête du chemin. |
| 3 | Triangle | Chaque sommet touche a seul, b seul ou les deux. Si deux types coïncident, échanger ces deux sommets. Sinon échanger a et b ainsi que les deux sommets qui touchent un seul pôle. Une arête du triangle est déplacée. |
| 4 | Cycle de longueur quatre | Deux sommets touchent a et deux touchent b. Si les deux premiers sont opposés, les échanger en fixant les deux autres. S’ils sont adjacents, échanger simultanément les deux extrémités de chaque paire de même couleur. Une arête incidente à a est déplacée. |
| 4 | Triangle avec un sommet pendant | Le sommet pendant touche les deux pôles. Son voisin dans le triangle ne touche aucun pôle. Les deux autres sommets touchent chacun un pôle différent. Échanger ces deux sommets et les pôles déplace une arête du triangle. |

Pour k=3, l’absence de sommet isolé dans le graphe intérieur épuise les cas. Pour k=4, toutes les inégalités sont des égalités, donc m=8, les degrés sont 3 à l’intérieur et 2 aux pôles. Si ab existe, les deux pôles n’ont ensemble que deux arêtes vers l’intérieur. En sommant Kirchhoff sur les quatre sommets intérieurs, on obtient deux chutes absolues égales. Ce cas est exclu. Sinon il reste quatre arêtes intérieures. Leur complément dans le graphe complet sur quatre sommets consiste en deux arêtes, disjointes ou adjacentes, d’où les deux dernières lignes. Dans le cycle, chaque sommet a exactement un voisin polaire. Dans le triangle avec sommet pendant, les incidences sont imposées par les degrés. Tous les cas contredisent la distinction des chutes. ∎

**Contrôle indépendant après la preuve.** Énumération exacte des sous-ensembles de 2 à 8 paires parmi les k+2 sommets étiquetés, en exigeant les degrés minimaux 2 aux pôles et 3 ailleurs. Pour k=2,3,4, respectivement 2, 45 et 54 graphes subsistent. Pour chacun, une permutation préservant la paire des pôles et l’ensemble des arêtes déplace une arête. Le contrôle inclut même le cas ab exclu par Kirchhoff. Ce décompte porte sur des graphes étiquetés, sans calcul de potentiel. Il ne sert ni de définition ni de preuve Lean. Le raisonnement précédent est autonome.

## 5. Transfert aux pavages et simplicité

Dans le réseau des niveaux, chaque pièce donne une arête entre deux hauteurs distinctes dont la différence absolue est son côté. Deux indices ayant la même paire d’extrémités donneraient le même côté. La perfection rend donc bijective l’application des pièces vers les arêtes du graphe simple sous-jacent. Les sommes de divergence deviennent exactement les sommes sur les voisins, puisque chaque voisin intervient une fois et que le signe à la tête inverse la différence. Les chemins vers le bas assurent la connexité. Les pôles sont distincts car H>0. Le §4 s’applique avec m=n.

**Conclusion sur papier.** Pour n>1, tout pavage parfait a n≥9. Le témoin formalisé de 32 × 33 réalise l’égalité. On n’utilise ni la primitivité, ni la planéité, ni la simplicité géométrique.

**Corollaire.** Tout pavage parfait d’ordre 9 est simple. Une sous-famille témoin de IsComposite a entre 2 et 8 pièces. Translater son rectangle de (−x,−y), réindexer la sous-famille par Fin s.card et transporter le recouvrement par la translation. La disjonction des intérieurs et l’injectivité sont héritées. Cela donne un pavage interdit par la borne. L’opération 025 reste suspendue. La preuve ne tranche pas la simplicité du carré d’ordre 21.

## 6. Les ordres supérieurs et le rapport fixé

**Construction pour tous les ordres.** Partir de 32 × 33. Pour W<H, accoler à droite le carré [W,W+H] × [0,H]. Il a côté H, strictement supérieur à tous les anciens côtés, qui sont ≤ W. La réunion est le rectangle (W+H) × H et les intérieurs sont disjoints. Transposer donne H × (W+H), donc rétablit l’invariant strict. L’ordre augmente de un et le pavage obtenu est composé, l’ancien rectangle ayant au moins deux pièces. Cette construction rejoint l’observation de Bartheye et Narboni §2.2. Elle prouve avec le §5 que les ordres possibles, dimensions libres et n>1, sont exactement les entiers n≥9. Elle montre aussi que 10 est le plus petit ordre composé parfait. Ces conclusions sont à formaliser.

**Rapport fixé.** Si un rectangle possède déjà un pavage parfait, remplacer sa plus petite pièce par une copie réduite du carré parfait d’ordre 21 ajoute 20 pièces. Toutes les nouvelles tailles sont strictement inférieures à la plus petite ancienne, puisque les 21 côtés sont distincts, positifs et leur somme des carrés égale l’aire du carré remplacé. L’itération donne les ordres n+20j à dimensions fixes et donc des classes différentes. Les autres pièces restent inchangées. Cette infinité ne garantit pas la disjonction des ensembles de tailles.

**L’obstacle de T14.** B02 (9.44) fournit une suite de pavages parfaits du carré unité à ensembles de tailles deux à deux disjoints. Elle permet d’éviter toute liste finie, car chaque taille élimine au plus un terme. Réciproquement, l’évitement de toute liste finie permet une construction récursive par union des tailles déjà utilisées. Pour W/H=p/q avec p,q entiers positifs, partager le rectangle en pq carrés égaux de côté H/q, puis choisir pour chacun un terme différent et le mettre à l’échelle. Le cas p=q=1 exige aussi un pavage non trivial. Des blocs disjoints de pq termes donnent la conclusion forte (9.45). Cette voie réclame une preuve de (9.44) ou une autre construction suffisante. Une seule dissection d’ordre 21 ne fournit pas cet ingrédient par l’itération précédente.

## 7. Choix Lean soumis à discussion

1. **Conserver Network.** Établir le bilan de coupure par l’indicatrice dans Reseaux/Energy. Garder les arêtes indexées pour la divergence. Prouver séparément l’absence de boucles et l’injectivité vers Sym2 V à partir des chutes non nulles et distinctes en valeur absolue.
2. **Passer à SimpleGraph sous hypothèses.** Utiliser Network.Adj pour l’adjacence, Network.Reaches pour les chemins, une bijection vers edgeFinset pour le cardinal et une bijection locale pour les sommes. L’alternative consistant à ne manipuler que les indices conserve les parallèles, mais exige une nouvelle théorie des degrés et des permutations d’arêtes.
3. **Transporter l’unicité.** Réutiliser Network.dirichlet_unique par orientation des arêtes ou par transport de l’équation sur les voisins. Tester d’abord l’invariance sous échange des pôles. Pour la suppression d’une feuille, passer au sous-graphe induit sur les autres sommets. Network.restrictEdges conserve les sommets isolés et ne réalise pas seul cette opération.
4. **Isoler le lemme fini.** Préférer la preuve en cinq cas du §4. Variante envisageable après mesure du coût, un certificat fini vérifié par le noyau sur des sommets Fin k et deux pôles. Ne pas adopter un oracle externe ni masquer une hypothèse d’exhaustivité. Le décompte de contrôle ne fait partie d’aucune preuve.
5. **Transférer, puis construire.** Appliquer à LevelNetwork et LevelDirichlet. Les opérations d’extraction et d’adjonction ont un intérêt géométrique autonome. Distinguer le théorème de borne, son témoin, la simplicité, puis le spectre. L’existence à rapport fixé doit avoir son propre énoncé.

Énoncés cibles, en notation mathématique et sans engagement sur les noms Lean.

- Pour T : Tiling W H n, T.IsPerfect implique n=1 ou 9≤n.
- Pour chaque entier naturel n, il existe W,H et T : Tiling W H n avec 1<n et T.IsPerfect si et seulement si 9≤n.
- Pour chaque entier naturel n, il existe W,H et T : Tiling W H n parfait et composé si et seulement si 10≤n.

**Vérifications Mathlib.** Lecture des sources GitHub à la révision du manifeste, sans compilation locale. Base [Mathlib/Combinatorics/SimpleGraph](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph). Basic.lean donne mem_edgeSet. Finite.lean donne edgeFinset, mem_edgeFinset, neighborFinset, mem_neighborFinset, degree et degree_eq_one_iff_existsUnique_adj. DegreeSum.lean donne sum_degrees_eq_twice_card_edges. Maps.lean fournit map_adj_iff pour les isomorphismes. Les instances, la suppression d’une feuille et le transport exact des sommes restent à vérifier dans WSL avant de figer les interfaces.

## 8. Sources et profondeur de lecture

- **B02** Brooks, Smith, Stone et Tutte, [The Dissection of Rectangles into Squares](https://doi.org/10.1215/S0012-7094-40-00718-9), 1940. Lecture ciblée de l’introduction, des passages sur les croisements au §4, de (5.21)–(5.23) et de la conclusion sur l’ordre 9, de (6.14)–(6.22), du §7 sur les dispositions et de (9.44)–(9.45). La preuve détaillée du §4 de cette étude est une dérivation proposée ici, sans revendication de nouveauté. La construction complète du §9 historique reste à auditer.
- **B05** Tutte, [Squaring the Square](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/squaring-the-square/AFCF896FC8B53BE6FFA77BBEC9725F8F), 1950, introduction. La construction simple pour un rapport donné relève d’une autre question. Une difficulté signalée en 1950 ne renseigne pas à elle seule sur l’état actuel.
- **B08** Biggs, [Rectangulations](https://doi.org/10.1017/S0305004100044376), 1969, §4, pp. 403–404, définitions et (4.1)–(4.5). Précision sur les régions au §3 de cette étude.
- **B19 et B20** [Fomin](https://arxiv.org/abs/2103.10523) et [Perrier](https://arxiv.org/abs/2605.01944v2). Résumés revus pour situer les variantes quantitatives. Les preuves n’ont pas été revérifiées ici.
- **B21** O. Bartheye et G. A. Narboni, [Retour sur un exemple historique en Prolog III](https://doi.org/10.5802/roia.74), 2024, vol. 5, p. 95–119. Lecture ciblée du §2.2, de la figure 2.1 et de la conclusion. Les auteurs explicitent la dépendance de l’exclusion des petits ordres à la correction et à la complétude du programme. La présente preuve n’utilise pas ce programme.

## Annexe · Carte des sources de 067

P, R et T désignent Pavages, Reseaux et Topologie. Les imports externes sont omis. La colonne « Cibles » dénombre les demandes d’audit par fichier, avec les cinq ajouts de Verifier.sh. Le repère est une déclaration extraite du texte pour retrouver une partie du contenu, sans prétendre résumer le module.

| Module | Imports internes directs | Cibles | Repère |
|---|---|---:|---|
| P.Area | P.Basic | 6 | `Tiling.area_eq_sum` |
| P.Basic | — | 5 | `Tiling.order_pos` |
| P.Bounds | P.Basic | 5 | `Tiling.tiles_separated` |
| P.Certificate | P.Area | 8 | `Tiling.ofNatCertificate` |
| P.ComponentDeterminant | P.DeterminantDivisibility, P.ComponentPaths, P.ComponentKirchhoff | 6 | `Tiling.width_dvd_transpose_gcd_reducedDets` |
| P.ComponentFlux | P.ComponentKirchhoff | 5 | `incoming_eq_length` |
| P.ComponentKirchhoff | P.ComponentNetwork, P.LocalSlices | 8 | `componentNetwork_bottom` |
| P.ComponentNetwork | P.HorizontalSides, R.Basic | 17 | `eq_of_same_endpoints` |
| P.ComponentPaths | R.DirectedPaths, P.ComponentFlux | 6 | `componentNetwork_connected` |
| P.CriticalLevels | P.Slices, P.Bounds | 9 | `Tiling.top_starting_zero` |
| P.DeterminantDivisibility | P.Primitive, R.DeterminantDirichlet | 6 | `Tiling.width_dvd_transpose_levelReducedDet` |
| P.Divisibility | P.Integer, R.Divisibility | 4 | `Tiling.scale_integral_of_side_multiples` |
| P.EffectiveQuantities | R.EffectiveResistanceProperties, P.LevelDirichlet, P.ComponentPaths, P.ComponentKirchhoff, P.Transpose | 17 | `Tiling.componentEffectiveConductance_mul_transpose` |
| P.Equivalence | P.Symmetry | 30 | `exists_primitive` |
| P.Example112x112 | P.Certificate, P.Primitive | 6 | `exists_nontrivial_perfect_square` |
| P.Example32x33 | P.Certificate, P.Primitive | 5 | `exists_perfect_rectangle_order_nine` |
| P.Existence | P.Example32x33 | 1 | `exists_nontrivial_perfect_nonsquare_rectangle` |
| P.HorizontalSides | P.Bounds, T.HorizontalSegments | 9 | `unique_boundary_component` |
| P.Integer | P.Rational, P.Scaling | 4 | `Tiling.exists_integral_scale_preserving_perfection` |
| P.LevelDirichlet | P.LevelNetwork, R.Dirichlet | 5 | `Tiling.levelPotential_unique` |
| P.LevelEnergy | P.LevelNetwork, R.Energy | 3 | `Tiling.area_eq_sum_via_energy` |
| P.LevelNetwork | P.CriticalLevels, R.Basic | 9 | `Tiling.levelNetwork_bottom` |
| P.LevelProjection | R.Projection, P.ComponentPaths, P.LevelDirichlet | 12 | `levelProjection_divergence` |
| P.LocalSlices | P.CriticalLevels | 6 | `Tiling.level_balance_in` |
| P.Primitive | P.Divisibility | 7 | `Tiling.exists_primitive_scale_preserving_perfection` |
| P.PrimitiveBounds | P.ComponentDeterminant, P.Bounds, R.DeterminantBounds | 11 | `Tiling.exists_bounded_nat_data` |
| P.Rational | P.Transpose, P.LevelDirichlet, R.Rational | 3 | `Tiling.normalized_rational` |
| P.Reindex | P.Primitive | 6 | `Tiling.reindex_isIntegral_iff` |
| P.Scaling | P.Basic | 7 | `Tiling.scale_isPerfect_iff` |
| P.Simple | P.Basic | 5 | `Tiling.isSimple_of_order_le_two` |
| P.Slices | P.Basic | 8 | `Tiling.horizontal_length_eq_sum` |
| P.Symmetry | P.Reindex, P.Transpose | 24 | `Tiling.rotate90_coords` |
| P.TilingFiniteness | P.PrimitiveBounds, P.Equivalence | 16 | `card_tilingClassesOfOrder_le` |
| P.Transpose | P.Basic | 6 | `Tiling.transpose_isPerfect_iff` |
| P.Trivial | P.Bounds | 6 | `nonempty_tiling_one_iff` |
| R.Basic | — | 3 | `Network.current_add_const` |
| R.BlockResponse | R.ThomsonPrinciple | 3 | `det_fromBlocks_unit_eq_of_interior_solution` |
| R.CauchyBinet | R.CauchyBinetExpansion | 7 | `det_mul_eq_sum_indexSubsets` |
| R.CauchyBinetExpansion | — | 3 | `det_mul_eq_sum_injectiveIndexFunctions` |
| R.CauchyBinetGram | R.CauchyBinet | 3 | `det_mul_transpose_eq_sum_gramSubsets` |
| R.DeterminantBounds | R.ForestEnumeration | 11 | `Network.reducedLaplacian_int_det_le_two_pow` |
| R.DeterminantDirichlet | R.Rational, R.IntegerSystems | 5 | `Network.det_mul_dirichlet_integral` |
| R.DirectedPaths | R.Dirichlet | 3 | `reaches_of_common_sink` |
| R.Dirichlet | R.Energy | 8 | `Network.exists_tail_of_flux` |
| R.DirichletPrinciple | R.Dirichlet | 4 | `Network.eq_of_energy_eq_of_harmonic` |
| R.Divisibility | R.Dirichlet | 1 | `Network.potential_multiple_of_directed_path` |
| R.EffectiveDeterminants | R.BlockResponse, R.DeterminantDirichlet | 8 | `Network.effectiveResistance_eq_int_det_div` |
| R.EffectiveResistance | R.ReducedLaplacian, R.DirichletPrinciple | 15 | `Network.effectiveResistance_pos` |
| R.EffectiveResistanceProperties | R.EffectiveResistance | 7 | `Network.effectiveConductance_eq_zero_iff` |
| R.Energy | R.Basic | 5 | `Network.energy_eq_zero_iff` |
| R.ForestEnumeration | R.RootedForests, R.EffectiveDeterminants | 10 | `Network.effectiveResistance_eq_forest_tree_ratio` |
| R.Incidence | R.Basic | 8 | `Network.incidence_current_divergence` |
| R.IncidenceUnimodular | R.Incidence | 7 | `Network.incidence_isTotallyUnimodular` |
| R.IntegerSystems | — | 3 | `rat_solution_lcm_den_dvd_det` |
| R.Laplacian | R.Incidence, R.Energy | 6 | `Network.laplacian_quadratic_nonneg` |
| R.Projection | R.Energy | 4 | `divergence_eq_sum_fiber` |
| R.Rational | R.ReducedLaplacian | 7 | `Network.rat_of_real_dirichlet` |
| R.ReducedLaplacian | R.Laplacian, R.Dirichlet | 9 | `Network.reducedLaplacian_det_ne_zero` |
| R.RestrictedNetworks | R.DeterminantDirichlet, R.IncidenceUnimodular, R.CauchyBinetGram | 9 | `Network.reducedLaplacian_det_eq_sum_restrictEdges` |
| R.RootedForests | R.RootedSelections | 8 | `Network.isRootedForest_iff_reachesBoundary_card` |
| R.RootedSelections | R.RestrictedNetworks | 7 | `Network.reducedLaplacian_det_eq_card_rootedEdgeSelections` |
| R.ThomsonPrinciple | R.EffectiveResistanceProperties | 16 | `Network.flowEnergy_eq_effectiveResistance_iff` |
| T.HorizontalSegments | T.IntersectionGraph | 2 | `horizontal_component` |
| T.IntersectionGraph | — | 13 | `range_componentUnion` |
