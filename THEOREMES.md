# Théorèmes — synthèse scientifique

Ce registre présente les acquis mathématiques, leurs hypothèses déterminantes, leurs relations et leurs limites. Les énoncés exacts et les preuves figurent dans les sources Lean. Les études et bilans établissent la provenance des résultats et les validations successives. Les identifiants T01–T14 sont historiques ; T15, T16 et T17 désignent des objectifs scientifiques non achevés.

## 1. Fondements géométriques et électriques

**T01 — Aire.** L’aire du rectangle pavé est la somme des aires des carrés. Les démonstrations par mesure et par énergie sont distinctes.

**T02 — Homothétie.** Une homothétie positive conserve l’ordre et la perfection. Les transformations géométriques et réindexations compatibles préservent les propriétés établies sous leurs hypothèses propres.

**T03 — Réseaux associés.** Les composantes des segments horizontaux fermés fournissent un réseau géométrique indexé. Leur projection sur les niveaux conserve les relations électriques appropriées, sans identifier nécessairement composantes et niveaux. Les scissions et résolutions distinguent les croisements des autres contacts. La normalité générale au sens de B02 reste non établie.

**T04 — Kirchhoff.** Le potentiel est donné par la hauteur ; le courant orienté d’une pièce est son côté. Les flux aux pôles valent ±W. Sur chaque composante intérieure, les flux entrants et sortants égalent la longueur du segment correspondant. La conservation locale est établie indépendamment de la démonstration énergétique globale.

**T05 — Laplacien.** L=AAᵀ, identité énergétique et caractérisation du noyau par les constantes sur les composantes. Le laplacien réduit est inversible sous accès à la frontière. Les réseaux indexés conservent boucles et parallèles.

**T06 — Dirichlet.** Existence et unicité de la solution rationnelle ou réelle sous les hypothèses d’accès à la frontière. Les principes variationnels de Dirichlet et Thomson, la réciprocité et l’élimination par blocs complètent cette théorie. Les interprétations physiques des constructions totalisées requièrent leurs hypothèses propres.

Les interfaces avec Mathlib permettent de réutiliser les résultats généraux d’algèbre linéaire et de théorie des graphes. Les transports de coefficients et conjugaisons matricielles ne constituent pas automatiquement des isomorphismes de réseaux.

## 2. Déterminants, commensurabilité et primitivité

**T07 — Matrice-arbre.** Les mineurs principaux du laplacien unitaire dénombrent les forêts couvrantes enracinées, avec une racine prescrite par composante. Les déterminants d’incidence pertinents valent 0 ou ±1. Les développements de Cauchy-Binet et les identités de Gram relient les déterminants aux sélections d’arêtes. Les extensions pondérées et aux mineurs quelconques sont précisées plus loin.

Pour deux pôles distincts d’un réseau connexe unitaire, avec τ le nombre d’arbres couvrants et F celui des forêts couvrantes séparant les pôles, la conductance effective vaut τ/F et la résistance effective F/τ. Les identités de réponse frontière et de complément de Schur sont établies sous les hypothèses correspondantes.

**T08 — Commensurabilité.** Les dimensions, côtés et coordonnées d’un pavage normalisés par sa hauteur sont rationnels. Les relations électriques et déterminantales fournissent des multiplicateurs entiers. La transposition donne les résultats correspondants pour la largeur.

**T09 — Primitivité.** Un pavage indexé fixé possède une unique normalisation primitive par homothétie positive. Le PGCD porte sur les côtés. La hauteur primitive divise les déterminants pertinents à deux pôles des réseaux de niveaux et de composantes ; la largeur possède les propriétés transposées. Les bornes en 2^n sur les dimensions et coordonnées primitives conduisent à la finitude à ordre fixé modulo équivalence, avec la borne explicite (2^n+1)^(3n+2) sur les représentants primitifs indexés et les classes. Aucune canonisation générale n’en résulte.

## 3. Dualité, planéité et reconstruction

### Dualité algébrique

Le rang de l’incidence est |V|−k, où k est le nombre de composantes. Les espaces de cycles et de coupures sont orthogonaux. La dualité d’incidence ajoute à ABᵀ=0 la connexité non vide et la relation |V|+|U|=|E|+2. Elle ne suppose aucun plongement.

Sous ces hypothèses, les espaces de cycles et de coupures s’échangent et les complémentaires des arbres couvrants correspondent aux arbres couvrants du dual. Pour les complétions polaires duales, les relations de complémentation donnent les égalités croisées appropriées entre nombres d’arbres et de forêts à deux racines.

### Géométrie et planéité

Les dénombrements géométriques des composantes et croisements établissent notamment h₀+v₀+c=N+3, sans perfection ni plongement préalable. Les scissions permettent les résolutions admissibles et leurs complétions polaires. Des dessins par arcs simples indexés sont établis pour ces réseaux sans hypothèse de perfection.

Les cartes combinatoires utilisent les demi-arêtes E×Bool, le renversement α, la rotation σ et les faces σ∘α. La dualité combinatoire est involutive dans le cadre formalisé. Sous étiquetage exact des deux réalisations, la dualité d’incidence équivaut à la connexité de la carte et à une caractéristique d’Euler égale à 2. Ce critère ne démontre ni réalisation sur une surface ni correspondance générale entre dessins et cartes.

Les représentations finies des rotations, leurs étiquetages et distances permettent des comparaisons complètes dans leur périmètre. L’unicité des rotations reste conditionnelle. Un même réseau de trois arêtes parallèles admet des cartes de caractéristiques d’Euler différentes, 2 et 0. Les théorèmes généraux de Whitney relatifs aux plongements et celui de Mac Lane restent différés.

### T10 — Reconstruction

La reconstruction fermée à partir des données électriques et des complétions duales est acquise sous les hypothèses explicites de compatibilité, avec élimination des arêtes de courant nul. La perfection est caractérisée par les modules des courants actifs. Une caractérisation existentielle à dimensions et ordre fixés est établie.

La reconstruction ne démontre pas la récupération générale des réseaux initiaux, leur normalité au sens de B02 ni une bijection générale entre pavages et cartes électriques marquées.

## 4. Ordres, constructions et simplicité

**T11 — Rectangle 32×33.** Un pavage parfait, primitif et simple d’ordre 9 est certifié. Pour un réseau fini unitaire harmonique hors de deux pôles, à courants non nuls de modules injectifs, plus d’une arête implique au moins neuf arêtes, sans hypothèse de connexité globale, de planéité ou de positivité des courants orientés. La rigidité électrique sous les automorphismes préservant la paire des pôles intervient dans l’exclusion des petits ordres.

**T12 — Carré 112×112.** Le pavage parfait, primitif et simple d’ordre 21 est certifié. Sa minimalité et son unicité ne sont pas établies.

**T13 — Spectres et classification.** À dimensions libres, un pavage parfait existe exactement aux ordres 1 ou n≥9 ; un pavage parfait non trivial exactement pour n≥9 ; un pavage parfait composé exactement pour n≥10. La classification des pavages d’ordre 9 et le spectre général des ordres simples supérieurs restent ouverts.

**T14 — Rapport imposé.** Pour des dimensions strictement positives, la rationalité du rapport est équivalente à l’existence d’un pavage parfait non trivial. Les résultats incluent l’évitement de toute famille finie de tailles interdites et la construction de suites à ensembles de côtés disjoints. Ce résultat, relié à B02 (9.45), ne détermine ni le spectre des ordres à rapport fixé ni la simplicité.

Les constructions paramétriques et assemblages conservent les propriétés sous leurs conditions propres. La famille large possède l’ordre 3n+4 et la perfection exactement pour n≥2 dans son domaine formalisé. La simplicité est certifiée pour les indices 2 et 4, sans généralisation à toute la famille.

### Séparateurs et simplicité

Pour un pavage parfait, la composition est équivalente à l’existence d’une résolution admissible possédant une séparation indexée d’arêtes. La simplicité exige donc l’absence de telles séparations dans toutes les résolutions. Pour un pavage parfait non trivial, elle est également caractérisée par l’absence de carré de pleine hauteur et la 3-connexité de tous les supports simples partiellement résolus et complétés. En l’absence de croisements, la résolution vide reste à considérer.

La propreté de la sous-famille rectangulaire doit être démontrée. Une séparation du réseau indexé ne se confond pas avec une séparation arbitraire du support simple. La réciproque naïve est mise en défaut par la construction associant le rectangle 32×33 et un carré de côté 33 ; la certification du contre-exemple dans son périmètre exact reste à distinguer de l’argument documentaire.

Le critère géométrique des couples de coins caractérise exactement la simplicité pour tout pavage, sans perfection. Il examine au plus n² couples de coins. Son transfert aux certificats naturels suppose la représentation effective du pavage. Il permet notamment la certification de la simplicité du carré 112×112.

## 5. Groupes critiques et invariants polaires

Les présentations entières par laplacien réduit, les certificats de Smith et les quotients associés fournissent les structures arithmétiques des réseaux. Sous les hypothèses de connexité appropriées, l’ordre du groupe critique est donné par le déterminant réduit et le nombre d’arbres couvrants.

La classe polaire, son ordre, le sous-groupe engendré et le quotient polaire sont distingués. Les relations avec les numérateurs entiers de courant et leurs PGCD nécessitent les hypothèses explicites de normalisation. La conservation du groupe critique ne suffit pas à établir celle de la classe polaire.

La présentation par les réseaux entiers de cycles et de coupures relie le quotient critique sur les arêtes au groupe critique ancré. La dualité échange les réseaux entiers de cycles et de coupures et induit les correspondances établies entre groupes critiques, sans correspondance générale des classes polaires.

Les réindexations signées, échanges de pôles et bijections de sommets préservent les invariants selon les conditions établies. La conservation exacte d’une classe, sa conservation à un signe près et celle du seul sous-groupe marqué restent distinctes.

## 6. Matroïdes graphiques et polynôme de Tutte

Les rangs d’incidence restreinte définissent les indépendances graphiques. Les forêts indexées, bases et arbres couvrants sont reliés par les caractérisations appropriées. Les résultats tiennent compte des boucles, ponts, arêtes parallèles et sommets isolés.

Les opérations de suppression et contraction, les relations de rang et de nullité, les polynômes générateurs et les identités de suppression-contraction du polynôme de Tutte sont établis dans le cadre graphique formalisé. Les spécialisations dénombrantes requièrent leurs hypothèses propres. La théorie générale des matroïdes ne doit pas être déduite des seuls résultats graphiques.

### Matroïdes natifs, connexité et séparations

Le matroïde graphique natif de Mathlib associé à un réseau indexé retrouve les indépendances, bases, rangs, circuits et cocircuits historiques. Les correspondances avec les isomorphismes, la dualité, les boucles, les coloops, les suppressions, les contractions et les mineurs sont établies. Le transport des suppressions, contractions et mineurs par équivalence est également établi pour les matroïdes généraux.

Les composantes matroïdales, les restrictions connexes maximales, les décompositions directes et leur correspondance avec les blocs graphiques sont formalisées. Pour un réseau sans boucle ni sommet isolé, comportant au moins trois sommets, la connexité du matroïde graphique équivaut à la 2-connexité du support simple.

La fonction de connexité λ est symétrique et sous-modulaire dans le domaine de rang fini approprié. Les séparations matroïdales sont reliées aux partitions séparatrices de circuits et aux séparations graphiques sous les hypothèses établies. Les correspondances historiques F4–F6 sont retrouvées dans leurs domaines respectifs.

Le chemin et l’étoile à quatre sommets fournissent deux graphes non isomorphes dont les matroïdes graphiques sont isomorphes. Ce premier certificat est complété par un retournement explicite de Whitney.

### Transformations de Whitney et reconstruction d’incidence

La suppression des sommets isolés, l’identification de sommets appartenant à des composantes distinctes, la scission inverse et la torsion de Whitney à deux contacts distincts préservent les circuits et le matroïde graphique. Les transports de circulations entières établissent notamment la conservation des forêts et des circuits lors de la torsion.

La relation générale de 2-isomorphie est intrinsèque et indépendante de l’égalité matroïdale. Elle admet les isomorphismes graphiques, les transports par équivalence des sommets et des arêtes et les changements d’orientation de référence. Elle est réflexive, symétrique et compatible avec la composition des correspondances d’arêtes. Elle implique l’isomorphisme des matroïdes graphiques par la correspondance prescrite.

Pour les réseaux finis sans boucle dont le support simple est 3-connexe, les cocircuits non séparants sont exactement les étoiles de sommets. Un isomorphisme des matroïdes graphiques induit alors une bijection des sommets compatible avec les incidences non orientées des arêtes.

Le certificat I2 utilise deux copies d’un cycle à cinq sommets muni d’une corde. Les recollements direct et croisé sont 2-isomorphes au sens de la relation générale, mais leurs supports simples ne sont pas isomorphes : leurs degrés maximaux valent respectivement six et cinq.

La réciproque générale est établie par réduction aux blocs graphiques (D3), décomposition des blocs non 3-connexes et cycles généralisés de blocs (D4), transport de leur structure par isomorphisme matroïdal (D5), augmentation des pièces par des arêtes virtuelles (D6), recomposition et induction forte sur le nombre d’arêtes (D7).

Le théorème `whitney_twoIsomorphism_theorem` (D8) établit, pour deux réseaux finis sans sommets isolés et une équivalence prescrite des arêtes, l’équivalence entre isomorphisme des matroïdes graphiques et 2-isomorphie de Whitney. Les boucles et arêtes parallèles sont admises. La relation graphique demeure définie indépendamment de l’égalité matroïdale.

La spécialisation `whitney_threeConnected_unilateral_specialization` établit l’équivalence avec un isomorphisme graphique non orienté lorsque le réseau source est sans boucle et son support simple 3-connexe, et que le réseau cible est sans sommet isolé. La 3-connexité du réseau cible et son absence de boucles ne sont pas des hypothèses supplémentaires. Les interfaces terminales admettent quatre univers indépendants.

La preuve générale est existentielle au sens mathématique ; elle ne fournit pas un algorithme certifié de recherche des transformations. La reconstruction géométrique et les théorèmes métriques de Torelli restent distincts.

Périmètre intégré et certifié : C1–C6, D1–D8 et I2. Certification consolidée de D3–D8 réussie le 25 décembre 2026.

## 7. Réseaux pondérés et mineurs quelconques

Le laplacien pondéré L_c=A diag(c) Aᵀ étend les identités énergétiques, les résultats de Dirichlet, Thomson, réciprocité et réponse frontière. Les interprétations physiques et les comparaisons de résistance requièrent notamment les conditions de positivité et de connexité pertinentes.

Les mineurs principaux pondérés sont exprimés par les sommes de poids des forêts enracinées. Le théorème général des mineurs quelconques pondérés pour les réseaux non orientés, correspondant au cadre de Chaiken, est acquis sur tout anneau commutatif, sans positivité, connexité ni inversibilité.

Les forêts doublement enracinées relient les deux ensembles de racines par une correspondance dont le signe intervient dans le développement déterminantal. Les poids sont indexés et peuvent être nuls. Les identités algébriques générales restent distinctes de leurs spécialisations électriques.

## 8. Transferts et prescriptions sur les arbres couvrants

Les coefficients de transfert distinguent les sources injectées et mesurées. Les relations de réciprocité, indépendance du sol, contraction et monotonie de Rayleigh sont établies sous leurs hypothèses respectives.

Avec C la diagonale des conductances et D la diagonale de leurs racines carrées, les matrices de transfert satisfont Y=CZ et P=DZD dans le cadre correspondant. L’identité YD=DP ne nécessite pas à elle seule l’inversibilité de D. Les interprétations par projection orthogonale et les normalisations demandent leurs hypothèses propres.

Les identités de Burton–Pemantle relient les mineurs de transfert aux sommes pondérées d’arbres contenant des arêtes prescrites. Les développements polynomiaux multivariés et l’extraction des coefficients fournissent les identités algébriques correspondantes. Pour les numérateurs entiers N, la relation τ det(N[S,S])=τ^|S| τ_S est établie dans son cadre unitaire.

Les prescriptions mixtes d’inclusion et d’exclusion utilisent les déterminants signés avec soustraction diagonale sur les indices interdits. Les interprétations probabilistes supposent les conditions de normalisation et de positivité appropriées. La corrélation négative établie pour deux arêtes distinctes ne doit pas être transformée en un résultat général d’association négative.

### Qualifications arithmétiques de B02 (1940)

Dans le cadre unitaire connexe à pôles distincts, avec m le PGCD des courants complets, H le nombre d’arbres, V celui des forêts séparant les pôles et k=PGCD(H,V), les résultats (6.12–6.15) établissent notamment k|m² et m=1 si et seulement si k=1. Le résultat (6.11) exige une arête non boucle de courant complet nul dont la suppression conserve la connexité ; alors m>1.

Les résultats (6.16–6.19) établissent que deux indices actifs distincts de mêmes magnitudes impliquent m>1 dans un réseau connexe sans boucle, lorsque ces arêtes ne sont parallèles dans aucune orientation et ne constituent pas une coupure de deux arêtes laissant les pôles du même côté. Sous ces exclusions, l’irréductibilité implique l’injectivité des magnitudes actives. Le résultat (6.21) qualifié remplace l’irréductibilité par la complexité première, sans supprimer les exclusions structurelles. Le passage à la perfection géométrique requiert les hypothèses des interfaces de reconstruction ou de présentation compatible.

Le triangle de complexité 3 fournit un contre-exemple à une lecture inconditionnelle de (6.21). Le rectangle parfait 32×33, réductible avec m=2, montre que l’irréductibilité n’est pas nécessaire à la perfection. Aucune réciproque générale à (6.16) ni classification n’en découle. Voir le [bilan scientifique 183](Documentation/BILANS/BILAN-183.md).

## 9. Réseaux entiers, circuits et cocircuits

Les réseaux entiers de cycles et de coupures possèdent les bases fondamentales établies à partir des arbres couvrants. Leurs matrices de Gram, déterminants et covolumes intrinsèques sont reliés par les résultats métriques et arithmétiques correspondants. Les espaces réels engendrés et les coordonnées ambiantes ne doivent pas être confondus avec les réseaux intrinsèques.

Les circuits et cocircuits signés sont caractérisés dans le cadre des réseaux indexés. Les décompositions conformes des éléments entiers en circuits ou cocircuits signés sont établies. Les vecteurs de circuits et cocircuits signés sont orthogonalement indécomposables dans leurs réseaux respectifs. Les résultats distinguent les boucles, ponts et arêtes parallèles.

Le minimum des coupures non vides et la connectivité par arêtes sont distincts en général et coïncident sous les hypothèses appropriées de connexité. La parité des degrés indexés ne constitue pas un théorème de parcours eulérien global. La bipartition doit respecter toutes les arêtes, y compris les boucles.

Le réseau nul est orthogonalement indécomposable selon la définition retenue, mais ne constitue pas un facteur non nul. Pour un réseau connexe sans boucle, la non-séparabilité équivaut à l’indécomposabilité du réseau entier des coupures (F4). Avec absence supplémentaire de sommets pendants, elle équivaut aussi à celle du réseau entier des cycles (F5) et à l’absence de partition séparatrice de circuits (F6). L’identification avec la connexité du matroïde graphique est désormais établie. L’absence de sommets pendants ne suffit pas à exclure les ponts.

### Cellules de Voronoï et isométries des réseaux graphiques

E1–E3 : construction intrinsèque des cellules de Voronoï, description par demi-espaces, convexité, symétrie centrale, bornitude et réduction à une famille finie de contraintes sous les hypothèses de discrétion et de réseau plein dans l’espace considéré. Le rang nul est traité explicitement.

E4 : caractérisation des vecteurs pertinents par les représentants de norme minimale modulo deux fois le réseau ; la paire opposée est exactement l’ensemble des minima dans la classe pertinente. Les facettes sont caractérisées par les faces associées aux vecteurs pertinents.

E5–E6 : les vecteurs pertinents des réseaux intrinsèques de cycles et de coupures correspondent exactement aux circuits et cocircuits signés respectifs. Les preuves utilisent les décompositions conformes et les propriétés arithmétiques des réseaux entiers graphiques.

E7 : extension réelle des isométries entières préservant le produit scalaire et transport des cellules, des vecteurs pertinents et des facettes par isométrie linéaire réelle.

F1–F2 : la 2-isomorphie de Whitney implique l’existence conjointe d’isométries des réseaux entiers de cycles et de coupures. Les preuves utilisent les transformations élémentaires, l’orthogonalité et la saturation appropriées.

I3 : à partir du réseau à un sommet sans arête, l’ajout d’un pont donne les rangs respectifs cycles/coupures (0,1), tandis que l’ajout d’une boucle donne (1,0). Ce certificat établit un contraste explicite, non une classification universelle des modifications graphiques.

Modules : `Fondations.IntegralLatticeVoronoi`, `Fondations.IntegralLatticeVoronoiTransport`, `Graphes.GraphicLatticeVoronoi`, `Graphes.WhitneyLatticeMetric`, compléments dans `Fondations.IntegralLatticeMetric` et `Certification.GraphicLatticeExamples`.

### Cellules de Delaunay et réciproques métriques

F3 : cellules de Delaunay définies par enveloppes convexes des ensembles de points du réseau les plus proches ; transport par isométrie intrinsèque.

F4 : décomposition de Delaunay du réseau entier de cycles par les hyperplans de coordonnées entières. Intégralité des sections cubiques pertinentes, omission des coordonnées nulles et identification des hyperplans coïncidents.

F5 : récupération intrinsèque des classes de formes coordonnées primitives non nulles, au signe près, de leurs multiplicités et des supports de circuits. Les minima métriques des classes de parité et les caractères associés permettent la reconstruction sans correspondance préalable des arêtes.

F6 : équivalence entre isométrie des réseaux entiers de cycles et isomorphisme des matroïdes graphiques après contraction des coloops. Reconstruction graphique sous les hypothèses établies de réduction et de 3-connexité.

F7 : équivalence duale pour les réseaux entiers de coupures après suppression des boucles, avec reconstruction graphique sous les hypothèses établies.

Modules : `Fondations.IntegralLatticeDelaunay`, `Fondations.IntegralLatticeCoordinateGeometry`, `Fondations.IntegralLatticeParity`, `Graphes.GraphicLatticeDelaunay`, `Graphes.GraphicLatticeReconstruction`, `Graphes.CographicLatticeReconstruction`, `Matroides.GraphicLatticeMetric`, `Matroides.CographicLatticeMetric`.

IX.L.3 intégralement certifiée (14/14). La première partie d’IX.L.4 (G1–G7 et I4) est intégralement certifiée ; H1–H7 et I5 sont intégrés dans la Mission 029 ; voir ci-dessous.

### Tores d’Albanese métriques et réductions C1

Mission 028 — G1–G7 et I4 : intégration patrimoniale et compilations modulaires achevées ; certification officielle globale favorable ; P3 approuvée le 26 décembre 2026.

G1 : construction du tore d’Albanese comme quotient métrique compact de l’espace euclidien intrinsèque des cycles par son réseau entier. La projection est surjective et constitue un revêtement ; les formules de norme et de distance quotient sont établies.

G2 : équivalence entre existence d’une isométrie des tores fixant l’origine et existence d’une isométrie entière des réseaux intrinsèques de cycles. Les relèvements linéaires isométriques, les extensions réelles et les descentes au quotient utilisent des fondations mutualisées.

G3 : construction pondérée pour des longueurs d’arêtes strictement positives, par réalisation diagonale utilisant leurs racines carrées. Les formules métriques, la compacité, les relèvements et les transports isométriques sont établis dans ce cadre.

G4 : les classes C1 des arêtes non séparantes sont caractérisées par leur appartenance simultanée aux circuits. Pour deux arêtes distinctes non séparantes, les caractérisations par cocircuit de cardinal deux, coupure minimale et perte d’accessibilité sont établies sous les hypothèses correspondantes.

G5 : la contraction d’une arête non boucle induit une équivalence entière des réseaux de cycles avec correspondance explicite des coordonnées conservées. Pour un pont, la coordonnée supprimée est nulle sur tout cycle ; la contraction préserve la métrique unitaire et le tore d’Albanese.

G6 : contraction des ponts et des arêtes non représentantes des classes C1, avec témoin graphique explicite, équivalence entière des cycles et correspondance matroïdale. Le réseau réduit est sans pont ; supprimer au plus deux de ses arêtes préserve les relations d’accessibilité entre sommets, sans hypothèse de connexité globale. La connexité initiale, lorsqu’elle est supposée, est conservée. Le matroïde réduit transporté sur les classes C1 est indépendant du choix des représentants.

G7 : sur un même témoin graphique satisfaisant les garanties de G6, les arêtes réduites correspondent bijectivement aux classes C1 et leurs longueurs sont les sommes des longueurs initiales correspondantes. L’équivalence entière conserve l’énergie pondérée ; son transport réel isométrique induit une isométrie des tores pondérés fixant l’origine et compatible avec les projections. La contraction d’un pont préserve également le tore pondéré avec les longueurs conservées.

I4 : pour le triangle unitaire historique, le réseau intrinsèque des cycles est engendré par un vecteur g de norme √3. Sa cellule de Voronoï est le segment fermé de −g/2 à g/2. Le tore d’Albanese est isométrique au cercle métrique ℝ/(√3 ℤ), avec fixation de l’origine.

Portée : les boucles sont conservées, les arêtes parallèles restent indexées et les cas dégénérés sont admis selon les hypothèses des énoncés. La réduction concerne la connexité par arêtes, non par sommets. L’indépendance matroïdale ne constitue pas une unicité à isomorphisme graphique près. Les théorèmes de Torelli H1–H7 et I5 relèvent de la Mission 029 ; les extensions aux courbes tropicales générales restent hors périmètre.

Modules : `Fondations.IntegralLatticeQuotient`, `Graphes.GraphicAlbanese`, `Graphes.WeightedGraphicAlbanese`, `Matroides.GraphicC1Classes`, `Graphes.GraphicCycleContraction`, `Matroides.GraphicC1Reduction`, `Graphes.GraphicAlbaneseReduction`, `Certification.GraphicAlbaneseTriangle` ; réemplois dans `Fondations.IntegralLatticeVoronoiTransport` et `Certification.IncidenceLatticeDiscriminant`.

### Théorèmes de Torelli combinatoire et métrique

Mission 029 — H1–H7 et I5 : intégration patrimoniale et compilations modulaires achevées ; certification officielle consolidée favorable ; P3 approuvée le 27 décembre 2026.

H1 : une équivalence cyclique des graphes induit une isométrie des tores d’Albanese unitaires fixant l’origine.

H2 : la contraction des ponts préserve le tore d’Albanese unitaire ; le matroïde obtenu correspond à la suppression des coloops.

H3 : les tores d’Albanese unitaires sont isométriques si et seulement si les matroïdes graphiques après contraction des ponts sont isomorphes. Les formulations avec et sans fixation de l’origine sont équivalentes.

H4 : une pondération strictement positive préserve la décomposition de Delaunay par transport linéaire diagonal. Cette invariance ne constitue pas une isométrie métrique.

H5 : le produit scalaire pondéré de deux circuits signés ayant une seule arête commune et des signes concordants sur celle-ci restitue sa longueur. Les témoins nécessaires sont construits sous les hypothèses de connexité par arêtes appropriées ; les boucles sont traitées séparément.

H6 : les tores d’Albanese pondérés sont isométriques si et seulement si leurs matroïdes réduits C1 sont isomorphes avec conservation des longueurs agrégées. Les correspondances des classes, représentants, arêtes réduites et longueurs utilisent des témoins compatibles. Les deux sens et les formulations pointée et non pointée sont établis.

H7 : en absence de ponts et de coupures par paires, le matroïde graphique pondéré est reconstruit. Sous les hypothèses bilatérales d’absence de boucles et de 3-connexité sommitale des supports simples, le tore métrique caractérise le graphe pondéré à isomorphisme non orienté près.

I5 : le triangle de longueurs 2, 3, 1 et le quadrilatère de longueurs 1, 1, 2, 2 ont des tores métriques isométriques à ℝ/(√6 ℤ). Leurs formes quadratiques entières valent 6k² ; leurs graphes ne sont pas isomorphes.

Les résultats concernent les graphes finis à longueurs strictement positives. Ils ne constituent pas une formalisation générale des courbes tropicales.

Modules : `Graphes.GraphicCombinatorialTorelli`, `Graphes.WeightedGraphicDelaunay`, `Graphes.ResidualCycleFlows`, `Graphes.GraphicMetricReconstruction`, `Graphes.GraphicCoordinateTransport`, `Graphes.GraphicMetricTorelli`, `Graphes.GraphicStrongMetricTorelli`, `Fondations.MetricIsometryNormalization`, `Fondations.RankOneMetricQuotient`, `Certification.MetricTorelliExample`.

### Réseaux duaux et groupes discriminants

La bidualité intrinsèque, la représentation rationnelle des éléments du dual et l’identification du discriminant au conoyau entier de Gram sont établies. Le discriminant est fini, de cardinal égal au déterminant positif de Gram, y compris au rang nul.

L’accouplement discriminant à valeurs dans ℚ/ℤ est symétrique, bilinéaire et non dégénéré. Sa définition intrinsèque est indépendante de la base ; son calcul en coordonnées utilise l’inverse de Gram.

Sous les hypothèses graphiques appropriées, les projections orthogonales des vecteurs entiers sur les espaces de cycles et de coupures induisent des surjections sur les réseaux duaux. Les noyaux des applications discriminantes correspondent à la somme des deux réseaux entiers. Le quotient commun des arêtes identifie canoniquement les deux discriminants et le groupe critique ancré, avec compatibilité du changement de référence.

Les deux accouplements discriminants sont opposés sous cette identification commune. La dualité d’incidence échange les discriminants par des isométries compatibles avec les classes d’arêtes marquées. Le triangle fournit un certificat de cardinal trois et des classes correspondantes d’ordre trois, dont les auto-accouplements valent respectivement 1/3 et 2/3 modulo les entiers.

### Jacobien intrinsèque et accouplement de monodromie

Le quotient intrinsèque des diviseurs de degré nul par les diviseurs principaux est identifié au groupe critique ancré. Sous connexité, son cardinal est le nombre d’arbres couvrants ; les différences de sommets engendrent le Jacobien.

Sous connexité, la monodromie à valeurs dans ℚ/ℤ est bien définie, symétrique, bilinéaire et parfaite. Elle admet des expressions par l’inverse réduit et par les inverses généralisés rationnels M satisfaisant LML = L. Elle correspond à l’accouplement discriminant des coupures et à l’opposé de celui des cycles.

Entre classes polaires, la monodromie est le transfert rationnel modulo ℤ, également exprimé par la transpedance divisée par le nombre d’arbres couvrants. L’ordre polaire est le PPCM des dénominateurs des transferts avec les générateurs ; les ordres et indices historiques ainsi que les relations de réduction électrique sont retrouvés. La dualité d’incidence transporte les classes polaires.

Le triangle M7 raccorde ces constructions générales : cardinal et ordre trois, monodromie 2/3 modulo ℤ, discriminants des cycles et des coupures respectivement 1/3 et 2/3. Les sources Lean précisent les hypothèses exactes.

## 9 bis. Théorie combinatoire des cartes — X.A.1–X.A.3

Les transports de permutations, composantes, ordres cycliques, opérations sur les sommets et arêtes, restrictions et monotonie du genre sont intégrés. Les sous-cartes, découpages, ceintures admissibles et circulaires, résultats de séparation de Jordan combinatoire, contractions et correspondances duales sont établis sous leurs hypothèses propres. Les constructions préservent les classifications orbitales et les ordres cycliques dans les périmètres démontrés. Les résultats génériques de chirurgie permutationnelle et relationnelle sont mutualisés dans Fondations ; les spécialisations scientifiques figurent dans Cartes. Les trente objectifs A1–C10 sont intégrés et certifiés. La réalisation topologique générale des cartes et les correspondances avec les plongements restent hors de ce périmètre : X.A.4 requiert une étude et une approbation préalables.

## 10. Limites et objectifs scientifiques

### T15 — Correspondance structurelle générale des pavages (objectif à long terme)

Établir une correspondance générale entre pavages parfaits simples primitifs, réseaux électriques duaux et cartes combinatoires marquées intrinsèquement admissibles, modulo équivalences explicites.

Cadres et outils de référence : correspondance électrique Brooks–Smith–Stone–Tutte ; théorèmes de Whitney et matroïdes graphiques, réguliers et orientés ; polynôme de Tutte et dualité matroïdale ; formes normales de Smith et de Hermite ; jacobien des graphes, théorie de Baker–Norine et analogue graphique de Riemann–Roch ; accouplements de monodromie et réseaux entiers de cycles et de coupures.

Ambition : une théorie structurelle, combinatoire et arithmétique unifiée des pavages en carrés. IX.G puis IX.H constituent des développements approuvés dans cette direction ; aucune correspondance générale ni admissibilité intrinsèque complète n'est affirmée.

### T16 — Classification effective générale des pavages (objectif à long terme)

Établir une procédure finie, constructive et certifiée de classification exhaustive des pavages parfaits simples primitifs à ordre fixé, modulo équivalences explicites.

Cadres et outils de référence : théorème de 2-isomorphisme de Whitney ; polynôme de Tutte et invariants matroïdaux ; formes normales de Smith et de Hermite ; lemme de Burnside et théorème d'énumération de Pólya ; construction canonique de McKay ; théorie des mineurs de graphes, avec examen préalable des hypothèses des applications de Robertson–Seymour.

Ambition : une théorie classificatoire constructive permettant d'aborder l'exhaustivité, la minimalité, l'unicité et l'existence sous contraintes. T16 est un objectif directeur, non un mandat immédiat de classifier un ordre donné ; aucune canonisation ni exhaustivité générale n'est encore établie.



### T17 — Théorie de l'existence et de la construction de pavages parfaits simples sous contraintes géométriques et arithmétiques prescrites (objectif à long terme)

Établir une théorie mathématique de l'existence et de la construction de pavages parfaits simples primitifs de rectangles et de carrés, satisfaisant des contraintes prescrites sur les dimensions, les positions et les relations géométriques de tout ou partie de leurs carrés constitutifs. Développer des conditions nécessaires, suffisantes ou caractéristiques de réalisabilité de ces contraintes et des théorèmes de construction. Étudier leur compatibilité avec la perfection, la simplicité, la primitivité et les structures électriques, combinatoires, géométriques et arithmétiques associées.

Le périmètre comprend explicitement la **complétion de pavages partiels** : prolonger une famille finie de carrés prescrits, d'intérieurs deux à deux disjoints, en conservant les données imposées. Distinguer les prescriptions exactes de celles définies à homothétie ou équivalence près ; distinguer la frontière extérieure fixée de la frontière libre, et l'ordre fixé de l'ordre libre. Exemples de questions : présence d'un carré de côté primitif 9 dans un coin, d'un carré de côté 29 sur le bord, ou présence des carrés de côtés 11 et 67 sans contact. Les notions de contact ponctuel et de contact par segment doivent rester distinctes. Ces exemples sont des prescriptions, non des assertions d'existence certifiées.

T17 est complémentaire de T15 (correspondance structurelle) et T16 (classification exhaustive à ordre fixé) ; il n'exige pas une classification préalable et ne se réduit pas à une recherche numérique. La réalisabilité générale, la complétion parfaite simple et les conditions de leur préservation demeurent des problèmes ouverts dans Théorie. L'approbation de T17 n'autorise ni une orientation particulière ni une formalisation sans étude bibliographique préalable.

Le [programme IX.I–IX.L](Documentation/PROGRAMME-IX-I-L.md) est clôturé au lot 201. Le [programme X](Documentation/PROGRAMME-X.md) est approuvé à titre prévisionnel ; les résultats X.A.1–X.A.3 ont depuis été intégrés, certifiés et approuvés indépendamment. Aucun objectif ouvert ne doit être présenté comme un théorème acquis.

## Références et provenance

Les [conventions conceptuelles](DEFINITIONS.md) et la [bibliographie commentée](BIBLIOGRAPHIE.md) complètent cette synthèse. Les études et bilans détaillés restent accessibles dans Documentation/ETUDES et Documentation/BILANS.

Repères scientifiques : [bilan 145](Documentation/BILANS/BILAN-145.md), [bilan 153](Documentation/BILANS/BILAN-153.md), [bilan 159](Documentation/BILANS/BILAN-159.md), [bilan 189](Documentation/BILANS/BILAN-189.md), [bilan 192](Documentation/BILANS/BILAN-192.md). La référence certificative courante figure dans [REPRISE.md](REPRISE.md).
