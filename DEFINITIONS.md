# Définitions — conventions et distinctions conceptuelles

Les formulations Lean font foi pour les représentations formelles ; les publications font foi pour les notions publiées. Leur concordance doit être justifiée, non présumée. Les identifiants D01–D06 demeurent historiques. Les notices antérieures à la transition 121 sont conservées dans `Archives/Avant-transition-01/DEFINITIONS.md`.

## Pavages et équivalence

- Tiling : famille indexée de carrés fermés, axiaux, de côté strictement positif, à intérieurs disjoints et de réunion exactement rectangulaire.
- IsPerfect : injectivité des côtés ; ordre 1 admis, contrairement à la convention non triviale de B02. NontrivialPerfectTiling ajoute 1<n.
- IsComposite : sous-famille propre d’au moins deux pièces dont la réunion est rectangulaire ; IsSimple est sa négation.
- IsIntegral concerne les côtés entiers ; IsPrimitive signifie que leur PGCD vaut 1, non celui des dimensions.
- PackedTiling.Equivalent : homothétie positive, réindexation, réflexion et transposition. Ne pas identifier cette relation à la conformalité ou à l’équivalence historique de B02 §7.1, ni à une canonisation.
- Les certificats naturels, partitions rectangulaires auxiliaires et comptages semi-ouverts ne remplacent pas la définition géométrique fermée du pavage.

## Composantes géométriques et réseaux

- HComponent : composantes des côtés horizontaux fermés, contacts ponctuels inclus. Les niveaux agrègent par hauteur ; la projection des composantes sur les niveaux n’est pas nécessairement injective.
- Les scissions concernent les croisements désignés, non tous les contacts ponctuels. Les résolutions partielles sont paramétrées par des sous-ensembles des croisements ; les supports adjacents peuvent se toucher.
- Network conserve les indices d’arêtes, les boucles et les parallèles. Le support simple oublie les multiplicités et les boucles ; le graphe auxiliaire d’intersection est encore une autre structure.
- L’incidence A est positive au tail, négative au head ; courant de potentiel Aᵀp, divergence Ai. Un flot arbitraire n’est pas nécessairement un courant de potentiel.
- Une restriction par indices conserve les sommets et distingue les arêtes parallèles. La complétion indexée Option E conserve les indices originaux et ajoute none ; elle diffère de l’insertion dans un support simple.

## Séparations et simplicité

- Une séparation d’arêtes est une partition indexée avec au moins deux arêtes dans chaque partie et au plus deux sommets de frontière commune.
- La 3-connexité du support simple exige plus de trois sommets et la connexité après suppression de moins de trois sommets.
- Les critères électriques et graphiques de simplicité ne constituent pas une nouvelle définition de la simplicité géométrique.
- CornerSimplicityTest utilise les couples de coins et les conditions de containment ou de séparation des pièces. Son transport aux données naturelles exige un pavage représentant effectivement ces données.

## Dualité, dessins et reconstruction

- Espaces de cycles et de coupures : noyau de A et image de Aᵀ. IncidenceOrthogonal signifie ABᵀ=0 sur ℤ. IsIncidenceDual ajoute la connexité non vide et |V|+|U|=|E|+2 ; aucun plongement implicite.
- Les dessins utilisent des arcs continus simples indexés, sans boucle. Les cartes combinatoires admettent boucles et parallèles.
- Demi-arêtes E×Bool, renversement α, rotation σ, permutation des faces σ∘α. Les étiquettes sont surjectives à fibres exactement prescrites par les orbites. La caractéristique d’Euler est entière.
- Dans la reconstruction, les complétions sont orientées haut vers bas et gauche vers droite ; les indices originaux et les courants signés sont communs. Les arêtes actives sont celles de courant non nul ; le côté est son module et les coordonnées inférieures sont les minima des potentiels.
- Les carrés semi-ouverts auxiliaires incluent les côtés gauche et inférieur et excluent les côtés droit et supérieur. Le pavage final utilise les carrés fermés.
- La reconstruction ne garantit pas la récupération des réseaux initiaux, la normalité de B02 ou une correspondance générale dessin-carte.

## Réseaux électriques et algèbre pondérée

- L=AAᵀ dans le cas unitaire ; L_c=A diag(c) Aᵀ dans le cas pondéré. Les conductances sont indexées par arête ; la résistance élémentaire 1/c suppose une conductance strictement positive pour son interprétation physique.
- Dirichlet admet une frontière quelconque ; l’accès à cette frontière conditionne les résultats d’inversibilité. Les grandeurs effectives exigent les hypothèses propres à chaque théorème, notamment la distinction des pôles et leur connexité pour les normalisations par le courant.
- Les constructions par inverse et quotient sont totalisées. Elles ne garantissent ni inversibilité, ni positivité, ni existence d’une solution physique.
- Les transferts distinguent la source injectée de la source mesurée. Les sources équilibrées et les hypothèses de connexité interviennent dans l’indépendance du sol. Les couples dégénérés sont admis dans les définitions algébriques.
- Z désigne la matrice de transfert potentiel, Y celle de transfert courant, P la matrice symétrisée par les racines carrées des conductances. Le courant mesuré sur une arête est sa conductance multipliée par le transfert de potentiel correspondant.
- Les numérateurs entiers utilisent l’adjugée du laplacien réduit ; ils sont distincts des transferts normalisés. Le PGCD des courants complets ne se confond pas avec celui des dimensions primitives.
- Les forêts enracinées ont exactement une racine prescrite par composante. Les forêts doublement enracinées utilisent deux ensembles de racines et leur correspondance signée. Les poids sont des produits sur les indices, les poids nuls étant admis dans les identités combinatoires appropriées.
- Les sommes d’arbres à prescriptions d’inclusion et d’exclusion sont définies indépendamment de leur interprétation probabiliste.

## Arithmétique, groupes critiques et marquages

- Le groupe critique ancré est le conoyau entier du laplacien réduit ; sa définition ne présuppose pas la connexité, contrairement à sa finitude sous accès au sol.
- La classe polaire est la classe du vecteur source ancré. Son ordre, l’index du sous-groupe engendré et le quotient polaire sont des invariants distincts.
- Préserver une classe marquée, la préserver à un signe près ou préserver seulement le sous-module engendré sont trois propriétés distinctes.
- Le certificat de Smith général admet des facteurs nuls (ZMod 0 = ℤ) ; la positivité et la divisibilité croissante constituent une condition séparée.
- Le quotient critique sur les arêtes utilise la somme des réseaux entiers de cycles et de coupures ; sa correspondance avec le groupe critique ancré ne doit pas être assimilée à une correspondance générale des classes polaires.

## Matroïdes graphiques et réseaux entiers

- Le rang d’une famille d’arêtes est celui de son incidence rationnelle restreinte, tous les sommets conservés. Indépendance : rang égal au cardinal indexé. Une base est une sous-famille indépendante de même rang.
- Les forêts excluent les boucles et les paires parallèles. La contraction d’une boucle ne supprime aucun sommet et retire son indice.
- Le polynôme générateur de rang utilise rang relatif et nullité ; le polynôme de Tutte résulte de la substitution x−1,y−1. Les multiplicités d’arêtes restent indexées.
- Les réseaux entiers de cycles et de coupures sont le noyau de l’incidence entière et l’image de sa transposée. Distinguer leur réalisation euclidienne, leur espace réel engendré et leur réseau intrinsèque dans cet espace.
- Les covolumes intrinsèques sont distincts des déterminants calculés dans des coordonnées ambiantes non orthonormées ; les identifications requièrent les résultats métriques appropriés.

### Conventions matroïdales

- Les matroïdes utilisent la structure native de Mathlib et son support propre. La finitude du support ne se confond pas avec celle du type ambiant.
- Le rang naturel est obtenu à partir du rang étendu dans le domaine de rang fini. La conversion en entier naturel ne doit pas être interprétée comme un rang infini.
- Pour X inclus dans le support E, λ(X) = r(X) + r(E ∖ X) − r(E). Les séparations sont formulées pour les matroïdes finis, avec les conditions de cardinal et de rang appropriées. Une séparation exacte impose une égalité de connexité.
- Les composantes matroïdales sont définies sur le support par égalité ou appartenance à un circuit commun. Les blocs graphiques sont distingués des composantes connexes de sommets ; les boucles et les ponts donnent des blocs singleton.
- La connexité matroïdale, la connexité graphique, la non-séparabilité et la connexité par sommets sont des notions distinctes, reliées par des théorèmes sous hypothèses explicites.

## Circuits, cocircuits et cas dégénérés

- IsMinimumNonemptyCutCard : minimum des cardinaux des coupures non vides. IsEdgeConnectivity : minimum sur les partitions non triviales des sommets ; existence pour deux sommets distincts, valeur zéro en cas de non-connexité, coïncidence avec le minimum précédent sous connexité.
- HasEvenIndexedDegrees : parité des degrés indexés, boucles comptées deux fois ; aucune affirmation de parcours eulérien global.
- IsBipartite : bipartition respectant toutes les arêtes indexées, équivalente à celle du support simple avec absence de boucles.
- IsOrthogonallyIndecomposable : absence de décomposition orthogonale en deux facteurs non nuls ; le réseau nul satisfait cette définition, mais ne constitue pas un facteur indécomposable non nul.
- HasNoCircuitSeparatingPartition : absence de partition non triviale séparant les circuits, avec cas vide explicite. Identification avec la connexité du matroïde graphique désormais établie.
- Le traitement des ponts ne peut reposer sur la seule absence de sommets pendants.

## Transformations de Whitney et reconstruction

- La 2-isomorphie de Whitney est définie par les transformations graphiques élémentaires et leur clôture équivalente, avec une correspondance explicite des arêtes. Les représentants finis permettent le transport entre univers sans imposer une identification des types de sommets.
- Les transformations comprennent la suppression des sommets isolés, les identifications entre composantes distinctes, les scissions inverses, les torsions à deux contacts distincts, les réindexations de sommets et les changements d’orientation de référence.
- Un cocircuit non séparant est un cocircuit dont la suppression laisse un matroïde connexe au sens de la connexité par circuits. Une étoile de sommet est l’ensemble des arêtes indexées incidentes à ce sommet.
- La reconstruction d’incidence non orientée est distinguée de la reconstruction d’une orientation de référence et de la reconstruction géométrique.

- Les cycles généralisés de blocs organisent des pièces connexes par leurs contacts ; ils ne se confondent ni avec les circuits ordinaires ni avec les composantes connexes de sommets.
- Les arêtes virtuelles augmentent temporairement les pièces entre leurs sommets de contact. Leur suppression et leur substitution interviennent dans la recomposition ; elles ne constituent pas de nouvelles arêtes du réseau initial.
- La spécialisation unilatérale de Whitney distingue la 3-connexité du support simple du réseau source des propriétés déduites pour le réseau cible. Le théorème général conserve la correspondance prescrite des arêtes.

## Géométrie intrinsèque de Voronoï

- La cellule de Voronoï du réseau L est l’ensemble des points x tels que ‖x‖ ≤ ‖x − v‖ pour tout v de L. Sa réalisation intrinsèque se situe dans l’espace réel engendré par L.
- Les demi-espaces associés s’écrivent 2⟨x,v⟩ ≤ ‖v‖². Les bisecteurs correspondent aux égalités ; les faces associées sont leurs intersections avec la cellule.
- Un vecteur pertinent est un vecteur non nul du réseau déterminant une face de codimension un. Sa caractérisation arithmétique distingue la paire opposée des représentants minimaux dans sa classe modulo 2L.
- Les dimensions, intérieurs et facettes sont considérés dans l’espace intrinsèque approprié. Au rang nul, la cellule est réduite à zéro et aucun vecteur pertinent n’existe.
- Une isométrie entière préservant le produit scalaire est distinguée de son extension linéaire isométrique réelle. Les isométries des réseaux de cycles et de coupures ne constituent pas à elles seules une reconstruction graphique.

## Géométrie de Delaunay et reconstruction métrique

- Une cellule de Delaunay est l’enveloppe convexe des points du réseau les plus proches d’un centre donné dans son espace euclidien intrinsèque.
- Les hyperplans de coordonnées entières sont considérés dans l’espace engendré par le réseau. Les coordonnées identiquement nulles sont omises et les hyperplans coïncidents ne sont pas comptés plusieurs fois.
- Une classe de formes coordonnées primitives est considérée au signe près ; sa multiplicité conserve le nombre de coordonnées correspondantes.
- Le minimum métrique d’une classe de parité est intrinsèque au réseau et ne suppose pas de correspondance préalable des arêtes.
- Distinguer la contraction des coloops pour les réseaux de cycles et la suppression des boucles pour les réseaux de coupures. Les reconstructions graphiques exigent les hypothèses appropriées de réduction et de connexité.

## Tores d’Albanese métriques et réductions C1

- Le tore d’Albanese métrique est le quotient de l’espace euclidien intrinsèque réel des cycles par son réseau entier intrinsèque, muni de la distance quotient. Il est distinct du Jacobien fini des diviseurs.
- Distinguer une isométrie du quotient fixant l’origine, son relèvement linéaire isométrique réel et l’isométrie entière du réseau. La fixation de l’origine est une hypothèse des correspondances de relèvement ; toute isométrie du tore peut être normalisée par translation.
- Dans le cadre pondéré, les longueurs strictement positives ℓ(e) pondèrent le produit scalaire des cycles par la somme des ℓ(e)x(e)y(e). Elles correspondent à des résistances dans l’interprétation électrique, non à des conductances. La réalisation euclidienne utilise les facteurs √ℓ(e).
- Les classes C1 portent sur les arêtes non séparantes : deux indices appartiennent à la même classe lorsque tout circuit contient simultanément les deux ou aucun des deux. Les ponts sont exclus de ces classes.
- La réduction C1 contracte les ponts puis toutes les arêtes sauf un représentant de chaque classe C1. Les boucles sont conservées et les arêtes parallèles restent indexées. La contraction d’une arête non boucle conserve le réseau entier des cycles à équivalence près ; la conservation métrique demande des conditions supplémentaires.
- La longueur de l’arête réduite associée à une classe C1 est la somme des longueurs des arêtes de cette classe. Les correspondances entre classes, représentants et arêtes réduites sont explicites.
- La 3-connexité par arêtes de la réduction est formulée composante par composante : supprimer au plus deux arêtes ne modifie pas les relations d’accessibilité entre sommets. Cette formulation admet les graphes non connexes, les sommets isolés et les graphes à un sommet ; elle ne constitue pas une condition de 3-connexité par sommets.
- L’indépendance du choix des représentants concerne le matroïde réduit transporté sur les classes C1. Elle ne signifie pas unicité du graphe réduit à isomorphisme graphique près.
- L’équivalence cyclique désigne une correspondance bijective des arêtes préservant les circuits, exprimée par un isomorphisme des matroïdes graphiques. Elle ne constitue pas nécessairement un isomorphisme des graphes.
- Distinguer le transport linéaire de la décomposition de Delaunay sous pondération strictement positive et une isométrie métrique. Le premier ne garantit pas la seconde.
- Dans le théorème métrique de Torelli, la correspondance des matroïdes réduits doit préserver les longueurs agrégées des classes C1, avec des témoins compatibles pour les réductions et les transports.
- La reconstruction forte à isomorphisme graphique près exige des hypothèses supplémentaires de connexité sommitale et d’absence de boucles ; elle ne découle pas de la seule réduction C1.

## Réseaux duaux et discriminants

- Le réseau dual intrinsèque est défini dans l’espace réel engendré par le réseau entier, et non dans tout l’espace ambiant.
- Le groupe discriminant est le quotient du réseau dual par le réseau entier. Son identification au conoyau de Gram utilise une base, contrairement à sa définition intrinsèque.
- L’accouplement discriminant prend ses valeurs dans ℚ/ℤ ; sa définition publique est indépendante du choix de base. L’inverse de Gram fournit une expression en coordonnées.
- Distinguer l’anti-isométrie entre les discriminants des cycles et des coupures via le quotient commun des arêtes, et les isométries obtenues sous dualité d’incidence avec échange des deux réseaux.
- Au rang nul, le déterminant de Gram vide vaut un et le groupe discriminant est trivial.
- Une classe marquée et la valeur de son auto-accouplement constituent des données distinctes. Ne pas assimiler ces valeurs à des valeurs propres spectrales.

## Jacobien intrinsèque et monodromie

- Le Jacobien, fini sous connexité, est le quotient des diviseurs entiers de degré nul par les diviseurs principaux, images du laplacien entier. Le sommet de référence intervient dans les représentations réduites, non dans la définition intrinsèque.
- Sous connexité, la monodromie de deux classes représentées par D₁ et D₂ est la classe de D₁·f/m dans ℚ/ℤ, lorsque Lf = mD₂ et m > 0. Elle est indépendante des représentants et des choix auxiliaires.
- La convention de signe est μ = b_N = −b_Λ : accouplement des coupures et opposé de celui des cycles.
- Une classe polaire intrinsèque est la classe du diviseur δ_a − δ_b. Son ordre se détermine par les dénominateurs des accouplements avec une famille génératrice, non par son seul auto-accouplement.
- Distinguer le Jacobien fini du tore jacobien métrique réel. Les arêtes parallèles restent indexées et les boucles ont une colonne d’incidence nulle.

## Constructions et ordres

- Les partitions auxiliaires utilisent des cellules rectangulaires positives ; les assemblages conservent les indices des pièces et additionnent les ordres.
- PerfectAvoidance quantifie sur toute famille finie de tailles interdites. Distinguer existence à rapport imposé, spectres à dimensions libres et simplicité.
- Les niveaux horizontaux de la famille large ne sont pas automatiquement les composantes géométriques.

## Références

Les résultats et leurs limites sont synthétisés dans [THEOREMES.md](THEOREMES.md). Les conventions publiées et les lectures effectives figurent dans [BIBLIOGRAPHIE.md](BIBLIOGRAPHIE.md).

Études de référence : [reconstruction](Documentation/ETUDES/ETUDE-122.md), [rapport imposé](Documentation/ETUDES/ETUDE-128-T14.md), [mineurs quelconques](Documentation/ETUDES/ETUDE-189-INTEGRATION.md), [transferts](Documentation/ETUDES/ETUDE-190-INTEGRATION.md), [réseaux entiers](Documentation/ETUDES/ETUDE-191-INTEGRATION.md), [circuits et cocircuits](Documentation/ETUDES/ETUDE-192-INTEGRATION.md).
