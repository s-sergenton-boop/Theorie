# Étude 195 — IX.L : théorie structurelle des matroïdes graphiques et théorèmes de reconstruction

Date : 23 décembre 2026. Programme scientifique approuvé explicitement par l'utilisateur (« J'approuve IX.L »). Conservation documentaire seule. Aucun objectif nouveau n'est validé formellement par cette étude ; aucun lancement de mission ni de production Lean.

## 1. Référence scientifique et contexte

Lot 194, publié sur GitHub : https://github.com/s-sergenton-boop/Theorie/commit/df36a151dd90be672b4a93b1fef633fd56cfae7d . Publication constatée par le connecteur GitHub en lecture seule et confirmée par l'utilisateur. IX.K clôturée, 77/77 objectifs. BILAN-194 : 427 modules, 4023 jobs Lake, 4040 déclarations de la sélection historique auditée (distincte du nombre de théorèmes), 7412 constantes distinctes inspectées ; zéro avertissement, anomalie, divergence ou axiome non usuel. Contrôle 134b du 22 décembre 2026, 20:03:29 UTC ; rapport local temp/controle134-aabrb2vr/rapport.json, SHA-256 8dd43954dd1eb6cc6a68a896307fe561354e15e166a62389137748bd383361d0. Aucune nouvelle inspection locale revendiquée.

Documents consultés sur le miroir : REPRISE.md, METHODOLOGIE.md, THEOREMES.md, DEFINITIONS.md, BIBLIOGRAPHIE.md, Documentation/PROGRAMME-IX-I-L.md, Documentation/BILANS/BILAN-194.md, Documentation/ETUDES/ETUDE-191-IX-K.md et ETUDE-192-INTEGRATION.md. Chemins historiques Documentation/ETAT-REFERENCE.md, Reseaux/LISTING.md et Documentation/BILANS/LISTING.md : 404, cohérent avec la réorganisation approuvée le 22 décembre. DECISIONS.md relu lors de la conservation. METHODOLOGIE.md rechargé : version publique du commit 194, blob 6d8d8e28177aaa12a2af551cf6bda1486256e783. L'architecture documentaire actuelle est appliquée : pas de création ou entretien des LISTING, pas de duplication systématique ; les sources Lean et les inspections font autorité.

## 2. Appréciation scientifique

Maintenir les quatre étapes du programme prévisionnel IX.L. Alors que IX.H–IX.K construisent des structures algébriques, arithmétiques et métriques à partir des graphes, IX.L aborde la question réciproque : quelle information ces objets permettent-ils de retrouver sur le graphe ?

Chaîne conceptuelle : graphe indexé → matroïde graphique → réseaux euclidiens entiers → tore d'Albanese métrique. Les flèches inverses exigent des hypothèses ou des relations d'équivalence précises ; il ne s'agit pas d'équivalences inconditionnelles. Whitney relie graphe et matroïde, la géométrie des réseaux permet une reconstruction combinatoire, Torelli relie l'information métrique intrinsèque et les classes cycliques.

La pertinence de cette orientation est indépendante de T15 et T16. T15 bénéficie de la compréhension du pouvoir de distinction des invariants et de leurs relations avec les acquis sur la simplicité et la 3-connexité. T16 bénéficie de fondements de classification mathématique ; aucune réinterprétation algorithmique ou numérique. L'unicité d'un pavage ne découle pas de la seule reconstruction de son graphe.

## 3. Bibliographie et lectures effectives

### Whitney (1933)
Hassler Whitney, *2-Isomorphic Graphs*, American Journal of Mathematics 55, 245–254. DOI https://doi.org/10.2307/2371127 . Notice JSTOR, bibliographie Celebratio Mathematica et notice/revue historique MaRDI consultées. Ouverture JSTOR infructueuse pour le texte : la preuve originale n'a pas été lue. Le contenu mathématique est étudié à partir d'Oxley. Ne pas attribuer à Whitney les détails de cette preuve moderne.

### B25 — Oxley
James Oxley, *Matroid Theory*, 2e éd., Oxford University Press (2011), https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf .
Lecture ciblée : §4.1, propositions 4.1.1–4.1.3, 4.1.5 et 4.1.7 ; §4.2, propositions 4.2.7–4.2.8 ; §4.3, corollaire 4.3.4 ; introduction du §5.1 sur la représentation ; §5.3 pp. 145–150 : opérations, théorème 5.3.1, lemmes 5.3.2, 5.3.4–5.3.6 et passages de la preuve finale. Pas de lecture exhaustive de l'ouvrage. La présentation de la preuve générale est due à Truemper (1980), avec reconstruction 3-connexe attribuée à Edmonds et Greene, et décomposition en cycles généralisés suivant Tutte. Les publications originales de ces auteurs n'ont pas été étudiées indépendamment ici.

Points scientifiques : connexité matroïdale via les circuits ; blocs ; absence de sommets isolés dans l'énoncé de 2-isomorphie ; identifications, scissions et torsions. Pour la réciproque du théorème 5.3.1, réduire aux blocs, reconstruire les graphes 3-connexes, décomposer les autres en cycles généralisés, adjoindre des arêtes virtuelles, transporter les transformations locales et recomposer. La preuve utilise une induction et des petits cas présentés brièvement ; ceux-ci devront être justifiés explicitement. Les multiplicités des arêtes restent indexées. Le résultat ne constitue pas le théorème d'unicité des plongements planaires.

### B27 — Bacher, de la Harpe et Nagnibeda
Roland Bacher, Pierre de la Harpe, Tatiana Nagnibeda, *The lattice of integral flows and the lattice of integral cuts on a finite graph*, Bulletin de la Société Mathématique de France 125(2), 167–198 (1997). DOI https://doi.org/10.24033/bsmf.2303 .
PDF publié identifié : https://www.numdam.org/article/BSMF_1997__125_2_167_0.pdf (ouverture de la couverture, recherches de passages infructueuses). Version acceptée effectivement étudiée : https://access.archive-ouverte.unige.ch/access/metadata/f89a0639-a154-4639-946e-8c2e6b17bf80/download .
Propositions 5 et 6, passages de preuve de la proposition 5 (torsion signée), §7, lemme 5 et passages de la preuve de la proposition 6. Pas de relecture intégrale. Le théorème de Voronoï cité par les auteurs dans Conway–Sloane, chap. 21, th. 10, n'a pas été consulté indépendamment dans cet ouvrage : preuve requise ou réemploi dûment vérifié.
Les isométries de la proposition 5 se construisent, lors d'une torsion, en changeant les signes des coordonnées d'une pièce. Les cycles se transportent par conservation aux deux contacts, les coupures par orthogonalité et saturation. La proposition 6 identifie les vecteurs pertinents de Voronoï aux circuits et bonds orientés. Le lemme 5 caractérise les vecteurs pertinents non nuls par l'unicité de la paire de représentants minimaux +/-v de v+2L. La décomposition conforme certifiée en IX.K fournit un acquis important pour cette preuve.

### Su et Wagner
Yi Su, David G. Wagner, *The lattice of integer flows of a regular matroid*, prépublication https://arxiv.org/abs/0908.4071 ; https://arxiv.org/pdf/0908.4071 . Théorème 1, corollaire 2, lemme 13, corollaire 15 et passages des §§2–4 consultés. Pas de revendication de lecture intégrale.
Théorème 1 : deux matroïdes réguliers ont des réseaux entiers de cycles isométriques si et seulement si leurs matroïdes après contraction de tous les coloops sont isomorphes. Corollaire 2 : pour les graphes 3-connexes du cadre de l'article, reconstruction à partir du réseau des cycles. La preuve utilise les éléments simples intrinsèques, les matrices totalement unimodulaires et l'information des supports récupérée à partir de la matrice de Gram ; elle ne se ramène pas à une égalité de déterminants. La théorie générale régulière n'est pas ajoutée au programme : retenir les conséquences graphiques et cographiques, en privilégiant une preuve géométrique mutualisable avec Caporaso–Viviani. La dualité transforme la contraction des coloops en suppression des boucles. Ne pas supposer que la réciproque métrique de B27 est démontrée par B27 seule.

### Caporaso et Viviani
Lucia Caporaso, Filippo Viviani, *Torelli theorem for graphs and tropical curves*, Duke Mathematical Journal 153(1), 129–171 (2010). Prépublication https://arxiv.org/abs/0901.1389 , https://arxiv.org/pdf/0901.1389 , v3. Lecture ciblée du §2.3 : déf. 2.3.1, lemme 2.3.2, corollaire 2.3.4, déf. 2.3.6, lemme 2.3.8, prop. 2.3.9 ; th. 3.1.1, cor. 3.1.2, prop. 3.1.3 ; déf. 3.2.1, rem. 3.2.2, prop. 3.2.3 et passages de §3.3 ; déf. 4.1.1 et 4.1.4, th. 4.1.9 et 4.1.10, passages de §4.2 (lemme 4.2.3, reconstruction des longueurs). Version publiée non relue intégralement ; résultats de Mikhalkin–Zharkov, Oda–Seshadri et Mumford cités par les auteurs, non audités indépendamment. Les arguments d'intégralité, de décomposition de Delaunay et de récupération des hyperplans générateurs doivent être réellement établis ; ils ne devront pas être ajoutés aux hypothèses finales.

Th. 3.1.1 : les tores d'Albanese unitaires sont isomorphes si et seulement si les graphes contractés sur leurs ponts sont cycliquement équivalents. Th. 4.1.10 : pour des longueurs réelles strictement positives, le tore métrique détermine la classe cyclique métrique de la réduction 3-connexe par arêtes. Les classes C1 sont les classes d'arêtes non séparatrices appartenant aux mêmes circuits ; elles ne sont pas les composantes connexes du matroïde. La réduction 3-connexe par arêtes contracte les ponts puis toutes sauf une arête de chaque classe C1. Les choix sont indépendants à équivalence cyclique près. La métrique agrège les longueurs de chaque classe. Dans le cadre unitaire, les multiplicités peuvent être récupérées ; dans le cadre métrique, seules les longueurs agrégées sont récupérées. Pour les graphes non connexes, traiter composante par composante selon les conventions de la source.

## 4. Acquis validés et ressources à réutiliser

IX.H : rangs, indépendances, bases et mineurs graphiques ; IX.J : incidences pondérées, espaces de cycles/coupures et projections ; IX.K.1 : bases fondamentales, espaces euclidiens, saturation entière ; IX.K.2 : circuits/bonds signés, décompositions conformes et indécomposabilité ; IX.K.3 : dualité et discriminants ; IX.K.4 : Jacobien intrinsèque et monodromie.

Sources Lean consultées à df36a151dd90be672b4a93b1fef633fd56cfae7d :
- Graphes/GraphicForests.lean : IsEdgeForest, isEdgeIndependent_iff_forest, isEdgeBasis_iff_spanningForest.
- Graphes/GraphicDeletion.lean : deleteEdge, rang et ponts.
- Graphes/GraphicContraction.lean : contractVertex, contractEdge, relations d'accessibilité.
- Graphes/EdgeVertexConnectivity.lean : no_edgeSeparation_of_three_connected, three_connected_of_no_edgeSeparation sous hypothèses propres.
- Graphes/SignedCircuitsCocircuits.lean : IsCircuit, IsBond, IsSignedCircuit, IsSignedBond, minimalité des supports, décompositions conformes D5–D6.
- Graphes/GraphicLatticeIndecomposability.lean : F4–F6, HasNoCircuitSeparatingPartition ; le raccordement matroïdal général reste attendu.
- Graphes/FundamentalIntegralBases.lean : treeIncidence, fundamentalMatrix, bases de cycles/coupures.
- Graphes/IntegerIncidenceLattices.lean : saturation des coupures et dualité.
- Graphes/EuclideanIncidenceLattices.lean : euclideanCycleLattice, euclideanCutLattice, espaces engendrés, orthogonalité, signedEdgeEquiv.
- Fondations/IntegralLatticeOrthogonality.lean : IsOrthogonallyIndecomposableVector, facteurs orthogonaux et projections sur supports.

Ne pas confondre l'indécomposabilité orthogonale d'un vecteur déjà étudiée et sa pertinence géométrique exacte. L'arbitrage F6 d'IX.K est conservé : raccordement à la connexité générale dans IX.L, pas de nouvelle définition incompatible. Le Jacobien fini et son accouplement de monodromie ne sont pas le tore jacobien métrique.

### Mathlib
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, vérifié dans lake-manifest.json. Sources réellement consultées à cette révision :
- Mathlib/Combinatorics/Matroid/Basic.lean : Matroid, Indep, IsBase, échange ;
- Mathlib/Combinatorics/Matroid/IndepAxioms.lean : IndepMatroid et constructeurs finis ;
- Mathlib/Combinatorics/Matroid/Circuit.lean : IsCircuit, IsCocircuit, fundCircuit, fundCocircuit ;
- Mathlib/Combinatorics/Matroid/Dual.lean : dual, bases complémentaires ;
- Mathlib/Combinatorics/Matroid/Map.lean : mapEquiv, transport ;
- Mathlib/Combinatorics/Matroid/Rank/ENat.lean : eRank, eRk ;
- Mathlib/Analysis/Convex/Basic.lean : Convex et opérations ;
- Mathlib/Analysis/Normed/Group/Quotient.lean : quotients normés, structure additive et transport isométrique.
Base des liens : https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/ .
Chemins essayés sans succès (404) : Matroid/Isomorphism.lean, Matroid/Connectivity.lean, Matroid/Minor/Basic.lean, Matroid/Rank/Basic.lean, Matrix/TotallyUnimodular.lean. Ces échecs ne prouvent pas l'absence de résultats. Documentation publique de Mathlib consultée à titre complémentaire dans l'étude (IndepAxioms, Basic, Rank.ENat, AddCircle) : version possiblement différente, ne pas la prendre pour preuve de signature locale.
Choix architectural approuvé : utiliser le Matroid de Mathlib et construire les interfaces avec les objets graphiques historiques de Théorie, sans bibliothèque générale concurrente. Signatures effectives, dépendances exactes et constructions géométriques disponibles à vérifier avant chaque production. Aucune compilation dans l'étude.

## 5. Programme approuvé : 60 objectifs attendus

### IX.L.1 — A. Structures matroïdales et isomorphismes (6)
- A1. Construction du matroïde graphique associé à un réseau fini indexé et identification de ses indépendances avec les indépendances historiques de Théorie.
- A2. Identification des bases et des rangs matroïdaux avec les bases et rangs graphiques déjà formalisés.
- A3. Identification des circuits matroïdaux avec les circuits indexés d'IX.K.
- A4. Identification des cocircuits matroïdaux avec les coupures minimales.
- A5. Caractérisations équivalentes des isomorphismes de matroïdes graphiques par préservation des indépendances, bases, rangs et circuits.
- A6. Compatibilité des isomorphismes avec la dualité, les mineurs, les boucles et les coloops.

Une bijection phi entre les arêtes de G et H induit un isomorphisme si et seulement si C est un circuit exactement lorsque phi(C) en est un. Les supports d'arêtes, plutôt que leur orientation de référence, interviennent ici.

### IX.L.1 — B. Connexité et séparations matroïdales (7)
- B1. Relation d'appartenance à un même circuit, complétée par l'égalité, et démonstration de son caractère d'équivalence.
- B2. Caractérisation des composantes connexes d'un matroïde graphique.
- B3. Équivalence entre connexité matroïdale, absence de partition séparatrice de circuits et absence de décomposition directe non triviale.
- B4. Identification des composantes matroïdales aux blocs graphiques, avec traitement distinct des ponts, boucles et sommets isolés.
- B5. Caractérisation de la connexité matroïdale par la 2-connexité du graphe dans le périmètre de la proposition 4.1.7 d'Oxley.
- B6. Fonction de connexité matroïdale et caractérisation des 1-séparations et 2-séparations.
- B7. Relations entre séparations d'arêtes, connexité matroïdale, connexité par sommets et résultats F4–F6 d'IX.K.

lambda_M(X) = r(X)+r(E\X)-r(E). Une 2-séparation impose notamment au moins deux éléments dans chaque partie. Ne pas assimiler séparation indexée quelconque et séparation matroïdale. Oxley 4.1.7 : graphe sans boucle ni sommet isolé, au moins trois sommets. Matroïde vide et singleton : conventions explicites. Une composante matroïdale de pont ou de boucle est un singleton ; les sommets isolés sont invisibles.

### IX.L.2 — C. Transformations élémentaires de Whitney (6)
- C1. Identification et traitement des sommets isolés, qui ne sont pas détectés par le matroïde graphique.
- C2. Identification de sommets appartenant à des composantes distinctes.
- C3. Scission d'un sommet suivant une partition admissible.
- C4. Construction des torsions de Whitney à partir de deux pièces et de deux sommets de contact.
- C5. Préservation des circuits et du matroïde graphique par chacune de ces transformations.
- C6. Définition relationnelle de la 2-isomorphie engendrée par ces transformations et caractérisation de son invariance matroïdale.

Deux pièces disjointes A,B avec contacts distincts u1,v1 et u2,v2 ; raccordement direct u1=u2, v1=v2, ou croisé u1=v2, v1=u2. Ces identifications ne créent pas d'arêtes. Les scissions doivent être des opérations inverses d'identifications admissibles. Les sommets isolés peuvent être retirés au préalable, sans leur attribuer une information matroïdale.

### IX.L.2 — D. Démonstration du théorème de Whitney (8)
- D1. Caractérisation des étoiles de sommets par les cocircuits non séparateurs dans les graphes 3-connexes appropriés.
- D2. Reconstruction d'un graphe 3-connexe sans boucle à partir d'un isomorphisme de matroïdes graphiques.
- D3. Réduction du problème général aux blocs.
- D4. Théorie des cycles généralisés de blocs et décomposition des blocs non 3-connexes.
- D5. Préservation de la structure d'un cycle généralisé par isomorphisme matroïdal.
- D6. Extension des isomorphismes locaux par adjonction d'arêtes virtuelles entre sommets de contact.
- D7. Recomposition des transformations locales et argument inductif global.
- D8. Théorème complet de 2-isomorphie de Whitney, avec spécialisation aux graphes 3-connexes.

Sans sommets isolés : M(G) isomorphe à M(H) ssi G et H sont 2-isomorphes (Oxley 5.3.1). Sous hypothèses de 3-connexité et absence de boucles appropriées, reconstruction du graphe (lemme 5.3.2). D1 doit employer le caractère non séparateur du cocircuit au sens où son complément induit un matroïde connexe, dans le cadre adéquat. D2 reconstruit les incidences à partir des étoiles, et pas seulement les nombres de sommets. D3–D7 suivent la stratégie structurelle d'Oxley : cycles généralisés de blocs, pièces augmentées par une arête virtuelle, induction et torsions réordonnant les pièces et leurs contacts. Cas limites et réapplication des transformations locales à l'ensemble à démontrer. D8 impose une réciproque constructive au sens mathématique (existence de suite de transformations), pas une définition circulaire, ni un objectif algorithmique.

### IX.L.3 — E. Géométrie de Voronoï (7)
- E1. Définition de la cellule de Voronoï d'un réseau entier dans son espace réel engendré.
- E2. Caractérisation par les demi-espaces associés aux vecteurs du réseau ; convexité et symétrie centrale.
- E3. Finitude des contraintes pertinentes, bornitude et structure polyédrique.
- E4. Caractérisation des vecteurs pertinents par les éléments minimaux modulo deux fois le réseau — lemme 5 de B27.
- E5. Caractérisation exacte des vecteurs pertinents du réseau des cycles par les circuits signés — proposition 6(i).
- E6. Caractérisation exacte des vecteurs pertinents du réseau des coupures par les bonds signés — proposition 6(ii).
- E7. Transport des cellules, facettes et vecteurs pertinents par isométrie des réseaux entiers.

Vor(L) = {x : pour tout v dans L, ||x||² <= ||x-v||²} = intersection des demi-espaces 2<x,v> <= ||v||² pour v non nul. Travailler dans span_R L et prendre les dimensions relatives, y compris le rang zéro (aucune facette). Positivité et discrétion du réseau à établir dans le cadre utilisé ; ne pas prétendre que le polyèdre est borné dans un espace ambiant plus grand. E4 : v non nul pertinent ssi les seuls représentants de norme minimale dans v+2L sont v et -v. E5/E6 : utiliser coefficients unitaires, minimalité des supports et décomposition conforme (IX.K), non un simple critère de norme minimale globale.

### IX.L.3 — F. Isométries et reconstruction combinatoire (7)
- F1. Construction des isométries signées des réseaux de cycles induites par les transformations de Whitney.
- F2. Construction des isométries correspondantes des réseaux de coupures — établissement complet de la proposition 5 de B27.
- F3. Théorie des cellules de Delaunay et transport par isométrie.
- F4. Caractérisation des décompositions de Delaunay graphiques par les hyperplans de coordonnées entières.
- F5. Reconstruction des classes non nulles de coordonnées, de leurs multiplicités et des supports des circuits à partir des données métriques intrinsèques.
- F6. Caractérisation des isométries des réseaux entiers de cycles par les matroïdes graphiques privés de leurs coloops.
- F7. Caractérisation duale pour les réseaux entiers de coupures, après suppression des boucles, et conséquences de reconstruction sous 3-connexité.

F1–F2 : transport par permutation signée, préservation des produits scalaires et de la saturation ; distinction entre identification/scission et torsion. F3 : cellules définies par enveloppes convexes des points entiers les plus proches d'un centre ; isométrie étendue à l'espace réel par une base. F4 : raccordement de cette définition à l'arrangement des hyperplans x_e=n (Caporaso–Viviani, remarque 3.2.2 et prop. 3.2.3) ; les coordonnées nulles sont omises, les hyperplans coïncidents ne sont pas comptés plusieurs fois. Prouver l'intégralité des cellules et la récupération intrinsèque des hyperplans ; attention à la distinction entre la structure d'une décomposition et la métrique complète. F5 : classes de coordonnées primitives à signe près ; reconstruction des multiplicités unitaires et des circuits par les données métriques. Les preuves correspondantes ne sont pas encore validées. F6 : isométrie ssi isomorphisme après contraction des ponts (coloops). F7 : isométrie ssi isomorphisme après suppression des boucles ; adaptation cographique à démontrer, non une simple analogie avec F6. Les conséquences graphiques du théorème de Su–Wagner sont visées sans formaliser toute la théorie générale régulière ; approche géométrique à privilégier pour mutualiser avec IX.L.4. Un réseau de cycles ne détecte pas les ponts, un réseau de coupures ne détecte pas les boucles.

### IX.L.4 — G. Structures combinatoires et tores métriques (7)
- G1. Définition du tore d'Albanese comme quotient de l'espace réel des cycles par le réseau entier des cycles.
- G2. Structure métrique du quotient et correspondance entre isomorphismes métriques de tores, fixant l'origine, et isométries de réseaux entiers.
- G3. Construction de la version métrique pondérée pour des longueurs d'arêtes réelles strictement positives.
- G4. Définition et caractérisation des ensembles C1 de Caporaso–Viviani.
- G5. Contraction des arêtes séparatrices et préservation de l'espace et du réseau des cycles.
- G6. Construction des réductions 3-connexes par arêtes et indépendance de la classe d'équivalence cyclique vis-à-vis des choix de représentants.
- G7. Compatibilité du tore métrique avec ces contractions et addition des longueurs au sein des classes C1.

Alb(G) = H_1(G,R)/H_1(G,Z). Métrique quotient issue de la forme <x,y>_ell = somme_e ell(e)x_e y_e, ell(e)>0. Les longueurs correspondent aux résistances lorsque l'analogie avec l'énergie électrique est utilisée, et non aux conductances sans inversion. G2 : isomorphisme métrique fixant l'origine (la structure de groupe/torus et la correspondance avec les isométries de réseaux doivent être justifiées) ; pas de simple isomorphisme de groupes. G4 : classe C1 = arêtes non séparatrices appartenant aux mêmes circuits, ou paire séparatrice en contexte connexe sans ponts selon les hypothèses du lemme 2.3.2. G5–G7 : contraction des ponts puis toutes sauf un représentant dans chaque classe, sans contracter les boucles ; préservation des cycles et somme des longueurs dans la classe. L'indépendance est cyclique et non nécessairement un isomorphisme de graphes.

### IX.L.4 — H. Démonstration des théorèmes de Torelli (7)
- H1. Équivalence cyclique et isomorphisme des tores d'Albanese dans le sens direct.
- H2. Invariance du tore d'Albanese par contraction des ponts — proposition 3.1.3 de Caporaso–Viviani.
- H3. Théorème de Torelli pour les graphes finis unitaires — théorème 3.1.1.
- H4. Invariance de la décomposition de Delaunay graphique sous des longueurs strictement positives — lemme 4.2.3.
- H5. Reconstruction des longueurs agrégées à partir des isométries et des produits scalaires de circuits.
- H6. Théorème de Torelli pour les graphes métriques — théorème 4.1.10.
- H7. Versions fortes des théorèmes de Torelli dans les cadres 3-connexes appropriés, et compatibilité avec la reconstruction de Whitney.

H3 : Alb(G) isomorphe à Alb(H) ssi G^(2) cycliquement équivalent à H^(2), où G^(2) est la contraction de tous les ponts. H4 requiert le passage de la métrique pondérée à la même décomposition de Delaunay, et non une prétention d'isométrie pour toutes les pondérations. H5 : lorsque deux circuits orientés ont pour intersection d'arêtes exactement e et concordent sur e, leur produit scalaire pondéré est ell(e) ; justifier l'existence des circuits sous les bonnes hypothèses (l'arête non boucle, 3-connexité par arêtes du réduit ; boucle à part). H6 : Alb(G,ell) isomorphe à Alb(H,m) ssi classes métriques 3-connexes par arêtes égales ; transporter les longueurs agrégées et les bijections cycliques. H7 : hypothèses exactes à expliciter, notamment absence de boucles et 3-connexité par sommets pour la reconstruction forte de Whitney ; si l'autre graphe n'est pas supposé 3-connexe, ne pas généraliser sans les hypothèses supplémentaires de la source (cor. 3.1.2 notamment). Les courbes tropicales générales (genre, feuilles infinies, modèles stables) ne sont pas incluses.

### I. Certificats scientifiques complémentaires (5)
- I1. Deux arbres non isomorphes ayant le même nombre d'arêtes et des matroïdes isomorphes : mise en évidence de la perte d'information sur les incidences.
- I2. Exemple explicite de torsion de Whitney conservant les circuits et ne conservant pas le type d'isomorphisme du graphe.
- I3. Exemple d'une adjonction de pont et d'une adjonction de boucle, montrant les différences de sensibilité des deux réseaux entiers.
- I4. Triangle unitaire : caractérisation de sa cellule de Voronoï cyclique et de son tore d'Albanese.
- I5. Deux cycles métriques possédant des subdivisions et des longueurs individuelles différentes, mais la même longueur totale et des tores d'Albanese isométriques.

I5 : exemple proposé, triangle de longueurs 2,3,1 et quadrilatère de longueurs 1,1,2,2. Chacun a pour forme quadratique de rang un 6k², donc tore plat R/(sqrt(6) Z) après passage à une coordonnée orthonormée. Ces exemples sont des illustrations à certifier, non des résultats validés à ce stade ; I2 doit vérifier effectivement la non-isomorphie, pas seulement la possibilité d'une torsion.

## 6. Synthèse, dépendances et limites

| Étape | Familles | Objectifs |
|---|---|---:|
| IX.L.1 | A–B | 13 |
| IX.L.2 | C–D | 14 |
| IX.L.3 | E–F | 14 |
| IX.L.4 | G–H | 14 |
| Certificats | I | 5 |
| Total | A–I | 60 |

Ordre scientifique historique maintenu. A–B reposent sur IX.H et IX.K ; C–D sur A–B ; E sur IX.K ; F sur C–E et les structures euclidiennes ; G–H sur F et les contractions, en mutualisant Delaunay et les classes de coordonnées. Les certificats accompagnent les étapes pertinentes. Cette organisation ne constitue pas une décomposition en missions. La preuve de Whitney et la récupération des configurations de Delaunay sont les principales difficultés prévues. Aucun objectif ne doit être abandonné sans arbitrage humain.

Distinctions : connexité graphique, matroïdale, par sommets et par arêtes ne sont pas interchangeables. Les sommets isolés sont invisibles à toutes les structures étudiées. Le matroïde détecte les boucles et ponts ; les cycles et le tore détectent les boucles mais pas les ponts ; les coupures détectent les ponts mais pas les boucles. Le tore continu diffère du Jacobien fini, même doté de sa monodromie. Ne pas confondre isomorphisme, équivalence cyclique, isométrie de réseau, égalité d'invariant ou équivalence de pavages. L'orientation des arêtes est une convention ; les bijections de supports doivent être distinguées des transports signés.

Périmètres différés : théorie générale des matroïdes réguliers et orientés, décompositions en 3-sommes, description exhaustive de toutes les faces de Voronoï, géométrie tropicale générale et espaces de modules, unicité des plongements sphériques, algorithmes de reconstruction et énumération. Aucun changement de programme substantiel autre que la précision approuvée des quatre étapes. T15 et T16 demeurent des objectifs scientifiques à long terme.

Appréciation comparée : IX.L.1 fondements (difficulté modérée), IX.L.2 théorème structurel majeur (très élevée), IX.L.3 reconstruction géométrique (élevée), IX.L.4 aboutissement de IX.K–IX.L (très élevée). Respect de la mission initiale : s'appuyer sur la littérature, établir les hypothèses et preuves, réutiliser Mathlib et Théorie ; pas de développement original prématuré, pas de résultat affaibli présenté comme théorème publié. La recherche d'API et les preuves auxiliaires restent à effectuer avant production. Les objectifs A–I sont tous attendus, non certifiés.

Approbation explicite du 23 décembre 2026. Lot documentaire 195 uniquement. Référence scientifique et publiée : 194. Attendre les instructions de l'utilisateur avant toute formalisation ou décomposition en missions.
