# Programme scientifique X — orientations X.A à X.T

Approbation explicite de l'utilisateur : « J'approuve ta proposition de programme X. » (27 décembre 2026, après l'enregistrement de T17). Référence scientifique : lot 201, commit public `30d6ce9756e69036e979272f9bf0f542e25b8ee1`, 484 modules, 4830 déclarations de la sélection historique, 9782 constantes distinctes inspectées. IX.I–IX.L est clôturé.

## Périmètre et statut

Vingt orientations, chacune déclinée en quatre étapes prévisionnelles (80 étapes, et non 80 théorèmes ou missions). Le programme reprend les dix-sept orientations initialement proposées et ajoute les duaux rectangulaires et extensions partielles (X.F), la longueur extrémale et les pavages à combinatoire prescrite (X.G), les pavages de polygones orthogonaux et réseaux multiports (X.L). Ces ajouts tiennent compte de T17, sans réduire la mission de Théorie à celui-ci.

T15 (correspondance structurelle), T16 (classification exhaustive à ordre fixé, non assimilée à une énumération informatique) et T17 (existence et construction sous contraintes, y compris complétion de pavages partiels) restent des objectifs à long terme. Les orientations sont des théories générales issues de la littérature, pas des promesses de résolution de ces objectifs. Aucun des résultats attendus ci-dessous ne reçoit le statut d'acquis du seul fait de l'approbation.

Ordre prévisionnel ci-dessous. Avant chaque orientation, étude scientifique approfondie des textes originaux (énoncés, hypothèses, preuves, cas limites, variantes), comparaison avec le patrimoine certifié et Mathlib verrouillée, puis soumission des objectifs précis et des choix substantiels à l'utilisateur. Aucun changement de méthode ni autorisation automatique de formaliser, de scinder en missions ou de publier.

## X.A — Théorie topologique et combinatoire des cartes

- X.A.1 : cartes combinatoires, permutations d'incidence, faces, rotations et dualité.
- X.A.2 : opérations sur les cartes, suppression et contraction, caractéristique d'Euler.
- X.A.3 : séparation et théorème de Jordan combinatoire dans le cadre planaire.
- X.A.4 : réalisation topologique des cartes, conditions et correspondances avec les plongements.

Fondements : W. T. Tutte, *Combinatorial Oriented Maps* (1979), DOI 10.4153/CJM-1979-091-3 ; J. L. Gross et T. W. Tucker, *Topological Graph Theory* (1987). Prolonge les cartes et dualités déjà présentes vers le contrôle des faces et de la réalisation. Distinguer une carte abstraite d'une réalisation topologique et ne pas assimiler toute rotation à un plongement planaire. Étude approfondie [203](ETUDES/ETUDE-203-X-A.md) approuvée : 40 objectifs A1–D10 (10 par étape), dont A1–C10 intégrés et certifiés. Réexamen scientifique obligatoire avant formalisation de X.A.4 ; missions 030–032 achevées et P3 approuvée le 29 décembre 2026.

## X.B — Théorèmes structurels de planéité et de plongement

- X.B.1 : cycles périphériques, séparations et structure des faces.
- X.B.2 : caractérisation algébrique de Mac Lane par une 2-base de l'espace des cycles.
- X.B.3 : unicité du plongement sphérique des graphes 3-connexes (Whitney), avec équivalences explicites.
- X.B.4 : étude des caractérisations par subdivisions et mineurs (Kuratowski, Wagner), dont le périmètre de formalisation reste à établir.

Fondements : H. Whitney, *Congruent Graphs and the Connectivity of Graphs* (1932) ; S. Mac Lane, *A Combinatorial Condition for Planar Graphs* (1937) ; présentation moderne dans R. Diestel, *Graph Theory*. Distinguer unicité du plongement et reconstruction abstraite par le matroïde (IX.L). Les théorèmes de Kuratowski et Wagner ne sont pas présumés disponibles ni d'implantation immédiate.

## X.C — Plongements barycentriques et convexes

- X.C.1 : systèmes barycentriques vectoriels et problèmes de Dirichlet.
- X.C.2 : existence, unicité et principe du maximum pour les poids appropriés.
- X.C.3 : théorème du plongement convexe de Tutte, frontière convexe et hypothèses de connexité.
- X.C.4 : variantes pondérées et relations avec les réseaux électriques et les plongements.

Fondement : W. T. Tutte, *How to Draw a Graph*, Proc. London Math. Soc. (1963), §§9.2–9.3 ; les hypothèses précises de chaque version doivent être vérifiées. Réutiliser IX.J.1 ; un potentiel scalaire n'est pas à lui seul un plongement injectif.

## X.D — Orientations bipolaires planes

- X.D.1 : orientations acycliques à source et puits uniques, existence.
- X.D.2 : structure locale des sommets et des faces, ordre des arêtes.
- X.D.3 : dualité des orientations bipolaires planes.
- X.D.4 : correspondances avec les quadrangulations et réalisations combinatoires.

Fondements : E. Fusy, D. Poulalhon et G. Schaeffer, travaux sur les orientations bipolaires planes et les quadrangulations (*Bijective Counting of Plane Bipolar Orientations and Baxter Permutations*). Pertinence : combinatoire orientée des réseaux et des pavages ; l'existence d'une orientation ne garantit pas une réalisation par carrés.

## X.E — Théorie structurelle et normalité des rectangulations

- X.E.1 : structures combinatoires des dissections rectangulaires et segments maximaux.
- X.E.2 : normalité, configurations génériques et dégénérescences.
- X.E.3 : résolution des dégénérescences et normalisation, avec invariants à préciser.
- X.E.4 : réciprocité des constructions géométriques et électriques dans les périmètres justifiés.

Fondements : Brooks–Smith–Stone–Tutte (1940), B02, §§4.2–4.4 ; N. L. Biggs, travaux de 1969 sur les dissections rectangulaires. Distinguer équivalence combinatoire, conservation métrique et conservation de la simplicité/perfection. Aucune normalisation générale de tous les pavages n'est supposée.

## X.F — Duaux rectangulaires et extensions partielles

- X.F.1 : duaux rectangulaires, graphes de contact et triangulations intérieures.
- X.F.2 : structures transversales, regular edge labelings et décompositions séparatrices (Kant–He, Felsner).
- X.F.3 : contraintes linéaires sur les coordonnées, contacts et faisabilité.
- X.F.4 : extension de représentations partielles fixées et représentations simultanées dans le cadre d'un graphe et/ou d'une structure transversale prescrits.

Fondement : Chaplick et al., *Extending Partial Rectangular Duals*, Theor. Comput. Sci. 919 (2022), 66–74, [DOI](https://doi.org/10.1016/j.tcs.2022.03.031), §§3, 4.1, th. 1 et 2 ; travaux de Felsner sur les représentations rectangulaires. Intérêt T17 direct : préservation de données géométriques partielles et conditions d'extension. Limite fondamentale : rectangles, graphe connu et hypothèses de représentation ; ni extension à graphe inconnu, ni carrés parfaits simples arbitraires.

## X.G — Longueur extrémale discrète et pavages à combinatoire prescrite

- X.G.1 : métriques discrètes sur sommets ou arêtes, chemins, longueurs et modules.
- X.G.2 : métriques extrémales, existence, unicité, familles duales de chemins et coupures, liens Dirichlet–Thomson.
- X.G.3 : théorème de Schramm sur les pavages carrés à combinatoire prescrite, contacts et dégénérescences.
- X.G.4 : systèmes linéaires de réalisation carrée et relations avec les représentations rectangulaires de Felsner.

Fondements : O. Schramm, *Square Tilings with Prescribed Combinatorics*, Israel J. Math. 84 (1993), 97–118, [DOI](https://doi.org/10.1007/BF02761693), th. 1.3, 5.1, 8.1 et §10 ; J. W. Cannon, W. J. Floyd et W. R. Parry, *Squaring Rectangles: The Finite Riemann Mapping Theorem* (1994), th. 3.0.1 ; S. Felsner, *Rectangle and Square Representations of Planar Graphs* (2013), §§4.2, 5 et 5.1, th. 4.2. Intérêt T15 et T17 : réalisation de combinatoires fixées. Attention aux carrés dégénérés, contacts additionnels et différences entre métriques sur sommets et arêtes. Pas de théorème général de tailles prescrites, de perfection ou de simplicité ; la terminaison algorithmique conjecturale de §5.1 de Felsner n'est pas un théorème.

## X.H — Universalité des rectangulations

- X.H.1 : réalisations à aires prescrites, équivalences de rectangulations.
- X.H.2 : caractérisation de l'universalité d'aire et structures one-sided.
- X.H.3 : réalisations à rapports d'aspect prescrits, universalité faible et forte.
- X.H.4 : découpage récursif (sliceability), caractérisations et limites des réalisations.

Fondements : D. Eppstein et al., *Area-Universal and Constrained Rectangular Layouts* ; S. Felsner, A. Nathenson et C. D. Tóth, *Aspect Ratio Universal Rectangular Layouts*. Intérêt pour les prescriptions T17 ; des aires ou rapports d'aspect réalisables ne garantissent pas des côtés carrés distincts, ni des coordonnées arbitraires.

## X.I — Pavages par rectangles semblables

- X.I.1 : invariants de Dehn et critères de pavabilité.
- X.I.2 : réalisations électriques et rapports rationnels, fractions continues.
- X.I.3 : critères algébriques concernant les conjugués complexes et leur partie réelle.
- X.I.4 : théorèmes de construction et réciproques dans les classes de rapports étudiées.

Fondement : C. Freiling et D. Rinne, *Tiling a Square with Similar Rectangles* (1994). Examiner les variantes de rotation, de similitude et les hypothèses algébriques. Il ne s'agit pas d'une théorie de perfection.

## X.J — Réponses électriques de bord et mineurs circulaires

- X.J.1 : réseaux à frontière circulaire et familles de chemins disjoints.
- X.J.2 : matrices de réponse, complément de Schur et expressions forestières.
- X.J.3 : signes des mineurs circulaires et conditions combinatoires associées.
- X.J.4 : forêts de bord (groves), partitions et identités de réponse.

Fondements : E. B. Curtis, D. Ingerman et J. A. Morrow, *Circular Planar Graphs and Resistor Networks* (1998) ; R. Kenyon et D. B. Wilson, travaux sur les groves et probabilités de connexion de bord. Prolonge IX.I–IX.J ; fixer conventions de signe, ordre circulaire, conditions d'inversibilité et connexité à la frontière.

## X.K — Théorie inverse des réseaux électriques plans

- X.K.1 : transformations électriques planes, notamment étoile–triangle.
- X.K.2 : graphes médians, lentilles et réseaux critiques.
- X.K.3 : conditions de récupérabilité des conductances.
- X.K.4 : caractérisation et réalisation des matrices de réponse circulaires planes.

Fondement : Curtis–Ingerman–Morrow (1998). La réponse électrique ne détermine en général ni le graphe ni tous les paramètres ; les hypothèses de criticité et de stricte positivité doivent être explicites. Intérêt T17 : contraintes électriques de bord, pas garantie de perfection.

## X.L — Pavages de polygones orthogonaux et réseaux multiports

- X.L.1 : longueurs signées de frontière, décomposition et composantes de polygones orthogonaux.
- X.L.2 : correspondance entre pavages et réseaux multi-terminaux.
- X.L.3 : critère de pavabilité par carrés de Prasolov–Skopenkov par réponse rationnelle.
- X.L.4 : équivalence de réseaux à deux ports, chutes de tension et applications aux pavages.

Fondements : M. Prasolov et M. Skopenkov, *Tiling by Rectangles and Alternating Current*, J. Combin. Theory A 118 (2011), 920–937, [DOI](https://doi.org/10.1016/j.jcta.2010.11.012), [arXiv:1002.1356](https://arxiv.org/abs/1002.1356), th. 4.3, lemme 5.4 et §6.1 ; Shirokovskikh, *Transformations of 2-Port Networks and Tiling by Rectangles*, Discrete Math. 348 (2025), 114419, [DOI](https://doi.org/10.1016/j.disc.2025.114419). Le premier critère concerne notamment des polygones orthogonaux simples génériques (côtés horizontaux à hauteurs distinctes) ; réponse rationnelle dans la classe prescrite et relation I = ΛU. Le second préserve une chute de tension en plus de la réponse (équivalence Π), avec applications particulières. Ne pas étendre sans preuve aux trous, aux configurations de carrés préplacés arbitraires ou à la perfection. Intérêt T17 : géométrie des régions résiduelles et contraintes de bord.

## X.M — Matroïdes représentables et réguliers

- X.M.1 : représentations linéaires et opérations matroïdales.
- X.M.2 : unimodularité totale et régularité, équivalences sous hypothèses.
- X.M.3 : réseaux entiers associés et propriétés métriques.
- X.M.4 : reconstruction des matroïdes réguliers à partir de leurs réseaux.

Fondements : J. Oxley, *Matroid Theory* (2011), B25 ; Y. Su et D. G. Wagner, *The Lattice of Integer Flows of a Regular Matroid*, [arXiv:0908.4071](https://arxiv.org/abs/0908.4071). Généralise des acquis IX.K–IX.L, sans dupliquer les réalisations graphiques existantes.

## X.N — Matroïdes orientés

- X.N.1 : circuits signés et axiomatiques orientées.
- X.N.2 : dualité, mineurs, réorientations et transports.
- X.N.3 : vecteurs, covecteurs, orthogonalité signée.
- X.N.4 : représentations réelles et théorèmes d'alternative pertinents.

Fondement : A. Björner et al., *Oriented Matroids*, 2e éd. (1999). Relier aux signes de circuits, coupures et courants déjà formalisés. Ne pas présumer la représentabilité réelle de tout matroïde orienté.

## X.O — Théorie de la décomposition des matroïdes

- X.O.1 : séparations, connexité et sommes.
- X.O.2 : décomposition en sommes d'ordre deux et unicité appropriée.
- X.O.3 : relations graphiques avec blocs et composantes 3-connexes.
- X.O.4 : sommes d'ordre trois et étude du théorème de décomposition de Seymour.

Fondements : W. H. Cunningham et J. Edmonds, *A Combinatorial Decomposition Theory* (1980) ; P. D. Seymour, *Decomposition of Regular Matroids* (1980). Le périmètre effectif de Seymour sera arbitré après étude des prérequis, de la régularité et des interfaces natives. Ne pas extrapoler les résultats de Whitney à tous les matroïdes.

## X.P — Géométrie polyédrique des réseaux graphiques

- X.P.1 : faces des cellules de Voronoï et leur ordre d'incidence.
- X.P.2 : orientations fortement/totalement cycliques et sous-graphes associés.
- X.P.3 : description du treillis des faces suivant Amini.
- X.P.4 : relations duales et extensions aux réseaux de matroïdes réguliers lorsque justifiées.

Fondement : O. Amini, *Lattice of Integer Flows and Poset of Strongly Connected Orientations* ; travaux sur les analogues duaux et matroïdaux. Compléter IX.L.3 plutôt que redémontrer les résultats de pertinence déjà acquis. Le treillis complet des faces doit être distingué de la seule liste des vecteurs pertinents.

## X.Q — Chip-firing et diviseurs réduits

- X.Q.1 : équivalence linéaire et opérations de tir.
- X.Q.2 : stabilisation, formes normales et conditions d'unicité.
- X.Q.3 : diviseurs q-réduits et critère de Dhar.
- X.Q.4 : correspondances avec configurations critiques, fonctions de parking et Jacobien.

Fondements : D. Dhar (modèle de tas de sable abélien), N. L. Biggs, *Chip-Firing and the Critical Group of a Graph* (1999) ; M. Baker et S. Norine (2007). Prolonge IX.K.4. Préciser le puits, la connexité, les conventions de signe et les distinctions entre réduction, stabilité et récurrence.

## X.R — Riemann–Roch et Abel–Jacobi pour les graphes

- X.R.1 : rang des diviseurs et degré.
- X.R.2 : diviseur canonique et genre.
- X.R.3 : théorème de Riemann–Roch de Baker–Norine.
- X.R.4 : applications Abel–Jacobi et conséquences structurelles.

Fondement : M. Baker et S. Norine, *Riemann–Roch and Abel–Jacobi Theory on a Finite Graph*, Adv. Math. 215 (2007), 766–788. Réutiliser les diviseurs et le Jacobien intrinsèque de IX.K.4 ; ne pas confondre rang matroïdal et rang des diviseurs.

## X.S — Break divisors et Jacobiennes tropicales

- X.S.1 : diviseurs associés aux orientations.
- X.S.2 : break divisors entiers et représentants de classes.
- X.S.3 : diviseurs et break divisors sur graphes métriques.
- X.S.4 : décomposition cellulaire et volumes du Jacobien métrique.

Fondement : Y. An, M. Baker, G. Kuperberg et F. Shokrieh, *Canonical Representatives for Divisor Classes on Tropical Curves and the Matrix-Tree Theorem* (2014). Prolonge IX.K–IX.L et X.Q–X.R ; distinguer graphes finis, graphes métriques et courbes tropicales générales.

## X.T — Stabilité polynomiale et propriétés de Rayleigh

- X.T.1 : polynômes multivariés de bases et stabilité.
- X.T.2 : représentations déterminantales des polynômes de bases.
- X.T.3 : inégalités de Rayleigh et conséquences pour les arbres pondérés.
- X.T.4 : association négative conditionnelle dans les classes probabilistes appropriées.

Fondements : Y.-B. Choe, J. G. Oxley, A. D. Sokal et D. G. Wagner, *Homogeneous Multivariate Polynomials with the Half-Plane Property* (2004) ; J. Borcea, P. Brändén et T. M. Liggett, *Negative Dependence and the Geometry of Polynomials* (2009). Prolonge IX.J.2–4 et X.M ; distinguer stabilité, propriété de Rayleigh et hypothèses de positivité des coefficients, et ne pas les attribuer à tous les matroïdes.

## Articulation et limites du programme

X.A–D : fondements planaires nécessaires aux constructions et aux interfaces géométriques. X.E–I : géométrie des dissections, réalisabilité combinatoire et contraintes. X.J–L : réseaux de bord, problème inverse et régions orthogonales. X.M–P : extension structurelle du patrimoine matroïdal et métrique. X.Q–S : théorie des diviseurs et Jacobiennes. X.T : propriétés algébriques et probabilistes des bases et arbres.

X.F, X.G et X.L enrichissent directement le cadre préparatoire de T17 ; X.E et X.H apportent des distinctions complémentaires. Le passage de chacune de ces théories à des énoncés sur les pavages simples parfaits primitifs requiert des démonstrations indépendantes. La complétion à graphe inconnu, à contraintes métriques absolues ou avec perfection et simplicité n'est pas établie par ces références.

Les références sont des points d'appui des lectures exploratoires déjà effectuées lors de la comparaison des orientations. Les sections et théorèmes explicitement indiqués ci-dessus sont les repères de lecture disponibles ; pour les autres références, le détail des pages, des énoncés, des preuves et des variantes reste à documenter lors de l'étude de chaque orientation. La référence Shirokovskikh a été consultée au niveau du résumé et de l'introduction, pas de la preuve intégrale. Aucune lecture intégrale nouvelle n'est revendiquée par le présent enregistrement. L'étude de Mathlib et l'analyse de non-redondance fine sont elles aussi réservées aux études préparatoires.

Statut : programme prévisionnel approuvé. X.A.1–X.A.3 intégrées et certifiées (30/40 objectifs de X.A). P3 des missions 030–032 approuvée le 29 décembre 2026. X.A.4 et les orientations suivantes non engagées. Référence historique 201 conservée ; nouvelle référence certificative locale du 29 décembre 2026.
