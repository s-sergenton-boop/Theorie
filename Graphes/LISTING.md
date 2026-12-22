# Graphes — architecture 161

56 modules directement présents (lot 192 certifié, P3 acquise le 22 décembre 2026). Espaces de noms historiques conservés. [Plan et correspondance](../Documentation/ARCHITECTURE-161.md).

- [BoundaryExtrema.lean](BoundaryExtrema.lean) — extrema de la frontière extérieure dans un ordre linéaire et frontière à deux sommets.
- [EdgeSeparations.lean](EdgeSeparations.lean) — frontières des partitions indexées, séparations non triviales, arêtes parallèles et complétion.
- [EdgeVertexConnectivity.lean](EdgeVertexConnectivity.lean) — séparations indexées et 3-connexité sous hypothèses.
- [ExteriorPolarArc.lean](ExteriorPolarArc.lean) — Ajout d’un arc polaire extérieur.
- [FourShapes.lean](FourShapes.lean) — Classification des quatre sommets intérieurs en cycle ou triangle avec sommet pendant.
- [GroundedIncidenceLattices.lean](GroundedIncidenceLattices.lean) — surjectivité entière de l'incidence ancrée, noyau et image transposée (6 noms).
- [HeightDrawings.lean](HeightDrawings.lean) — Dessins tenant compte de la hauteur des sommets.
- [HorizontalContraction.lean](HorizontalContraction.lean) — Contraction horizontale continue vers un sommet.
- [Incidence.lean](Incidence.lean) — Matrice d’incidence sur un anneau, boucles, changement de coefficients, somme des colonnes, courant et divergence.
- [IncidenceDuality.lean](IncidenceDuality.lean) — orthogonalité et supplémentarité réelle, orthogonalité entière des incidences, dualité et égalités cycles/coupures sur tout corps.
- [IncidenceSpaces.lean](IncidenceSpaces.lean) — support de connexité sans boucles, potentiels par composante, rang de l’incidence, espaces de cycles/coupures et dimensions sur corps.
- [IncidenceUnimodular.lean](IncidenceUnimodular.lean) — condition suffisante sur les colonnes signées ; stabilité par extraction injective, récurrence sur le déterminant, TU au sens Mathlib ; incidence entière des réseaux à arêtes indexées.
- [InducedComponents.lean](InducedComponents.lean) — connexité du support ambiant, séparation entre composantes induites et évitement de deux sommets adjacents.
- [IntegerIncidenceLattices.lean](IntegerIncidenceLattices.lean) — réseaux entiers de cycles et coupures, échange dual (5 noms).
- [MapConnectivity.lean](MapConnectivity.lean) — Marches de demi-arêtes, connexité et relation aux réseaux.
- [MapDarts.lean](MapDarts.lean) — Demi-arêtes, renversement, origines, cibles et classes de permutations.
- [MapDuality.lean](MapDuality.lean) — Équivalence dualité d’incidence / connexité et Euler 2 sous étiquettes exactes.
- [MapIncidence.lean](MapIncidence.lean) — Orthogonalité d’incidence et caractéristique d’Euler.
- [PlaneDrawings.lean](PlaneDrawings.lean) — Dessins plans par arcs paramétrés simples indexés, sans boucle.
- [Projection.lean](Projection.lean) — Application des sommets compatible avec les extrémités, courants, énergie et divergence par fibre.
- [RootedForests.lean](RootedForests.lean) — transfert de chemins, existence d'une sélection minimale, borne de cardinal, forêt structurelle et équivalence accès + cardinal intérieur.
- [RotationMaps.lean](RotationMaps.lean) — Cartes de rotation, faces, dual, relabellisations et réalisations exactes.
- [SimpleSupport.lean](SimpleSupport.lean) — Graphe simple sous absence de boucles, accessibilité et bijection des arêtes si les paires sont distinctes.
- [TrackContraction.lean](TrackContraction.lean) — Composition des contractions et construction de dessins.
- [TrackLayouts.lean](TrackLayouts.lean) — Pistes, disposition et déformations horizontales.
- [TreeDuality.lean](TreeDuality.lean) — divergence des flots supportés, critères de connexité et arbres, trivialité du cycle sur arbre, complémentarité et égalité des nombres d’arbres duaux et cofacteurs.
- [VertexSeparators.lean](VertexSeparators.lean) — Frontière extérieure de sommets, supports ambiants des composantes induites, connexité par suppression de sommets.

## IX.H.1 — validé en 164a (163)
- [GraphicRank.lean](GraphicRank.lean) — rang graphique par incidence, composantes, axiomes de rang (13 noms).
- [GraphicIndependence.lean](GraphicIndependence.lean) — indépendance, nullité, hérédité (11 noms).
- [GraphicBases.lean](GraphicBases.lean) — augmentation (3 noms).

## IX.H.1 — validé en 164a (164)
- [GraphicBasisExtension.lean](GraphicBasisExtension.lean) — existence, extension, cardinal et maximalité des bases (7 noms).
- [GraphicRankConnectivity.lean](GraphicRankConnectivity.lean) — rang et conservation de l’accessibilité, insertion d’une arête (5 noms).
- [GraphicForests.lean](GraphicForests.lean) — indépendance équivalente à forêt, bases et forêts couvrantes, boucles et parallèles (6 noms).

## IX.H.2 — validé en 165d
- [GraphicDeletion.lean](GraphicDeletion.lean) — suppression, rang d’une arête et des suppressions.
- [GraphicContraction.lean](GraphicContraction.lean) — contraction, identification d’extrémités, transport de chemins.
- [GraphicContractionRank.lean](GraphicContractionRank.lean) — potentiels et identité de rang de contraction.
- [GraphicMinorRanks.lean](GraphicMinorRanks.lean) — transport des rangs aux indices des véritables mineurs.
- [GraphicTreeBases.lean](GraphicTreeBases.lean) — famille de bases et égalité avec les arbres couvrants sous connexité.

## IX.H.3–4 — validé en 166a
- [GraphicTutte.lean](GraphicTutte.lean) — somme de rang, polynôme bivarié entier, valeurs 1,1 et 2,2.
- [TutteDeletionContraction.lean](TutteDeletionContraction.lean) — partition des parties, identité uniforme et cas boucle, coloop, ordinaire.
- [TutteMinors.lean](TutteMinors.lean) — transport des sommes aux véritables mineurs et lois polynomiales correspondantes.

## IX.H.5 — validé en 168a
- [GraphicRankDuality.lean](GraphicRankDuality.lean) — bases complémentaires, formule de rang dual, échange corang-nullité.
- [TutteDuality.lean](TutteDuality.lean) — dualité du polynôme par complémentation des parties.

## IX.J.2 — intégration 187, complément documentaire

- [BasisPolynomial.lean](BasisPolynomial.lean) — acquis 187 ; 16 directives nominatives d’audit.
- [BasisPolynomialMinors.lean](BasisPolynomialMinors.lean) — acquis 187 ; 6 directives nominatives d’audit.
- [EdgeBasisMinors.lean](EdgeBasisMinors.lean) — acquis 187 ; 5 directives nominatives d’audit.

Voir le [registre scientifique 187](../Documentation/ETUDES/ETUDE-187-INTEGRATION.md).

## IX.J.3 — lot 189 certifié, P3 acquise

- [DoubleRootedForests.lean](DoubleRootedForests.lean) — 14 déclarations explicites auditées.

Voir le [registre scientifique 189](../Documentation/ETUDES/ETUDE-189-INTEGRATION.md) pour les résultats, hypothèses et correspondances nominatives.

## IX.J.4 — lot 190 certifié, P3 acquise

- [ReducedIncidenceSpaces.lean](ReducedIncidenceSpaces.lean) — 3 déclarations explicites auditées.
- [GraphicTreePrescriptions.lean](GraphicTreePrescriptions.lean) — 2 déclarations explicites auditées.

Voir le [registre scientifique 190](../Documentation/ETUDES/ETUDE-190-INTEGRATION.md) pour les résultats, hypothèses et correspondances nominatives.

## Lot 192 — Mission020

- [SignedCircuitsCocircuits.lean](SignedCircuitsCocircuits.lean) — Circuits et cocircuits signés, décompositions conformes.
- [GraphicLatticeMetric.lean](GraphicLatticeMetric.lean) — Parité, girth, coupures minimales et connectivité.
- [GraphicLatticeIndecomposability.lean](GraphicLatticeIndecomposability.lean) — Séparations et décompositions orthogonales des réseaux graphiques.

Voir le [registre scientifique 192](../Documentation/ETUDES/ETUDE-192-INTEGRATION.md).
