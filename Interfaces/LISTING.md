# Interfaces — architecture 161

54 modules directement présents (IX.I validée en 182c). Espaces de noms historiques conservés. [Plan et correspondance](../Documentation/ARCHITECTURE-161.md).

- [ComponentBounds.lean](ComponentBounds.lean) — support simple des composantes, voisins de hauteur supérieure/inférieure, frontière à deux hauteurs.
- [ComponentDeterminant.lean](ComponentDeterminant.lean) — déterminant réduit des composantes, non-nullité et divisibilité primitive ; PGCD avec le déterminant des niveaux, hauteur et largeur transposée.
- [ComponentEndpoints.lean](ComponentEndpoints.lean) — extrémités des supports, dénombrement horizontal et vertical.
- [ComponentFlux.lean](ComponentFlux.lean) — Longueur de chaque composante intérieure et sommes des courants entrants et sortants.
- [ComponentKirchhoff.lean](ComponentKirchhoff.lean) — Conservation par composante intérieure et divergences aux deux pôles.
- [ComponentNetwork.lean](ComponentNetwork.lean) — Pôles et potentiel des composantes horizontales, arêtes des carrés, courants et perfection.
- [ComponentPaths.lean](ComponentPaths.lean) — Chemins du haut vers chaque composante et de celle-ci vers le bas. Connexité.
- [DeterminantDivisibility.lean](DeterminantDivisibility.lean) — PGCD des côtés primitifs, divisibilité de la hauteur par le déterminant réduit de tout réseau compatible ; application aux niveaux et à la largeur par transposition.
- [Divisibility.lean](Divisibility.lean) — Divisibilité des niveaux, dimensions et coordonnées ; intégralité équivalente à celle des côtés ; division par un diviseur commun.
- [EffectiveQuantities.lean](EffectiveQuantities.lean) — conductance W/H et résistance H/W pour les deux réseaux, égalités et transposition ; application générale à un réseau compatible.
- [EightPieces.lean](EightPieces.lean) — Au moins huit pièces dans un pavage parfait non trivial.
- [LevelDirichlet.lean](LevelDirichlet.lean) — Chemins descendants vers le bas, connexité du réseau des niveaux et unicité du potentiel géométrique.
- [LevelEnergy.lean](LevelEnergy.lean) — Énergie du réseau des niveaux et seconde preuve de l’égalité des aires.
- [LevelNeighbors.lean](LevelNeighbors.lean) — Harmonicité et degré au moins trois sur les niveaux intérieurs des pavages parfaits.
- [LevelNetwork.lean](LevelNetwork.lean) — Ensemble fini des niveaux, réseau orienté, potentiel, divergence et lois aux bords et à l’intérieur.
- [LevelOrderBounds.lean](LevelOrderBounds.lean) — Données électriques réutilisables et borne de sept pièces pour les pavages parfaits non triviaux.
- [LevelPresentation.lean](LevelPresentation.lean) — 12 noms sélectionnés.
- [LevelProjection.lean](LevelProjection.lean) — Projection surjective des composantes horizontales sur les niveaux et identités électriques.
- [LevelSupport.lean](LevelSupport.lean) — Support simple des niveaux et nombre d’arêtes d’un pavage parfait.
- [LevelSymmetry.lean](LevelSymmetry.lean) — Chaque arête du graphe des niveaux parfait est fixée par les automorphismes préservant la paire de pôles.
- [MapReconstruction.lean](MapReconstruction.lean) — Reconstruction depuis une carte marquée (11).
- [MarkedMapPresentation.lean](MarkedMapPresentation.lean) — 15 noms sélectionnés ; cartes et interfaces.
- [OrderLowerBound.lean](OrderLowerBound.lean) — Tout pavage parfait non trivial a au moins cinq pièces.
- [PartialConnectivity.lean](PartialConnectivity.lean) — Connexité des réseaux de résolution partielle.
- [PartialEdgeConnectivity.lean](PartialEdgeConnectivity.lean) — complétion et séparations/3-connexité.
- [PartialNetwork.lean](PartialNetwork.lean) — réseau et complétion correspondants, projection et courants.
- [PartialPlaneDrawings.lean](PartialPlaneDrawings.lean) — Dessins plans des réseaux issus des résolutions partielles.
- [PartialRefinement.lean](PartialRefinement.lean) — Projections entre résolutions, compatibilité et équivalences des résolutions extrêmes.
- [PartialSeparatingSections.lean](PartialSeparatingSections.lean) — séparation ⇒ composition sous perfection.
- [PolarCompletion.lean](PolarCompletion.lean) — complétion du support simple, arêtes et 3-connexité.
- [PolarExistence.lean](PolarExistence.lean) — Critère existentiel parfait à dimensions et ordre fixés. (7 directives).
- [PolarOrientation.lean](PolarOrientation.lean) — Invariance des pièces sous réorientation (4).
- [PolarPlaneDrawings.lean](PolarPlaneDrawings.lean) — Dessins des complétions polaires des résolutions.
- [PolarReconstruction.lean](PolarReconstruction.lean) — Construction du pavage à partir de potentiels communs et critère de perfection.
- [PolarReconstructionProperties.lean](PolarReconstructionProperties.lean) — Rationalité des coordonnées, unicité et bornes secondaires. (6 directives).
- [PolarRoundTrip.lean](PolarRoundTrip.lean) — Retour indexé depuis les réseaux géométriques de V. (10 directives).
- [PrimitiveBounds.lean](PrimitiveBounds.lean) — bornes des deux déterminants, dimensions primitives via divisibilité, coordonnées/côtés bornés et témoins naturels pour le futur encodage fini.
- [PrimitiveCriticalGroup.lean](PrimitiveCriticalGroup.lean) — ordre de la classe polaire (3 noms).
- [PrimitiveCriticalGroupCard.lean](PrimitiveCriticalGroupCard.lean) — index du sous-groupe polaire et multiplicateur m (3 noms).
- [PrimitiveElectricalArithmetic.lean](PrimitiveElectricalArithmetic.lean) — dimensions primitives, facteurs et dénominateurs (9 noms).
- [PrimitivePolarCompletion.lean](PrimitivePolarCompletion.lean) — ordre de la classe polaire complétée (1 nom).
- [PrimitivePolarIndex.lean](PrimitivePolarIndex.lean) — index comme multiplicateur dans toute présentation compatible, dont composantes (2 noms).
- [PrimitivePotentialDenominators.lean](PrimitivePotentialDenominators.lean) — caractérisation exacte des dénominateurs et des multiples solubles de la source (12 noms).
- [Rational.lean](Rational.lean) — Rationalité des niveaux, côtés, largeur et coordonnées normalisés par H.
- [RectangleSeparations.lean](RectangleSeparations.lean) — Extraction d’une séparation indexée à partir d’un sous-pavage composé.
- [SimplicityCriteria.lean](SimplicityCriteria.lean) — Équivalences simplicité, absence de séparation et 3-connexité sous hypothèses.
- [SplitApplications.lean](SplitApplications.lean) — conséquences électriques de la dualité, comptes croisés, projection (15).
- [SplitDuality.lean](SplitDuality.lean) — complétions, orthogonalité, dualité et déterminants (6).
- [SplitIncidence.lean](SplitIncidence.lean) — produit signé et contributions polaires (25).
- [SplitNetwork.lean](SplitNetwork.lean) — réseau, projection, pôles et connexité (17).

## IX.I.3 — validation ciblée 175
- [PrimitiveCurrentReduction.lean](PrimitiveCurrentReduction.lean) — identification du PGCD des courants avec le multiplicateur des dimensions primitives.

## IX.I.4 — validation ciblée 176
- [PrimitiveReductionDivisibility.lean](PrimitiveReductionDivisibility.lean) — divisibilité du PGCD des dimensions primitives et du côté d'un carré.

## IX.I.4 — validation ciblée 181b
- [PerfectionArithmetic.lean](PerfectionArithmetic.lean) — critères arithmétiques de perfection pour la reconstruction et les présentations compatibles.

## IX.I — complément validé 182
- [PrimitiveReductionCompatible.lean](PrimitiveReductionCompatible.lean) — dimensions et réduction dans toute présentation compatible primitive.
