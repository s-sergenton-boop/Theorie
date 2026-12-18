# Reseaux — architecture 161

65 modules directement présents (IX.I validée en 182c). Espaces de noms historiques conservés. [Plan et correspondance](../Documentation/ARCHITECTURE-161.md).

- [GroupesCritiques/](GroupesCritiques/LISTING.md)
- [Basic.lean](Basic.lean) — réseaux indexés par leurs arêtes, courant et divergence.
- [BlockResponse.lean](BlockResponse.lean) — réponse par complément de Schur ; déterminant par élimination avec solution intérieure, sans inversibilité ; cas d'un bloc scalaire.
- [Cuts.lean](Cuts.lean) — Bilan de flux signé, coupures à deux arêtes et borne de trois sous hypothèses locales.
- [DeterminantBounds.lean](DeterminantBounds.lean) — inclusion des forêts dans les parties de cardinal imposé, bornes binomiale et exponentielle, positivité et natAbs des déterminants réduits entiers.
- [DeterminantDirichlet.lean](DeterminantDirichlet.lean) — non-nullité du déterminant réduit entier sous accessibilité de la frontière ; multiplicateur commun de Dirichlet pour données et sources entières ; propagation aux courants et divergences.
- [DirectedPaths.lean](DirectedPaths.lean) — Accessibilité orientée par extrema du potentiel et connexité via un sommet commun.
- [Dirichlet.lean](Dirichlet.lean) — Chemins orientés et non orientés, linéarité par soustraction, unicité de Dirichlet, existence d’une arête sortante sous hypothèses de flux.
- [DirichletPrinciple.lean](DirichletPrinciple.lean) — identité orthogonale d'énergie à frontière fixée, minimisation par un potentiel harmonique, caractérisation de l'égalité par les courants, unicité sous accès à la frontière.
- [Divisibility.lean](Divisibility.lean) — Propagation des multiples entiers des potentiels le long des chemins orientés.
- [DoubleSwap.lean](DoubleSwap.lean) — Automorphisme par deux transpositions disjointes et obstruction électrique sur une arête polaire.
- [EdgeReorientation.lean](EdgeReorientation.lean) — Invariance électrique et algébrique sous réorientation (20).
- [EffectiveDeterminants.lean](EffectiveDeterminants.lean) — séparation d'un sommet d'un complément de frontière, identité multiplicative des mineurs et du flux normalisé ; rapports de déterminants réels et entiers pour Ceff et Reff.
- [EffectiveResistance.lean](EffectiveResistance.lean) — existence réelle de Dirichlet, potentiel normalisé unique, conductance effective (flux et énergie minimale), résistance réelle positive pour pôles reliés.
- [EffectiveResistanceProperties.lean](EffectiveResistanceProperties.lean) — normalisation de la divergence, conservation globale, flux opposés, symétrie des grandeurs effectives, conductance nulle ssi pôles déconnectés.
- [ElectricalArithmetic.lean](ElectricalArithmetic.lean) — facteur PGCD des comptages, réduction et dualité (12 noms).
- [ElementarySeries.lean](ElementarySeries.lean) — Deux faisceaux en série, Dirichlet, dénombrement, réorientation et cas vides (28 noms).
- [ElementaryTwoPole.lean](ElementaryTwoPole.lean) — Deux sommets, arêtes parallèles ou bouclées, conductance et arbres/forêts (27 noms).
- [Energy.lean](Energy.lean) — identité énergétique, positivité et caractérisation de l’énergie nulle.
- [ForestEnumeration.lean](ForestEnumeration.lean) — familles structurelles, bijection de comptage avec sélections, Kirchhoff et forêts enracinées, indépendance de la racine, rapports effectifs.
- [FourInterior.lean](FourInterior.lean) — Sommes de lignes sur le support et décompte des quatre arêtes intérieures via la matrice d’adjacence.
- [FourPoleIncidence.lean](FourPoleIncidence.lean) — Incidences polaires dans le cycle et le triangle avec sommet pendant.
- [GroundedIntegerSystems.lean](GroundedIntegerSystems.lean) — système entier, source polaire et dénominateurs (6 noms).
- [InteriorCount.lean](InteriorCount.lean) — Décompte des sommets incidents, cas limite à quatre sommets intérieurs et borne de cinq arêtes.
- [Laplacian.lean](Laplacian.lean) — Laplacien BBᵀ, symétrie, constantes dans le noyau, divergence et forme quadratique positive.
- [LeafReduction.lean](LeafReduction.lean) — Restriction des courants, retrait de l’arête d’un pôle feuille et déplacement du pôle.
- [NeighborSums.lean](NeighborSums.lean) — Coupure singleton, degré, divergence sur les voisins et action du laplacien de Mathlib.
- [NineEdges.lean](NineEdges.lean) — Exclusion des deux configurations à huit arêtes, borne de neuf pour les réseaux unitaires non triviaux à courants non nuls de modules distincts.
- [PolarConnectivity.lean](PolarConnectivity.lean) — Connexité après retrait des arêtes polaires (4).
- [PolarCrossIncidence.lean](PolarCrossIncidence.lean) — Identité polaire croisée et adjonction des gradients.
- [PolarEdgeCompletion.lean](PolarEdgeCompletion.lean) — complétion indexée, incidence et accessibilité des restrictions avec ou sans arête ajoutée.
- [PolarPotentials.lean](PolarPotentials.lean) — Potentiels communs, flux, unicité et conductances réciproques.
- [PolarRationality.lean](PolarRationality.lean) — Relèvement rationnel des potentiels polaires, courants et conductance. (6 directives).
- [PolarThresholdCounting.lean](PolarThresholdCounting.lean) — Comptage exact des rectangles semi-ouverts et indices actifs.
- [PolarTreeDuality.lean](PolarTreeDuality.lean) — arbres et forêts des complétions indexées, partition et déterminants croisés sous dualité.
- [PoleCut.lean](PoleCut.lean) — Coupure complémentaire de deux sommets, exclusion des pôles adjacents de degré deux et contraintes à huit arêtes.
- [PoleDegrees.lean](PoleDegrees.lean) — Exclusion de deux arêtes et réduction à deux pôles de degré au moins deux, isolés admis.
- [PotentialBounds.lean](PotentialBounds.lean) — Principe du maximum par troncature et bornes unitaires. (7 directives).
- [PotentialDenominators.lean](PotentialDenominators.lean) — multiplicateurs, connexité et courant unitaire (13 noms).
- [Rational.lean](Rational.lean) — changement des coefficients, résolution de systèmes par extension de corps, laplacien réduit rationnel et solutions rationnelles de Dirichlet.
- [ReducedLaplacian.lean](ReducedLaplacian.lean) — prolongement nul, laplacien réduit, symétrie, injectivité, inversibilité et déterminant non nul sous hypothèse de connexité à la frontière.
- [RestrictedNetworks.lean](RestrictedNetworks.lean) — restriction aux arêtes, incidence réduite, Gram, TU et développement du déterminant réduit sur les restrictions de cardinal intérieur.
- [RootedSelections.lean](RootedSelections.lean) — accès à B, réciproque de non-singularité entière, déterminants restreints 0/1, dénombrement des sélections enracinées.
- [SupportSymmetry.lean](SupportSymmetry.lean) — Unicité des courants, transport de divergence et symétries préservant la paire de pôles.
- [ThomsonPrinciple.lean](ThomsonPrinciple.lean) — énergie des flots signés, dualité incidence-transposée, minimisation unique à divergence prescrite ; flot unitaire électrique et caractérisation variationnelle de la résistance effective.
- [ThreeInterior.lean](ThreeInterior.lean) — Trois intérieurs incidents imposent un triangle et trois incidences polaires distinctes.
- [TriangleExclusion.lean](TriangleExclusion.lean) — Classement des incidences polaires, exclusion de trois intérieurs incidents et borne de huit arêtes.
- [TwinSymmetry.lean](TwinSymmetry.lean) — Transposition des jumeaux, impossibilité de deux intérieurs incidents et borne de sept arêtes.

## IX.H.6 — validé en 168a
- [PolarTutte.lean](PolarTutte.lean) — polarisation et rang, valeurs des mineurs, positivité, conductance/résistance, échange des valeurs sous dualité.

## IX.I.1 — validation ciblée 171a
- [TransferCoefficients.lean](TransferCoefficients.lean) — sources signées, coefficients croisés, transpedances, réciprocité, changement de sol, relations électriques. 39 déclarations, build et axiomes ciblés réussis.

## IX.I.1–2 — validation ciblée 172b
- [TransferForms.lean](TransferForms.lean) — formes bilinéaires et sources générales équilibrées, positivité, identités entières.
- [ElectricalRankOne.lean](ElectricalRankOne.lean) — mises à jour des laplaciens et coefficients, adjonction/suppression, divisibilité entière.

## IX.I.2 — validation ciblée 173a
- [TransferContraction.lean](TransferContraction.lean) — contraction indexée, transformation des coefficients et monotonie quantitative.

## IX.I.2–3 — validation ciblée 174a/174b
- [IntegerTransferMinors.lean](IntegerTransferMinors.lean) — comptages des arbres des mineurs, transformations entières, identification de paire.
- [CurrentReduction.lean](CurrentReduction.lean) — courants complets, PGCD intrinsèque et divisibilité des dimensions complètes.

## IX.I.4 — validation ciblée 176
- [ReductionDivisibility.lean](ReductionDivisibility.lean) — divisibilité du PGCD des courants, dimensions réduites et irréductibilité.

## IX.I.4 — validation ciblée 177a
- [ReductionPerfectionArithmetic.lean](ReductionPerfectionArithmetic.lean) — lemme des facteurs premiers communs (6.17).
- [ReductionPolarTransformations.lean](ReductionPolarTransformations.lean) — invariance sous adjonction polaire, réduction avec courant nul et suppression connexe.

## IX.I.4 — validation ciblée 178a
- [TransferCutBounds.lean](TransferCutBounds.lean) — flux absolu des coupures de seuil, borne stricte et positivité des différences de transfert.

## IX.I.4 — validation ciblée 179
- [ImperfectionCutStructure.lean](ImperfectionCutStructure.lean) — exclusion des coupures triviales dans la complétion polaire.
- [ImperfectionTransferArithmetic.lean](ImperfectionTransferArithmetic.lean) — inégalité de PGCD pour une adjonction polaire, B02 6.19.

## IX.I.4 — validation ciblée 180a/b
- [ImperfectionReorientation.lean](ImperfectionReorientation.lean) — invariance des transpedances, magnitudes et réduction.
- [ImperfectionReduction.lean](ImperfectionReduction.lean) — B02 6.16, 6.20 et 6.21 qualifié.

## IX.I.4 — validation ciblée 181a
- [PerfectionCurrentInterface.lean](PerfectionCurrentInterface.lean) — transfert de l'injectivité entière aux courants effectifs, potentiel commun mis à l'échelle.

## IX.I — compléments validés 182b/c
- [ReductionNormalization.lean](ReductionNormalization.lean) — unicité du multiplicateur de la normalisation primitive.
- [TransferRegression.lean](TransferRegression.lean) — contrôles exacts sur réseaux élémentaires, dont triangle de complexité première et imperfection triviale.
