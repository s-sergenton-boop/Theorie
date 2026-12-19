# Reseaux — architecture 161

118 modules directement présents (lot 190 certifié, P3 acquise). Espaces de noms historiques conservés. [Plan et correspondance](../Documentation/ARCHITECTURE-161.md).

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

## IX.J.1 — validation consolidée B-003 (bilan 185)

- [`WeightedLaplacian.lean`](WeightedLaplacian.lean) — laplacien pondéré complet/réduit sur anneau commutatif ; identités, orientation, morphisme, spécialisation (18 déclarations).
- [`WeightedCurrent.lean`](WeightedCurrent.lean) — courant physique, loi d'Ohm, Kirchhoff, parcours fermés, Green (15 déclarations).
- [`WeightedEnergy.lean`](WeightedEnergy.lean) — énergies, semi-positivité, noyau, composantes, orientation (17 déclarations).
- [`WeightedReducedLaplacian.lean`](WeightedReducedLaplacian.lean) — positivité définie, (non-)inversibilité, déterminant, symétrie (11 déclarations).
- [`WeightedDirichlet.lean`](WeightedDirichlet.lean) — problème aux limites, sources équilibrées, unicité, compatibilité (9 déclarations).
- [`WeightedDirichletPrinciple.lean`](WeightedDirichletPrinciple.lean) — décomposition, minimum, égalité, troncature et bornes (9 déclarations).
- [`WeightedThomsonPrinciple.lean`](WeightedThomsonPrinciple.lean) — orthogonalité résistive, minimum des flots, unicité (5 déclarations).
- [`WeightedEffectiveResistance.lean`](WeightedEffectiveResistance.lean) — potentiel à deux pôles, conductance, résistance, normalisation et minima (26 déclarations).
- [`WeightedEffectiveResistanceProperties.lean`](WeightedEffectiveResistanceProperties.lean) — symétrie, homogénéité, monotonie de Rayleigh (7 déclarations).
- [`WeightedTransferForms.lean`](WeightedTransferForms.lean) — potentiels mis à la masse, formes de transfert, réciprocité et résistance (24 déclarations).
- [`WeightedTransferCoefficients.lean`](WeightedTransferCoefficients.lean) — coefficients de potentiel et de courant, boucles, sol et réciprocité pondérée (12 déclarations).
- [`WeightedCompatibility.lean`](WeightedCompatibility.lean) — raccordement aux réseaux unitaires et à IX.I (11 déclarations).
- [`WeightedReorientation.lean`](WeightedReorientation.lean) — invariance électrique et transformation signée des transferts (10 déclarations).
- [`SourceReorientation.lean`](SourceReorientation.lean) — source élémentaire réorientée, auxiliaire indépendant de la pondération (1 déclarations).
- [`WeightedRational.lean`](WeightedRational.lean) — transport exact rationnel–réel des matrices et grandeurs électriques (13 déclarations).
- [`ZeroExtendRational.lean`](ZeroExtendRational.lean) — extension par zéro et injection rationnel–réel (1 déclarations).
- [`WeightedRegression.lean`](WeightedRegression.lean) — cinq familles de certificats et certificat supplémentaire des conventions de transfert (27 déclarations).

## IX.J.2 — intégration 187, complément documentaire

- [ForestPolynomialCoefficients.lean](ForestPolynomialCoefficients.lean) — acquis 187 ; 14 directives nominatives d’audit.
- [ForestPolynomialInvariance.lean](ForestPolynomialInvariance.lean) — acquis 187 ; 7 directives nominatives d’audit.
- [ForestPolynomials.lean](ForestPolynomials.lean) — acquis 187 ; 8 directives nominatives d’audit.
- [ForestRootCount.lean](ForestRootCount.lean) — acquis 187 ; 3 directives nominatives d’audit.
- [JointForestPolynomial.lean](JointForestPolynomial.lean) — acquis 187 ; 3 directives nominatives d’audit.
- [WeightedEffectiveDeterminants.lean](WeightedEffectiveDeterminants.lean) — acquis 187 ; 2 directives nominatives d’audit.
- [WeightedEffectiveForestRatios.lean](WeightedEffectiveForestRatios.lean) — acquis 187 ; 3 directives nominatives d’audit.
- [WeightedForestBoundaryCases.lean](WeightedForestBoundaryCases.lean) — acquis 187 ; 7 directives nominatives d’audit.
- [WeightedForestEnumeration.lean](WeightedForestEnumeration.lean) — acquis 187 ; 9 directives nominatives d’audit.
- [WeightedForestPositivity.lean](WeightedForestPositivity.lean) — acquis 187 ; 14 directives nominatives d’audit.
- [WeightedMatrixForest.lean](WeightedMatrixForest.lean) — acquis 187 ; 5 directives nominatives d’audit.
- [WeightedMatrixTree.lean](WeightedMatrixTree.lean) — acquis 187 ; 7 directives nominatives d’audit.
- [WeightedTreeEdgeEnumeration.lean](WeightedTreeEdgeEnumeration.lean) — acquis 187 ; 3 directives nominatives d’audit.
- [WeightedTreeEdgeResistance.lean](WeightedTreeEdgeResistance.lean) — acquis 187 ; 1 directives nominatives d’audit.

Voir le [registre scientifique 187](../Documentation/ETUDES/ETUDE-187-INTEGRATION.md).

## IX.J.3 — lot 189 certifié, P3 acquise

- [AugmentedIncidence.lean](AugmentedIncidence.lean) — 9 déclarations explicites auditées.
- [DoubleRootedForestEnumeration.lean](DoubleRootedForestEnumeration.lean) — 16 déclarations explicites auditées.
- [DoubleRootedForestPairSigns.lean](DoubleRootedForestPairSigns.lean) — 5 déclarations explicites auditées.
- [DoubleRootedForestTransport.lean](DoubleRootedForestTransport.lean) — 14 déclarations explicites auditées.
- [GroundedForestInverse.lean](GroundedForestInverse.lean) — 11 déclarations explicites auditées.
- [GroundedForestTransfer.lean](GroundedForestTransfer.lean) — 17 déclarations explicites auditées.
- [IntegerIncidenceMinors.lean](IntegerIncidenceMinors.lean) — 6 déclarations explicites auditées.
- [SignedIncidenceMinors.lean](SignedIncidenceMinors.lean) — 8 déclarations explicites auditées.
- [TwoComponentForestSeparation.lean](TwoComponentForestSeparation.lean) — 26 déclarations explicites auditées.
- [TwoComponentForestTransfer.lean](TwoComponentForestTransfer.lean) — 8 déclarations explicites auditées.
- [WeightedAllMinorsBoundaryCases.lean](WeightedAllMinorsBoundaryCases.lean) — 11 déclarations explicites auditées.
- [WeightedAllMinorsCompatibility.lean](WeightedAllMinorsCompatibility.lean) — 12 déclarations explicites auditées.
- [WeightedAllMinorsMatrixTree.lean](WeightedAllMinorsMatrixTree.lean) — 8 déclarations explicites auditées.

Voir le [registre scientifique 189](../Documentation/ETUDES/ETUDE-189-INTEGRATION.md) pour les résultats, hypothèses et correspondances nominatives.

## IX.J.4 — lot 190 certifié, P3 acquise

- [TransferMatrices.lean](TransferMatrices.lean) — 16 déclarations explicites auditées.
- [CurrentTransferProjection.lean](CurrentTransferProjection.lean) — 8 déclarations explicites auditées.
- [SymmetricTransferProjection.lean](SymmetricTransferProjection.lean) — 11 déclarations explicites auditées.
- [TransferPolynomial.lean](TransferPolynomial.lean) — 7 déclarations explicites auditées.
- [TransferCurrentTheorem.lean](TransferCurrentTheorem.lean) — 7 déclarations explicites auditées.
- [TransferMinorSpecializations.lean](TransferMinorSpecializations.lean) — 13 déclarations explicites auditées.
- [IntegralTransferMinors.lean](IntegralTransferMinors.lean) — 7 déclarations explicites auditées.
- [TransferMinorConsequences.lean](TransferMinorConsequences.lean) — 16 déclarations explicites auditées.
- [MixedTransferMinors.lean](MixedTransferMinors.lean) — 12 déclarations explicites auditées.

Voir le [registre scientifique 190](../Documentation/ETUDES/ETUDE-190-INTEGRATION.md) pour les résultats, hypothèses et correspondances nominatives.
