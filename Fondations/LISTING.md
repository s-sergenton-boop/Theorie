# Fondations — architecture 161

37 modules directement présents (lot 192 certifié, P3 acquise le 22 décembre 2026). Espaces de noms historiques conservés. [Plan et correspondance](../Documentation/ARCHITECTURE-161.md).

- [CauchyBinet.lean](CauchyBinet.lean) — énumération de référence des sous-ensembles de cardinal fixé ; regroupement des injections par image et permutations ; formule rectangulaire de Cauchy-Binet sur anneau commutatif.
- [CauchyBinetExpansion.lean](CauchyBinetExpansion.lean) — développement du déterminant d'un produit rectangulaire par fonctions d'indexation ; annulation pour colonnes répétées, somme restreinte aux fonctions injectives ; anneau commutatif, types finis quelconques.
- [CauchyBinetGram.lean](CauchyBinetGram.lean) — formule de Gram en carrés de mineurs, puis en déterminants de Gram des restrictions de colonnes aux sous-types (anneau commutatif).
- [HorizontalSegments.lean](HorizontalSegments.lean) — Compacts connexes du plan à hauteurs finies et unions des composantes de segments horizontaux.
- [IncidenceCokernel.lean](IncidenceCokernel.lean) — conoyau de Gram (2 noms).
- [IntegerCokernelReindex.lean](IntegerCokernelReindex.lean) — invariance par réétiquetage (1 nom).
- [IntegerMatrixCokernel.lean](IntegerMatrixCokernel.lean) — quotient, classe, multiples nuls et index cyclique (6 noms).
- [IntegerMatrixCokernelCard.lean](IntegerMatrixCokernelCard.lean) — déterminant et cardinal du quotient (3 noms).
- [IntegerPolarQuotient.lean](IntegerPolarQuotient.lean) — quotient par classe distinguée et stabilité par mise à jour (6 noms).
- [IntegerSystems.lean](IntegerSystems.lean) — changement d’anneau pour la comatrice appliquée à un système linéaire ; divisibilité des dénominateurs rationnels et de leur PPCM par le déterminant entier absolu. Indépendant de la structure Network.
- [IntersectionGraph.lean](IntersectionGraph.lean) — graphe d’intersection, composantes des unions finies de fermés connexes.
- [MarkedIntegerQuotients.lean](MarkedIntegerQuotients.lean) — conservation exacte, signée, de sous-module et quotient (7 noms).

## IX.I.2 — validation ciblée 172a
- [RankOneUpdates.lean](RankOneUpdates.lean) — Woodbury spécialisé, déterminant et inverse de rang un.

IX.I validée globalement en 182c ; voir [bilan 183](../Documentation/BILANS/BILAN-183.md).

## IX.J.2 — intégration 187, complément documentaire

- [DiagonalDeterminant.lean](DiagonalDeterminant.lean) — acquis 187 ; 1 directives nominatives d’audit.
- [EdgeSetMonomialTransport.lean](EdgeSetMonomialTransport.lean) — acquis 187 ; 1 directives nominatives d’audit.
- [EdgeSetMonomials.lean](EdgeSetMonomials.lean) — acquis 187 ; 7 directives nominatives d’audit.
- [FiniteEdgeWeights.lean](FiniteEdgeWeights.lean) — acquis 187 ; 10 directives nominatives d’audit.
- [RetainedEdgeTransport.lean](RetainedEdgeTransport.lean) — acquis 187 ; 4 directives nominatives d’audit.
- [WeightedCauchyBinet.lean](WeightedCauchyBinet.lean) — acquis 187 ; 4 directives nominatives d’audit.

Voir le [registre scientifique 187](../Documentation/ETUDES/ETUDE-187-INTEGRATION.md).

## IX.J.3 — lot 189 certifié, P3 acquise

- [AugmentedColumns.lean](AugmentedColumns.lean) — 22 déclarations explicites auditées.
- [ComplementaryMinorSigns.lean](ComplementaryMinorSigns.lean) — 5 déclarations explicites auditées.
- [GroundedMinorCoordinates.lean](GroundedMinorCoordinates.lean) — 6 déclarations explicites auditées.
- [OrderedEnumerationTransport.lean](OrderedEnumerationTransport.lean) — 3 déclarations explicites auditées.
- [OrderedMinors.lean](OrderedMinors.lean) — 6 déclarations explicites auditées.
- [RootComplementSigns.lean](RootComplementSigns.lean) — 6 déclarations explicites auditées.
- [RootPairSigns.lean](RootPairSigns.lean) — 11 déclarations explicites auditées.
- [SignedComplementaryMinors.lean](SignedComplementaryMinors.lean) — 39 déclarations explicites auditées.
- [WeightedMixedCauchyBinet.lean](WeightedMixedCauchyBinet.lean) — 1 déclarations explicites auditées.

Voir le [registre scientifique 189](../Documentation/ETUDES/ETUDE-189-INTEGRATION.md) pour les résultats, hypothèses et correspondances nominatives.

## IX.J.4 — lot 190 certifié, P3 acquise

- [PrincipalMinors.lean](PrincipalMinors.lean) — 11 déclarations explicites auditées.
- [PrincipalMinorPolynomial.lean](PrincipalMinorPolynomial.lean) — 3 déclarations explicites auditées.
- [DeterminantPerturbations.lean](DeterminantPerturbations.lean) — 2 déclarations explicites auditées.
- [FinsetRestrictions.lean](FinsetRestrictions.lean) — 6 déclarations explicites auditées.
- [MixedPrincipalMinors.lean](MixedPrincipalMinors.lean) — 8 déclarations explicites auditées.

Voir le [registre scientifique 190](../Documentation/ETUDES/ETUDE-190-INTEGRATION.md) pour les résultats, hypothèses et correspondances nominatives.

## Lot 192 — Mission020

- [IntegralConformalDecomposition.lean](IntegralConformalDecomposition.lean) — Décomposition conforme entière et support fini.
- [IntegralLatticeMetric.lean](IntegralLatticeMetric.lean) — Norme quadratique, parité et minimum positif.
- [IntegralLatticeOrthogonality.lean](IntegralLatticeOrthogonality.lean) — Orthogonalité, indécomposabilité et projections supportées.

Voir le [registre scientifique 192](../Documentation/ETUDES/ETUDE-192-INTEGRATION.md).
