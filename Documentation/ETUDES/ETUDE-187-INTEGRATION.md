# Étude 187 — Registre scientifique d'intégration d'IX.J.2

Références : [étude 186](ETUDE-186-IX-J-2.md), expertise indépendante P2 et [bilan 187](../BILANS/BILAN-187.md).

Les 21 missions originales demeurent inchangées dans le laboratoire. Le présent registre retrace leur intégration dans Théorie : 170 déclarations expérimentales, 166 nouvelles déclarations explicites, quatre redondances traitées et 27 modules nouveaux.

## Correspondances déclaratives exhaustives

Les noms expérimentaux abrégés sont interprétés dans leurs espaces de noms d'origine. Les destinations officielles sont pleinement qualifiées. A désigne une intégration directe, B une adaptation, C une redondance traitée et D un auxiliaire ou certificat conservé, conformément à la classification P2.

| Mission | Déclaration expérimentale | Destination officielle | Module ou traitement | Statut |
| --- | --- | --- | --- | --- |
| Mission012A | `Theorie.Reseaux.edgeSetWeight` | `Theorie.Reseaux.edgeSetWeight` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012A | `Theorie.Reseaux.edgeSetWeight_empty` | `Theorie.Reseaux.edgeSetWeight_empty` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012A | `Theorie.Reseaux.edgeSetWeight_insert` | `Theorie.Reseaux.edgeSetWeight_insert` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012A | `Theorie.Reseaux.edgeSetWeight_one` | `Theorie.Reseaux.edgeSetWeight_one` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012A | `Theorie.Reseaux.edgeSetWeight_map` | `Theorie.Reseaux.edgeSetWeight_map` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012A | `Theorie.Reseaux.edgeSetWeight_map_embedding` | `Theorie.Reseaux.edgeSetWeight_map_embedding` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012A | `Theorie.Reseaux.Network.weightedRootedForestSum` | `Theorie.Reseaux.Network.weightedRootedForestSum` | Reseaux/WeightedForestEnumeration.lean | A |
| Mission012A | `Theorie.Reseaux.Network.weightedSpanningTreeSum` | `Theorie.Reseaux.Network.weightedSpanningTreeSum` | Reseaux/WeightedForestEnumeration.lean | A |
| Mission012A | `Theorie.Reseaux.Network.weightedSpanningTreeSum_eq_rootedForestSum` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_eq_rootedForestSum` | Reseaux/WeightedForestEnumeration.lean | A |
| Mission012A | `Theorie.Reseaux.Network.weightedRootedForestSum_one` | `Theorie.Reseaux.Network.weightedRootedForestSum_one` | Reseaux/WeightedForestEnumeration.lean | A |
| Mission012A | `Theorie.Reseaux.Network.weightedSpanningTreeSum_one` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_one` | Reseaux/WeightedForestEnumeration.lean | A |
| Mission012A | `Theorie.Reseaux.Network.weightedRootedForestSum_map` | `Theorie.Reseaux.Network.weightedRootedForestSum_map` | Reseaux/WeightedForestEnumeration.lean | A |
| Mission012A | `Theorie.Reseaux.Network.weightedSpanningTreeSum_map` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_map` | Reseaux/WeightedForestEnumeration.lean | A |
| Mission012A | `Theorie.Reseaux.Network.weightedSpanningTreeSum_root_independent` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_root_independent` | Reseaux/WeightedForestEnumeration.lean | A |
| Mission012A | `Theorie.Reseaux.sum_edgeSetWeight_map_family` | `Theorie.Reseaux.sum_edgeSetWeight_map_family` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012B | `Theorie.Reseaux.submatrix_mul_diagonal_columns` | `Theorie.Reseaux.submatrix_mul_diagonal_columns` | Fondations/WeightedCauchyBinet.lean | B |
| Mission012B | `Theorie.Reseaux.prod_subsetIndexMap_eq_edgeSetWeight` | `Theorie.Reseaux.prod_subsetIndexMap_eq_edgeSetWeight` | Fondations/WeightedCauchyBinet.lean | B |
| Mission012B | `Theorie.Reseaux.det_mul_diagonal_mul_transpose_eq_sum_indexSubsets` | `Theorie.Reseaux.det_mul_diagonal_mul_transpose_eq_sum_indexSubsets` | Fondations/WeightedCauchyBinet.lean | A |
| Mission012B | `Theorie.Reseaux.det_mul_diagonal_mul_transpose_eq_sum_gramSubsets` | `Theorie.Reseaux.det_mul_diagonal_mul_transpose_eq_sum_gramSubsets` | Fondations/WeightedCauchyBinet.lean | A |
| Mission012B | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_eq_sum_restrictEdges` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_eq_sum_restrictEdges` | Reseaux/WeightedMatrixTree.lean | A |
| Mission012B | `Theorie.Reseaux.Network.reducedLaplacian_restrictEdges_det_eq_indicator_ring` | `Theorie.Reseaux.Network.reducedLaplacian_restrictEdges_det_eq_indicator_ring` | Reseaux/WeightedMatrixTree.lean | A |
| Mission012C | `Theorie.Reseaux.Network.sum_rootedEdgeSelections_weight_eq_rootedForestSum` | `Theorie.Reseaux.Network.sum_rootedEdgeSelections_weight_eq_rootedForestSum` | Reseaux/WeightedForestEnumeration.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_eq_rootedForestSum` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_eq_rootedForestSum` | Reseaux/WeightedMatrixTree.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum` | `Theorie.Reseaux.Network.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum` | Reseaux/WeightedMatrixTree.lean | A |
| Mission012C | `Theorie.Reseaux.Network.reducedLaplacian_det_eq_rootedForestCard_ring` | `Theorie.Reseaux.Network.reducedLaplacian_det_eq_rootedForestCard_ring` | Reseaux/WeightedMatrixTree.lean | A |
| Mission012C | `Theorie.Reseaux.Network.reducedLaplacian_singleton_det_eq_spanningTreeCard_ring` | `Theorie.Reseaux.Network.reducedLaplacian_singleton_det_eq_spanningTreeCard_ring` | Reseaux/WeightedMatrixTree.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_eq_zero_of_not_reachesBoundary` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_eq_zero_of_not_reachesBoundary` | Reseaux/WeightedMatrixTree.lean | A |
| Mission012C | `Theorie.Reseaux.edgeSetWeight_nonneg` | `Theorie.Reseaux.edgeSetWeight_nonneg` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012C | `Theorie.Reseaux.edgeSetWeight_pos` | `Theorie.Reseaux.edgeSetWeight_pos` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012C | `Theorie.Reseaux.edgeSetWeight_pos_iff` | `Theorie.Reseaux.edgeSetWeight_pos_iff` | Fondations/FiniteEdgeWeights.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedRootedForestSum_nonneg` | `Theorie.Reseaux.Network.weightedRootedForestSum_nonneg` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedSpanningTreeSum_nonneg` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_nonneg` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedRootedForestSum_pos_iff_exists` | `Theorie.Reseaux.Network.weightedRootedForestSum_pos_iff_exists` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.positiveEdgeSupport` | `Theorie.Reseaux.positiveEdgeSupport` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.mem_positiveEdgeSupport` | `Theorie.Reseaux.mem_positiveEdgeSupport` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedRootedForestSum_pos_iff_positiveSupport` | `Theorie.Reseaux.Network.weightedRootedForestSum_pos_iff_positiveSupport` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedRootedForestSum_pos_iff_reachesBoundary` | `Theorie.Reseaux.Network.weightedRootedForestSum_pos_iff_reachesBoundary` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedSpanningTreeSum_pos_iff_reaches` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_pos_iff_reaches` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedSpanningTreeSum_pos_iff_positiveSupport` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_pos_iff_positiveSupport` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_nonneg` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_nonneg` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_pos_iff_reachesBoundary` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_pos_iff_reachesBoundary` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedReducedLaplacian_singleton_det_pos_iff_reaches` | `Theorie.Reseaux.Network.weightedReducedLaplacian_singleton_det_pos_iff_reaches` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_pos_iff_positiveSupport` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_pos_iff_positiveSupport` | Reseaux/WeightedForestPositivity.lean | A |
| Mission012C | `Theorie.Reseaux.Network.weightedReducedLaplacian_singleton_det_pos_iff_positiveSupport` | `Theorie.Reseaux.Network.weightedReducedLaplacian_singleton_det_pos_iff_positiveSupport` | Reseaux/WeightedForestPositivity.lean | A |
| Mission013A | `Theorie.Reseaux.Network.rootedForestPolynomial` | `Theorie.Reseaux.Network.rootedForestPolynomial` | Reseaux/ForestPolynomials.lean | A |
| Mission013A | `Theorie.Reseaux.Network.spanningTreePolynomial` | `Theorie.Reseaux.Network.spanningTreePolynomial` | Reseaux/ForestPolynomials.lean | A |
| Mission013A | `Theorie.Reseaux.Network.spanningTreePolynomial_eq_rootedForestPolynomial` | `Theorie.Reseaux.Network.spanningTreePolynomial_eq_rootedForestPolynomial` | Reseaux/ForestPolynomials.lean | A |
| Mission013A | `Theorie.Reseaux.Network.spanningTreePolynomial_root_independent` | `Theorie.Reseaux.Network.spanningTreePolynomial_root_independent` | Reseaux/ForestPolynomials.lean | A |
| Mission013A | `Theorie.Reseaux.Network.rootedForestPolynomial_eval₂` | `Theorie.Reseaux.Network.rootedForestPolynomial_eval₂` | Reseaux/ForestPolynomials.lean | A |
| Mission013A | `Theorie.Reseaux.Network.spanningTreePolynomial_eval₂` | `Theorie.Reseaux.Network.spanningTreePolynomial_eval₂` | Reseaux/ForestPolynomials.lean | A |
| Mission013A | `Theorie.Reseaux.Network.rootedForestPolynomial_eq_det` | `Theorie.Reseaux.Network.rootedForestPolynomial_eq_det` | Reseaux/ForestPolynomials.lean | A |
| Mission013A | `Theorie.Reseaux.Network.spanningTreePolynomial_eq_det` | `Theorie.Reseaux.Network.spanningTreePolynomial_eq_det` | Reseaux/ForestPolynomials.lean | A |
| Mission013B | `Theorie.Reseaux.edgeSetExponent` | `Theorie.Reseaux.edgeSetExponent` | Fondations/EdgeSetMonomials.lean | A |
| Mission013B | `Theorie.Reseaux.edgeSetExponent_apply` | `Theorie.Reseaux.edgeSetExponent_apply` | Fondations/EdgeSetMonomials.lean | A |
| Mission013B | `Theorie.Reseaux.edgeSetExponent_injective` | `Theorie.Reseaux.edgeSetExponent_injective` | Fondations/EdgeSetMonomials.lean | A |
| Mission013B | `Theorie.Reseaux.edgeSetExponent_support` | `Theorie.Reseaux.edgeSetExponent_support` | Fondations/EdgeSetMonomials.lean | A |
| Mission013B | `Theorie.Reseaux.edgeSetExponent_le_one` | `Theorie.Reseaux.edgeSetExponent_le_one` | Fondations/EdgeSetMonomials.lean | A |
| Mission013B | `Theorie.Reseaux.prod_X_eq_edgeSetMonomial` | `Theorie.Reseaux.prod_X_eq_edgeSetMonomial` | Fondations/EdgeSetMonomials.lean | A |
| Mission013B | `Theorie.Reseaux.Network.rootedForestPolynomial_eq_sum_monomial` | `Theorie.Reseaux.Network.rootedForestPolynomial_eq_sum_monomial` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013B | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_edgeSet` | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_edgeSet` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013B | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_eq_zero` | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_eq_zero` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013B | `Theorie.Reseaux.Network.mem_rootedForestPolynomial_support` | `Theorie.Reseaux.Network.mem_rootedForestPolynomial_support` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013B | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_zero_or_one` | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_zero_or_one` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.Network.spanningTreePolynomial_coeff_edgeSet` | `Theorie.Reseaux.Network.spanningTreePolynomial_coeff_edgeSet` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.Network.mem_spanningTreePolynomial_support` | `Theorie.Reseaux.Network.mem_spanningTreePolynomial_support` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.Network.rootedForestPolynomial_support_le_one` | `Theorie.Reseaux.Network.rootedForestPolynomial_support_le_one` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_eq_zero_of_one_lt` | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_eq_zero_of_one_lt` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.Network.spanningTreePolynomial_coeff_eq_zero_of_one_lt` | `Theorie.Reseaux.Network.spanningTreePolynomial_coeff_eq_zero_of_one_lt` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.Network.rootedForestPolynomial_degreeOf_le_one` | `Theorie.Reseaux.Network.rootedForestPolynomial_degreeOf_le_one` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.Network.spanningTreePolynomial_degreeOf_le_one` | `Theorie.Reseaux.Network.spanningTreePolynomial_degreeOf_le_one` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.edgeSetExponent_sum` | `Theorie.Reseaux.edgeSetExponent_sum` | Fondations/EdgeSetMonomials.lean | A |
| Mission013C | `Theorie.Reseaux.Network.rootedForestPolynomial_support_degree` | `Theorie.Reseaux.Network.rootedForestPolynomial_support_degree` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.Network.spanningTreePolynomial_support_degree` | `Theorie.Reseaux.Network.spanningTreePolynomial_support_degree` | Reseaux/ForestPolynomialCoefficients.lean | A |
| Mission013C | `Theorie.Reseaux.Network.rootedSpanningForests_notMem_of_loop` | `Theorie.Reseaux.Network.rootedSpanningForests_notMem_of_loop` | Reseaux/ForestPolynomialInvariance.lean | A |
| Mission013C | `Theorie.Reseaux.Network.rootedForestPolynomial_support_loop` | `Theorie.Reseaux.Network.rootedForestPolynomial_support_loop` | Reseaux/ForestPolynomialInvariance.lean | A |
| Mission013C | `Theorie.Reseaux.Network.rootedForestPolynomial_degreeOf_loop` | `Theorie.Reseaux.Network.rootedForestPolynomial_degreeOf_loop` | Reseaux/ForestPolynomialInvariance.lean | A |
| Mission013C | `Theorie.Reseaux.Network.spanningTreePolynomial_degreeOf_loop` | `Theorie.Reseaux.Network.spanningTreePolynomial_degreeOf_loop` | Reseaux/ForestPolynomialInvariance.lean | A |
| Mission013C | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_eq_zero_of_loop` | `Theorie.Reseaux.Network.rootedForestPolynomial_coeff_eq_zero_of_loop` | Reseaux/ForestPolynomialInvariance.lean | A |
| Mission013C | `Theorie.Reseaux.Network.rootedForestPolynomial_reorient` | `Theorie.Reseaux.Network.rootedForestPolynomial_reorient` | Reseaux/ForestPolynomialInvariance.lean | A |
| Mission013C | `Theorie.Reseaux.Network.spanningTreePolynomial_reorient` | `Theorie.Reseaux.Network.spanningTreePolynomial_reorient` | Reseaux/ForestPolynomialInvariance.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial` | `Theorie.Reseaux.Network.basisPolynomial` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.mem_edgeBases_iff_spanningForest` | `Theorie.Reseaux.Network.mem_edgeBases_iff_spanningForest` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.mem_edgeBases_iff_maximalForest` | `Theorie.Reseaux.Network.mem_edgeBases_iff_maximalForest` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_univ_eq_spanningTreePolynomial` | `Theorie.Reseaux.Network.basisPolynomial_univ_eq_spanningTreePolynomial` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_eq_sum_monomial` | `Theorie.Reseaux.Network.basisPolynomial_eq_sum_monomial` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_coeff_edgeSet` | `Theorie.Reseaux.Network.basisPolynomial_coeff_edgeSet` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_coeff_eq_zero` | `Theorie.Reseaux.Network.basisPolynomial_coeff_eq_zero` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.mem_basisPolynomial_support` | `Theorie.Reseaux.Network.mem_basisPolynomial_support` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_coeff_zero_or_one` | `Theorie.Reseaux.Network.basisPolynomial_coeff_zero_or_one` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_support_le_one` | `Theorie.Reseaux.Network.basisPolynomial_support_le_one` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_degreeOf_le_one` | `Theorie.Reseaux.Network.basisPolynomial_degreeOf_le_one` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_support_degree` | `Theorie.Reseaux.Network.basisPolynomial_support_degree` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_eval₂` | `Theorie.Reseaux.Network.basisPolynomial_eval₂` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_eval₂_one` | `Theorie.Reseaux.Network.basisPolynomial_eval₂_one` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_eval₂_one_eq_tutteValue` | `Theorie.Reseaux.Network.basisPolynomial_eval₂_one_eq_tutteValue` | Graphes/BasisPolynomial.lean | A |
| Mission014A | `Theorie.Reseaux.Network.basisPolynomial_eval₂_one_eq_restrictEdges_tutteValue` | `Theorie.Reseaux.Network.basisPolynomial_eval₂_one_eq_restrictEdges_tutteValue` | Graphes/BasisPolynomial.lean | A |
| Mission014B | `Theorie.Reseaux.retainedEdgeEmbedding` | `Theorie.Reseaux.retainedEdgeEmbedding` | Fondations/RetainedEdgeTransport.lean | B |
| Mission014B | `Theorie.Reseaux.retainedEdgeEmbedding_map_eq_image` | `Finset.map_eq_image` | Mathlib ; égalité définitionnelle locale | C |
| Mission014B | `Theorie.Reseaux.retainedEdgeEmbedding_map_subset` | `Theorie.Reseaux.retainedEdgeEmbedding_map_subset` | Fondations/RetainedEdgeTransport.lean | D |
| Mission014B | `Theorie.Reseaux.exists_retainedEdgeEmbedding_map` | `Theorie.Reseaux.exists_retainedEdgeEmbedding_map` | Fondations/RetainedEdgeTransport.lean | D |
| Mission014B | `Theorie.Reseaux.Network.restrictEdges_isEdgeBasis_iff` | `Theorie.Reseaux.Network.restrictEdges_isEdgeBasis_iff` | Graphes/EdgeBasisMinors.lean | A |
| Mission014B | `Theorie.Reseaux.Network.deleteEdge_isEdgeBasis_iff` | `Theorie.Reseaux.Network.deleteEdge_isEdgeBasis_iff` | Graphes/EdgeBasisMinors.lean | A |
| Mission014B | `Theorie.Reseaux.retainedEdgeEmbedding_map_notMem` | `Theorie.Reseaux.retainedEdgeEmbedding_map_notMem` | Fondations/RetainedEdgeTransport.lean | D |
| Mission014B | `Theorie.Reseaux.Network.contractEdge_isEdgeBasis_iff` | `Theorie.Reseaux.Network.contractEdge_isEdgeBasis_iff` | Graphes/EdgeBasisMinors.lean | A |
| Mission014B | `Theorie.Reseaux.Network.isEdgeBasis_notMem_of_loop` | `Theorie.Reseaux.Network.isEdgeBasis_notMem_of_loop` | Graphes/EdgeBasisMinors.lean | A |
| Mission014B | `Theorie.Reseaux.Network.isEdgeBasis_mem_of_coloop` | `Theorie.Reseaux.Network.isEdgeBasis_mem_of_coloop` | Graphes/EdgeBasisMinors.lean | B |
| Mission014C | `Theorie.Reseaux.rename_edgeSetWeight` | `Theorie.Reseaux.rename_edgeSetWeight` | Fondations/EdgeSetMonomialTransport.lean | D |
| Mission014C | `Theorie.Reseaux.Network.basisPolynomial_restrictEdges_rename` | `Theorie.Reseaux.Network.basisPolynomial_restrictEdges_rename` | Graphes/BasisPolynomialMinors.lean | A |
| Mission014C | `Theorie.Reseaux.Network.basisPolynomial_deleteEdge_rename` | `Theorie.Reseaux.Network.basisPolynomial_deleteEdge_rename` | Graphes/BasisPolynomialMinors.lean | A |
| Mission014C | `Theorie.Reseaux.Network.basisPolynomial_contractEdge_rename` | `Theorie.Reseaux.Network.basisPolynomial_contractEdge_rename` | Graphes/BasisPolynomialMinors.lean | A |
| Mission014C | `Theorie.Reseaux.Network.basisPolynomial_ordinary` | `Theorie.Reseaux.Network.basisPolynomial_ordinary` | Graphes/BasisPolynomialMinors.lean | A |
| Mission014C | `Theorie.Reseaux.Network.basisPolynomial_loop` | `Theorie.Reseaux.Network.basisPolynomial_loop` | Graphes/BasisPolynomialMinors.lean | A |
| Mission014C | `Theorie.Reseaux.Network.basisPolynomial_bridge` | `Theorie.Reseaux.Network.basisPolynomial_bridge` | Graphes/BasisPolynomialMinors.lean | A |
| Mission015A | `Theorie.det_add_diagonal_eq_sum_principalMinors` | `Theorie.det_add_diagonal_eq_sum_principalMinors` | Fondations/DiagonalDeterminant.lean | A |
| Mission015B | `Theorie.Reseaux.Network.weightedAllRootedForestSum` | `Theorie.Reseaux.Network.weightedAllRootedForestSum` | Reseaux/WeightedMatrixForest.lean | A |
| Mission015B | `Theorie.Reseaux.Network.weightedAllRootedForestSum_eq_sum` | `Theorie.Reseaux.Network.weightedAllRootedForestSum_eq_sum` | Reseaux/WeightedMatrixForest.lean | A |
| Mission015B | `Theorie.Reseaux.Network.weightedAllRootedForestSum_map` | `Theorie.Reseaux.Network.weightedAllRootedForestSum_map` | Reseaux/WeightedMatrixForest.lean | A |
| Mission015B | `Theorie.Reseaux.Network.weightedLaplacian_add_diagonal_det_eq_allRootedForestSum` | `Theorie.Reseaux.Network.weightedLaplacian_add_diagonal_det_eq_allRootedForestSum` | Reseaux/WeightedMatrixForest.lean | A |
| Mission015B | `Theorie.Reseaux.Network.one_add_weightedLaplacian_det_eq_sum_rootedForestSums` | `Theorie.Reseaux.Network.one_add_weightedLaplacian_det_eq_sum_rootedForestSums` | Reseaux/WeightedMatrixForest.lean | A |
| Mission015C | `Theorie.Reseaux.Network.allRootedForestPolynomial` | `Theorie.Reseaux.Network.allRootedForestPolynomial` | Reseaux/JointForestPolynomial.lean | A |
| Mission015C | `Theorie.Reseaux.Network.allRootedForestPolynomial_eval₂` | `Theorie.Reseaux.Network.allRootedForestPolynomial_eval₂` | Reseaux/JointForestPolynomial.lean | A |
| Mission015C | `Theorie.Reseaux.Network.allRootedForestPolynomial_eq_det` | `Theorie.Reseaux.Network.allRootedForestPolynomial_eq_det` | Reseaux/JointForestPolynomial.lean | A |
| Mission015D | `Theorie.Reseaux.Network.rootCount_det_eq_sum` | `Theorie.Reseaux.Network.weightedLaplacian_add_X_diagonal_det_eq_sum_rootCount` | Reseaux/ForestRootCount.lean | B |
| Mission015D | `Theorie.Reseaux.Network.rootCount_det_coeff` | `Theorie.Reseaux.Network.weightedLaplacian_add_X_diagonal_det_coeff` | Reseaux/ForestRootCount.lean | B |
| Mission015D | `Theorie.Reseaux.Network.rootCount_X_smul_one_add_coeff` | `Theorie.Reseaux.Network.X_smul_one_add_weightedLaplacian_det_coeff` | Reseaux/ForestRootCount.lean | B |
| Mission016A | `Network.weightedReducedDet_singleton_eq_of_unitPotential` | `Theorie.Reseaux.Network.weightedReducedDet_singleton_eq_of_unitPotential` | Reseaux/WeightedEffectiveDeterminants.lean | A |
| Mission016B | `Network.weightedReducedDet_singleton_eq_conductance_mul` | `Theorie.Reseaux.Network.weightedReducedDet_singleton_eq_conductance_mul` | Reseaux/WeightedEffectiveDeterminants.lean | A |
| Mission016B | `Network.weightedEffectiveConductance_eq_tree_div_forest` | `Theorie.Reseaux.Network.weightedEffectiveConductance_eq_tree_div_forest` | Reseaux/WeightedEffectiveForestRatios.lean | A |
| Mission016B | `Network.weightedSpanningTreeSum_pos_of_connected_poles` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_pos_of_connected_poles` | Reseaux/WeightedEffectiveForestRatios.lean | A |
| Mission016B | `Network.weightedEffectiveResistance_eq_forest_div_tree` | `Theorie.Reseaux.Network.weightedEffectiveResistance_eq_forest_div_tree` | Reseaux/WeightedEffectiveForestRatios.lean | A |
| Mission016B | `Network.effectiveConductance_eq_treeCard_div_forestCard` | `Theorie.Reseaux.Network.effectiveConductance_eq_tree_forest_ratio` | Reseaux/ForestEnumeration.lean ; certificat dans Certification/WeightedSeriesMixed.lean | C |
| Mission016B | `Network.effectiveResistance_eq_forestCard_div_treeCard` | `Theorie.Reseaux.Network.effectiveResistance_eq_forest_tree_ratio` | Reseaux/ForestEnumeration.lean ; certificat dans Certification/WeightedSeriesMixed.lean | C |
| Mission016C | `Network.mem_rootedSpanningForests_iff_insert_mem_spanningTrees` | `Theorie.Reseaux.Network.mem_rootedSpanningForests_iff_insert_mem_spanningTrees` | Reseaux/WeightedTreeEdgeEnumeration.lean | A |
| Mission016D | `Network.notMem_of_mem_twoRootForest` | `Theorie.Reseaux.Network.notMem_of_mem_twoRootForest` | Reseaux/WeightedTreeEdgeEnumeration.lean | A |
| Mission016D | `Network.sum_weightedSpanningTrees_containing_eq_mul_forest` | `Theorie.Reseaux.Network.sum_weightedSpanningTrees_containing_eq_mul_forest` | Reseaux/WeightedTreeEdgeEnumeration.lean | A |
| Mission016D | `Network.sum_weightedSpanningTrees_containing_eq_resistance` | `Theorie.Reseaux.Network.sum_weightedSpanningTrees_containing_eq_resistance` | Reseaux/WeightedTreeEdgeResistance.lean | A |
| Mission016E | `series_weightedTreeSum` | `Theorie.Reseaux.Elementary.series_weightedTreeSum` | Certification/WeightedSeriesMixed.lean | D |
| Mission016E | `series_weightedForestSum` | `Theorie.Reseaux.Elementary.series_weightedForestSum` | Certification/WeightedSeriesMixed.lean | D |
| Mission016E | `series_symbolic_positive` | `Theorie.Reseaux.Elementary.series_symbolic_positive` | Certification/WeightedSeriesMixed.lean | D |
| Mission016E | `series_symbolic_conductance` | `Theorie.Reseaux.Elementary.series_symbolic_conductance` | Certification/WeightedSeriesMixed.lean | D |
| Mission016E | `series_symbolic_resistance` | `Theorie.Reseaux.Elementary.series_symbolic_resistance` | Certification/WeightedSeriesMixed.lean | D |
| Mission016E | `series_symbolic_regression` | `Theorie.Reseaux.Elementary.series_symbolic_regression` | Certification/WeightedSeriesMixed.lean | D |
| Mission016E | `mixed_treePolynomial` | `Theorie.Reseaux.Elementary.mixed_treePolynomial` | Certification/WeightedSeriesMixed.lean | D |
| Mission016E | `mixed_forestPolynomial` | `Theorie.Reseaux.Elementary.mixed_forestPolynomial` | Certification/WeightedSeriesMixed.lean | D |
| Mission016E | `mixed_treePolynomial_loop` | `Theorie.Reseaux.Elementary.mixed_treePolynomial_loop` | Certification/WeightedSeriesMixed.lean | D |
| Mission016F | `triangle_weightedTreeSum` | `Theorie.Reseaux.Elementary.triangle_weightedTreeSum` | Certification/WeightedTriangle.lean | D |
| Mission016F | `triangle_treePolynomial` | `Theorie.Reseaux.Elementary.triangle_treePolynomial` | Certification/WeightedTriangle.lean | D |
| Mission016F | `triangle_treePolynomial_homogeneous` | `Theorie.Reseaux.Elementary.triangle_treePolynomial_homogeneous` | Certification/WeightedTriangle.lean | D |
| Mission016F | `triangle_treePolynomial_coeff` | `Theorie.Reseaux.Elementary.triangle_treePolynomial_coeff` | Certification/WeightedTriangle.lean | D |
| Mission016F | `triangle_reaches_bottom` | `Theorie.Reseaux.Elementary.triangle_reaches_bottom` | Certification/WeightedTriangle.lean | D |
| Mission016F | `triangle_treePolynomial_delete_contract` | `Theorie.Reseaux.Elementary.triangle_treePolynomial_delete_contract` | Certification/WeightedTriangle.lean | D |
| Mission016G | `twoComponentNetwork` | `Theorie.Reseaux.Elementary.twoComponentNetwork` | Certification/WeightedDisconnected.lean | D |
| Mission016G | `twoComponent_weightedTreeSum` | `Theorie.Reseaux.Elementary.twoComponent_weightedTreeSum` | Certification/WeightedDisconnected.lean | D |
| Mission016G | `twoComponent_weightedForestSum` | `Theorie.Reseaux.Elementary.twoComponent_weightedForestSum` | Certification/WeightedDisconnected.lean | D |
| Mission016G | `twoComponent_bridge` | `Theorie.Reseaux.Elementary.twoComponent_bridge` | Certification/WeightedDisconnected.lean | D |
| Mission016G | `twoComponent_univ_forest` | `Theorie.Reseaux.Elementary.twoComponent_univ_forest` | Certification/WeightedDisconnected.lean | D |
| Mission016G | `twoComponent_edgeBases` | `Theorie.Reseaux.Elementary.twoComponent_edgeBases` | Certification/WeightedDisconnected.lean | D |
| Mission016G | `twoComponent_basisPolynomial` | `Theorie.Reseaux.Elementary.twoComponent_basisPolynomial` | Certification/WeightedDisconnected.lean | D |
| Mission016G | `twoComponent_treePolynomial` | `Theorie.Reseaux.Elementary.twoComponent_treePolynomial` | Certification/WeightedDisconnected.lean | D |
| Mission016G | `twoComponent_forestPolynomial` | `Theorie.Reseaux.Elementary.twoComponent_forestPolynomial` | Certification/WeightedDisconnected.lean | D |
| Mission016H | `Network.rootedSpanningForests_fullBoundary` | `Theorie.Reseaux.Network.rootedSpanningForests_fullBoundary` | Reseaux/WeightedForestBoundaryCases.lean | A |
| Mission016H | `edgeSetWeight_empty_regression` | `Theorie.Reseaux.edgeSetWeight_empty` | Fondations/FiniteEdgeWeights.lean | C |
| Mission016H | `Network.weightedReducedLaplacian_det_fullBoundary` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_fullBoundary` | Reseaux/WeightedForestBoundaryCases.lean | A |
| Mission016H | `Network.weightedRootedForestSum_fullBoundary` | `Theorie.Reseaux.Network.weightedRootedForestSum_fullBoundary` | Reseaux/WeightedForestBoundaryCases.lean | A |
| Mission016H | `Network.weightedRootedForestSum_emptyVertices` | `Theorie.Reseaux.Network.weightedRootedForestSum_emptyVertices` | Reseaux/WeightedForestBoundaryCases.lean | A |
| Mission016H | `Network.rootedSpanningForests_emptyBoundary` | `Theorie.Reseaux.Network.rootedSpanningForests_emptyBoundary` | Reseaux/WeightedForestBoundaryCases.lean | A |
| Mission016H | `Network.weightedRootedForestSum_emptyBoundary` | `Theorie.Reseaux.Network.weightedRootedForestSum_emptyBoundary` | Reseaux/WeightedForestBoundaryCases.lean | A |
| Mission016H | `Network.weightedSpanningTreeSum_singleVertex` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_singleVertex` | Reseaux/WeightedForestBoundaryCases.lean | A |
| Mission016H | `Elementary.series_zeroBridge_sums` | `Theorie.Reseaux.Elementary.series_zeroBridge_sums` | Certification/WeightedZeroBridge.lean | D |
| Mission016H | `Elementary.series_zeroBridge_support_not_connected` | `Theorie.Reseaux.Elementary.series_zeroBridge_support_not_connected` | Certification/WeightedZeroBridge.lean | D |

Total : 170 correspondances, dont 7 adaptations B et 4 redondances C.

## Classification définitive P2

A : 129 ; B : 7 ; C : 4 ; D : 30 ; E : 0. Total : 170.

## Justification des adaptations B

- submatrix_mul_diagonal_columns et prod_subsetIndexMap_eq_edgeSetWeight : généralisation au semi-anneau commutatif ; les identités déterminantales conservent leurs hypothèses nécessaires.
- retainedEdgeEmbedding : harmonisation avec Function.Embedding.subtype.
- isEdgeBasis_mem_of_coloop : conservation de la terminologie de coloop pour le résultat abstrait de rang ; le terme pont est réservé à son application graphique.
- Les trois résultats rootCount de Mission015D sont renommés pour expliciter leur contenu déterminantal, sans affaiblissement scientifique.

## Justification des redondances C

- retainedEdgeEmbedding_map_eq_image : réutilisation de Finset.map_eq_image et égalité définitionnelle locale.
- Les deux rapports électriques non pondérés : réutilisation des théorèmes historiques, avec conservation des deux démonstrations anonymes G4 dans WeightedSeriesMixed.
- edgeSetWeight_empty_regression : réutilisation de edgeSetWeight_empty.

## Préservation des déclarations D

Les quatre auxiliaires de transport et les 26 déclarations de certification sont conservés. Aucun résultat de catégorie E.

## Couverture des 45 objectifs scientifiques

Correspondance avec le programme approuvé de l’étude 186. Les noms courts renvoient aux déclarations qualifiées du registre précédent.

| Objectif | Résultat intégré | Déclarations principales |
| --- | --- | --- |
| A1 | Poids multiplicatif, vide et insertion | edgeSetWeight, edgeSetWeight_empty, edgeSetWeight_insert |
| A2 | Sommes sur les familles historiques | weightedRootedForestSum, weightedSpanningTreeSum |
| A3 | Spécialisation unitaire | weightedRootedForestSum_one, weightedSpanningTreeSum_one |
| A4 | Morphismes et transports | edgeSetWeight_map, edgeSetWeight_map_embedding, weightedRootedForestSum_map, weightedSpanningTreeSum_map, sum_edgeSetWeight_map_family |
| A5 | Indépendance de la racine | weightedSpanningTreeSum_root_independent |
| B1 | Colonnes et diagonale | submatrix_mul_diagonal_columns, prod_subsetIndexMap_eq_edgeSetWeight |
| B2 | Cauchy–Binet pondéré | det_mul_diagonal_mul_transpose_eq_sum_indexSubsets |
| B3 | Déterminants de Gram | det_mul_diagonal_mul_transpose_eq_sum_gramSubsets |
| B4 | Incidence réduite | weightedReducedLaplacian_det_eq_sum_restrictEdges |
| B5 | Indicateurs dans un anneau commutatif | reducedLaplacian_restrictEdges_det_eq_indicator_ring |
| C1 | Kirchhoff pondéré, frontière quelconque | sum_rootedEdgeSelections_weight_eq_rootedForestSum, weightedReducedLaplacian_det_eq_rootedForestSum |
| C2 | Matrice-arbre pondérée | weightedReducedLaplacian_singleton_det_eq_spanningTreeSum |
| C3 | Théorèmes unitaires | reducedLaplacian_det_eq_rootedForestCard_ring, reducedLaplacian_singleton_det_eq_spanningTreeCard_ring |
| C4 | Nullité sans accès à la frontière | weightedReducedLaplacian_det_eq_zero_of_not_reachesBoundary |
| C5 | Non-négativité | weightedRootedForestSum_nonneg, weightedSpanningTreeSum_nonneg, weightedReducedLaplacian_det_nonneg |
| C6 | Positivité et accessibilité sous poids strictement positifs | weightedRootedForestSum_pos_iff_reachesBoundary, weightedSpanningTreeSum_pos_iff_reaches, weightedReducedLaplacian_det_pos_iff_reachesBoundary, weightedReducedLaplacian_singleton_det_pos_iff_reaches |
| C7 | Support strictement positif | positiveEdgeSupport, weightedRootedForestSum_pos_iff_positiveSupport, weightedSpanningTreeSum_pos_iff_positiveSupport, weightedReducedLaplacian_det_pos_iff_positiveSupport, weightedReducedLaplacian_singleton_det_pos_iff_positiveSupport |
| D1 | Polynômes des forêts et arbres | rootedForestPolynomial, spanningTreePolynomial, spanningTreePolynomial_eq_rootedForestPolynomial |
| D2 | Évaluation | rootedForestPolynomial_eval₂, spanningTreePolynomial_eval₂ |
| D3 | Identités déterminantales | rootedForestPolynomial_eq_det, spanningTreePolynomial_eq_det |
| D4 | Coefficients exacts | rootedForestPolynomial_coeff_edgeSet, rootedForestPolynomial_coeff_eq_zero, rootedForestPolynomial_coeff_zero_or_one, spanningTreePolynomial_coeff_edgeSet |
| D5 | Multiaffinité et homogénéité des monômes présents | rootedForestPolynomial_degreeOf_le_one, spanningTreePolynomial_degreeOf_le_one, rootedForestPolynomial_support_degree, spanningTreePolynomial_support_degree |
| D6 | Boucles et réorientation | rootedForestPolynomial_degreeOf_loop, spanningTreePolynomial_degreeOf_loop, rootedForestPolynomial_reorient, spanningTreePolynomial_reorient |
| E1 | Polynôme des bases | basisPolynomial |
| E2 | Forêts couvrantes maximales | mem_edgeBases_iff_spanningForest, mem_edgeBases_iff_maximalForest |
| E3 | Cas connexe | basisPolynomial_univ_eq_spanningTreePolynomial |
| E4 | Coefficients, multiaffinité et rang | basisPolynomial_coeff_edgeSet, basisPolynomial_coeff_eq_zero, basisPolynomial_coeff_zero_or_one, basisPolynomial_degreeOf_le_one, basisPolynomial_support_degree |
| E5 | Évaluation unitaire et Tutte | basisPolynomial_eval₂_one, basisPolynomial_eval₂_one_eq_tutteValue, basisPolynomial_eval₂_one_eq_restrictEdges_tutteValue |
| E6 | Suppression-contraction, boucle et coloop | basisPolynomial_restrictEdges_rename, basisPolynomial_deleteEdge_rename, basisPolynomial_contractEdge_rename, basisPolynomial_ordinary, basisPolynomial_loop, basisPolynomial_bridge |
| F1 | Sommes sur les choix distincts de racines | weightedAllRootedForestSum, weightedAllRootedForestSum_eq_sum |
| F2 | Développement diagonal général | det_add_diagonal_eq_sum_principalMinors |
| F3 | Théorème pondéré des forêts matricielles | weightedLaplacian_add_diagonal_det_eq_allRootedForestSum |
| F4 | Polynôme conjoint arêtes-racines | allRootedForestPolynomial, allRootedForestPolynomial_eval₂, allRootedForestPolynomial_eq_det |
| F5 | Spécialisation diagonale unitaire | one_add_weightedLaplacian_det_eq_sum_rootedForestSums |
| F6 | Coefficients selon le nombre de racines | weightedLaplacian_add_X_diagonal_det_eq_sum_rootCount, weightedLaplacian_add_X_diagonal_det_coeff, X_smul_one_add_weightedLaplacian_det_coeff |
| G1 | Identité déterminantale électrique | weightedReducedDet_singleton_eq_of_unitPotential, weightedReducedDet_singleton_eq_conductance_mul |
| G2 | Rapport de conductance pondéré | weightedEffectiveConductance_eq_tree_div_forest |
| G3 | Rapport de résistance pondéré | weightedSpanningTreeSum_pos_of_connected_poles, weightedEffectiveResistance_eq_forest_div_tree |
| G4 | Compatibilité unitaire | effectiveConductance_eq_tree_forest_ratio, effectiveResistance_eq_forest_tree_ratio ; deux certificats anonymes WeightedSeriesMixed |
| G5 | Somme des arbres contenant une arête non bouclée | mem_rootedSpanningForests_iff_insert_mem_spanningTrees, notMem_of_mem_twoRootForest, sum_weightedSpanningTrees_containing_eq_mul_forest, sum_weightedSpanningTrees_containing_eq_resistance |
| H1 | Série symbolique et régression 2,3 | series_weightedTreeSum, series_weightedForestSum, series_symbolic_positive, series_symbolic_conductance, series_symbolic_resistance, series_symbolic_regression |
| H2 | Parallèles opposées et boucle | mixed_treePolynomial, mixed_forestPolynomial, mixed_treePolynomial_loop |
| H3 | Triangle | triangle_weightedTreeSum, triangle_treePolynomial, triangle_treePolynomial_homogeneous, triangle_treePolynomial_coeff, triangle_reaches_bottom, triangle_treePolynomial_delete_contract |
| H4 | Deux composantes, exactement une racine dans chacune pour la forêt considérée | twoComponentNetwork, twoComponent_weightedTreeSum, twoComponent_weightedForestSum, twoComponent_bridge, twoComponent_univ_forest, twoComponent_edgeBases, twoComponent_basisPolynomial, twoComponent_treePolynomial, twoComponent_forestPolynomial |
| H5 | Cas limites et séparatrice de poids nul | rootedSpanningForests_fullBoundary, weightedReducedLaplacian_det_fullBoundary, weightedRootedForestSum_fullBoundary, weightedRootedForestSum_emptyVertices, rootedSpanningForests_emptyBoundary, weightedRootedForestSum_emptyBoundary, weightedSpanningTreeSum_singleVertex, edgeSetWeight_empty, series_zeroBridge_sums, series_zeroBridge_support_not_connected |

## Invariants scientifiques

Les familles historiques, les vrais mineurs et les transports explicites sont conservés. Les sommes génériques restent définies sur les semi-anneaux commutatifs et les identités déterminantales sur les anneaux commutatifs. Les résultats de positivité distinguent poids strictement positifs et support positif de poids non négatifs. Les polynômes de bases ne sont pas assimilés aux polynômes des arbres en situation non connexe. Les coefficients sont exacts ; l’homogénéité concerne les monômes présents. Les choix de racines sont comptés distinctement. Les rapports électriques préservent les hypothèses globales d’accessibilité et, lorsque nécessaire, de connexité des pôles. H4 exige exactement une racine par composante. H5 ne définit aucune résistance physique pour les conductances nulles.

Couverture : A 5/5 ; B 5/5 ; C 7/7 ; D 6/6 ; E 6/6 ; F 6/6 ; G 5/5 ; H 5/5. Total : 45/45.
