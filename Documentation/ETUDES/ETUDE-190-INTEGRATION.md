# Étude 190 — Intégration de Mission018 — IX.J.4

## 1. Périmètre et statut

Théorème de transfert de courant de Burton–Pemantle. P1, P2 et P3 acquis ; intégration scientifique certifiée le 19 décembre 2026 ; P3 et autorisation distincte de publication acquises le 19 décembre 2026.

Référence scientifique antérieure : lot 189. Étude préparatoire : [étude 188](ETUDE-188-IX-J-3-4.md). Mission018 : 37 modules expérimentaux, 13 définitions, 169 théorèmes et 39 objectifs scientifiques.

## 2. Classification expérimentale P2 et décisions d’intégration

Le rapport P2 annonce les effectifs A112/B15/C10/D45/E0. Le décompte de ses lignes nominatives établit A114/B13/C10/D45/E0. Le total de 182 est inchangé. Le présent registre reprend les classes nominatives originales, sans reclassement rétrospectif.

La classification P2 ne détermine pas automatiquement le traitement officiel. L’intégration retient 172 déclarations (12 définitions et 160 théorèmes) dans 19 modules ; dix déclarations sont remplacées par réutilisation effective.

## 3. Registre nominatif exhaustif

Les identifiants expérimentaux sont reproduits tels que sélectionnés par les directives d’audit du laboratoire ; les identifiants intégrés sont pleinement qualifiés. Les correspondances sont établies sans collision des identifiants terminaux.

| Module expérimental | Identifiant expérimental | Classe P2 | Traitement | Module de destination ou origine | Identifiant officiel ou réutilisé |
|---|---|:---:|---|---|---|
| `Mission018A` | `Network.currentTransferMatrix` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.currentTransferMatrix` |
| `Mission018A` | `Network.currentTransferMatrix_apply` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.currentTransferMatrix_apply` |
| `Mission018A` | `Network.currentTransferMatrix_eq_diagonal_mul` | C | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.currentTransferMatrix_eq_diagonal_mul` |
| `Mission018A` | `Network.currentTransferMatrix_eq_weightedCurrentTransfer` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.currentTransferMatrix_eq_weightedCurrentTransfer` |
| `Mission018A` | `Network.currentTransferMatrix_ground_independent` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.currentTransferMatrix_ground_independent` |
| `Mission018A` | `Network.currentTransferMatrix_reciprocity` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.currentTransferMatrix_reciprocity` |
| `Mission018A` | `Network.potentialTransferMatrix` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.potentialTransferMatrix` |
| `Mission018A` | `Network.potentialTransferMatrix_apply` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.potentialTransferMatrix_apply` |
| `Mission018A` | `Network.potentialTransferMatrix_ground_independent` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.potentialTransferMatrix_ground_independent` |
| `Mission018A` | `Network.potentialTransferMatrix_transpose` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.potentialTransferMatrix_transpose` |
| `Mission018AA` | `Reseaux.Network.weightedSpanningTreeMixedSum_div_eq_mixedDet` | A | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_div_eq_mixedDet` |
| `Mission018AA` | `transfer_mixedDet_eq_sum_minors` | B | Intégrée | `Fondations.MixedPrincipalMinors` | `Theorie.transfer_mixedDet_eq_sum_minors` |
| `Mission018AB` | `Reseaux.Network.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet` | A | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet` |
| `Mission018AB` | `Reseaux.Network.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet_of_pos` | A | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet_of_pos` |
| `Mission018AB` | `transfer_exclusionDet_eq_sum_minors` | B | Intégrée | `Fondations.MixedPrincipalMinors` | `Theorie.transfer_exclusionDet_eq_sum_minors` |
| `Mission018AC` | `transferSeries_currentTransferMatrix_identity` | A | Intégrée | `Exemples.TransferSeries` | `Theorie.Reseaux.Elementary.transferSeries_currentTransferMatrix_identity` |
| `Mission018AC` | `transferSeries_incidence_injective` | D | Intégrée | `Exemples.TransferSeries` | `Theorie.Reseaux.Elementary.transferSeries_incidence_injective` |
| `Mission018AC` | `transferSeries_reaches` | D | Intégrée | `Exemples.TransferSeries` | `Theorie.Reseaux.Elementary.transferSeries_reaches` |
| `Mission018AD` | `transferMixed_currentMatrix` | A | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_currentMatrix` |
| `Mission018AD` | `transferMixed_currentMatrix_not_symmetric` | A | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_currentMatrix_not_symmetric` |
| `Mission018AD` | `transferMixed_potentialMatrix` | A | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_potentialMatrix` |
| `Mission018AD` | `transferMixed_potential_zero_zero` | D | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_potential_zero_zero` |
| `Mission018AD` | `transferMixed_reaches` | D | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_reaches` |
| `Mission018AE` | `transferMixed_symmetricMatrix` | A | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix` |
| `Mission018AE` | `transferMixed_symmetricMatrix_idempotent` | A | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_idempotent` |
| `Mission018AE` | `transferMixed_symmetricMatrix_parallel_minor` | A | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_parallel_minor` |
| `Mission018AE` | `transferMixed_symmetricMatrix_singleton_minors` | A | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_singleton_minors` |
| `Mission018AE` | `transferMixed_symmetricMatrix_transpose` | A | Intégrée | `Exemples.TransferMixed` | `Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_transpose` |
| `Mission018AF` | `transferTriangleLeft` | D | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangleLeft` |
| `Mission018AF` | `transferTriangleNetwork` | B | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangleNetwork` |
| `Mission018AF` | `transferTrianglePolar` | D | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTrianglePolar` |
| `Mission018AF` | `transferTriangleRight` | D | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangleRight` |
| `Mission018AF` | `transferTriangle_edges` | D | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_edges` |
| `Mission018AF` | `transferTriangle_pair_reaches` | D | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_pair_reaches` |
| `Mission018AF` | `transferTriangle_tree_count` | C | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_tree_count` |
| `Mission018AG` | `transferTriangle_pair_mem_spanningTrees` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_pair_mem_spanningTrees` |
| `Mission018AG` | `transferTriangle_spanningTrees_eq` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_spanningTrees_eq` |
| `Mission018AH` | `transferTriangle_containing_pair` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_containing_pair` |
| `Mission018AH` | `transferTriangle_weightedSpanningTreeSum` | C | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_weightedSpanningTreeSum` |
| `Mission018AI` | `transferTriangle_reaches` | C | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_reaches` |
| `Mission018AI` | `transferTriangle_weightedSpanningTreeSum_pos` | D | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_weightedSpanningTreeSum_pos` |
| `Mission018AI` | `transferTriangle_weighted_pair_minor` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_weighted_pair_minor` |
| `Mission018AI` | `transferTriangle_weighted_pair_symmetric_minor` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_weighted_pair_symmetric_minor` |
| `Mission018AJ` | `transferTriangle_unit_empty_minor` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_unit_empty_minor` |
| `Mission018AJ` | `transferTriangle_unit_full_minor` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_unit_full_minor` |
| `Mission018AJ` | `transferTriangle_unit_full_sum` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_unit_full_sum` |
| `Mission018AJ` | `transferTriangle_unit_pair_minor` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_unit_pair_minor` |
| `Mission018AJ` | `transferTriangle_unit_singleton_minor` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_unit_singleton_minor` |
| `Mission018AJ` | `transferTriangle_unit_singleton_sum` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_unit_singleton_sum` |
| `Mission018AJ` | `transferTriangle_unit_total` | C | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_unit_total` |
| `Mission018AK` | `transferTriangle_mixed_determinant` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_mixed_determinant` |
| `Mission018AK` | `transferTriangle_mixed_filter` | D | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_mixed_filter` |
| `Mission018AK` | `transferTriangle_mixed_proportion` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_mixed_proportion` |
| `Mission018AK` | `transferTriangle_mixed_sum` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_mixed_sum` |
| `Mission018AK` | `transferTriangle_unit_mixed_proportion` | A | Intégrée | `Exemples.TransferTriangle` | `Theorie.Reseaux.Elementary.transferTriangle_unit_mixed_proportion` |
| `Mission018B` | `Network.currentTransferMatrix_idempotent` | A | Intégrée | `Reseaux.CurrentTransferProjection` | `Theorie.Reseaux.Network.currentTransferMatrix_idempotent` |
| `Mission018B` | `Network.currentTransferMatrix_reorient` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.currentTransferMatrix_reorient` |
| `Mission018B` | `Network.potentialTransferMatrix_reorient` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.potentialTransferMatrix_reorient` |
| `Mission018B` | `Network.reducedIncidence_mul_currentTransferMatrix` | A | Intégrée | `Reseaux.CurrentTransferProjection` | `Theorie.Reseaux.Network.reducedIncidence_mul_currentTransferMatrix` |
| `Mission018B` | `Network.reducedIncidence_reorient_eq_mul_sign` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.Network.reducedIncidence_reorient_eq_mul_sign` |
| `Mission018B` | `transferOrientationSign` | A | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.transferOrientationSign` |
| `Mission018B` | `transferOrientationSign_sq` | D | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.transferOrientationSign_sq` |
| `Mission018B` | `transferOrientationSign_transpose` | D | Intégrée | `Reseaux.TransferMatrices` | `Theorie.Reseaux.transferOrientationSign_transpose` |
| `Mission018C` | `Network.currentTransferMatrix_complement_idempotent` | A | Intégrée | `Reseaux.CurrentTransferProjection` | `Theorie.Reseaux.Network.currentTransferMatrix_complement_idempotent` |
| `Mission018C` | `Network.currentTransferMatrix_complement_range_eq_cycleSpace` | A | Intégrée | `Reseaux.CurrentTransferProjection` | `Theorie.Reseaux.Network.currentTransferMatrix_complement_range_eq_cycleSpace` |
| `Mission018C` | `Network.currentTransferMatrix_ker_eq_cycleSpace` | A | Intégrée | `Reseaux.CurrentTransferProjection` | `Theorie.Reseaux.Network.currentTransferMatrix_ker_eq_cycleSpace` |
| `Mission018C` | `Network.incidence_mulVec_currentTransferMatrix` | A | Intégrée | `Reseaux.CurrentTransferProjection` | `Theorie.Reseaux.Network.incidence_mulVec_currentTransferMatrix` |
| `Mission018C` | `Network.reducedIncidence_mulVec_eq_zero_iff_full` | A | Intégrée | `Graphes.ReducedIncidenceSpaces` | `Theorie.Reseaux.Network.reducedIncidence_mulVec_eq_zero_iff_full` |
| `Mission018D` | `Network.currentTransferMatrix_range_eq_weightedCutSpace` | A | Intégrée | `Reseaux.CurrentTransferProjection` | `Theorie.Reseaux.Network.currentTransferMatrix_range_eq_weightedCutSpace` |
| `Mission018D` | `Network.reducedIncidence_transpose_mulVec_eq_full` | D | Intégrée | `Graphes.ReducedIncidenceSpaces` | `Theorie.Reseaux.Network.reducedIncidence_transpose_mulVec_eq_full` |
| `Mission018D` | `Network.reducedIncidence_transpose_range_eq_cutSpace` | A | Intégrée | `Graphes.ReducedIncidenceSpaces` | `Theorie.Reseaux.Network.reducedIncidence_transpose_range_eq_cutSpace` |
| `Mission018D` | `Network.weightedCutSpace_resistive_orthogonal_cycleSpace` | A | Intégrée | `Reseaux.CurrentTransferProjection` | `Theorie.Reseaux.Network.weightedCutSpace_resistive_orthogonal_cycleSpace` |
| `Mission018E` | `Network.currentTransferMatrix_mul_sqrtDiagonal` | A | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.currentTransferMatrix_mul_sqrtDiagonal` |
| `Mission018E` | `Network.potentialTransferMatrix_mul_diagonal_mul_self` | D | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.potentialTransferMatrix_mul_diagonal_mul_self` |
| `Mission018E` | `Network.symmetricTransferMatrix` | A | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.symmetricTransferMatrix` |
| `Mission018E` | `Network.symmetricTransferMatrix_idempotent` | A | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.symmetricTransferMatrix_idempotent` |
| `Mission018E` | `Network.symmetricTransferMatrix_range_eq_weightedCutSpace` | A | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.symmetricTransferMatrix_range_eq_weightedCutSpace` |
| `Mission018E` | `Network.symmetricTransferMatrix_transpose` | A | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.symmetricTransferMatrix_transpose` |
| `Mission018E` | `Network.symmetricTransferMatrix_unit_eq_currentTransferMatrix` | A | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.symmetricTransferMatrix_unit_eq_currentTransferMatrix` |
| `Mission018E` | `Network.symmetricTransferMatrix_unit_ker_eq_cycleSpace` | A | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.symmetricTransferMatrix_unit_ker_eq_cycleSpace` |
| `Mission018E` | `Network.symmetricTransferMatrix_unit_orthogonal_residual` | A | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.symmetricTransferMatrix_unit_orthogonal_residual` |
| `Mission018E` | `Network.symmetricTransferMatrix_unit_range_eq_cutSpace` | A | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.Network.symmetricTransferMatrix_unit_range_eq_cutSpace` |
| `Mission018E` | `transferSqrtDiagonal_sq` | D | Intégrée | `Reseaux.SymmetricTransferProjection` | `Theorie.Reseaux.transferSqrtDiagonal_sq` |
| `Mission018F` | `det_one_add_diagonal_mul_eq_sum_principalMinors` | A | Intégrée | `Fondations.PrincipalMinors` | `Theorie.det_one_add_diagonal_mul_eq_sum_principalMinors` |
| `Mission018F` | `transferPrincipalMinor` | B | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor` |
| `Mission018F` | `transferPrincipalMinor_empty` | A | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_empty` |
| `Mission018G` | `coeff_det_transferPolynomial` | A | Intégrée | `Fondations.PrincipalMinorPolynomial` | `Theorie.coeff_det_transferPolynomial` |
| `Mission018G` | `det_transferPolynomial_eq_sum_monomial` | A | Intégrée | `Fondations.PrincipalMinorPolynomial` | `Theorie.det_transferPolynomial_eq_sum_monomial` |
| `Mission018G` | `transferPrincipalMinor_map_C` | C | Remplacée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_map` |
| `Mission018G` | `transfer_det_sylvester` | C | Remplacée | `Mathlib` | `Matrix.det_one_add_mul_comm` |
| `Mission018G` | `transfer_prod_X_eq_edgeSetMonomial` | D | Intégrée | `Fondations.PrincipalMinorPolynomial` | `Theorie.transfer_prod_X_eq_edgeSetMonomial` |
| `Mission018H` | `Network.weightedReducedLaplacian_det_multiplicative_perturbation` | A | Intégrée | `Reseaux.TransferPolynomial` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_multiplicative_perturbation` |
| `Mission018H` | `Network.weightedReducedLaplacian_multiplicative_perturbation` | A | Intégrée | `Reseaux.TransferPolynomial` | `Theorie.Reseaux.Network.weightedReducedLaplacian_multiplicative_perturbation` |
| `Mission018H` | `Network.weightedSpanningTreeSum_multiplicative_perturbation` | A | Intégrée | `Reseaux.TransferPolynomial` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_multiplicative_perturbation` |
| `Mission018H` | `transfer_diagonal_perturbation` | D | Intégrée | `Reseaux.TransferPolynomial` | `Theorie.Reseaux.transfer_diagonal_perturbation` |
| `Mission018I` | `transfer_det_add_mul_of_rightInverse` | B | Intégrée | `Fondations.DeterminantPerturbations` | `Theorie.transfer_det_add_mul_of_rightInverse` |
| `Mission018I` | `transfer_det_polynomial_perturbation` | D | Intégrée | `Fondations.DeterminantPerturbations` | `Theorie.transfer_det_polynomial_perturbation` |
| `Mission018J` | `Network.reducedIncidence_map_C` | C | Remplacée | `Reseaux.TransferPolynomial` | `Theorie.Reseaux.Network.transferReducedIncidence_map` |
| `Mission018J` | `Network.weightedReducedLaplacian_map_C` | C | Remplacée | `Reseaux.TransferPolynomial` | `Theorie.Reseaux.Network.transferWeightedReducedLaplacian_map` |
| `Mission018J` | `Network.weightedSpanningTreeSum_polynomial_perturbation` | A | Intégrée | `Reseaux.TransferPolynomial` | `Theorie.Reseaux.Network.weightedSpanningTreeSum_polynomial_perturbation` |
| `Mission018K` | `Network.coeff_weightedSpanningTreeSum_perturbation` | D | Intégrée | `Reseaux.TransferCurrentTheorem` | `Theorie.Reseaux.Network.coeff_weightedSpanningTreeSum_perturbation` |
| `Mission018K` | `Network.weightedSpanningTreeContainingSum` | A | Intégrée | `Reseaux.TransferCurrentTheorem` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum` |
| `Mission018K` | `Network.weightedSpanningTreeContainingSum_div_eq_transferMinor` | A | Intégrée | `Reseaux.TransferCurrentTheorem` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_transferMinor` |
| `Mission018K` | `Network.weightedSpanningTreeContainingSum_empty` | A | Intégrée | `Reseaux.TransferCurrentTheorem` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_empty` |
| `Mission018K` | `Network.weightedSpanningTreeContainingSum_eq_transferMinor` | A | Intégrée | `Reseaux.TransferCurrentTheorem` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_eq_transferMinor` |
| `Mission018K` | `transfer_coeff_prod_one_add_X` | D | Intégrée | `Reseaux.TransferCurrentTheorem` | `Theorie.Reseaux.transfer_coeff_prod_one_add_X` |
| `Mission018K` | `transfer_coeff_weighted_edgeSet` | D | Intégrée | `Reseaux.TransferCurrentTheorem` | `Theorie.Reseaux.transfer_coeff_weighted_edgeSet` |
| `Mission018L` | `Reseaux.Network.currentTransferMatrix_principalMinor` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor` |
| `Mission018L` | `Reseaux.Network.symmetricTransferMatrix_principalMinor` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.symmetricTransferMatrix_principalMinor` |
| `Mission018L` | `Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_potentialMinor` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_potentialMinor` |
| `Mission018L` | `Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_symmetricMinor` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_symmetricMinor` |
| `Mission018L` | `transferPrincipalMinor_diagonal_mul` | A | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_diagonal_mul` |
| `Mission018L` | `transferPrincipalMinor_mul_diagonal` | A | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_mul_diagonal` |
| `Mission018M` | `Reseaux.Network.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance` |
| `Mission018M` | `Reseaux.Network.spanningTreeContainingCard_div_eq_transferMinor` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.spanningTreeContainingCard_div_eq_transferMinor` |
| `Mission018M` | `Reseaux.Network.spanningTreeContainingCard_eq_transferMinor` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.spanningTreeContainingCard_eq_transferMinor` |
| `Mission018M` | `Reseaux.Network.weightedSpanningTreeContainingSum_one` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_one` |
| `Mission018M` | `Reseaux.Network.weightedSpanningTreeContainingSum_singleton_div` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_singleton_div` |
| `Mission018M` | `transferPrincipalMinor_singleton` | A | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_singleton` |
| `Mission018N` | `Reseaux.Network.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance_of_pos` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance_of_pos` |
| `Mission018N` | `Reseaux.Network.currentTransferMatrix_principalMinor_reorient` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_reorient` |
| `Mission018N` | `Reseaux.Network.transferGroundedDet_isUnit` | D | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.transferGroundedDet_isUnit` |
| `Mission018N` | `Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos` | A | Intégrée | `Reseaux.TransferMinorSpecializations` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos` |
| `Mission018N` | `transferPrincipalMinor_reindex` | A | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_reindex` |
| `Mission018N` | `transferPrincipalMinor_signed_conjugation` | A | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_signed_conjugation` |
| `Mission018O` | `Reseaux.Network.integralTransferNumerator` | A | Intégrée | `Reseaux.IntegralTransferMinors` | `Theorie.Reseaux.Network.integralTransferNumerator` |
| `Mission018O` | `Reseaux.Network.transferReducedIncidence_map` | B | Intégrée | `Reseaux.TransferPolynomial` | `Theorie.Reseaux.Network.transferReducedIncidence_map` |
| `Mission018O` | `Reseaux.Network.transferWeightedReducedLaplacian_map` | B | Intégrée | `Reseaux.TransferPolynomial` | `Theorie.Reseaux.Network.transferWeightedReducedLaplacian_map` |
| `Mission018O` | `transferPrincipalMinor_map` | B | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_map` |
| `Mission018O` | `transferPrincipalMinor_smul` | D | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_smul` |
| `Mission018O` | `transfer_det_smul_inverse` | D | Intégrée | `Reseaux.IntegralTransferMinors` | `Theorie.transfer_det_smul_inverse` |
| `Mission018P` | `Reseaux.Network.integralTransferNumerator_counting_identity` | A | Intégrée | `Reseaux.IntegralTransferMinors` | `Theorie.Reseaux.Network.integralTransferNumerator_counting_identity` |
| `Mission018P` | `Reseaux.Network.integralTransferNumerator_map_eq_smul` | D | Intégrée | `Reseaux.IntegralTransferMinors` | `Theorie.Reseaux.Network.integralTransferNumerator_map_eq_smul` |
| `Mission018P` | `Reseaux.Network.transferUnitDet_eq_card` | D | Intégrée | `Reseaux.IntegralTransferMinors` | `Theorie.Reseaux.Network.transferUnitDet_eq_card` |
| `Mission018P` | `transfer_adjugate_intCast` | D | Remplacée | `Mathlib` | `RingHom.map_adjugate` |
| `Mission018Q` | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_loop` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_loop` |
| `Mission018Q` | `Theorie.Reseaux.Network.currentTransferMatrix_trace` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.currentTransferMatrix_trace` |
| `Mission018Q` | `Theorie.Reseaux.Network.currentTransferMatrix_unit_eq_potentialTransferMatrix` | A | Intégrée | `Reseaux.IntegralTransferMinors` | `Theorie.Reseaux.Network.currentTransferMatrix_unit_eq_potentialTransferMatrix` |
| `Mission018Q` | `Theorie.Reseaux.Network.spanningTreeContainingCard_eq_potentialMinor` | A | Intégrée | `Reseaux.IntegralTransferMinors` | `Theorie.Reseaux.Network.spanningTreeContainingCard_eq_potentialMinor` |
| `Mission018Q` | `Theorie.Reseaux.Network.sum_currentTransferMatrix_diagonal` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.sum_currentTransferMatrix_diagonal` |
| `Mission018R` | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_bounds` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_bounds` |
| `Mission018R` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_bounds` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_bounds` |
| `Mission018R` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_le_total` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_le_total` |
| `Mission018R` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_nonneg` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_nonneg` |
| `Mission018R` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_pos_of_exists` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_pos_of_exists` |
| `Mission018R` | `Theorie.Reseaux.transfer_edgeSetWeight_nonneg` | C | Remplacée | `Fondations.FiniteEdgeWeights` | `Theorie.edgeSetWeight_nonneg` |
| `Mission018S` | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_bridge` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_bridge` |
| `Mission018S` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_eq_zero_of_dependent` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_eq_zero_of_dependent` |
| `Mission018S` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_pos_iff_independent` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_pos_iff_independent` |
| `Mission018S` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_pos_of_independent` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_pos_of_independent` |
| `Mission018S` | `Theorie.Reseaux.Network.isEdgeIndependent_iff_exists_spanningTree_containing` | A | Intégrée | `Graphes.GraphicTreePrescriptions` | `Theorie.Reseaux.Network.isEdgeIndependent_iff_exists_spanningTree_containing` |
| `Mission018S` | `Theorie.Reseaux.Network.mem_spanningTree_of_bridge` | A | Intégrée | `Graphes.GraphicTreePrescriptions` | `Theorie.Reseaux.Network.mem_spanningTree_of_bridge` |
| `Mission018S` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_eq_zero_of_dependent` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_eq_zero_of_dependent` |
| `Mission018T` | `Reseaux.Network.currentTransferMatrix_offDiagonal_product` | B | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.currentTransferMatrix_offDiagonal_product` |
| `Mission018T` | `Reseaux.Network.weightedSpanningTreeContainingSum_pair_div` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_pair_div` |
| `Mission018T` | `Reseaux.Network.weightedSpanningTreeContainingSum_pair_div_le` | A | Intégrée | `Reseaux.TransferMinorConsequences` | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_pair_div_le` |
| `Mission018T` | `transferPrincipalMinor_pair` | B | Intégrée | `Fondations.PrincipalMinors` | `Theorie.transferPrincipalMinor_pair` |
| `Mission018U` | `Network.weightedSpanningTreeMixedSum` | A | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum` |
| `Mission018U` | `Network.weightedSpanningTreeMixedSum_empty` | A | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_empty` |
| `Mission018U` | `Network.weightedSpanningTreeMixedSum_empty_forbidden` | A | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_empty_forbidden` |
| `Mission018U` | `transfer_prod_containment_indicator` | D | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.transfer_prod_containment_indicator` |
| `Mission018U` | `transfer_prod_exclusion_indicator` | D | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.transfer_prod_exclusion_indicator` |
| `Mission018U` | `transfer_sum_exclusion_indicator` | D | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.transfer_sum_exclusion_indicator` |
| `Mission018V` | `Network.weightedSpanningTreeMixedSum_div_eq_sum_transferMinor` | A | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_div_eq_sum_transferMinor` |
| `Mission018V` | `Network.weightedSpanningTreeMixedSum_eq_inclusionExclusion` | A | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_eq_inclusionExclusion` |
| `Mission018V` | `transfer_sum_mixed_indicator` | D | Intégrée | `Reseaux.MixedTransferMinors` | `Theorie.Reseaux.transfer_sum_mixed_indicator` |
| `Mission018W` | `det_sub_diagonal_indicator_eq_sum_complementaryMinors` | B | Intégrée | `Fondations.MixedPrincipalMinors` | `Theorie.det_sub_diagonal_indicator_eq_sum_complementaryMinors` |
| `Mission018W` | `transfer_complementary_det_eq_minor` | D | Intégrée | `Fondations.MixedPrincipalMinors` | `Theorie.transfer_complementary_det_eq_minor` |
| `Mission018W` | `transfer_prod_negative_indicator` | D | Intégrée | `Fondations.MixedPrincipalMinors` | `Theorie.transfer_prod_negative_indicator` |
| `Mission018X` | `signed_det_sub_diagonal_indicator_eq_sum_minors` | B | Intégrée | `Fondations.MixedPrincipalMinors` | `Theorie.signed_det_sub_diagonal_indicator_eq_sum_minors` |
| `Mission018X` | `transfer_complement_sign` | D | Intégrée | `Fondations.MixedPrincipalMinors` | `Theorie.transfer_complement_sign` |
| `Mission018X` | `transfer_sum_powerset_complement` | D | Intégrée | `Fondations.MixedPrincipalMinors` | `Theorie.transfer_sum_powerset_complement` |
| `Mission018Y` | `mem_transferRestrictedSet` | D | Remplacée | `Mathlib` | `Finset.mem_subtype` |
| `Mission018Y` | `transferPrincipalMinor_submatrix_map` | B | Intégrée | `Fondations.FinsetRestrictions` | `Theorie.transferPrincipalMinor_submatrix_map` |
| `Mission018Y` | `transferRestrictedSet` | D | Remplacée | `Mathlib` | `Finset.subtype` |
| `Mission018Y` | `transferRestrictedSet_card` | D | Intégrée | `Fondations.FinsetRestrictions` | `Theorie.transferRestrictedSet_card` |
| `Mission018Y` | `transferRestrictedSet_complement_union` | D | Intégrée | `Fondations.FinsetRestrictions` | `Theorie.transferRestrictedSet_complement_union` |
| `Mission018Y` | `transferRestrictedSet_map` | D | Remplacée | `Mathlib` | `Finset.subtype_map_of_mem` |
| `Mission018Y` | `transferRestrictedSet_map_inverse` | D | Intégrée | `Fondations.FinsetRestrictions` | `Theorie.transferRestrictedSet_map_inverse` |
| `Mission018Z` | `transferRestrictedSet_image_subset` | D | Intégrée | `Fondations.FinsetRestrictions` | `Theorie.transferRestrictedSet_image_subset` |
| `Mission018Z` | `transferRestrictedSet_mono` | D | Remplacée | `Mathlib` | `Finset.subtype_mono` |
| `Mission018Z` | `transfer_sum_restricted_powerset` | D | Intégrée | `Fondations.FinsetRestrictions` | `Theorie.transfer_sum_restricted_powerset` |

## 4. Couverture des 39 objectifs scientifiques

Les objectifs ci-dessous reprennent les identifiants G1 à L6 approuvés dans l’étude 188. Leurs intitulés sont synthétiques. Les déclarations probantes sont données sous leurs identifiants officiels pleinement qualifiés ou, pour I4, sous le résultat Mathlib effectivement réutilisé.

| Objectif | Résultat scientifique | Déclarations probantes |
|---|---|---|
| G1 | Matrice de transfert potentiel Z | `Theorie.Reseaux.Network.potentialTransferMatrix` ; `Theorie.Reseaux.Network.potentialTransferMatrix_apply` |
| G2 | Matrice de transfert courant Y et accord historique | `Theorie.Reseaux.Network.currentTransferMatrix` ; `Theorie.Reseaux.Network.currentTransferMatrix_eq_weightedCurrentTransfer` |
| G3 | Relation Y = CZ et réciprocité | `Theorie.Reseaux.Network.currentTransferMatrix_eq_diagonal_mul` ; `Theorie.Reseaux.Network.currentTransferMatrix_reciprocity` |
| G4 | Indépendance du sommet de référence | `Theorie.Reseaux.Network.potentialTransferMatrix_ground_independent` ; `Theorie.Reseaux.Network.currentTransferMatrix_ground_independent` |
| G5 | Réorientation des arêtes | `Theorie.Reseaux.Network.potentialTransferMatrix_reorient` ; `Theorie.Reseaux.Network.currentTransferMatrix_reorient` |
| H1 | Idempotence de Y | `Theorie.Reseaux.Network.currentTransferMatrix_idempotent` |
| H2 | Compatibilité avec les incidences réduite et complète | `Theorie.Reseaux.Network.reducedIncidence_mul_currentTransferMatrix` ; `Theorie.Reseaux.Network.incidence_mulVec_currentTransferMatrix` |
| H3 | Noyau cyclique | `Theorie.Reseaux.Network.currentTransferMatrix_ker_eq_cycleSpace` |
| H4 | Image des coupures pondérées par C | `Theorie.Reseaux.Network.currentTransferMatrix_range_eq_weightedCutSpace` |
| H5 | Orthogonalité résistive | `Theorie.Reseaux.Network.weightedCutSpace_resistive_orthogonal_cycleSpace` |
| H6 | Projection complémentaire sur les cycles | `Theorie.Reseaux.Network.currentTransferMatrix_complement_idempotent` ; `Theorie.Reseaux.Network.currentTransferMatrix_complement_range_eq_cycleSpace` |
| H7 | Projection symétrisée P et image pondérée par D | `Theorie.Reseaux.Network.symmetricTransferMatrix_transpose` ; `Theorie.Reseaux.Network.symmetricTransferMatrix_idempotent` ; `Theorie.Reseaux.Network.symmetricTransferMatrix_range_eq_weightedCutSpace` |
| H8 | Spécialisation unitaire et orthogonalité | `Theorie.Reseaux.Network.symmetricTransferMatrix_unit_range_eq_cutSpace` ; `Theorie.Reseaux.Network.symmetricTransferMatrix_unit_ker_eq_cycleSpace` ; `Theorie.Reseaux.Network.symmetricTransferMatrix_unit_orthogonal_residual` |
| I1 | Développement en mineurs principaux | `Theorie.det_one_add_diagonal_mul_eq_sum_principalMinors` |
| I2 | Développement polynomial et extraction des coefficients | `Theorie.det_transferPolynomial_eq_sum_monomial` ; `Theorie.coeff_det_transferPolynomial` |
| I3 | Perturbation multiplicative du laplacien réduit | `Theorie.Reseaux.Network.weightedReducedLaplacian_multiplicative_perturbation` |
| I4 | Identité de Sylvester et perturbation déterminantielle | `Matrix.det_one_add_mul_comm` ; `Theorie.transfer_det_add_mul_of_rightInverse` |
| I5 | Identité polynomiale des sommes pondérées | `Theorie.Reseaux.Network.weightedSpanningTreeSum_polynomial_perturbation` |
| J1 | Somme pondérée des arbres contenant une prescription | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum` |
| J2 | Théorème principal de Burton–Pemantle | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_eq_transferMinor` ; `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_transferMinor` |
| J3 | Spécialisation en mineurs potentiels | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_potentialMinor` |
| J4 | Spécialisation en mineurs symétrisés | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_symmetricMinor` |
| J5 | Dénombrement unitaire et identité entière uniforme | `Theorie.Reseaux.Network.spanningTreeContainingCard_eq_potentialMinor` ; `Theorie.Reseaux.Network.integralTransferNumerator_counting_identity` |
| J6 | Lien diagonal avec la résistance effective | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance_of_pos` |
| J7 | Transport des mineurs et invariance signée | `Theorie.transferPrincipalMinor_reindex` ; `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_reorient` |
| K1 | Prescriptions d’exclusion | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet` |
| K2 | Prescriptions mixtes | `Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_div_eq_mixedDet` |
| K3 | Annulation pour dépendance graphique | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_eq_zero_of_dependent` |
| K4 | Positivité pour indépendance graphique | `Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_pos_of_independent` |
| K5 | Boucles et ponts | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_loop` ; `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_bridge` |
| K6 | Bornes diagonales | `Theorie.Reseaux.Network.currentTransferMatrix_diagonal_bounds` |
| K7 | Corrélation négative pour deux arêtes distinctes | `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_pair_div` ; `Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_pair_div_le` |
| K8 | Trace et identité de Foster | `Theorie.Reseaux.Network.currentTransferMatrix_trace` ; `Theorie.Reseaux.Network.sum_currentTransferMatrix_diagonal` |
| L1 | Certificat du réseau en série | `Theorie.Reseaux.Elementary.transferSeries_currentTransferMatrix_identity` |
| L2 | Certificat du réseau mixte et non-symétrie de Y | `Theorie.Reseaux.Elementary.transferMixed_potentialMatrix` ; `Theorie.Reseaux.Elementary.transferMixed_currentMatrix` ; `Theorie.Reseaux.Elementary.transferMixed_currentMatrix_not_symmetric` |
| L3 | Certificat de la projection symétrisée du réseau mixte | `Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix` ; `Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_transpose` ; `Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_idempotent` ; `Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_parallel_minor` |
| L4 | Certificat triangulaire unitaire | `Theorie.Reseaux.Elementary.transferTriangle_unit_singleton_minor` ; `Theorie.Reseaux.Elementary.transferTriangle_unit_pair_minor` ; `Theorie.Reseaux.Elementary.transferTriangle_unit_full_minor` |
| L5 | Certificat triangulaire pondéré | `Theorie.Reseaux.Elementary.transferTriangle_weightedSpanningTreeSum` ; `Theorie.Reseaux.Elementary.transferTriangle_weighted_pair_minor` |
| L6 | Certificat triangulaire des prescriptions mixtes | `Theorie.Reseaux.Elementary.transferTriangle_mixed_proportion` ; `Theorie.Reseaux.Elementary.transferTriangle_mixed_determinant` |

Couverture : 39/39 objectifs. Les hypothèses, distinctions de portée et réserves scientifiques sont précisées dans la section suivante. Cette couverture scientifique certifiée ne vaut pas approbation humaine P3.

## 5. Traitement des réserves P2 et réutilisations

### 5.1. Distinctions scientifiques et portée des résultats

- G–H : distinction maintenue entre le transfert potentiel Z, le transfert courant Y = CZ et le transfert symétrisé P = DZD, où C est la diagonale des conductances et D celle de leurs racines carrées.
- H7 : sous les hypothèses formalisées de non-négativité des conductances et d’inversibilité du laplacien réduit, P est symétrique et idempotente ; son image est D appliquée à l’espace des coupures. L’image de Y est C appliquée à cet espace. La relation YD = DP ne requiert pas l’inversibilité de D. Les réserves expérimentales relatives à ces distinctions sont levées.
- I–J : la démonstration principale repose sur la perturbation polynomiale multivariée du laplacien réduit, le développement déterminantiel en mineurs principaux et l’extraction des coefficients. Elle est conservée, sans reconstruction du théorème principal.
- J5 : pour le nombre total τ d’arbres couvrants, le nombre τ_S d’arbres contenant S et le numérateur entier N obtenu à partir de l’adjugée du laplacien réduit, l’identité uniforme formalisée est τ det N[S,S] = τ^|S| τ_S. Pour S non vide et τ non nul, la forme det N[S,S] = τ^(|S|-1) τ_S en découle par simplification ; cette dernière forme ne constitue pas un théorème autonome supplémentaire. Le cas vide est couvert par l’identité uniforme.
- J6 : le lien avec la résistance effective et l’accord avec les formes historiques sont conservés sous leurs hypothèses respectives.
- J7 : le transport des mineurs repose sur une correspondance des entrées et l’invariance sous réorientation signée. Il ne constitue pas une théorie générale des isomorphismes de réseaux.
- K1–K2 : les prescriptions mixtes sont exprimées par inclusion-exclusion puis par un déterminant signé. Pour les ensembles disjoints de présence A et d’absence D, avec U = A ∪ D, la forme déterminantielle est (-1)^|D| det(Y[U,U] - diag(1_D)), sous les hypothèses du théorème normalisé.
- K7 : la corrélation négative formalisée concerne deux arêtes distinctes, sous les hypothèses de positivité appropriées. Elle ne constitue pas une formalisation générale de l’association négative.
- L1–L6 : les six certificats scientifiques exacts sont conservés dans les modules d’exemples. Ils utilisent les résultats généraux sans intervenir dans leur démonstration.

### 5.2. Corrections de commentaires

| Déclaration | Correction |
|---|---|
| `currentTransferMatrix_offDiagonal_product` | Distinction entre identité algébrique du produit des coefficients réciproques et non-négativité sous hypothèse de signe sur le produit des conductances. |
| `transferMixed_potential_zero_zero` | Identification du coefficient diagonal potentiel avec la résistance effective, sans facteur de conductance supplémentaire. |
| `transferTriangle_mixed_proportion` | Suppression de la mention d’une hypothèse de positivité absente de l’identité algébrique formalisée ; l’interprétation probabiliste demeure soumise aux hypothèses appropriées. |

Ces trois corrections portent sur les commentaires et non sur les énoncés scientifiques.

### 5.3. Dix remplacements effectifs

| Déclaration expérimentale | Réutilisation | Justification |
|---|---|---|
| `transferPrincipalMinor_map_C` | `Theorie.transferPrincipalMinor_map` | Spécialisation du transport générique des mineurs par morphisme. |
| `transfer_det_sylvester` | `Matrix.det_one_add_mul_comm` | Identité déjà disponible dans Mathlib. |
| `reducedIncidence_map_C` | `Theorie.Reseaux.Network.transferReducedIncidence_map` | Spécialisation du transport générique de l’incidence réduite. |
| `weightedReducedLaplacian_map_C` | `Theorie.Reseaux.Network.transferWeightedReducedLaplacian_map` | Spécialisation du transport générique du laplacien pondéré. |
| `transfer_adjugate_intCast` | `RingHom.map_adjugate` | Transport de l’adjugée déjà disponible dans Mathlib. |
| `transfer_edgeSetWeight_nonneg` | `Theorie.edgeSetWeight_nonneg` | Réutilisation du résultat historique de non-négativité des poids. |
| `transferRestrictedSet` | `Finset.subtype` | Utilisation de la restriction standard de Mathlib. |
| `mem_transferRestrictedSet` | `Finset.mem_subtype` | Réutilisation du résultat standard d’appartenance. |
| `transferRestrictedSet_map` | `Finset.subtype_map_of_mem` | Réutilisation du transport standard sous hypothèse d’appartenance. |
| `transferRestrictedSet_mono` | `Finset.subtype_mono` | Réutilisation de la monotonie standard. |

Bilan : six réutilisations Mathlib, trois mutualisations internes à Mission018 et une réutilisation historique directe. Cinq déclarations de classe C et cinq de classe D sont remplacées ; les autres déclarations sont intégrées.

### 5.4. Autres réutilisations et conservations motivées

- Les résultats historiques de positivité stricte des poids sont également réutilisés, notamment `edgeSetWeight_pos`.
- Le développement historique `det_add_diagonal_eq_sum_principalMinors` est directement réutilisé dans le traitement des déterminants complémentaires. Le développement multiplicatif I1 conserve sa preuve directe, sans prétendre constituer une réutilisation de ce théorème historique.
- Les résultats génériques relatifs aux mineurs, aux morphismes, aux restrictions et aux perturbations déterminantielles sont regroupés par fonction scientifique.
- Les résultats généraux sur l’incidence réduite complètent les résultats historiques spécialisés aux entiers ; ils ne sont pas assimilés à des doublons exacts.
- Les courts lemmes d’accessibilité des réseaux en série et mixtes sont conservés : les résultats historiques comparables sont privés. Une refactorisation des modules historiques serait disproportionnée au regard de ce recouvrement local.
- La configuration triangulaire réutilise les constructions et propriétés historiques pertinentes ; les notations locales sont mutualisées et les résultats de dénombrement, de pondération et de prescriptions sont regroupés dans un module unique.
- Les six résultats conservés sur les restrictions finies apportent les spécialisations, transports inverses ou identités combinatoires nécessaires aux preuves. Les quatre déclarations directement remplaçables par Mathlib ont été retirées.

Aucune déclaration n’est conservée uniquement pour maintenir artificiellement l’effectif expérimental. Les adaptations restent proportionnées au périmètre de Mission018. Aucun module scientifique historique n’a été modifié.

## 6. Architecture officielle

Les 37 modules expérimentaux sont réorganisés en 19 modules officiels suivant leurs fonctions scientifiques et leurs dépendances, conformément à l’architecture 161. Aucun nouveau domaine architectural n’est créé. Les espaces de noms scientifiques sont préservés.

### 6.1. Modules intégrés

| Module officiel | Déclarations auditées | Fonction scientifique |
|---|---:|---|
| `Fondations/PrincipalMinors.lean` | 11 | Mineurs principaux et développement déterminantiel multiplicatif |
| `Fondations/PrincipalMinorPolynomial.lean` | 3 | Développement polynomial et extraction des coefficients |
| `Fondations/DeterminantPerturbations.lean` | 2 | Perturbations déterminantielles génériques |
| `Fondations/FinsetRestrictions.lean` | 6 | Restrictions finies et transports combinatoires |
| `Fondations/MixedPrincipalMinors.lean` | 8 | Déterminants complémentaires, mixtes et d’exclusion |
| `Graphes/ReducedIncidenceSpaces.lean` | 3 | Relations générales entre incidence réduite et espaces graphiques |
| `Graphes/GraphicTreePrescriptions.lean` | 2 | Indépendance graphique et prescriptions dans les arbres couvrants |
| `Reseaux/TransferMatrices.lean` | 16 | Matrices de transfert, réciprocité et réorientation |
| `Reseaux/CurrentTransferProjection.lean` | 8 | Projection de courant et espaces associés |
| `Reseaux/SymmetricTransferProjection.lean` | 11 | Projection symétrisée et spécialisation unitaire |
| `Reseaux/TransferPolynomial.lean` | 7 | Perturbation polynomiale du laplacien et transports |
| `Reseaux/TransferCurrentTheorem.lean` | 7 | Théorème principal de Burton–Pemantle |
| `Reseaux/TransferMinorSpecializations.lean` | 13 | Spécialisations, résistance effective et invariances |
| `Reseaux/IntegralTransferMinors.lean` | 7 | Numérateur entier et identité uniforme de dénombrement |
| `Reseaux/TransferMinorConsequences.lean` | 16 | Conséquences structurelles, bornes, corrélation et trace |
| `Reseaux/MixedTransferMinors.lean` | 12 | Prescriptions mixtes et exclusions |
| `Exemples/TransferSeries.lean` | 3 | Certificat exact du réseau en série |
| `Exemples/TransferMixed.lean` | 10 | Certificats exacts du réseau mixte |
| `Exemples/TransferTriangle.lean` | 27 | Certificats triangulaires unitaires, pondérés et mixtes |
| **Total** | **172** | **19 modules** |

Répartition : Fondations, 5 modules et 30 déclarations ; Graphes, 2 modules et 5 déclarations ; Reseaux, 9 modules et 97 déclarations ; Exemples, 3 modules et 40 déclarations.

Les fondements algébriques génériques sont séparés des résultats électriques spécialisés. Les résultats graphiques sont placés selon leur fonction, indépendamment de leur espace de noms historique. Les certificats scientifiques dépendent des résultats généraux et non l’inverse. Les imports ne reproduisent plus la chaîne chronologique des modules expérimentaux.

### 6.2. Évolution des imports redondants

La comparaison nominative des certifications 189 et 190 établit six nouvelles redondances, sans retrait ni modification des redondances historiques : 40 à 46 imports redondants, répartis dans 35 puis 41 modules.

| Module | Import redondant | Justification du maintien proposé |
|---|---|---|
| `Exemples.TransferTriangle` | `Graphes.TreeDuality` | Propriétés graphiques utilisées dans les certificats triangulaires. |
| `Fondations.MixedPrincipalMinors` | `Fondations.DiagonalDeterminant` | Réutilisation directe du développement déterminantiel historique. |
| `Graphes.ReducedIncidenceSpaces` | `Graphes.IncidenceDuality` | Relations entre incidence, cycles et coupures. |
| `Reseaux.IntegralTransferMinors` | `Mathlib.LinearAlgebra.Matrix.Adjugate` | Transport de l’adjugée par morphisme d’anneaux. |
| `Reseaux.TransferMatrices` | `Reseaux.EdgeReorientation` | Résultats historiques de réorientation. |
| `Reseaux.TransferMinorConsequences` | `Fondations.FiniteEdgeWeights` | Réutilisation directe des propriétés de signe des poids. |

Le maintien de ces imports explicites est proposé pour matérialiser les dépendances scientifiques directes et éviter une dépendance implicite à la structure transitive des imports. Cette décision architecturale est soumise à P3.

### 6.3. Configuration et patrimoine

Les cibles Lake existantes et leurs globs prennent en charge les nouveaux modules. Aucune modification du fichier de configuration Lake, de la version Lean, du verrouillage Mathlib, de l’architecture 161 ou des outils officiels de certification n’a été nécessaire.

Les 19 modules ont été compilés individuellement ou par dépendance avant la certification consolidée. Aucun module scientifique historique n’a été modifié.

## 7. Certification scientifique et conservation patrimoniale

### 7.1. Certification consolidée

Le contrôle officiel 134b a été exécuté le 19 décembre 2026 avec `LEAN_NUM_THREADS=1 python3 Outils/theorie.py controle`, sans modification de l’outil ni affaiblissement des contrôles. Résultat : CONTROLE_134b=OK, code terminal 0, durée totale 59 secondes.

| Indicateur | Lot 189 | Lot 190 | Variation |
|---|---:|---:|---:|
| Modules | 382 | 401 | +19 |
| Jobs de compilation | 3244 | 3786 | +542 |
| Déclarations explicitement auditées | 3866 | 4038 | +172 |
| Constantes distinctes inspectées | 5964 | 6209 | +245 |
| Imports redondants | 40 | 46 | +6 |
| Avertissements à examiner | 0 | 0 | 0 |
| Anomalies | 0 | 0 | 0 |
| Divergences | 0 | 0 | 0 |

Les 4038 déclarations auditées ne présentent aucun axiome non conforme. Les axiomes rencontrés relèvent exclusivement du socle standard autorisé : propext, Classical.choice et Quot.sound.

Configuration scientifique inchangée : Lean 4.33.1 ; Mathlib verrouillée sur 0df444a360eaa60ab8c11dca51a86af692955474.

### 7.2. Références et empreintes probatoires

Dossier local de certification : `temp/controle134-jfqrhrzd`. Date UTC du rapport : 2026-12-19T20:19:58Z.

| Élément | SHA256 |
|---|---|
| Rapport officiel `rapport.json` | `0886b951daf564003a692910524b37f9d03bd5726de9613cec95cad4eaa22d56` |
| Agrégat des sources scientifiques | `2605ac4c3f290933d0968481cad21157b221674bd444b531ca7bf289c0273876` |
| Agrégat technique | `68cb4f41f2bcf29e95977acc2f7b7a3f175569f30983a29145039880cb0d7cde` |
| Agrégat des outils | `e287299d2182582a5478bc2a9e3be2b9e3ec057fc3685f24087581514e7c1e0a` |
| Agrégat documentaire lors du contrôle | `e51aee866ac497b275391dab1278b76f378bf73b930e77c81fcded9c0f281d44` |

Les empreintes des quatorze pièces référencées dans le rapport officiel ont été vérifiées avec succès. L’empreinte documentaire correspond à l’état précédant les ultimes actualisations documentaires consécutives à la certification définitive 137 ; elle ne doit pas être présentée comme celle des documents définitifs.

### 7.3. Conservation patrimoniale

La référence scientifique 189 correspond au commit 9d0b7b8ff6221b57d03e3d510c6bb96516994808, complété par la publication documentaire E7 au commit fddf3e39d3bca0abc8fc480643f7331a182e0d0b.

Avant la consolidation documentaire, le contrôle Git a confirmé l’absence de modification des fichiers historiques suivis et la présence exclusive des 19 nouveaux modules scientifiques. Les documents E7 sont préservés dans leur contenu historique.

Le différentiel officiel des inventaires 189 et 190 signale exclusivement 245 additions de constantes, sans suppression ni modification signalée. Ces additions comprennent 172 déclarations explicitement auditées et 73 autres constantes, notamment des auxiliaires et des déclarations générées.

Les 37 sources expérimentales ont satisfait à la vérification du manifeste Mission018-SHA256.txt avant et après intégration. Les originaux expérimentaux sont conservés.

### 7.4. Particularités et limites probatoires

L’inspection consolidée recense 6086 constantes au chargement, 6239 en fin d’inspection et 6209 constantes distinctes inventoriées. Elle signale 20 origines multiples et une origine externe, soit 21 origines à signaler, ainsi qu’un cas de corps différents. Ces indicateurs sont distingués des anomalies et divergences, toutes deux nulles selon le contrôle officiel.

La comparaison des origines signalées avec le lot 189 fait apparaître ZMod.castHom.congr_simp dans Certification.PolarQuotientCyclic, avec attribution à Mathlib.FieldTheory.Finite.Basic. La cause précise de cette apparition supplémentaire n’est pas établie. Aucun changement de source historique ni anomalie ou divergence correspondante n’est constaté.

Le manifeste expérimental a été constitué à l’issue de la production. Il atteste l’intégrité des sources à partir de sa constitution, et non leur état à chaque étape antérieure. Les limites probatoires relevées en P2 sont conservées : la certification finale ne reconstitue pas rétroactivement l’ensemble des états intermédiaires.

La comparaison patrimoniale porte sur le périmètre des inventaires et des contrôles officiels ; elle ne constitue pas une affirmation d’identité de tous les artefacts internes de Lean ou de Mathlib.

### 7.5. Conclusion scientifique et statut

Les 39 objectifs approuvés sont couverts et les 182 déclarations expérimentales sont traitées nominativement. Les 19 modules officiels et leurs 172 déclarations sont intégrés et certifiés. Les dix remplacements, les adaptations, les réserves de portée et les choix architecturaux sont documentés.

P1 et P2 sont acquis. La certification scientifique est réussie. P3 reste soumis à validation humaine explicite, et la publication à une autorisation humaine distincte. Le lot 189 demeure la dernière référence approuvée en P3.

Le bilan opérationnel et méthodologique complémentaire figure dans le [bilan 190](../BILANS/BILAN-190.md).

## 8. Validation humaine P3 — 19 décembre 2026

Après présentation du rapport officiel de soumission P3 de Mission018, l’utilisateur a explicitement répondu « J’approuve ». P3 est acquise pour les 39 objectifs IX.J.4, le traitement nominatif des 182 déclarations expérimentales, les 172 déclarations intégrées, les dix remplacements par réutilisation et l’architecture des 19 nouveaux modules.

Cette approbation couvre également le traitement des réserves P2, le maintien des six imports explicites structurellement redondants, les limites scientifiques et probatoires documentées et la certification définitive 137. Les registres nominatifs et les résultats scientifiques des sections précédentes demeurent inchangés.

Le lot 190 constitue désormais la référence scientifique approuvée. Les mentions antérieures d’attente de P3 décrivent les états historiques de l’intégration. Le lot 189 complété par E7 demeure la dernière référence publiée. La publication du lot 190 requiert une autorisation humaine explicite distincte.

## 9. Autorisation humaine de publication — 19 décembre 2026

Après clôture I8 et succès du contrôle terminal 151, l’utilisateur a explicitement répondu « J’autorise la publication ». Cette décision distincte de P3 est consignée dans Documentation/DECISIONS.md.

Le lot 190 est approuvé et sa publication officielle est autorisée. Les mentions antérieures d’attente d’autorisation décrivent les états historiques de Mission018. Le périmètre scientifique, les registres nominatifs et la certification définitive 137 demeurent inchangés. La concordance locale et distante doit être vérifiée après publication.
