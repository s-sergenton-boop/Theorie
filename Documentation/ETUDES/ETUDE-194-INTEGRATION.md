# Étude 194 — Registre d’intégration de Mission022

## 1. Périmètre et provenance

IX.K.4 : J1–J5, K1–K7, L1–L5 et M7, soit 18 objectifs. Productions Mission022J–M expertisées favorablement en P2 sous adaptations patrimoniales. Référence antérieure : lot 193, commit `76e58d1870ec34f70baf4e8d52237505bc9d140d`.

## 2. Architecture et traitements patrimoniaux

Sept nouveaux modules et quatre modules historiques adaptés. Catégorie A : nouvelles constructions intrinsèques. Catégorie B : réutilisation de pairSource, mutualisation de la symétrie du laplacien et de la normalisation des potentiels, réutilisation des produits scalaires restreints, raccordement des transferts rationnels et réels, fondations arithmétiques et caractères, base entière réduite des coupures. Catégorie C : remplacement de jacobian_treeCount_ne_zero par le théorème historique de positivité. Catégorie D : 17 auxiliaires privés ; les auxiliaires génériques utiles entre modules restent publics. Catégorie E : aucune déclaration.

Les déclarations historiques RationalModInteger et rationalModInteger_intCast sont déplacées vers Fondations/RationalModInteger.lean avec conservation de leurs noms qualifiés. Aucun changement de programme scientifique ni de méthodologie.

## 3. Correspondances exhaustives

158 déclarations expérimentales ; 156 nouvelles déclarations distinctes, dont 139 publiques et 17 privées. Une mutualisation et une redondance éliminée. Deux déclarations historiques déplacées, non comptées parmi les nouvelles.

| Production | Déclaration expérimentale | Destination officielle | Traitement |
|---|---|---|---|
| Mission022J | `Divisor` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `divisorDegree` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `degreeZero` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `mem_degreeZero_iff` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `laplacian_mem_degreeZero` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `principalMap` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `principalDivisors` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `mem_principalDivisors_iff` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `Jacobian` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `jacobianClass` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `jacobianClass_zero_iff` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `divisorRestriction` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `divisorRestriction_injective` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `divisorRestriction_surjective` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `divisorRestrictionEquiv` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `principal_restriction_iff` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `groundedClassMap` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `groundedClassMap_ker` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `jacobianCriticalEquiv` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `jacobianCriticalEquiv_class` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `jacobian_finite` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `jacobian_card` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `vertexDifference` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `divisor_sum_vertexDifference` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `jacobianClass_sum_vertexDifference` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `incidenceDivisor` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `divisorRestriction_incidence` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `incidenceDivisor_surjective` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `jacobianCriticalEquiv_incidence` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022J | `jacobianCriticalEquiv_changeGround` | `Reseaux/GroupesCritiques/Jacobian.lean` | public |
| Mission022K | `exists_positive_principal_multiple` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `laplacian_dot_symm` | `Reseaux/Laplacian.lean` | public |
| Mission022K | `monodromyFraction` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyFractionMod` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromy_cross_identity` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `monodromyFraction_reciprocity` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `monodromyFraction_independent` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyFraction_add_principal_left` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `monodromyFractionMod_add_principal_left` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `monodromyDivisor` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisor_formula` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisor_symm` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisor_add_principal_left` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisor_add_principal_right` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisor_changeGround` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisor_add_left` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisor_add_right` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisorLinearRight` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisorLinear` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyDivisor_zero_principal_right` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `monodromyQuotientRight` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyPair` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyPair_class` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyPair_formula` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyPair_symm` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyPair_changeGround` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `rationalDivisorRestriction` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `normalizedPotential` | `Reseaux/ReducedLaplacian.lean` | public |
| Mission022K | `zeroExtend_normalizedPotential` | `Reseaux/ReducedLaplacian.lean` | public |
| Mission022K | `normalizedPotential_equation` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `normalizedPotential_rat_equation` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `normalizedPotential_inverse` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `divisor_dot_const` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `divisor_dot_normalized` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `divisor_dot_restricted` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `divisor_dot_restricted_rat` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyFraction_reducedInverse` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyPair_reducedInverse` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `rationalDivisor` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `rationalPotential` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `principalMultiple_rat` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `laplacian_rat_dot_symm` | `Reseaux/Laplacian.lean` | Mutualisé avec `laplacian_dot_symm` |
| Mission022K | `IsRationalGeneralizedInverse` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `generalizedInverse_on_image` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `generalizedInverse_solves_divisor` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `rationalDivisor_dot_potential` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `monodromyFraction_generalizedInverse` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyPair_generalizedInverse` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `groundedGeneralizedInverse` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `groundedGeneralizedInverse_mulVec` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `laplacian_rat_sum_zero` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `groundedGeneralizedInverse_solves_off_ground` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `groundedGeneralizedInverse_solves` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `groundedGeneralizedInverse_isGeneralizedInverse` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `exists_rationalGeneralizedInverse` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `rationalModInteger_zero_iff` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `integral_coordinates_of_pairing_zero` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `monodromy_integral_reducedPotential` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | privé |
| Mission022K | `monodromyPair_class_nondegenerate` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyPair_nondegenerate` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `rationalToRealCircle` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `rationalToRealCircle_ker` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `rationalCircleEmbedding` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `rationalCircleEmbedding_injective` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `rationalCircleEmbedding_coe` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `rationalCharacterToCircle` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `rationalCharacterToCircle_injective` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `rationalCharacterToComplex` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `rationalCharacterToComplex_injective` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `rationalCharacter_card_le` | `Fondations/RationalModInteger.lean` | public |
| Mission022K | `monodromyPair_injective` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyPair_bijective` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyCharacterEquiv` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `monodromyCharacterEquiv_apply` | `Reseaux/GroupesCritiques/MonodromyPairing.lean` | public |
| Mission022K | `reducedCutMap` | `Graphes/ReducedCutBasis.lean` | public |
| Mission022K | `reducedCutMap_surjective` | `Graphes/ReducedCutBasis.lean` | public |
| Mission022K | `reducedCutMap_injective` | `Graphes/ReducedCutBasis.lean` | public |
| Mission022K | `reducedCutEquiv` | `Graphes/ReducedCutBasis.lean` | public |
| Mission022K | `reducedCutBasis` | `Graphes/ReducedCutBasis.lean` | public |
| Mission022K | `reducedCutBasis_apply` | `Graphes/ReducedCutBasis.lean` | public |
| Mission022K | `reducedCutBasis_ratGram` | `Graphes/ReducedCutBasis.lean` | public |
| Mission022K | `reducedCutBasis_projection_coordinates` | `Graphes/ReducedCutBasis.lean` | public |
| Mission022K | `jacobianCutDiscriminantEquiv` | `Reseaux/GroupesCritiques/JacobianDiscriminant.lean` | public |
| Mission022K | `jacobianCycleDiscriminantEquiv` | `Reseaux/GroupesCritiques/JacobianDiscriminant.lean` | public |
| Mission022K | `jacobianCutDiscriminantEquiv_incidence` | `Reseaux/GroupesCritiques/JacobianDiscriminant.lean` | public |
| Mission022K | `jacobianCycleDiscriminantEquiv_incidence` | `Reseaux/GroupesCritiques/JacobianDiscriminant.lean` | public |
| Mission022K | `rationalDivisorRestriction_incidence` | `Reseaux/GroupesCritiques/JacobianDiscriminant.lean` | public |
| Mission022K | `monodromyPair_cut_incidence` | `Reseaux/GroupesCritiques/JacobianDiscriminant.lean` | public |
| Mission022K | `monodromyPair_cut` | `Reseaux/GroupesCritiques/JacobianDiscriminant.lean` | public |
| Mission022K | `monodromyPair_cycle` | `Reseaux/GroupesCritiques/JacobianDiscriminant.lean` | public |
| Mission022L | `intrinsicPolarClass` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `intrinsicPolarClass_self` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `intrinsicPolarClass_add` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `intrinsicPolarClass_reverse` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `divisorRestriction_vertexDifference_ground` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `jacobianCriticalEquiv_polarClass` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `rationalDivisorRestriction_vertexDifference` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `monodromyPair_polar_transfer` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `monodromyPair_polar_transfer_ground_independent` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `polar_transfer_real_potential` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `jacobian_treeCount_ne_zero` | `Network.treeCount_pos_of_access` | Redondance C éliminée |
| Mission022L | `groundedTranspedance_rat_eq_treeCount_mul` | `Reseaux/TransferCoefficients.lean` | public |
| Mission022L | `groundedTransfer_eq_transpedance_div_treeCount` | `Reseaux/TransferCoefficients.lean` | public |
| Mission022L | `monodromyPair_polar_transpedance` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `rationalModInteger_order` | `Fondations/RationalModInteger.lean` | public |
| Mission022L | `monodromyPair_zero_of_polar_generators` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | privé |
| Mission022L | `intrinsicPolarClass_nsmul_zero_iff_den` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `intrinsicPolarClass_order_eq_lcm_den` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `intrinsicPolarClass_order_eq_historical` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `intrinsicPolarClass_order_eq_reduction` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `intrinsicPolarIndex` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `intrinsicPolarIndex_eq_historical` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `intrinsicPolarIndex_eq_reduction` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `jacobianIncidenceDualEquiv` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022L | `jacobianIncidenceDualEquiv_polarClass` | `Reseaux/GroupesCritiques/JacobianPolar.lean` | public |
| Mission022M | `triangleJacobianGenerator` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobian_card` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobianGenerator_cut` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobianGenerator_cycle` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobianGenerator_order` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobian_monodromy` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobian_monodromy_cycle` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobian_discriminant_correspondence` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobian_pair_sum` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobianGenerator_polar` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobian_polar_order` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobian_polar_monodromy` | `Certification/JacobianTriangle.lean` | public |
| Mission022M | `triangleJacobian_dual_polar_transport` | `Certification/JacobianTriangle.lean` | public |

## 4. Empreintes des sources officielles

| Source | SHA-256 |
|---|---|
| `Fondations/RationalModInteger.lean` | `ed8675c20a44d33efc2494f920bbad37de7445d4d9ac6223f46e333a8fa6c2a3` |
| `Graphes/ReducedCutBasis.lean` | `7bb7bb60cbf90a140da2485c4aa59db8b1d57e9375527e88d653805a565e6ddc` |
| `Reseaux/GroupesCritiques/Jacobian.lean` | `f88cde794d531558a0b2332cb2b9d6312ea7084d1e6ba5ab2cfa44597784d3c8` |
| `Reseaux/GroupesCritiques/MonodromyPairing.lean` | `e87e024546c7d05bd886c03ca806f80eee2aa5f18b2b9bcd9f8bda41e9341e20` |
| `Reseaux/GroupesCritiques/JacobianDiscriminant.lean` | `88ad0cea2e52012f089b941c009ed5243ea497076919864be8e04be80ddf2525` |
| `Reseaux/GroupesCritiques/JacobianPolar.lean` | `d224fec46c474c7218a0e9c0504af90f29f156dde597529557bf677fb7981d1b` |
| `Certification/JacobianTriangle.lean` | `0d32f14e7b14a7d695002b2a826c94d2b8fccf75b84e191e21b5a388ca67c18b` |
| `Graphes/IntegralDiscriminantPairing.lean` | `43c7a49e19d3b761e9d80c70f8e16a3c8b0c316dae2641e74180f648552440e1` |
| `Reseaux/Laplacian.lean` | `99174841c13afffc9ee1f50cd3e5e96166557cb2a5ba3e350b11c03cb4a18ccb` |
| `Reseaux/ReducedLaplacian.lean` | `5768abbc029d15532e4d4c0a982657fc55fad14a6b0e0a9518f25b0b0c610103` |
| `Reseaux/TransferCoefficients.lean` | `0351a6783d8f41da9894cc02b2774aaec7a7e37612eae6cffe023fff00871100` |

## 5. Certification et conservation

Contrôle officiel 134b réussi le 22 décembre 2026 à 20:03:29 UTC, statut 0 : 427 modules, 4023 jobs Lake, 4040 déclarations de la sélection historique, 7412 constantes distinctes. Aucun avertissement, axiome non usuel, anomalie ou divergence. Couverture nominative : 156/156 nouvelles déclarations, dont 139 publiques et 17 privées. Réserve technique P2 relative à jacobianIncidenceDualEquiv_polarClass levée : propext, Classical.choice et Quot.sound uniquement.

Conservation : 7190/7190 constantes historiques présentes, 222 constantes supplémentaires, aucune disparition ni variation de signature, type, nature ou axiomes. Deux déplacements de module justifiés : RationalModInteger et rationalModInteger_intCast. Quatre variations de corps de preuves qualifiées : intrinsicDiscriminantPair._proof_1, _proof_2, _proof_4 et intrinsicGraphicDiscriminantPair_sum_class. Sources des preuves inchangées ; nouvelle chaîne de résolution d’instances via IsPrincipalIdealRing.isDedekindDomain, IsDedekindDomain.toIsDedekindRing et IsDedekindRing.toIsNoetherian. Aucun changement d’énoncé ni de corps de définition historique détecté.

Rapport : temp/controle134-aabrb2vr/rapport.json.

SHA-256 : 8dd43954dd1eb6cc6a68a896307fe561354e15e166a62389137748bd383361d0.

Agrégat des sources : eefec3b9a802f00a2fd54d99d330cd1efd2d15bf9d18712e942c49788072e8f7.

Référence comparative : temp/controle134-i79o4u5z/rapport.json. Journal : /tmp/theorie-022-P3-patrimoine-ROdely.log.

P3 approuvée et publication du lot 194 explicitement autorisée le 22 décembre 2026. IX.L non engagée.
