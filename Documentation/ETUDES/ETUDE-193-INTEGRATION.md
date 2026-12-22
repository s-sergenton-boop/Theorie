# Étude 193 — Intégration officielle de Mission021

## 1. Objet et statut

IX.K.3 et certificat M6 : 18 objectifs G1–G6, H1–H6, I1–I5 et M6. Intégration et certification achevées le 22 décembre 2026. Approbation humaine P3 acquise et publication explicitement autorisée le 22 décembre 2026. Référence scientifique précédente : lot 192.

## 2. Architecture officielle

| Module | Déclarations | Publiques | Privées |
|---|---:|---:|---:|
| `Fondations/IntegralLatticeDual.lean` | 4 | 4 | 0 |
| `Graphes/IntegralLatticeDiscriminant.lean` | 33 | 33 | 0 |
| `Graphes/IntegralDiscriminantPairing.lean` | 31 | 29 | 2 |
| `Graphes/GraphicLatticeDiscriminant.lean` | 34 | 32 | 2 |
| `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | 34 | 34 | 0 |
| `Certification/IncidenceLatticeDiscriminant.lean` | 27 | 21 | 6 |
| Total | 163 | 153 | 10 |

## 3. Adaptations patrimoniales

Réutilisation des réalisations intrinsèques, bases réelles, positivité des déterminants de Gram, orthogonalité et complémentarité historiques. Aucun déplacement de déclaration historique ni modification des sources antérieures. Les constructions dépendant du Gram historique restent dans Graphes afin de ne pas introduire une dépendance inverse de Fondations vers Graphes.

Composition des coordonnées duales avec dualSubmoduleToDual de Mathlib ; injectivité par dualSubmoduleToDual_injective. Mutualisation du transport rationnel-réel. Accouplement public intrinsèque, indépendant du choix de base, avec interface de calcul en coordonnées. Surjectivité effective des projections entières par blocs identité des bases fondamentales. Noyaux communs et quotient critique réutilisés ; suppression des alias redondants. Complémentarité des projections sans hypothèse de connexité ; recours aux théorèmes Mathlib de projection orthogonale. Réutilisation du triangle historique et de starProjection_singleton.

## 4. Registre nominatif exhaustif

La correspondance ci-dessous est nominative ; elle ne prétend pas à une identité textuelle des énoncés expérimentaux et définitifs. Les adaptations scientifiques sont explicitées ci-dessus et dans le bilan. Les auxiliaires privés restent certifiés.

| Source P2 | Déclaration P2 | Destination P3 | Statut |
|---|---|---|---|
| Mission021G | `intrinsicDualLattice` | `Fondations/IntegralLatticeDual.lean` | public |
| Mission021G | `mem_intrinsicDualLattice_iff` | `Fondations/IntegralLatticeDual.lean` | public |
| Mission021G | `intrinsicLattice_le_dual` | `Fondations/IntegralLatticeDual.lean` | public |
| Mission021G | `intrinsicInner_nondegenerate` | `Fondations/IntegralLatticeDual.lean` | public |
| Mission021G | `intrinsicRealBasis` | intrinsicRealBasis (historique, Graphes.IncidenceLatticeCovolume) | Substitution ou mutualisation |
| Mission021G | `intrinsicDualBasis` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicRealBasis_span` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualLattice_span` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualLattice_bidual` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualBasis_repr` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicRealBasis_inner` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualBasis_repr_realBasis` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `mem_intrinsicDualLattice_iff_repr` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicRealGram` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualBasis_repr_mulVec` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicRealGram_mulVec_injective` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicRealGram_isUnit_det` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicRealBasis_repr_inverseGram` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `mem_intrinsicDualLattice_iff_inverseGram` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicRatGram` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicRatGram_cast` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicRatGram_isUnit_det` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualLattice_rational_repr` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicLatticeInDual` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `IntrinsicDiscriminant` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicBasisInLattice` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualCoordinates` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualCoordinates_cast` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualCoordinates_injective` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualCoordinates_surjective` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualCoordinateEquiv` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicLatticeToDual` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDualCoordinates_lattice` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicLatticeInDual_map` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDiscriminantEquiv` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicIntegralGram_det_ne_zero` | integralGram_det_pos (historique) | Substitution ou mutualisation |
| Mission021G | `intrinsicDiscriminant_card` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021G | `intrinsicDiscriminant_finite` | `Graphes/IntegralLatticeDiscriminant.lean` | public |
| Mission021H | `RationalModInteger` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `rationalModInteger_intCast` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualRatCoordinates` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualRatCoordinates_cast` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualRatPair` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualModPair` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualRatPair_cast` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualRatPair_symm` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualRatPair_add_left` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualRatPair_zsmul_left` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualModPair_zero_right` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualModPair_symm` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualModPair_zero_left` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualModPair_add_left` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualModPair_add_right` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualModPair_zsmul_left` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualModPair_zsmul_right` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDualModPairLinear` | `Graphes/IntegralDiscriminantPairing.lean` | privé |
| Mission021H | `intrinsicDiscriminantPairRight` | `Graphes/IntegralDiscriminantPairing.lean` | privé |
| Mission021H | `intrinsicDiscriminantPair` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDiscriminantPair_mk` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDiscriminantPair_symm` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDiscriminantPair_inverseGram` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDiscriminantPair_basis_independent` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicDiscriminantPair_nondegenerate` | `Graphes/IntegralDiscriminantPairing.lean` | public |
| Mission021H | `intrinsicProjection_mem_dual` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicIntegralProjection` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicIntegralProjection_inner` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicIntegralProjection_coordinates` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicIntegralProjection_surjective_of_identityBlock` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCycleProjection_surjective` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCutProjection_surjective` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCutProjection_eq_transfer` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCycleProjection_eq_complement` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsic_exists_spanningTree` | `Graphes/GraphicLatticeDiscriminant.lean` | privé |
| Mission021H | `intrinsicUnitTransfer_det_isUnit` | `Graphes/GraphicLatticeDiscriminant.lean` | privé |
| Mission021H | `intrinsicCycleProjection_surjective_connected` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCutProjection_surjective_connected` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCutProjection_eq_transfer_connected` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCycleProjection_eq_complement_connected` | intrinsicCycleProjection_eq_complement (généralisation) | Substitution ou mutualisation |
| Mission021H | `intrinsicCycleSpan_integral_iff` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCutSpan_integral_iff` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicDiscriminantProjection` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicDiscriminantProjection_surjective` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicIntegralProjection_eq_self` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicDiscriminantProjection_lattice_le_ker` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicIntegralProjection_eq_zero_of_orthogonal` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCycleProjection_zero_on_cut` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCutProjection_zero_on_cycle` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCycleDiscriminant_sup_le_ker` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCutDiscriminant_sup_le_ker` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCycleDiscriminant_ker_eq` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCutDiscriminant_ker_eq` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicEdgeCycleDiscriminantEquiv` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicEdgeCutDiscriminantEquiv` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCycleCutDiscriminantEquiv` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicEdgeCycleDiscriminantEquiv_class` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicEdgeCutDiscriminantEquiv_class` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCycleCutDiscriminantEquiv_class` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021H | `intrinsicCycleCutDiscriminantEquiv_ground_independent` | `Graphes/GraphicLatticeDiscriminant.lean` | public |
| Mission021I | `edgeCriticalCycleDiscriminantEquiv` | intrinsicEdgeCycleDiscriminantEquiv | Substitution ou mutualisation |
| Mission021I | `edgeCriticalCutDiscriminantEquiv` | intrinsicEdgeCutDiscriminantEquiv | Substitution ou mutualisation |
| Mission021I | `intrinsicCycleCriticalEquiv` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCutCriticalEquiv` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCycleCriticalEquiv_class` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCutCriticalEquiv_class` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCycleCutCritical_compatibility` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCycleCriticalEquiv_changeGround` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCutCriticalEquiv_changeGround` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicGraphicProjection_inner_sum` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicGraphicRatPair_sum` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicGraphicDiscriminantPair_sum_class` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCycleCutDiscriminantPair_opposite` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicDualEquivOfEq` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicDiscriminantEquivOfEq` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicDualEquivOfEq_inner` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicDualEquivOfEq_projection` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicDiscriminantEquivOfEq_mk` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicDiscriminantEquivOfEq_projection` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicDiscriminantEquivOfEq_pair` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCycleCutDualEquiv` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCutCycleDualEquiv` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCycleCutDiscriminantEquiv` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCutCycleDiscriminantEquiv` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCycleCutDualEquiv_inner` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCutCycleDualEquiv_inner` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCycleCutDiscriminantEquiv_pair` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCutCycleDiscriminantEquiv_pair` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicDiscriminantEdgeClass` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCycleCutDiscriminantEquiv_edgeClass` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCycleCutDiscriminantEquiv_edgeClass` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCutCycleDiscriminantEquiv_edgeClass` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCycleCriticalEquiv_edgeClass` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `intrinsicCutCriticalEquiv_edgeClass` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCycleCutCritical_compatibility` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021I | `incidenceDualCutCycleCritical_compatibility` | `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | public |
| Mission021M | `Edge` | TriangleEdge (historique) | Substitution ou mutualisation |
| Mission021M | `triangle` | metricTriangle (historique) | Substitution ou mutualisation |
| Mission021M | `triangle_tree_count` | metricTriangle_tree_count (historique) | Substitution ou mutualisation |
| Mission021M | `triangle_reaches_zero` | metricTriangle_reaches (historique) | Substitution ou mutualisation |
| Mission021M | `triangle_cycle_discriminant_card` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cut_discriminant_card` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cycle_discriminant_finite` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cut_discriminant_finite` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `cycleVector` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `cycleVector_mem` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cycleVector_generates` | `Certification/IncidenceLatticeDiscriminant.lean` | privé |
| Mission021M | `cycleVector_embedding_mem` | `Certification/IncidenceLatticeDiscriminant.lean` | privé |
| Mission021M | `triangle_cycleSpan_eq` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `cycleVector_inner_self` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `polarUnit` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `polarUnit_inner_cycleVector` | `Certification/IncidenceLatticeDiscriminant.lean` | privé |
| Mission021M | `polarUnit_inner_self` | `Certification/IncidenceLatticeDiscriminant.lean` | privé |
| Mission021M | `triangle_cycleProjection_polarUnit` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cutProjection_polarUnit` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cycleProjection_inner_self` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cutProjection_inner_self` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cycleRatPair` | `Certification/IncidenceLatticeDiscriminant.lean` | privé |
| Mission021M | `triangle_cutRatPair` | `Certification/IncidenceLatticeDiscriminant.lean` | privé |
| Mission021M | `triangle_cyclePair` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cutPair` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_polarClasses_correspond` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_pair_sum` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cycleClass_ne_zero` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cutClass_ne_zero` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cycleClass_order` | `Certification/IncidenceLatticeDiscriminant.lean` | public |
| Mission021M | `triangle_cutClass_order` | `Certification/IncidenceLatticeDiscriminant.lean` | public |

## 5. Déclarations supplémentaires

| Déclaration | Module |
|---|---|
| `intrinsicDiscriminantPairOfBasis` | `Graphes/IntegralDiscriminantPairing.lean` |
| `intrinsicDiscriminantPairOfBasis_inverseGram` | `Graphes/IntegralDiscriminantPairing.lean` |
| `intrinsicDiscriminantPairOfBasis_mk` | `Graphes/IntegralDiscriminantPairing.lean` |
| `intrinsicDiscriminantPairOfBasis_nondegenerate` | `Graphes/IntegralDiscriminantPairing.lean` |
| `intrinsicDiscriminantPairOfBasis_symm` | `Graphes/IntegralDiscriminantPairing.lean` |
| `intrinsicDiscriminantPair_eq_ofBasis` | `Graphes/IntegralDiscriminantPairing.lean` |
| `intrinsicRatGram_inverse_mulVec_cast` | `Graphes/IntegralLatticeDiscriminant.lean` |

## 6. Certification et conservation

Contrôle officiel 134b du 22 décembre 2026 à 17:51:05 UTC : 420 modules, 3896 jobs Lake, 4038 déclarations de la sélection historique, 7190 constantes distinctes. Zéro avertissement, anomalie, divergence ou axiome non usuel. Couverture nominative 163/163. Conservation historique 6938/6938 ; 252 constantes nouvelles. Aucun changement de signature, type, corps normalisé, nature ou axiomes.

Variation d’origine qualifiée : Rat.castHom.congr_simp, de Reseaux.ZeroExtendRational vers Graphes.IntegralLatticeDiscriminant, types et corps identiques. Deux imports directs redondants conservés pour expliciter les dépendances : Fondations.IntegerMatrixCokernelCard et Reseaux.GroupesCritiques.CriticalEdgeClasses.

Rapport : `temp/controle134-i79o4u5z/rapport.json`.

SHA-256 : `eaa60f2aa3efe31d695de0ddc78c1827f88aba180df0d165cc19631a438215af`.

Agrégat scientifique : `6c3c465bcc3bae91eaca46ee1f90aafce64b73959c654025f7da2f32ee6929b6`.

## 7. Empreintes des sources officielles

| Source | SHA-256 |
|---|---|
| `Fondations/IntegralLatticeDual.lean` | `eb38454a10b97674fc71218b91ad148d37e4ff7b08a139583b5f094912f45fcc` |
| `Graphes/IntegralLatticeDiscriminant.lean` | `e4a7bde2d99b27ee3c60ec34bea3543b80db57811ac1493e1616593c86e13e09` |
| `Graphes/IntegralDiscriminantPairing.lean` | `9cf938f3ccbf38e21de56ac1ba067dd95232c58b616c07ab21027170c2bec942` |
| `Graphes/GraphicLatticeDiscriminant.lean` | `45b0cb6ec6e4a155b9b719150591a72a5c23e7372ab9e6c81d6719efe1c8806c` |
| `Reseaux/GroupesCritiques/CriticalDiscriminant.lean` | `468dbd33b8be1a50aea79669c46160dcd216780fa174581884c1d121c4f583a6` |
| `Certification/IncidenceLatticeDiscriminant.lean` | `be30ad406c68d7f289b584300a79e7d82e5f45d40d65fe043307bb3d6451bdf1` |

IX.K.4 et IX.L non engagées. Publication du lot 193 explicitement autorisée après approbation P3.
