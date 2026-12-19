# Étude 185 — Registre scientifique d'intégration du test B

Référence : [étude 184](ETUDE-184-IX-J-1.md), [expertise A](ETUDE-185-TEST-A.md),
[bilan 185](../BILANS/BILAN-185.md).
Rapport A reproduit à l'identique du fichier transmis, SHA-256 `5101db62a85a699a70697a3a29955b671953c55c289ef1b23a0cb15b21db755c`.
Les six missions originales restent dans le laboratoire ; ce registre
retrace leur intégration et non leur remplacement.

## Résultats effectivement certifiés

| Module | Déclarations | Contenu |
| --- | ---: | --- |
| [`WeightedLaplacian.lean`](../../Reseaux/WeightedLaplacian.lean) | 18 | laplacien pondéré complet/réduit sur anneau commutatif ; identités, orientation, morphisme, spécialisation |
| [`WeightedCurrent.lean`](../../Reseaux/WeightedCurrent.lean) | 15 | courant physique, loi d'Ohm, Kirchhoff, parcours fermés, Green |
| [`WeightedEnergy.lean`](../../Reseaux/WeightedEnergy.lean) | 17 | énergies, semi-positivité, noyau, composantes, orientation |
| [`WeightedReducedLaplacian.lean`](../../Reseaux/WeightedReducedLaplacian.lean) | 11 | positivité définie, (non-)inversibilité, déterminant, symétrie |
| [`WeightedDirichlet.lean`](../../Reseaux/WeightedDirichlet.lean) | 9 | problème aux limites, sources équilibrées, unicité, compatibilité |
| [`WeightedDirichletPrinciple.lean`](../../Reseaux/WeightedDirichletPrinciple.lean) | 9 | décomposition, minimum, égalité, troncature et bornes |
| [`WeightedThomsonPrinciple.lean`](../../Reseaux/WeightedThomsonPrinciple.lean) | 5 | orthogonalité résistive, minimum des flots, unicité |
| [`WeightedEffectiveResistance.lean`](../../Reseaux/WeightedEffectiveResistance.lean) | 26 | potentiel à deux pôles, conductance, résistance, normalisation et minima |
| [`WeightedEffectiveResistanceProperties.lean`](../../Reseaux/WeightedEffectiveResistanceProperties.lean) | 7 | symétrie, homogénéité, monotonie de Rayleigh |
| [`WeightedTransferForms.lean`](../../Reseaux/WeightedTransferForms.lean) | 24 | potentiels mis à la masse, formes de transfert, réciprocité et résistance |
| [`WeightedTransferCoefficients.lean`](../../Reseaux/WeightedTransferCoefficients.lean) | 12 | coefficients de potentiel et de courant, boucles, sol et réciprocité pondérée |
| [`WeightedCompatibility.lean`](../../Reseaux/WeightedCompatibility.lean) | 11 | raccordement aux réseaux unitaires et à IX.I |
| [`WeightedReorientation.lean`](../../Reseaux/WeightedReorientation.lean) | 10 | invariance électrique et transformation signée des transferts |
| [`SourceReorientation.lean`](../../Reseaux/SourceReorientation.lean) | 1 | source élémentaire réorientée, auxiliaire indépendant de la pondération |
| [`WeightedRational.lean`](../../Reseaux/WeightedRational.lean) | 13 | transport exact rationnel–réel des matrices et grandeurs électriques |
| [`ZeroExtendRational.lean`](../../Reseaux/ZeroExtendRational.lean) | 1 | extension par zéro et injection rationnel–réel |
| [`WeightedRegression.lean`](../../Reseaux/WeightedRegression.lean) | 27 | cinq familles de certificats et certificat supplémentaire des conventions de transfert |

Les noms complets ci-dessous sont ceux de Lean. La classification A–D
d'origine demeure dans le rapport A, le registre constate les destinations
effectives. Les preuves peuvent avoir été adaptées aux imports ou à la
convention de transfert même si leur nom est inchangé. Pour E5, voir
WeightedDirichlet (existence de potentiel équilibré) et
WeightedThomsonPrinciple (caractérisation) complétés par WeightedCurrent
(divergence, neutralité des boucles).

### Adaptations scientifiques

1. Convention injection puis mesure : weightedSourceTransfer, ainsi que
   les expressions dotProduct, somme contre potentiel, additivité,
   homogénéité, indépendance du sol, énergie croisée, transfert d'arête,
   égalités unitaires et expressions rationnelles sont mises en cohérence.
   La forme bilinéaire matricielle conserve sa convention naturelle
   (mesure, injection). Les résultats de symétrie et les hypothèses de
   positivité et d'accessibilité sont préservés.
2. weighted_pairSource_reverse non intégré ; le théorème historique
   Theorie.Reseaux.pairSource_reverse, plus général, est réutilisé.
3. weightedPairSource_reorient devient pairSource_reorient (module
   SourceReorientation), weighted_zeroExtend_ratCast devient
   zeroExtend_ratCast (module ZeroExtendRational).
4. Certificat supplémentaire weightedMixed_transfer_convention intégré
   dans WeightedRegression ; premier essai B-002 échoué sur la conversion
   de l'égalité de fonctions, résolu dans B-002a par application point
   par point et examen des deux valeurs de Bool. Énoncé inchangé.
5. Les 17 modules reprennent les espaces de noms historiques, avec
   imports limités aux dépendances du projet et de Mathlib, aucune
   dépendance au laboratoire. Les directives axiomatiques utilisent
   les noms qualifiés ; pas de suppression de linter.

## Correspondances déclaratives

215 déclarations expérimentales retenues et un certificat ajouté.
La redondance est explicitement indiquée.

### WeightedLaplacian (18)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 006 | `Theorie.Reseaux.Network.weightedLaplacian` | `Theorie.Reseaux.Network.weightedLaplacian` | def |
| 006 | `Theorie.Reseaux.Network.weightedLaplacian_apply` | `Theorie.Reseaux.Network.weightedLaplacian_apply` | theorem |
| 006 | `Theorie.Reseaux.Network.weightedLaplacian_transpose` | `Theorie.Reseaux.Network.weightedLaplacian_transpose` | theorem |
| 006 | `Theorie.Reseaux.Network.weightedLaplacian_row_sum` | `Theorie.Reseaux.Network.weightedLaplacian_row_sum` | theorem |
| 006 | `Theorie.Reseaux.Network.weightedLaplacian_column_sum` | `Theorie.Reseaux.Network.weightedLaplacian_column_sum` | theorem |
| 006 | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_const` | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_const` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedLaplacian_add` | `Theorie.Reseaux.Network.weightedLaplacian_add` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedLaplacian_smul` | `Theorie.Reseaux.Network.weightedLaplacian_smul` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedLaplacian_eq_of_eq_on_nonloops` | `Theorie.Reseaux.Network.weightedLaplacian_eq_of_eq_on_nonloops` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedLaplacian_reorient` | `Theorie.Reseaux.Network.weightedLaplacian_reorient` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedLaplacian_map` | `Theorie.Reseaux.Network.weightedLaplacian_map` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedLaplacian_one` | `Theorie.Reseaux.Network.weightedLaplacian_one` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedReducedLaplacian` | `Theorie.Reseaux.Network.weightedReducedLaplacian` | def |
| 007 | `Theorie.Reseaux.Network.weightedReducedLaplacian_eq_gram` | `Theorie.Reseaux.Network.weightedReducedLaplacian_eq_gram` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_div` | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_div` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedLaplacian_smul_mulVec_apply` | `Theorie.Reseaux.Network.weightedLaplacian_smul_mulVec_apply` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedReducedLaplacian_one` | `Theorie.Reseaux.Network.weightedReducedLaplacian_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedReducedLaplacian_reorient` | `Theorie.Reseaux.Network.weightedReducedLaplacian_reorient` | theorem |

### WeightedCurrent (15)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 007 | `Theorie.Reseaux.Network.weightedCurrent` | `Theorie.Reseaux.Network.weightedCurrent` | def |
| 007 | `Theorie.Reseaux.Network.weightedCurrent_eq_mulVec` | `Theorie.Reseaux.Network.weightedCurrent_eq_mulVec` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedCurrent_ohm` | `Theorie.Reseaux.Network.weightedCurrent_ohm` | theorem |
| 007 | `Theorie.Reseaux.Network.incidence_weightedCurrent` | `Theorie.Reseaux.Network.incidence_weightedCurrent` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedCurrent_divergence_eq_iff` | `Theorie.Reseaux.Network.weightedCurrent_divergence_eq_iff` | theorem |
| 007 | `Theorie.Reseaux.Network.sum_incidence_mulVec` | `Theorie.Reseaux.Network.sum_incidence_mulVec` | theorem |
| 007 | `Theorie.Reseaux.Network.sum_oriented_voltage_closed` | `Theorie.Reseaux.Network.sum_oriented_voltage_closed` | theorem |
| 007 | `Theorie.Reseaux.Network.sum_oriented_resistive_voltage_closed` | `Theorie.Reseaux.Network.sum_oriented_resistive_voltage_closed` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedCurrent_orthogonal_of_flow_divergence_zero` | `Theorie.Reseaux.Network.weightedCurrent_orthogonal_of_flow_divergence_zero` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedCurrent_green` | `Theorie.Reseaux.Network.weightedCurrent_green` | theorem |
| 007 | `Theorie.Reseaux.Network.weightedLaplacian_green` | `Theorie.Reseaux.Network.weightedLaplacian_green` | theorem |
| 008 | `Theorie.Reseaux.Network.sum_weightedLaplacian_mulVec` | `Theorie.Reseaux.Network.sum_weightedLaplacian_mulVec` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedCurrent_loop` | `Theorie.Reseaux.Network.weightedCurrent_loop` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrent_one` | `Theorie.Reseaux.Network.weightedCurrent_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrent_reorient` | `Theorie.Reseaux.Network.weightedCurrent_reorient` | theorem |

### WeightedEnergy (17)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 008 | `Theorie.Reseaux.Network.weightedEnergy` | `Theorie.Reseaux.Network.weightedEnergy` | def |
| 008 | `Theorie.Reseaux.weightedFlowEnergy` | `Theorie.Reseaux.weightedFlowEnergy` | def |
| 008 | `Theorie.Reseaux.Network.weightedLaplacian_quadratic_eq_energy` | `Theorie.Reseaux.Network.weightedLaplacian_quadratic_eq_energy` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedEnergy_eq_flowEnergy` | `Theorie.Reseaux.Network.weightedEnergy_eq_flowEnergy` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedEnergy_nonneg` | `Theorie.Reseaux.Network.weightedEnergy_nonneg` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedLaplacian_posSemidef` | `Theorie.Reseaux.Network.weightedLaplacian_posSemidef` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedEnergy_eq_zero_iff` | `Theorie.Reseaux.Network.weightedEnergy_eq_zero_iff` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_eq_zero_iff_current` | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_eq_zero_iff_current` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_eq_zero_iff_reaches` | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_eq_zero_iff_reaches` | theorem |
| 009 | `Theorie.Reseaux.weightedFlowEnergy_nonneg` | `Theorie.Reseaux.weightedFlowEnergy_nonneg` | theorem |
| 009 | `Theorie.Reseaux.weightedFlowEnergy_eq_zero_iff` | `Theorie.Reseaux.weightedFlowEnergy_eq_zero_iff` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEnergy_const_sub` | `Theorie.Reseaux.Network.weightedEnergy_const_sub` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEnergy_mono` | `Theorie.Reseaux.Network.weightedEnergy_mono` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEnergy_one` | `Theorie.Reseaux.Network.weightedEnergy_one` | theorem |
| 011 | `Theorie.Reseaux.weightedFlowEnergy_one` | `Theorie.Reseaux.weightedFlowEnergy_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEnergy_reorient` | `Theorie.Reseaux.Network.weightedEnergy_reorient` | theorem |
| 011 | `Theorie.Reseaux.weightedFlowEnergy_reorient` | `Theorie.Reseaux.weightedFlowEnergy_reorient` | theorem |

### WeightedReducedLaplacian (11)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 008 | `Theorie.Reseaux.Network.weightedReducedLaplacian_mulVec` | `Theorie.Reseaux.Network.weightedReducedLaplacian_mulVec` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedReducedLaplacian_posDef` | `Theorie.Reseaux.Network.weightedReducedLaplacian_posDef` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedReducedLaplacian_isUnit` | `Theorie.Reseaux.Network.weightedReducedLaplacian_isUnit` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedReducedLaplacian_injective` | `Theorie.Reseaux.Network.weightedReducedLaplacian_injective` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_pos` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_pos` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_ne_zero` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_ne_zero` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedReducedLaplacian_inverse_spec` | `Theorie.Reseaux.Network.weightedReducedLaplacian_inverse_spec` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_eq_zero_of_not_reaches` | `Theorie.Reseaux.Network.weightedReducedLaplacian_det_eq_zero_of_not_reaches` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedReducedLaplacian_isUnit_iff` | `Theorie.Reseaux.Network.weightedReducedLaplacian_isUnit_iff` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedReducedLaplacian_transpose` | `Theorie.Reseaux.Network.weightedReducedLaplacian_transpose` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedReducedLaplacian_inverse_transpose` | `Theorie.Reseaux.Network.weightedReducedLaplacian_inverse_transpose` | theorem |

### WeightedDirichlet (9)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 008 | `Theorie.Reseaux.Network.weightedDirichlet_unique` | `Theorie.Reseaux.Network.weightedDirichlet_unique` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedDirichletPotential` | `Theorie.Reseaux.Network.weightedDirichletPotential` | def |
| 008 | `Theorie.Reseaux.Network.weightedDirichletPotential_spec` | `Theorie.Reseaux.Network.weightedDirichletPotential_spec` | theorem |
| 008 | `Theorie.Reseaux.Network.existsUnique_weightedDirichlet` | `Theorie.Reseaux.Network.existsUnique_weightedDirichlet` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedDirichlet_interior_eq_inv` | `Theorie.Reseaux.Network.weightedDirichlet_interior_eq_inv` | theorem |
| 008 | `Theorie.Reseaux.Network.exists_weightedGroundedPotential` | `Theorie.Reseaux.Network.exists_weightedGroundedPotential` | theorem |
| 008 | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_eq_iff_add_const` | `Theorie.Reseaux.Network.weightedLaplacian_mulVec_eq_iff_add_const` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedDirichletPotential_one` | `Theorie.Reseaux.Network.weightedDirichletPotential_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedDirichletPotential_reorient` | `Theorie.Reseaux.Network.weightedDirichletPotential_reorient` | theorem |

### WeightedDirichletPrinciple (9)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 009 | `Theorie.Reseaux.Network.weightedEnergy_eq_add_of_harmonic` | `Theorie.Reseaux.Network.weightedEnergy_eq_add_of_harmonic` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedEnergy_le_of_harmonic` | `Theorie.Reseaux.Network.weightedEnergy_le_of_harmonic` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedEnergy_eq_iff_current_eq_of_harmonic` | `Theorie.Reseaux.Network.weightedEnergy_eq_iff_current_eq_of_harmonic` | theorem |
| 009 | `Theorie.Reseaux.Network.eq_of_weightedEnergy_eq_of_harmonic` | `Theorie.Reseaux.Network.eq_of_weightedEnergy_eq_of_harmonic` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedEnergy_intervalTruncation_le` | `Theorie.Reseaux.Network.weightedEnergy_intervalTruncation_le` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedDirichlet_interval_bounds` | `Theorie.Reseaux.Network.weightedDirichlet_interval_bounds` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedUnitPotential_bounds` | `Theorie.Reseaux.Network.weightedUnitPotential_bounds` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedUnitPotential_abs_gradient_le_one` | `Theorie.Reseaux.Network.weightedUnitPotential_abs_gradient_le_one` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedUnitPotential_abs_current_le` | `Theorie.Reseaux.Network.weightedUnitPotential_abs_current_le` | theorem |

### WeightedThomsonPrinciple (5)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 009 | `Theorie.Reseaux.Network.weightedCurrent_orthogonal_of_same_divergence` | `Theorie.Reseaux.Network.weightedCurrent_orthogonal_of_same_divergence` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedFlowEnergy_eq_add_of_same_divergence` | `Theorie.Reseaux.Network.weightedFlowEnergy_eq_add_of_same_divergence` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedFlowEnergy_le_of_same_divergence` | `Theorie.Reseaux.Network.weightedFlowEnergy_le_of_same_divergence` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedFlowEnergy_eq_iff_of_same_divergence` | `Theorie.Reseaux.Network.weightedFlowEnergy_eq_iff_of_same_divergence` | theorem |
| 009 | `Theorie.Reseaux.Network.weightedCurrent_eq_iff_orthogonal_of_same_divergence` | `Theorie.Reseaux.Network.weightedCurrent_eq_iff_orthogonal_of_same_divergence` | theorem |

### WeightedEffectiveResistance (26)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 010 | `Theorie.Reseaux.Network.IsWeightedUnitPotential` | `Theorie.Reseaux.Network.IsWeightedUnitPotential` | def |
| 010 | `Theorie.Reseaux.Network.weightedUnitPotential` | `Theorie.Reseaux.Network.weightedUnitPotential` | def |
| 010 | `Theorie.Reseaux.Network.weightedUnitPotential_spec` | `Theorie.Reseaux.Network.weightedUnitPotential_spec` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedUnitPotential_unique` | `Theorie.Reseaux.Network.weightedUnitPotential_unique` | theorem |
| 010 | `Theorie.Reseaux.Network.existsUnique_weightedUnitPotential` | `Theorie.Reseaux.Network.existsUnique_weightedUnitPotential` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance` | `Theorie.Reseaux.Network.weightedEffectiveConductance` | def |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_eq_of_unitPotential` | `Theorie.Reseaux.Network.weightedEffectiveConductance_eq_of_unitPotential` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedUnitPotential_sink` | `Theorie.Reseaux.Network.weightedUnitPotential_sink` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_eq_energy` | `Theorie.Reseaux.Network.weightedEffectiveConductance_eq_energy` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_le_energy` | `Theorie.Reseaux.Network.weightedEffectiveConductance_le_energy` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_eq_energy_iff` | `Theorie.Reseaux.Network.weightedEffectiveConductance_eq_energy_iff` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_nonneg` | `Theorie.Reseaux.Network.weightedEffectiveConductance_nonneg` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_pos` | `Theorie.Reseaux.Network.weightedEffectiveConductance_pos` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_eq_zero_iff` | `Theorie.Reseaux.Network.weightedEffectiveConductance_eq_zero_iff` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveResistance` | `Theorie.Reseaux.Network.weightedEffectiveResistance` | def |
| 010 | `Theorie.Reseaux.Network.weightedUnitCurrentPotential` | `Theorie.Reseaux.Network.weightedUnitCurrentPotential` | def |
| 010 | `Theorie.Reseaux.Network.weightedUnitFlow` | `Theorie.Reseaux.Network.weightedUnitFlow` | def |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveResistance_pos` | `Theorie.Reseaux.Network.weightedEffectiveResistance_pos` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_boundary` | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_boundary` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedUnitFlow_eq_div` | `Theorie.Reseaux.Network.weightedUnitFlow_eq_div` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_laplacian` | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_laplacian` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedUnitFlow_divergence` | `Theorie.Reseaux.Network.weightedUnitFlow_divergence` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedUnitFlow_spec` | `Theorie.Reseaux.Network.weightedUnitFlow_spec` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveResistance_eq_flowEnergy` | `Theorie.Reseaux.Network.weightedEffectiveResistance_eq_flowEnergy` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveResistance_le_flowEnergy` | `Theorie.Reseaux.Network.weightedEffectiveResistance_le_flowEnergy` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveResistance_eq_flowEnergy_iff` | `Theorie.Reseaux.Network.weightedEffectiveResistance_eq_flowEnergy_iff` | theorem |

### WeightedEffectiveResistanceProperties (7)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_symm` | `Theorie.Reseaux.Network.weightedEffectiveConductance_symm` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveResistance_symm` | `Theorie.Reseaux.Network.weightedEffectiveResistance_symm` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedUnitPotential_smul` | `Theorie.Reseaux.Network.weightedUnitPotential_smul` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_smul` | `Theorie.Reseaux.Network.weightedEffectiveConductance_smul` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveResistance_smul` | `Theorie.Reseaux.Network.weightedEffectiveResistance_smul` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveConductance_mono` | `Theorie.Reseaux.Network.weightedEffectiveConductance_mono` | theorem |
| 010 | `Theorie.Reseaux.Network.weightedEffectiveResistance_antitone` | `Theorie.Reseaux.Network.weightedEffectiveResistance_antitone` | theorem |

### WeightedTransferForms (24)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 011 | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential` | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential` | def |
| 011 | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_ground` | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_ground` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_interior` | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_interior` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_unique` | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_unique` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_laplacian` | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_laplacian` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedGroundedTransferForm` | `Theorie.Reseaux.Network.weightedGroundedTransferForm` | def |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer` | `Theorie.Reseaux.Network.weightedSourceTransfer` | def |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_dotProduct` | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_dotProduct` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_sum_mul_potential` | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_sum_mul_potential` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedGroundedTransferForm_isSymm` | `Theorie.Reseaux.Network.weightedGroundedTransferForm_isSymm` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_symm` | `Theorie.Reseaux.Network.weightedSourceTransfer_symm` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_add_left` | `Theorie.Reseaux.Network.weightedSourceTransfer_add_left` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_add_right` | `Theorie.Reseaux.Network.weightedSourceTransfer_add_right` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_smul_left` | `Theorie.Reseaux.Network.weightedSourceTransfer_smul_left` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_smul_right` | `Theorie.Reseaux.Network.weightedSourceTransfer_smul_right` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_ground_independent` | `Theorie.Reseaux.Network.weightedSourceTransfer_ground_independent` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_gradient_pairing` | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_gradient_pairing` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_current_pairing` | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_current_pairing` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_energy` | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_energy` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_flowEnergy` | `Theorie.Reseaux.Network.weightedSourceTransfer_eq_flowEnergy` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_nonneg` | `Theorie.Reseaux.Network.weightedSourceTransfer_nonneg` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_pos` | `Theorie.Reseaux.Network.weightedSourceTransfer_pos` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEffectiveResistance_eq_sourceTransfer` | `Theorie.Reseaux.Network.weightedEffectiveResistance_eq_sourceTransfer` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEffectiveResistance_eq_grounded_inverse` | `Theorie.Reseaux.Network.weightedEffectiveResistance_eq_grounded_inverse` | theorem |

### WeightedTransferCoefficients (12)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 011 | `Theorie.Reseaux.Network.weightedPotentialTransfer` | `Theorie.Reseaux.Network.weightedPotentialTransfer` | def |
| 011 | `Theorie.Reseaux.Network.weightedCurrentTransfer` | `Theorie.Reseaux.Network.weightedCurrentTransfer` | def |
| 011 | `Theorie.Reseaux.Network.weightedPotentialTransfer_symm` | `Theorie.Reseaux.Network.weightedPotentialTransfer_symm` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrentTransfer_reciprocity` | `Theorie.Reseaux.Network.weightedCurrentTransfer_reciprocity` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedPotentialTransfer_loop_source` | `Theorie.Reseaux.Network.weightedPotentialTransfer_loop_source` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedPotentialTransfer_loop_target` | `Theorie.Reseaux.Network.weightedPotentialTransfer_loop_target` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedPotentialTransfer_eq_current` | `Theorie.Reseaux.Network.weightedPotentialTransfer_eq_current` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrentTransfer_eq_weightedCurrent` | `Theorie.Reseaux.Network.weightedCurrentTransfer_eq_weightedCurrent` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedPotentialTransfer_ground_independent` | `Theorie.Reseaux.Network.weightedPotentialTransfer_ground_independent` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrentTransfer_ground_independent` | `Theorie.Reseaux.Network.weightedCurrentTransfer_ground_independent` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrentTransfer_loop_source` | `Theorie.Reseaux.Network.weightedCurrentTransfer_loop_source` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrentTransfer_loop_target` | `Theorie.Reseaux.Network.weightedCurrentTransfer_loop_target` | theorem |

### WeightedCompatibility (11)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 011 | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_one` | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedGroundedTransferForm_one` | `Theorie.Reseaux.Network.weightedGroundedTransferForm_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_one` | `Theorie.Reseaux.Network.weightedSourceTransfer_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedPotentialTransfer_one` | `Theorie.Reseaux.Network.weightedPotentialTransfer_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrentTransfer_one` | `Theorie.Reseaux.Network.weightedCurrentTransfer_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedUnitPotential_one` | `Theorie.Reseaux.Network.weightedUnitPotential_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEffectiveConductance_one` | `Theorie.Reseaux.Network.weightedEffectiveConductance_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEffectiveResistance_one` | `Theorie.Reseaux.Network.weightedEffectiveResistance_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_one` | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_one` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedUnitFlow_one` | `Theorie.Reseaux.Network.weightedUnitFlow_one` | theorem |
| 011 | `Theorie.Reseaux.Network.isWeightedUnitPotential_one_iff` | `Theorie.Reseaux.Network.isWeightedUnitPotential_one_iff` | theorem |

### WeightedReorientation (10)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 011 | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_reorient` | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_reorient` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedGroundedTransferForm_reorient` | `Theorie.Reseaux.Network.weightedGroundedTransferForm_reorient` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_reorient` | `Theorie.Reseaux.Network.weightedSourceTransfer_reorient` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedUnitPotential_reorient` | `Theorie.Reseaux.Network.weightedUnitPotential_reorient` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEffectiveConductance_reorient` | `Theorie.Reseaux.Network.weightedEffectiveConductance_reorient` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEffectiveResistance_reorient` | `Theorie.Reseaux.Network.weightedEffectiveResistance_reorient` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_reorient` | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_reorient` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedUnitFlow_reorient` | `Theorie.Reseaux.Network.weightedUnitFlow_reorient` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedPotentialTransfer_reorient` | `Theorie.Reseaux.Network.weightedPotentialTransfer_reorient` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrentTransfer_reorient` | `Theorie.Reseaux.Network.weightedCurrentTransfer_reorient` | theorem |

### SourceReorientation (1)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 011 | `Theorie.Reseaux.Network.weightedPairSource_reorient` | `Theorie.Reseaux.Network.pairSource_reorient` | theorem |

### WeightedRational (13)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 011 | `Theorie.Reseaux.Network.weightedReducedLaplacian_ratCast` | `Theorie.Reseaux.Network.weightedReducedLaplacian_ratCast` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedReducedLaplacian_rat_isUnit` | `Theorie.Reseaux.Network.weightedReducedLaplacian_rat_isUnit` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedReducedLaplacian_inverse_ratCast` | `Theorie.Reseaux.Network.weightedReducedLaplacian_inverse_ratCast` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedCurrent_ratCast` | `Theorie.Reseaux.Network.weightedCurrent_ratCast` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_ratCast` | `Theorie.Reseaux.Network.weightedGroundedGeneralPotential_ratCast` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_ratCast` | `Theorie.Reseaux.Network.weightedSourceTransfer_ratCast` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedSourceTransfer_inverse_ratCast` | `Theorie.Reseaux.Network.weightedSourceTransfer_inverse_ratCast` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedDirichletPotential_ratCast` | `Theorie.Reseaux.Network.weightedDirichletPotential_ratCast` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedUnitPotential_exists_rat` | `Theorie.Reseaux.Network.weightedUnitPotential_exists_rat` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEffectiveConductance_exists_rat` | `Theorie.Reseaux.Network.weightedEffectiveConductance_exists_rat` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedEffectiveResistance_exists_rat` | `Theorie.Reseaux.Network.weightedEffectiveResistance_exists_rat` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_exists_rat` | `Theorie.Reseaux.Network.weightedUnitCurrentPotential_exists_rat` | theorem |
| 011 | `Theorie.Reseaux.Network.weightedUnitFlow_exists_rat` | `Theorie.Reseaux.Network.weightedUnitFlow_exists_rat` | theorem |

### ZeroExtendRational (1)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 011 | `Theorie.Reseaux.weighted_zeroExtend_ratCast` | `Theorie.Reseaux.zeroExtend_ratCast` | theorem |

### WeightedRegression (27)

| Mission | Déclaration d'origine | Déclaration intégrée (nom complet) | Nature |
| --- | --- | --- | --- |
| 011 | `Theorie.Reseaux.Elementary.weightedSeries_positive` | `Theorie.Reseaux.Elementary.weightedSeries_positive` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedSeries_voltage_spec` | `Theorie.Reseaux.Elementary.weightedSeries_voltage_spec` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedSeries_unitPotential` | `Theorie.Reseaux.Elementary.weightedSeries_unitPotential` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedSeries_conductance` | `Theorie.Reseaux.Elementary.weightedSeries_conductance` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedSeries_resistance` | `Theorie.Reseaux.Elementary.weightedSeries_resistance` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedSeries_voltage_currents` | `Theorie.Reseaux.Elementary.weightedSeries_voltage_currents` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedSeries_unitFlow` | `Theorie.Reseaux.Elementary.weightedSeries_unitFlow` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedMixed_positive` | `Theorie.Reseaux.Elementary.weightedMixed_positive` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedMixed_voltage_spec` | `Theorie.Reseaux.Elementary.weightedMixed_voltage_spec` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedMixed_unitPotential` | `Theorie.Reseaux.Elementary.weightedMixed_unitPotential` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedMixed_conductance` | `Theorie.Reseaux.Elementary.weightedMixed_conductance` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedMixed_reaches` | `Theorie.Reseaux.Elementary.weightedMixed_reaches` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedMixed_resistance` | `Theorie.Reseaux.Elementary.weightedMixed_resistance` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedMixed_voltage_currents` | `Theorie.Reseaux.Elementary.weightedMixed_voltage_currents` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedMixed_unitFlow` | `Theorie.Reseaux.Elementary.weightedMixed_unitFlow` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedDisconnected_positive` | `Theorie.Reseaux.Elementary.weightedDisconnected_positive` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedDisconnected_not_reaches` | `Theorie.Reseaux.Elementary.weightedDisconnected_not_reaches` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedDisconnected_conductance` | `Theorie.Reseaux.Elementary.weightedDisconnected_conductance` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedDisconnected_no_unitFlow` | `Theorie.Reseaux.Elementary.weightedDisconnected_no_unitFlow` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedSingular_not_reaches_boundary` | `Theorie.Reseaux.Elementary.weightedSingular_not_reaches_boundary` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedSingular_det_zero` | `Theorie.Reseaux.Elementary.weightedSingular_det_zero` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedSingular_not_isUnit` | `Theorie.Reseaux.Elementary.weightedSingular_not_isUnit` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedUnitSeries_potential` | `Theorie.Reseaux.Elementary.weightedUnitSeries_potential` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedUnitSeries_conductance` | `Theorie.Reseaux.Elementary.weightedUnitSeries_conductance` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedUnitSeries_resistance` | `Theorie.Reseaux.Elementary.weightedUnitSeries_resistance` | theorem |
| 011 | `Theorie.Reseaux.Elementary.weightedUnitSeries_voltage_currents` | `Theorie.Reseaux.Elementary.weightedUnitSeries_voltage_currents` | theorem |
| B | `— (nouveau certificat)` | `Theorie.Reseaux.Elementary.weightedMixed_transfer_convention` | theorem |

### Non intégré

- Mission 011 : `Theorie.Reseaux.weighted_pairSource_reverse`, redondant avec `Theorie.Reseaux.pairSource_reverse` (déjà validé en IX.I).
