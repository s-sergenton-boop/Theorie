# Étude 191 — Intégration officielle de Mission019

## 1. Objet et statut

Programme IX.K.1 — réseaux entiers graphiques,
réalisations euclidiennes, bases fondamentales,
matrices de Gram, covolumes et certifications métriques.

P2 acquise. Intégration compilée.
Certification consolidée acquise ; P3 approuvée le 22 décembre 2026.
Publication non autorisée au stade préparatoire.

Référence historique : lot 190.
Commit de départ :
`b179921267bf44b52c18d302d68c23869b6e4271`.

Les productions expérimentales sont conservées intactes.
Aucun développement nouveau de IX.K.2 à IX.K.4
n'entre dans le périmètre de cette intégration.

## 2. Sélection patrimoniale

| Source | A | B | C | D | E | Total |
|---|---:|---:|---:|---:|---:|---:|
| Mission019A | 63 | 1 | 5 | 6 | 0 | 75 |
| Mission019BC | 88 | 16 | 0 | 26 | 0 | 130 |
| Mission019M | 33 | 18 | 0 | 16 | 0 | 67 |
| Total | 184 | 35 | 5 | 48 | 0 | 272 |

Les catégories originales de l'expertise P2 sont maintenues.

A : intégration directe.
B : adaptation patrimoniale.
C : exclusion autorisée.
D : conservation auxiliaire.
E : arbitrage.

Les 267 déclarations explicites conservées comprennent
56 définitions, 3 abréviations, 205 théorèmes et 3 instances.

## 3. Architecture officielle

| Module | A | B | D | Total |
|---|---:|---:|---:|---:|
| EuclideanIntegralLattices | 18 | 5 | 0 | 23 |
| EuclideanIncidenceLattices | 45 | 4 | 6 | 55 |
| FundamentalIntegralBases | 49 | 10 | 22 | 81 |
| IncidenceLatticeGram | 23 | 8 | 0 | 31 |
| IncidenceLatticeCovolume | 16 | 8 | 4 | 28 |
| IncidenceLatticeMetric | 33 | 0 | 16 | 49 |
| Total | 184 | 35 | 48 | 267 |

Les six modules ont été compilés avec succès
après les mutualisations de la commande 144.

## 4. Adaptations patrimoniales

Dix-huit déclarations générales de Mission019M ont été
redistribuées dans les couches scientifiques appropriées.

Trois théorèmes généraux de changement de bases entières
ont été transférés dans les fondements :

- integralBasis_toMatrix_det_isUnit
- integralBasis_toMatrix_det_sign
- integralBasis_toMatrix_det_sq

Le théorème integralGram_det_empty, de catégorie A,
a également été transféré dans la couche Gram.

Les quatorze autres adaptations B sont traitées
par conservation motivée :

- componentCutSaturation : généralisation sans connexité globale.
- GroundIndex et CotreeIndex : indices spécialisés.
- treeIndexEquiv : réutilisation de subsetIndexEquiv.
- treeCotreeEquiv : réutilisation de Equiv.sumCompl.
- spanningTree_reaches_original : connexité historique.
- spanningTree_isEdgeForest : théorie historique des forêts.
- spanningTree_erase_not_reaches : séparation.
- spanningTree_erase_component_card : dénombrement des composantes.
- integralLatticeBilin : restriction de la forme bilinéaire.
- integralGram : réutilisation de BilinForm.toMatrix.
- intrinsicIntegralBasis : transport de bases.
- intrinsicRealBasis : construction ofZLatticeBasis.
- intrinsicOrthonormalBasis : base orthonormale standard.

Ces décisions organisationnelles ont été approuvées en P3.

## 5. Exclusions et auxiliaires

Les cinq exclusions C correspondent exactement aux
constructions remplacées ou devenues dispensables
après les corrections de Mission019A.

Les 48 auxiliaires D sont conservés :
6 dans la couche d'incidence, 22 dans les bases
fondamentales, 4 dans les covolumes et 16 dans
la certification métrique.

## 6. Registre nominatif exhaustif

Les noms ci-dessous sont les identifiants explicites
extraits des sources. Le module de destination ne
constitue pas nécessairement leur espace de noms Lean.

La concordance contrôlée porte sur les noms simples,
la nature des déclarations et les catégories P2.
Elle ne remplace pas l'audit formel des types et axiomes.


### Mission019A

| Déclaration | Nature | P2 | Destination |
|---|---|---|---|
| `integralEmbedding` | def | A | Fondations.EuclideanIntegralLattices |
| `integralEmbedding_apply` | theorem | A | Fondations.EuclideanIntegralLattices |
| `integralEmbedding_injective` | theorem | A | Fondations.EuclideanIntegralLattices |
| `euclideanLattice` | def | A | Fondations.EuclideanIntegralLattices |
| `mem_euclideanLattice_iff` | theorem | A | Fondations.EuclideanIntegralLattices |
| `euclideanSpan` | def | A | Fondations.EuclideanIntegralLattices |
| `integralEmbedding_inner` | theorem | A | Fondations.EuclideanIntegralLattices |
| `integralEmbedding_inner_self_pos` | theorem | A | Fondations.EuclideanIntegralLattices |
| `euclideanCycleLattice` | def | A | Graphes.EuclideanIncidenceLattices |
| `euclideanCutLattice` | def | A | Graphes.EuclideanIncidenceLattices |
| `euclideanCycleSpan` | def | A | Graphes.EuclideanIncidenceLattices |
| `euclideanCutSpan` | def | A | Graphes.EuclideanIncidenceLattices |
| `intCycleLattice_iff_realCycle` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `componentCutSaturation` | theorem | B | Graphes.EuclideanIncidenceLattices |
| `intCutLattice_iff_realCut` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `integralEmbedding_mem_cycleLattice_iff` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `integralEmbedding_mem_cutLattice_iff` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `euclideanLattices_orthogonal` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `euclideanLattice_inner_integral` | theorem | A | Fondations.EuclideanIntegralLattices |
| `euclideanLattice_inner_self_pos` | theorem | A | Fondations.EuclideanIntegralLattices |
| `euclideanLatticeEquiv` | def | A | Fondations.EuclideanIntegralLattices |
| `euclideanLattice_discrete` | instance | A | Fondations.EuclideanIntegralLattices |
| `intrinsicLattice` | def | A | Fondations.EuclideanIntegralLattices |
| `intrinsicLattice_discrete` | instance | A | Fondations.EuclideanIntegralLattices |
| `intrinsicLattice_isZLattice` | instance | A | Fondations.EuclideanIntegralLattices |
| `intrinsicLatticeEquiv` | def | A | Fondations.EuclideanIntegralLattices |
| `integralIntrinsicEquiv` | def | A | Fondations.EuclideanIntegralLattices |
| `integral_rank_eq_euclidean_finrank` | theorem | A | Fondations.EuclideanIntegralLattices |
| `realEdgeCoordinates` | def | A | Graphes.EuclideanIncidenceLattices |
| `realEdgeCoordinates_integralEmbedding` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `historicalEuclideanCycleSpace` | def | A | Graphes.EuclideanIncidenceLattices |
| `historicalEuclideanCutSpace` | def | A | Graphes.EuclideanIncidenceLattices |
| `euclideanCycleSpan_le_historical` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `euclideanCutSpan_le_historical` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `incidenceRow_mem_intCutLattice` | theorem | D | Graphes.EuclideanIncidenceLattices |
| `historicalEuclideanCutSpace_le_span` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `euclideanCutSpan_eq_historical` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `groundedIntegralLift` | def | C | EXCLU |
| `groundedIntegralLift_spec` | theorem | C | EXCLU |
| `integralCycleGenerator` | def | C | EXCLU |
| `integralCycleGenerator_mem` | theorem | C | EXCLU |
| `integralCycleGenerator_cast_apply` | theorem | C | EXCLU |
| `correctionLocalLifts` | theorem | D | Graphes.EuclideanIncidenceLattices |
| `correctionRealCancellation` | theorem | D | Graphes.EuclideanIncidenceLattices |
| `correctionCycleSpan` | theorem | D | Graphes.EuclideanIncidenceLattices |
| `historicalEuclideanCycleSpace_le_span` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `euclideanCycleSpan_eq_historical` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `euclideanSpans_orthogonal` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `euclideanSpans_isCompl` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `signedEdgeEquiv` | def | A | Graphes.EuclideanIncidenceLattices |
| `signedEdgeEquiv_apply` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `signedEdgeEquiv_involutive` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `signedEdgeEquiv_inner` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `signedEdgeEquiv_mem_cycle_iff` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `signedEdgeEquiv_mem_cut_iff` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `edgeRelabelEquiv` | def | A | Graphes.EuclideanIncidenceLattices |
| `edgeRelabelEquiv_apply` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `edgeRelabelEquiv_inner` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `edgeRelabelEquiv_mem_cycle_iff` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `edgeRelabelEquiv_mem_cut_iff` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `vertexRelabel_cycle_eq` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `vertexRelabel_cut_eq` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `vertexRelabel_euclideanCycle_eq` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `vertexRelabel_euclideanCut_eq` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `restrictIntegralEquiv` | def | A | Graphes.EuclideanIncidenceLattices |
| `restrictIntegralEquiv_apply` | theorem | D | Graphes.EuclideanIncidenceLattices |
| `restrictIntegralEquiv_inner` | theorem | D | Graphes.EuclideanIncidenceLattices |
| `reorientCycleEquiv` | def | A | Graphes.EuclideanIncidenceLattices |
| `reorientCutEquiv` | def | A | Graphes.EuclideanIncidenceLattices |
| `reindexEdgesCycleEquiv` | def | A | Graphes.EuclideanIncidenceLattices |
| `reindexEdgesCutEquiv` | def | A | Graphes.EuclideanIncidenceLattices |
| `reorientCycleEquiv_inner` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `reorientCutEquiv_inner` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `reindexEdgesCycleEquiv_inner` | theorem | A | Graphes.EuclideanIncidenceLattices |
| `reindexEdgesCutEquiv_inner` | theorem | A | Graphes.EuclideanIncidenceLattices |

### Mission019BC

| Déclaration | Nature | P2 | Destination |
|---|---|---|---|
| `GroundIndex` | abbrev | B | Graphes.FundamentalIntegralBases |
| `groundIndex_card` | theorem | D | Graphes.FundamentalIntegralBases |
| `spanningTree_card_groundIndex` | theorem | D | Graphes.FundamentalIntegralBases |
| `treeIndexEquiv` | def | B | Graphes.FundamentalIntegralBases |
| `treeIncidence` | def | A | Graphes.FundamentalIntegralBases |
| `treeIncidence_det_sq` | theorem | A | Graphes.FundamentalIntegralBases |
| `treeIncidence_det_sign` | theorem | A | Graphes.FundamentalIntegralBases |
| `treeIncidence_det_isUnit` | theorem | A | Graphes.FundamentalIntegralBases |
| `treeIncidenceInverse` | def | A | Graphes.FundamentalIntegralBases |
| `treeIncidence_mul_inverse` | theorem | A | Graphes.FundamentalIntegralBases |
| `treeIncidence_inverse_mul` | theorem | A | Graphes.FundamentalIntegralBases |
| `CotreeIndex` | abbrev | B | Graphes.FundamentalIntegralBases |
| `cotreeIncidence` | def | A | Graphes.FundamentalIntegralBases |
| `fundamentalMatrix` | def | A | Graphes.FundamentalIntegralBases |
| `treeIncidence_mul_fundamentalMatrix` | theorem | A | Graphes.FundamentalIntegralBases |
| `treeIncidence_apply` | theorem | D | Graphes.FundamentalIntegralBases |
| `cotreeIncidence_apply` | theorem | D | Graphes.FundamentalIntegralBases |
| `treeCotreeEquiv` | def | B | Graphes.FundamentalIntegralBases |
| `treeCotreeEquiv_inl` | theorem | D | Graphes.FundamentalIntegralBases |
| `treeCotreeEquiv_inr` | theorem | D | Graphes.FundamentalIntegralBases |
| `fundamentalCycleBlocks` | def | D | Graphes.FundamentalIntegralBases |
| `fundamentalCutBlocks` | def | D | Graphes.FundamentalIntegralBases |
| `fundamentalCycleVector` | def | A | Graphes.FundamentalIntegralBases |
| `fundamentalCutVector` | def | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleVector_tree` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleVector_cotree` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCutVector_tree` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCutVector_cotree` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleVector_mem` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCutPotential` | def | D | Graphes.FundamentalIntegralBases |
| `fundamentalCutVector_eq_gradient` | theorem | D | Graphes.FundamentalIntegralBases |
| `fundamentalCutVector_mem` | theorem | A | Graphes.FundamentalIntegralBases |
| `spanningTree_reaches_original` | theorem | B | Graphes.FundamentalIntegralBases |
| `spanningTree_isEdgeForest` | theorem | B | Graphes.FundamentalIntegralBases |
| `spanningTree_erase_not_reaches` | theorem | B | Graphes.FundamentalIntegralBases |
| `intCutLattice_eq_zero_of_tree` | theorem | D | Graphes.FundamentalIntegralBases |
| `intCutLattice_eq_of_tree` | theorem | D | Graphes.FundamentalIntegralBases |
| `fundamentalSeparationVector` | def | D | Graphes.FundamentalIntegralBases |
| `fundamentalSeparationVector_mem` | theorem | D | Graphes.FundamentalIntegralBases |
| `fundamentalSeparationVector_self` | theorem | D | Graphes.FundamentalIntegralBases |
| `fundamentalSeparationVector_retained` | theorem | D | Graphes.FundamentalIntegralBases |
| `fundamentalCutVector_eq_separation` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalSeparationVector_values` | theorem | D | Graphes.FundamentalIntegralBases |
| `fundamentalSeparationVector_ne_zero_iff` | theorem | D | Graphes.FundamentalIntegralBases |
| `fundamentalCutVector_values` | theorem | A | Graphes.FundamentalIntegralBases |
| `spanningTree_erase_component_card` | theorem | B | Graphes.FundamentalIntegralBases |
| `fundamentalCycleCut_coefficient` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleVector_values` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleVector_tree_ne_zero_iff` | theorem | A | Graphes.FundamentalIntegralBases |
| `intCycleLattice_eq_zero_of_cotree` | theorem | D | Graphes.FundamentalIntegralBases |
| `intCycleLattice_eq_of_cotree` | theorem | D | Graphes.FundamentalIntegralBases |
| `fundamentalCycleVector_generates_supported` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleVector_unique_normalized` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleVector_support_minimal` | theorem | A | Graphes.FundamentalIntegralBases |
| `cycleCoordinateMap` | def | A | Graphes.FundamentalIntegralBases |
| `cutCoordinateMap` | def | A | Graphes.FundamentalIntegralBases |
| `cycleCoordinateMap_injective` | theorem | A | Graphes.FundamentalIntegralBases |
| `cutCoordinateMap_injective` | theorem | A | Graphes.FundamentalIntegralBases |
| `cycleCoordinateMap_surjective` | theorem | A | Graphes.FundamentalIntegralBases |
| `cutCoordinateMap_surjective` | theorem | A | Graphes.FundamentalIntegralBases |
| `cycleCoordinateEquiv` | def | A | Graphes.FundamentalIntegralBases |
| `cutCoordinateEquiv` | def | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleBasis` | def | A | Graphes.FundamentalIntegralBases |
| `fundamentalCutBasis` | def | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleBasis_repr` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCutBasis_repr` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleBasis_apply` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCutBasis_apply` | theorem | A | Graphes.FundamentalIntegralBases |
| `intCycleLattice_finrank_cotree` | theorem | A | Graphes.FundamentalIntegralBases |
| `intCutLattice_finrank_tree` | theorem | A | Graphes.FundamentalIntegralBases |
| `intCutLattice_finrank` | theorem | A | Graphes.FundamentalIntegralBases |
| `intCycleLattice_finrank` | theorem | A | Graphes.FundamentalIntegralBases |
| `intLattice_finrank_add` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCycleBasis_change_inverse` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCutBasis_change_inverse` | theorem | A | Graphes.FundamentalIntegralBases |
| `integralBasis_toMatrix_det_isUnit` | theorem | B | Fondations.EuclideanIntegralLattices |
| `integralBasis_toMatrix_det_sign` | theorem | B | Fondations.EuclideanIntegralLattices |
| `integralBasis_toMatrix_det_sq` | theorem | B | Fondations.EuclideanIntegralLattices |
| `cotreeIndexEquiv` | def | D | Graphes.FundamentalIntegralBases |
| `groundIndexEquiv` | def | D | Graphes.FundamentalIntegralBases |
| `fundamentalCycleBasis_change_det_sq` | theorem | A | Graphes.FundamentalIntegralBases |
| `fundamentalCutBasis_change_det_sq` | theorem | A | Graphes.FundamentalIntegralBases |
| `integralLatticeBilin` | def | B | Graphes.IncidenceLatticeGram |
| `integralLatticeBilin_apply` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralGram` | def | B | Graphes.IncidenceLatticeGram |
| `integralGram_apply` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralGram_real_apply` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralGram_change_basis` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralGram_det_eq` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralGram_transpose` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralGram_reindex` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralGram_det_reindex` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralGram_det_eq_general` | theorem | A | Graphes.IncidenceLatticeGram |
| `fundamentalCycleGram_det_independent` | theorem | A | Graphes.IncidenceLatticeGram |
| `fundamentalCutGram_det_independent` | theorem | A | Graphes.IncidenceLatticeGram |
| `fundamentalCycleGram_eq` | theorem | A | Graphes.IncidenceLatticeGram |
| `fundamentalCutGram_eq` | theorem | A | Graphes.IncidenceLatticeGram |
| `fundamentalGram_det_eq` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralCycleCutGram_det_eq` | theorem | A | Graphes.IncidenceLatticeGram |
| `reducedLaplacian_tree_cotree_gram` | theorem | A | Graphes.IncidenceLatticeGram |
| `reducedLaplacian_eq_tree_cutGram` | theorem | A | Graphes.IncidenceLatticeGram |
| `reducedLaplacian_det_eq_cutGram_det` | theorem | A | Graphes.IncidenceLatticeGram |
| `fundamentalCutGram_det_eq_spanningTrees` | theorem | A | Graphes.IncidenceLatticeGram |
| `fundamentalCycleGram_det_eq_spanningTrees` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralCycleGram_det_eq_spanningTrees` | theorem | A | Graphes.IncidenceLatticeGram |
| `integralCutGram_det_eq_spanningTrees` | theorem | A | Graphes.IncidenceLatticeGram |
| `intrinsicIntegralBasis` | def | B | Graphes.IncidenceLatticeCovolume |
| `intrinsicRealBasis` | def | B | Graphes.IncidenceLatticeCovolume |
| `geometricCovolume` | def | A | Graphes.IncidenceLatticeCovolume |
| `algebraicCovolume` | def | A | Graphes.IncidenceLatticeCovolume |
| `geometricCovolume_pos` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `intrinsicRealBasis_coe` | theorem | D | Graphes.IncidenceLatticeCovolume |
| `intrinsicRealGram_eq` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `intrinsicOrthonormalBasis` | def | B | Graphes.IncidenceLatticeCovolume |
| `orthonormalFundamentalDomain_volume` | theorem | D | Graphes.IncidenceLatticeCovolume |
| `orthonormalFundamentalDomain_measureReal` | theorem | D | Graphes.IncidenceLatticeCovolume |
| `intrinsicCoordinateMatrix` | def | D | Graphes.IncidenceLatticeCovolume |
| `geometricCovolume_eq_abs_det` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `intrinsicRealGram_eq_coordinateProduct` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `geometricCovolume_sq_eq_gram_det` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `integralGram_det_pos` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `algebraicCovolume_eq_geometricCovolume` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `algebraicCovolume_basis_independent` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `geometricCycleCovolume_sq_eq_spanningTrees` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `geometricCutCovolume_sq_eq_spanningTrees` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `geometricCycleCovolume_eq_sqrt_spanningTrees` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `geometricCutCovolume_eq_sqrt_spanningTrees` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `geometricCycleCutCovolume_eq` | theorem | A | Graphes.IncidenceLatticeCovolume |
| `integralGram_det_empty` | theorem | A | Graphes.IncidenceLatticeGram |
| `geometricCovolume_eq_one_of_empty_basis` | theorem | A | Graphes.IncidenceLatticeCovolume |

### Mission019M

| Déclaration | Nature | P2 | Destination |
|---|---|---|---|
| `TriangleEdge` | abbrev | D | Certification.IncidenceLatticeMetric |
| `metricTree` | def | D | Certification.IncidenceLatticeMetric |
| `metricTriangle` | def | D | Certification.IncidenceLatticeMetric |
| `metricTriangleTree` | def | D | Certification.IncidenceLatticeMetric |
| `metricCycleFour` | def | D | Certification.IncidenceLatticeMetric |
| `metricCycleFourTree` | def | D | Certification.IncidenceLatticeMetric |
| `metricTriangle_tree_count` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleTree_reaches` | theorem | D | Certification.IncidenceLatticeMetric |
| `metricTriangleTree_mem` | theorem | D | Certification.IncidenceLatticeMetric |
| `metricTriangle_cotree_eq_tree_mul_one` | theorem | D | Certification.IncidenceLatticeMetric |
| `metricTriangle_fundamentalMatrix_eq` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangle_cycleGram_eq` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangle_cutGram_eq` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangle_cycleGram_det` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangle_cutGram_det` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangle_cycleCovolume` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangle_cutCovolume` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricCycleFourTree_reaches` | theorem | D | Certification.IncidenceLatticeMetric |
| `metricCycleFourTree_mem` | theorem | D | Certification.IncidenceLatticeMetric |
| `metricCycleFour_cotree_eq_tree_mul_negOne` | theorem | D | Certification.IncidenceLatticeMetric |
| `metricCycleFour_fundamentalMatrix_eq` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricCycleFour_cycleGram_eq` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricCycleFour_cutGram_eq` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricCycleFour_cycleGram_det` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricCycleFour_cutGram_det` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricCycleFour_tree_count` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricCycleFour_cycleCovolume` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricCycleFour_cutCovolume` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual` | def | D | Certification.IncidenceLatticeMetric |
| `metricTriangle_reaches` | theorem | D | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_reaches` | theorem | D | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_card` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_orthogonal` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangle_isConnected` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_isConnected` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangle_isIncidenceDual` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_intCut_eq_intCycle` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_intCycle_eq_intCut` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_euclideanCut_eq_cycle` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_euclideanCycle_eq_cut` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_cutSpan_eq_cycleSpan` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_cycleSpan_eq_cutSpan` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_cutCovolume_eq_cycle` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTriangleDual_cycleCovolume_eq_cut` | theorem | A | Certification.IncidenceLatticeMetric |
| `zeroIntegralBasis` | def | B | Fondations.EuclideanIntegralLattices |
| `zeroIntegralLattice_finrank` | theorem | B | Fondations.EuclideanIntegralLattices |
| `zeroIntegralLattice_gram_det` | theorem | B | Graphes.IncidenceLatticeGram |
| `zeroIntegralLattice_geometricCovolume` | theorem | B | Graphes.IncidenceLatticeCovolume |
| `treeIntegralCycleLattice_eq_bot` | theorem | B | Graphes.FundamentalIntegralBases |
| `treeIntegralCutGram_eq_one` | theorem | B | Graphes.IncidenceLatticeGram |
| `treeIntegralCutGram_det` | theorem | B | Graphes.IncidenceLatticeGram |
| `treeGeometricCycleCovolume` | theorem | B | Graphes.IncidenceLatticeCovolume |
| `treeGeometricCutCovolume` | theorem | B | Graphes.IncidenceLatticeCovolume |
| `metricTree_univ_mem` | theorem | D | Certification.IncidenceLatticeMetric |
| `metricTree_cycleLattice_eq_bot` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTree_cutGram_eq_one` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTree_cycleCovolume` | theorem | A | Certification.IncidenceLatticeMetric |
| `metricTree_cutCovolume` | theorem | A | Certification.IncidenceLatticeMetric |
| `singleVertex_incidence_eq_zero` | theorem | B | Graphes.EuclideanIncidenceLattices |
| `singleVertex_intCutLattice_eq_bot` | theorem | B | Graphes.EuclideanIncidenceLattices |
| `singleVertex_intCycleLattice_eq_top` | theorem | B | Graphes.EuclideanIncidenceLattices |
| `singleVertex_empty_mem_spanningTrees` | theorem | B | Graphes.FundamentalIntegralBases |
| `singleVertex_cycleGram_eq_one` | theorem | B | Graphes.IncidenceLatticeGram |
| `singleVertex_cycleGram_det` | theorem | B | Graphes.IncidenceLatticeGram |
| `singleVertex_cutGram_det` | theorem | B | Graphes.IncidenceLatticeGram |
| `singleVertex_cycleCovolume` | theorem | B | Graphes.IncidenceLatticeCovolume |
| `singleVertex_cutCovolume` | theorem | B | Graphes.IncidenceLatticeCovolume |

## 7. Contrôles et limites

- 272 déclarations expérimentales recensées.
- 267 déclarations officielles explicites.
- 5 exclusions conformes à P2.
- Aucun ajout nominatif étranger aux productions expertisées.
- Concordance des natures des déclarations conservées.
- Conservation intégrale des 48 auxiliaires.
- Six modules compilés avec succès.

Le contrôle consolidé du dépôt, des axiomes et des
constantes générées reste à effectuer.

Ce document ne constitue ni une attribution de P3,
ni une autorisation de publication.

## 8. Empreintes des sources officielles

```text
3327a777c21c4e107e353020e203b2b011b170898f4d568a0e40bec477074d9b  Fondations/EuclideanIntegralLattices.lean
c03d38faf68e1e6c2226694abb0b8ad2450961096d6e975d1ec3de3101e8b930  Graphes/EuclideanIncidenceLattices.lean
cb2e684edaf98dfb32053e706944a2e5dc03b694a4709ee235f94a42feffcbe5  Graphes/FundamentalIntegralBases.lean
e9e0abcf73df560202010052c0b5eeccf2820763a85e45255d336b42e27f4983  Graphes/IncidenceLatticeGram.lean
706c7c33f1408ecade4e9d90b87aba81bced2faa047d66e521367a724f34052b  Graphes/IncidenceLatticeCovolume.lean
8932bbbb0b34a1015bb90796a6018cefbcf902d7f3ac4cf69a1edca5ad6d712a  Certification/IncidenceLatticeMetric.lean
```

## Approbation P3 — Mission019 — lot 191

P3 acquise le 22 décembre 2026.

Les orientations patrimoniales, les mutualisations,
l'architecture officielle et la conservation des
huit imports redondants sont approuvées.

Les 267 déclarations intégrées sont couvertes
par l'inspection formelle consolidée.

Le registre des 272 correspondances est conservé.

Phase 5 validée. Phase 6.1 autorisée.
Publication non autorisée à la date de P3.

Voir ../BILANS/BILAN-191.md.

## Autorisation de publication — Mission019 — lot 191

Autorisation acquise le 22 décembre 2026.

Lot 191 : référence scientifique approuvée et
autorisée à la publication sur origin/main.

Phase 6.1 approuvée ; phase 6.2 acquise ;
phase 6.3 autorisée.

À la date de cette autorisation, la publication effective restait à confirmer.
Les mentions préparatoires antérieures sont historiques.

## Publication effective — Mission019 — lot 191

Publication scientifique confirmée le 22 décembre 2026
à 01:14:41 UTC sur origin/main.

Commit scientifique officiel :
a862093be81d9f6ce37945c8e2ae92c601bada0c.

Concordance locale et distante vérifiée.
Le lot 191 devient la référence scientifique publiée.
Le lot 190 est conservé comme référence historique.

P1, P2 et P3 acquises.
21 objectifs validés, 267 déclarations intégrées,
407 modules et 6595 constantes distinctes inspectées.
Les 272 déclarations expérimentales sont préservées.

Aucune modification des sources certifiées.
Aucun engagement de IX.K.2–IX.K.4 ni de IX.L.

Les mentions antérieures de publication en attente
décrivent les étapes précédant le push officiel.
