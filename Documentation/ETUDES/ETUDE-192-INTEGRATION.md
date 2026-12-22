# Étude 192 — Intégration officielle de Mission020

## 1. Objet et statut

IX.K.2 : circuits et cocircuits signés, décompositions conformes, invariants métriques et indécomposabilité des réseaux entiers graphiques.

P1 et P2 acquises. Intégration et certification technique acquises. P3 acquise le 22 décembre 2026. Publication autorisée le 22 décembre 2026.

Référence publiée : lot 191. Commit de départ : 0e7ee850372c910cf0018da1b73cff4cd3330ce6.

Les quatre sources expérimentales sont préservées. Aucun développement de IX.K.3, IX.K.4 ou IX.L engagé.

## 2. Sélection patrimoniale

238 déclarations expérimentales : D 69, E 48, F 90, M 31. Conservation nominative et conceptuelle : 215 ; renommages : 17 ; substitutions : 6. Les 232 déclarations conservées et les 8 déclarations supplémentaires donnent 240 déclarations intégrées.

Ces catégories de correspondance complètent les classes A–E de P2 sans les remplacer.

## 3. Architecture officielle

| Module | Déclarations |
|---|---:|
| Certification.GraphicLatticeExamples | 31 |
| Fondations.IntegralConformalDecomposition | 16 |
| Fondations.IntegralLatticeMetric | 19 |
| Fondations.IntegralLatticeOrthogonality | 28 |
| Graphes.GraphicLatticeIndecomposability | 60 |
| Graphes.GraphicLatticeMetric | 34 |
| Graphes.SignedCircuitsCocircuits | 52 |
## 4. Adaptations patrimoniales

Fondations génériques : décomposition conforme, support fonctionnel fini, norme quadratique, parité, minimum positif, orthogonalité, facteurs supportés et projections. Réemploi de integralEmbedding_inner, integralEmbedding_inner_self_pos, des identités bilinéaires de dotProduct, Submodule.pi et Set.indicator.

La non-négativité est déduite de la réalisation euclidienne : dotProduct_self_star_nonneg ne fournit pas directement une instance adaptée sur les entiers.

Graphes : degrés indexés dérivés du degré restreint, boucles comptées deux fois, bipartition reliée au support simple sans boucles, extraction minimale par Finset.exists_min_image. Génération par gradients et annihilateur entier reliés aux interfaces historiques.

E6 : minimum des coupures non vides distinct de la connectivité par arêtes ; existence de cette dernière pour deux sommets distincts, valeur zéro en cas de non-connexité, coïncidence sous connexité. Le résultat métrique général est conservé.

F1 : absence de décomposition orthogonale en deux facteurs non nuls ; distinction explicite du réseau nul et des facteurs indécomposables non nuls.

F6 : absence de partition séparatrice de circuits ; cas vide explicite, équivalences sous hypothèses historiques ; identification matroïdale générale différée à IX.L.2.

E3 : parité des degrés indexés, sans affirmation de parcours eulérien global.

B27, lemme 3 : absence de sommets pendants insuffisante pour exclure les ponts. La preuve intégrée établit directement les circuits nécessaires dans les parties concernées. Consolidation de la proposition 4, non réfutation de celle-ci.

## 5. Exclusions et auxiliaires

Six substitutions sans perte de résultat scientifique, détaillées dans le registre nominatif. Orthogonalité entière conservée comme interface utile, désormais dérivée de euclideanLattices_orthogonal. Aucun abandon scientifique de classe E.

215 déclarations publiques, 25 privées. unit_sub_multiple_conformal et conformal_list_sum_split restent des interfaces génériques intermodules ; leur déplacement dans les graphes serait artificiel. Les auxiliaires internes identifiés sont privés.

## 6. Registre nominatif exhaustif

| Déclaration expérimentale | Traitement | Cible Lean ou substitution | Module | Visibilité |
|---|---|---|---|---|
| Conformal | CONSERVATION | Theorie.Conformal | Fondations.IntegralConformalDecomposition | publique |
| D1_circuit_edge_reaches | CONSERVATION | Theorie.Reseaux.D1_circuit_edge_reaches | Graphes.SignedCircuitsCocircuits | publique |
| D1_circuit_erase_independent | CONSERVATION | Theorie.Reseaux.D1_circuit_erase_independent | Graphes.SignedCircuitsCocircuits | publique |
| D1_circuit_nonempty | CONSERVATION | Theorie.Reseaux.D1_circuit_nonempty | Graphes.SignedCircuitsCocircuits | publique |
| D1_loop_circuit | CONSERVATION | Theorie.Reseaux.D1_loop_circuit | Graphes.SignedCircuitsCocircuits | publique |
| D1_parallel_circuit | CONSERVATION | Theorie.Reseaux.D1_parallel_circuit | Graphes.SignedCircuitsCocircuits | publique |
| D2_circuit_iff_minimal_dependent | CONSERVATION | Theorie.Reseaux.D2_circuit_iff_minimal_dependent | Graphes.SignedCircuitsCocircuits | publique |
| D3_circuit_generates_supported | CONSERVATION | Theorie.Reseaux.D3_circuit_generates_supported | Graphes.SignedCircuitsCocircuits | publique |
| D3_circuit_support_minimal | CONSERVATION | Theorie.Reseaux.D3_circuit_support_minimal | Graphes.SignedCircuitsCocircuits | publique |
| D3_exists_normalized_circulation | CONSERVATION | Theorie.Reseaux.D3_exists_normalized_circulation | Graphes.SignedCircuitsCocircuits | publique |
| D3_exists_signed_circuit | CONSERVATION | Theorie.Reseaux.D3_exists_signed_circuit | Graphes.SignedCircuitsCocircuits | publique |
| D3_normalized_circuit_unitCoefficients | CONSERVATION | Theorie.Reseaux.D3_normalized_circuit_unitCoefficients | Graphes.SignedCircuitsCocircuits | publique |
| D4_bond_iff_minimal_integral_support | CONSERVATION | Theorie.Reseaux.D4_bond_iff_minimal_integral_support | Graphes.SignedCircuitsCocircuits | publique |
| D4_bond_integral_vector | CONSERVATION | Theorie.Reseaux.D4_bond_integral_vector | Graphes.SignedCircuitsCocircuits | publique |
| D4_bond_signed_vector | CONSERVATION | Theorie.Reseaux.D4_bond_signed_vector | Graphes.SignedCircuitsCocircuits | publique |
| D4_bond_support_minimal | CONSERVATION | Theorie.Reseaux.D4_bond_support_minimal | Graphes.SignedCircuitsCocircuits | publique |
| D5_conformal_circuit_decomposition | CONSERVATION | Theorie.Reseaux.D5_conformal_circuit_decomposition | Graphes.SignedCircuitsCocircuits | publique |
| D5_nonzero_conformal_circuit_decomposition | CONSERVATION | Theorie.Reseaux.D5_nonzero_conformal_circuit_decomposition | Graphes.SignedCircuitsCocircuits | publique |
| D6_conformal_bond_decomposition | CONSERVATION | Theorie.Reseaux.D6_conformal_bond_decomposition | Graphes.SignedCircuitsCocircuits | publique |
| D6_nonzero_conformal_bond_decomposition | CONSERVATION | Theorie.Reseaux.D6_nonzero_conformal_bond_decomposition | Graphes.SignedCircuitsCocircuits | publique |
| E1_evenLattice_iff | CONSERVATION | Theorie.E1_evenLattice_iff | Fondations.IntegralLatticeMetric | publique |
| E2_bipartite_of_evenCycle | CONSERVATION | Theorie.Reseaux.E2_bipartite_of_evenCycle | Graphes.GraphicLatticeMetric | publique |
| E2_evenCycle_iff_bipartite | CONSERVATION | Theorie.Reseaux.E2_evenCycle_iff_bipartite | Graphes.GraphicLatticeMetric | publique |
| E2_evenCycle_iff_evenCircuits | CONSERVATION | Theorie.Reseaux.E2_evenCycle_iff_evenCircuits | Graphes.GraphicLatticeMetric | publique |
| E2_evenCycle_of_bipartite | CONSERVATION | Theorie.Reseaux.E2_evenCycle_of_bipartite | Graphes.GraphicLatticeMetric | publique |
| E3_eulerian_of_evenCut | RENOMMAGE | Theorie.Reseaux.E3_evenIndexedDegrees_of_evenCut | Graphes.GraphicLatticeMetric | publique |
| E3_evenCut_iff_eulerian | RENOMMAGE | Theorie.Reseaux.E3_evenCut_iff_evenIndexedDegrees | Graphes.GraphicLatticeMetric | publique |
| E3_evenCut_of_eulerian | RENOMMAGE | Theorie.Reseaux.E3_evenCut_of_evenIndexedDegrees | Graphes.GraphicLatticeMetric | publique |
| E4_exists_positive_quadraticMinimum | CONSERVATION | Theorie.E4_exists_positive_quadraticMinimum | Fondations.IntegralLatticeMetric | publique |
| E4_no_quadraticMinimum_bot | CONSERVATION | Theorie.E4_no_quadraticMinimum_bot | Fondations.IntegralLatticeMetric | publique |
| E4_quadraticMinimum_unique | CONSERVATION | Theorie.E4_quadraticMinimum_unique | Fondations.IntegralLatticeMetric | publique |
| E5_exists_girth_quadraticMinimum | CONSERVATION | Theorie.Reseaux.E5_exists_girth_quadraticMinimum | Graphes.GraphicLatticeMetric | publique |
| E5_quadraticMinimum_eq_girth | CONSERVATION | Theorie.Reseaux.E5_quadraticMinimum_eq_girth | Graphes.GraphicLatticeMetric | publique |
| E6_exists_edgeConnectivity_quadraticMinimum | RENOMMAGE | Theorie.Reseaux.E6_exists_minimumNonemptyCutCard_quadraticMinimum | Graphes.GraphicLatticeMetric | publique |
| E6_quadraticMinimum_eq_edgeConnectivity | RENOMMAGE | Theorie.Reseaux.E6_quadraticMinimum_eq_minimumNonemptyCutCard | Graphes.GraphicLatticeMetric | publique |
| F1_orthogonalDecomposition_iff | CONSERVATION | Theorie.F1_orthogonalDecomposition_iff | Fondations.IntegralLatticeOrthogonality | publique |
| F2_cut_decomposable_of_cutVertex | CONSERVATION | Theorie.Reseaux.F2_cut_decomposable_of_cutVertex | Graphes.GraphicLatticeIndecomposability | publique |
| F2_cut_supportedFactors_sup | CONSERVATION | Theorie.Reseaux.F2_cut_supportedFactors_sup | Graphes.GraphicLatticeIndecomposability | publique |
| F2_cycle_decomposable_of_cutVertex | CONSERVATION | Theorie.Reseaux.F2_cycle_decomposable_of_cutVertex | Graphes.GraphicLatticeIndecomposability | publique |
| F2_cycle_supportedFactors_sup | CONSERVATION | Theorie.Reseaux.F2_cycle_supportedFactors_sup | Graphes.GraphicLatticeIndecomposability | publique |
| F3_signedBond_indecomposable | CONSERVATION | Theorie.Reseaux.F3_signedBond_indecomposable | Graphes.GraphicLatticeIndecomposability | publique |
| F3_signedCircuit_indecomposable | CONSERVATION | Theorie.Reseaux.F3_signedCircuit_indecomposable | Graphes.GraphicLatticeIndecomposability | publique |
| F4_cut_indecomposable_of_nonseparable | CONSERVATION | Theorie.Reseaux.F4_cut_indecomposable_of_nonseparable | Graphes.GraphicLatticeIndecomposability | publique |
| F4_historical_nonseparable_iff_cut_indecomposable | CONSERVATION | Theorie.Reseaux.F4_historical_nonseparable_iff_cut_indecomposable | Graphes.GraphicLatticeIndecomposability | publique |
| F4_nonseparable_iff_cut_indecomposable | CONSERVATION | Theorie.Reseaux.F4_nonseparable_iff_cut_indecomposable | Graphes.GraphicLatticeIndecomposability | publique |
| F5_cycle_indecomposable_of_nonseparable | CONSERVATION | Theorie.Reseaux.F5_cycle_indecomposable_of_nonseparable | Graphes.GraphicLatticeIndecomposability | publique |
| F5_historical_nonseparable_iff_cycle_indecomposable | CONSERVATION | Theorie.Reseaux.F5_historical_nonseparable_iff_cycle_indecomposable | Graphes.GraphicLatticeIndecomposability | publique |
| F5_nonseparable_iff_cycle_indecomposable | CONSERVATION | Theorie.Reseaux.F5_nonseparable_iff_cycle_indecomposable | Graphes.GraphicLatticeIndecomposability | publique |
| F6_matroidConnected_iff_cut_indecomposable | RENOMMAGE | Theorie.Reseaux.F6_noCircuitSeparatingPartition_iff_cut_indecomposable | Graphes.GraphicLatticeIndecomposability | publique |
| F6_matroidConnected_iff_cycle_indecomposable | RENOMMAGE | Theorie.Reseaux.F6_noCircuitSeparatingPartition_iff_cycle_indecomposable | Graphes.GraphicLatticeIndecomposability | publique |
| F6_matroidConnected_iff_nonseparable | RENOMMAGE | Theorie.Reseaux.F6_noCircuitSeparatingPartition_iff_nonseparable | Graphes.GraphicLatticeIndecomposability | publique |
| IsBipartite | CONSERVATION | Theorie.Reseaux.IsBipartite | Graphes.GraphicLatticeMetric | publique |
| IsBond | CONSERVATION | Theorie.Reseaux.IsBond | Graphes.SignedCircuitsCocircuits | publique |
| IsCircuit | CONSERVATION | Theorie.Reseaux.IsCircuit | Graphes.SignedCircuitsCocircuits | publique |
| IsCutVertex | CONSERVATION | Theorie.Reseaux.IsCutVertex | Graphes.GraphicLatticeIndecomposability | publique |
| IsEdgeConnectivity | RENOMMAGE | Theorie.Reseaux.IsMinimumNonemptyCutCard | Graphes.GraphicLatticeMetric | publique |
| IsEulerian | RENOMMAGE | Theorie.Reseaux.HasEvenIndexedDegrees | Graphes.GraphicLatticeMetric | publique |
| IsEvenLattice | CONSERVATION | Theorie.IsEvenLattice | Fondations.IntegralLatticeMetric | publique |
| IsGirth | CONSERVATION | Theorie.Reseaux.IsGirth | Graphes.GraphicLatticeMetric | publique |
| IsGraphicMatroidConnected | RENOMMAGE | Theorie.Reseaux.HasNoCircuitSeparatingPartition | Graphes.GraphicLatticeIndecomposability | publique |
| IsNonseparable | CONSERVATION | Theorie.Reseaux.IsNonseparable | Graphes.GraphicLatticeIndecomposability | publique |
| IsOrthogonallyDecomposable | CONSERVATION | Theorie.IsOrthogonallyDecomposable | Fondations.IntegralLatticeOrthogonality | publique |
| IsOrthogonallyIndecomposable | CONSERVATION | Theorie.IsOrthogonallyIndecomposable | Fondations.IntegralLatticeOrthogonality | publique |
| IsOrthogonallyIndecomposableVector | CONSERVATION | Theorie.IsOrthogonallyIndecomposableVector | Fondations.IntegralLatticeOrthogonality | publique |
| IsQuadraticMinimum | CONSERVATION | Theorie.IsQuadraticMinimum | Fondations.IntegralLatticeMetric | publique |
| IsSignedBond | CONSERVATION | Theorie.Reseaux.IsSignedBond | Graphes.SignedCircuitsCocircuits | publique |
| IsSignedCircuit | CONSERVATION | Theorie.Reseaux.IsSignedCircuit | Graphes.SignedCircuitsCocircuits | publique |
| LatticeOrthogonal | CONSERVATION | Theorie.LatticeOrthogonal | Fondations.IntegralLatticeOrthogonality | publique |
| M4_bridgeTriangles | CONSERVATION | Theorie.Reseaux.M4_bridgeTriangles | Certification.GraphicLatticeExamples | publique |
| M4_bridgeTriangles_boundary | CONSERVATION | Theorie.Reseaux.M4_bridgeTriangles_boundary | Certification.GraphicLatticeExamples | publique |
| M4_bridgeTriangles_connected | CONSERVATION | _private.Certification.GraphicLatticeExamples.0.Theorie.Reseaux.M4_bridgeTriangles_connected | Certification.GraphicLatticeExamples | privée |
| M4_bridgeTriangles_cut_decomposable | CONSERVATION | Theorie.Reseaux.M4_bridgeTriangles_cut_decomposable | Certification.GraphicLatticeExamples | publique |
| M4_bridgeTriangles_cycle_decomposable | CONSERVATION | Theorie.Reseaux.M4_bridgeTriangles_cycle_decomposable | Certification.GraphicLatticeExamples | publique |
| M4_bridgeTriangles_degrees | CONSERVATION | _private.Certification.GraphicLatticeExamples.0.Theorie.Reseaux.M4_bridgeTriangles_degrees | Certification.GraphicLatticeExamples | privée |
| M4_bridgeTriangles_loopless | CONSERVATION | _private.Certification.GraphicLatticeExamples.0.Theorie.Reseaux.M4_bridgeTriangles_loopless | Certification.GraphicLatticeExamples | privée |
| M4_bridgeTriangles_matroid_disconnected | RENOMMAGE | Theorie.Reseaux.M4_bridgeTriangles_hasCircuitSeparatingPartition | Certification.GraphicLatticeExamples | publique |
| M4_bridgeTriangles_noPendant | CONSERVATION | _private.Certification.GraphicLatticeExamples.0.Theorie.Reseaux.M4_bridgeTriangles_noPendant | Certification.GraphicLatticeExamples | privée |
| M4_bridgeTriangles_separable | CONSERVATION | Theorie.Reseaux.M4_bridgeTriangles_separable | Certification.GraphicLatticeExamples | publique |
| M4_bridge_coordinate_zero | CONSERVATION | Theorie.Reseaux.M4_bridge_coordinate_zero | Certification.GraphicLatticeExamples | publique |
| M4_bridge_deletion_disconnects | CONSERVATION | Theorie.Reseaux.M4_bridge_deletion_disconnects | Certification.GraphicLatticeExamples | publique |
| M4_bridge_outside_circuits | CONSERVATION | Theorie.Reseaux.M4_bridge_outside_circuits | Certification.GraphicLatticeExamples | publique |
| M4_bridge_signedCut | CONSERVATION | Theorie.Reseaux.M4_bridge_signedCut | Certification.GraphicLatticeExamples | publique |
| M4_sharedVertexTriangles | CONSERVATION | Theorie.Reseaux.M4_sharedVertexTriangles | Certification.GraphicLatticeExamples | publique |
| M4_sharedVertexTriangles_boundary | CONSERVATION | Theorie.Reseaux.M4_sharedVertexTriangles_boundary | Certification.GraphicLatticeExamples | publique |
| M4_sharedVertexTriangles_connected | CONSERVATION | _private.Certification.GraphicLatticeExamples.0.Theorie.Reseaux.M4_sharedVertexTriangles_connected | Certification.GraphicLatticeExamples | privée |
| M4_sharedVertexTriangles_cut_decomposable | CONSERVATION | Theorie.Reseaux.M4_sharedVertexTriangles_cut_decomposable | Certification.GraphicLatticeExamples | publique |
| M4_sharedVertexTriangles_cycle_decomposable | CONSERVATION | Theorie.Reseaux.M4_sharedVertexTriangles_cycle_decomposable | Certification.GraphicLatticeExamples | publique |
| M4_sharedVertexTriangles_degrees | CONSERVATION | _private.Certification.GraphicLatticeExamples.0.Theorie.Reseaux.M4_sharedVertexTriangles_degrees | Certification.GraphicLatticeExamples | privée |
| M4_sharedVertexTriangles_loopless | CONSERVATION | _private.Certification.GraphicLatticeExamples.0.Theorie.Reseaux.M4_sharedVertexTriangles_loopless | Certification.GraphicLatticeExamples | privée |
| M4_sharedVertexTriangles_matroid_disconnected | RENOMMAGE | Theorie.Reseaux.M4_sharedVertexTriangles_hasCircuitSeparatingPartition | Certification.GraphicLatticeExamples | publique |
| M4_sharedVertexTriangles_noPendant | CONSERVATION | _private.Certification.GraphicLatticeExamples.0.Theorie.Reseaux.M4_sharedVertexTriangles_noPendant | Certification.GraphicLatticeExamples | privée |
| M4_sharedVertexTriangles_separable | CONSERVATION | Theorie.Reseaux.M4_sharedVertexTriangles_separable | Certification.GraphicLatticeExamples | publique |
| M5_loop_cut_coordinate_zero | CONSERVATION | Theorie.Reseaux.M5_loop_cut_coordinate_zero | Certification.GraphicLatticeExamples | publique |
| M5_loop_orthogonal_factor | CONSERVATION | Theorie.Reseaux.M5_loop_orthogonal_factor | Certification.GraphicLatticeExamples | publique |
| M5_loop_projection_eq | CONSERVATION | Theorie.Reseaux.M5_loop_projection_eq | Certification.GraphicLatticeExamples | publique |
| M5_loop_projection_mem_cycle | CONSERVATION | Theorie.Reseaux.M5_loop_projection_mem_cycle | Certification.GraphicLatticeExamples | publique |
| M5_loop_standard_factor | CONSERVATION | Theorie.Reseaux.M5_loop_standard_factor | Certification.GraphicLatticeExamples | publique |
| M5_loop_unit_mem_cycle | CONSERVATION | Theorie.Reseaux.M5_loop_unit_mem_cycle | Certification.GraphicLatticeExamples | publique |
| M5_loop_unit_norm | CONSERVATION | Theorie.Reseaux.M5_loop_unit_norm | Certification.GraphicLatticeExamples | publique |
| NoPendantVertices | CONSERVATION | Theorie.Reseaux.NoPendantVertices | Graphes.GraphicLatticeIndecomposability | publique |
| UnitCoefficients | CONSERVATION | Theorie.UnitCoefficients | Fondations.IntegralConformalDecomposition | publique |
| circuits_confined_of_stable_projection | CONSERVATION | Theorie.Reseaux.circuits_confined_of_stable_projection | Graphes.GraphicLatticeIndecomposability | publique |
| component_count_ge_outside_add_one | CONSERVATION | _private.Graphes.GraphicLatticeIndecomposability.0.Theorie.Reseaux.component_count_ge_outside_add_one | Graphes.GraphicLatticeIndecomposability | privée |
| conformal_add | CONSERVATION | Theorie.conformal_add | Fondations.IntegralLatticeOrthogonality | publique |
| conformal_decomposition | CONSERVATION | Theorie.conformal_decomposition | Fondations.IntegralConformalDecomposition | publique |
| conformal_edgeSupport_subset | RENOMMAGE | Theorie.conformal_integralSupport_subset | Fondations.IntegralConformalDecomposition | publique |
| conformal_list_sum_split | CONSERVATION | Theorie.conformal_list_sum_split | Fondations.IntegralLatticeOrthogonality | publique |
| conformal_natAbs_sub | CONSERVATION | Theorie.conformal_natAbs_sub | Fondations.IntegralConformalDecomposition | publique |
| conformal_sub | CONSERVATION | Theorie.conformal_sub | Fondations.IntegralConformalDecomposition | publique |
| conformal_support_subset | CONSERVATION | Theorie.conformal_support_subset | Fondations.IntegralConformalDecomposition | publique |
| conformal_trans | CONSERVATION | Theorie.conformal_trans | Fondations.IntegralConformalDecomposition | publique |
| conformal_zero | CONSERVATION | Theorie.conformal_zero | Fondations.IntegralLatticeOrthogonality | publique |
| connected_incident_of_nonempty_edges | CONSERVATION | Theorie.Reseaux.connected_incident_of_nonempty_edges | Graphes.GraphicLatticeIndecomposability | publique |
| crossing_crossing | CONSERVATION | _private.Graphes.SignedCircuitsCocircuits.0.Theorie.Reseaux.crossing_crossing | Graphes.SignedCircuitsCocircuits | privée |
| crossing_noncrossing | CONSERVATION | _private.Graphes.SignedCircuitsCocircuits.0.Theorie.Reseaux.crossing_noncrossing | Graphes.SignedCircuitsCocircuits | privée |
| cutEdges_compl | CONSERVATION | Theorie.Reseaux.cutEdges_compl | Graphes.SignedCircuitsCocircuits | publique |
| cutEdges_partition_card_lt | CONSERVATION | _private.Graphes.SignedCircuitsCocircuits.0.Theorie.Reseaux.cutEdges_partition_card_lt | Graphes.SignedCircuitsCocircuits | privée |
| cutEdges_partition_disjoint | CONSERVATION | Theorie.Reseaux.cutEdges_partition_disjoint | Graphes.SignedCircuitsCocircuits | publique |
| cutEdges_partition_union | CONSERVATION | Theorie.Reseaux.cutEdges_partition_union | Graphes.SignedCircuitsCocircuits | publique |
| cutEdges_strict_partition | CONSERVATION | Theorie.Reseaux.cutEdges_strict_partition | Graphes.SignedCircuitsCocircuits | publique |
| cutEdges_symmDiff | CONSERVATION | Theorie.Reseaux.cutEdges_symmDiff | Graphes.SignedCircuitsCocircuits | publique |
| cutEdges_symmDiff_of_subset | CONSERVATION | Theorie.Reseaux.cutEdges_symmDiff_of_subset | Graphes.SignedCircuitsCocircuits | publique |
| cutLattice_le_factor_of_singleton | CONSERVATION | Theorie.Reseaux.cutLattice_le_factor_of_singleton | Graphes.GraphicLatticeIndecomposability | publique |
| cutVertex_exists_partition | CONSERVATION | Theorie.Reseaux.cutVertex_exists_partition | Graphes.GraphicLatticeIndecomposability | publique |
| cut_decomposable_of_cycle_stable_partition | CONSERVATION | Theorie.Reseaux.cut_decomposable_of_cycle_stable_partition | Graphes.GraphicLatticeIndecomposability | publique |
| cut_supportedFactor_ne_bot_of_stable | CONSERVATION | Theorie.Reseaux.cut_supportedFactor_ne_bot_of_stable | Graphes.GraphicLatticeIndecomposability | publique |
| cut_supportedFactor_ne_bot_of_vertex | CONSERVATION | Theorie.Reseaux.cut_supportedFactor_ne_bot_of_vertex | Graphes.GraphicLatticeIndecomposability | publique |
| cycle_decomposition_exists_stable_partition | CONSERVATION | Theorie.Reseaux.cycle_decomposition_exists_stable_partition | Graphes.GraphicLatticeIndecomposability | publique |
| cycle_dot_potential_zero | SUBSTITUTION | intCycle_dot_intCut_zero + Network.transpose_incidence_mulVec | — | — |
| cycle_factors_conformal | CONSERVATION | Theorie.Reseaux.cycle_factors_conformal | Graphes.GraphicLatticeIndecomposability | publique |
| cycle_factors_disjoint_coordinates | CONSERVATION | Theorie.Reseaux.cycle_factors_disjoint_coordinates | Graphes.GraphicLatticeIndecomposability | publique |
| cycle_supportedFactor_ne_bot_of_circuit | CONSERVATION | Theorie.Reseaux.cycle_supportedFactor_ne_bot_of_circuit | Graphes.GraphicLatticeIndecomposability | publique |
| cycle_supportedFactor_ne_bot_of_degree | CONSERVATION | Theorie.Reseaux.cycle_supportedFactor_ne_bot_of_degree | Graphes.GraphicLatticeIndecomposability | publique |
| cycle_supportedFactor_ne_bot_of_separator | CONSERVATION | Theorie.Reseaux.cycle_supportedFactor_ne_bot_of_separator | Graphes.GraphicLatticeIndecomposability | publique |
| edgeConnectivity_exists | RENOMMAGE | Theorie.Reseaux.minimumNonemptyCutCard_exists | Graphes.GraphicLatticeMetric | publique |
| edgeRank_lt_incident_card | CONSERVATION | Theorie.Reseaux.edgeRank_lt_incident_card | Graphes.GraphicLatticeIndecomposability | publique |
| edgeSupport | RENOMMAGE | Theorie.integralSupport | Fondations.IntegralConformalDecomposition | publique |
| exists_circuit_of_degree_except_one | CONSERVATION | Theorie.Reseaux.exists_circuit_of_degree_except_one | Graphes.GraphicLatticeIndecomposability | publique |
| exists_circuit_subset_of_not_forest | CONSERVATION | Theorie.Reseaux.exists_circuit_subset_of_not_forest | Graphes.SignedCircuitsCocircuits | publique |
| exists_incident_of_minDegree | CONSERVATION | _private.Graphes.GraphicLatticeIndecomposability.0.Theorie.Reseaux.exists_incident_of_minDegree | Graphes.GraphicLatticeIndecomposability | privée |
| exists_min_abs_on_support | SUBSTITUTION | Finset.exists_min_image | — | — |
| girth_exists | CONSERVATION | Theorie.Reseaux.girth_exists | Graphes.GraphicLatticeMetric | publique |
| incidence_single_int | SUBSTITUTION | Matrix.mulVec_single_one | — | — |
| incidentVerticesFinset | CONSERVATION | Theorie.Reseaux.incidentVerticesFinset | Graphes.GraphicLatticeIndecomposability | publique |
| indecomposableVector_mem_factor | CONSERVATION | Theorie.indecomposableVector_mem_factor | Fondations.IntegralLatticeOrthogonality | publique |
| indexedDegree | CONSERVATION | Theorie.Reseaux.indexedDegree | Graphes.GraphicLatticeMetric | publique |
| indexedDegree_eq_singleton_norm_add_loops | CONSERVATION | Theorie.Reseaux.indexedDegree_eq_singleton_norm_add_loops | Graphes.GraphicLatticeMetric | publique |
| indexedDegree_even_iff_singleton_norm_even | CONSERVATION | Theorie.Reseaux.indexedDegree_even_iff_singleton_norm_even | Graphes.GraphicLatticeMetric | publique |
| indexedLoopCount | CONSERVATION | Theorie.Reseaux.indexedLoopCount | Graphes.GraphicLatticeMetric | publique |
| intCut_eq_sum_singleton_gradients | CONSERVATION | Theorie.Reseaux.intCut_eq_sum_singleton_gradients | Graphes.GraphicLatticeMetric | publique |
| intCut_exists_conformal_bond | CONSERVATION | Theorie.Reseaux.intCut_exists_conformal_bond | Graphes.SignedCircuitsCocircuits | publique |
| intCut_exists_conformal_cut | CONSERVATION | Theorie.Reseaux.intCut_exists_conformal_cut | Graphes.SignedCircuitsCocircuits | publique |
| intCut_exists_cut_support_subset | CONSERVATION | Theorie.Reseaux.intCut_exists_cut_support_subset | Graphes.SignedCircuitsCocircuits | publique |
| intCut_exists_potential | CONSERVATION | Theorie.Reseaux.intCut_exists_potential | Graphes.SignedCircuitsCocircuits | publique |
| intCut_mem_of_cycle_annihilator | CONSERVATION | Theorie.Reseaux.intCut_mem_of_cycle_annihilator | Graphes.GraphicLatticeIndecomposability | publique |
| intCycle_dot_intCut_zero | CONSERVATION | Theorie.Reseaux.intCycle_dot_intCut_zero | Graphes.GraphicLatticeMetric | publique |
| intCycle_eq_zero_of_forest_support | CONSERVATION | Theorie.Reseaux.intCycle_eq_zero_of_forest_support | Graphes.SignedCircuitsCocircuits | publique |
| intCycle_exists_circuit_support_subset | CONSERVATION | Theorie.Reseaux.intCycle_exists_circuit_support_subset | Graphes.SignedCircuitsCocircuits | publique |
| intCycle_exists_conformal_circuit | CONSERVATION | Theorie.Reseaux.intCycle_exists_conformal_circuit | Graphes.SignedCircuitsCocircuits | publique |
| intCycle_strict_conformal_reduction | CONSERVATION | Theorie.Reseaux.intCycle_strict_conformal_reduction | Graphes.SignedCircuitsCocircuits | publique |
| l1Mass | CONSERVATION | _private.Fondations.IntegralConformalDecomposition.0.Theorie.l1Mass | Fondations.IntegralConformalDecomposition | privée |
| l1Mass_pos | CONSERVATION | _private.Fondations.IntegralConformalDecomposition.0.Theorie.l1Mass_pos | Fondations.IntegralConformalDecomposition | privée |
| l1Mass_sub_lt | CONSERVATION | _private.Fondations.IntegralConformalDecomposition.0.Theorie.l1Mass_sub_lt | Fondations.IntegralConformalDecomposition | privée |
| latticeOrthogonal_disjoint | CONSERVATION | Theorie.latticeOrthogonal_disjoint | Fondations.IntegralLatticeOrthogonality | publique |
| latticeOrthogonal_symm | CONSERVATION | Theorie.latticeOrthogonal_symm | Fondations.IntegralLatticeOrthogonality | publique |
| lattices_eq_bot_of_isEmpty_edges | CONSERVATION | Theorie.Reseaux.lattices_eq_bot_of_isEmpty_edges | Graphes.GraphicLatticeIndecomposability | publique |
| mem_edgeSupport | RENOMMAGE | Theorie.mem_integralSupport | Fondations.IntegralConformalDecomposition | publique |
| mem_incidentVerticesFinset | CONSERVATION | Theorie.Reseaux.mem_incidentVerticesFinset | Graphes.GraphicLatticeIndecomposability | publique |
| mem_supportedFactor | CONSERVATION | Theorie.mem_supportedFactor | Fondations.IntegralLatticeOrthogonality | publique |
| minDegree_of_connected_noPendant | CONSERVATION | Theorie.Reseaux.minDegree_of_connected_noPendant | Graphes.GraphicLatticeIndecomposability | publique |
| minimum_cut_is_bond | CONSERVATION | Theorie.Reseaux.minimum_cut_is_bond | Graphes.GraphicLatticeMetric | publique |
| nonempty_edges_of_cutVertex | CONSERVATION | Theorie.Reseaux.nonempty_edges_of_cutVertex | Graphes.GraphicLatticeIndecomposability | publique |
| nonorthogonal_vectors_same_factor | CONSERVATION | Theorie.nonorthogonal_vectors_same_factor | Fondations.IntegralLatticeOrthogonality | publique |
| orthogonal_factor_sum_unique | SUBSTITUTION | Submodule.disjoint_iff_add_eq_zero | — | — |
| potential_eq_sum_singleton_gradients | CONSERVATION | Theorie.Reseaux.potential_eq_sum_singleton_gradients | Graphes.GraphicLatticeMetric | publique |
| preconnected_delete_of_not_cutVertex | CONSERVATION | Theorie.Reseaux.preconnected_delete_of_not_cutVertex | Graphes.GraphicLatticeIndecomposability | publique |
| quadraticNorm | CONSERVATION | Theorie.quadraticNorm | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_add | CONSERVATION | Theorie.quadraticNorm_add | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_conformal_unit_le | CONSERVATION | Theorie.quadraticNorm_conformal_unit_le | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_eq_euclidean | SUBSTITUTION | integralEmbedding_inner | — | — |
| quadraticNorm_even_add | CONSERVATION | Theorie.quadraticNorm_even_add | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_even_finset_sum | CONSERVATION | Theorie.quadraticNorm_even_finset_sum | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_even_iff_sum_even | CONSERVATION | Theorie.quadraticNorm_even_iff_sum_even | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_even_list_sum | CONSERVATION | Theorie.quadraticNorm_even_list_sum | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_even_smul | CONSERVATION | Theorie.quadraticNorm_even_smul | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_nonneg | CONSERVATION | _private.Fondations.IntegralLatticeMetric.0.Theorie.quadraticNorm_nonneg | Fondations.IntegralLatticeMetric | privée |
| quadraticNorm_pos | SUBSTITUTION | integralEmbedding_inner_self_pos | — | — |
| quadraticNorm_signedCircuit | CONSERVATION | Theorie.Reseaux.quadraticNorm_signedCircuit | Graphes.GraphicLatticeMetric | publique |
| quadraticNorm_signedCut | CONSERVATION | Theorie.Reseaux.quadraticNorm_signedCut | Graphes.GraphicLatticeMetric | publique |
| quadraticNorm_smul | CONSERVATION | Theorie.quadraticNorm_smul | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_sub_sum_even | CONSERVATION | Theorie.quadraticNorm_sub_sum_even | Fondations.IntegralLatticeMetric | publique |
| quadraticNorm_unitCoefficients | CONSERVATION | Theorie.quadraticNorm_unitCoefficients | Fondations.IntegralLatticeMetric | publique |
| restrictVector | CONSERVATION | Theorie.restrictVector | Fondations.IntegralLatticeOrthogonality | publique |
| restrictVector_add | CONSERVATION | Theorie.restrictVector_add | Fondations.IntegralLatticeOrthogonality | publique |
| restrictVector_add_compl | CONSERVATION | Theorie.restrictVector_add_compl | Fondations.IntegralLatticeOrthogonality | publique |
| restrictVector_cut_of_cycle_stable | CONSERVATION | Theorie.Reseaux.restrictVector_cut_of_cycle_stable | Graphes.GraphicLatticeIndecomposability | publique |
| restrictVector_cycle_balance_off_separator | CONSERVATION | _private.Graphes.GraphicLatticeIndecomposability.0.Theorie.Reseaux.restrictVector_cycle_balance_off_separator | Graphes.GraphicLatticeIndecomposability | privée |
| restrictVector_dot_swap | CONSERVATION | Theorie.restrictVector_dot_swap | Fondations.IntegralLatticeOrthogonality | publique |
| restrictVector_mem_cycle_of_separator | CONSERVATION | Theorie.Reseaux.restrictVector_mem_cycle_of_separator | Graphes.GraphicLatticeIndecomposability | publique |
| restrictedDegree | CONSERVATION | Theorie.Reseaux.restrictedDegree | Graphes.GraphicLatticeMetric | publique |
| restrictedDegree_eq_full_of_separator | CONSERVATION | Theorie.Reseaux.restrictedDegree_eq_full_of_separator | Graphes.GraphicLatticeIndecomposability | publique |
| restrictedDegree_eq_zero_of_not_incident | CONSERVATION | _private.Graphes.GraphicLatticeIndecomposability.0.Theorie.Reseaux.restrictedDegree_eq_zero_of_not_incident | Graphes.GraphicLatticeIndecomposability | privée |
| restrictedDegree_full_eq_indexedDegree | CONSERVATION | Theorie.Reseaux.restrictedDegree_full_eq_indexedDegree | Graphes.GraphicLatticeMetric | publique |
| restrictedDegree_pos_of_incident | CONSERVATION | _private.Graphes.GraphicLatticeIndecomposability.0.Theorie.Reseaux.restrictedDegree_pos_of_incident | Graphes.GraphicLatticeIndecomposability | privée |
| restricted_reaches_eq_of_not_incident | CONSERVATION | _private.Graphes.GraphicLatticeIndecomposability.0.Theorie.Reseaux.restricted_reaches_eq_of_not_incident | Graphes.GraphicLatticeIndecomposability | privée |
| signedCircuit_ne_zero | CONSERVATION | Theorie.Reseaux.signedCircuit_ne_zero | Graphes.SignedCircuitsCocircuits | publique |
| signedCircuit_neg | CONSERVATION | Theorie.Reseaux.signedCircuit_neg | Graphes.SignedCircuitsCocircuits | publique |
| signedCut | CONSERVATION | Theorie.Reseaux.signedCut | Graphes.SignedCircuitsCocircuits | publique |
| signedCut_compl | CONSERVATION | Theorie.Reseaux.signedCut_compl | Graphes.SignedCircuitsCocircuits | publique |
| signedCut_exists_conformal_bond | CONSERVATION | Theorie.Reseaux.signedCut_exists_conformal_bond | Graphes.SignedCircuitsCocircuits | publique |
| signedCut_mem_intCutLattice | CONSERVATION | Theorie.Reseaux.signedCut_mem_intCutLattice | Graphes.SignedCircuitsCocircuits | publique |
| signedCut_ne_zero_iff | CONSERVATION | Theorie.Reseaux.signedCut_ne_zero_iff | Graphes.SignedCircuitsCocircuits | publique |
| signedCut_partition | CONSERVATION | Theorie.Reseaux.signedCut_partition | Graphes.SignedCircuitsCocircuits | publique |
| signedCut_partition_conformal | CONSERVATION | Theorie.Reseaux.signedCut_partition_conformal | Graphes.SignedCircuitsCocircuits | publique |
| signedCut_threshold_conformal | CONSERVATION | Theorie.Reseaux.signedCut_threshold_conformal | Graphes.SignedCircuitsCocircuits | publique |
| signedCut_values | CONSERVATION | Theorie.Reseaux.signedCut_values | Graphes.SignedCircuitsCocircuits | publique |
| singleton_cut_isBond_of_not_cutVertex | CONSERVATION | Theorie.Reseaux.singleton_cut_isBond_of_not_cutVertex | Graphes.GraphicLatticeIndecomposability | publique |
| singleton_gradient_mem_factor | CONSERVATION | Theorie.Reseaux.singleton_gradient_mem_factor | Graphes.GraphicLatticeIndecomposability | publique |
| singleton_gradient_mem_left_of_adj | CONSERVATION | Theorie.Reseaux.singleton_gradient_mem_left_of_adj | Graphes.GraphicLatticeIndecomposability | publique |
| singleton_gradient_mem_separated_factor | CONSERVATION | Theorie.Reseaux.singleton_gradient_mem_separated_factor | Graphes.GraphicLatticeIndecomposability | publique |
| singleton_gradient_ne_zero_of_incident | CONSERVATION | Theorie.Reseaux.singleton_gradient_ne_zero_of_incident | Graphes.GraphicLatticeIndecomposability | publique |
| singleton_gradients_coordinate_nonpos | CONSERVATION | _private.Graphes.GraphicLatticeIndecomposability.0.Theorie.Reseaux.singleton_gradients_coordinate_nonpos | Graphes.GraphicLatticeIndecomposability | privée |
| singleton_gradients_dot_neg_of_adj | CONSERVATION | Theorie.Reseaux.singleton_gradients_dot_neg_of_adj | Graphes.GraphicLatticeIndecomposability | publique |
| stable_projection_of_circuits_confined | CONSERVATION | Theorie.Reseaux.stable_projection_of_circuits_confined | Graphes.GraphicLatticeIndecomposability | publique |
| sum_restrictedDegree | CONSERVATION | Theorie.Reseaux.sum_restrictedDegree | Graphes.GraphicLatticeIndecomposability | publique |
| supportedFactor | CONSERVATION | Theorie.supportedFactor | Fondations.IntegralLatticeOrthogonality | publique |
| supportedFactor_le | CONSERVATION | Theorie.supportedFactor_le | Fondations.IntegralLatticeOrthogonality | publique |
| supportedFactors_compl_orthogonal | CONSERVATION | Theorie.supportedFactors_compl_orthogonal | Fondations.IntegralLatticeOrthogonality | publique |
| supportedFactors_orthogonal | CONSERVATION | Theorie.supportedFactors_orthogonal | Fondations.IntegralLatticeOrthogonality | publique |
| supportedFactors_sup_of_stable | CONSERVATION | Theorie.supportedFactors_sup_of_stable | Fondations.IntegralLatticeOrthogonality | publique |
| unitCoefficients_conformal_square_le | CONSERVATION | _private.Fondations.IntegralLatticeMetric.0.Theorie.unitCoefficients_conformal_square_le | Fondations.IntegralLatticeMetric | privée |
| unitCoefficients_neg | CONSERVATION | Theorie.unitCoefficients_neg | Fondations.IntegralConformalDecomposition | publique |
| unit_minimalSupport_indecomposable | CONSERVATION | Theorie.unit_minimalSupport_indecomposable | Fondations.IntegralLatticeOrthogonality | publique |
| unit_sub_multiple_conformal | CONSERVATION | Theorie.unit_sub_multiple_conformal | Fondations.IntegralConformalDecomposition | publique |
| unit_sum_coordinate_mul_nonpos | CONSERVATION | _private.Fondations.IntegralLatticeOrthogonality.0.Theorie.unit_sum_coordinate_mul_nonpos | Fondations.IntegralLatticeOrthogonality | privée |
| unit_sum_orthogonal_coordinate_mul_zero | CONSERVATION | _private.Fondations.IntegralLatticeOrthogonality.0.Theorie.unit_sum_orthogonal_coordinate_mul_zero | Fondations.IntegralLatticeOrthogonality | privée |
| unit_sum_orthogonal_disjoint_support | CONSERVATION | Theorie.unit_sum_orthogonal_disjoint_support | Fondations.IntegralLatticeOrthogonality | publique |
| zeroLattice_indecomposable | CONSERVATION | Theorie.zeroLattice_indecomposable | Fondations.IntegralLatticeOrthogonality | publique |

## 7. Déclarations supplémentaires

- IsEdgeConnectivity
- coe_integralSupport
- edgeConnectivity_exists
- edgeConnectivity_iff_minimumNonemptyCutCard
- edgeConnectivity_zero_of_not_connected
- isBipartite_iff_loopless_support
- noCircuitSeparatingPartition_of_isEmpty
- nonzero_indecomposable_iff

## 8. Certification et limites

240/240 déclarations explicites retrouvées sans ambiguïté dans les 345 constantes attribuées aux sept modules. Axiomes usuels uniquement ; aucune divergence de type ou de corps. Voir le bilan 192. La correspondance nominative ne prétend pas établir une identité textuelle des preuves ou hypothèses adaptées.

## 9. Empreintes des sources officielles

```
7def0230cc17d6a14992b29d330327f043e7c7a2d9a35e4f2889a7860d2cf948  Fondations/IntegralConformalDecomposition.lean
9f16909a6616ce1f764bdeb4b81910b7530f84a7166751415d594e16127acda2  Fondations/IntegralLatticeMetric.lean
6fcd3b168e71bdabe4217ff53ab63d813f5809b71cc2bd8931af1a2ea7483c46  Fondations/IntegralLatticeOrthogonality.lean
eeca106082954e0c481e6b3bbe60e0967b120677bab2bcf5e18c1750097784da  Graphes/SignedCircuitsCocircuits.lean
3f89a22fedadc0f341871a24869fd2724ae6537a3f47d42c2c67fccce4109910  Graphes/GraphicLatticeMetric.lean
6948181b8c72e142838a5eef7ded2cd0abc28c871f3fcc5b36ca97ac184bfaf5  Graphes/GraphicLatticeIndecomposability.lean
981a52d96788ffa95dde21471d91b20662740c1f681f987f0c4930678b0f645d  Certification/GraphicLatticeExamples.lean
```

## Publication effective — Lot 192

22 décembre 2026. Commit scientifique 08d47be17458d0eda6009b70abde209f44902540. Push sans forçage réussi ; concordance HEAD local, origin/main et HEAD distant vérifiée par la commande 098, statut 0. Sept sources certifiées intactes. Phase 6 achevée. IX.K.3, IX.K.4 et IX.L non engagées.
