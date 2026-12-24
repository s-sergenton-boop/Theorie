import Reseaux.ImperfectionReduction
import Reseaux.ElementaryTwoPole
import Reseaux.ElementarySeries

/-! # Exact elementary tests of IX.I.

The historical elementary networks are reused: two opposite parallel
indices and a loop; a two-edge path and its polar completion.
-/

namespace Theorie.Reseaux

open Elementary

private theorem mixed_reaches_bottom_transfer : ∀ v, mixedNetwork.Reaches v false := by
  have h : mixedNetwork.Reaches true false := (twoPole_reaches_iff mixedNetwork).mpr (by rw [mixed_crossingEdges]; decide)
  intro v
  cases v
  · exact Relation.ReflTransGen.refl
  · exact h

private theorem path_reaches_bottom_transfer : ∀ v, (seriesNetwork (Fin 1) (Fin 1)).Reaches v 2 := by
  have h : (seriesNetwork (Fin 1) (Fin 1)).Reaches 0 2 := series_reaches ⟨0⟩ ⟨0⟩
  intro v
  rcases series_access (E := Fin 1) (F := Fin 1) (Or.inl ⟨0⟩) v with hv | hv
  · exact hv.trans h
  · exact hv

/-- Two opposite parallel indices carry opposite complete currents;
the loop has exactly zero current. -/
theorem mixed_fullCurrent_values :
    mixedNetwork.fullCurrent true false 0 = 1 ∧
    mixedNetwork.fullCurrent true false 1 = -1 ∧ mixedNetwork.fullCurrent true false 2 = 0 := by
  have h := mixedNetwork.groundedTranspedance_diagonal false true false (by decide)
    mixed_reaches_bottom_transfer mixed_reaches_bottom_transfer
  rw [mixed_forest_count] at h
  refine ⟨?_, ?_, ?_⟩
  · change mixedNetwork.groundedTranspedance false true false true false = 1
    exact h
  · change mixedNetwork.groundedTranspedance false true false false true = -1
    rw [mixedNetwork.groundedTranspedance_reverse_right, h]
    norm_num
  · change mixedNetwork.groundedTranspedance false true false false false = 0
    exact mixedNetwork.groundedTranspedance_self_right false true false false

/-- Exact real transfer with rational value and integer transfer under a change of ground. -/
theorem mixed_transfer_ground_values :
    mixedNetwork.groundedTransfer ℝ false true false true false = 1/2 ∧
    mixedNetwork.groundedTranspedance true true false true false = 1 := by
  have h := mixedNetwork.groundedTranspedance_diagonal false true false (by decide)
    mixed_reaches_bottom_transfer mixed_reaches_bottom_transfer
  rw [mixed_forest_count] at h
  have hz := mixedNetwork.groundedTranspedance_eq_treeCount_mul false true false true false mixed_reaches_bottom_transfer
  rw [h, mixed_tree_count] at hz
  have hr : ∀ v, mixedNetwork.Reaches v true := fun v =>
    (mixed_reaches_bottom_transfer v).trans (mixedNetwork.reaches_reverse_path (mixed_reaches_bottom_transfer true))
  constructor
  · norm_num at hz
    linarith
  · rw [mixedNetwork.groundedTranspedance_ground_independent true false true false true false hr mixed_reaches_bottom_transfer]
    exact h

/-- A loop deletion preserves the tree count exactly. -/
theorem mixed_delete_loop_tree_count :
    ((mixedNetwork.deleteEdge 2).spanningTrees false).card = 2 := by
  have h := mixedNetwork.treeCount_deleteEdge_transfer false 2 mixed_reaches_bottom_transfer
  change (((mixedNetwork.deleteEdge 2).spanningTrees false).card : ℤ) +
    mixedNetwork.groundedTranspedance false false false false false = (mixedNetwork.spanningTrees false).card at h
  rw [mixedNetwork.groundedTranspedance_self_left, add_zero, mixed_tree_count] at h
  exact_mod_cast h

/-- Identifying the two poles eliminates their transfer. -/
theorem mixed_contract_poles_transfer_zero :
    let D := mixedNetwork.addPolarEdge true false
    (D.contractEdge none).groundedTransfer ℝ (D.contractVertex none false)
      (D.contractVertex none true) (D.contractVertex none false)
      (D.contractVertex none true) (D.contractVertex none false) = 0 := by
  dsimp only
  rw [mixedNetwork.groundedTransfer_identifyPair false true false true false true false mixed_reaches_bottom_transfer (by decide)]
  rw [mixed_transfer_ground_values.1]
  norm_num

/-- Every series index in the two-edge path is a bridge. -/
theorem path_delete_bridge_tree_count (e : Fin 1 ⊕ Fin 1) :
    (((seriesNetwork (Fin 1) (Fin 1)).deleteEdge e).spanningTrees 2).card = 0 := by
  have hne : (seriesNetwork (Fin 1) (Fin 1)).tail e ≠ (seriesNetwork (Fin 1) (Fin 1)).head e := by
    cases e with
    | inl i => fin_cases i; decide
    | inr i => fin_cases i; decide
  have h := (seriesNetwork (Fin 1) (Fin 1)).treeCount_delete_add_contract 2 e path_reaches_bottom_transfer hne
  rw [twoEdgePath_tree_count] at h
  have hc := ((seriesNetwork (Fin 1) (Fin 1)).contractEdge e).treeCount_pos_of_access ((seriesNetwork (Fin 1) (Fin 1)).contractVertex e 2)
    ((seriesNetwork (Fin 1) (Fin 1)).contractEdge_reaches e 2 path_reaches_bottom_transfer)
  omega

/-- Both path currents are exactly one, with full width one. -/
theorem path_fullCurrent_value (e : Fin 1 ⊕ Fin 1) :
    (seriesNetwork (Fin 1) (Fin 1)).fullCurrent 0 2 e = 1 := by
  let p : Fin 3 → ℝ := fun v => seriesVoltage ((1:ℝ)/2) v / ((1:ℝ)/2)
  have hp : (seriesNetwork (Fin 1) (Fin 1)).IsUnitCurrentPotential 0 2 p := by
    refine ⟨?_, ?_, ?_⟩
    · change seriesVoltage ((1:ℝ)/2) 2 / ((1:ℝ)/2) = 0
      have hv : seriesVoltage ((1:ℝ)/2) 2 = 0 := by
        unfold seriesVoltage
        rw [ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
          ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
      rw [hv, zero_div]
    · change (seriesNetwork (Fin 1) (Fin 1)).divergence (fun v => seriesVoltage ((1:ℝ)/2) v / ((1:ℝ)/2)) 0 = 1
      rw [(seriesNetwork (Fin 1) (Fin 1)).divergence_div, series_divergence_top]
      norm_num
    · intro v hv₀ hv₂
      have hv : v = 1 := by
        fin_cases v <;> simp_all
      subst v
      change (seriesNetwork (Fin 1) (Fin 1)).divergence (fun v => seriesVoltage ((1:ℝ)/2) v / ((1:ℝ)/2)) 1 = 0
      rw [(seriesNetwork (Fin 1) (Fin 1)).divergence_div, series_divergence_middle]
      norm_num
  have hpot := (seriesNetwork (Fin 1) (Fin 1)).unitCurrentPotential_unique 0 2 path_reaches_bottom_transfer _ _
    ((seriesNetwork (Fin 1) (Fin 1)).groundedTransferPotential_isUnitCurrentPotential 0 2 (by decide) path_reaches_bottom_transfer) hp
  have h := (seriesNetwork (Fin 1) (Fin 1)).fullCurrent_cast 0 2 path_reaches_bottom_transfer e
  rw [hpot, twoEdgePath_tree_count, Nat.cast_one, one_mul] at h
  change ((seriesNetwork (Fin 1) (Fin 1)).fullCurrent 0 2 e : ℝ) = (seriesNetwork (Fin 1) (Fin 1)).current
    (fun v => seriesVoltage ((1:ℝ)/2) v / ((1:ℝ)/2)) e at h
  rw [(seriesNetwork (Fin 1) (Fin 1)).current_div_potential] at h
  cases e with
  | inl i =>
    rw [series_current_left] at h
    norm_num at h
    exact_mod_cast h
  | inr i =>
    rw [series_current_right] at h
    norm_num at h
    exact_mod_cast h

/-- A triangle completion has prime complexity, but deleting the polar
edge gives an irreducible path with two equal, nonzero full currents
and a trivial two-edge cut. This is the qualification of B02 (6.21). -/
theorem triangle_completion_trivial_imperfection :
    (((seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2).spanningTrees 0).card = 3 ∧
    Nat.Prime (((seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2).spanningTrees 0).card ∧
    (seriesNetwork (Fin 1) (Fin 1)).currentReduction 0 2 = 1 ∧
    (seriesNetwork (Fin 1) (Fin 1)).fullCurrent 0 2 (Sum.inl 0) = 1 ∧ (seriesNetwork (Fin 1) (Fin 1)).fullCurrent 0 2 (Sum.inr 0) = 1 ∧
    ¬ (seriesNetwork (Fin 1) (Fin 1)).NoPolarPairCut 0 2 (Sum.inl 0) (Sum.inr 0) := by
  have hcount : (((seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2).spanningTrees 0).card = 3 := by
    rw [(seriesNetwork (Fin 1) (Fin 1)).card_polarTrees_eq_add 0 2 (by decide), (seriesNetwork (Fin 1) (Fin 1)).spanningTrees_eq 0 2,
      twoEdgePath_tree_count, twoEdgePath_forest_count]
  refine ⟨hcount, ?_, ?_, path_fullCurrent_value _, path_fullCurrent_value _, ?_⟩
  · rw [hcount]
    decide
  · apply ((seriesNetwork (Fin 1) (Fin 1)).currentReduction_eq_one_iff_treeForestFactor_eq_one 0 2 (by decide) path_reaches_bottom_transfer).mpr
    change Nat.gcd ((seriesNetwork (Fin 1) (Fin 1)).spanningTrees 2).card ((seriesNetwork (Fin 1) (Fin 1)).rootedSpanningForests {0,2}).card = 1
    rw [twoEdgePath_tree_count, twoEdgePath_forest_count]
    decide
  · intro hn
    apply hn ({1} : Set (Fin 3)) (by
      change ((0 : Fin 3) = 1 ↔ (2 : Fin 3) = 1)
      decide)
    ext i
    rw [(seriesNetwork (Fin 1) (Fin 1)).mem_cutEdges]
    cases i with
    | inl i => fin_cases i; norm_num [seriesNetwork]
    | inr i => fin_cases i; norm_num [seriesNetwork]

#print axioms mixed_fullCurrent_values
#print axioms mixed_transfer_ground_values
#print axioms mixed_delete_loop_tree_count
#print axioms mixed_contract_poles_transfer_zero
#print axioms path_delete_bridge_tree_count
#print axioms path_fullCurrent_value
#print axioms triangle_completion_trivial_imperfection

end Theorie.Reseaux
