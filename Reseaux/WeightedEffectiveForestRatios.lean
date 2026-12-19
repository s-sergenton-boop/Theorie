import Reseaux.WeightedEffectiveDeterminants
import Reseaux.WeightedForestPositivity

/-! # Weighted effective tree and forest ratios — IX.J.2 -/

open scoped BigOperators Matrix
namespace Theorie.Reseaux
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- G2. Effective conductance as the weighted tree-to-forest ratio. -/
theorem Network.weightedEffectiveConductance_eq_tree_div_forest (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.weightedEffectiveConductance c a b hc hne hr =
      G.weightedSpanningTreeSum b c / G.weightedRootedForestSum {a, b} c := by
  have hp : 0 < G.weightedRootedForestSum {a, b} c := by
    apply (G.weightedRootedForestSum_pos_iff_reachesBoundary {a, b} c hc).mpr
    intro v
    rcases hr v with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
  have hd := G.weightedReducedDet_singleton_eq_conductance_mul c a b hc hne hr
  rw [G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum,
    G.weightedReducedLaplacian_det_eq_rootedForestSum] at hd
  apply (eq_div_iff (ne_of_gt hp)).2
  rw [mul_comm]
  exact hd.symm

/-- G3. The spanning tree denominator is positive for connected accessible poles. -/
theorem Network.weightedSpanningTreeSum_pos_of_connected_poles (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) (hab : G.Reaches a b) :
    0 < G.weightedSpanningTreeSum b c := by
  apply (G.weightedSpanningTreeSum_pos_iff_reaches b c hc).mpr
  intro v
  rcases hr v with h | h
  · exact h.trans hab
  · exact h

/-- G3. Effective resistance as the weighted forest-to-tree ratio. -/
theorem Network.weightedEffectiveResistance_eq_forest_div_tree (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    G.weightedEffectiveResistance c a b hc hne hr hab =
      G.weightedRootedForestSum {a, b} c / G.weightedSpanningTreeSum b c := by
  unfold Network.weightedEffectiveResistance
  rw [G.weightedEffectiveConductance_eq_tree_div_forest c a b hc hne hr, inv_div]

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_eq_tree_div_forest
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeSum_pos_of_connected_poles
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_eq_forest_div_tree
