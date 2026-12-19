import Reseaux.WeightedTreeEdgeEnumeration
import Reseaux.WeightedEffectiveForestRatios

/-! # Weighted edge-containing tree sums and effective resistance — IX.J.2 -/

open scoped BigOperators
namespace Theorie.Reseaux
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype V]

/-- G5. Weighted edge-containing tree sum and effective resistance. -/
theorem Network.sum_weightedSpanningTrees_containing_eq_resistance
    (G : Network V E) (c : E → ℝ) (e : E)
    (hc : ∀ f : E, 0 < c f) (hl : G.tail e ≠ G.head e)
    (hG : ∀ v : V, G.Reaches v (G.head e)) :
    (∑ T ∈ (G.spanningTrees (G.head e)).filter (fun T => e ∈ T),
      edgeSetWeight c T) =
      c e * G.weightedEffectiveResistance c (G.tail e) (G.head e) hc hl
        (fun v => Or.inr (hG v)) (hG (G.tail e)) *
        G.weightedSpanningTreeSum (G.head e) c := by
  rw [G.sum_weightedSpanningTrees_containing_eq_mul_forest c e hl,
    G.weightedEffectiveResistance_eq_forest_div_tree]
  have hp := (G.weightedSpanningTreeSum_pos_iff_reaches (G.head e) c hc).mpr hG
  field_simp [ne_of_gt hp]

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.sum_weightedSpanningTrees_containing_eq_resistance
