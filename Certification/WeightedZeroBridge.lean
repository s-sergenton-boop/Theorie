import Certification.WeightedSeriesMixed
import Reseaux.WeightedForestPositivity

/-! # Zero-weight bridge certificates — IX.J.2 -/

open scoped BigOperators

namespace Theorie.Reseaux

namespace Elementary

/-- H5. A zero-weight series bridge annihilates the tree sum but not the two-root forest sum. -/
theorem series_zeroBridge_sums :
    (seriesNetwork (Fin 1) (Fin 1)).weightedSpanningTreeSum 2
      (fun e => Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) e) = 0 ∧
    (seriesNetwork (Fin 1) (Fin 1)).weightedRootedForestSum {0, 2}
      (fun e => Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) e) = 1 := by
  rw [series_weightedTreeSum, series_weightedForestSum]
  norm_num

/-- H5. The positive support loses connectivity when a series bridge has zero weight. -/
theorem series_zeroBridge_support_not_connected :
    ¬ ∀ v, ((seriesNetwork (Fin 1) (Fin 1)).restrictEdges
      (positiveEdgeSupport (fun e => Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) e))).Reaches v 2 := by
  have hc : ∀ e : Fin 1 ⊕ Fin 1,
      0 ≤ Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) e := by
    intro e
    cases e <;> norm_num
  intro h
  have hp := (Network.weightedSpanningTreeSum_pos_iff_positiveSupport
    (seriesNetwork (Fin 1) (Fin 1)) 2 _ hc).mpr h
  rw [series_zeroBridge_sums.1] at hp
  exact (lt_irrefl 0) hp

end Elementary

#print axioms Theorie.Reseaux.Elementary.series_zeroBridge_sums
#print axioms Theorie.Reseaux.Elementary.series_zeroBridge_support_not_connected

end Theorie.Reseaux
