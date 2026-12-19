import Reseaux.WeightedCompatibility
import Reseaux.WeightedTreeEdgeResistance
import Reseaux.ForestPolynomialInvariance
import Reseaux.WeightedRegression

/-! # WeightedSeriesMixed regression certificates — IX.J.2 -/

open scoped BigOperators Matrix
namespace Theorie.Reseaux.Elementary


/-- H1. Exact weighted spanning tree sum of the two-edge series network. -/
theorem series_weightedTreeSum {R : Type*} [CommRing R] (x y : R) :
    (seriesNetwork (Fin 1) (Fin 1)).weightedSpanningTreeSum 2 (fun e : Fin 1 ⊕ Fin 1 => Sum.elim (fun _ => x) (fun _ => y) e) = x * y := by
  classical
  rw [← Network.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
  let e : Fin 2 ≃ {v : Fin 3 // v ∉ ({2} : Finset (Fin 3))} :=
    { toFun := fun i => ⟨if i = 0 then 0 else 1, by fin_cases i <;> decide⟩
      invFun := fun v => if v.val = 0 then 0 else 1
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        intro v
        apply Subtype.ext
        rcases v with ⟨v, hv⟩
        fin_cases v
        · rfl
        · rfl
        · exact (hv (by decide)).elim }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  norm_num [e, Network.weightedReducedLaplacian,
    Network.weightedLaplacian_apply, Network.incidence,
    seriesNetwork, Fintype.sum_sum_type, (show (2 : Fin 3) ≠ 0 from by decide), (show (2 : Fin 3) ≠ 1 from by decide)]
  ring

/-- H1. Exact weighted two-root forest sum. -/
theorem series_weightedForestSum {R : Type*} [CommRing R] (x y : R) :
    (seriesNetwork (Fin 1) (Fin 1)).weightedRootedForestSum {0, 2} (fun e : Fin 1 ⊕ Fin 1 => Sum.elim (fun _ => x) (fun _ => y) e) = x + y := by
  classical
  rw [← Network.weightedReducedLaplacian_det_eq_rootedForestSum]
  let e : Fin 1 ≃ {v : Fin 3 // v ∉ ({0, 2} : Finset (Fin 3))} :=
    { toFun := fun _ => ⟨1, by decide⟩
      invFun := fun _ => 0
      left_inv := by intro i; exact Subsingleton.elim _ _
      right_inv := by
        intro v
        apply Subtype.ext
        rcases v with ⟨v, hv⟩
        fin_cases v
        · exact (hv (by decide)).elim
        · rfl
        · exact (hv (by decide)).elim }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_unique]
  norm_num [e, Network.weightedReducedLaplacian,
    Network.weightedLaplacian_apply, Network.incidence,
    seriesNetwork, Fintype.sum_sum_type, (show (2 : Fin 3) ≠ 0 from by decide), (show (2 : Fin 3) ≠ 1 from by decide)]

theorem series_symbolic_positive (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∀ e : Fin 1 ⊕ Fin 1, 0 < (fun e : Fin 1 ⊕ Fin 1 => Sum.elim (fun _ => x) (fun _ => y) e) e := by
  intro e
  cases e
  · exact hx
  · exact hy

/-- H1. Symbolic series conductance. -/
theorem series_symbolic_conductance (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (seriesNetwork (Fin 1) (Fin 1)).weightedEffectiveConductance (fun e : Fin 1 ⊕ Fin 1 => Sum.elim (fun _ => x) (fun _ => y) e) 0 2
      (series_symbolic_positive x y hx hy) (by decide)
      (series_access (Or.inl ⟨0⟩)) = x * y / (x + y) := by
  rw [Network.weightedEffectiveConductance_eq_tree_div_forest,
    series_weightedTreeSum, series_weightedForestSum]

/-- H1. Symbolic series resistance. -/
theorem series_symbolic_resistance (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (seriesNetwork (Fin 1) (Fin 1)).weightedEffectiveResistance (fun e : Fin 1 ⊕ Fin 1 => Sum.elim (fun _ => x) (fun _ => y) e) 0 2
      (series_symbolic_positive x y hx hy) (by decide)
      (series_access (Or.inl ⟨0⟩)) (series_reaches ⟨0⟩ ⟨0⟩) =
      (x + y) / (x * y) := by
  rw [Network.weightedEffectiveResistance_eq_forest_div_tree,
    series_weightedTreeSum, series_weightedForestSum]

/-- H1. Exact numerical specialization of the symbolic ratios. -/
theorem series_symbolic_regression :
    (seriesNetwork (Fin 1) (Fin 1)).weightedEffectiveConductance
      (fun e => Sum.elim (fun _ => (2 : ℝ)) (fun _ => 3) e) 0 2
      (series_symbolic_positive 2 3 (by norm_num) (by norm_num))
      (by decide) (series_access (Or.inl ⟨0⟩)) = 6 / 5 ∧
    (seriesNetwork (Fin 1) (Fin 1)).weightedEffectiveResistance
      (fun e => Sum.elim (fun _ => (2 : ℝ)) (fun _ => 3) e) 0 2
      (series_symbolic_positive 2 3 (by norm_num) (by norm_num))
      (by decide) (series_access (Or.inl ⟨0⟩))
      (series_reaches ⟨0⟩ ⟨0⟩) = 5 / 6 := by
  rw [series_symbolic_conductance, series_symbolic_resistance]
  all_goals norm_num

/-- H2. Opposite parallel edges contribute independently; the loop does not. -/
theorem mixed_treePolynomial :
    mixedNetwork.spanningTreePolynomial false =
      MvPolynomial.X 0 + MvPolynomial.X 1 := by
  classical
  rw [Network.spanningTreePolynomial_eq_det]
  let e : Fin 1 ≃ {v : Bool // v ∉ ({false} : Finset Bool)} :=
    { toFun := fun _ => ⟨true, by decide⟩
      invFun := fun _ => 0
      left_inv := by intro i; exact Subsingleton.elim _ _
      right_inv := by
        intro v
        apply Subtype.ext
        rcases v with ⟨v, hv⟩
        cases v
        · exact (hv (by decide)).elim
        · rfl }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_unique]
  norm_num [e, Network.weightedReducedLaplacian,
    Network.weightedLaplacian_apply, Network.incidence,
    mixedNetwork, Fin.sum_univ_succ, (show (2 : Fin 3) ≠ 1 from by decide)]

/-- H2. With both vertices rooted, the empty forest has weight one. -/
theorem mixed_forestPolynomial :
    mixedNetwork.rootedForestPolynomial {true, false} = 1 := by
  classical
  rw [Network.rootedForestPolynomial_eq_det]
  let : IsEmpty {v : Bool // v ∉ ({true, false} : Finset Bool)} :=
    ⟨fun v => by
      rcases v with ⟨v, hv⟩
      cases v <;> exact hv (by decide)⟩
  exact Matrix.det_isEmpty

/-- H2. Explicit independence of the loop variable. -/
theorem mixed_treePolynomial_loop :
    MvPolynomial.degreeOf 2 (mixedNetwork.spanningTreePolynomial false) = 0 := by
  apply Network.spanningTreePolynomial_degreeOf_loop
  decide

#print axioms Theorie.Reseaux.Elementary.series_weightedTreeSum
#print axioms Theorie.Reseaux.Elementary.series_weightedForestSum
#print axioms Theorie.Reseaux.Elementary.series_symbolic_positive
#print axioms Theorie.Reseaux.Elementary.series_symbolic_conductance
#print axioms Theorie.Reseaux.Elementary.series_symbolic_resistance
#print axioms Theorie.Reseaux.Elementary.series_symbolic_regression
#print axioms Theorie.Reseaux.Elementary.mixed_treePolynomial
#print axioms Theorie.Reseaux.Elementary.mixed_forestPolynomial
#print axioms Theorie.Reseaux.Elementary.mixed_treePolynomial_loop

end Theorie.Reseaux.Elementary

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/- G4. Unit conductances recover the historical combinatorial conductance ratio. -/
example (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.effectiveConductance a b hne hr =
      ((G.spanningTrees b).card : ℝ) / ((G.rootedSpanningForests {a, b}).card : ℝ) := by
  rw [← G.weightedEffectiveConductance_one a b hne hr,
    G.weightedEffectiveConductance_eq_tree_div_forest,
    G.weightedSpanningTreeSum_one, G.weightedRootedForestSum_one]

/- G4. Unit conductances recover the historical combinatorial resistance ratio. -/
example (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    G.effectiveResistance a b hne hr hab =
      ((G.rootedSpanningForests {a, b}).card : ℝ) / ((G.spanningTrees b).card : ℝ) := by
  rw [← G.weightedEffectiveResistance_one a b hne hr hab,
    G.weightedEffectiveResistance_eq_forest_div_tree,
    G.weightedRootedForestSum_one, G.weightedSpanningTreeSum_one]

#print axioms Theorie.Reseaux.Network.effectiveConductance_eq_tree_forest_ratio
#print axioms Theorie.Reseaux.Network.effectiveResistance_eq_forest_tree_ratio

end Theorie.Reseaux
