import Reseaux.ForestEnumeration

/-! # Bounds for reduced Laplacian determinants

Rooted spanning forests are among the subsets of edges of the prescribed
cardinality. No connectivity or planarity assumption is needed for the bounds.
-/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

/-- The binomial coefficient counts a subfamily of the powerset. -/
theorem choose_le_two_pow (m k : ℕ) : m.choose k ≤ 2 ^ m := by
  classical
  let U : Finset (Fin m) := Finset.univ
  have hsub : U.powersetCard k ⊆ U.powerset := by
    intro S hS
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
  have h := Finset.card_le_card hsub
  simpa only [Finset.card_powersetCard, Finset.card_powerset, U,
    Finset.card_univ, Fintype.card_fin] using h

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Every rooted spanning forest has exactly as many edges as interior vertices. -/
theorem Network.rootedSpanningForests_subset_powersetCard (G : Network V E)
    (B : Finset V) :
    G.rootedSpanningForests B ⊆
      (Finset.univ : Finset E).powersetCard (Fintype.card {v : V // v ∉ B}) := by
  classical
  intro S hS
  have h := ((G.restrictEdges S).isRootedForest_iff_reachesBoundary_card B).mp
    ((G.mem_rootedSpanningForests B S).mp hS)
  apply Finset.mem_powersetCard.mpr
  refine ⟨Finset.subset_univ S, ?_⟩
  simpa only [Fintype.card_coe] using h.2

/-- The binomial bound for the number of rooted spanning forests. -/
theorem Network.card_rootedSpanningForests_le_choose (G : Network V E)
    (B : Finset V) :
    (G.rootedSpanningForests B).card ≤
      (Fintype.card E).choose (Fintype.card {v : V // v ∉ B}) := by
  have h := Finset.card_le_card (G.rootedSpanningForests_subset_powersetCard B)
  simpa only [Finset.card_powersetCard, Finset.card_univ] using h

/-- The exponential bound for the number of rooted spanning forests. -/
theorem Network.card_rootedSpanningForests_le_two_pow (G : Network V E)
    (B : Finset V) : (G.rootedSpanningForests B).card ≤ 2 ^ Fintype.card E :=
  (G.card_rootedSpanningForests_le_choose B).trans (choose_le_two_pow _ _)

/-- A reduced integral Laplacian has nonnegative determinant. -/
theorem Network.reducedLaplacian_int_det_nonneg (G : Network V E)
    (B : Finset V) : 0 ≤ (G.reducedLaplacian B ℤ).det := by
  rw [G.reducedLaplacian_det_eq_card_rootedSpanningForests B]
  positivity

/-- Positivity is equivalent to accessibility of the boundary. -/
theorem Network.reducedLaplacian_int_det_pos_iff (G : Network V E)
    (B : Finset V) : 0 < (G.reducedLaplacian B ℤ).det ↔ G.ReachesBoundary B := by
  rw [← G.reducedLaplacian_int_det_ne_zero_iff B]
  have h := G.reducedLaplacian_int_det_nonneg B
  omega

/-- The natural absolute value of the determinant is the forest count. -/
theorem Network.reducedLaplacian_int_det_natAbs_eq_card_rootedSpanningForests
    (G : Network V E) (B : Finset V) :
    (G.reducedLaplacian B ℤ).det.natAbs = (G.rootedSpanningForests B).card := by
  simp [G.reducedLaplacian_det_eq_card_rootedSpanningForests B]

/-- Binomial bound in the natural absolute value formulation. -/
theorem Network.reducedLaplacian_int_det_natAbs_le_choose (G : Network V E)
    (B : Finset V) : (G.reducedLaplacian B ℤ).det.natAbs ≤
      (Fintype.card E).choose (Fintype.card {v : V // v ∉ B}) := by
  rw [G.reducedLaplacian_int_det_natAbs_eq_card_rootedSpanningForests B]
  exact G.card_rootedSpanningForests_le_choose B

/-- Exponential bound in the natural absolute value formulation. -/
theorem Network.reducedLaplacian_int_det_natAbs_le_two_pow (G : Network V E)
    (B : Finset V) : (G.reducedLaplacian B ℤ).det.natAbs ≤ 2 ^ Fintype.card E :=
  (G.reducedLaplacian_int_det_natAbs_le_choose B).trans (choose_le_two_pow _ _)

/-- Binomial bound in the integer formulation. -/
theorem Network.reducedLaplacian_int_det_le_choose (G : Network V E)
    (B : Finset V) : (G.reducedLaplacian B ℤ).det ≤
      ((Fintype.card E).choose (Fintype.card {v : V // v ∉ B}) : ℤ) := by
  rw [G.reducedLaplacian_det_eq_card_rootedSpanningForests B]
  exact_mod_cast G.card_rootedSpanningForests_le_choose B

/-- Exponential bound in the integer formulation. -/
theorem Network.reducedLaplacian_int_det_le_two_pow (G : Network V E)
    (B : Finset V) : (G.reducedLaplacian B ℤ).det ≤ ((2 ^ Fintype.card E : ℕ) : ℤ) := by
  rw [G.reducedLaplacian_det_eq_card_rootedSpanningForests B]
  exact_mod_cast G.card_rootedSpanningForests_le_two_pow B

#print axioms choose_le_two_pow
#print axioms Network.rootedSpanningForests_subset_powersetCard
#print axioms Network.card_rootedSpanningForests_le_choose
#print axioms Network.card_rootedSpanningForests_le_two_pow
#print axioms Network.reducedLaplacian_int_det_nonneg
#print axioms Network.reducedLaplacian_int_det_pos_iff
#print axioms Network.reducedLaplacian_int_det_natAbs_eq_card_rootedSpanningForests
#print axioms Network.reducedLaplacian_int_det_natAbs_le_choose
#print axioms Network.reducedLaplacian_int_det_natAbs_le_two_pow
#print axioms Network.reducedLaplacian_int_det_le_choose
#print axioms Network.reducedLaplacian_int_det_le_two_pow

end Theorie.Reseaux
