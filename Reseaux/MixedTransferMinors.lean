import Reseaux.TransferMinorSpecializations
import Fondations.MixedPrincipalMinors

/-! # Mixed inclusion and exclusion prescriptions for the transfer-current theorem -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

section InclusionExclusion

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- K1-K2. A product of exclusion indicators detects disjointness. -/
theorem transfer_prod_exclusion_indicator (D T : Finset E) :
    (∏ e ∈ D, (1 - if e ∈ T then (1 : R) else 0)) =
      if Disjoint D T then 1 else 0 := by
  classical
  by_cases h : Disjoint D T
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro e he
    have hn : e ∉ T := fun ht => Finset.disjoint_left.mp h he ht
    simp [hn]
  · rw [ite_eq_right h]
    have hex : ∃ e ∈ D, e ∈ T := by
      by_contra hn
      apply h
      apply Finset.disjoint_left.mpr
      intro e he ht
      exact hn ⟨e, he, ht⟩
    obtain ⟨e, he, ht⟩ := hex
    apply Finset.prod_eq_zero he
    simp [ht]

/-- K1-K2. A product of membership indicators detects containment. -/
theorem transfer_prod_containment_indicator (S T : Finset E) :
    (∏ e ∈ S, (if e ∈ T then (1 : R) else 0)) =
      if S ⊆ T then 1 else 0 := by
  classical
  by_cases h : S ⊆ T
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro e he
    simp [h he]
  · rw [ite_eq_right h]
    have hex : ∃ e ∈ S, e ∉ T := by
      by_contra hn
      apply h
      intro e he
      by_contra ht
      exact hn ⟨e, he, ht⟩
    obtain ⟨e, he, ht⟩ := hex
    apply Finset.prod_eq_zero he
    simp [ht]

/-- K1-K2. Inclusion-exclusion for a finite forbidden family. -/
theorem transfer_sum_exclusion_indicator (D T : Finset E) :
    (∑ S ∈ D.powerset, (-1 : R) ^ S.card * (if S ⊆ T then 1 else 0)) =
      if Disjoint D T then 1 else 0 := by
  classical
  rw [← transfer_prod_exclusion_indicator (R := R) D T]
  simp only [sub_eq_add_neg]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S _
  rw [← transfer_prod_containment_indicator (R := R) S T]
  simp only [← neg_one_mul (if _ then (1 : R) else 0), Finset.prod_mul_distrib,
    Finset.prod_const]

end InclusionExclusion

section MixedTreeSum

variable {V E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

/-- K2. Weight sum of trees containing A and avoiding D. -/
noncomputable def Network.weightedSpanningTreeMixedSum
    (G : Network V E) (g : V) (c : E → R) (A D : Finset E) : R := by
  classical
  exact ∑ T ∈ (G.spanningTrees g).filter (fun T => A ⊆ T ∧ Disjoint D T),
    edgeSetWeight c T

/-- K2. With no forbidden edges, the mixed sum is the containing sum. -/
theorem Network.weightedSpanningTreeMixedSum_empty_forbidden
    (G : Network V E) (g : V) (c : E → R) (A : Finset E) :
    G.weightedSpanningTreeMixedSum g c A ∅ =
      G.weightedSpanningTreeContainingSum g c A := by
  classical
  simp [Network.weightedSpanningTreeMixedSum, Network.weightedSpanningTreeContainingSum]

/-- K1-K2. The empty mixed prescription recovers the total tree weight. -/
theorem Network.weightedSpanningTreeMixedSum_empty
    (G : Network V E) (g : V) (c : E → R) :
    G.weightedSpanningTreeMixedSum g c ∅ ∅ = G.weightedSpanningTreeSum g c := by
  rw [G.weightedSpanningTreeMixedSum_empty_forbidden,
    G.weightedSpanningTreeContainingSum_empty]

end MixedTreeSum

section MixedIndicator

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- K2. Inclusion-exclusion with a prescribed family of retained edges. -/
theorem transfer_sum_mixed_indicator (A D T : Finset E) :
    (∑ S ∈ D.powerset, (-1 : R) ^ S.card *
      (if A ∪ S ⊆ T then 1 else 0)) =
      if A ⊆ T ∧ Disjoint D T then 1 else 0 := by
  classical
  by_cases hA : A ⊆ T
  · have he (S : Finset E) : A ∪ S ⊆ T ↔ S ⊆ T := by
      constructor
      · intro h
        exact Finset.subset_union_right.trans h
      · intro h
        exact Finset.union_subset hA h
    simp only [he, hA, true_and]
    exact transfer_sum_exclusion_indicator D T
  · have he (S : Finset E) : ¬ A ∪ S ⊆ T := by
      intro h
      exact hA (Finset.subset_union_left.trans h)
    simp [he, hA]

end MixedIndicator

section WeightedInclusionExclusion

variable {V E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

/-- K1-K2. Weighted inclusion-exclusion for prescribed and forbidden edges. -/
theorem Network.weightedSpanningTreeMixedSum_eq_inclusionExclusion
    (G : Network V E) (g : V) (c : E → R) (A D : Finset E) :
    G.weightedSpanningTreeMixedSum g c A D =
      ∑ S ∈ D.powerset, (-1 : R) ^ S.card *
        G.weightedSpanningTreeContainingSum g c (A ∪ S) := by
  classical
  unfold Network.weightedSpanningTreeMixedSum Network.weightedSpanningTreeContainingSum
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  have he (S : Finset E) :
      (-1 : R) ^ S.card * (if A ∪ S ⊆ T then edgeSetWeight c T else 0) =
        ((-1 : R) ^ S.card * (if A ∪ S ⊆ T then 1 else 0)) * edgeSetWeight c T := by
    by_cases h : A ∪ S ⊆ T <;> simp [h]
  simp_rw [he]
  rw [← Finset.sum_mul, transfer_sum_mixed_indicator]
  by_cases h : A ⊆ T ∧ Disjoint D T <;> simp [h]

end WeightedInclusionExclusion

section NormalizedInclusionExclusion

variable {V E R : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [Field R]

/-- K1-K2. Normalized mixed tree weights are alternating sums of transfer minors. -/
theorem Network.weightedSpanningTreeMixedSum_div_eq_sum_transferMinor
    (G : Network V E) (g : V) (c : E → R) (A D : Finset E)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeMixedSum g c A D / G.weightedSpanningTreeSum g c =
      ∑ S ∈ D.powerset, (-1 : R) ^ S.card *
        transferPrincipalMinor (G.currentTransferMatrix c g) (A ∪ S) := by
  classical
  rw [G.weightedSpanningTreeMixedSum_eq_inclusionExclusion, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_div_assoc, G.weightedSpanningTreeContainingSum_div_eq_transferMinor g c (A ∪ S) h]

end NormalizedInclusionExclusion

section MixedTransferDeterminant

variable {V E R : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [Field R]

/-- K2. Burton-Pemantle formula for disjoint prescribed and forbidden families. -/
theorem Network.weightedSpanningTreeMixedSum_div_eq_mixedDet
    (G : Network V E) (g : V) (c : E → R) (A D : Finset E)
    (hAD : Disjoint A D)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeMixedSum g c A D / G.weightedSpanningTreeSum g c =
      (-1 : R) ^ D.card *
        ((G.currentTransferMatrix c g).submatrix
          (Subtype.val : ↥(A ∪ D) → E) Subtype.val -
          Matrix.diagonal (fun e : ↥(A ∪ D) => if e.val ∈ D then (1 : R) else 0)).det := by
  rw [G.weightedSpanningTreeMixedSum_div_eq_sum_transferMinor g c A D h]
  exact (transfer_mixedDet_eq_sum_minors (G.currentTransferMatrix c g) A D hAD).symm


end MixedTransferDeterminant

section AlgebraicExclusion

variable {V E R : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [Field R]

/-- K1. Burton-Pemantle formula for a family of excluded edges. -/
theorem Network.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet
    (G : Network V E) (g : V) (c : E → R) (D : Finset E)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeMixedSum g c ∅ D / G.weightedSpanningTreeSum g c =
      (1 - (G.currentTransferMatrix c g).submatrix
        (Subtype.val : ↥D → E) Subtype.val).det := by
  rw [G.weightedSpanningTreeMixedSum_div_eq_sum_transferMinor g c ∅ D h,
    transfer_exclusionDet_eq_sum_minors]
  simp only [Finset.empty_union]

end AlgebraicExclusion

section PositiveExclusion

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- K1. Exclusion formula for connected networks with positive conductances. -/
theorem Network.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet_of_pos
    (G : Network V E) (g : V) (c : E → ℝ) (D : Finset E)
    (hc : ∀ e, 0 < c e) (hg : ∀ v, G.Reaches v g) :
    G.weightedSpanningTreeMixedSum g c ∅ D / G.weightedSpanningTreeSum g c =
      (1 - (G.currentTransferMatrix c g).submatrix
        (Subtype.val : ↥D → E) Subtype.val).det := by
  exact G.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet g c D
    (G.transferGroundedDet_isUnit c g hc hg)

end PositiveExclusion

#print axioms Theorie.Reseaux.transfer_prod_exclusion_indicator
#print axioms Theorie.Reseaux.transfer_prod_containment_indicator
#print axioms Theorie.Reseaux.transfer_sum_exclusion_indicator
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeMixedSum
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_empty_forbidden
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_empty
#print axioms Theorie.Reseaux.transfer_sum_mixed_indicator
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_eq_inclusionExclusion
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_div_eq_sum_transferMinor
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_div_eq_mixedDet
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeMixedSum_empty_div_eq_exclusionDet_of_pos

end Theorie.Reseaux
