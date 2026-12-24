import Fondations.FinsetRestrictions
import Fondations.DiagonalDeterminant

/-! # Signed principal-minor identities for mixed and exclusion prescriptions -/

open scoped BigOperators Matrix

namespace Theorie

section ComplementaryMinors

variable {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

/-- K1-K2. A complementary principal determinant is the corresponding principal minor. -/
theorem transfer_complementary_det_eq_minor (M : Matrix E E R) (S : Finset E) :
    (M.submatrix (Subtype.val : {e : E // e ∉ S} → E)
      (Subtype.val : {e : E // e ∉ S} → E)).det =
      transferPrincipalMinor M (Finset.univ \ S) := by
  classical
  let q : {e : E // e ∉ S} ≃ ↥(Finset.univ \ S) :=
    { toFun := fun e => ⟨e.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.property⟩⟩
      invFun := fun e => ⟨e.val, (Finset.mem_sdiff.mp e.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold transferPrincipalMinor
  exact Matrix.det_submatrix_equiv_self q (M.submatrix (Subtype.val : ↥(Finset.univ \ S) → E) (Subtype.val : ↥(Finset.univ \ S) → E))

omit [Fintype E] in
/-- K1-K2. Products of negative diagonal indicators vanish outside the forbidden family. -/
theorem transfer_prod_negative_indicator (D S : Finset E) :
    (∏ e ∈ S, (if e ∈ D then (-1 : R) else 0)) =
      if S ⊆ D then (-1 : R) ^ S.card else 0 := by
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const]
  rfl

/-- K1-K2. Restricted negative diagonal perturbation expands over the forbidden powerset. -/
theorem det_sub_diagonal_indicator_eq_sum_complementaryMinors
    (M : Matrix E E R) (D : Finset E) :
    (M - Matrix.diagonal (fun e => if e ∈ D then (1 : R) else 0)).det =
      ∑ S ∈ D.powerset, (-1 : R) ^ S.card *
        transferPrincipalMinor M (Finset.univ \ S) := by
  classical
  have hd : -(Matrix.diagonal (fun e : E => if e ∈ D then (1 : R) else 0)) =
      Matrix.diagonal (fun e : E => if e ∈ D then (-1 : R) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ D <;> simp [hi]
    · simp [hij]
  rw [sub_eq_add_neg, hd, det_add_diagonal_eq_sum_principalMinors]
  simp_rw [transfer_complementary_det_eq_minor, transfer_prod_negative_indicator]
  have hp : (Finset.univ : Finset (Finset E)).filter (fun S => S ⊆ D) = D.powerset := by
    ext S
    simp
  rw [← hp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : S ⊆ D <;> simp [hs, mul_comm]


end ComplementaryMinors

section Complementation

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- K2. Relative complementation preserves a sum over a powerset. -/
theorem transfer_sum_powerset_complement (D : Finset E)
    (f : Finset E → R) :
    (∑ S ∈ D.powerset, f (D \ S)) = ∑ S ∈ D.powerset, f S := by
  classical
  apply Finset.sum_bij (fun S _ => D \ S)
  · intro S _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro S hS T hT he
    have hs := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    have ht := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)
    rw [← hs, ← ht, he]
  · intro S hS
    exact ⟨D \ S, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)⟩
  · intro S _
    rfl

/-- K2. The two complementary sign factors reduce to the retained sign. -/
theorem transfer_complement_sign (D S : Finset E) (hS : S ⊆ D) :
    (-1 : R) ^ D.card * (-1 : R) ^ (D \ S).card = (-1 : R) ^ S.card := by
  have hc := Finset.card_sdiff_add_card_eq_card hS
  have hpow : (-1 : R) ^ (D \ S).card * (-1 : R) ^ (D \ S).card = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = (-1 : R) ^ ((D \ S).card + S.card) * (-1 : R) ^ (D \ S).card := by rw [hc]
    _ = ((-1 : R) ^ (D \ S).card * (-1 : R) ^ (D \ S).card) * (-1 : R) ^ S.card := by
      rw [pow_add]
      ring
    _ = _ := by rw [hpow, one_mul]

end Complementation

section SignedDeterminant

variable {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

/-- K2. Signed diagonal perturbation in retained-subset form. -/
theorem signed_det_sub_diagonal_indicator_eq_sum_minors
    (M : Matrix E E R) (D : Finset E) :
    (-1 : R) ^ D.card *
      (M - Matrix.diagonal (fun e => if e ∈ D then (1 : R) else 0)).det =
      ∑ S ∈ D.powerset, (-1 : R) ^ S.card *
        transferPrincipalMinor M ((Finset.univ \ D) ∪ S) := by
  classical
  rw [det_sub_diagonal_indicator_eq_sum_complementaryMinors, Finset.mul_sum]
  rw [← transfer_sum_powerset_complement D
    (fun S => (-1 : R) ^ D.card * ((-1 : R) ^ S.card *
      transferPrincipalMinor M (Finset.univ \ S)))]
  apply Finset.sum_congr rfl
  intro S hS
  have hs := Finset.mem_powerset.mp hS
  have he : (Finset.univ : Finset E) \ (D \ S) = (Finset.univ \ D) ∪ S := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      by_cases hd : e ∈ D
      · exact Or.inr (by by_contra hn; exact h ⟨hd, hn⟩)
      · exact Or.inl hd
    · rintro (hd | ht) h
      · exact hd h.1
      · exact h.2 ht
  rw [← mul_assoc, transfer_complement_sign D S hs, he]

end SignedDeterminant

section MixedDeterminant

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- K2. The signed mixed determinant equals the alternating sum of principal minors. -/
theorem transfer_mixedDet_eq_sum_minors (M : Matrix E E R)
    (A D : Finset E) (hAD : Disjoint A D) :
    (-1 : R) ^ D.card *
      (M.submatrix (Subtype.val : ↥(A ∪ D) → E) Subtype.val -
        Matrix.diagonal (fun e : ↥(A ∪ D) => if e.val ∈ D then (1 : R) else 0)).det =
      ∑ S ∈ D.powerset, (-1 : R) ^ S.card * transferPrincipalMinor M (A ∪ S) := by
  classical
  let U := A ∪ D
  let DU := (D.subtype (fun e => e ∈ U))
  have hD : D ⊆ U := Finset.subset_union_right
  have hA : A ⊆ U := Finset.subset_union_left
  have hc : DU.card = D.card := transferRestrictedSet_card U D hD
  have hd : (Matrix.diagonal (fun e : ↥U => if e.val ∈ D then (1 : R) else 0)) =
      Matrix.diagonal (fun e : ↥U => if e ∈ DU then (1 : R) else 0) := by
    congr 1
    funext e
    simp only [show e ∈ DU ↔ e.val ∈ D from Finset.mem_subtype]
  change (-1 : R) ^ D.card *
    (M.submatrix (Subtype.val : ↥U → E) Subtype.val -
      Matrix.diagonal (fun e : ↥U => if e.val ∈ D then (1 : R) else 0)).det = _
  rw [hd, ← hc, signed_det_sub_diagonal_indicator_eq_sum_minors]
  rw [show Finset.univ \ DU = (A.subtype (fun e => e ∈ U)) from
    transferRestrictedSet_complement_union A D hAD]
  rw [← transfer_sum_restricted_powerset U D hD
    (fun S => (-1 : R) ^ S.card * transferPrincipalMinor M (A ∪ S))]
  apply Finset.sum_congr rfl
  intro S _
  rw [transferPrincipalMinor_submatrix_map, Finset.map_union,
    Finset.subtype_map_of_mem (p := fun e => e ∈ U) (fun e he => hA he), Finset.card_map]

end MixedDeterminant

section ExclusionDeterminant

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- K1. The exclusion determinant is the alternating sum of principal minors. -/
theorem transfer_exclusionDet_eq_sum_minors (M : Matrix E E R)
    (D : Finset E) :
    (1 - M.submatrix (Subtype.val : ↥D → E) Subtype.val).det =
      ∑ S ∈ D.powerset, (-1 : R) ^ S.card * transferPrincipalMinor M S := by
  classical
  let N : Matrix ↥D ↥D R := M.submatrix (Subtype.val : ↥D → E) (Subtype.val : ↥D → E)
  have h := signed_det_sub_diagonal_indicator_eq_sum_minors N (Finset.univ : Finset ↥D)
  simp only [Finset.mem_univ, ite_true, Finset.sdiff_self, Finset.empty_union] at h
  have hd : Matrix.diagonal (fun _ : ↥D => (1 : R)) = 1 := by simp
  rw [hd] at h
  have hu : (D.subtype (fun e => e ∈ D)) = Finset.univ := by
    ext e
    simp
  change (1 - N).det = _
  rw [show 1 - N = -(N - 1) by abel, Matrix.det_neg]
  rw [← Finset.card_univ, h]
  rw [← transfer_sum_restricted_powerset D D (Finset.Subset.rfl)
    (fun S => (-1 : R) ^ S.card * transferPrincipalMinor M S), hu]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.card_map]
  congr 1
  exact transferPrincipalMinor_submatrix_map M D S

end ExclusionDeterminant

#print axioms Theorie.transfer_complementary_det_eq_minor
#print axioms Theorie.transfer_prod_negative_indicator
#print axioms Theorie.det_sub_diagonal_indicator_eq_sum_complementaryMinors
#print axioms Theorie.transfer_sum_powerset_complement
#print axioms Theorie.transfer_complement_sign
#print axioms Theorie.signed_det_sub_diagonal_indicator_eq_sum_minors
#print axioms Theorie.transfer_mixedDet_eq_sum_minors
#print axioms Theorie.transfer_exclusionDet_eq_sum_minors

end Theorie
