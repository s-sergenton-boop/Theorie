import Fondations.PrincipalMinors

/-! # Finite subtype restrictions and transport of principal minors -/

open scoped BigOperators Matrix

namespace Theorie

section IndexTransport

variable {E : Type*} [DecidableEq E]


/-- K2. Restriction preserves the cardinality of a contained family. -/
theorem transferRestrictedSet_card (U A : Finset E) (hA : A ⊆ U) :
    ((A.subtype (fun e => e ∈ U))).card = A.card := by
  calc
    ((A.subtype (fun e => e ∈ U))).card =
        (((A.subtype (fun e => e ∈ U))).map (Function.Embedding.subtype _)).card := by rw [Finset.card_map]
    _ = A.card := by rw [Finset.subtype_map_of_mem (p := fun e => e ∈ U) (fun e he => hA he)]

/-- K2. Every subtype family is recovered from its image. -/
theorem transferRestrictedSet_map_inverse (U : Finset E) (S : Finset ↥U) :
    (S.map (Function.Embedding.subtype _)).subtype (fun e => e ∈ U) = S := by
  classical
  ext e
  rw [Finset.mem_subtype]
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp h
    have heq : i = e := Subtype.ext he
    simpa only [heq] using hi
  · intro h
    exact Finset.mem_map.mpr ⟨e, h, rfl⟩

/-- K2. The complement of the forbidden family is the prescribed family. -/
theorem transferRestrictedSet_complement_union (A D : Finset E)
    (hAD : Disjoint A D) :
    Finset.univ \ (D.subtype (fun e => e ∈ A ∪ D)) =
      (A.subtype (fun e => e ∈ A ∪ D)) := by
  classical
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_subtype]
  constructor
  · intro h
    exact (Finset.mem_union.mp e.property).resolve_right h
  · intro h hd
    exact Finset.disjoint_left.mp hAD h hd

end IndexTransport

section MinorTransport

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- K2. A principal minor of a restricted matrix equals the original minor on its image. -/
theorem transferPrincipalMinor_submatrix_map (M : Matrix E E R)
    (U : Finset E) (S : Finset ↥U) :
    transferPrincipalMinor (M.submatrix (Subtype.val : ↥U → E) Subtype.val) S =
      transferPrincipalMinor M (S.map (Function.Embedding.subtype _)) := by
  classical
  let q : ↥S ≃ ↥(S.map (Function.Embedding.subtype _)) :=
    Finset.equivMap _ S
  apply transferPrincipalMinor_reindex M
    (M.submatrix (Subtype.val : ↥U → E) Subtype.val)
    (S.map (Function.Embedding.subtype _)) S q
  intro i j
  rfl

end MinorTransport

section RestrictedPowerset

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- K2. The image of a restricted subfamily is contained in the original family. -/
theorem transferRestrictedSet_image_subset (U D : Finset E)
    (S : Finset ↥U) (hS : S ⊆ (D.subtype (fun e => e ∈ U))) :
    S.map (Function.Embedding.subtype _) ⊆ D := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
  exact Finset.mem_subtype.mp (hS hi)


/-- K2. Powerset sums are preserved by transport from a finite subtype. -/
theorem transfer_sum_restricted_powerset (U D : Finset E)
    (hD : D ⊆ U) (f : Finset E → R) :
    (∑ S ∈ ((D.subtype (fun e => e ∈ U))).powerset,
      f (S.map (Function.Embedding.subtype _))) =
      ∑ S ∈ D.powerset, f S := by
  classical
  apply Finset.sum_bij (fun S _ => S.map (Function.Embedding.subtype _))
  · intro S hS
    exact Finset.mem_powerset.mpr
      (transferRestrictedSet_image_subset U D S (Finset.mem_powerset.mp hS))
  · intro S hS T hT he
    calc
      S = (S.map (Function.Embedding.subtype _)).subtype (fun e => e ∈ U) :=
        (transferRestrictedSet_map_inverse U S).symm
      _ = (T.map (Function.Embedding.subtype _)).subtype (fun e => e ∈ U) := by rw [he]
      _ = T := transferRestrictedSet_map_inverse U T
  · intro S hS
    have hs := Finset.mem_powerset.mp hS
    exact ⟨(S.subtype (fun e => e ∈ U)),
      Finset.mem_powerset.mpr (Finset.subtype_mono (p := fun e => e ∈ U) hs),
      Finset.subtype_map_of_mem (p := fun e => e ∈ U) (fun e he => hD (hs he))⟩
  · intro S _
    rfl


end RestrictedPowerset

#print axioms Theorie.transferRestrictedSet_card
#print axioms Theorie.transferRestrictedSet_map_inverse
#print axioms Theorie.transferRestrictedSet_complement_union
#print axioms Theorie.transferPrincipalMinor_submatrix_map
#print axioms Theorie.transferRestrictedSet_image_subset
#print axioms Theorie.transfer_sum_restricted_powerset

end Theorie
