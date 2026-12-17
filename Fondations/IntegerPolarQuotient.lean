import Fondations.IntegerMatrixCokernel
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Span.Basic

/-! # Quotient by a distinguished cyclic class
Adding to an integer linear system any multiple of the marked vector
does not change the remaining quotient.
-/

open scoped Matrix

namespace Theorie.Reseaux

variable {ι : Type*} [Fintype ι]

/-- Kill the marked class in the integer cokernel. -/
abbrev IntegerPolarQuotient (A : Matrix ι ι ℤ) (s : ι → ℤ) :=
  IntegerMatrixCokernel A ⧸ Submodule.span ℤ {integerMatrixClass A s}

theorem int_span_singleton_toAddSubgroup {M : Type*} [AddCommGroup M]
    (x : M) :
    (Submodule.span ℤ {x}).toAddSubgroup = AddSubgroup.zmultiples x := by
  ext y
  change y ∈ Submodule.span ℤ {x} ↔ ∃ z : ℤ, z • x = y
  exact Submodule.mem_span_singleton

theorem integerPolarQuotient_card (A : Matrix ι ι ℤ) (s : ι → ℤ) :
    Nat.card (IntegerPolarQuotient A s) =
      (AddSubgroup.zmultiples (integerMatrixClass A s)).index := by
  calc
    Nat.card (IntegerPolarQuotient A s) = Nat.card (IntegerMatrixCokernel A ⧸
        (AddSubgroup.zmultiples (integerMatrixClass A s))) := by
      change Nat.card (IntegerMatrixCokernel A ⧸
        (Submodule.span ℤ {integerMatrixClass A s}).toAddSubgroup) = _
      rw [int_span_singleton_toAddSubgroup]
    _ = _ := rfl

/-- Third isomorphism theorem in the marked coordinates. -/
noncomputable def integerPolarQuotientEquiv (A : Matrix ι ι ℤ) (s : ι → ℤ) :
    IntegerPolarQuotient A s ≃ₗ[ℤ]
      (ι → ℤ) ⧸ (LinearMap.range A.mulVecLin ⊔ Submodule.span ℤ {s}) := by
  let N := LinearMap.range A.mulVecLin
  let S := Submodule.span ℤ ({s} : Set (ι → ℤ))
  have he : Submodule.map N.mkQ S = Submodule.span ℤ {integerMatrixClass A s} := by
    change Submodule.map N.mkQ (Submodule.span ℤ {s}) = Submodule.span ℤ {N.mkQ s}
    rw [Submodule.map_span, Set.image_singleton]
  exact ((Submodule.span ℤ {integerMatrixClass A s}).quotEquivOfEq _ he.symm).trans
    (N.quotientQuotientEquivQuotientSup S)

/-- The relation lattice with the marked vector added is invariant under
an update with image in its span. -/
theorem integer_range_sup_span_eq_of_update (A B : Matrix ι ι ℤ) (s : ι → ℤ)
    (h : ∀ z : ι → ℤ, ∃ t : ℤ, B *ᵥ z = A *ᵥ z + t • s) :
    LinearMap.range A.mulVecLin ⊔ Submodule.span ℤ {s} =
      LinearMap.range B.mulVecLin ⊔ Submodule.span ℤ {s} := by
  let P := LinearMap.range A.mulVecLin
  let Q := LinearMap.range B.mulVecLin
  let S := Submodule.span ℤ ({s} : Set (ι → ℤ))
  change P ⊔ S = Q ⊔ S
  apply le_antisymm
  · apply sup_le
    · rintro x ⟨z,rfl⟩
      obtain ⟨t,ht⟩ := h z
      have ha : A *ᵥ z = B *ᵥ z - t • s := by
        rw [ht]
        abel
      have hB : B *ᵥ z ∈ Q := ⟨z,rfl⟩
      have hS : t • s ∈ S := Submodule.mem_span_singleton.mpr ⟨t,rfl⟩
      change A *ᵥ z ∈ Q ⊔ S
      rw [ha]
      have hQ' : Q ≤ Q ⊔ S := le_sup_left
      have hS' : S ≤ Q ⊔ S := le_sup_right
      exact (Q ⊔ S).sub_mem (hQ' hB) (hS' hS)
    · exact le_sup_right
  · apply sup_le
    · rintro x ⟨z,rfl⟩
      obtain ⟨t,ht⟩ := h z
      have hA : A *ᵥ z ∈ P := ⟨z,rfl⟩
      have hS : t • s ∈ S := Submodule.mem_span_singleton.mpr ⟨t,rfl⟩
      change B *ᵥ z ∈ P ⊔ S
      rw [ht]
      have hP' : P ≤ P ⊔ S := le_sup_left
      have hS' : S ≤ P ⊔ S := le_sup_right
      exact (P ⊔ S).add_mem (hP' hA) (hS' hS)
    · exact le_sup_right

noncomputable def integerPolarQuotientEquivOfUpdate (A B : Matrix ι ι ℤ) (s : ι → ℤ)
    (h : ∀ z : ι → ℤ, ∃ t : ℤ, B *ᵥ z = A *ᵥ z + t • s) :
    IntegerPolarQuotient A s ≃ₗ[ℤ] IntegerPolarQuotient B s :=
  (integerPolarQuotientEquiv A s).trans
    (((LinearMap.range A.mulVecLin ⊔ Submodule.span ℤ {s}).quotEquivOfEq _
      (integer_range_sup_span_eq_of_update A B s h)).trans
        (integerPolarQuotientEquiv B s).symm)

#print axioms IntegerPolarQuotient
#print axioms int_span_singleton_toAddSubgroup
#print axioms integerPolarQuotient_card
#print axioms integerPolarQuotientEquiv
#print axioms integer_range_sup_span_eq_of_update
#print axioms integerPolarQuotientEquivOfUpdate

end Theorie.Reseaux
