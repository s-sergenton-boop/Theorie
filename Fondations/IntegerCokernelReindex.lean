import Fondations.IntegerMatrixCokernel

/-! # Transport of integer cokernels along coordinate relabeling -/

open scoped Matrix

namespace Theorie.Reseaux

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Relabeling coordinates on both domain and target preserves the cokernel. -/
noncomputable def integerMatrixCokernelReindex (A : Matrix ι ι ℤ) (e : κ ≃ ι) :
    IntegerMatrixCokernel A ≃ₗ[ℤ] IntegerMatrixCokernel (A.submatrix e e) := by
  let f : (ι → ℤ) ≃ₗ[ℤ] (κ → ℤ) :=
    { toFun := fun x j => x (e j)
      invFun := fun x j => x (e.symm j)
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he (x : ι → ℤ) : f (A *ᵥ x) = A.submatrix e e *ᵥ f x := by
    change (fun j => (A *ᵥ x) (e j)) = A.submatrix e e *ᵥ (fun j => x (e j))
    rw [Matrix.submatrix_mulVec_equiv]
    have h : (fun j => x (e j)) ∘ e.symm = x := by
      funext i
      simp
    rw [h]
    rfl
  refine Submodule.Quotient.equiv _ _ f ?_
  ext x
  constructor
  · rintro ⟨y,⟨z,rfl⟩,rfl⟩
    exact ⟨f z, (he z).symm⟩
  · rintro ⟨z,rfl⟩
    refine ⟨A *ᵥ f.symm z,⟨f.symm z,rfl⟩,?_⟩
    change f (A *ᵥ f.symm z) = A.submatrix e e *ᵥ z
    rw [he, f.apply_symm_apply]

#print axioms integerMatrixCokernelReindex

end Theorie.Reseaux
