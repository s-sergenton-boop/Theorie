import Fondations.IntegerMatrixCokernel
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The Gram cokernel of a surjective integer matrix
The critical group presentation uses only a surjective map and its transpose.
-/

open scoped Matrix

namespace Theorie.Reseaux

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Pulling the image of the Gram matrix back along A gives the sum of
the kernel of A and the image of its transpose. -/
theorem gram_cokernel_ker (A : Matrix ι κ ℤ) :
    LinearMap.ker ((LinearMap.range (A * Aᵀ).mulVecLin).mkQ ∘ₗ A.mulVecLin) =
      LinearMap.ker A.mulVecLin ⊔ LinearMap.range (Aᵀ).mulVecLin := by
  let P := LinearMap.ker A.mulVecLin
  let Q := LinearMap.range (Aᵀ).mulVecLin
  let N := LinearMap.range (A * Aᵀ).mulVecLin
  ext j
  change N.mkQ (A *ᵥ j) = 0 ↔ j ∈ P ⊔ Q
  rw [show N.mkQ (A *ᵥ j) = 0 ↔ A *ᵥ j ∈ N from Submodule.Quotient.mk_eq_zero _]
  constructor
  · rintro ⟨z,hz⟩
    change (A * Aᵀ) *ᵥ z = A *ᵥ j at hz
    rw [← Matrix.mulVec_mulVec] at hz
    have hj : j - Aᵀ *ᵥ z ∈ P := by
      change A *ᵥ (j - Aᵀ *ᵥ z) = 0
      rw [Matrix.mulVec_sub,hz,sub_self]
    have hq : Aᵀ *ᵥ z ∈ Q := ⟨z,rfl⟩
    exact Submodule.mem_sup.mpr ⟨j - Aᵀ *ᵥ z,hj,Aᵀ *ᵥ z,hq,by abel⟩
  · intro h
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨z,hz⟩ := hy
    change A *ᵥ x = 0 at hx
    change Aᵀ *ᵥ z = y at hz
    refine ⟨z,?_⟩
    change (A * Aᵀ) *ᵥ z = A *ᵥ j
    rw [← Matrix.mulVec_mulVec,hz,← he,Matrix.mulVec_add,hx,zero_add]

/-- The cokernel of the Gram matrix is an edge-lattice quotient. -/
noncomputable def gramCokernelEquiv (A : Matrix ι κ ℤ)
    (h : Function.Surjective A.mulVecLin) :
    ((κ → ℤ) ⧸ (LinearMap.ker A.mulVecLin ⊔ LinearMap.range (Aᵀ).mulVecLin)) ≃ₗ[ℤ]
      IntegerMatrixCokernel (A * Aᵀ) :=
  ((LinearMap.ker A.mulVecLin ⊔ LinearMap.range (Aᵀ).mulVecLin).quotEquivOfEq _
    (gram_cokernel_ker A).symm).trans
    (((LinearMap.range (A * Aᵀ).mulVecLin).mkQ ∘ₗ A.mulVecLin).quotKerEquivOfSurjective
      ((LinearMap.range (A * Aᵀ).mulVecLin).mkQ_surjective.comp h))

#print axioms gram_cokernel_ker
#print axioms gramCokernelEquiv

end Theorie.Reseaux
