import Fondations.IntegerMatrixCokernel
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Cardinality of a nonsingular integer matrix cokernel -/

open scoped Matrix

namespace Theorie.Reseaux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integer_mulVec_injective_of_det_ne_zero (A : Matrix ι ι ℤ)
    (hd : A.det ≠ 0) : Function.Injective A.mulVecLin := by
  intro x y he
  have hxy : A *ᵥ x = A *ᵥ y := he
  have h (z : ι → ℤ) : A.adjugate *ᵥ (A *ᵥ z) = A.det • z := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h' := congrArg (fun z => A.adjugate *ᵥ z) hxy
  rw [h x, h y] at h'
  funext i
  have hi := congrFun h' i
  change A.det * x i = A.det * y i at hi
  exact mul_left_cancel₀ hd hi

/-- The index of a full-rank integer image lattice is the absolute determinant. -/
theorem integerMatrixCokernel_card (A : Matrix ι ι ℤ) (hd : A.det ≠ 0) :
    Nat.card (IntegerMatrixCokernel A) = A.det.natAbs := by
  let N := LinearMap.range A.mulVecLin
  let e : (ι → ℤ) ≃ₗ[ℤ] N :=
    LinearEquiv.ofInjective A.mulVecLin (integer_mulVec_injective_of_det_ne_zero A hd)
  have he : N.subtype ∘ₗ e.toAddEquiv.toAddMonoidHom.toIntLinearMap = A.mulVecLin := by
    apply LinearMap.ext
    intro x
    change (↑(e x) : ι → ℤ) = A.mulVecLin x
    rfl
  have h : (LinearMap.det
      (N.subtype ∘ₗ e.toAddEquiv.toAddMonoidHom.toIntLinearMap)).natAbs =
        Nat.card ((ι → ℤ) ⧸ N) :=
    Submodule.natAbs_det_equiv N e.toAddEquiv
  have hdet : LinearMap.det A.mulVecLin = A.det := by
    first
    | exact Matrix.det_mulVecLin A
    | exact LinearMap.det_toLin' A
  rw [he, hdet] at h
  exact h.symm

theorem integerMatrixCokernel_finite (A : Matrix ι ι ℤ) (hd : A.det ≠ 0) :
    Finite (IntegerMatrixCokernel A) := by
  apply Nat.finite_of_card_ne_zero
  rw [integerMatrixCokernel_card A hd]
  exact (Int.natAbs_pos.mpr hd).ne'

#print axioms integer_mulVec_injective_of_det_ne_zero
#print axioms integerMatrixCokernel_card
#print axioms integerMatrixCokernel_finite

end Theorie.Reseaux
