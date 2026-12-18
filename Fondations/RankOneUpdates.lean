import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rank-one inverse and determinant updates

Use the existing Woodbury identity and determinant lemma. The rank-one
specialization exposes the scalar denominator and applies also when the
coefficient of the update is zero. -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {n m K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Woodbury with the central factor absorbed in one rectangular matrix.
In particular that factor need not itself be invertible. -/
theorem matrix_inv_add_mul_woodbury [Fintype m] [DecidableEq m]
    (A : Matrix n n K) (U : Matrix n m K) (W : Matrix m n K)
    (hA : IsUnit A) (hB : IsUnit (1 + W * A⁻¹ * U)) :
    (A + U * W)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + W * A⁻¹ * U)⁻¹ * W * A⁻¹ := by
  have h : IsUnit ((1 : Matrix m m K)⁻¹ + W * A⁻¹ * U) := by simpa using hB
  simpa using Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix m m K) W hA isUnit_one h

omit [DecidableEq n] in
/-- Scalar form of the existing outer-product multiplication formula. -/
theorem matrix_vecMulVec_mulVec_field (u v x : n → K) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  funext i
  change (∑ j, (u i * v j) * x j) = (∑ j, v j * x j) * u i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The determinant lemma in scalar form (including singular updates). -/
theorem matrix_det_rankOne (A : Matrix n n K) (u v : n → K) (l : K)
    (hA : IsUnit A.det) :
    (A + l • Matrix.vecMulVec u v).det =
      A.det * (1 + l * (v ⬝ᵥ A⁻¹ *ᵥ u)) := by
  let U : Matrix n Unit K := Matrix.of (fun i _ => l * u i)
  let W : Matrix Unit n K := Matrix.of (fun _ j => v j)
  have hUW : U * W = l • Matrix.vecMulVec u v := by
    ext i j
    simp [U, W, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]
  have hW : (W * A⁻¹ * U) () () = l * (v ⬝ᵥ A⁻¹ *ᵥ u) := by
    rw [Matrix.mul_assoc]
    change (∑ i, v i * (∑ j, A⁻¹ i j * (l * u j))) =
      l * ∑ i, v i * (∑ j, A⁻¹ i j * u j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hsum : (∑ j, A⁻¹ i j * (l * u j)) = l * ∑ j, A⁻¹ i j * u j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    ring
  rw [← hUW, Matrix.det_add_mul U W hA, Matrix.det_unique (1 + W * A⁻¹ * U)]
  simp [hW]

theorem matrix_det_rankOne_ne_zero_iff (A : Matrix n n K) (u v : n → K)
    (l : K) (hA : IsUnit A.det) :
    (A + l • Matrix.vecMulVec u v).det ≠ 0 ↔
      1 + l * (v ⬝ᵥ A⁻¹ *ᵥ u) ≠ 0 := by
  rw [matrix_det_rankOne A u v l hA, mul_ne_zero_iff]
  simp [hA.ne_zero]

/-- Sherman–Morrison on an arbitrary right-hand side. Prove the candidate
solves the updated system; the determinant lemma guarantees uniqueness. -/
theorem matrix_inv_rankOne_mulVec (A : Matrix n n K) (u v b : n → K)
    (l : K) (hA : IsUnit A.det) (hd : 1 + l * (v ⬝ᵥ A⁻¹ *ᵥ u) ≠ 0) :
    (A + l • Matrix.vecMulVec u v)⁻¹ *ᵥ b =
      A⁻¹ *ᵥ b - (l * (v ⬝ᵥ A⁻¹ *ᵥ b) / (1 + l * (v ⬝ᵥ A⁻¹ *ᵥ u))) • (A⁻¹ *ᵥ u) := by
  let B := A + l • Matrix.vecMulVec u v
  let x := A⁻¹ *ᵥ b
  let y := A⁻¹ *ᵥ u
  let c := l * (v ⬝ᵥ x) / (1 + l * (v ⬝ᵥ y))
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr
    ((matrix_det_rankOne_ne_zero_iff A u v l hA).mpr hd)
  have hx : A *ᵥ x = b := by
    change A *ᵥ A⁻¹ *ᵥ b = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  have hy : A *ᵥ y = u := by
    change A *ᵥ A⁻¹ *ᵥ u = u
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  have hc : l * (v ⬝ᵥ x - c * (v ⬝ᵥ y)) = c := by
    dsimp [c]
    have hn : 1 + l * (v ⬝ᵥ y) ≠ 0 := hd
    field_simp [hn]
    ring
  have hsol : B *ᵥ (x - c • y) = b := by
    change (A + l • Matrix.vecMulVec u v) *ᵥ (x - c • y) = b
    rw [Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, hx, hy,
      Matrix.smul_mulVec, matrix_vecMulVec_mulVec_field, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, hc]
    ring
  change B⁻¹ *ᵥ b = x - c • y
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr hB)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec, hsol]

/-- Sherman–Morrison as an identity of matrices. -/
theorem matrix_inv_rankOne (A : Matrix n n K) (u v : n → K) (l : K)
    (hA : IsUnit A.det) (hd : 1 + l * (v ⬝ᵥ A⁻¹ *ᵥ u) ≠ 0) :
    (A + l • Matrix.vecMulVec u v)⁻¹ = A⁻¹ -
      (l / (1 + l * (v ⬝ᵥ A⁻¹ *ᵥ u))) •
        Matrix.vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro b
  rw [matrix_inv_rankOne_mulVec A u v b l hA hd, Matrix.sub_mulVec,
    Matrix.smul_mulVec, matrix_vecMulVec_mulVec_field, ← Matrix.dotProduct_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

#print axioms matrix_inv_add_mul_woodbury
#print axioms matrix_vecMulVec_mulVec_field
#print axioms matrix_det_rankOne
#print axioms matrix_det_rankOne_ne_zero_iff
#print axioms matrix_inv_rankOne_mulVec
#print axioms matrix_inv_rankOne

end Theorie.Reseaux
