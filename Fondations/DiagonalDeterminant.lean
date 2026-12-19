import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Determinant expansion with variable diagonal — IX.J.2 -/

open scoped BigOperators Matrix

namespace Theorie

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- F2. Expansion of a determinant with variable diagonal into complementary principal minors. -/
theorem det_add_diagonal_eq_sum_principalMinors
    (M : Matrix V V R) (z : V → R) :
    (M + Matrix.diagonal z).det =
      ∑ S : Finset V,
        (M.submatrix (Subtype.val : {v : V // v ∉ S} → V)
          (Subtype.val : {v : V // v ∉ S} → V)).det *
          (∏ v ∈ S, z v) := by
  classical
  let D := (Matrix.detRowAlternating : (V → R) [⋀^V]→ₗ[R] R)
  calc
    (M + Matrix.diagonal z).det =
        ∑ S : Finset V, D (S.piecewise (Matrix.diagonal z) M) := by
      change D (M + Matrix.diagonal z) = _
      rw [add_comm]
      exact D.map_add_univ _ _
    _ = ∑ S : Finset V,
        (M.submatrix (Subtype.val : {v : V // v ∉ S} → V)
          (Subtype.val : {v : V // v ∉ S} → V)).det *
          (∏ v ∈ S, z v) := by
      apply Finset.sum_congr rfl
      intro S _
      have h_smul : S.piecewise (Matrix.diagonal z) M =
          fun i => (if i ∈ S then z i else 1) •
            Sᶜ.piecewise M (1 : Matrix V V R) i := by
        funext i j
        by_cases hi : i ∈ S
        · by_cases hij : i = j
          · subst j
            simp [Finset.piecewise, hi]
          · simp [Finset.piecewise, hi, hij]
        · simp [Finset.piecewise, hi]
      rw [h_smul, D.map_smul_univ]
      simp only [Finset.prod_ite_mem, Finset.univ_inter, smul_eq_mul]
      rw [mul_comm]
      congr 1
      have hdet := Matrix.det_piecewise_one_eq_submatrix_det M Sᶜ
      change (Matrix.of (Sᶜ.piecewise M.row (1 : Matrix V V R).row)).det = _
      rw [hdet]
      let e : {v : V // v ∈ Sᶜ} ≃ {v : V // v ∉ S} :=
        { toFun := fun v => ⟨v.val, Finset.mem_compl.mp v.property⟩
          invFun := fun v => ⟨v.val, Finset.mem_compl.mpr v.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let N : Matrix {v : V // v ∉ S} {v : V // v ∉ S} R :=
        M.submatrix Subtype.val Subtype.val
      have he : N.submatrix e e =
          (M.submatrix Subtype.val Subtype.val : Matrix ↥(Sᶜ) ↥(Sᶜ) R) := by
        ext i j
        rfl
      rw [← he]
      exact Matrix.det_submatrix_equiv_self e N

end Theorie

#print axioms Theorie.det_add_diagonal_eq_sum_principalMinors
