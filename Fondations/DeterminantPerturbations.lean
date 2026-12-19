import Fondations.PrincipalMinorPolynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Determinant perturbations with explicit inverses -/

open scoped BigOperators Matrix

namespace Theorie

section ExplicitInverse

variable {m n R : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] [CommRing R]

/-- I5. Determinant perturbation with an explicit right inverse. -/
theorem transfer_det_add_mul_of_rightInverse
    (L N : Matrix m m R) (U : Matrix m n R) (W : Matrix n m R)
    (h : L * N = 1) :
    (L + U * W).det = L.det * (1 + W * N * U).det := by
  have hf : L + U * W = L * (1 + N * U * W) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, h, Matrix.one_mul]
  rw [hf, Matrix.det_mul]
  congr 1
  calc
    _ = (1 + W * (N * U)).det :=
      Matrix.det_one_add_mul_comm (N * U) W
    _ = _ := by rw [Matrix.mul_assoc]

end ExplicitInverse

section PolynomialPerturbation

variable {m E R : Type*} [Fintype m] [Fintype E]
  [DecidableEq m] [DecidableEq E] [CommRing R]

/-- I5. Polynomial determinant perturbation with constant matrices. -/
theorem transfer_det_polynomial_perturbation
    (L N : Matrix m m R) (B : Matrix m E R) (c : E → R)
    (h : L * N = 1) :
    ((L.map (MvPolynomial.C : R →+* MvPolynomial E R)) +
      (B * Matrix.diagonal c).map (MvPolynomial.C : R →+* MvPolynomial E R) *
        Matrix.diagonal MvPolynomial.X *
        Bᵀ.map (MvPolynomial.C : R →+* MvPolynomial E R)).det =
      MvPolynomial.C L.det *
        (1 + Matrix.diagonal MvPolynomial.X *
          (Matrix.diagonal c * (Bᵀ * N * B)).map
            (MvPolynomial.C : R →+* MvPolynomial E R)).det := by
  let f : R →+* MvPolynomial E R := MvPolynomial.C
  have hi : L.map f * N.map f = 1 := by
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one f (map_zero f) (map_one f)
  change (L.map f + (B * Matrix.diagonal c).map f *
    Matrix.diagonal MvPolynomial.X * Bᵀ.map f).det =
    f L.det * (1 + Matrix.diagonal MvPolynomial.X *
      (Matrix.diagonal c * (Bᵀ * N * B)).map f).det
  rw [transfer_det_add_mul_of_rightInverse (L.map f) (N.map f)
    ((B * Matrix.diagonal c).map f * Matrix.diagonal MvPolynomial.X)
    (Bᵀ.map f) hi, f.map_det]
  congr 1
  calc
    _ = (1 + (Bᵀ.map f * N.map f * B.map f) *
        ((Matrix.diagonal c).map f * Matrix.diagonal MvPolynomial.X)).det := by
          simp only [Matrix.map_mul, Matrix.mul_assoc]
    _ = (1 + Matrix.diagonal MvPolynomial.X *
        ((Bᵀ.map f * N.map f * B.map f) * (Matrix.diagonal c).map f)).det := by
          rw [← Matrix.mul_assoc]
          exact Matrix.det_one_add_mul_comm
            ((Bᵀ.map f * N.map f * B.map f) * (Matrix.diagonal c).map f)
            (Matrix.diagonal MvPolynomial.X)
    _ = _ := by
      simp only [Matrix.map_mul]
      have hd : (Matrix.diagonal c).map f =
          Matrix.diagonal (fun e => f (c e)) := by
        ext i j
        by_cases hij : i = j
        · subst j; simp
        · simp [hij]
      rw [hd]
      have hc : Matrix.diagonal (fun e => f (c e)) * Matrix.diagonal MvPolynomial.X =
          Matrix.diagonal MvPolynomial.X * Matrix.diagonal (fun e => f (c e)) := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1
        funext e
        exact mul_comm _ _
      calc
        _ = (1 + (Matrix.diagonal MvPolynomial.X *
            (Bᵀ.map f * N.map f * B.map f)) * Matrix.diagonal (fun e => f (c e))).det := by
              simp only [Matrix.mul_assoc]
        _ = (1 + Matrix.diagonal (fun e => f (c e)) *
            (Matrix.diagonal MvPolynomial.X * (Bᵀ.map f * N.map f * B.map f))).det :=
              Matrix.det_one_add_mul_comm _ _
        _ = _ := by rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]

end PolynomialPerturbation

#print axioms Theorie.transfer_det_add_mul_of_rightInverse
#print axioms Theorie.transfer_det_polynomial_perturbation

end Theorie
