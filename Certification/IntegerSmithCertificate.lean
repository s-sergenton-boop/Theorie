import Fondations.IntegerMatrixCokernel

/-! # Exact Smith certificates
No algorithm or uniqueness assertion is built into a certificate. All four
inverse identities and the diagonalization identity are over the integers.
-/

open scoped Matrix

namespace Theorie.Reseaux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrices for a reversible row and column reduction to a given diagonal. -/
structure IntegerSmithCertificate (A : Matrix ι ι ℤ) (d : ι → ℕ) where
  left : Matrix ι ι ℤ
  right : Matrix ι ι ℤ
  leftInv : Matrix ι ι ℤ
  rightInv : Matrix ι ι ℤ
  left_leftInv : left * leftInv = 1
  leftInv_left : leftInv * left = 1
  right_rightInv : right * rightInv = 1
  rightInv_right : rightInv * right = 1
  diagonal_eq : left * A * right = Matrix.diagonal (fun i => (d i : ℤ))

/-- Positive diagonal entries ordered by divisibility. -/
def PositiveSmithFactors {n : ℕ} (d : Fin n → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j)

variable {A : Matrix ι ι ℤ} {d : ι → ℕ}

theorem IntegerSmithCertificate.diagonal_mulVec (C : IntegerSmithCertificate A d)
    (z : ι → ℤ) :
    C.left *ᵥ (A *ᵥ (C.right *ᵥ z)) = fun i => (d i : ℤ) * z i := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, C.diagonal_eq]
  funext i
  exact Matrix.mulVec_diagonal _ _ i

#print axioms IntegerSmithCertificate
#print axioms PositiveSmithFactors
#print axioms IntegerSmithCertificate.diagonal_mulVec

end Theorie.Reseaux
