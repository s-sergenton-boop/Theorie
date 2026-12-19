import Fondations.WeightedCauchyBinet
import Mathlib.Data.Finset.Sort

/-! # Ordered minors and signs — IX.J.3 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {m n R : Type*}
section OrderedMinors

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The square minor obtained by deleting independently prescribed rows and columns. -/
noncomputable def orderedDeletedMinor (M : Matrix V V R)
    (P Q : Finset V) {k : ℕ}
    (hp : Pᶜ.card = k) (hq : Qᶜ.card = k) : Matrix (Fin k) (Fin k) R :=
  M.submatrix (Pᶜ.orderEmbOfFin hp) (Qᶜ.orderEmbOfFin hq)

theorem orderedDeletedMinor_apply (M : Matrix V V R)
    (P Q : Finset V) {k : ℕ}
    (hp : Pᶜ.card = k) (hq : Qᶜ.card = k) (i j : Fin k) :
    orderedDeletedMinor M P Q hp hq i j =
      M (Pᶜ.orderEmbOfFin hp i) (Qᶜ.orderEmbOfFin hq j) := rfl

theorem orderedDeletedMinor_transpose (M : Matrix V V R)
    (P Q : Finset V) {k : ℕ}
    (hp : Pᶜ.card = k) (hq : Qᶜ.card = k) :
    (orderedDeletedMinor M P Q hp hq)ᵀ =
      orderedDeletedMinor Mᵀ Q P hq hp := rfl

/-- The explicit deleted-position parity factor. -/
def deletedPositionSign {n : ℕ} (P Q : Finset (Fin n)) : ℤ :=
  (-1) ^ ((∑ p ∈ P, (p : ℕ)) + (∑ q ∈ Q, (q : ℕ)))

theorem deletedPositionSign_symm {n : ℕ} (P Q : Finset (Fin n)) :
    deletedPositionSign P Q = deletedPositionSign Q P := by
  unfold deletedPositionSign
  rw [Nat.add_comm]

end OrderedMinors

/-- Independent permutations of rows and columns contribute both signs. -/
theorem det_submatrix_two_permutations [CommRing R] [Fintype m] [DecidableEq m]
    (M : Matrix m m R) (σ τ : Equiv.Perm m) :
    (M.submatrix σ τ).det =
      (Equiv.Perm.sign σ : R) * (Equiv.Perm.sign τ : R) * M.det := by
  change ((M.submatrix id τ).submatrix σ id).det = _
  rw [Matrix.det_permute, Matrix.det_permute']
  ring

#print axioms orderedDeletedMinor
#print axioms orderedDeletedMinor_transpose
#print axioms deletedPositionSign_symm
#print axioms det_submatrix_two_permutations

#print axioms deletedPositionSign
#print axioms orderedDeletedMinor_apply

end Theorie.Reseaux
