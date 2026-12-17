import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index

/-! # Integer matrix cokernels and cyclic subgroups -/

open scoped Matrix

namespace Theorie.Reseaux

variable {ι : Type*} [Fintype ι]

/-- The quotient of the integer coordinate lattice by the matrix image. -/
abbrev IntegerMatrixCokernel (A : Matrix ι ι ℤ) :=
  (ι → ℤ) ⧸ LinearMap.range A.mulVecLin

/-- Class of a vector modulo the integer image. -/
def integerMatrixClass (A : Matrix ι ι ℤ) (x : ι → ℤ) :
    IntegerMatrixCokernel A :=
  (LinearMap.range A.mulVecLin).mkQ x

theorem integerMatrixClass_zero_iff (A : Matrix ι ι ℤ) (x : ι → ℤ) :
    integerMatrixClass A x = 0 ↔ ∃ z, A *ᵥ z = x := by
  change (Submodule.Quotient.mk x : IntegerMatrixCokernel A) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

theorem integerMatrixClass_nsmul_zero_iff (A : Matrix ι ι ℤ) (x : ι → ℤ) (D : ℕ) :
    D • integerMatrixClass A x = 0 ↔
      ∃ z, A *ᵥ z = fun i => (D : ℤ) * x i := by
  have hs : D • x = fun i => (D : ℤ) * x i := by
    funext i
    change D • x i = _
    simp
  change D • (LinearMap.range A.mulVecLin).mkQ x = 0 ↔ _
  rw [← map_nsmul, hs]
  exact integerMatrixClass_zero_iff A _

/-- Divisibility characterization of the annihilating natural numbers. -/
theorem addOrderOf_eq_of_multiples_iff {K : Type*} [AddMonoid K]
    (x : K) (w : ℕ) (h : ∀ D : ℕ, D • x = 0 ↔ w ∣ D) :
    addOrderOf x = w := by
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_of_nsmul_eq_zero ((h w).2 dvd_rfl)
  · exact (h _).1 (addOrderOf_nsmul_eq_zero x)

/-- In a finite group the index measures the quotient by the given cyclic subgroup. -/
theorem cyclic_card_mul_index {K : Type*} [AddGroup K] (x : K) :
    addOrderOf x * (AddSubgroup.zmultiples x).index = Nat.card K := by
  rw [← Nat.card_zmultiples]
  exact (AddSubgroup.zmultiples x).card_mul_index

#print axioms IntegerMatrixCokernel
#print axioms integerMatrixClass
#print axioms integerMatrixClass_zero_iff
#print axioms integerMatrixClass_nsmul_zero_iff
#print axioms addOrderOf_eq_of_multiples_iff
#print axioms cyclic_card_mul_index

end Theorie.Reseaux
