import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Edge-set monomials — IX.J.2 -/

open scoped BigOperators

namespace Theorie.Reseaux

variable {E : Type*} [DecidableEq E]

/-- Exponent vector associated with a finite edge set. -/
noncomputable def edgeSetExponent (A : Finset E) : E →₀ ℕ :=
  Finsupp.indicator A (fun _ _ => 1)

@[simp] theorem edgeSetExponent_apply
    (A : Finset E) (e : E) :
    edgeSetExponent A e = if e ∈ A then 1 else 0 := by
  simp [edgeSetExponent, Finsupp.indicator_apply]

theorem edgeSetExponent_injective :
    Function.Injective (edgeSetExponent : Finset E → E →₀ ℕ) := by
  intro A B h
  ext e
  have he := congrArg (fun d : E →₀ ℕ => d e) h
  simp only [edgeSetExponent_apply] at he
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
    simp_all

theorem edgeSetExponent_support (A : Finset E) :
    (edgeSetExponent A).support = A := by
  classical
  ext e
  rw [Finsupp.mem_support_iff, edgeSetExponent_apply]
  by_cases h : e ∈ A <;> simp [h]

theorem edgeSetExponent_le_one
    (A : Finset E) (e : E) :
    edgeSetExponent A e ≤ 1 := by
  rw [edgeSetExponent_apply]
  split <;> omega

omit [DecidableEq E] in
theorem prod_X_eq_edgeSetMonomial (A : Finset E) :
    (∏ e ∈ A, (MvPolynomial.X e : MvPolynomial E ℤ)) =
      MvPolynomial.monomial (edgeSetExponent A) 1 := by
  simpa [edgeSetExponent] using
    (MvPolynomial.prod_X_pow
      (R := ℤ) (fun _ : E => (1 : ℕ)) A)

theorem edgeSetExponent_sum (A : Finset E) :
    (∑ e ∈ (edgeSetExponent A).support, edgeSetExponent A e) = A.card := by
  rw [edgeSetExponent_support]
  simp


end Theorie.Reseaux

#print axioms Theorie.Reseaux.edgeSetExponent
#print axioms Theorie.Reseaux.edgeSetExponent_apply
#print axioms Theorie.Reseaux.edgeSetExponent_injective
#print axioms Theorie.Reseaux.edgeSetExponent_support
#print axioms Theorie.Reseaux.edgeSetExponent_le_one
#print axioms Theorie.Reseaux.prod_X_eq_edgeSetMonomial
#print axioms Theorie.Reseaux.edgeSetExponent_sum
