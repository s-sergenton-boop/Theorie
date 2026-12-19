import Fondations.PrincipalMinors
import Fondations.EdgeSetMonomials

/-! # Multivariate polynomial expansion of principal minors -/

open scoped BigOperators Matrix

namespace Theorie

open Reseaux

variable {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

omit [Fintype E] [DecidableEq E] in
/-- I2. Generic coefficient-ring version of the historical edge-set monomial. -/
theorem transfer_prod_X_eq_edgeSetMonomial (A : Finset E) :
    (∏ e ∈ A, (MvPolynomial.X e : MvPolynomial E R)) =
      MvPolynomial.monomial (edgeSetExponent A) 1 := by
  simpa [edgeSetExponent] using
    (MvPolynomial.prod_X_pow (R := R) (fun _ : E => (1 : ℕ)) A)

/-- I2. Multivariate determinant expansion into edge-set monomials. -/
theorem det_transferPolynomial_eq_sum_monomial (M : Matrix E E R) :
    (1 + Matrix.diagonal MvPolynomial.X *
      M.map (MvPolynomial.C : R →+* MvPolynomial E R)).det =
      ∑ A : Finset E, MvPolynomial.monomial (edgeSetExponent A)
        (transferPrincipalMinor M A) := by
  rw [det_one_add_diagonal_mul_eq_sum_principalMinors]
  apply Finset.sum_congr rfl
  intro A _
  rw [transferPrincipalMinor_map, transfer_prod_X_eq_edgeSetMonomial,
    MvPolynomial.C_mul_monomial, mul_one]

/-- I2. Exact multivariate coefficient of the transfer determinant. -/
theorem coeff_det_transferPolynomial (M : Matrix E E R) (A : Finset E) :
    MvPolynomial.coeff (edgeSetExponent A)
      (1 + Matrix.diagonal MvPolynomial.X *
        M.map (MvPolynomial.C : R →+* MvPolynomial E R)).det =
      transferPrincipalMinor M A := by
  classical
  rw [det_transferPolynomial_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, edgeSetExponent_injective.eq_iff]
  simp

#print axioms Theorie.transfer_prod_X_eq_edgeSetMonomial
#print axioms Theorie.det_transferPolynomial_eq_sum_monomial
#print axioms Theorie.coeff_det_transferPolynomial

end Theorie
