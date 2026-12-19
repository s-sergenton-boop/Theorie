import Reseaux.TransferPolynomial

/-! # Burton-Pemantle transfer-current theorem for prescribed spanning-tree edges -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

section CombinatorialCoefficients

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- J1. Coefficient of a squarefree monomial in a product of linear factors. -/
theorem transfer_coeff_prod_one_add_X (A T : Finset E) :
    MvPolynomial.coeff (edgeSetExponent A)
      (∏ e ∈ T, (1 + MvPolynomial.X e : MvPolynomial E R)) =
      if A ⊆ T then 1 else 0 := by
  classical
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
  simp only [transfer_prod_X_eq_edgeSetMonomial, MvPolynomial.coeff_monomial,
    edgeSetExponent_injective.eq_iff]
  simp [Finset.mem_powerset]

/-- J1. Coefficient extraction for a single weighted edge set. -/
theorem transfer_coeff_weighted_edgeSet (c : E → R) (A T : Finset E) :
    MvPolynomial.coeff (edgeSetExponent A)
      (edgeSetWeight (fun e => MvPolynomial.C (c e) * (1 + MvPolynomial.X e)) T) =
      if A ⊆ T then edgeSetWeight c T else 0 := by
  classical
  unfold edgeSetWeight
  rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.coeff_C_mul,
    transfer_coeff_prod_one_add_X]
  split_ifs <;> simp

end CombinatorialCoefficients

section PrescribedTrees

variable {V E R : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [CommRing R]

/-- J1. Weighted sum of spanning trees containing every prescribed edge. -/
noncomputable def Network.weightedSpanningTreeContainingSum
    (G : Network V E) (g : V) (c : E → R) (A : Finset E) : R :=
  ∑ T ∈ (G.spanningTrees g).filter (fun T => A ⊆ T), edgeSetWeight c T

omit [Fintype V] [DecidableEq V] in
/-- J1. The empty prescription recovers the total weighted tree sum. -/
theorem Network.weightedSpanningTreeContainingSum_empty
    (G : Network V E) (g : V) (c : E → R) :
    G.weightedSpanningTreeContainingSum g c ∅ = G.weightedSpanningTreeSum g c := by
  classical
  simp [Network.weightedSpanningTreeContainingSum, Network.weightedSpanningTreeSum]

omit [Fintype V] [DecidableEq V] in
/-- J1. The prescribed-tree sum is the coefficient of the perturbed tree polynomial. -/
theorem Network.coeff_weightedSpanningTreeSum_perturbation
    (G : Network V E) (g : V) (c : E → R) (A : Finset E) :
    MvPolynomial.coeff (edgeSetExponent A)
      (G.weightedSpanningTreeSum g
        (fun e => MvPolynomial.C (c e) * (1 + MvPolynomial.X e))) =
      G.weightedSpanningTreeContainingSum g c A := by
  classical
  unfold Network.weightedSpanningTreeSum Network.weightedSpanningTreeContainingSum
  rw [MvPolynomial.coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  exact transfer_coeff_weighted_edgeSet c A T

end PrescribedTrees

section TransferCurrentTheorem

variable {V E R : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [Field R]

/-- J2. Unnormalized Burton-Pemantle transfer-current identity. -/
theorem Network.weightedSpanningTreeContainingSum_eq_transferMinor
    (G : Network V E) (g : V) (c : E → R) (A : Finset E)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeContainingSum g c A =
      G.weightedSpanningTreeSum g c * transferPrincipalMinor (G.currentTransferMatrix c g) A := by
  rw [← G.coeff_weightedSpanningTreeSum_perturbation g c A,
    G.weightedSpanningTreeSum_polynomial_perturbation c g h,
    MvPolynomial.coeff_C_mul, coeff_det_transferPolynomial]

/-- J2. Burton-Pemantle transfer-current theorem for a prescribed edge family. -/
theorem Network.weightedSpanningTreeContainingSum_div_eq_transferMinor
    (G : Network V E) (g : V) (c : E → R) (A : Finset E)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeContainingSum g c A / G.weightedSpanningTreeSum g c =
      transferPrincipalMinor (G.currentTransferMatrix c g) A := by
  have hn : G.weightedSpanningTreeSum g c ≠ 0 := by
    rw [← G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
    exact h.ne_zero
  apply (div_eq_iff hn).2
  rw [G.weightedSpanningTreeContainingSum_eq_transferMinor g c A h, mul_comm]

end TransferCurrentTheorem

#print axioms Theorie.Reseaux.transfer_coeff_prod_one_add_X
#print axioms Theorie.Reseaux.transfer_coeff_weighted_edgeSet
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_empty
#print axioms Theorie.Reseaux.Network.coeff_weightedSpanningTreeSum_perturbation
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_eq_transferMinor
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_transferMinor

end Theorie.Reseaux
