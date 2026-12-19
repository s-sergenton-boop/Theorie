import Reseaux.WeightedMatrixForest
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Joint edge-root forest polynomial — IX.J.2 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- F4. Joint forest polynomial with disjoint edge and root variables. -/
noncomputable def Network.allRootedForestPolynomial (G : Network V E) :
    MvPolynomial (E ⊕ V) ℤ :=
  G.weightedAllRootedForestSum
    (fun e => MvPolynomial.X (Sum.inl e))
    (fun v => MvPolynomial.X (Sum.inr v))

/-- Evaluation at arbitrary edge and root weights. -/
theorem Network.allRootedForestPolynomial_eval₂ {R : Type*} [CommRing R]
    (G : Network V E) (c : E → R) (z : V → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) (Sum.elim c z)
      G.allRootedForestPolynomial = G.weightedAllRootedForestSum c z := by
  change MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim c z)
    (G.weightedAllRootedForestSum
      (fun e => MvPolynomial.X (Sum.inl e))
      (fun v => MvPolynomial.X (Sum.inr v))) = _
  rw [G.weightedAllRootedForestSum_map]
  simp

/-- F4. Determinantal identity in the joint multivariate polynomial ring. -/
theorem Network.allRootedForestPolynomial_eq_det [DecidableEq V]
    (G : Network V E) :
    G.allRootedForestPolynomial =
      (G.weightedLaplacian
        (fun e => MvPolynomial.X (Sum.inl e) : E → MvPolynomial (E ⊕ V) ℤ) +
        Matrix.diagonal (fun v => MvPolynomial.X (Sum.inr v))).det := by
  unfold Network.allRootedForestPolynomial
  exact (G.weightedLaplacian_add_diagonal_det_eq_allRootedForestSum _ _).symm

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.allRootedForestPolynomial
#print axioms Theorie.Reseaux.Network.allRootedForestPolynomial_eval₂
#print axioms Theorie.Reseaux.Network.allRootedForestPolynomial_eq_det
