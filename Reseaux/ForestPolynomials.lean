import Reseaux.WeightedMatrixTree
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Multivariate forest and tree polynomials — IX.J.2 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- D1. Multivariate rooted spanning forest polynomial. -/
noncomputable def Network.rootedForestPolynomial (G : Network V E)
    (B : Finset V) : MvPolynomial E ℤ :=
  G.weightedRootedForestSum B MvPolynomial.X

/-- D1. Multivariate spanning tree polynomial. -/
noncomputable def Network.spanningTreePolynomial (G : Network V E)
    (b : V) : MvPolynomial E ℤ :=
  G.weightedSpanningTreeSum b MvPolynomial.X

theorem Network.spanningTreePolynomial_eq_rootedForestPolynomial
    (G : Network V E) (b : V) :
    G.spanningTreePolynomial b = G.rootedForestPolynomial {b} := rfl

theorem Network.spanningTreePolynomial_root_independent
    (G : Network V E) (a b : V) :
    G.spanningTreePolynomial a = G.spanningTreePolynomial b :=
  G.weightedSpanningTreeSum_root_independent a b MvPolynomial.X

section Evaluation

variable {R : Type*} [CommRing R]

/-- D2. Evaluation recovers the weighted rooted forest sum. -/
theorem Network.rootedForestPolynomial_eval₂
    (G : Network V E) (B : Finset V) (c : E → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) c (G.rootedForestPolynomial B) =
      G.weightedRootedForestSum B c := by
  change MvPolynomial.eval₂Hom (Int.castRingHom R) c
    (G.weightedRootedForestSum B MvPolynomial.X) = _
  rw [G.weightedRootedForestSum_map]
  congr 1
  funext e
  exact MvPolynomial.eval₂_X _ _ e

/-- D2. Evaluation recovers the weighted spanning tree sum. -/
theorem Network.spanningTreePolynomial_eval₂
    (G : Network V E) (b : V) (c : E → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) c (G.spanningTreePolynomial b) =
      G.weightedSpanningTreeSum b c := by
  rw [G.spanningTreePolynomial_eq_rootedForestPolynomial,
    G.rootedForestPolynomial_eval₂,
    G.weightedSpanningTreeSum_eq_rootedForestSum]

end Evaluation

section Determinants

variable [Fintype V] [DecidableEq V]

/-- D3. The rooted forest polynomial is the indeterminate reduced determinant. -/
theorem Network.rootedForestPolynomial_eq_det
    (G : Network V E) (B : Finset V) :
    G.rootedForestPolynomial B =
      (G.weightedReducedLaplacian B (MvPolynomial.X : E → MvPolynomial E ℤ)).det :=
  (G.weightedReducedLaplacian_det_eq_rootedForestSum B MvPolynomial.X).symm

/-- D3. The tree polynomial is the indeterminate singleton reduced determinant. -/
theorem Network.spanningTreePolynomial_eq_det
    (G : Network V E) (b : V) :
    G.spanningTreePolynomial b =
      (G.weightedReducedLaplacian {b} (MvPolynomial.X : E → MvPolynomial E ℤ)).det :=
  (G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum b MvPolynomial.X).symm

end Determinants

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.rootedForestPolynomial
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_eq_rootedForestPolynomial
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_root_independent
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_eval₂
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_eval₂
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_eq_det
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_eq_det
