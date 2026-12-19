import Fondations.RetainedEdgeTransport
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Polynomial transport of edge-set weights — IX.J.2 -/

open scoped BigOperators

namespace Theorie.Reseaux

variable {E : Type*}

theorem rename_edgeSetWeight (A : Finset E) (T : Finset ↥A) :
    MvPolynomial.rename (Subtype.val : ↥A → E)
      (edgeSetWeight (MvPolynomial.X : ↥A → MvPolynomial ↥A ℤ) T) =
      edgeSetWeight MvPolynomial.X (T.map (retainedEdgeEmbedding A)) := by
  rw [edgeSetWeight_map_embedding]
  simp [edgeSetWeight, map_prod, MvPolynomial.rename_X, retainedEdgeEmbedding]

end Theorie.Reseaux

#print axioms Theorie.Reseaux.rename_edgeSetWeight
