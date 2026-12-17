import Reseaux.GroupesCritiques.CriticalLaplacianTransport
import Reseaux.GroupesCritiques.CommonPolarQuotient

/-! # Polar duality along a signed permutation of edges -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V U E F : Type*}

/-- Pull the edge labels back along a bijection. -/
def Network.reindexEdges (G : Network V F) (e : E ≃ F) : Network V E where
  tail i := G.tail (e i)
  head i := G.head (e i)

theorem Network.reindexEdges_incidence (G : Network V F) (e : E ≃ F)
    (R : Type*) [Ring R] (v : V) (i : E) :
    (G.reindexEdges e).incidence R v i = G.incidence R v (e i) := by
  rfl

theorem Network.reindexEdges_laplacian_int [Fintype E] [Fintype F]
    (G : Network V F) (e : E ≃ F) :
    (G.reindexEdges e).laplacian ℤ = G.laplacian ℤ := by
  ext v w
  simp only [Network.laplacian, Matrix.mul_apply, Matrix.transpose_apply,
    G.reindexEdges_incidence]
  exact Equiv.sum_comp e (fun i => G.incidence ℤ v i * G.incidence ℤ w i)

variable [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype E] [Fintype F]

noncomputable def Network.reindexEdgesPolarQuotientEquiv
    (G : Network V F) (e : E ≃ F) (a b : V) :
    (G.reindexEdges e).PolarQuotient a b ≃ₗ[ℤ] G.PolarQuotient a b :=
  (G.reindexEdges e).polarQuotientEquivOfLaplacianEq G a b (G.reindexEdges_laplacian_int e)

/-- An arbitrary signed identification of the completed edges, preserving
the polar edge label, suffices for the equivalence of original quotients. -/
noncomputable def Network.commonPolarQuotientEquivSigned
    (G : Network V E) (D : Network U F) (a b : V) (c d : U)
    (e : Option E ≃ Option F) (he : e none = none) (m : Option E → Bool)
    (h : (G.addPolarEdge a b).IsIncidenceDual
      (((D.addPolarEdge d c).reindexEdges e).reorient m)) :
    G.PolarQuotient a b ≃ₗ[ℤ] D.PolarQuotient c d := by
  let K := ((D.addPolarEdge d c).reindexEdges e).reorient m
  have hK : (K.tail none = c ∧ K.head none = d) ∨
      (K.tail none = d ∧ K.head none = c) := by
    cases hm : m none
    · exact Or.inr ⟨by simp [K, Network.reorient, Network.reindexEdges, he, hm, Network.addPolarEdge],
        by simp [K, Network.reorient, Network.reindexEdges, he, hm, Network.addPolarEdge]⟩
    · exact Or.inl ⟨by simp [K, Network.reorient, Network.reindexEdges, he, hm, Network.addPolarEdge],
        by simp [K, Network.reorient, Network.reindexEdges, he, hm, Network.addPolarEdge]⟩
  have hL : K.laplacian ℤ = (D.addPolarEdge d c).laplacian ℤ :=
    (((D.addPolarEdge d c).reindexEdges e).reorient_laplacian_int m).trans
      ((D.addPolarEdge d c).reindexEdges_laplacian_int e)
  exact (G.polarQuotientCompletionEquiv a b).trans
    ((h.polarQuotientEquiv a b c d none (Or.inl ⟨rfl,rfl⟩) hK).trans
      ((K.polarQuotientEquivOfLaplacianEq (D.addPolarEdge d c) c d hL).trans
        (D.polarQuotientReverseCompletionEquiv c d).symm))

#print axioms Network.reindexEdges
#print axioms Network.reindexEdges_incidence
#print axioms Network.reindexEdges_laplacian_int
#print axioms Network.reindexEdgesPolarQuotientEquiv
#print axioms Network.commonPolarQuotientEquivSigned

end Theorie.Reseaux
