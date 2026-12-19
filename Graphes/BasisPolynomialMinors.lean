import Graphes.BasisPolynomial
import Graphes.EdgeBasisMinors
import Fondations.EdgeSetMonomialTransport

/-! # Deletion-contraction of the graphic basis polynomial — IX.J.2 -/

open scoped BigOperators

namespace Theorie.Reseaux

variable {V E : Type*}

theorem Network.basisPolynomial_restrictEdges_rename [DecidableEq E]
    (G : Network V E) (A : Finset E) :
    MvPolynomial.rename (Subtype.val : ↥A → E)
      ((G.restrictEdges A).basisPolynomial Finset.univ) =
      G.basisPolynomial A := by
  classical
  unfold Network.basisPolynomial
  rw [map_sum]
  refine Finset.sum_bij (fun T _ => T.map (retainedEdgeEmbedding A)) ?_ ?_ ?_ ?_
  · intro T hT
    apply (G.mem_edgeBases _ _).mpr
    exact (G.restrictEdges_isEdgeBasis_iff A T).mp
      (((G.restrictEdges A).mem_edgeBases _ _).mp hT)
  · intro T _ U _ h
    exact (Finset.mapEmbedding (retainedEdgeEmbedding A)).injective h
  · intro T hT
    have hb := (G.mem_edgeBases T A).mp hT
    obtain ⟨U, hU⟩ := exists_retainedEdgeEmbedding_map A T hb.1
    refine ⟨U, ?_, hU⟩
    apply ((G.restrictEdges A).mem_edgeBases _ _).mpr
    apply (G.restrictEdges_isEdgeBasis_iff A U).mpr
    rwa [hU]
  · intro T _
    exact rename_edgeSetWeight A T

section Minors

variable [Fintype E] [DecidableEq E]

theorem Network.basisPolynomial_deleteEdge_rename
    (G : Network V E) (e : E)
    (hr : G.edgeRank (Finset.univ.erase e) = G.edgeRank Finset.univ) :
    MvPolynomial.rename (Subtype.val : ↥(Finset.univ.erase e : Finset E) → E)
      ((G.deleteEdge e).basisPolynomial Finset.univ) =
      ∑ T ∈ (G.edgeBases Finset.univ).filter (fun T => e ∉ T),
        edgeSetWeight MvPolynomial.X T := by
  classical
  unfold Network.basisPolynomial
  rw [map_sum]
  refine Finset.sum_bij (fun T _ => T.map (retainedEdgeEmbedding (Finset.univ.erase e))) ?_ ?_ ?_ ?_
  · intro T hT
    apply Finset.mem_filter.mpr
    exact ⟨(G.mem_edgeBases _ _).mpr ((G.deleteEdge_isEdgeBasis_iff e hr T).mp
      (((G.deleteEdge e).mem_edgeBases _ _).mp hT)),
      retainedEdgeEmbedding_map_notMem e T⟩
  · intro T _ U _ h
    exact (Finset.mapEmbedding (retainedEdgeEmbedding (Finset.univ.erase e))).injective h
  · intro T hT
    obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hT
    have hs : T ⊆ Finset.univ.erase e := by
      intro f hf
      exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hf), Finset.mem_univ _⟩
    obtain ⟨U, hU⟩ := exists_retainedEdgeEmbedding_map _ T hs
    refine ⟨U, ?_, hU⟩
    apply ((G.deleteEdge e).mem_edgeBases _ _).mpr
    apply (G.deleteEdge_isEdgeBasis_iff e hr U).mpr
    rw [hU]
    exact (G.mem_edgeBases _ _).mp hb
  · intro T _
    exact rename_edgeSetWeight _ T

variable [Fintype V] [DecidableEq V]

theorem Network.basisPolynomial_contractEdge_rename
    (G : Network V E) (e : E) (hl : G.tail e ≠ G.head e) :
    MvPolynomial.X e *
      MvPolynomial.rename (Subtype.val : ↥(Finset.univ.erase e : Finset E) → E)
        ((G.contractEdge e).basisPolynomial Finset.univ) =
      ∑ T ∈ (G.edgeBases Finset.univ).filter (fun T => e ∈ T),
        edgeSetWeight MvPolynomial.X T := by
  classical
  unfold Network.basisPolynomial
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun T _ => insert e (T.map (retainedEdgeEmbedding (Finset.univ.erase e)))) ?_ ?_ ?_ ?_
  · intro T hT
    apply Finset.mem_filter.mpr
    exact ⟨(G.mem_edgeBases _ _).mpr ((G.contractEdge_isEdgeBasis_iff e hl T).mp
      (((G.contractEdge e).mem_edgeBases _ _).mp hT)), Finset.mem_insert_self _ _⟩
  · intro T _ U _ h
    have hh := congrArg (fun S : Finset E => S.erase e) h
    rw [Finset.erase_insert (retainedEdgeEmbedding_map_notMem e T),
      Finset.erase_insert (retainedEdgeEmbedding_map_notMem e U)] at hh
    exact (Finset.mapEmbedding (retainedEdgeEmbedding (Finset.univ.erase e))).injective hh
  · intro T hT
    obtain ⟨hb, he⟩ := Finset.mem_filter.mp hT
    have hs : T.erase e ⊆ Finset.univ.erase e := by
      intro f hf
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hf).1, Finset.mem_univ _⟩
    obtain ⟨U, hU⟩ := exists_retainedEdgeEmbedding_map _ (T.erase e) hs
    have hh : insert e (U.map (retainedEdgeEmbedding (Finset.univ.erase e))) = T := by
      rw [hU, Finset.insert_erase he]
    refine ⟨U, ?_, hh⟩
    apply ((G.contractEdge e).mem_edgeBases _ _).mpr
    apply (G.contractEdge_isEdgeBasis_iff e hl U).mpr
    rw [hh]
    exact (G.mem_edgeBases _ _).mp hb
  · intro T _
    rw [rename_edgeSetWeight, edgeSetWeight_insert _ _ _ (retainedEdgeEmbedding_map_notMem e T)]

/-- E6. Deletion-contraction at an ordinary indexed edge. -/
theorem Network.basisPolynomial_ordinary
    (G : Network V E) (e : E) (hl : G.tail e ≠ G.head e)
    (hb : (G.deleteEdge e).Reaches (G.tail e) (G.head e)) :
    G.basisPolynomial Finset.univ =
      MvPolynomial.rename (Subtype.val : ↥(Finset.univ.erase e : Finset E) → E)
        ((G.deleteEdge e).basisPolynomial Finset.univ) +
      MvPolynomial.X e * MvPolynomial.rename
        (Subtype.val : ↥(Finset.univ.erase e : Finset E) → E)
        ((G.contractEdge e).basisPolynomial Finset.univ) := by
  classical
  have hr := (G.edgeRank_erase_eq_iff_reaches (Finset.mem_univ e)).mpr hb
  rw [G.basisPolynomial_deleteEdge_rename e hr, G.basisPolynomial_contractEdge_rename e hl]
  unfold Network.basisPolynomial
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not (G.edgeBases Finset.univ)
    (fun T => e ∈ T) (edgeSetWeight MvPolynomial.X)).symm

omit [DecidableEq V] in
/-- E6. A loop contributes no variable to the basis polynomial. -/
theorem Network.basisPolynomial_loop
    (G : Network V E) (e : E) (hl : G.tail e = G.head e) :
    G.basisPolynomial Finset.univ =
      MvPolynomial.rename (Subtype.val : ↥(Finset.univ.erase e : Finset E) → E)
        ((G.deleteEdge e).basisPolynomial Finset.univ) := by
  classical
  have hb : (G.deleteEdge e).Reaches (G.tail e) (G.head e) := by
    rw [hl]
    exact Relation.ReflTransGen.refl
  have hr := (G.edgeRank_erase_eq_iff_reaches (Finset.mem_univ e)).mpr hb
  rw [G.basisPolynomial_deleteEdge_rename e hr]
  unfold Network.basisPolynomial
  have hf : (G.edgeBases Finset.univ).filter (fun T => e ∉ T) =
      G.edgeBases Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro T hT
    exact G.isEdgeBasis_notMem_of_loop _ T e ((G.mem_edgeBases _ _).mp hT) hl
  rw [hf]

/-- E6. A coloop contributes exactly its variable times the contraction polynomial. -/
theorem Network.basisPolynomial_bridge
    (G : Network V E) (e : E)
    (hb : ¬ (G.deleteEdge e).Reaches (G.tail e) (G.head e)) :
    G.basisPolynomial Finset.univ =
      MvPolynomial.X e * MvPolynomial.rename
        (Subtype.val : ↥(Finset.univ.erase e : Finset E) → E)
        ((G.contractEdge e).basisPolynomial Finset.univ) := by
  classical
  have hl : G.tail e ≠ G.head e := by
    intro h
    apply hb
    rw [h]
    exact Relation.ReflTransGen.refl
  have hr := G.edgeRank_erase_add_one_of_bridge (Finset.mem_univ e) hb
  rw [G.basisPolynomial_contractEdge_rename e hl]
  unfold Network.basisPolynomial
  have hf : (G.edgeBases Finset.univ).filter (fun T => e ∈ T) =
      G.edgeBases Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro T hT
    exact G.isEdgeBasis_mem_of_coloop _ T e ((G.mem_edgeBases _ _).mp hT) (by omega)
  rw [hf]

end Minors

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.basisPolynomial_restrictEdges_rename
#print axioms Theorie.Reseaux.Network.basisPolynomial_deleteEdge_rename
#print axioms Theorie.Reseaux.Network.basisPolynomial_contractEdge_rename
#print axioms Theorie.Reseaux.Network.basisPolynomial_ordinary
#print axioms Theorie.Reseaux.Network.basisPolynomial_loop
#print axioms Theorie.Reseaux.Network.basisPolynomial_bridge
