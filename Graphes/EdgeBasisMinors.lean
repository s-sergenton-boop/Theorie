import Graphes.TutteMinors
import Fondations.RetainedEdgeTransport

/-! # Graphic bases of actual minors — IX.J.2 -/

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Bases of an actual restriction correspond to bases on the retained labels. -/
theorem Network.restrictEdges_isEdgeBasis_iff [DecidableEq E]
    (G : Network V E) (A : Finset E) (T : Finset ↥A) :
    (G.restrictEdges A).IsEdgeBasis T Finset.univ ↔
      G.IsEdgeBasis (T.map (retainedEdgeEmbedding A)) A := by
  have hr : (G.restrictEdges A).edgeRank T =
      G.edgeRank (T.map (retainedEdgeEmbedding A)) := by
    rw [Finset.map_eq_image, G.edgeRank_restrictEdges]
    rfl
  rw [(G.restrictEdges A).isEdgeBasis_iff_card, G.isEdgeBasis_iff_card]
  simp only [Finset.subset_univ, true_and, Finset.card_map,
    G.edgeRank_restrictEdges_univ, Network.IsEdgeIndependent, hr]
  exact ⟨fun h => ⟨retainedEdgeEmbedding_map_subset A T, h⟩, fun h => h.2⟩

section Minors

variable [Fintype E] [DecidableEq E]

/-- Deletion preserves precisely the bases avoiding the removed edge when rank is preserved. -/
theorem Network.deleteEdge_isEdgeBasis_iff
    (G : Network V E) (e : E)
    (hr : G.edgeRank (Finset.univ.erase e) = G.edgeRank Finset.univ)
    (T : Finset ↥(Finset.univ.erase e : Finset E)) :
    (G.deleteEdge e).IsEdgeBasis T Finset.univ ↔
      G.IsEdgeBasis (T.map (retainedEdgeEmbedding (Finset.univ.erase e)))
        Finset.univ := by
  change (G.restrictEdges (Finset.univ.erase e)).IsEdgeBasis T Finset.univ ↔ _
  rw [G.restrictEdges_isEdgeBasis_iff, G.isEdgeBasis_iff_card,
    G.isEdgeBasis_iff_card, hr]
  simp only [Finset.subset_univ, true_and]
  exact ⟨fun h => h.2, fun h =>
    ⟨retainedEdgeEmbedding_map_subset _ T, h⟩⟩

/-- Bases of the actual contraction lift by reinserting the contracted non-loop. -/
theorem Network.contractEdge_isEdgeBasis_iff [Fintype V] [DecidableEq V]
    (G : Network V E) (e : E) (hl : G.tail e ≠ G.head e)
    (T : Finset ↥(Finset.univ.erase e : Finset E)) :
    (G.contractEdge e).IsEdgeBasis T Finset.univ ↔
      G.IsEdgeBasis (insert e (T.map (retainedEdgeEmbedding (Finset.univ.erase e))))
        Finset.univ := by
  have h1 : G.edgeRank {e} = 1 := by rw [G.edgeRank_singleton, ite_eq_right hl]
  have ht := G.contractEdge_rank e T
  rw [h1] at ht
  have hm : T.map (retainedEdgeEmbedding (Finset.univ.erase e)) = T.image Subtype.val := by
    rw [Finset.map_eq_image]
    rfl
  rw [← hm] at ht
  have hu := G.contractEdge_rank_univ e
  rw [h1] at hu
  have hn := retainedEdgeEmbedding_map_notMem e T
  rw [(G.contractEdge e).isEdgeBasis_iff_card, G.isEdgeBasis_iff_card]
  simp only [Finset.subset_univ, true_and, Network.IsEdgeIndependent,
    Finset.card_insert_of_notMem hn, Finset.card_map]
  constructor <;> intro h <;> constructor <;> omega

end Minors

/-- No basis contains a loop. -/
theorem Network.isEdgeBasis_notMem_of_loop [Fintype V] [DecidableEq E]
    (G : Network V E) (A T : Finset E) (e : E)
    (hT : G.IsEdgeBasis T A) (hl : G.tail e = G.head e) : e ∉ T := by
  intro he
  exact G.not_isEdgeIndependent_of_loop he hl hT.2.1

/-- Every basis contains an edge whose deletion lowers the rank. -/
theorem Network.isEdgeBasis_mem_of_coloop [Fintype V] [DecidableEq E]
    (G : Network V E) (A T : Finset E) (e : E)
    (hT : G.IsEdgeBasis T A)
    (hr : G.edgeRank (A.erase e) < G.edgeRank A) : e ∈ T := by
  by_contra hn
  have hs : T ⊆ A.erase e := by
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hf), hT.1 hf⟩
  have hm := G.edgeRank_mono hs
  have hb := hT.2.2
  omega

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.restrictEdges_isEdgeBasis_iff
#print axioms Theorie.Reseaux.Network.deleteEdge_isEdgeBasis_iff
#print axioms Theorie.Reseaux.Network.contractEdge_isEdgeBasis_iff
#print axioms Theorie.Reseaux.Network.isEdgeBasis_notMem_of_loop
#print axioms Theorie.Reseaux.Network.isEdgeBasis_mem_of_coloop
