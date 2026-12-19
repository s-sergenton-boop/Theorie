import Graphes.GraphicTreeBases
import Graphes.GraphicDeletion

/-! # Independent edge prescriptions and bridges in spanning trees -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- K3-K4. Independent families are exactly those contained in a spanning tree. -/
theorem Network.isEdgeIndependent_iff_exists_spanningTree_containing
    (G : Network V E) (g : V) (A : Finset E)
    (hg : ∀ v, G.Reaches v g) :
    G.IsEdgeIndependent A ↔ ∃ T ∈ G.spanningTrees g, A ⊆ T := by
  constructor
  · intro hA
    obtain ⟨T, hAT, hT⟩ := G.exists_edgeBasis_extension hA (Finset.subset_univ A)
    exact ⟨T, (G.isEdgeBasis_univ_iff_mem_spanningTrees g hg T).mp hT, hAT⟩
  · rintro ⟨T, hT, hAT⟩
    have hb := (G.isEdgeBasis_univ_iff_mem_spanningTrees g hg T).mpr hT
    exact hb.2.1.mono hAT

/-- K5. Every spanning tree contains each bridge of the full network. -/
theorem Network.mem_spanningTree_of_bridge
    (G : Network V E) (g : V) (e : E) (T : Finset E)
    (hg : ∀ v, G.Reaches v g) (hT : T ∈ G.spanningTrees g)
    (he : ¬ (G.deleteEdge e).Reaches (G.tail e) (G.head e)) :
    e ∈ T := by
  classical
  by_contra hn
  have hb := (G.isEdgeBasis_univ_iff_mem_spanningTrees g hg T).mpr hT
  have hs : T ⊆ Finset.univ.erase e := by
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hf), Finset.mem_univ f⟩
  have hm := G.edgeRank_mono hs
  have hr := G.edgeRank_erase_add_one_of_bridge (Finset.mem_univ e) he
  have ht := hb.2.2
  omega


end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.isEdgeIndependent_iff_exists_spanningTree_containing
#print axioms Theorie.Reseaux.Network.mem_spanningTree_of_bridge
