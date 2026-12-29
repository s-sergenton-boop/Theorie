import Graphes.GraphicForests
import Graphes.TreeDuality

/-! # Graphic bases recover the existing spanning-tree family -/

namespace Theorie.Reseaux

variable {V E : Type*}

/-- The finite family of bases of a prescribed edge set. -/
noncomputable def Network.edgeBases (G : Network V E) (S : Finset E) : Finset (Finset E) := by
  classical
  exact S.powerset.filter (fun B => G.IsEdgeBasis B S)

theorem Network.mem_edgeBases (G : Network V E) (B S : Finset E) :
    B ∈ G.edgeBases S ↔ G.IsEdgeBasis B S := by
  classical
  simp only [Network.edgeBases,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

variable [Fintype V]

theorem Network.edgeRank_eq_card_sub_one_of_reaches (G : Network V E)
    (S : Finset E) (a : V) (hr : ∀ v, (G.restrictEdges S).Reaches v a) :
    G.edgeRank S = Fintype.card V - 1 := by
  let K := G.restrictEdges S
  have hp : K.connectivityGraph.Preconnected := by
    intro x y
    exact (K.connectivityGraph_reachable x y).mpr
      ((hr x).trans (K.reaches_reverse_path (hr y)))
  have hcomp : Nat.card K.connectivityGraph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨hp.subsingleton_connectedComponent,⟨K.connectivityGraph.connectedComponentMk a⟩⟩
  rw [G.edgeRank_eq_card_sub_components]
  change Nat.card (G.restrictEdges S).connectivityGraph.ConnectedComponent = 1 at hcomp
  rw [hcomp]

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem Network.isEdgeBasis_univ_iff_mem_spanningTrees (G : Network V E)
    (a : V) (hG : ∀ v, G.Reaches v a) (S : Finset E) :
    G.IsEdgeBasis S Finset.univ ↔ S ∈ G.spanningTrees a := by
  have hu : ∀ v, (G.restrictEdges Finset.univ).Reaches v a := by
    intro v
    apply G.reaches_transfer_of_edgePaths (G.restrictEdges Finset.univ) _ (hG v)
    intro e
    exact Relation.ReflTransGen.single (Or.inl ⟨⟨e,Finset.mem_univ _⟩,rfl,rfl⟩)
  have hru := G.edgeRank_eq_card_sub_one_of_reaches Finset.univ a hu
  rw [G.mem_spanningTrees_iff_reaches_card]
  constructor
  · intro hB
    have hr := (G.edgeRank_eq_iff_reaches hB.1).mp hB.2.2
    exact ⟨fun v => hr v a (hu v),hB.card_eq_rank.trans hru⟩
  · rintro ⟨hr,hcard⟩
    have hRank := G.edgeRank_eq_card_sub_one_of_reaches S a hr
    exact ⟨Finset.subset_univ S,hRank.trans hcard.symm,hRank.trans hru.symm⟩

/-- On a connected graph, the bases and the certified trees coincide. -/
theorem Network.edgeBases_univ_eq_spanningTrees (G : Network V E)
    (a : V) (hG : ∀ v, G.Reaches v a) :
    G.edgeBases Finset.univ = G.spanningTrees a := by
  ext S
  rw [G.mem_edgeBases,G.isEdgeBasis_univ_iff_mem_spanningTrees a hG]

theorem Network.card_edgeBases_univ_eq_tree_count (G : Network V E)
    (a : V) (hG : ∀ v, G.Reaches v a) :
    (G.edgeBases Finset.univ).card = (G.spanningTrees a).card := by
  rw [G.edgeBases_univ_eq_spanningTrees a hG]

#print axioms Network.edgeRank_eq_card_sub_one_of_reaches
#print axioms Network.isEdgeBasis_univ_iff_mem_spanningTrees
#print axioms Network.edgeBases
#print axioms Network.mem_edgeBases
#print axioms Network.edgeBases_univ_eq_spanningTrees
#print axioms Network.card_edgeBases_univ_eq_tree_count

end Theorie.Reseaux

namespace Theorie.Reseaux
universe u w
section ConnectedSpanningTree
variable {V : Type u} {E : Type w}
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
theorem Network.exists_spanningTree_of_reaches (G : Network V E)
    (a : V) (hG : ∀ v : V, G.Reaches v a) :
    ∃ T : Finset E, T ∈ G.spanningTrees a := by
  obtain ⟨T, hT⟩ := G.exists_edgeBasis Finset.univ
  exact ⟨T, (G.isEdgeBasis_univ_iff_mem_spanningTrees a hG T).mp hT⟩

end ConnectedSpanningTree
end Theorie.Reseaux
