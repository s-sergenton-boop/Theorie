import Graphes.GraphicTreeBases

namespace Theorie.Reseaux
universe u v w
section OrthogonalTreeCotree
variable {V : Type u} {U : Type v} {E : Type w}
variable [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [Fintype E] [DecidableEq E]
theorem Network.IncidenceOrthogonal.exists_cotree (G : Network V E) (D : Network U E)
    (horth : G.IncidenceOrthogonal D) (a : V) (b : U)
    (hD : ∀ v : U, D.Reaches v b)
    (T : Finset E) (hT : T ∈ G.spanningTrees a) :
    ∃ C : Finset E, C ∈ D.spanningTrees b ∧ Disjoint T C := by
  classical
  have hr := Network.IncidenceOrthogonal.treeComplement_reaches G D horth a b hD T hT
  obtain ⟨C, hC⟩ := D.exists_edgeBasis Tᶜ
  have hc := (D.edgeRank_eq_iff_reaches hC.1).mp hC.2.2
  have hcard := hC.card_eq_rank.trans (D.edgeRank_eq_card_sub_one_of_reaches Tᶜ b hr)
  refine ⟨C, (D.mem_spanningTrees_iff_reaches_card b C).mpr ⟨fun v => hc v b (hr v), hcard⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro e heT heC
  exact (Finset.mem_compl.mp (hC.1 heC)) heT

theorem Network.IncidenceOrthogonal.exists_treeCotree (G : Network V E) (D : Network U E)
    (horth : G.IncidenceOrthogonal D) (a : V) (b : U)
    (hG : ∀ v : V, G.Reaches v a) (hD : ∀ v : U, D.Reaches v b) :
    ∃ T C : Finset E, T ∈ G.spanningTrees a ∧ C ∈ D.spanningTrees b ∧ Disjoint T C := by
  obtain ⟨T, hT⟩ := Network.exists_spanningTree_of_reaches G a hG
  obtain ⟨C, hC, hd⟩ := Network.IncidenceOrthogonal.exists_cotree G D horth a b hD T hT
  exact ⟨T, C, hT, hC, hd⟩

end OrthogonalTreeCotree
end Theorie.Reseaux
