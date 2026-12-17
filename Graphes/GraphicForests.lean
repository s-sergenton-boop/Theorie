import Graphes.GraphicBasisExtension
import Graphes.GraphicRankConnectivity

/-! # Independent sets are precisely forests on the indexed edges -/

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq E]

/-- Every retained edge is a bridge of the restriction. In particular
a loop is excluded and parallel edges cannot both be retained. -/
def Network.IsEdgeForest (G : Network V E) (S : Finset E) : Prop :=
  ∀ e ∈ S, ¬ (G.restrictEdges (S.erase e)).Reaches (G.tail e) (G.head e)

theorem Network.isEdgeIndependent_iff_forest (G : Network V E) (S : Finset E) :
    G.IsEdgeIndependent S ↔ G.IsEdgeForest S := by
  constructor
  · intro hI e he hr
    have hh := (G.edgeRank_insert_eq_iff_reaches (S.erase e) e).mpr hr
    rw [Finset.insert_erase he] at hh
    have heI := hI.mono (Finset.erase_subset e S)
    unfold Network.IsEdgeIndependent at hI heI
    rw [Finset.card_erase_of_mem he] at heI
    have hp := Finset.card_pos.mpr ⟨e,he⟩
    omega
  · intro hF
    obtain ⟨B,hB⟩ := G.exists_edgeBasis S
    have hr := (G.edgeRank_eq_iff_reaches hB.1).mp hB.2.2
    have hSB : S ⊆ B := by
      intro e he
      by_contra hn
      have hBE : B ⊆ S.erase e := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun heq => hn (by simpa only [heq] using hx),hB.1 hx⟩
      have hpath : (G.restrictEdges S).Reaches (G.tail e) (G.head e) :=
        Relation.ReflTransGen.single (Or.inl ⟨⟨e,he⟩,rfl,rfl⟩)
      exact hF e he (G.reaches_restrictEdges_mono hBE (hr _ _ hpath))
    have hEq : B = S := by
      ext x
      exact ⟨fun hx => hB.1 hx,fun hx => hSB hx⟩
    simpa only [hEq] using hB.2.1

theorem Network.isEdgeBasis_iff_spanningForest (G : Network V E) (B S : Finset E) :
    G.IsEdgeBasis B S ↔ B ⊆ S ∧ G.IsEdgeForest B ∧
      ∀ a b : V, (G.restrictEdges S).Reaches a b → (G.restrictEdges B).Reaches a b := by
  constructor
  · intro h
    exact ⟨h.1,(G.isEdgeIndependent_iff_forest B).mp h.2.1,
      (G.edgeRank_eq_iff_reaches h.1).mp h.2.2⟩
  · rintro ⟨hsub,hF,hr⟩
    exact ⟨hsub,(G.isEdgeIndependent_iff_forest B).mpr hF,
      (G.edgeRank_eq_iff_reaches hsub).mpr hr⟩

theorem Network.exists_spanningEdgeForest (G : Network V E) (S : Finset E) :
    ∃ B, B ⊆ S ∧ G.IsEdgeForest B ∧ B.card = G.edgeRank S ∧
      ∀ a b : V, (G.restrictEdges S).Reaches a b → (G.restrictEdges B).Reaches a b := by
  obtain ⟨B,hB⟩ := G.exists_edgeBasis S
  exact ⟨B,hB.1,(G.isEdgeIndependent_iff_forest B).mp hB.2.1,hB.card_eq_rank,
    (G.edgeRank_eq_iff_reaches hB.1).mp hB.2.2⟩

theorem Network.not_isEdgeIndependent_of_loop (G : Network V E)
    {S : Finset E} {e : E} (he : e ∈ S) (hl : G.tail e = G.head e) :
    ¬ G.IsEdgeIndependent S := by
  intro h
  apply (G.isEdgeIndependent_iff_forest S).mp h e he
  rw [hl]
  exact Relation.ReflTransGen.refl

theorem Network.not_isEdgeIndependent_of_parallel (G : Network V E)
    {S : Finset E} {e f : E} (he : e ∈ S) (hf : f ∈ S) (hne : f ≠ e)
    (hp : (G.tail f = G.tail e ∧ G.head f = G.head e) ∨
      (G.tail f = G.head e ∧ G.head f = G.tail e)) :
    ¬ G.IsEdgeIndependent S := by
  intro h
  apply (G.isEdgeIndependent_iff_forest S).mp h e he
  have hmem : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hne,hf⟩
  rcases hp with ⟨ht,hh⟩ | ⟨ht,hh⟩
  · exact Relation.ReflTransGen.single (Or.inl ⟨⟨f,hmem⟩,ht,hh⟩)
  · exact Relation.ReflTransGen.single (Or.inr ⟨⟨f,hmem⟩,ht,hh⟩)

#print axioms Network.IsEdgeForest
#print axioms Network.isEdgeIndependent_iff_forest
#print axioms Network.isEdgeBasis_iff_spanningForest
#print axioms Network.exists_spanningEdgeForest
#print axioms Network.not_isEdgeIndependent_of_loop
#print axioms Network.not_isEdgeIndependent_of_parallel

end Theorie.Reseaux
