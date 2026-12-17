import Graphes.GraphicForests

/-! # Edge deletion and the rank of a single edge -/

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq E]

/-- Delete just the distinguished index, retaining all vertices. -/
def Network.deleteEdge [Fintype E] (G : Network V E) (e : E) :
    Network V ↥(Finset.univ.erase e : Finset E) :=
  G.restrictEdges (Finset.univ.erase e)

omit [DecidableEq E] in
theorem Network.reaches_empty_iff (G : Network V E) (a b : V) :
    (G.restrictEdges ∅).Reaches a b ↔ a = b := by
  constructor
  · intro h
    change Relation.ReflTransGen (G.restrictEdges ∅).Adj a b at h
    refine h.head_induction_on rfl ?_
    intro x y hxy _ _
    rcases hxy with ⟨f,_,_⟩ | ⟨f,_,_⟩
    · rcases f with ⟨i, hi⟩
      simp at hi
    · rcases f with ⟨i, hi⟩
      simp at hi
  · rintro rfl
    exact Relation.ReflTransGen.refl

variable [Fintype V]

theorem Network.edgeRank_singleton [DecidableEq V] (G : Network V E) (e : E) :
    G.edgeRank {e} = if G.tail e = G.head e then 0 else 1 := by
  classical
  by_cases h : G.tail e = G.head e
  · have hr := (G.edgeRank_insert_eq_iff_reaches ∅ e).mpr
      ((G.reaches_empty_iff _ _).mpr h)
    simpa [h] using hr
  · have hr := G.edgeRank_insert_eq_add_one_of_not_reaches ∅ e
      (fun hr => h ((G.reaches_empty_iff _ _).mp hr))
    simpa [h] using hr

theorem Network.edgeRank_erase_le (G : Network V E) (S : Finset E) (e : E) :
    G.edgeRank (S.erase e) ≤ G.edgeRank S :=
  G.edgeRank_mono (Finset.erase_subset e S)

theorem Network.edgeRank_le_erase_add_one (G : Network V E) (S : Finset E) (e : E) :
    G.edgeRank S ≤ G.edgeRank (S.erase e) + 1 := by
  by_cases he : e ∈ S
  · have h := G.edgeRank_insert_le (S.erase e) e
    rw [Finset.insert_erase he] at h
    exact h
  · rw [Finset.erase_eq_of_notMem he]
    omega

/-- Removal preserves rank exactly for a non-bridge of the restriction,
including a loop. -/
theorem Network.edgeRank_erase_eq_iff_reaches (G : Network V E) {S : Finset E}
    {e : E} (he : e ∈ S) :
    G.edgeRank (S.erase e) = G.edgeRank S ↔
      (G.restrictEdges (S.erase e)).Reaches (G.tail e) (G.head e) := by
  have h := G.edgeRank_insert_eq_iff_reaches (S.erase e) e
  rw [Finset.insert_erase he,eq_comm] at h
  exact h

theorem Network.edgeRank_erase_add_one_of_bridge (G : Network V E)
    {S : Finset E} {e : E} (he : e ∈ S)
    (h : ¬ (G.restrictEdges (S.erase e)).Reaches (G.tail e) (G.head e)) :
    G.edgeRank S = G.edgeRank (S.erase e) + 1 := by
  have hh := G.edgeRank_insert_eq_add_one_of_not_reaches (S.erase e) e h
  rwa [Finset.insert_erase he] at hh

#print axioms Network.deleteEdge
#print axioms Network.reaches_empty_iff
#print axioms Network.edgeRank_singleton
#print axioms Network.edgeRank_erase_le
#print axioms Network.edgeRank_le_erase_add_one
#print axioms Network.edgeRank_erase_eq_iff_reaches
#print axioms Network.edgeRank_erase_add_one_of_bridge

end Theorie.Reseaux
