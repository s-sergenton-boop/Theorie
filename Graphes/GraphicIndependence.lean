import Graphes.GraphicRank

/-! # Independent edge sets and nullity
These definitions retain edge multiplicities through the index type. -/

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Full column rank of the restriction. -/
def Network.IsEdgeIndependent (G : Network V E) (S : Finset E) : Prop :=
  G.edgeRank S = S.card

/-- Nullity of the indexed edge restriction. -/
noncomputable def Network.edgeNullity (G : Network V E) (S : Finset E) : ℕ :=
  S.card - G.edgeRank S

theorem Network.edgeRank_add_nullity (G : Network V E) (S : Finset E) :
    G.edgeRank S + G.edgeNullity S = S.card := by
  have h := G.edgeRank_le_card S
  unfold Network.edgeNullity
  omega

theorem Network.isEdgeIndependent_iff_nullity_zero (G : Network V E) (S : Finset E) :
    G.IsEdgeIndependent S ↔ G.edgeNullity S = 0 := by
  have h := G.edgeRank_add_nullity S
  unfold Network.IsEdgeIndependent
  omega

theorem Network.isEdgeIndependent_empty (G : Network V E) :
    G.IsEdgeIndependent ∅ := by
  simp [Network.IsEdgeIndependent]

variable [Fintype V]

theorem Network.edgeNullity_eq_finrank_cycleSpace (G : Network V E)
    (K : Type*) [Field K] (S : Finset E) :
    G.edgeNullity S = Module.finrank K ((G.restrictEdges S).cycleSpace K) := by
  simp only [(G.restrictEdges S).finrank_cycleSpace K, Network.edgeNullity,
    G.edgeRank_eq_card_sub_components, Fintype.card_coe]

/-- A set is independent exactly when there is no nonzero signed circulation,
over any field. -/
theorem Network.isEdgeIndependent_iff_cycleSpace_eq_bot (G : Network V E)
    (K : Type*) [Field K] (S : Finset E) :
    G.IsEdgeIndependent S ↔ (G.restrictEdges S).cycleSpace K = ⊥ := by
  rw [G.isEdgeIndependent_iff_nullity_zero, G.edgeNullity_eq_finrank_cycleSpace K,
    Submodule.finrank_eq_zero]

theorem Network.isEdgeIndependent_iff_card_sub_components (G : Network V E)
    (S : Finset E) :
    G.IsEdgeIndependent S ↔ S.card = Fintype.card V -
      Nat.card (G.restrictEdges S).connectivityGraph.ConnectedComponent := by
  rw [Network.IsEdgeIndependent, G.edgeRank_eq_card_sub_components, eq_comm]

variable [DecidableEq E]

/-- Adding at most |T| new columns raises rank by at most |T|. -/
theorem Network.edgeRank_union_le (G : Network V E) (S T : Finset E) :
    G.edgeRank (S ∪ T) ≤ G.edgeRank S + T.card := by
  have h := G.edgeRank_submodular S T
  have ht := G.edgeRank_le_card T
  omega

theorem Network.edgeRank_insert_le (G : Network V E) (S : Finset E) (e : E) :
    G.edgeRank (insert e S) ≤ G.edgeRank S + 1 := by
  have h := G.edgeRank_union_le S {e}
  have he : S ∪ {e} = insert e S := by
    ext x
    simp
  rw [he] at h
  simpa using h

theorem Network.IsEdgeIndependent.mono {G : Network V E} {S T : Finset E}
    (hT : G.IsEdgeIndependent T) (hST : S ⊆ T) : G.IsEdgeIndependent S := by
  have hun : S ∪ (T \ S) = T := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hs | ⟨ht,_⟩)
      · exact hST hs
      · exact ht
    · intro ht
      by_cases hs : e ∈ S
      · exact Or.inl hs
      · exact Or.inr ⟨ht,hs⟩
  have h := G.edgeRank_union_le S (T \ S)
  rw [hun, Finset.card_sdiff_of_subset hST] at h
  have hs := G.edgeRank_le_card S
  have hc := Finset.card_le_card hST
  unfold Network.IsEdgeIndependent at *
  omega

#print axioms Network.IsEdgeIndependent
#print axioms Network.edgeNullity
#print axioms Network.edgeRank_add_nullity
#print axioms Network.isEdgeIndependent_iff_nullity_zero
#print axioms Network.isEdgeIndependent_empty
#print axioms Network.edgeNullity_eq_finrank_cycleSpace
#print axioms Network.isEdgeIndependent_iff_cycleSpace_eq_bot
#print axioms Network.isEdgeIndependent_iff_card_sub_components
#print axioms Network.edgeRank_union_le
#print axioms Network.edgeRank_insert_le
#print axioms Network.IsEdgeIndependent.mono

end Theorie.Reseaux
