import Graphes.GraphicTreeBases

/-! # The complementary rank identity from the dual tree bijection -/

namespace Theorie.Reseaux

variable {V U E : Type*} [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
  {G : Network V E} {D : Network U E}

/-- Complementation exchanges the bases of the full indexed sets. -/
theorem Network.IsIncidenceDual.edgeBasis_compl_iff
    (h : G.IsIncidenceDual D) (A : Finset E) :
    G.IsEdgeBasis A Finset.univ ↔ D.IsEdgeBasis Aᶜ Finset.univ := by
  obtain ⟨a⟩ := h.2.1.nonempty
  obtain ⟨b⟩ := h.2.2.1.nonempty
  have ha : ∀ v, G.Reaches v a := fun v =>
    (G.connectivityGraph_reachable v a).mp (h.2.1.preconnected v a)
  have hb : ∀ v, D.Reaches v b := fun v =>
    (D.connectivityGraph_reachable v b).mp (h.2.2.1.preconnected v b)
  rw [G.isEdgeBasis_univ_iff_mem_spanningTrees a ha,
    D.isEdgeBasis_univ_iff_mem_spanningTrees b hb]
  exact h.mem_spanningTrees_iff_compl a b A

omit [DecidableEq V] [DecidableEq U] [DecidableEq E] in
theorem Network.IsIncidenceDual.edgeRank_sum (h : G.IsIncidenceDual D) :
    G.edgeRank Finset.univ + D.edgeRank Finset.univ = Fintype.card E := by
  rw [G.edgeRank_univ,D.edgeRank_univ]
  exact h.rank_sum ℚ

/-- Extend a basis of S in D, then count the complementary basis of G
inside and outside S. -/
theorem Network.IsIncidenceDual.edgeRank_compl_le
    (h : G.IsIncidenceDual D) (S : Finset E) :
    D.edgeRank S + G.edgeRank Finset.univ ≤ S.card + G.edgeRank Sᶜ := by
  obtain ⟨B,hB⟩ := D.exists_edgeBasis S
  obtain ⟨J,hBJ,hJ⟩ := D.exists_edgeBasis_extension hB.2.1 (Finset.subset_univ B)
  have hC := (h.symm.edgeBasis_compl_iff J).mp hJ
  let P : Finset E := Jᶜ.filter (fun e => e ∈ S)
  let Q : Finset E := Jᶜ.filter (fun e => e ∉ S)
  have hP : B ∪ P ⊆ S := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact hB.1 he
    · exact (Finset.mem_filter.mp he).2
  have hd : Disjoint B P := by
    apply Finset.disjoint_left.mpr
    intro e he hep
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp hep).1) (hBJ he)
  have hcard := Finset.card_le_card hP
  rw [Finset.card_union_of_disjoint hd] at hcard
  have hQ : Q ⊆ Sᶜ := by
    intro e he
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp he).2
  have hQC : Q ⊆ Jᶜ := Finset.filter_subset _ _
  have hI : G.edgeRank Q = Q.card := hC.2.1.mono hQC
  have hQr := G.edgeRank_mono hQ
  have hpq : P.card + Q.card = (Jᶜ : Finset E).card :=
    Finset.card_filter_add_card_filter_not (s := Jᶜ) (fun e => e ∈ S)
  have hb := hB.card_eq_rank
  have hc := hC.card_eq_rank
  omega

/-- The dual rank identity, with no truncated subtraction on either side. -/
theorem Network.IsIncidenceDual.edgeRank_compl_add
    (h : G.IsIncidenceDual D) (S : Finset E) :
    D.edgeRank S + G.edgeRank Finset.univ = S.card + G.edgeRank Sᶜ := by
  have hle := h.edgeRank_compl_le S
  have hge := h.symm.edgeRank_compl_le Sᶜ
  rw [compl_compl,Finset.card_compl] at hge
  have ht := h.edgeRank_sum
  have hs := Finset.card_le_univ S
  omega

theorem Network.IsIncidenceDual.edgeRank_dual
    (h : G.IsIncidenceDual D) (S : Finset E) :
    D.edgeRank S = S.card + G.edgeRank Sᶜ - G.edgeRank Finset.univ := by
  have hh := h.edgeRank_compl_add S
  omega

theorem Network.IsIncidenceDual.dual_nullity_eq_corank
    (h : G.IsIncidenceDual D) (S : Finset E) :
    S.card - D.edgeRank S = G.edgeRank Finset.univ - G.edgeRank Sᶜ := by
  have hh := h.edgeRank_compl_add S
  omega

theorem Network.IsIncidenceDual.dual_corank_eq_nullity
    (h : G.IsIncidenceDual D) (S : Finset E) :
    D.edgeRank Finset.univ - D.edgeRank S = (Sᶜ : Finset E).card - G.edgeRank Sᶜ := by
  have hh := h.edgeRank_compl_add S
  have ht := h.edgeRank_sum
  have hs := Finset.card_le_univ S
  rw [Finset.card_compl]
  omega

#print axioms Network.IsIncidenceDual.edgeBasis_compl_iff
#print axioms Network.IsIncidenceDual.edgeRank_sum
#print axioms Network.IsIncidenceDual.edgeRank_compl_le
#print axioms Network.IsIncidenceDual.edgeRank_compl_add
#print axioms Network.IsIncidenceDual.edgeRank_dual
#print axioms Network.IsIncidenceDual.dual_nullity_eq_corank
#print axioms Network.IsIncidenceDual.dual_corank_eq_nullity

end Theorie.Reseaux
