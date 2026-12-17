import Reseaux.TriangleExclusion

/-! # The cut separating two adjacent poles from all other vertices -/

open scoped Classical

namespace Theorie.Reseaux
variable {V E : Type*} [Fintype E] (G : Network V E)
    (hl : ∀ i, G.tail i ≠ G.head i)

include hl in
/-- The cut of the complement of two distinct vertices consists of
edges incident to exactly one of them, including in a multigraph. -/
theorem Network.mem_compl_pair_cut (a b : V) (hab : a ≠ b) (i : E) :
    i ∈ G.cutEdges (({a, b} : Set V)ᶜ) ↔
      (i ∈ G.cutEdges {a} ∧ i ∉ G.cutEdges {b}) ∨
      (i ∈ G.cutEdges {b} ∧ i ∉ G.cutEdges {a}) := by
  simp only [G.mem_cutEdges, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h := hl i
  grind

include hl in
/-- For distinct vertices an edge incident to both is their unordered pair. -/
theorem Network.mem_both_pole_cuts (a b : V) (hab : a ≠ b) (i : E) :
    i ∈ G.cutEdges {a} ∧ i ∈ G.cutEdges {b} ↔ G.edgePair i = s(a, b) := by
  rw [G.mem_singleton_cut_iff hl a i, G.mem_singleton_cut_iff hl b i]
  unfold Network.edgePair
  rw [Sym2.eq_iff]
  grind

variable [Fintype V]

/-- The degree sum counts the internal edge twice and the cut edges once. -/
theorem Network.card_compl_pair_cut_add_two (hinj : Function.Injective G.edgePair)
    (a b : V) (hadj : (G.simpleSupport hl).Adj a b) :
    (G.cutEdges (({a, b} : Set V)ᶜ)).card + 2 =
      (G.simpleSupport hl).degree a + (G.simpleSupport hl).degree b := by
  have hab := hadj.ne
  have hex : ∃ e, G.edgePair e = s(a, b) := by
    change G.Adj a b at hadj
    rcases hadj with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
    · exact ⟨e, by unfold Network.edgePair; rw [ht, hh]⟩
    · exact ⟨e, by unfold Network.edgePair; rw [ht, hh]; exact Sym2.eq_swap⟩
  obtain ⟨e, he⟩ := hex
  have both (i : E) : i ∈ G.cutEdges {a} ∧ i ∈ G.cutEdges {b} ↔ i = e := by
    rw [G.mem_both_pole_cuts hl a b hab i, ← he]
    exact hinj.eq_iff
  obtain ⟨ha, hb⟩ := (both e).mpr rfl
  have hc : G.cutEdges (({a, b} : Set V)ᶜ) =
      (G.cutEdges {a}).erase e ∪ (G.cutEdges {b}).erase e := by
    ext i
    rw [G.mem_compl_pair_cut hl a b hab i, Finset.mem_union, Finset.mem_erase,
      Finset.mem_erase]
    have h := both i
    simp only [ne_eq]
    tauto
  have hd : Disjoint ((G.cutEdges {a}).erase e) ((G.cutEdges {b}).erase e) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨hne, hia⟩ := Finset.mem_erase.mp hi
    exact hne ((both i).mp ⟨hia, (Finset.mem_erase.mp hj).2⟩)
  have pa := Finset.card_pos.mpr (show (G.cutEdges {a}).Nonempty from ⟨e, ha⟩)
  have pb := Finset.card_pos.mpr (show (G.cutEdges {b}).Nonempty from ⟨e, hb⟩)
  rw [hc, Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem ha,
    Finset.card_erase_of_mem hb, ← G.card_singleton_cut_eq_degree hl hinj a,
    ← G.card_singleton_cut_eq_degree hl hinj b]
  omega

/-- Two degree-two poles cannot be adjacent. No connectedness hypothesis
or restriction on the number of isolated vertices is needed. -/
theorem Network.not_adj_degree_two_poles (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (ha : (G.simpleSupport hl).degree a = 2)
    (hb : (G.simpleSupport hl).degree b = 2) :
    ¬ (G.simpleSupport hl).Adj a b := by
  intro hadj
  have h := G.card_compl_pair_cut_add_two hl (G.edgePair_injective_of_abs_current hi) a b hadj
  rw [ha, hb] at h
  have hpos : 0 < (G.cutEdges (({a, b} : Set V)ᶜ)).card := by omega
  have hmin := G.three_le_card_cutEdges_of_flow (j := G.current u)
    (S := ({a, b} : Set V)ᶜ) (by rw [G.incidence_current_divergence]; exact hu)
    (Finset.card_pos.mp hpos) (fun i _ => hnz i) hi.injOn
  omega

/-- All the size and degree information needed for the eight-edge case. -/
theorem Network.small_reduced_structure (a b : V) (u : V → ℝ) (hab : a ≠ b)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hm : 1 < Fintype.card E) (hm8 : Fintype.card E ≤ 8)
    (ha : 2 ≤ (G.simpleSupport hl).degree a) (hb : 2 ≤ (G.simpleSupport hl).degree b) :
    let H := G.simpleSupport hl
    let S := activeInterior H a b
    Fintype.card E = 8 ∧ S.card = 4 ∧ H.degree a = 2 ∧ H.degree b = 2 ∧
      ¬ H.Adj a b ∧ ∀ v ∈ S, H.degree v = 3 := by
  obtain ⟨hlo, _, hsmall⟩ := G.activeInterior_bounds hl a b u hab hu hnz hi hm ha hb
  obtain ⟨hup, heq⟩ := hsmall hm8
  have h2 := G.card_activeInterior_ne_two hl a b u hu hnz hi
  have h3 := G.card_activeInterior_ne_three hl a b u hab hu hnz hi
  have h4 : (activeInterior (G.simpleSupport hl) a b).card = 4 := by omega
  obtain ⟨hm', ha', hb', hd⟩ := heq h4
  exact ⟨hm', h4, ha', hb', G.not_adj_degree_two_poles hl a b u hu hnz hi ha' hb', hd⟩

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.mem_compl_pair_cut
#print axioms Theorie.Reseaux.Network.mem_both_pole_cuts
#print axioms Theorie.Reseaux.Network.card_compl_pair_cut_add_two
#print axioms Theorie.Reseaux.Network.not_adj_degree_two_poles
#print axioms Theorie.Reseaux.Network.small_reduced_structure
