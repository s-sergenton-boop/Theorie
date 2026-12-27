import Graphes.GraphicMetricTorelli
import Graphes.EdgeVertexConnectivity
import Matroides.WhitneyTheorem

/-! # Strong metric Torelli under graph connectivity hypotheses -/

noncomputable section

open Theorie
open scoped BigOperators

namespace Theorie.Reseaux

section TrivialC1Classes

variable {V E : Type*}
  [Fintype V] [Fintype E] [DecidableEq E]

theorem C1Class_injective_of_no_pair_cut
    (G : Network V E)
    (hcut : ∀ (e f : E), e ≠ f → ∀ S : Set V,
      G.cutEdges S ≠ {e, f}) :
    Function.Injective (C1Class G) := by
  intro e f h
  by_contra hne
  obtain ⟨S, hS⟩ := (C1Class_eq_iff_cut G e f hne).mp h
  exact hcut e.val f.val (fun he => hne (Subtype.ext he)) S hS

theorem C1Representative_eq_of_no_pair_cut
    (G : Network V E) (r : C1RepresentativeSystem G)
    (hcut : ∀ (e f : E), e ≠ f → ∀ S : Set V,
      G.cutEdges S ≠ {e, f}) (e : C1Edge G) :
    r.val (C1Class G e) = e := by
  apply C1Class_injective_of_no_pair_cut G hcut
  exact r.property (C1Class G e)

end TrivialC1Classes

section VertexCutAuxiliary

theorem not_connected_induce_of_partition
    {V : Type*} (K : SimpleGraph V) (S R : Set V)
    (hcross : ∀ x y : V, x ∉ R → y ∉ R → K.Adj x y →
      (x ∈ S ↔ y ∈ S))
    (a b : V) (ha : a ∈ S) (hb : b ∉ S)
    (haR : a ∉ R) (hbR : b ∉ R) :
    ¬ (K.induce Rᶜ).Connected := by
  intro hc
  let x : ↥(Rᶜ) := ⟨a, haR⟩
  let y : ↥(Rᶜ) := ⟨b, hbR⟩
  have hp := (SimpleGraph.reachable_iff_reflTransGen x y).mp (hc x y)
  have hinv (z : ↥(Rᶜ)) (hz : Relation.ReflTransGen (K.induce Rᶜ).Adj x z) :
      z.val ∈ S := by
    induction hz with
    | refl => exact ha
    | @tail b c _ hxy ih =>
      exact (hcross b.val c.val b.property c.property hxy).mp ih
  exact hb (hinv y hp)

end VertexCutAuxiliary

section SmallNeighborhood

theorem threeConnected_not_small_neighborhood
    {V : Type*} [Fintype V] (K : SimpleGraph V)
    (hc : IsVertexConnected K 3) (a : V) (R : Finset V)
    (hR : R.card ≤ 2) (ha : a ∉ R)
    (hn : ∀ b : V, K.Adj a b → b ∈ R) : False := by
  classical
  have hcard : 3 < Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using hc.1
  have hsmall : (insert a R).card ≤ 3 := by
    have hh := Finset.card_insert_le a R
    omega
  have hex : ∃ b : V, b ∉ insert a R := by
    by_contra h
    push Not at h
    have he : insert a R = Finset.univ := Finset.eq_univ_of_forall h
    rw [he, Finset.card_univ] at hsmall
    omega
  obtain ⟨b, hb⟩ := hex
  have hbR : b ∉ R := fun h => hb (Finset.mem_insert_of_mem h)
  have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self a R)
  apply not_connected_induce_of_partition K ({a} : Set V) (R : Set V)
    ?_ a b (by simp) (by simpa using hba) ha hbR
    (hc.2 R (by omega))
  intro x y hx hy hxy
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    subst x
    exact False.elim (hy (hn y hxy))
  · intro h
    subst y
    exact False.elim (hx (hn x hxy.symm))

end SmallNeighborhood

section CutEndpointSeparator

variable {V E : Type*} [Fintype E] [DecidableEq E]

def cutEndpointSide (G : Network V E) (S : Set V) (e : E) : V := by
  classical
  exact if G.tail e ∈ S then G.tail e else G.head e

omit [DecidableEq E] in
theorem cutEndpointSide_mem (G : Network V E) (S : Set V)
    (e : E) (he : e ∈ G.cutEdges S) :
    cutEndpointSide G S e ∈ S := by
  classical
  have hc := (G.mem_cutEdges S e).mp he
  unfold cutEndpointSide
  split_ifs with ht
  · exact ht
  · by_contra hh
    exact hc ⟨fun h => False.elim (ht h), fun h => False.elim (hh h)⟩

def cutEndpointSeparator (G : Network V E) (S : Set V) : Finset V := by
  classical
  exact (G.cutEdges S).image (cutEndpointSide G S)

omit [DecidableEq E] in
theorem cutEndpointSeparator_card_le (G : Network V E) (S : Set V) :
    (cutEndpointSeparator G S).card ≤ (G.cutEdges S).card := by
  classical
  unfold cutEndpointSeparator
  exact Finset.card_image_le

omit [DecidableEq E] in
theorem cutEndpointSeparator_subset (G : Network V E) (S : Set V) :
    (cutEndpointSeparator G S : Set V) ⊆ S := by
  classical
  intro v hv
  change v ∈ cutEndpointSeparator G S at hv
  unfold cutEndpointSeparator at hv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
  exact cutEndpointSide_mem G S e he

end CutEndpointSeparator

section CutEndpointAdjacency

variable {V E : Type*} [Fintype E]

theorem cutEndpointSeparator_mem_of_adj
    (G : Network V E) (S : Set V) (x y : V)
    (hx : x ∈ S) (hy : y ∉ S) (hxy : G.Adj x y) :
    x ∈ cutEndpointSeparator G S := by
  classical
  unfold cutEndpointSeparator
  apply Finset.mem_image.mpr
  rcases hxy with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
  · refine ⟨e, (G.mem_cutEdges S e).mpr ?_, ?_⟩
    · rw [ht, hh]
      exact fun h => hy (h.mp hx)
    · simp [cutEndpointSide, ht, hx]
  · refine ⟨e, (G.mem_cutEdges S e).mpr ?_, ?_⟩
    · rw [ht, hh]
      exact fun h => hy (h.mpr hx)
    · simp [cutEndpointSide, ht, hh, hy]

end CutEndpointAdjacency

section SmallCutSide

variable {V E : Type*} [Fintype E]

theorem subset_cutEndpointSeparator_of_small_cut
    (G : Network V E) (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3)
    (S : Set V) (b : V) (hb : b ∉ S)
    (hcard : (G.cutEdges S).card ≤ 2) :
    S ⊆ (cutEndpointSeparator G S : Set V) := by
  classical
  intro a ha
  by_contra haR
  let R := cutEndpointSeparator G S
  have hR : R.card ≤ 2 :=
    le_trans (cutEndpointSeparator_card_le G S) hcard
  have hbR : b ∉ (R : Set V) :=
    fun h => hb (cutEndpointSeparator_subset G S h)
  apply not_connected_induce_of_partition (G.simpleSupport hl)
    S (R : Set V) ?_ a b ha hb haR hbR (hc.2 R (by omega))
  intro x y hx hy hxy
  constructor
  · intro hxS
    by_contra hyS
    exact hx (cutEndpointSeparator_mem_of_adj G S x y hxS hyS hxy)
  · intro hyS
    by_contra hxS
    exact hy (cutEndpointSeparator_mem_of_adj G S y x hyS hxS hxy.symm)

end SmallCutSide

section ComplementaryCut

variable {V E : Type*} [Fintype E]

theorem cutEdges_complement_eq (G : Network V E) (S : Set V) :
    G.cutEdges Sᶜ = G.cutEdges S := by
  classical
  ext e
  rw [G.mem_cutEdges, G.mem_cutEdges]
  simp only [Set.mem_compl_iff]
  tauto

theorem small_cut_sides_eq_separators
    (G : Network V E) (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3)
    (S : Set V) (a b : V) (ha : a ∈ S) (hb : b ∉ S)
    (hcard : (G.cutEdges S).card ≤ 2) :
    S = (cutEndpointSeparator G S : Set V) ∧
    Sᶜ = (cutEndpointSeparator G Sᶜ : Set V) := by
  constructor
  · exact Set.Subset.antisymm
      (subset_cutEndpointSeparator_of_small_cut G hl hc S b hb hcard)
      (cutEndpointSeparator_subset G S)
  · apply Set.Subset.antisymm
    · apply subset_cutEndpointSeparator_of_small_cut G hl hc Sᶜ a
      · simpa using ha
      · rwa [cutEdges_complement_eq]
    · exact cutEndpointSeparator_subset G Sᶜ

end ComplementaryCut

section SmallCutCardinality

variable {V E : Type*} [Fintype V] [Fintype E]

theorem small_cut_separator_cards
    (G : Network V E) (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3)
    (S : Set V) (a b : V) (ha : a ∈ S) (hb : b ∉ S)
    (hcard : (G.cutEdges S).card ≤ 2) :
    (cutEndpointSeparator G S).card = 2 ∧
    (cutEndpointSeparator G Sᶜ).card = 2 := by
  classical
  obtain ⟨hS, hC⟩ := small_cut_sides_eq_separators G hl hc S a b ha hb hcard
  let A := cutEndpointSeparator G S
  let B := cutEndpointSeparator G Sᶜ
  have hA : A.card ≤ 2 := le_trans (cutEndpointSeparator_card_le G S) hcard
  have hB : B.card ≤ 2 := by
    apply le_trans (cutEndpointSeparator_card_le G Sᶜ)
    rwa [cutEdges_complement_eq]
  have hU : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    rw [Finset.mem_union]
    by_cases hv : v ∈ S
    · apply Or.inl
      change v ∈ (cutEndpointSeparator G S : Set V)
      rw [← hS]
      exact hv
    · have hvC : v ∈ Sᶜ := hv
      apply Or.inr
      change v ∈ (cutEndpointSeparator G Sᶜ : Set V)
      rw [← hC]
      exact hvC
  have hsum := Finset.card_union_le A B
  rw [hU, Finset.card_univ] at hsum
  have hV : 3 < Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using hc.1
  change A.card = 2 ∧ B.card = 2
  omega

end SmallCutCardinality

section FourVertexConnectivity
theorem threeConnected_adj_of_card_four
    {V : Type*} [Fintype V] (K : SimpleGraph V)
    (hc : IsVertexConnected K 3) (hV : Fintype.card V = 4)
    (a b : V) (hab : a ≠ b) : K.Adj a b := by
  classical
  by_contra hn
  let R : Finset V := Finset.univ \ {a, b}
  have hsub : ({a, b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hpair : ({a, b} : Finset V).card = 2 := by simp [hab]
  have hR : R.card ≤ 2 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hV, hpair]
  have ha : a ∉ R := by simp [R]
  apply threeConnected_not_small_neighborhood K hc a R hR ha
  intro c hac
  have hca : c ≠ a := fun h => K.loopless.irrefl a (h ▸ hac)
  have hcb : c ≠ b := fun h => hn (h ▸ hac)
  simp [R, hca, hcb]

end FourVertexConnectivity

section CrossingEdgeWitness

variable {V E : Type*} [Fintype E]

theorem exists_crossing_edge_endpoints
    (G : Network V E) (S : Set V) (a b : V)
    (ha : a ∈ S) (hb : b ∉ S) (hab : G.Adj a b) :
    ∃ e : E, e ∈ G.cutEdges S ∧
      cutEndpointSide G S e = a ∧
      cutEndpointSide G Sᶜ e = b := by
  classical
  rcases hab with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
  · refine ⟨e, (G.mem_cutEdges S e).mpr ?_, ?_, ?_⟩
    · rw [ht, hh]
      exact fun h => hb (h.mp ha)
    · simp [cutEndpointSide, ht, ha]
    · simp [cutEndpointSide, ht, hh, ha]
  · refine ⟨e, (G.mem_cutEdges S e).mpr ?_, ?_, ?_⟩
    · rw [ht, hh]
      exact fun h => hb (h.mpr ha)
    · simp [cutEndpointSide, ht, hh, hb]
    · simp [cutEndpointSide, ht, hb]

end CrossingEdgeWitness

section SmallCutContradiction

variable {V E : Type*} [Fintype E]

theorem opposite_separator_card_le_one
    (G : Network V E) (S : Set V) (e f : E) (b : V)
    (he : e ∈ G.cutEdges S) (hf : f ∈ G.cutEdges S)
    (hef : e ≠ f) (hcard : (G.cutEdges S).card ≤ 2)
    (heb : cutEndpointSide G Sᶜ e = b)
    (hfb : cutEndpointSide G Sᶜ f = b) :
    (cutEndpointSeparator G Sᶜ).card ≤ 1 := by
  classical
  have hsub : ({e, f} : Finset E) ⊆ G.cutEdges S := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact he
    · exact hf
  have hp : ({e, f} : Finset E).card = 2 := by simp [hef]
  have hcut : ({e, f} : Finset E) = G.cutEdges S :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hsep : cutEndpointSeparator G Sᶜ ⊆ ({b} : Finset V) := by
    unfold cutEndpointSeparator
    rw [cutEdges_complement_eq, ← hcut]
    intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · simp [heb]
    · simp [hfb]
  simpa using Finset.card_le_card hsep

end SmallCutContradiction

section ThreeConnectedCuts

variable {V E : Type*} [Fintype V] [Fintype E]

theorem threeConnected_cut_card_ge_three
    (G : Network V E) (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3)
    (S : Set V) (a b : V) (ha : a ∈ S) (hb : b ∉ S) :
    3 ≤ (G.cutEdges S).card := by
  classical
  by_contra hn
  have hcard : (G.cutEdges S).card ≤ 2 := by omega
  obtain ⟨hA, hB⟩ := small_cut_separator_cards G hl hc S a b ha hb hcard
  obtain ⟨hS, hC⟩ := small_cut_sides_eq_separators G hl hc S a b ha hb hcard
  have hV : Fintype.card V = 4 := by
    have hU : cutEndpointSeparator G S ∪ cutEndpointSeparator G Sᶜ = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      rw [Finset.mem_union]
      by_cases hv : v ∈ S
      · left
        change v ∈ (cutEndpointSeparator G S : Set V)
        rwa [← hS]
      · right
        change v ∈ (cutEndpointSeparator G Sᶜ : Set V)
        rw [← hC]
        exact hv
    have hsum := Finset.card_union_le (cutEndpointSeparator G S) (cutEndpointSeparator G Sᶜ)
    rw [hU, Finset.card_univ, hA, hB] at hsum
    have hlow : 3 < Fintype.card V := by
      simpa only [Nat.card_eq_fintype_card] using hc.1
    omega
  have haA : a ∈ cutEndpointSeparator G S := by
    change a ∈ (cutEndpointSeparator G S : Set V)
    rwa [← hS]
  have hex : ∃ c ∈ cutEndpointSeparator G S, c ≠ a := by
    by_contra h
    push Not at h
    have hs : cutEndpointSeparator G S ⊆ ({a} : Finset V) := by
      intro c hcA
      exact Finset.mem_singleton.mpr (h c hcA)
    have hh := Finset.card_le_card hs
    rw [hA, Finset.card_singleton] at hh
    omega
  obtain ⟨c, hcA, hca⟩ := hex
  have hcS : c ∈ S := cutEndpointSeparator_subset G S hcA
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hcb : c ≠ b := fun h => hb (h ▸ hcS)
  obtain ⟨e, he, hea, heb⟩ := exists_crossing_edge_endpoints G S a b ha hb
    (threeConnected_adj_of_card_four (G.simpleSupport hl) hc hV a b hab)
  obtain ⟨f, hf, hfc, hfb⟩ := exists_crossing_edge_endpoints G S c b hcS hb
    (threeConnected_adj_of_card_four (G.simpleSupport hl) hc hV c b hcb)
  have hef : e ≠ f := by
    intro h
    subst f
    exact hca (hfc.symm.trans hea)
  have hlast := opposite_separator_card_le_one G S e f b he hf hef hcard heb hfb
  omega

end ThreeConnectedCuts

section ThreeConnectedPairCuts

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem threeConnected_no_pair_cut
    (G : Network V E) (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3)
    (e f : E) (hef : e ≠ f) (S : Set V) :
    G.cutEdges S ≠ {e, f} := by
  classical
  intro hcut
  have he : e ∈ G.cutEdges S := by rw [hcut]; simp
  have hcross := (G.mem_cutEdges S e).mp he
  have hcard : (G.cutEdges S).card = 2 := by rw [hcut]; simp [hef]
  by_cases ht : G.tail e ∈ S
  · have hh : G.head e ∉ S := fun h => hcross ⟨fun _ => h, fun _ => ht⟩
    have h := threeConnected_cut_card_ge_three G hl hc S (G.tail e) (G.head e) ht hh
    omega
  · have hh : G.head e ∈ S := by
      by_contra hn
      exact hcross ⟨fun h => False.elim (ht h), fun h => False.elim (hn h)⟩
    have h := threeConnected_cut_card_ge_three G hl hc S (G.head e) (G.tail e) hh ht
    omega

end ThreeConnectedPairCuts

section TrivialC1Reduction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem C1RetainedEdges_eq_univ_of_no_pair_cut
    (G : Network V E) (r : C1RepresentativeSystem G)
    (hb : ∀ e : E, ¬ G.graphicMatroid.IsColoop e)
    (hcut : ∀ e f : E, e ≠ f → ∀ S : Set V, G.cutEdges S ≠ {e, f}) :
    C1RetainedEdges G r = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro e
  let a : C1Edge G := ⟨e, (mem_cycleNonColoopEdges_iff G e).mpr (hb e)⟩
  have hr := C1Representative_eq_of_no_pair_cut G r hcut a
  change e ∈ Set.range (fun c : C1Classes G => (r.val c).val)
  exact ⟨C1Class G a, congrArg Subtype.val hr⟩

end TrivialC1Reduction

open scoped Matroid

section TrivialC1Matroid

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem C1ReducedMatroid_eq_of_no_pair_cut
    (G : Network V E) (r : C1RepresentativeSystem G)
    (hb : ∀ e : E, ¬ G.graphicMatroid.IsColoop e)
    (hcut : ∀ e f : E, e ≠ f → ∀ S : Set V, G.cutEdges S ≠ {e, f}) :
    C1ReducedMatroid G r = G.graphicMatroid := by
  rw [C1ReducedMatroid, C1ContractedEdges,
    C1RetainedEdges_eq_univ_of_no_pair_cut G r hb hcut]
  simp

end TrivialC1Matroid

open scoped Matroid

section MetricTorelliWithoutReduction

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

theorem metric_torelli_of_no_pair_cut
    (G : Network V E) (H : Network W F)
    (hbG : ∀ e : E, ¬ G.graphicMatroid.IsColoop e)
    (hbH : ∀ f : F, ¬ H.graphicMatroid.IsColoop f)
    (hcG : ∀ e f : E, e ≠ f → ∀ S : Set V, G.cutEdges S ≠ {e, f})
    (hcH : ∀ e f : F, e ≠ f → ∀ S : Set W, H.cutEdges S ≠ {e, f})
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f) :
    Nonempty (WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H m hm) ↔
      ∃ q : E ≃ F, G.graphicMatroid.mapEquiv q = H.graphicMatroid ∧
        ∀ e, m (q e) = ell e := by
  classical
  let rG := chooseC1Representatives G
  let rH := chooseC1Representatives H
  have hG : G.graphicMatroid.mapEmbedding (Equiv.refl E).toEmbedding =
      C1ReducedMatroid G rG := by
    rw [C1ReducedMatroid_eq_of_no_pair_cut G rG hbG hcG]
    apply Matroid.ext_indep
    · rw [Matroid.mapEmbedding_ground_eq]
      change id '' _ = _
      exact Set.image_id _
    · intro I _hI
      rw [Matroid.mapEmbedding_indep_iff]
      change (_ ∧ I ⊆ Set.range id) ↔ _
      simp
      rfl
  have hH : H.graphicMatroid.mapEmbedding (Equiv.refl F).toEmbedding =
      C1ReducedMatroid H rH := by
    rw [C1ReducedMatroid_eq_of_no_pair_cut H rH hbH hcH]
    apply Matroid.ext_indep
    · rw [Matroid.mapEmbedding_ground_eq]
      change id '' _ = _
      exact Set.image_id _
    · intro I _hI
      rw [Matroid.mapEmbedding_indep_iff]
      change (_ ∧ I ⊆ Set.range id) ↔ _
      simp
      rfl
  exact reduced_metric_torelli_unpointed G rG G (Equiv.refl E).toEmbedding hG
    H rH H (Equiv.refl F).toEmbedding hH ell m hell hm

end MetricTorelliWithoutReduction

open scoped Matroid

section StrongMetricTorelli

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

theorem metric_torelli_threeConnected
    (G : Network V E) (H : Network W F)
    (hlG : ∀ e, G.tail e ≠ G.head e)
    (hlH : ∀ f, H.tail f ≠ H.head f)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f) :
    Nonempty (WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H m hm) ↔
      ∃ (q : E ≃ F) (p : V ≃ W),
        (∀ e, (p (G.tail e) = H.tail (q e) ∧ p (G.head e) = H.head (q e)) ∨
          (p (G.tail e) = H.head (q e) ∧ p (G.head e) = H.tail (q e))) ∧
        (∀ e, m (q e) = ell e) := by
  classical
  rw [metric_torelli_of_no_pair_cut G H
    (threeConnected_noColoops G hlG hcG)
    (threeConnected_noColoops H hlH hcH)
    (threeConnected_no_pair_cut G hlG hcG)
    (threeConnected_no_pair_cut H hlH hcH) ell m hell hm]
  have hiH : ∀ v : W, ∃ f : F, H.tail f = v ∨ H.head f = v := by
    intro v
    obtain ⟨f, hf⟩ := whitney_threeConnected_vertexStar_nonempty H hlH hcH v
    exact ⟨f, (whitney_mem_vertexStar_iff H hlH v f).mp hf⟩
  constructor
  · rintro ⟨q, hq, hlen⟩
    obtain ⟨p, hp⟩ := (whitney_threeConnected_unilateral_specialization G H q hlG hiH hcG).mp hq
    exact ⟨q, p, hp, hlen⟩
  · rintro ⟨q, p, hp, hlen⟩
    exact ⟨q, (whitney_threeConnected_unilateral_specialization G H q hlG hiH hcG).mpr ⟨p, hp⟩, hlen⟩

end StrongMetricTorelli

end Theorie.Reseaux
