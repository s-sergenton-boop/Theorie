import Matroides.GraphicLatticeMetric

/-! # C1 classes of nonseparating edges in a network -/

noncomputable section

open scoped Matrix BigOperators Matroid

namespace Theorie.Reseaux

open Theorie

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

abbrev C1Edge (G : Network V E) := ↥(cycleNonColoopEdges G)

def C1Rel (G : Network V E) (e f : C1Edge G) : Prop :=
  ∀ C : Finset E, IsCircuit G C → (e.val ∈ C ↔ f.val ∈ C)

theorem C1Rel_refl (G : Network V E) (e : C1Edge G) :
    C1Rel G e e := by
  intro C _
  exact Iff.rfl

theorem C1Rel_symm (G : Network V E) {e f : C1Edge G}
    (h : C1Rel G e f) : C1Rel G f e := by
  intro C hC
  exact (h C hC).symm

theorem C1Rel_trans (G : Network V E) {e f g : C1Edge G}
    (h₁ : C1Rel G e f) (h₂ : C1Rel G f g) : C1Rel G e g := by
  intro C hC
  exact (h₁ C hC).trans (h₂ C hC)

def C1Setoid (G : Network V E) : Setoid (C1Edge G) where
  r := C1Rel G
  iseqv := ⟨C1Rel_refl G, C1Rel_symm G, C1Rel_trans G⟩

abbrev C1Classes (G : Network V E) := Quotient (C1Setoid G)

def C1Class (G : Network V E) (e : C1Edge G) : C1Classes G :=
  Quotient.mk (C1Setoid G) e

theorem C1Class_eq_iff (G : Network V E) (e f : C1Edge G) :
    C1Class G e = C1Class G f ↔ C1Rel G e f := by
  constructor
  · exact Quotient.exact
  · intro h
    exact @Quotient.sound _ (C1Setoid G) e f h

theorem C1Class_surjective (G : Network V E) :
    Function.Surjective (C1Class G) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ e => exact ⟨e, rfl⟩

section C1Characterization

theorem C1Edge_not_coloop (G : Network V E) (e : C1Edge G) :
    ¬ G.graphicMatroid.IsColoop e.val :=
  (mem_cycleNonColoopEdges_iff G e.val).1 e.property

theorem C1Rel_of_cocircuit (G : Network V E) (e f : C1Edge G)
    (hK : G.graphicMatroid.IsCocircuit ({e.val, f.val} : Set E)) :
    C1Rel G e f := by
  classical
  intro C hC
  have hc := (G.graphicMatroid_isCircuit_iff C).2 hC
  constructor
  · intro he
    by_contra hf
    apply hc.inter_isCocircuit_ne_singleton hK (e := e.val)
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · rfl
      · exact False.elim (hf hz)
    · rintro rfl
      exact ⟨he, Or.inl rfl⟩
  · intro hf
    by_contra he
    apply hc.inter_isCocircuit_ne_singleton hK (e := f.val)
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · exact False.elim (he hz)
      · rfl
    · rintro rfl
      exact ⟨hf, Or.inr rfl⟩

theorem C1Rel_of_bond (G : Network V E) (e f : C1Edge G)
    (h : IsBond G ({e.val, f.val} : Finset E)) :
    C1Rel G e f := by
  apply C1Rel_of_cocircuit
  simpa using (G.graphicMatroid_isCocircuit_iff ({e.val, f.val} : Finset E)).2 h

end C1Characterization

section C1Converse

theorem C1Rel_matroid (G : Network V E) (e f : C1Edge G)
    (h : C1Rel G e f) (C : Set E) (hC : G.graphicMatroid.IsCircuit C) :
    e.val ∈ C ↔ f.val ∈ C := by
  classical
  let S := C.toFinset
  have hs : (S : Set E) = C := Set.coe_toFinset C
  have hc : IsCircuit G S := by
    apply (G.graphicMatroid_isCircuit_iff S).1
    rwa [hs]
  have hh := h S hc
  simpa [S] using hh

theorem C1Rel_not_dual_indep (G : Network V E) (e f : C1Edge G)
    (hne : e ≠ f) (h : C1Rel G e f) :
    ¬ G.graphicMatroid✶.Indep ({e.val, f.val} : Set E) := by
  classical
  intro hi
  have hef : e.val ≠ f.val := fun he => hne (Subtype.ext he)
  obtain ⟨C, hC, hI⟩ := hi.exists_isCocircuit_inter_eq_mem
    (show e.val ∈ ({e.val, f.val} : Set E) from by simp)
  have hc : G.graphicMatroid.IsCircuit C := Matroid.dual_isCocircuit_iff.1 hC
  have he : e.val ∈ C := by
    have hm : e.val ∈ C ∩ ({e.val, f.val} : Set E) := by rw [hI]; simp
    exact hm.1
  have hf := (C1Rel_matroid G e f h C hc).1 he
  have hm : f.val ∈ C ∩ ({e.val, f.val} : Set E) := ⟨hf, by simp⟩
  rw [hI] at hm
  exact hef (Set.mem_singleton_iff.mp hm).symm

end C1Converse

section C1Minimality

theorem C1Rel_cocircuit (G : Network V E) (e f : C1Edge G)
    (hne : e ≠ f) (h : C1Rel G e f) :
    G.graphicMatroid.IsCocircuit ({e.val, f.val} : Set E) := by
  classical
  change G.graphicMatroid✶.IsCircuit ({e.val, f.val} : Set E)
  have hground : ({e.val, f.val} : Set E) ⊆ G.graphicMatroid✶.E := by
    rw [Matroid.dual_ground, G.graphicMatroid_ground]
    exact Set.subset_univ _
  apply (Matroid.isCircuit_iff_minimal_not_indep hground).2
  · refine ⟨C1Rel_not_dual_indep G e f hne h, ?_⟩
    intro S hS hsub
    have he : G.graphicMatroid✶.Indep ({e.val} : Set E) := by
      rw [Matroid.indep_singleton]
      exact (Matroid.not_isLoop_iff
        (by rw [Matroid.dual_ground, G.graphicMatroid_ground]; trivial)).1
        (C1Edge_not_coloop G e)
    have hf : G.graphicMatroid✶.Indep ({f.val} : Set E) := by
      rw [Matroid.indep_singleton]
      exact (Matroid.not_isLoop_iff
        (by rw [Matroid.dual_ground, G.graphicMatroid_ground]; trivial)).1
        (C1Edge_not_coloop G f)
    by_cases hmem : e.val ∈ S
    · by_cases hmemf : f.val ∈ S
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hmem
        · exact hmemf
      · apply False.elim
        apply hS
        apply he.subset
        intro z hz
        have hh := hsub hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
        rcases hh with rfl | rfl
        · exact Set.mem_singleton _
        · exact False.elim (hmemf hz)
    · apply False.elim
      apply hS
      apply hf.subset
      intro z hz
      have hh := hsub hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      rcases hh with rfl | rfl
      · exact False.elim (hmem hz)
      · exact Set.mem_singleton _

theorem C1Rel_iff_cocircuit (G : Network V E) (e f : C1Edge G)
    (hne : e ≠ f) :
    C1Rel G e f ↔ G.graphicMatroid.IsCocircuit ({e.val, f.val} : Set E) :=
  ⟨C1Rel_cocircuit G e f hne, C1Rel_of_cocircuit G e f⟩

theorem C1Class_eq_iff_bond (G : Network V E) (e f : C1Edge G)
    (hne : e ≠ f) :
    C1Class G e = C1Class G f ↔ IsBond G ({e.val, f.val} : Finset E) := by
  rw [C1Class_eq_iff, C1Rel_iff_cocircuit G e f hne]
  simpa using G.graphicMatroid_isCocircuit_iff ({e.val, f.val} : Finset E)

end C1Minimality

section C1Graphic

theorem no_singleton_cut (G : Network V E) (e : C1Edge G)
    (S : Set V) : G.cutEdges S ≠ {e.val} := by
  classical
  intro hs
  have hb : IsBond G ({e.val} : Finset E) := by
    refine ⟨by simp, ⟨S, hs⟩, ?_⟩
    intro T hT hsub
    obtain ⟨z, hz⟩ := hT
    have he : z = e.val := Finset.mem_singleton.mp (hsub hz)
    subst z
    apply Finset.Subset.antisymm hsub
    intro z hz2
    have he := Finset.mem_singleton.mp hz2
    rwa [he]
  have hc := (G.graphicMatroid_isCocircuit_iff ({e.val} : Finset E)).2 hb
  apply C1Edge_not_coloop G e
  apply Matroid.singleton_isCocircuit.mp
  simpa using hc

theorem C1Class_eq_iff_cut (G : Network V E) (e f : C1Edge G)
    (hne : e ≠ f) :
    C1Class G e = C1Class G f ↔
      ∃ S : Set V, G.cutEdges S = {e.val, f.val} := by
  classical
  rw [C1Class_eq_iff_bond G e f hne]
  constructor
  · intro h
    exact h.2.1
  · rintro ⟨S, hS⟩
    refine ⟨by simp, ⟨S, hS⟩, ?_⟩
    intro T hT hsub
    by_cases he : e.val ∈ G.cutEdges T
    · by_cases hf : f.val ∈ G.cutEdges T
      · apply Finset.Subset.antisymm hsub
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact he
        · exact hf
      · exfalso
        apply no_singleton_cut G e T
        ext z
        constructor
        · intro hz
          have hh := hsub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl
          · simp
          · exact False.elim (hf hz)
        · intro hz
          rw [Finset.mem_singleton.mp hz]
          exact he
    · exfalso
      apply no_singleton_cut G f T
      obtain ⟨z, hz⟩ := hT
      have hh := hsub hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      have hf : f.val ∈ G.cutEdges T := by
        rcases hh with rfl | rfl
        · exact False.elim (he hz)
        · exact hz
      ext w
      constructor
      · intro hw
        have hh := hsub hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact False.elim (he hw)
        · simp
      · intro hw
        rw [Finset.mem_singleton.mp hw]
        exact hf

end C1Graphic

section CutReachability

omit [Fintype V] [DecidableEq E] in
theorem reaches_preserves_cut_side (G : Network V E)
    (S : Set V) (T : Finset E)
    (hT : ∀ e ∈ T, e ∉ G.cutEdges S)
    {a b : V} (h : (G.restrictEdges T).Reaches a b) :
    a ∈ S ↔ b ∈ S := by
  classical
  have hedge (e : ↥T) : G.tail e.val ∈ S ↔ G.head e.val ∈ S := by
    have hn := hT e.val e.property
    rw [G.mem_cutEdges] at hn
    tauto
  change Relation.ReflTransGen (G.restrictEdges T).Adj a b at h
  refine h.head_induction_on Iff.rfl ?_
  intro x y hxy _ ih
  have hstep : x ∈ S ↔ y ∈ S := by
    rcases hxy with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
    · change G.tail e.val = x at ht
      change G.head e.val = y at hh
      simpa only [ht, hh] using hedge e
    · change G.tail e.val = y at ht
      change G.head e.val = x at hh
      simpa only [ht, hh] using (hedge e).symm
  exact hstep.trans ih

end CutReachability

section CutDisconnection

omit [Fintype V] in
theorem cut_reachability_loss_iff (G : Network V E)
    (D : Finset E) :
    (∃ a b : V, G.Reaches a b ∧ ¬ (G.restrictEdges (Finset.univ \ D)).Reaches a b) ↔
      ∃ S : Set V, (G.cutEdges S).Nonempty ∧ G.cutEdges S ⊆ D := by
  classical
  constructor
  · rintro ⟨a, b, hab₀, hab⟩
    let K := G.restrictEdges (Finset.univ \ D)
    let S : Set V := {v | K.Reaches a v}
    have ha : a ∈ S := Relation.ReflTransGen.refl
    have hb : b ∉ S := hab
    have hsub : G.cutEdges S ⊆ D := by
      intro e he
      by_contra hn
      let f : ↥(Finset.univ \ D) := ⟨e, by simp [hn]⟩
      have hp : K.Reaches (G.tail e) (G.head e) :=
        Relation.ReflTransGen.single (Or.inl ⟨f, rfl, rfl⟩)
      have hs : G.tail e ∈ S ↔ G.head e ∈ S := by
        constructor
        · intro ht
          exact ht.trans hp
        · intro hh
          exact hh.trans (K.reaches_reverse_path hp)
      rw [G.mem_cutEdges] at he
      tauto
    refine ⟨S, ?_, hsub⟩
    by_contra hn
    have hside := reaches_preserves_cut_side G S Finset.univ
      (fun e _ he => hn ⟨e, he⟩) (a := a) (b := b)
    have hp : (G.restrictEdges Finset.univ).Reaches a b := by
      apply G.reaches_transfer_of_edgePaths (G.restrictEdges Finset.univ) _ hab₀
      intro e
      exact Relation.ReflTransGen.single (Or.inl ⟨⟨e, Finset.mem_univ e⟩, rfl, rfl⟩)
    exact hb ((hside hp).1 ha)
  · rintro ⟨S, ⟨e, he⟩, hsub⟩
    refine ⟨G.tail e, G.head e, ?_, ?_⟩
    · exact Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
    · intro hp
      have hs := reaches_preserves_cut_side G S (Finset.univ \ D)
        (fun f hf hc => (Finset.mem_sdiff.mp hf).2 (hsub hc)) hp
      rw [G.mem_cutEdges] at he
      tauto

end CutDisconnection

omit [Fintype V] in
theorem cut_disconnection_iff (G : Network V E)
    (hconn : ∀ a b : V, G.Reaches a b) (D : Finset E) :
    (∃ a b : V, ¬ (G.restrictEdges (Finset.univ \ D)).Reaches a b) ↔
      ∃ S : Set V, (G.cutEdges S).Nonempty ∧ G.cutEdges S ⊆ D := by
  rw [← cut_reachability_loss_iff G D]
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨a, b, hconn a b, hab⟩
  · rintro ⟨a, b, _, hab⟩
    exact ⟨a, b, hab⟩

theorem C1Class_eq_iff_reachability_loss (G : Network V E)
    (e f : C1Edge G) (hne : e ≠ f) :
    C1Class G e = C1Class G f ↔
      ∃ a b : V, G.Reaches a b ∧
        ¬ (G.restrictEdges (Finset.univ \ {e.val, f.val})).Reaches a b := by
  classical
  rw [cut_reachability_loss_iff G, C1Class_eq_iff_cut G e f hne]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, by rw [hS]; simp, by rw [hS]⟩
  · rintro ⟨S, hS, hsub⟩
    refine ⟨S, ?_⟩
    have he : e.val ∈ G.cutEdges S := by
      by_contra hn
      apply no_singleton_cut G f S
      apply Finset.Subset.antisymm
      · intro z hz
        have hh := hsub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact False.elim (hn hz)
        · simp
      · obtain ⟨z, hz⟩ := hS
        have hh := hsub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · exact False.elim (hn hz)
        · intro w hw
          rwa [Finset.mem_singleton.mp hw]
    have hf : f.val ∈ G.cutEdges S := by
      by_contra hn
      apply no_singleton_cut G e S
      apply Finset.Subset.antisymm
      · intro z hz
        have hh := hsub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl
        · simp
        · exact False.elim (hn hz)
      · intro z hz
        rw [Finset.mem_singleton.mp hz]
        exact he
    apply Finset.Subset.antisymm hsub
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact he
    · exact hf

theorem C1Class_eq_iff_disconnection (G : Network V E)
    (hconn : ∀ a b : V, G.Reaches a b)
    (e f : C1Edge G) (hne : e ≠ f) :
    C1Class G e = C1Class G f ↔
      ∃ a b : V, ¬ (G.restrictEdges (Finset.univ \ {e.val, f.val})).Reaches a b := by
  rw [cut_disconnection_iff G hconn, ← cut_reachability_loss_iff G]
  exact C1Class_eq_iff_reachability_loss G e f hne

end Theorie.Reseaux
