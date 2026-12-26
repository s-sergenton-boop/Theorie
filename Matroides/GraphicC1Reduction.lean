import Matroides.GraphicC1Classes
import Graphes.GraphicCycleContraction

/-! # Reduction of networks by C1 classes -/

noncomputable section

open scoped Matrix BigOperators Matroid

namespace Theorie.Reseaux

open Theorie

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

section C1Contraction

open scoped Matroid

theorem C1_nontrivial_not_loop (G : Network V E)
    (e f : C1Edge G) (hne : e ≠ f)
    (h : C1Class G e = C1Class G f) :
    G.tail e.val ≠ G.head e.val := by
  have hk := (C1Rel_iff_cocircuit G e f hne).1
    ((C1Class_eq_iff G e f).1 h)
  have hn := hk.isNonloop_of_mem (e := e.val) (by simp)
  intro hl
  exact hn.not_isLoop ((G.graphicMatroid_isLoop_iff e.val).2 hl)

omit [Fintype E] in
theorem contract_all_coloops (G : Network V E)
    (D : Set E) (hD : G.graphicMatroid.coloops ⊆ D) :
    ∀ e : E, ¬ (G.graphicMatroid ／ D).IsColoop e := by
  intro e he
  obtain ⟨hc, hd⟩ := Matroid.contract_isColoop_iff.mp he
  exact hd (hD (Matroid.isColoop_iff_mem_coloops.mp hc))

end C1Contraction

section C1Representatives

def C1RepresentativeSystem (G : Network V E) :=
  {r : C1Classes G → C1Edge G // ∀ c, C1Class G (r c) = c}

def chooseC1Representatives (G : Network V E) : C1RepresentativeSystem G :=
  ⟨fun c => Classical.choose (C1Class_surjective G c),
    fun c => Classical.choose_spec (C1Class_surjective G c)⟩

theorem representative_injective (G : Network V E)
    (r : C1RepresentativeSystem G) : Function.Injective r.val := by
  intro a b h
  calc
    a = C1Class G (r.val a) := (r.property a).symm
    _ = C1Class G (r.val b) := congrArg (C1Class G) h
    _ = b := r.property b

def C1RetainedEdges (G : Network V E) (r : C1RepresentativeSystem G) : Set E :=
  Set.range (fun c => (r.val c).val)

def C1ContractedEdges (G : Network V E) (r : C1RepresentativeSystem G) : Set E :=
  (C1RetainedEdges G r)ᶜ

theorem representative_retained (G : Network V E)
    (r : C1RepresentativeSystem G) (c : C1Classes G) :
    (r.val c).val ∈ C1RetainedEdges G r :=
  ⟨c, rfl⟩

theorem retained_not_coloop (G : Network V E)
    (r : C1RepresentativeSystem G) (e : E)
    (he : e ∈ C1RetainedEdges G r) : ¬ G.graphicMatroid.IsColoop e := by
  obtain ⟨c, rfl⟩ := he
  exact C1Edge_not_coloop G (r.val c)

theorem coloops_contracted (G : Network V E)
    (r : C1RepresentativeSystem G) :
    G.graphicMatroid.coloops ⊆ C1ContractedEdges G r := by
  intro e he hr
  exact retained_not_coloop G r e hr (Matroid.isColoop_iff_mem_coloops.mpr he)

end C1Representatives

section C1ReducedMatroid

open scoped Matroid

def C1ReducedMatroid (G : Network V E) (r : C1RepresentativeSystem G) : Matroid E :=
  G.graphicMatroid ／ C1ContractedEdges G r

theorem reduced_ground (G : Network V E) (r : C1RepresentativeSystem G) :
    (C1ReducedMatroid G r).E = C1RetainedEdges G r := by
  simp [C1ReducedMatroid, C1ContractedEdges]

theorem reduced_no_coloop (G : Network V E) (r : C1RepresentativeSystem G)
    (e : E) : ¬ (C1ReducedMatroid G r).IsColoop e :=
  contract_all_coloops G (C1ContractedEdges G r) (coloops_contracted G r) e

theorem reduced_no_singleton_cocircuit (G : Network V E)
    (r : C1RepresentativeSystem G) (e : E) :
    ¬ (C1ReducedMatroid G r).IsCocircuit ({e} : Set E) := by
  rw [Matroid.singleton_isCocircuit]
  exact reduced_no_coloop G r e

theorem reduced_no_pair_cocircuit (G : Network V E)
    (r : C1RepresentativeSystem G) (e f : E) (hne : e ≠ f) :
    ¬ (C1ReducedMatroid G r).IsCocircuit ({e, f} : Set E) := by
  intro hk
  have he : e ∈ C1RetainedEdges G r := by
    rw [← reduced_ground G r]
    exact hk.subset_ground (by simp)
  have hf : f ∈ C1RetainedEdges G r := by
    rw [← reduced_ground G r]
    exact hk.subset_ground (by simp)
  have hk0 := (Matroid.contract_isCocircuit_iff.mp hk).1
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := hf
  subst e
  subst f
  have hab : r.val a ≠ r.val b := fun h => hne (congrArg Subtype.val h)
  have hr := (C1Rel_iff_cocircuit G (r.val a) (r.val b) hab).2 hk0
  have hc := (C1Class_eq_iff G (r.val a) (r.val b)).2 hr
  rw [r.property a, r.property b] at hc
  exact hab (congrArg r.val hc)

end C1ReducedMatroid

section C1ContractionIndependence

open scoped Matroid

theorem circuit_meets_retained (G : Network V E)
    (r : C1RepresentativeSystem G) (K : Set E)
    (hK : G.graphicMatroid.IsCircuit K) :
    ∃ e : E, e ∈ K ∧ e ∈ C1RetainedEdges G r := by
  obtain ⟨e, he⟩ := hK.nonempty
  have hn : ¬ G.graphicMatroid.IsColoop e := by
    intro hc
    have hi := hK.inter_isCocircuit_ne_singleton hc.isCocircuit (e := e)
    apply hi
    ext f
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · intro h
      subst f
      exact ⟨he, rfl⟩
  let a : C1Edge G := ⟨e, (mem_cycleNonColoopEdges_iff G e).2 hn⟩
  let b := r.val (C1Class G a)
  have hab : C1Class G a = C1Class G b := (r.property (C1Class G a)).symm
  have hr := (C1Class_eq_iff G a b).1 hab
  have hb := (C1Rel_matroid G a b hr K hK).1 he
  exact ⟨b.val, hb, ⟨C1Class G a, rfl⟩⟩

theorem contracted_independent (G : Network V E)
    (r : C1RepresentativeSystem G) :
    G.graphicMatroid.Indep (C1ContractedEdges G r) := by
  by_contra hn
  have hD : C1ContractedEdges G r ⊆ G.graphicMatroid.E := by simp
  have hd : G.graphicMatroid.Dep (C1ContractedEdges G r) := ⟨hn, hD⟩
  obtain ⟨K, hKD, hK⟩ := hd.exists_isCircuit_subset
  obtain ⟨e, heK, heR⟩ := circuit_meets_retained G r K hK
  exact (hKD heK) heR

end C1ContractionIndependence

section C1ContractionOrder

open scoped Matroid

theorem remaining_contracted_nonloop (G : Network V E)
    (r : C1RepresentativeSystem G) (D : Set E)
    (hD : D ⊆ C1ContractedEdges G r) (e : E)
    (he : e ∈ C1ContractedEdges G r) (heD : e ∉ D) :
    (G.graphicMatroid ／ D).IsNonloop e := by
  have hi := contracted_independent G r
  have hiD := hi.subset hD
  rw [← Matroid.indep_singleton, hiD.contract_indep_iff]
  constructor
  · exact Set.disjoint_singleton_left.mpr heD
  · apply hi.subset
    intro f hf
    rcases hf with hf | hf
    · have hfe : f = e := hf
      exact hfe.symm ▸ he
    · exact hD hf

theorem contract_remaining (G : Network V E)
    (r : C1RepresentativeSystem G) (D : Set E)
    (hD : D ⊆ C1ContractedEdges G r) :
    (G.graphicMatroid ／ D) ／ (C1ContractedEdges G r \ D) =
      C1ReducedMatroid G r := by
  rw [Matroid.contract_contract, C1ReducedMatroid]
  congr 1
  ext e
  constructor
  · rintro (he | he)
    · exact hD he
    · exact he.1
  · intro he
    by_cases hd : e ∈ D
    · exact Or.inl hd
    · exact Or.inr ⟨he, hd⟩

end C1ContractionOrder

section MatroidEmbeddingComposition

theorem mapEmbedding_image_indep_iff
    {A B : Type*} (M : Matroid A) (f : A ↪ B) (I : Set A) :
    (M.mapEmbedding f).Indep (Set.image f I) ↔ M.Indep I := by
  rw [Matroid.mapEmbedding_indep_iff]
  constructor
  · intro h
    simpa only [Set.preimage_image_eq _ f.injective] using h.1
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [Set.preimage_image_eq _ f.injective] using h
    · rintro b ⟨a, ha, rfl⟩
      exact ⟨a, rfl⟩

theorem mapEmbedding_comp
    {A B C : Type*} (M : Matroid A) (f : A ↪ B) (g : B ↪ C) :
    (M.mapEmbedding f).mapEmbedding g = M.mapEmbedding (f.trans g) := by
  apply Matroid.ext_indep
  · simp only [Matroid.mapEmbedding_ground_eq]
    exact Set.image_image _ _ _
  · intro I hI
    rw [Matroid.mapEmbedding_indep_iff, Matroid.mapEmbedding_indep_iff,
      Matroid.mapEmbedding_indep_iff]
    have hr : I ⊆ Set.range (f.trans g) := by
      intro x hx
      have hh := hI hx
      simp only [Matroid.mapEmbedding_ground_eq] at hh
      obtain ⟨b, ⟨a, ha, rfl⟩, rfl⟩ := hh
      exact ⟨a, rfl⟩
    have hg : I ⊆ Set.range g := by
      intro x hx
      obtain ⟨a, rfl⟩ := hr hx
      exact ⟨f a, rfl⟩
    have hf : Set.preimage g I ⊆ Set.range f := by
      intro b hb
      obtain ⟨a, ha⟩ := hr hb
      exact ⟨a, g.injective ha⟩
    simp only [hr, hg, hf, and_true]
    rfl

end MatroidEmbeddingComposition

section MatroidEmbeddingContraction

open scoped Matroid

theorem mapEmbedding_contract_indep
    {A B : Type*} (M : Matroid A) (f : A ↪ B)
    (D : Set A) (hD : M.Indep D) :
    (M ／ D).mapEmbedding f = (M.mapEmbedding f) ／ Set.image f D := by
  have hDf : (M.mapEmbedding f).Indep (Set.image f D) :=
    (mapEmbedding_image_indep_iff M f D).2 hD
  apply Matroid.ext_indep
  · simp only [Matroid.mapEmbedding_ground_eq, Matroid.contract_ground]
    exact Set.image_sdiff f.injective M.E D
  · intro I hI
    have hr : I ⊆ Set.range f := by
      intro b hb
      have hh := hI hb
      simp only [Matroid.mapEmbedding_ground_eq, Matroid.contract_ground] at hh
      obtain ⟨a, ha, rfl⟩ := hh
      exact ⟨a, rfl⟩
    have hIeq : Set.image f (Set.preimage f I) = I :=
      Set.image_preimage_eq_iff.mpr hr
    rw [Matroid.mapEmbedding_indep_iff, and_iff_left hr,
      hD.contract_indep_iff, hDf.contract_indep_iff]
    have hu : Set.image f (Set.preimage f I ∪ D) = I ∪ Set.image f D := by
      rw [Set.image_union, hIeq]
    rw [← hu, mapEmbedding_image_indep_iff]
    have hd : Disjoint (Set.preimage f I) D ↔ Disjoint I (Set.image f D) := by
      rw [← hIeq, Set.disjoint_image_iff f.injective]
      rw [Set.preimage_image_eq _ f.injective]
    rw [hd]

end MatroidEmbeddingContraction

section GraphicContractionStep

open scoped Matroid

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]

omit [Fintype E] in
theorem graphic_contraction_step (G : Network V E) (H : Network W F)
    (j : F ↪ E) (D : Set E)
    (hH : H.graphicMatroid.mapEmbedding j = G.graphicMatroid ／ D)
    (e : F) (he : H.tail e ≠ H.head e) :
    (H.contractEdge e).graphicMatroid.mapEmbedding
      ((Function.Embedding.subtype (fun f : F => f ∈ Finset.univ.erase e)).trans j) =
      G.graphicMatroid ／ (D ∪ {j e}) := by
  have hn : H.graphicMatroid.IsNonloop e := by
    apply (Matroid.not_isLoop_iff (by rw [H.graphicMatroid_ground]; exact Set.mem_univ e)).1
    exact fun hl => he ((H.graphicMatroid_isLoop_iff e).1 hl)
  rw [← mapEmbedding_comp, H.graphicMatroid_contractEdge,
    mapEmbedding_contract_indep H.graphicMatroid j {e} hn.indep,
    hH, Set.image_singleton, Matroid.contract_contract]

end GraphicContractionStep

section GraphicContractionNext

open scoped Matroid

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq F]

omit [Fintype E] [Fintype F] in
theorem graphic_remaining_range (G : Network V E) (H : Network W F)
    (j : F ↪ E) (D : Set E)
    (hH : H.graphicMatroid.mapEmbedding j = G.graphicMatroid ／ D) :
    Set.range j = Dᶜ := by
  have hg := congrArg Matroid.E hH
  simpa only [Matroid.mapEmbedding_ground_eq, Matroid.contract_ground,
    Network.graphicMatroid_ground, Set.image_univ, Set.compl_eq_univ_sdiff] using hg

omit [Fintype F] in
theorem graphic_next_nonloop (G : Network V E) (H : Network W F)
    (r : C1RepresentativeSystem G) (j : F ↪ E) (D : Set E)
    (hH : H.graphicMatroid.mapEmbedding j = G.graphicMatroid ／ D)
    (hD : D ⊆ C1ContractedEdges G r) (e : E)
    (he : e ∈ C1ContractedEdges G r) (heD : e ∉ D) :
    ∃ f : F, j f = e ∧ H.tail f ≠ H.head f := by
  have hr := graphic_remaining_range G H j D hH
  have hem : e ∈ Set.range j := by
    rw [hr]
    exact heD
  obtain ⟨f, hf⟩ := hem
  refine ⟨f, hf, ?_⟩
  have hn := remaining_contracted_nonloop G r D hD e he heD
  have hi : (H.graphicMatroid.mapEmbedding j).Indep (Set.image j ({f} : Set F)) := by
    rw [hH, Set.image_singleton, hf, Matroid.indep_singleton]
    exact hn
  have hi0 := (mapEmbedding_image_indep_iff H.graphicMatroid j {f}).1 hi
  have hn0 := Matroid.indep_singleton.mp hi0
  exact fun hl => hn0.not_isLoop ((H.graphicMatroid_isLoop_iff f).2 hl)

end GraphicContractionNext

section GraphicContractionConnected

variable [DecidableEq V]
omit [Fintype V] in
theorem contract_connected (G : Network V E) (e : E)
    (hc : ∀ a b : V, G.Reaches a b) :
    ∀ a b : G.ContractVertex e, (G.contractEdge e).Reaches a b := by
  intro a b
  obtain ⟨x, rfl⟩ := Network.contractVertex_surjective G e a
  obtain ⟨y, rfl⟩ := Network.contractVertex_surjective G e b
  change ((G.contractNetwork e).restrictEdges (Finset.univ.erase e)).Reaches
    (G.contractVertex e x) (G.contractVertex e y)
  apply (G.contract_reaches_iff (Finset.univ.erase e) e x y).2
  rw [Finset.insert_erase (Finset.mem_univ e)]
  induction hc x y with
  | refl => exact Relation.ReflTransGen.refl
  | @tail z w hp hs ih =>
    apply Relation.ReflTransGen.tail ih
    rcases hs with ⟨f, hf, hg⟩ | ⟨f, hf, hg⟩
    · exact Or.inl ⟨⟨f, Finset.mem_univ f⟩, hf, hg⟩
    · exact Or.inr ⟨⟨f, Finset.mem_univ f⟩, hf, hg⟩

end GraphicContractionConnected

section GraphicReductionInduction

open scoped Matroid

universe u v

theorem graphic_partial_reduction_cycles
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (r : C1RepresentativeSystem G)
    (S : Finset B) (hS : (S : Set B) ⊆ C1ContractedEdges G r) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B)
      (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice),
      H.graphicMatroid.mapEmbedding j = G.graphicMatroid ／ (S : Set B) ∧
      (∀ x : G.intCycleLattice, ∀ f : F, (q x).val f = x.val (j f)) ∧
      ((∀ a b : A, G.Reaches a b) → ∀ a b : W, H.Reaches a b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨A, B, inferInstance, inferInstance, inferInstance, G,
      Function.Embedding.refl B, LinearEquiv.refl ℤ G.intCycleLattice, ?_, ?_, fun hc => hc⟩
    · simp
      apply Matroid.ext_indep
      · rw [Matroid.mapEmbedding_ground_eq]
        change Set.image id G.graphicMatroid.E = G.graphicMatroid.E
        exact Set.image_id _
      · intro I hI
        rw [Matroid.mapEmbedding_indep_iff]
        change (G.graphicMatroid.Indep (Set.preimage id I) ∧ I ⊆ Set.range id) ↔
          G.graphicMatroid.Indep I
        simp
    · intro x f
      rfl
  | @insert e S he ih =>
    have hS0 : (S : Set B) ⊆ C1ContractedEdges G r := by
      intro x hx
      exact hS (Finset.mem_insert_of_mem hx)
    have he0 : e ∈ C1ContractedEdges G r := hS (Finset.mem_insert_self e S)
    obtain ⟨W, F, iW, iF, iD, H, j, q, hH, hq, hconn⟩ := ih hS0
    let : Fintype W := iW
    let : Fintype F := iF
    let : DecidableEq F := iD
    let : DecidableEq W := Classical.decEq W
    obtain ⟨f, hf, hn⟩ := graphic_next_nonloop G H r j (S : Set B) hH hS0 e he0 he
    refine ⟨H.ContractVertex f, ↥(Finset.univ.erase f), inferInstance, inferInstance,
      inferInstance, H.contractEdge f,
      (Function.Embedding.subtype (fun a : F => a ∈ Finset.univ.erase f)).trans j,
      q.trans (contractCycleEquiv H f hn), ?_, ?_,
       fun hc => contract_connected H f (hconn hc)⟩
    · rw [graphic_contraction_step G H j (S : Set B) hH f hn, hf]
      congr 1
      ext a
      simp
    · intro x a
      change (contractCycleEquiv H f hn (q x)).val a = x.val (j a.val)
      rw [contractCycleEquiv_apply]
      exact hq x a.val

end GraphicReductionInduction

section GraphicReductionProjections

universe u v

theorem graphic_partial_reduction
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (r : C1RepresentativeSystem G)
    (S : Finset B) (hS : (S : Set B) ⊆ C1ContractedEdges G r) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B),
      H.graphicMatroid.mapEmbedding j = G.graphicMatroid ／ (S : Set B) := by
  obtain ⟨W, F, iW, iF, iD, H, j, q, hH, hq, hconn⟩ :=
    graphic_partial_reduction_cycles G r S hS
  exact ⟨W, F, iW, iF, iD, H, j, hH⟩

theorem connected_partial_reduction
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (r : C1RepresentativeSystem G)
    (hc : ∀ a b : A, G.Reaches a b)
    (S : Finset B) (hS : (S : Set B) ⊆ C1ContractedEdges G r) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B),
      H.graphicMatroid.mapEmbedding j = G.graphicMatroid ／ (S : Set B) ∧
      (∀ a b : W, H.Reaches a b) := by
  obtain ⟨W, F, iW, iF, iD, H, j, q, hH, hq, hconn⟩ :=
    graphic_partial_reduction_cycles G r S hS
  exact ⟨W, F, iW, iF, iD, H, j, hH, hconn hc⟩

theorem partial_reduction_cycles
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (r : C1RepresentativeSystem G)
    (S : Finset B) (hS : (S : Set B) ⊆ C1ContractedEdges G r) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B)
      (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice),
      H.graphicMatroid.mapEmbedding j = G.graphicMatroid ／ (S : Set B) ∧
      (∀ x : G.intCycleLattice, ∀ f : F, (q x).val f = x.val (j f)) := by
  obtain ⟨W, F, iW, iF, iD, H, j, q, hH, hq, hconn⟩ :=
    graphic_partial_reduction_cycles G r S hS
  exact ⟨W, F, iW, iF, iD, H, j, q, hH, hq⟩

end GraphicReductionProjections

section GraphicReductionComplete

open scoped Matroid

universe u v

theorem graphic_reduction
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (r : C1RepresentativeSystem G) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B),
      H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r ∧
      Set.range j = C1RetainedEdges G r := by
  classical
  let S : Finset B := Finset.univ.filter (fun e => e ∈ C1ContractedEdges G r)
  have hS : (S : Set B) = C1ContractedEdges G r := by
    ext e
    simp [S]
  obtain ⟨W, F, iW, iF, iD, H, j, hH⟩ :=
    graphic_partial_reduction G r S (le_of_eq hS)
  let : Fintype W := iW
  let : Fintype F := iF
  let : DecidableEq F := iD
  rw [hS] at hH
  refine ⟨W, F, iW, iF, iD, H, j, hH, ?_⟩
  rw [graphic_remaining_range G H j (C1ContractedEdges G r) hH]
  exact compl_compl _

end GraphicReductionComplete

section C1RepresentativeIndependence

open scoped Matroid

theorem representative_circuit_mem_iff (G : Network V E)
    (r : C1RepresentativeSystem G) (K : Set E)
    (hK : G.graphicMatroid.IsCircuit K) (e : C1Edge G) :
    (r.val (C1Class G e)).val ∈ K ↔ e.val ∈ K := by
  have hc : C1Class G (r.val (C1Class G e)) = C1Class G e :=
    r.property (C1Class G e)
  have hr := (C1Class_eq_iff G _ _).1 hc
  exact C1Rel_matroid G _ _ hr K hK

def C1RepresentativeImage (G : Network V E)
    (r : C1RepresentativeSystem G) (A : Set (C1Classes G)) : Set E :=
  Set.image (fun c => (r.val c).val) A

theorem representativeImage_subset (G : Network V E)
    (r : C1RepresentativeSystem G) (A : Set (C1Classes G)) :
    C1RepresentativeImage G r A ⊆ C1RetainedEdges G r := by
  rintro e ⟨c, hc, rfl⟩
  exact representative_retained G r c

theorem representativeImage_mem_iff (G : Network V E)
    (r : C1RepresentativeSystem G) (A : Set (C1Classes G))
    (c : C1Classes G) :
    (r.val c).val ∈ C1RepresentativeImage G r A ↔ c ∈ A := by
  constructor
  · rintro ⟨d, hd, he⟩
    have hdc : d = c := representative_injective G r (Subtype.ext he)
    exact hdc ▸ hd
  · intro hc
    exact ⟨c, hc, rfl⟩

end C1RepresentativeIndependence

section C1CircuitCharacterization

open scoped Matroid

theorem circuit_subset_iff_classes (G : Network V E)
    (r : C1RepresentativeSystem G) (A : Set (C1Classes G))
    (K : Set E) (hK : G.graphicMatroid.IsCircuit K) :
    K ⊆ C1RepresentativeImage G r A ∪ C1ContractedEdges G r ↔
      ∀ e : C1Edge G, e.val ∈ K → C1Class G e ∈ A := by
  constructor
  · intro h e he
    have hk := (representative_circuit_mem_iff G r K hK e).2 he
    have hu := h hk
    rcases hu with hi | hd
    · exact (representativeImage_mem_iff G r A (C1Class G e)).1 hi
    · exact False.elim (hd (representative_retained G r (C1Class G e)))
  · intro h e he
    by_cases hr : e ∈ C1RetainedEdges G r
    · obtain ⟨c, rfl⟩ := hr
      have hc := h (r.val c) he
      rw [r.property c] at hc
      exact Or.inl ((representativeImage_mem_iff G r A c).2 hc)
    · exact Or.inr hr

end C1CircuitCharacterization

section C1CanonicalIndependence

open scoped Matroid

theorem reduced_indep_classes_iff (G : Network V E)
    (r : C1RepresentativeSystem G) (A : Set (C1Classes G)) :
    (C1ReducedMatroid G r).Indep (C1RepresentativeImage G r A) ↔
      ¬ ∃ K : Set E, G.graphicMatroid.IsCircuit K ∧
        (∀ e : C1Edge G, e.val ∈ K → C1Class G e ∈ A) := by
  rw [C1ReducedMatroid, (contracted_independent G r).contract_indep_iff]
  have hd : Disjoint (C1RepresentativeImage G r A) (C1ContractedEdges G r) := by
    apply Set.disjoint_left.mpr
    intro e he hc
    exact hc (representativeImage_subset G r A he)
  rw [and_iff_right hd]
  constructor
  · intro hi h
    obtain ⟨K, hK, hA⟩ := h
    have hs := (circuit_subset_iff_classes G r A K hK).2 hA
    exact hK.dep.not_indep (hi.subset hs)
  · intro hn
    by_contra hi
    have hg : C1RepresentativeImage G r A ∪ C1ContractedEdges G r ⊆
        G.graphicMatroid.E := by simp
    have hdep : G.graphicMatroid.Dep
        (C1RepresentativeImage G r A ∪ C1ContractedEdges G r) := ⟨hi, hg⟩
    obtain ⟨K, hsub, hK⟩ := hdep.exists_isCircuit_subset
    exact hn ⟨K, hK, (circuit_subset_iff_classes G r A K hK).1 hsub⟩

theorem representative_indep_invariant (G : Network V E)
    (r s : C1RepresentativeSystem G) (A : Set (C1Classes G)) :
    (C1ReducedMatroid G r).Indep (C1RepresentativeImage G r A) ↔
      (C1ReducedMatroid G s).Indep (C1RepresentativeImage G s A) := by
  rw [reduced_indep_classes_iff, reduced_indep_classes_iff]

end C1CanonicalIndependence

section C1CanonicalMatroid

def C1ClassMatroid (G : Network V E) (r : C1RepresentativeSystem G) :
    Matroid (C1Classes G) :=
  (C1ReducedMatroid G r).comap (fun c => (r.val c).val)

theorem representative_val_injective (G : Network V E)
    (r : C1RepresentativeSystem G) :
    Function.Injective (fun c => (r.val c).val) := by
  intro a b h
  exact representative_injective G r (Subtype.ext h)

theorem classMatroid_ground (G : Network V E)
    (r : C1RepresentativeSystem G) :
    (C1ClassMatroid G r).E = Set.univ := by
  rw [C1ClassMatroid, Matroid.comap_ground_eq, reduced_ground]
  ext c
  constructor
  · intro _
    exact Set.mem_univ c
  · intro _
    exact representative_retained G r c

theorem classMatroid_indep_iff (G : Network V E)
    (r : C1RepresentativeSystem G) (A : Set (C1Classes G)) :
    (C1ClassMatroid G r).Indep A ↔
      (C1ReducedMatroid G r).Indep (C1RepresentativeImage G r A) := by
  rw [C1ClassMatroid, Matroid.comap_indep_iff, C1RepresentativeImage]
  exact and_iff_left (representative_val_injective G r).injOn

theorem classMatroid_representative_independent (G : Network V E)
    (r s : C1RepresentativeSystem G) :
    C1ClassMatroid G r = C1ClassMatroid G s := by
  apply Matroid.ext_indep
  · rw [classMatroid_ground, classMatroid_ground]
  · intro A hA
    rw [classMatroid_indep_iff, classMatroid_indep_iff]
    exact representative_indep_invariant G r s A

end C1CanonicalMatroid

section MatroidCircuitEmbedding

open scoped Matroid

theorem mapEmbedding_circuit
    {A B : Type*} (M : Matroid A) (f : A ↪ B)
    (K : Set A) (hK : M.IsCircuit K) :
    (M.mapEmbedding f).IsCircuit (Set.image f K) := by
  rw [Matroid.isCircuit_iff_forall_ssubset]
  constructor
  · refine ⟨?_, ?_⟩
    · intro hi
      exact hK.dep.not_indep ((mapEmbedding_image_indep_iff M f K).1 hi)
    · rw [Matroid.mapEmbedding_ground_eq]
      exact Set.image_mono hK.subset_ground
  · intro I hI
    have hr : I ⊆ Set.range f := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := hI.le hb
      exact ⟨a, rfl⟩
    have he : Set.image f (Set.preimage f I) = I :=
      Set.image_preimage_eq_iff.mpr hr
    have hs : Set.preimage f I ⊂ K := by
      apply lt_of_le_of_ne
      · intro a ha
        obtain ⟨b, hb, hab⟩ := hI.le ha
        exact (f.injective hab) ▸ hb
      · intro h
        apply hI.ne
        rw [← he, h]
    rw [← he, mapEmbedding_image_indep_iff]
    exact hK.ssubset_indep hs

theorem mapEmbedding_cocircuit
    {A B : Type*} (M : Matroid A) (f : A ↪ B)
    (K : Set A) (hK : M.IsCocircuit K) :
    (M.mapEmbedding f).IsCocircuit (Set.image f K) := by
  change (M.mapEmbedding f)✶.IsCircuit (Set.image f K)
  have hd : (M.mapEmbedding f)✶ = M✶.mapEmbedding f := by
    unfold Matroid.mapEmbedding
    rw [Matroid.map_dual]
  rw [hd]
  exact mapEmbedding_circuit M✶ f K hK

end MatroidCircuitEmbedding

section GraphicReductionCocircuits

variable {W F : Type*} [Fintype W] [DecidableEq F]

theorem graphic_reduction_no_coloop (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (e : F) : ¬ H.graphicMatroid.IsColoop e := by
  intro he
  have hc := Matroid.singleton_isCocircuit.mpr he
  have hm := mapEmbedding_cocircuit H.graphicMatroid j {e} hc
  rw [hH, Set.image_singleton] at hm
  exact reduced_no_coloop G r (j e) (Matroid.singleton_isCocircuit.mp hm)

theorem graphic_reduction_no_pair_cocircuit (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (e f : F) (hne : e ≠ f) :
    ¬ H.graphicMatroid.IsCocircuit ({e, f} : Set F) := by
  intro hc
  have hm := mapEmbedding_cocircuit H.graphicMatroid j {e, f} hc
  rw [hH, Set.image_insert_eq, Set.image_singleton] at hm
  exact reduced_no_pair_cocircuit G r (j e) (j f)
    (fun h => hne (j.injective h)) hm

end GraphicReductionCocircuits

section GraphicReductionConnectivity

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq F]

theorem graphic_reduction_no_bridge (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (e : F) : ¬ IsBridge H e := by
  intro he
  exact graphic_reduction_no_coloop G r H j hH e
    ((bridge_iff_coloop H e).1 he)

theorem graphic_reduction_pair_preserves_reaches (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (e f : F) (hne : e ≠ f) :
    ∀ a b : W, H.Reaches a b → (H.restrictEdges (Finset.univ \ {e, f})).Reaches a b := by
  classical
  let x : C1Edge H := ⟨e, (mem_cycleNonColoopEdges_iff H e).2
    (graphic_reduction_no_coloop G r H j hH e)⟩
  let y : C1Edge H := ⟨f, (mem_cycleNonColoopEdges_iff H f).2
    (graphic_reduction_no_coloop G r H j hH f)⟩
  have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
  intro a b hab
  by_contra hn
  have hclass := (C1Class_eq_iff_reachability_loss H x y hxy).2 ⟨a, b, hab, hn⟩
  have hrel := (C1Class_eq_iff H x y).1 hclass
  have hK := (C1Rel_iff_cocircuit H x y hxy).1 hrel
  exact graphic_reduction_no_pair_cocircuit G r H j hH e f hne hK

theorem graphic_reduction_pair_connected (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (hc : ∀ a b : W, H.Reaches a b)
    (e f : F) (hne : e ≠ f) :
    ∀ a b : W, (H.restrictEdges (Finset.univ \ {e, f})).Reaches a b := by
  intro a b
  exact graphic_reduction_pair_preserves_reaches G r H j hH e f hne a b (hc a b)

end GraphicReductionConnectivity

section GraphicReductionComponentwise

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq F]

/-- Deleting at most two edges of a reduced network preserves its connected components. -/
theorem graphic_reduction_preserves_reaches_le_two (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (D : Finset F) (hD : D.card ≤ 2) (a b : W) :
    H.Reaches a b ↔ (H.restrictEdges (Finset.univ \ D)).Reaches a b := by
  classical
  constructor
  · intro hab
    by_contra hn
    obtain ⟨S, hS, hsub⟩ := (cut_reachability_loss_iff H D).1 ⟨a, b, hab, hn⟩
    have hp : 0 < (H.cutEdges S).card := Finset.card_pos.mpr hS
    have hle : (H.cutEdges S).card ≤ 2 := le_trans (Finset.card_le_card hsub) hD
    have hc : (H.cutEdges S).card = 1 ∨ (H.cutEdges S).card = 2 := by omega
    rcases hc with hc | hc
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
      let x : C1Edge H := ⟨e, (mem_cycleNonColoopEdges_iff H e).2
        (graphic_reduction_no_coloop G r H j hH e)⟩
      exact no_singleton_cut H x S he
    · obtain ⟨e, f, hne, hef⟩ := Finset.card_eq_two.mp hc
      let x : C1Edge H := ⟨e, (mem_cycleNonColoopEdges_iff H e).2
        (graphic_reduction_no_coloop G r H j hH e)⟩
      let y : C1Edge H := ⟨f, (mem_cycleNonColoopEdges_iff H f).2
        (graphic_reduction_no_coloop G r H j hH f)⟩
      have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
      have hclass := (C1Class_eq_iff_cut H x y hxy).2 ⟨S, hef⟩
      have hrel := (C1Class_eq_iff H x y).1 hclass
      have hK := (C1Rel_iff_cocircuit H x y hxy).1 hrel
      exact graphic_reduction_no_pair_cocircuit G r H j hH e f hne hK
  · exact H.reaches_of_restrictEdges (Finset.univ \ D)

end GraphicReductionComponentwise


section GraphicFullReduction

universe u v

/-- A common reduced network with its matroid, cycle lattice and connectivity data. -/
theorem graphic_full_reduction_cycles
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (r : C1RepresentativeSystem G) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B)
      (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice),
      H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r ∧
      Set.range j = C1RetainedEdges G r ∧
      (∀ x : G.intCycleLattice, ∀ f : F, (q x).val f = x.val (j f)) ∧
      ((∀ a b : A, G.Reaches a b) → ∀ a b : W, H.Reaches a b) ∧
      (∀ e : F, ¬ IsBridge H e) ∧
      (∀ D : Finset F, D.card ≤ 2 → ∀ a b : W,
        H.Reaches a b ↔ (H.restrictEdges (Finset.univ \ D)).Reaches a b) ∧
      (∀ s : C1RepresentativeSystem G, C1ClassMatroid G r = C1ClassMatroid G s) := by
  classical
  let S : Finset B := (C1ContractedEdges G r).toFinset
  have hS : (S : Set B) = C1ContractedEdges G r := by simp [S]
  obtain ⟨W, F, iW, iF, iD, H, j, q, hH, hq, hconn⟩ :=
    graphic_partial_reduction_cycles G r S hS.le
  let : Fintype W := iW
  let : Fintype F := iF
  let : DecidableEq F := iD
  rw [hS] at hH
  have hr := graphic_remaining_range G H j (C1ContractedEdges G r) hH
  change H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r at hH
  have hr0 : Set.range j = C1RetainedEdges G r := by
    simpa [C1ContractedEdges] using hr
  exact ⟨W, F, iW, iF, iD, H, j, q, hH, hr0, hq, hconn,
    graphic_reduction_no_bridge G r H j hH,
    graphic_reduction_preserves_reaches_le_two G r H j hH,
    classMatroid_representative_independent G r⟩

end GraphicFullReduction


section ConnectedReduction

universe u v

theorem three_edge_connected_reduction
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (r : C1RepresentativeSystem G)
    (hc : ∀ a b : A, G.Reaches a b) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B),
      H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r ∧
      Set.range j = C1RetainedEdges G r ∧
      (∀ a b : W, H.Reaches a b) ∧
      (∀ e : F, ¬ IsBridge H e) ∧
      (∀ e f : F, e ≠ f → ∀ a b : W,
        (H.restrictEdges (Finset.univ \ {e, f})).Reaches a b) ∧
      (∀ s : C1RepresentativeSystem G, C1ClassMatroid G r = C1ClassMatroid G s) := by
  obtain ⟨W, F, iW, iF, iD, H, j, q, hH, hr, hq, hconn, hb, htwo, hi⟩ :=
    graphic_full_reduction_cycles G r
  let : Fintype W := iW
  let : Fintype F := iF
  let : DecidableEq F := iD
  exact ⟨W, F, iW, iF, iD, H, j, hH, hr, hconn hc, hb,
    graphic_reduction_pair_connected G r H j hH (hconn hc), hi⟩

end ConnectedReduction

end Theorie.Reseaux
