import Graphes.WhitneyCircuits
import Graphes.WhitneyTwoIsomorphism
import Graphes.EuclideanIncidenceLattices
import Graphes.GraphicLatticeIndecomposability

/-! # Integral lattice isometries induced by Whitney transformations -/

noncomputable section

namespace Theorie.Reseaux


section WhitneyIdentificationMetric

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

theorem whitneyIdentify_cycleLattice_eq (G : Network V E)
    (a b : V) (hne : a ≠ b) (hab : ¬ G.Reaches a b) :
    (whitneyIdentify G a b hne).intCycleLattice = G.intCycleLattice := by
  obtain ⟨S, ha, hb, hS⟩ := whitney_component_stable G a b hab
  ext x
  exact whitneyIdentify_cycle_iff G a b hne S ha hb hS x

def whitneyIdentifyCycleEquiv (G : Network V E)
    (a b : V) (hne : a ≠ b) (hab : ¬ G.Reaches a b) :
    G.intCycleLattice ≃ₗ[ℤ] (whitneyIdentify G a b hne).intCycleLattice :=
  restrictIntegralEquiv _ _ (LinearEquiv.refl ℤ (E → ℤ))
    (fun x => by
      change x ∈ (whitneyIdentify G a b hne).intCycleLattice ↔ x ∈ G.intCycleLattice
      rw [whitneyIdentify_cycleLattice_eq G a b hne hab])

theorem whitneyIdentifyCycleEquiv_apply (G : Network V E)
    (a b : V) (hne : a ≠ b) (hab : ¬ G.Reaches a b)
    (x : G.intCycleLattice) :
    (whitneyIdentifyCycleEquiv G a b hne hab x : E → ℤ) = x.val := rfl

theorem whitneyIdentifyCycleEquiv_inner (G : Network V E)
    (a b : V) (hne : a ≠ b) (hab : ¬ G.Reaches a b)
    (x y : G.intCycleLattice) :
    inner ℝ (integralEmbedding (whitneyIdentifyCycleEquiv G a b hne hab x : E → ℤ))
      (integralEmbedding (whitneyIdentifyCycleEquiv G a b hne hab y : E → ℤ)) =
    inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := rfl

theorem whitneySplit_cycleLattice_eq (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E) (H : Network V E)
    (h : whitneyIsSplit G H a hne) :
    G.intCycleLattice = H.intCycleLattice := by
  obtain ⟨hc, hg⟩ := h
  rw [← hg]
  exact whitneyIdentify_cycleLattice_eq H a b hne hc

def whitneySplitCycleEquiv (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E) (H : Network V E)
    (h : whitneyIsSplit G H a hne) :
    G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice :=
  restrictIntegralEquiv _ _ (LinearEquiv.refl ℤ (E → ℤ))
    (fun x => by
      change x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice
      rw [whitneySplit_cycleLattice_eq a b hne G H h])

theorem whitneySplitCycleEquiv_apply (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E) (H : Network V E)
    (h : whitneyIsSplit G H a hne) (x : G.intCycleLattice) :
    (whitneySplitCycleEquiv a b hne G H h x : E → ℤ) = x.val := rfl

theorem whitneySplitCycleEquiv_inner (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E) (H : Network V E)
    (h : whitneyIsSplit G H a hne) (x y : G.intCycleLattice) :
    inner ℝ (integralEmbedding (whitneySplitCycleEquiv a b hne G H h x : E → ℤ))
      (integralEmbedding (whitneySplitCycleEquiv a b hne G H h y : E → ℤ)) =
    inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := rfl

end WhitneyIdentificationMetric


section WhitneyTwistMetric

variable {A B E F : Type*} [DecidableEq B] [Fintype B] [Fintype E] [Fintype F]

def whitneyTwistCycleEquiv (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    (whitneyDirect P Q a₀ a₁ b₀ b₁).intCycleLattice ≃ₗ[ℤ]
      (whitneyCrossed P Q a₀ a₁ b₀ b₁).intCycleLattice :=
  restrictIntegralEquiv _ _
    (signedEdgeEquiv (Sum.elim (fun _ : E => false) (fun _ : F => true)))
    (fun x => (whitneyFlip_cycle_iff P Q a₀ a₁ b₀ b₁ ha hb x).symm)

theorem whitneyTwistCycleEquiv_apply (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x : (whitneyDirect P Q a₀ a₁ b₀ b₁).intCycleLattice) :
    (whitneyTwistCycleEquiv P Q a₀ a₁ b₀ b₁ ha hb x : E ⊕ F → ℤ) =
      whitneyFlip x.val := rfl

theorem whitneyTwistCycleEquiv_inl (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x : (whitneyDirect P Q a₀ a₁ b₀ b₁).intCycleLattice) (e : E) :
    (whitneyTwistCycleEquiv P Q a₀ a₁ b₀ b₁ ha hb x).val (Sum.inl e) =
      x.val (Sum.inl e) := rfl

theorem whitneyTwistCycleEquiv_inr (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x : (whitneyDirect P Q a₀ a₁ b₀ b₁).intCycleLattice) (e : F) :
    (whitneyTwistCycleEquiv P Q a₀ a₁ b₀ b₁ ha hb x).val (Sum.inr e) =
      -x.val (Sum.inr e) := rfl

theorem whitneyTwistCycleEquiv_inner (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x y : (whitneyDirect P Q a₀ a₁ b₀ b₁).intCycleLattice) :
    inner ℝ (integralEmbedding (whitneyTwistCycleEquiv P Q a₀ a₁ b₀ b₁ ha hb x).val)
      (integralEmbedding (whitneyTwistCycleEquiv P Q a₀ a₁ b₀ b₁ ha hb y).val) =
    inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  exact signedEdgeEquiv_inner
    (Sum.elim (fun _ : E => false) (fun _ : F => true)) x.val y.val

end WhitneyTwistMetric


section IntegralCutOrthogonalCharacterization

variable {V E : Type*} [Fintype V] [Fintype E]

theorem intCutLattice_iff_orthogonal_intCycles (G : Network V E)
    (x : E → ℤ) :
    x ∈ G.intCutLattice ↔
      ∀ y ∈ G.intCycleLattice,
        inner ℝ (integralEmbedding x) (integralEmbedding y) = 0 := by
  classical
  constructor
  · intro hx y hy
    apply euclideanLattices_orthogonal G
    · exact (mem_euclideanLattice_iff G.intCutLattice _).mpr ⟨x, hx, rfl⟩
    · exact (mem_euclideanLattice_iff G.intCycleLattice _).mpr ⟨y, hy, rfl⟩
  · intro hx
    apply intCut_mem_of_cycle_annihilator G x
    intro y hy
    have h := hx y hy
    rw [real_inner_comm, integralEmbedding_inner] at h
    exact_mod_cast h

end IntegralCutOrthogonalCharacterization


section IntegralCutMetricTransport

variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

theorem intCutLattice_transport_of_cycle_transport
    (G : Network V E) (H : Network W F)
    (T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ))
    (hc : ∀ x, T x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice)
    (hm : ∀ x y, inner ℝ (integralEmbedding (T x)) (integralEmbedding (T y)) =
      inner ℝ (integralEmbedding x) (integralEmbedding y))
    (x : E → ℤ) :
    T x ∈ H.intCutLattice ↔ x ∈ G.intCutLattice := by
  rw [intCutLattice_iff_orthogonal_intCycles H,
    intCutLattice_iff_orthogonal_intCycles G]
  constructor
  · intro hx y hy
    have he := hx (T y) ((hc y).mpr hy)
    rw [hm x y] at he
    exact he
  · intro hx z hz
    obtain ⟨y, rfl⟩ := T.surjective z
    rw [hm x y]
    exact hx y ((hc y).mp hz)

def cutEquivOfCycleTransport
    (G : Network V E) (H : Network W F)
    (T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ))
    (hc : ∀ x, T x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice)
    (hm : ∀ x y, inner ℝ (integralEmbedding (T x)) (integralEmbedding (T y)) =
      inner ℝ (integralEmbedding x) (integralEmbedding y)) :
    G.intCutLattice ≃ₗ[ℤ] H.intCutLattice :=
  restrictIntegralEquiv _ _ T (intCutLattice_transport_of_cycle_transport G H T hc hm)

theorem cutEquivOfCycleTransport_apply
    (G : Network V E) (H : Network W F)
    (T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ))
    (hc : ∀ x, T x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice)
    (hm : ∀ x y, inner ℝ (integralEmbedding (T x)) (integralEmbedding (T y)) =
      inner ℝ (integralEmbedding x) (integralEmbedding y))
    (x : G.intCutLattice) :
    (cutEquivOfCycleTransport G H T hc hm x).val = T x.val := rfl

theorem cutEquivOfCycleTransport_inner
    (G : Network V E) (H : Network W F)
    (T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ))
    (hc : ∀ x, T x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice)
    (hm : ∀ x y, inner ℝ (integralEmbedding (T x)) (integralEmbedding (T y)) =
      inner ℝ (integralEmbedding x) (integralEmbedding y))
    (x y : G.intCutLattice) :
    inner ℝ (integralEmbedding (cutEquivOfCycleTransport G H T hc hm x).val)
      (integralEmbedding (cutEquivOfCycleTransport G H T hc hm y).val) =
    inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  exact hm x.val y.val

end IntegralCutMetricTransport


section WhitneyIdentificationCutMetric

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def whitneyIdentifyCutEquiv (G : Network V E)
    (a b : V) (hne : a ≠ b) (hab : ¬ G.Reaches a b) :
    G.intCutLattice ≃ₗ[ℤ] (whitneyIdentify G a b hne).intCutLattice :=
  cutEquivOfCycleTransport G (whitneyIdentify G a b hne)
    (LinearEquiv.refl ℤ (E → ℤ))
    (fun x => by
      change x ∈ (whitneyIdentify G a b hne).intCycleLattice ↔ x ∈ G.intCycleLattice
      rw [whitneyIdentify_cycleLattice_eq G a b hne hab])
    (fun _ _ => rfl)

theorem whitneyIdentifyCutEquiv_inner (G : Network V E)
    (a b : V) (hne : a ≠ b) (hab : ¬ G.Reaches a b)
    (x y : G.intCutLattice) :
    inner ℝ (integralEmbedding (whitneyIdentifyCutEquiv G a b hne hab x).val)
      (integralEmbedding (whitneyIdentifyCutEquiv G a b hne hab y).val) =
    inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := rfl

def whitneySplitCutEquiv (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E) (H : Network V E)
    (h : whitneyIsSplit G H a hne) :
    G.intCutLattice ≃ₗ[ℤ] H.intCutLattice :=
  cutEquivOfCycleTransport G H (LinearEquiv.refl ℤ (E → ℤ))
    (fun x => by
      change x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice
      rw [whitneySplit_cycleLattice_eq a b hne G H h])
    (fun _ _ => rfl)

theorem whitneySplitCutEquiv_inner (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E) (H : Network V E)
    (h : whitneyIsSplit G H a hne) (x y : G.intCutLattice) :
    inner ℝ (integralEmbedding (whitneySplitCutEquiv a b hne G H h x).val)
      (integralEmbedding (whitneySplitCutEquiv a b hne G H h y).val) =
    inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := rfl

end WhitneyIdentificationCutMetric

section WhitneyTwistCutMetric

variable {A B E F : Type*} [Fintype A] [Fintype B] [DecidableEq B] [Fintype E] [Fintype F]

def whitneyTwistCutEquiv (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    (whitneyDirect P Q a₀ a₁ b₀ b₁).intCutLattice ≃ₗ[ℤ]
      (whitneyCrossed P Q a₀ a₁ b₀ b₁).intCutLattice :=
  cutEquivOfCycleTransport (whitneyDirect P Q a₀ a₁ b₀ b₁)
    (whitneyCrossed P Q a₀ a₁ b₀ b₁)
    (signedEdgeEquiv (Sum.elim (fun _ : E => false) (fun _ : F => true)))
    (fun x => (whitneyFlip_cycle_iff P Q a₀ a₁ b₀ b₁ ha hb x).symm)
    (signedEdgeEquiv_inner _)

theorem whitneyTwistCutEquiv_apply (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x : (whitneyDirect P Q a₀ a₁ b₀ b₁).intCutLattice) :
    (whitneyTwistCutEquiv P Q a₀ a₁ b₀ b₁ ha hb x).val = whitneyFlip x.val := rfl

theorem whitneyTwistCutEquiv_inner (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x y : (whitneyDirect P Q a₀ a₁ b₀ b₁).intCutLattice) :
    inner ℝ (integralEmbedding (whitneyTwistCutEquiv P Q a₀ a₁ b₀ b₁ ha hb x).val)
      (integralEmbedding (whitneyTwistCutEquiv P Q a₀ a₁ b₀ b₁ ha hb y).val) =
    inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) :=
  signedEdgeEquiv_inner _ x.val y.val

end WhitneyTwistCutMetric


section WhitneyMetricRelation

variable {V W U E F K : Type*} [Fintype E] [Fintype F] [Fintype K]

def WhitneyMetricTransport (G : Network V E) (H : Network W F) : Prop :=
  ∃ T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ),
    (∀ x, T x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice) ∧
    (∀ x y, inner ℝ (integralEmbedding (T x)) (integralEmbedding (T y)) =
      inner ℝ (integralEmbedding x) (integralEmbedding y))

theorem whitneyMetricTransport_refl (G : Network V E) :
    WhitneyMetricTransport G G := by
  exact ⟨LinearEquiv.refl ℤ (E → ℤ), fun _ => Iff.rfl, fun _ _ => rfl⟩

theorem whitneyMetricTransport_symm {G : Network V E} {H : Network W F}
    (h : WhitneyMetricTransport G H) : WhitneyMetricTransport H G := by
  obtain ⟨T, hc, hm⟩ := h
  refine ⟨T.symm, ?_, ?_⟩
  · intro x
    have he := (hc (T.symm x)).symm
    simpa only [T.apply_symm_apply] using he
  · intro x y
    have he := (hm (T.symm x) (T.symm y)).symm
    simpa only [T.apply_symm_apply] using he

theorem whitneyMetricTransport_trans
    {G : Network V E} {H : Network W F} {J : Network U K}
    (hGH : WhitneyMetricTransport G H) (hHJ : WhitneyMetricTransport H J) :
    WhitneyMetricTransport G J := by
  obtain ⟨T, hc, hm⟩ := hGH
  obtain ⟨S, hd, hn⟩ := hHJ
  refine ⟨T.trans S, ?_, ?_⟩
  · intro x
    exact (hd (T x)).trans (hc x)
  · intro x y
    exact (hn (T x) (T y)).trans (hm x y)

end WhitneyMetricRelation


section WhitneyIsolatedMetric

open scoped Matrix BigOperators

variable {V E : Type*} [Fintype E]

theorem whitneyRemoveIsolated_cycleLattice_eq (G : Network V E) :
    (whitneyRemoveIsolated G).intCycleLattice = G.intCycleLattice := by
  classical
  have hi (v : V) (hv : whitneyIsolated G v) (e : E) :
      G.incidence ℤ v e = 0 := by
    simp [Network.incidence, (hv e).1, (hv e).2]
  have hr (v : {v : V // ¬ whitneyIsolated G v}) (e : E) :
      (whitneyRemoveIsolated G).incidence ℤ v e = G.incidence ℤ v.val e := by
    simp [Network.incidence, whitneyRemoveIsolated, Subtype.ext_iff]
  have hb (v : {v : V // ¬ whitneyIsolated G v}) (x : E → ℤ) :
      ((whitneyRemoveIsolated G).incidence ℤ *ᵥ x) v =
        (G.incidence ℤ *ᵥ x) v.val := by
    simp only [Matrix.mulVec, dotProduct, hr]
  ext x
  change (whitneyRemoveIsolated G).incidence ℤ *ᵥ x = 0 ↔ G.incidence ℤ *ᵥ x = 0
  constructor
  · intro hx
    funext v
    change (G.incidence ℤ *ᵥ x) v = 0
    by_cases hv : whitneyIsolated G v
    · simp [Matrix.mulVec, dotProduct, hi v hv]
    · rw [← hb ⟨v, hv⟩ x, hx]
      rfl
  · intro hx
    funext v
    change ((whitneyRemoveIsolated G).incidence ℤ *ᵥ x) v = 0
    rw [hb, hx]
    rfl

theorem whitneyRemoveIsolated_metricTransport (G : Network V E) :
    WhitneyMetricTransport G (whitneyRemoveIsolated G) := by
  refine ⟨LinearEquiv.refl ℤ (E → ℤ), ?_, fun _ _ => rfl⟩
  intro x
  change x ∈ (whitneyRemoveIsolated G).intCycleLattice ↔ x ∈ G.intCycleLattice
  rw [whitneyRemoveIsolated_cycleLattice_eq G]

end WhitneyIsolatedMetric


section ElementaryMetricTransport

variable {V U E F : Type*} [Fintype E] [Fintype F]

theorem whitneyIdentify_metricTransport [Fintype V] [DecidableEq V]
    (G : Network V E) (a b : V) (hne : a ≠ b) (h : ¬ G.Reaches a b) :
    WhitneyMetricTransport G (whitneyIdentify G a b hne) := by
  refine ⟨LinearEquiv.refl ℤ (E → ℤ), ?_, fun _ _ => rfl⟩
  intro x
  change x ∈ (whitneyIdentify G a b hne).intCycleLattice ↔ x ∈ G.intCycleLattice
  rw [whitneyIdentify_cycleLattice_eq G a b hne h]

theorem whitneySplit_metricTransport [Fintype V] [DecidableEq V]
    (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E) (H : Network V E)
    (h : whitneyIsSplit G H a hne) :
    WhitneyMetricTransport G H := by
  refine ⟨LinearEquiv.refl ℤ (E → ℤ), ?_, fun _ _ => rfl⟩
  intro x
  change x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice
  rw [whitneySplit_cycleLattice_eq a b hne G H h]

theorem whitneyReindexVertices_metricTransport
    (G : Network V E) (a : U ≃ V) :
    WhitneyMetricTransport G (G.reindexVertices a) := by
  refine ⟨LinearEquiv.refl ℤ (E → ℤ), ?_, fun _ _ => rfl⟩
  intro x
  change x ∈ (G.reindexVertices a).intCycleLattice ↔ x ∈ G.intCycleLattice
  rw [vertexRelabel_cycle_eq G a]

theorem whitneyReorient_metricTransport (G : Network V E) (m : E → Bool) :
    WhitneyMetricTransport G (G.reorient m) :=
  ⟨signedEdgeEquiv m, signedEdgeEquiv_mem_cycle_iff G m, signedEdgeEquiv_inner m⟩

theorem whitneyReindexEdges_metricTransport (G : Network V F) (a : E ≃ F) :
    WhitneyMetricTransport G (G.reindexEdges a) :=
  ⟨edgeRelabelEquiv a, edgeRelabelEquiv_mem_cycle_iff G a, edgeRelabelEquiv_inner a⟩

end ElementaryMetricTransport

section TwistMetricTransport

variable {A B E F K : Type*} [Fintype B] [DecidableEq B]
  [Fintype E] [Fintype F] [Fintype K]

theorem whitneyTwist_metricTransport (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    WhitneyMetricTransport (whitneyDirect P Q a₀ a₁ b₀ b₁)
      (whitneyCrossed P Q a₀ a₁ b₀ b₁) :=
  ⟨signedEdgeEquiv (Sum.elim (fun _ : E => false) (fun _ : F => true)),
    fun x => (whitneyFlip_cycle_iff P Q a₀ a₁ b₀ b₁ ha hb x).symm,
    signedEdgeEquiv_inner _⟩

theorem whitneyReindexedTwist_metricTransport (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (e : K ≃ E ⊕ F) :
    WhitneyMetricTransport ((whitneyDirect P Q a₀ a₁ b₀ b₁).reindexEdges e)
      ((whitneyCrossed P Q a₀ a₁ b₀ b₁).reindexEdges e) := by
  exact whitneyMetricTransport_trans
    (whitneyMetricTransport_symm (whitneyReindexEdges_metricTransport _ e))
    (whitneyMetricTransport_trans
      (whitneyTwist_metricTransport P Q a₀ a₁ b₀ b₁ ha hb)
      (whitneyReindexEdges_metricTransport _ e))

end TwistMetricTransport


section WhitneyMetricClosure

universe u v w

variable {K : Type v} [Fintype K]

theorem whitneyElementary_metricTransport
    {X Y : WhitneyNetwork.{u, v} K}
    (h : WhitneyElementary.{u, v, w} K X Y) :
    WhitneyMetricTransport X.network Y.network := by
  cases h with
  | removeIsolated G =>
    exact whitneyRemoveIsolated_metricTransport G
  | identify G a b hne h =>
    exact whitneyIdentify_metricTransport G a b hne h
  | split a b hne G H h =>
    exact whitneySplit_metricTransport a b hne G H h
  | twist P Q a₀ a₁ b₀ b₁ ha hb e =>
    exact whitneyReindexedTwist_metricTransport P Q a₀ a₁ b₀ b₁ ha hb e
  | reindexVertices G a =>
    exact whitneyReindexVertices_metricTransport G a
  | reorient G m =>
    exact whitneyReorient_metricTransport G m

theorem whitneyEquivalent_metricTransport
    {X Y : WhitneyNetwork.{u, v} K}
    (h : WhitneyEquivalent.{u, v, w} K X Y) :
    WhitneyMetricTransport X.network Y.network := by
  apply whitneyEquivalent_minimal
    (fun A B => WhitneyMetricTransport A.network B.network) _ _ h
  · constructor
    · intro A
      exact whitneyMetricTransport_refl A.network
    · intro A B hab
      exact whitneyMetricTransport_symm hab
    · intro A B C hab hbc
      exact whitneyMetricTransport_trans hab hbc
  · intro A B hab
    exact whitneyElementary_metricTransport hab

end WhitneyMetricClosure


section WhitneyTwoIsomorphicMetric

variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

theorem whitneyVertexRepresentative_metricTransport (G : Network V E) :
    WhitneyMetricTransport G (whitneyVertexRepresentative.{0} G) := by
  unfold whitneyVertexRepresentative
  exact whitneyReindexVertices_metricTransport G _

theorem whitneyTwoIsomorphic_metricTransport
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (h : WhitneyTwoIsomorphic G H f) :
    WhitneyMetricTransport G H := by
  unfold WhitneyTwoIsomorphic at h
  have hm := whitneyEquivalent_metricTransport h
  change WhitneyMetricTransport (whitneyVertexRepresentative.{0} G)
    ((whitneyVertexRepresentative.{0} H).reindexEdges f) at hm
  exact whitneyMetricTransport_trans
    (whitneyVertexRepresentative_metricTransport G)
    (whitneyMetricTransport_trans hm
      (whitneyMetricTransport_symm
        (whitneyMetricTransport_trans
          (whitneyVertexRepresentative_metricTransport H)
          (whitneyReindexEdges_metricTransport (whitneyVertexRepresentative.{0} H) f))))

theorem whitneyTwoIsomorphic_joint_lattice_transport
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (h : WhitneyTwoIsomorphic G H f) :
    ∃ T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ),
      (∀ x, T x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice) ∧
      (∀ x, T x ∈ H.intCutLattice ↔ x ∈ G.intCutLattice) ∧
      (∀ x y, inner ℝ (integralEmbedding (T x)) (integralEmbedding (T y)) =
        inner ℝ (integralEmbedding x) (integralEmbedding y)) := by
  obtain ⟨T, hc, hm⟩ := whitneyTwoIsomorphic_metricTransport G H f h
  exact ⟨T, hc, intCutLattice_transport_of_cycle_transport G H T hc hm, hm⟩

end WhitneyTwoIsomorphicMetric


section WhitneyLatticeIsometries

variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

theorem whitneyTwoIsomorphic_lattice_isometries
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (h : WhitneyTwoIsomorphic G H f) :
    ∃ (C : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
      (D : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice),
      (∀ x y : G.intCycleLattice,
        inner ℝ (integralEmbedding (C x).val) (integralEmbedding (C y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) ∧
      (∀ x y : G.intCutLattice,
        inner ℝ (integralEmbedding (D x).val) (integralEmbedding (D y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) := by
  obtain ⟨T, hc, hd, hm⟩ := whitneyTwoIsomorphic_joint_lattice_transport G H f h
  refine ⟨restrictIntegralEquiv _ _ T hc, restrictIntegralEquiv _ _ T hd, ?_, ?_⟩
  · intro x y
    exact hm x.val y.val
  · intro x y
    exact hm x.val y.val

end WhitneyLatticeIsometries

end Theorie.Reseaux
