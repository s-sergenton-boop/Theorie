import Graphes.GraphicCoordinateTransport
import Fondations.MetricIsometryNormalization

/-! # Metric Torelli theorems for graphic Albanese tori -/

noncomputable section

open Theorie
open scoped BigOperators

namespace Theorie.Reseaux

section ReducedMetricTorelliDirect

variable {V E W F V₂ E₂ W₂ D : Type*}
  [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]
  [Fintype V₂] [Fintype E₂] [DecidableEq E₂]
  [Fintype W₂] [Fintype D] [DecidableEq D]

theorem weightedIsometry_reducedMatroidLengthEquiv
    (G : Network V E) (r : C1RepresentativeSystem G)
    (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (G₂ : Network V₂ E₂) (r₂ : C1RepresentativeSystem G₂)
    (H₂ : Network W₂ D) (j₂ : D ↪ E₂)
    (hH₂ : H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂)
    (ell : F → ℝ) (m : D → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (T : weightedCycleSpan H ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H₂ m hm)
    (hT : ∀ x, T x ∈ weightedIntegralLattice H₂ m hm ↔
      x ∈ weightedIntegralLattice H ell hell) :
    ∃ q : F ≃ D, H.graphicMatroid.mapEquiv q = H₂.graphicMatroid ∧
      ∀ e, m (q e) = ell e := by
  let U := ((weightedCycleEquiv H ell hell).trans T.toLinearEquiv).trans
    (weightedCycleEquiv H₂ m hm).symm
  have hU (x : CycleEuclidean H) :
      U x ∈ intrinsicLattice H₂.intCycleLattice ↔
        x ∈ intrinsicLattice H.intCycleLattice := by
    rw [← weightedIntegral_mem_iff H₂ m hm (U x)]
    have he : weightedCycleEquiv H₂ m hm (U x) =
        T (weightedCycleEquiv H ell hell x) := by simp [U]
    rw [he, hT, weightedIntegral_mem_iff]
  obtain ⟨q, hlen, hs⟩ := weightedIsometry_reducedLengthEquiv
    G r H j hH G₂ r₂ H₂ j₂ hH₂ ell m hell hm T hT
  exact ⟨q, graphicMatroid_map_eq_of_intrinsicSignedTransport H H₂ U hU q hs, hlen⟩

end ReducedMetricTorelliDirect

section ReducedMetricTorelli

variable {V E W F V₂ E₂ W₂ D : Type*}
  [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]
  [Fintype V₂] [Fintype E₂] [DecidableEq E₂]
  [Fintype W₂] [Fintype D] [DecidableEq D]

theorem reduced_metric_torelli
    (G : Network V E) (r : C1RepresentativeSystem G)
    (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (G₂ : Network V₂ E₂) (r₂ : C1RepresentativeSystem G₂)
    (H₂ : Network W₂ D) (j₂ : D ↪ E₂)
    (hH₂ : H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂)
    (ell : F → ℝ) (m : D → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f) :
    (∃ f : WeightedAlbanese H ell hell ≃ᵢ WeightedAlbanese H₂ m hm,
      f 0 = 0) ↔
    (∃ q : F ≃ D, H.graphicMatroid.mapEquiv q = H₂.graphicMatroid ∧
      ∀ e, m (q e) = ell e) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨T, _, hT⟩ :=
      weightedAlbanese_exists_linear_isometric_lift H H₂ ell hell m hm f hf
    exact weightedIsometry_reducedMatroidLengthEquiv
      G r H j hH G₂ r₂ H₂ j₂ hH₂ ell m hell hm T hT
  · rintro ⟨q, hq, hlen⟩
    exact weightedAlbanese_of_lengthPreserving_matroid_iso H H₂ q hq ell m hell hm hlen

end ReducedMetricTorelli

section MetricTorelliReductionTransfer

variable {V E W F V₂ E₂ W₂ D : Type*}
  [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]
  [Fintype V₂] [Fintype E₂] [DecidableEq E₂]
  [Fintype W₂] [Fintype D] [DecidableEq D]

theorem metric_torelli_of_reductions
    (G : Network V E) (r : C1RepresentativeSystem G)
    (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (G₂ : Network V₂ E₂) (r₂ : C1RepresentativeSystem G₂)
    (H₂ : Network W₂ D) (j₂ : D ↪ E₂)
    (hH₂ : H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂)
    (ell : E → ℝ) (m : E₂ → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ e, 0 < m e)
    (l₁ : F → ℝ) (l₂ : D → ℝ)
    (hp₁ : ∀ e, 0 < l₁ e) (hp₂ : ∀ e, 0 < l₂ e)
    (f₁ : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H l₁ hp₁)
    (f₂ : WeightedAlbanese G₂ m hm ≃ᵢ WeightedAlbanese H₂ l₂ hp₂)
    (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0) :
    (∃ f : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese G₂ m hm,
      f 0 = 0) ↔
    (∃ q : F ≃ D, H.graphicMatroid.mapEquiv q = H₂.graphicMatroid ∧
      ∀ e, l₂ (q e) = l₁ e) := by
  rw [← reduced_metric_torelli G r H j hH G₂ r₂ H₂ j₂ hH₂ l₁ l₂ hp₁ hp₂]
  have hi₁ : f₁.symm 0 = 0 := by
    apply f₁.injective
    rw [f₁.apply_symm_apply, hf₁]
  have hi₂ : f₂.symm 0 = 0 := by
    apply f₂.injective
    rw [f₂.apply_symm_apply, hf₂]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f₁.symm.trans (f.trans f₂), ?_⟩
    change f₂ (f (f₁.symm 0)) = 0
    rw [hi₁, hf, hf₂]
  · rintro ⟨f, hf⟩
    refine ⟨f₁.trans (f.trans f₂.symm), ?_⟩
    change f₂.symm (f (f₁ 0)) = 0
    rw [hf₁, hf, hi₂]

end MetricTorelliReductionTransfer

section AggregatedMetricTorelli

variable {V E W F V₂ E₂ W₂ D : Type*}
  [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]
  [Fintype V₂] [Fintype E₂] [DecidableEq E₂]
  [Fintype W₂] [Fintype D] [DecidableEq D]

theorem metric_torelli_aggregated_of_reductions
    (G : Network V E) (r : C1RepresentativeSystem G)
    (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (G₂ : Network V₂ E₂) (r₂ : C1RepresentativeSystem G₂)
    (H₂ : Network W₂ D) (j₂ : D ↪ E₂)
    (hH₂ : H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂)
    (ell : E → ℝ) (m : E₂ → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ e, 0 < m e)
    (b₁ : C1Classes G ≃ F) (b₂ : C1Classes G₂ ≃ D)
    (l₁ : F → ℝ) (l₂ : D → ℝ)
    (hl₁ : ∀ c, l₁ (b₁ c) = C1AggregatedLength G ell c)
    (hl₂ : ∀ c, l₂ (b₂ c) = C1AggregatedLength G₂ m c)
    (hp₁ : ∀ e, 0 < l₁ e) (hp₂ : ∀ e, 0 < l₂ e)
    (f₁ : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H l₁ hp₁)
    (f₂ : WeightedAlbanese G₂ m hm ≃ᵢ WeightedAlbanese H₂ l₂ hp₂)
    (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0) :
    (∃ f : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese G₂ m hm,
      f 0 = 0) ↔
    (∃ (q : F ≃ D) (p : C1Classes G ≃ C1Classes G₂),
      H.graphicMatroid.mapEquiv q = H₂.graphicMatroid ∧
      (∀ c, b₂ (p c) = q (b₁ c)) ∧
      (∀ c, C1AggregatedLength G₂ m (p c) = C1AggregatedLength G ell c) ∧
      (∀ e, l₂ (q e) = l₁ e)) := by
  rw [metric_torelli_of_reductions G r H j hH G₂ r₂ H₂ j₂ hH₂
    ell m hell hm l₁ l₂ hp₁ hp₂ f₁ f₂ hf₁ hf₂]
  constructor
  · rintro ⟨q, hq, hlen⟩
    let p := b₁.trans (q.trans b₂.symm)
    have hp (c : C1Classes G) : b₂ (p c) = q (b₁ c) := by simp [p]
    refine ⟨q, p, hq, hp, ?_, hlen⟩
    intro c
    rw [← hl₂ (p c), hp c, hlen, hl₁]
  · rintro ⟨q, _, hq, _, _, hlen⟩
    exact ⟨q, hq, hlen⟩

end AggregatedMetricTorelli

section GeneralMetricTorelli

universe u v u₂ v₂

theorem metric_torelli_pointed
    {V : Type u} {E : Type v} {V₂ : Type u₂} {E₂ : Type v₂}
    [Fintype V] [Fintype E] [DecidableEq E]
    [Fintype V₂] [Fintype E₂] [DecidableEq E₂]
    (G : Network V E) (G₂ : Network V₂ E₂)
    (ell : E → ℝ) (m : E₂ → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ e, 0 < m e)
    (r : C1RepresentativeSystem G) (r₂ : C1RepresentativeSystem G₂) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ E)
      (W₂ : Type u₂) (D : Type v₂) (_ : Fintype W₂) (_ : Fintype D)
      (_ : DecidableEq D) (H₂ : Network W₂ D) (j₂ : D ↪ E₂)
      (b₁ : C1Classes G ≃ F) (b₂ : C1Classes G₂ ≃ D)
      (l₁ : F → ℝ) (l₂ : D → ℝ),
      H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r ∧
      H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂ ∧
      Set.range j = C1RetainedEdges G r ∧
      Set.range j₂ = C1RetainedEdges G₂ r₂ ∧
      (∀ c, j (b₁ c) = (r.val c).val) ∧
      (∀ c, j₂ (b₂ c) = (r₂.val c).val) ∧
      (∀ c, l₁ (b₁ c) = C1AggregatedLength G ell c) ∧
      (∀ c, l₂ (b₂ c) = C1AggregatedLength G₂ m c) ∧
      (∀ e, 0 < l₁ e) ∧ (∀ e, 0 < l₂ e) ∧
      ((∃ f : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese G₂ m hm,
        f 0 = 0) ↔
        (∃ (q : F ≃ D) (p : C1Classes G ≃ C1Classes G₂),
          H.graphicMatroid.mapEquiv q = H₂.graphicMatroid ∧
          (∀ c, b₂ (p c) = q (b₁ c)) ∧
          (∀ c, C1AggregatedLength G₂ m (p c) = C1AggregatedLength G ell c) ∧
          (∀ e, l₂ (q e) = l₁ e))) := by
  obtain ⟨W, F, iW, iF, dF, H, j, b₁, l₁, hp₁, hH, hj, hb₁, hl₁, f₁, hf₁⟩ :=
    metric_reduction G ell hell r
  obtain ⟨W₂, D, iW₂, iD, dD, H₂, j₂, b₂, l₂, hp₂, hH₂, hj₂, hb₂, hl₂, f₂, hf₂⟩ :=
    metric_reduction G₂ m hm r₂
  exact ⟨W, F, iW, iF, dF, H, j, W₂, D, iW₂, iD, dD, H₂, j₂,
    b₁, b₂, l₁, l₂, hH, hH₂, hj, hj₂, hb₁, hb₂, hl₁, hl₂, hp₁, hp₂,
    metric_torelli_aggregated_of_reductions G r H j hH G₂ r₂ H₂ j₂ hH₂
      ell m hell hm b₁ b₂ l₁ l₂ hl₁ hl₂ hp₁ hp₂ f₁ f₂ hf₁ hf₂⟩

end GeneralMetricTorelli

section UnpointedMetricTorelli

variable {V E W F : Type*}
  [Fintype E]
  [Fintype F]

theorem weightedAlbanese_isometry_exists_zero_iff
    (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f) :
    Nonempty (WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H m hm) ↔
    ∃ f : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H m hm,
      f 0 = 0 :=
  isometryEquiv_exists_zero_iff

end UnpointedMetricTorelli

section UnpointedReducedMetricTorelli

variable {V E W F V₂ E₂ W₂ D : Type*}
  [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]
  [Fintype V₂] [Fintype E₂] [DecidableEq E₂]
  [Fintype W₂] [Fintype D] [DecidableEq D]

theorem reduced_metric_torelli_unpointed
    (G : Network V E) (r : C1RepresentativeSystem G)
    (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (G₂ : Network V₂ E₂) (r₂ : C1RepresentativeSystem G₂)
    (H₂ : Network W₂ D) (j₂ : D ↪ E₂)
    (hH₂ : H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂)
    (ell : F → ℝ) (m : D → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f) :
    Nonempty (WeightedAlbanese H ell hell ≃ᵢ WeightedAlbanese H₂ m hm) ↔
    (∃ q : F ≃ D, H.graphicMatroid.mapEquiv q = H₂.graphicMatroid ∧
      ∀ e, m (q e) = ell e) :=
  (weightedAlbanese_isometry_exists_zero_iff H H₂ ell m hell hm).trans
    (reduced_metric_torelli G r H j hH G₂ r₂ H₂ j₂ hH₂ ell m hell hm)

end UnpointedReducedMetricTorelli

section GeneralUnpointedMetricTorelli

universe u v u₂ v₂

theorem metric_torelli
    {V : Type u} {E : Type v} {V₂ : Type u₂} {E₂ : Type v₂}
    [Fintype V] [Fintype E] [DecidableEq E]
    [Fintype V₂] [Fintype E₂] [DecidableEq E₂]
    (G : Network V E) (G₂ : Network V₂ E₂)
    (ell : E → ℝ) (m : E₂ → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ e, 0 < m e)
    (r : C1RepresentativeSystem G) (r₂ : C1RepresentativeSystem G₂) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ E)
      (W₂ : Type u₂) (D : Type v₂) (_ : Fintype W₂) (_ : Fintype D)
      (_ : DecidableEq D) (H₂ : Network W₂ D) (j₂ : D ↪ E₂)
      (b₁ : C1Classes G ≃ F) (b₂ : C1Classes G₂ ≃ D)
      (l₁ : F → ℝ) (l₂ : D → ℝ),
      H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r ∧
      H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂ ∧
      Set.range j = C1RetainedEdges G r ∧
      Set.range j₂ = C1RetainedEdges G₂ r₂ ∧
      (∀ c, j (b₁ c) = (r.val c).val) ∧
      (∀ c, j₂ (b₂ c) = (r₂.val c).val) ∧
      (∀ c, l₁ (b₁ c) = C1AggregatedLength G ell c) ∧
      (∀ c, l₂ (b₂ c) = C1AggregatedLength G₂ m c) ∧
      (∀ e, 0 < l₁ e) ∧ (∀ e, 0 < l₂ e) ∧
      (Nonempty (WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese G₂ m hm) ↔
        (∃ (q : F ≃ D) (p : C1Classes G ≃ C1Classes G₂),
          H.graphicMatroid.mapEquiv q = H₂.graphicMatroid ∧
          (∀ c, b₂ (p c) = q (b₁ c)) ∧
          (∀ c, C1AggregatedLength G₂ m (p c) = C1AggregatedLength G ell c) ∧
          (∀ e, l₂ (q e) = l₁ e))) := by
  rw [weightedAlbanese_isometry_exists_zero_iff G G₂ ell m hell hm]
  exact metric_torelli_pointed G G₂ ell m hell hm r r₂

end GeneralUnpointedMetricTorelli

end Theorie.Reseaux
