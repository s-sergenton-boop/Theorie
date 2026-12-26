import Graphes.EuclideanIncidenceLattices
import Fondations.IntegralLatticeQuotient

/-! # Metric Albanese of a finite-edge network -/

noncomputable section

namespace Theorie.Reseaux

open Theorie


variable {V E : Type*} [Fintype E]

abbrev CycleEuclidean (G : Network V E) := euclideanSpan G.intCycleLattice

abbrev CycleIntegral (G : Network V E) : AddSubgroup (CycleEuclidean G) :=
  (intrinsicLattice G.intCycleLattice).toAddSubgroup

instance cycleIntegralDiscrete (G : Network V E) :
    DiscreteTopology (CycleIntegral G) :=
  intrinsicLattice_discrete G.intCycleLattice

instance cycleIntegralClosed (G : Network V E) :
    IsClosed (CycleIntegral G : Set (CycleEuclidean G)) := by
  infer_instance

abbrev Albanese (G : Network V E) := CycleEuclidean G ⧸ CycleIntegral G

def albaneseProjection (G : Network V E) :
    CycleEuclidean G →+ Albanese G :=
  QuotientAddGroup.mk' (CycleIntegral G)

theorem albaneseProjection_surjective (G : Network V E) :
    Function.Surjective (albaneseProjection G) := by
  exact QuotientAddGroup.mk_surjective

theorem albaneseProjection_norm (G : Network V E) (x : CycleEuclidean G) :
    ‖albaneseProjection G x‖ =
      Metric.infDist x (CycleIntegral G : Set (CycleEuclidean G)) := by
  exact QuotientAddGroup.norm_mk x

theorem albaneseProjection_dist (G : Network V E) (x y : CycleEuclidean G) :
    dist (albaneseProjection G x) (albaneseProjection G y) =
      Metric.infDist (x - y) (CycleIntegral G : Set (CycleEuclidean G)) := by
  exact quotient_projection_dist (CycleIntegral G) x y

theorem albaneseProjection_covering (G : Network V E) :
    IsCoveringMap (albaneseProjection G) := by
  exact quotient_projection_covering (CycleIntegral G)

theorem albanese_compact (G : Network V E) :
    CompactSpace (Albanese G) := by
  let := intrinsicLattice_discrete G.intCycleLattice
  let := intrinsicLattice_isZLattice G.intCycleLattice
  exact integralLattice_quotient_compact (intrinsicLattice G.intCycleLattice)

section AlbaneseIsometries

variable {W F : Type*} [Fintype F]

theorem albanese_exists_linear_isometric_lift
    (G : Network V E) (H : Network W F)
    (f : Albanese G ≃ᵢ Albanese H) (hf : f 0 = 0) :
    ∃ e : CycleEuclidean G ≃ₗᵢ[ℝ] CycleEuclidean H,
      albaneseProjection H ∘ e = f ∘ albaneseProjection G ∧
      ∀ x : CycleEuclidean G, e x ∈ CycleIntegral H ↔ x ∈ CycleIntegral G := by
  exact quotient_exists_linear_isometric_lift (CycleIntegral G) (CycleIntegral H) f hf

theorem albanese_exists_quotient_isometry
    (G : Network V E) (H : Network W F)
    (e : CycleEuclidean G ≃ₗᵢ[ℝ] CycleEuclidean H)
    (he : ∀ x : CycleEuclidean G, e x ∈ CycleIntegral H ↔ x ∈ CycleIntegral G) :
    ∃ f : Albanese G ≃ᵢ Albanese H,
      f 0 = 0 ∧ albaneseProjection H ∘ e = f ∘ albaneseProjection G := by
  exact quotient_exists_quotient_isometry (CycleIntegral G) (CycleIntegral H) e he

theorem cycleLattice_exists_real_isometric_extension
    (G : Network V E) (H : Network W F)
    (f : intrinsicLattice G.intCycleLattice ≃ₗ[ℤ] intrinsicLattice H.intCycleLattice)
    (hf : ∀ x y : intrinsicLattice G.intCycleLattice,
      inner ℝ (f x).val (f y).val = inner ℝ x.val y.val) :
    ∃ e : CycleEuclidean G ≃ₗᵢ[ℝ] CycleEuclidean H,
      (∀ x : intrinsicLattice G.intCycleLattice, e x.val = (f x).val) ∧
      (∀ x : CycleEuclidean G, e x ∈ CycleIntegral H ↔ x ∈ CycleIntegral G) := by
  let := intrinsicLattice_discrete G.intCycleLattice
  let := intrinsicLattice_discrete H.intCycleLattice
  let := intrinsicLattice_isZLattice G.intCycleLattice
  let := intrinsicLattice_isZLattice H.intCycleLattice
  exact integralLattice_exists_isometric_extension
    (intrinsicLattice G.intCycleLattice) (intrinsicLattice H.intCycleLattice) f hf

end AlbaneseIsometries

section AlbaneseIntrinsicSynthesis

variable {W F : Type*} [Fintype F]

theorem albanese_isometry_iff_intrinsic_lattice_isometry
    (G : Network V E) (H : Network W F) :
    (∃ f : Albanese G ≃ᵢ Albanese H, f 0 = 0) ↔
    (∃ g : intrinsicLattice G.intCycleLattice ≃ₗ[ℤ] intrinsicLattice H.intCycleLattice,
      ∀ x y : intrinsicLattice G.intCycleLattice,
        inner ℝ (g x).val (g y).val = inner ℝ x.val y.val) := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, _, he⟩ := albanese_exists_linear_isometric_lift G H f hf
    let g : intrinsicLattice G.intCycleLattice ≃ₗ[ℤ] intrinsicLattice H.intCycleLattice :=
      { toFun := fun x => ⟨e x.val, (he x.val).2 x.property⟩
        invFun := fun y => ⟨e.symm y.val, (he (e.symm y.val)).1 (by
          simpa only [e.apply_symm_apply] using
            (show y.val ∈ CycleIntegral H from y.property))⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
        map_add' := by intro x y; apply Subtype.ext; exact e.map_add x.val y.val
        map_smul' := by intro n x; apply Subtype.ext; exact map_zsmul e n x.val }
    refine ⟨g, ?_⟩
    intro x y
    exact e.inner_map_map x.val y.val
  · rintro ⟨g, hg⟩
    obtain ⟨e, _, he⟩ := cycleLattice_exists_real_isometric_extension G H g hg
    obtain ⟨f, hf, _⟩ := albanese_exists_quotient_isometry G H e he
    exact ⟨f, hf⟩

end AlbaneseIntrinsicSynthesis

section AlbaneseCycleSynthesis

variable {W F : Type*} [Fintype F]

theorem cycleLattice_canonical_inner (L : Submodule ℤ (E → ℤ)) (x y : L) :
    inner ℝ (integralIntrinsicEquiv L x).val (integralIntrinsicEquiv L y).val =
      inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  rfl

theorem albanese_isometry_iff_cycle_lattice_isometry
    (G : Network V E) (H : Network W F) :
    (∃ f : Albanese G ≃ᵢ Albanese H, f 0 = 0) ↔
    (∃ g : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice,
      ∀ x y : G.intCycleLattice,
        inner ℝ (integralEmbedding (g x).val) (integralEmbedding (g y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) := by
  rw [albanese_isometry_iff_intrinsic_lattice_isometry]
  let a := integralIntrinsicEquiv G.intCycleLattice
  let b := integralIntrinsicEquiv H.intCycleLattice
  constructor
  · rintro ⟨f, hf⟩
    let g := a.trans (f.trans b.symm)
    refine ⟨g, ?_⟩
    intro x y
    rw [← cycleLattice_canonical_inner H.intCycleLattice (g x) (g y),
      ← cycleLattice_canonical_inner G.intCycleLattice x y]
    change inner ℝ (b (g x)).val (b (g y)).val = inner ℝ (a x).val (a y).val
    simpa only [g, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hf (a x) (a y)
  · rintro ⟨g, hg⟩
    let f := a.symm.trans (g.trans b)
    refine ⟨f, ?_⟩
    intro x y
    obtain ⟨u, rfl⟩ := a.surjective x
    obtain ⟨v, rfl⟩ := a.surjective y
    change inner ℝ (f (a u)).val (f (a v)).val = inner ℝ (a u).val (a v).val
    simp only [f, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change inner ℝ (integralIntrinsicEquiv H.intCycleLattice (g u)).val
      (integralIntrinsicEquiv H.intCycleLattice (g v)).val =
      inner ℝ (integralIntrinsicEquiv G.intCycleLattice u).val
      (integralIntrinsicEquiv G.intCycleLattice v).val
    rw [cycleLattice_canonical_inner, cycleLattice_canonical_inner]
    exact hg u v

end AlbaneseCycleSynthesis


section AlbaneseExtensionMetric

variable {W F : Type*} [Fintype F]

theorem cycleLattice_extension_preserves_inner (G : Network V E) (H : Network W F)
    (f : intrinsicLattice G.intCycleLattice ≃ₗ[ℤ] intrinsicLattice H.intCycleLattice)
    (hf : ∀ x y : intrinsicLattice G.intCycleLattice,
      inner ℝ (f x).val (f y).val = inner ℝ x.val y.val)
    (e : CycleEuclidean G ≃ₗ[ℝ] CycleEuclidean H)
    (he : ∀ x : intrinsicLattice G.intCycleLattice, e x.val = (f x).val)
    (x y : CycleEuclidean G) :
    inner ℝ (e x) (e y) = inner ℝ x y := by
  let := intrinsicLattice_discrete G.intCycleLattice
  let := intrinsicLattice_discrete H.intCycleLattice
  let := intrinsicLattice_isZLattice G.intCycleLattice
  let := intrinsicLattice_isZLattice H.intCycleLattice
  exact integralLattice_extension_preserves_inner
    (intrinsicLattice G.intCycleLattice) (intrinsicLattice H.intCycleLattice)
    f hf e he x y

end AlbaneseExtensionMetric

end Theorie.Reseaux
