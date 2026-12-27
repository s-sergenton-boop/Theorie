import Fondations.RankOneMetricQuotient
import Graphes.GraphicAlbanese

/-! # Weighted metric Albanese of a finite-edge network -/

noncomputable section

namespace Theorie.Reseaux

open Theorie

variable {V E : Type*} [Fintype E]

section WeightedMetric

def weightedPairing (ell : E → ℝ) (x y : EuclideanSpace ℝ E) : ℝ :=
  ∑ e, ell e * x e * y e

def weightedDiagonal (ell : E → ℝ) (x : EuclideanSpace ℝ E) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 (fun e => Real.sqrt (ell e) * x e)

omit [Fintype E] in
theorem weightedDiagonal_apply (ell : E → ℝ) (x : EuclideanSpace ℝ E) (e : E) :
    weightedDiagonal ell x e = Real.sqrt (ell e) * x e := rfl

theorem weightedPairing_symm (ell : E → ℝ) (x y : EuclideanSpace ℝ E) :
    weightedPairing ell x y = weightedPairing ell y x := by
  unfold weightedPairing
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem weightedDiagonal_norm_sq (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (x : EuclideanSpace ℝ E) :
    ‖weightedDiagonal ell x‖ ^ 2 = weightedPairing ell x x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold weightedPairing
  apply Finset.sum_congr rfl
  intro e _
  rw [weightedDiagonal_apply, mul_pow, Real.sq_sqrt (hell e).le]
  ring

omit [Fintype E] in
theorem weightedDiagonal_injective (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    Function.Injective (weightedDiagonal ell) := by
  intro x y h
  ext e
  have he := congrArg (fun z : EuclideanSpace ℝ E => z e) h
  change Real.sqrt (ell e) * x e = Real.sqrt (ell e) * y e at he
  exact mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hell e))) he

theorem weightedPairing_self_pos (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (x : EuclideanSpace ℝ E) (hx : x ≠ 0) :
    0 < weightedPairing ell x x := by
  rw [← weightedDiagonal_norm_sq ell hell]
  have hn : weightedDiagonal ell x ≠ 0 := by
    intro h
    apply hx
    apply weightedDiagonal_injective ell hell
    rw [h]
    ext e
    simp [weightedDiagonal_apply]
  exact pow_pos (norm_pos_iff.mpr hn) 2

end WeightedMetric

section WeightedSpace

def weightedDiagonalEquiv (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    EuclideanSpace ℝ E ≃ₗ[ℝ] EuclideanSpace ℝ E where
  toFun := weightedDiagonal ell
  invFun := fun x => WithLp.toLp 2 (fun e => x e / Real.sqrt (ell e))
  left_inv := by
    intro x
    ext e
    change Real.sqrt (ell e) * x e / Real.sqrt (ell e) = x e
    field_simp [ne_of_gt (Real.sqrt_pos.2 (hell e))]
  right_inv := by
    intro x
    ext e
    change Real.sqrt (ell e) * (x e / Real.sqrt (ell e)) = x e
    field_simp [ne_of_gt (Real.sqrt_pos.2 (hell e))]
  map_add' := by
    intro x y
    ext e
    change Real.sqrt (ell e) * (x e + y e) = Real.sqrt (ell e) * x e + Real.sqrt (ell e) * y e
    ring
  map_smul' := by
    intro a x
    ext e
    change Real.sqrt (ell e) * (a * x e) = a * (Real.sqrt (ell e) * x e)
    ring

def weightedCycleSpan (G : Network V E) (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    Submodule ℝ (EuclideanSpace ℝ E) :=
  (euclideanSpan G.intCycleLattice).map (weightedDiagonalEquiv ell hell).toLinearMap

theorem weightedCycleSpan_mem_iff (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) (x : EuclideanSpace ℝ E) :
    weightedDiagonalEquiv ell hell x ∈ weightedCycleSpan G ell hell ↔
      x ∈ euclideanSpan G.intCycleLattice := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hxy : y = x := (weightedDiagonalEquiv ell hell).injective he
    rwa [hxy] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end WeightedSpace

section WeightedLattice

def weightedCycleEquiv (G : Network V E) (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    CycleEuclidean G ≃ₗ[ℝ] weightedCycleSpan G ell hell where
  toFun := fun x => ⟨weightedDiagonalEquiv ell hell x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun := fun y => ⟨(weightedDiagonalEquiv ell hell).symm y.val, by
    apply (weightedCycleSpan_mem_iff G ell hell _).1
    rw [LinearEquiv.apply_symm_apply]
    exact y.property⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact (weightedDiagonalEquiv ell hell).symm_apply_apply x.val
  right_inv := by
    intro y
    apply Subtype.ext
    exact (weightedDiagonalEquiv ell hell).apply_symm_apply y.val
  map_add' := by
    intro x y
    apply Subtype.ext
    exact (weightedDiagonalEquiv ell hell).map_add x.val y.val
  map_smul' := by
    intro a x
    apply Subtype.ext
    exact (weightedDiagonalEquiv ell hell).map_smul a x.val

def weightedIntegralLattice (G : Network V E) (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    Submodule ℤ (weightedCycleSpan G ell hell) :=
  (intrinsicLattice G.intCycleLattice).map
    ((weightedCycleEquiv G ell hell).toLinearMap.restrictScalars ℤ)

theorem weightedIntegral_mem_iff (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) (x : CycleEuclidean G) :
    weightedCycleEquiv G ell hell x ∈ weightedIntegralLattice G ell hell ↔
      x ∈ intrinsicLattice G.intCycleLattice := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hxy : y = x := (weightedCycleEquiv G ell hell).injective he
    rwa [hxy] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end WeightedLattice

section WeightedTopology

theorem weightedIntegral_eq_comap (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    weightedIntegralLattice G ell hell =
      ZLattice.comap ℝ (intrinsicLattice G.intCycleLattice)
        (weightedCycleEquiv G ell hell).symm.toLinearMap := by
  ext y
  obtain ⟨x, rfl⟩ := (weightedCycleEquiv G ell hell).surjective y
  rw [weightedIntegral_mem_iff]
  change x ∈ intrinsicLattice G.intCycleLattice ↔
    (weightedCycleEquiv G ell hell).symm (weightedCycleEquiv G ell hell x)
      ∈ intrinsicLattice G.intCycleLattice
  rw [LinearEquiv.symm_apply_apply]

instance weightedIntegralDiscrete (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    DiscreteTopology (weightedIntegralLattice G ell hell) := by
  let := intrinsicLattice_discrete G.intCycleLattice
  let e := (weightedCycleEquiv G ell hell).symm.toContinuousLinearEquiv
  rw [weightedIntegral_eq_comap]
  change DiscreteTopology (ZLattice.comap ℝ (intrinsicLattice G.intCycleLattice) e.toLinearMap)
  infer_instance

instance weightedIntegralIsZLattice (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    IsZLattice ℝ (weightedIntegralLattice G ell hell) := by
  let := intrinsicLattice_discrete G.intCycleLattice
  let := intrinsicLattice_isZLattice G.intCycleLattice
  let e := (weightedCycleEquiv G ell hell).symm.toContinuousLinearEquiv
  constructor
  rw [weightedIntegral_eq_comap]
  exact (show IsZLattice ℝ (ZLattice.comap ℝ (intrinsicLattice G.intCycleLattice) e.toLinearMap)
    from inferInstance).span_top

end WeightedTopology

section WeightedQuotient

abbrev WeightedCycleIntegral (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    AddSubgroup (weightedCycleSpan G ell hell) :=
  (weightedIntegralLattice G ell hell).toAddSubgroup

instance weightedCycleIntegralDiscrete (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    DiscreteTopology (WeightedCycleIntegral G ell hell) :=
  weightedIntegralDiscrete G ell hell

instance weightedCycleIntegralClosed (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    IsClosed (WeightedCycleIntegral G ell hell : Set (weightedCycleSpan G ell hell)) := by
  let := weightedIntegralDiscrete G ell hell
  infer_instance

abbrev WeightedAlbanese (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :=
  weightedCycleSpan G ell hell ⧸ WeightedCycleIntegral G ell hell

def weightedAlbaneseProjection (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    weightedCycleSpan G ell hell →+ WeightedAlbanese G ell hell :=
  QuotientAddGroup.mk' (WeightedCycleIntegral G ell hell)

theorem weightedAlbaneseProjection_surjective (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    Function.Surjective (weightedAlbaneseProjection G ell hell) := by
  exact QuotientAddGroup.mk_surjective

theorem weightedAlbaneseProjection_dist (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (x y : weightedCycleSpan G ell hell) :
    dist (weightedAlbaneseProjection G ell hell x) (weightedAlbaneseProjection G ell hell y) =
      Metric.infDist (x - y)
        (WeightedCycleIntegral G ell hell : Set (weightedCycleSpan G ell hell)) := by
  exact quotient_projection_dist (WeightedCycleIntegral G ell hell) x y

theorem weightedAlbanese_compact (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    CompactSpace (WeightedAlbanese G ell hell) := by
  exact integralLattice_quotient_compact (weightedIntegralLattice G ell hell)

end WeightedQuotient

section WeightedMetricFinal

theorem weightedCycle_norm_sq (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) (x : CycleEuclidean G) :
    ‖weightedCycleEquiv G ell hell x‖ ^ 2 = weightedPairing ell x.val x.val := by
  change ‖weightedDiagonal ell x.val‖ ^ 2 = weightedPairing ell x.val x.val
  exact weightedDiagonal_norm_sq ell hell x.val

theorem weightedCycle_dist_sq (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) (x y : CycleEuclidean G) :
    dist (weightedCycleEquiv G ell hell x) (weightedCycleEquiv G ell hell y) ^ 2 =
      weightedPairing ell (x - y).val (x - y).val := by
  rw [dist_eq_norm (weightedCycleEquiv G ell hell x) (weightedCycleEquiv G ell hell y), ← map_sub]
  exact weightedCycle_norm_sq G ell hell (x - y)

theorem weightedCycle_inner (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) (x y : CycleEuclidean G) :
    inner ℝ (weightedCycleEquiv G ell hell x) (weightedCycleEquiv G ell hell y) =
      weightedPairing ell x.val y.val := by
  change inner ℝ (weightedDiagonal ell x.val) (weightedDiagonal ell y.val) = _
  rw [PiLp.inner_apply]
  unfold weightedPairing
  apply Finset.sum_congr rfl
  intro e _
  rw [real_inner_comm]
  simp only [Real.inner_apply, weightedDiagonal_apply]
  calc
    Real.sqrt (ell e) * y.val e * (Real.sqrt (ell e) * x.val e) =
        (Real.sqrt (ell e)) ^ 2 * x.val e * y.val e := by ring
    _ = ell e * x.val e * y.val e := by rw [Real.sq_sqrt (hell e).le]

end WeightedMetricFinal

section WeightedAlbaneseIsometries

variable {W F : Type*} [Fintype F]

variable (G : Network V E) (H : Network W F)
  (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
  (m : F → ℝ) (hm : ∀ f, 0 < m f)

theorem weightedAlbanese_exists_linear_isometric_lift
    (f : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H m hm)
    (hf : f 0 = 0) :
    ∃ e : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm,
      weightedAlbaneseProjection H m hm ∘ e =
        f ∘ weightedAlbaneseProjection G ell hell ∧
      ∀ x : weightedCycleSpan G ell hell,
        e x ∈ WeightedCycleIntegral H m hm ↔ x ∈ WeightedCycleIntegral G ell hell := by
  exact quotient_exists_linear_isometric_lift
    (WeightedCycleIntegral G ell hell) (WeightedCycleIntegral H m hm) f hf

theorem weightedAlbanese_exists_quotient_isometry
    (e : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm)
    (he : ∀ x : weightedCycleSpan G ell hell,
      e x ∈ WeightedCycleIntegral H m hm ↔ x ∈ WeightedCycleIntegral G ell hell) :
    ∃ f : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H m hm,
      f 0 = 0 ∧ weightedAlbaneseProjection H m hm ∘ e =
        f ∘ weightedAlbaneseProjection G ell hell := by
  exact quotient_exists_quotient_isometry
    (WeightedCycleIntegral G ell hell) (WeightedCycleIntegral H m hm) e he

theorem weightedLattice_exists_real_isometric_extension
    (f : weightedIntegralLattice G ell hell ≃ₗ[ℤ] weightedIntegralLattice H m hm)
    (hf : ∀ x y : weightedIntegralLattice G ell hell,
      inner ℝ (f x).val (f y).val = inner ℝ x.val y.val) :
    ∃ e : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm,
      (∀ x : weightedIntegralLattice G ell hell, e x.val = (f x).val) ∧
      (∀ x : weightedCycleSpan G ell hell,
        e x ∈ WeightedCycleIntegral H m hm ↔ x ∈ WeightedCycleIntegral G ell hell) := by
  exact integralLattice_exists_isometric_extension
    (weightedIntegralLattice G ell hell) (weightedIntegralLattice H m hm) f hf

end WeightedAlbaneseIsometries


section WeightedIntegralTransport

/-- Transport of the intrinsic integral lattice to its weighted realization. -/
def weightedIntegralEquiv (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    intrinsicLattice G.intCycleLattice ≃ₗ[ℤ] weightedIntegralLattice G ell hell :=
  ((weightedCycleEquiv G ell hell).restrictScalars ℤ).submoduleMap
    (intrinsicLattice G.intCycleLattice)

theorem weightedIntegralEquiv_apply (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (x : intrinsicLattice G.intCycleLattice) :
    (weightedIntegralEquiv G ell hell x).val = weightedCycleEquiv G ell hell x.val := by
  rfl

end WeightedIntegralTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section RankOneWeightedQuotient

variable {V E : Type*} [Fintype V] [Fintype E]

def rankOneWeightedAlbaneseAddEquiv (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (g : weightedCycleSpan G ell hell)
    {a : ℝ} (ha : 0 < a) (hg : inner ℝ g g = a)
    (hgen : ∀ x : weightedCycleSpan G ell hell, ∃ t : ℝ, x = t • g)
    (hL : ∀ x : weightedCycleSpan G ell hell,
      x ∈ WeightedCycleIntegral G ell hell ↔ ∃ n : ℤ, x = n • g) :
    WeightedAlbanese G ell hell ≃+ AddCircle (Real.sqrt a) :=
  QuotientAddGroup.congr (WeightedCycleIntegral G ell hell)
    (AddSubgroup.zmultiples (Real.sqrt a))
    (rankOneCoordinateAddEquiv g ha hg hgen)
    (rankOneCoordinate_lattice_image g ha hg hgen _ hL)

omit [Fintype V] in theorem rankOneWeightedAlbanese_coordinate (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (g : weightedCycleSpan G ell hell)
    {a : ℝ} (ha : 0 < a) (hg : inner ℝ g g = a)
    (hgen : ∀ x : weightedCycleSpan G ell hell, ∃ t : ℝ, x = t • g)
    (hL : ∀ x : weightedCycleSpan G ell hell,
      x ∈ WeightedCycleIntegral G ell hell ↔ ∃ n : ℤ, x = n • g)
    (x : weightedCycleSpan G ell hell) :
    rankOneWeightedAlbaneseAddEquiv G ell hell g ha hg hgen hL
      (weightedAlbaneseProjection G ell hell x) =
        (rankOneCoordinate a g x : AddCircle (Real.sqrt a)) := rfl

omit [Fintype V] in theorem rankOneWeightedAlbanese_isometry (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (g : weightedCycleSpan G ell hell)
    {a : ℝ} (ha : 0 < a) (hg : inner ℝ g g = a)
    (hgen : ∀ x : weightedCycleSpan G ell hell, ∃ t : ℝ, x = t • g)
    (hL : ∀ x : weightedCycleSpan G ell hell,
      x ∈ WeightedCycleIntegral G ell hell ↔ ∃ n : ℤ, x = n • g) :
    Isometry (rankOneWeightedAlbaneseAddEquiv G ell hell g ha hg hgen hL) := by
  apply Isometry.of_dist_eq
  intro a b
  obtain ⟨x, rfl⟩ := weightedAlbaneseProjection_surjective G ell hell a
  obtain ⟨y, rfl⟩ := weightedAlbaneseProjection_surjective G ell hell b
  rw [rankOneWeightedAlbanese_coordinate, rankOneWeightedAlbanese_coordinate,
    weightedAlbaneseProjection_dist]
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
  have hs : rankOneCoordinate a g x - rankOneCoordinate a g y =
      rankOneCoordinate a g (x - y) :=
    (map_sub (rankOneCoordinateAddEquiv g ha hg hgen) x y).symm
  rw [hs, ← rankOneCoordinate_set_image g ha hg hgen _ hL]
  exact Metric.infDist_image (Isometry.of_dist_eq (rankOneCoordinate_dist g ha hg hgen))

end RankOneWeightedQuotient



section WeightedGeneratorTransport

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem weightedGenerator_real_generates (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (g : CycleEuclidean G)
    (hgen : ∀ x : CycleEuclidean G, ∃ t : ℝ, x = t • g)
    (x : weightedCycleSpan G ell hell) :
    ∃ t : ℝ, x = t • weightedCycleEquiv G ell hell g := by
  obtain ⟨y, rfl⟩ := (weightedCycleEquiv G ell hell).surjective x
  obtain ⟨t, rfl⟩ := hgen y
  exact ⟨t, map_smul (weightedCycleEquiv G ell hell) t g⟩

omit [Fintype V] in
theorem weightedGenerator_integral_generates (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (g : CycleEuclidean G)
    (hgen : ∀ x : CycleEuclidean G,
      x ∈ CycleIntegral G ↔ ∃ n : ℤ, x = n • g)
    (x : weightedCycleSpan G ell hell) :
    x ∈ WeightedCycleIntegral G ell hell ↔
      ∃ n : ℤ, x = n • weightedCycleEquiv G ell hell g := by
  constructor
  · intro hx
    let a : weightedIntegralLattice G ell hell := ⟨x, hx⟩
    obtain ⟨b, hb⟩ := (weightedIntegralEquiv G ell hell).surjective a
    obtain ⟨n, hn⟩ := (hgen b.val).mp b.property
    refine ⟨n, ?_⟩
    have he := congrArg Subtype.val hb
    rw [weightedIntegralEquiv_apply] at he
    change weightedCycleEquiv G ell hell b.val = x at he
    rw [← he, hn, map_zsmul]
  · rintro ⟨n, rfl⟩
    have hg : g ∈ CycleIntegral G := (hgen g).mpr ⟨1, by simp⟩
    have hw : weightedCycleEquiv G ell hell g ∈ WeightedCycleIntegral G ell hell := by
      exact (weightedIntegralEquiv G ell hell ⟨g, hg⟩).property
    exact (WeightedCycleIntegral G ell hell).zsmul_mem hw n

end WeightedGeneratorTransport

end Theorie.Reseaux
