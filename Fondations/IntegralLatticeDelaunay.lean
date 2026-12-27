import Fondations.IntegralLatticeVoronoiTransport
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology

/-!
# Delaunay cells of integral lattices

Nearest lattice points, Delaunay cells, intrinsic hyperplanes and their transport under linear isometries.
-/

noncomputable section

namespace Theorie

section Delaunay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lattice points at minimal distance from the given center. -/
def delaunayNearestPoints (L : Submodule ℤ H) (x : H) : Set H :=
  {v | v ∈ L ∧ ∀ w ∈ L, ‖x - v‖ ≤ ‖x - w‖}

/-- The intrinsic Delaunay cell associated with a center. -/
def delaunayCell (L : Submodule ℤ H) (x : H) : Set H :=
  convexHull ℝ (delaunayNearestPoints L x)

omit [InnerProductSpace ℝ H] in
theorem mem_delaunayNearestPoints_iff (L : Submodule ℤ H) (x v : H) :
    v ∈ delaunayNearestPoints L x ↔ v ∈ L ∧ x - v ∈ voronoiCell L := by
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro u hu
    have he := h (v + u) (L.add_mem hv hu)
    rw [show x - (v + u) = x - v - u by abel] at he
    exact he
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    intro w hw
    have he := h (w - v) (L.sub_mem hw hv)
    rw [show x - v - (w - v) = x - w by abel] at he
    exact he

theorem convex_delaunayCell (L : Submodule ℤ H) (x : H) :
    Convex ℝ (delaunayCell L x) :=
  convex_convexHull ℝ _

theorem affineSpan_delaunayCell (L : Submodule ℤ H) (x : H) :
    affineSpan ℝ (delaunayCell L x) = affineSpan ℝ (delaunayNearestPoints L x) :=
  affineSpan_convexHull _

omit [InnerProductSpace ℝ H] in
theorem delaunayNearestPoints_bot (x : H) :
    delaunayNearestPoints (⊥ : Submodule ℤ H) x = {0} := by
  ext v
  constructor
  · intro hv
    have hz : v ∈ (⊥ : Submodule ℤ H) := hv.1
    simpa using hz
  · intro hv
    have he : v = 0 := Set.mem_singleton_iff.mp hv
    subst v
    refine ⟨Submodule.zero_mem _, ?_⟩
    intro w hw
    have hz : w = 0 := by simpa using hw
    rw [hz]

theorem delaunayCell_bot (x : H) :
    delaunayCell (⊥ : Submodule ℤ H) x = {0} := by
  rw [delaunayCell, delaunayNearestPoints_bot, convexHull_singleton]

variable [FiniteDimensional ℝ H]

theorem delaunayNearestPoints_finite (L : Submodule ℤ H)
    [DiscreteTopology L] (x : H) :
    (delaunayNearestPoints L x).Finite := by
  have h := lattice_finite_inter_bounded L
    (s := Metric.closedBall x ‖x‖) Metric.isBounded_closedBall
  apply h.subset
  intro v hv
  refine ⟨?_, hv.1⟩
  have he := hv.2 0 L.zero_mem
  rw [sub_zero] at he
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  exact he

theorem isCompact_delaunayCell (L : Submodule ℤ H)
    [DiscreteTopology L] (x : H) :
    IsCompact (delaunayCell L x) :=
  (delaunayNearestPoints_finite L x).isCompact_convexHull ℝ

theorem delaunayNearestPoints_nonempty (L : Submodule ℤ H)
    [DiscreteTopology L] (x : H) :
    (delaunayNearestPoints L x).Nonempty := by
  let s : Set H := Metric.closedBall x ‖x‖ ∩ (L : Set H)
  have hs : s.Finite := lattice_finite_inter_bounded L
    (s := Metric.closedBall x ‖x‖) Metric.isBounded_closedBall
  have hz : (0 : H) ∈ s := by
    refine ⟨?_, L.zero_mem⟩
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, sub_zero]
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image s (fun w => ‖x - w‖) hs ⟨0, hz⟩
  refine ⟨v, hv.2, ?_⟩
  intro w hw
  by_cases hws : w ∈ s
  · exact hmin w hws
  · have hb : ¬ w ∈ Metric.closedBall x ‖x‖ := fun h => hws ⟨h, hw⟩
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hb
    have hv0 := hmin 0 hz
    rw [sub_zero] at hv0
    exact hv0.trans (le_of_lt (lt_of_not_ge hb))

theorem delaunayCell_nonempty (L : Submodule ℤ H)
    [DiscreteTopology L] (x : H) :
    (delaunayCell L x).Nonempty :=
  (delaunayNearestPoints_nonempty L x).convexHull

end Delaunay

section DelaunayTransport

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem delaunayNearestPoints_transport_mem_iff
    (L : Submodule ℤ H) (M : Submodule ℤ K)
    (T : H ≃ₗᵢ[ℝ] K) (hm : ∀ z : H, T z ∈ M ↔ z ∈ L)
    (x v : H) :
    T v ∈ delaunayNearestPoints M (T x) ↔ v ∈ delaunayNearestPoints L x := by
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨(hm v).mp hv, ?_⟩
    intro w hw
    have he := h (T w) ((hm w).mpr hw)
    rw [← map_sub, ← map_sub, T.norm_map, T.norm_map] at he
    exact he
  · rintro ⟨hv, h⟩
    refine ⟨(hm v).mpr hv, ?_⟩
    intro w hw
    obtain ⟨z, rfl⟩ := T.surjective w
    rw [← map_sub, ← map_sub, T.norm_map, T.norm_map]
    exact h z ((hm z).mp hw)

theorem delaunayNearestPoints_transport_image
    (L : Submodule ℤ H) (M : Submodule ℤ K)
    (T : H ≃ₗᵢ[ℝ] K) (hm : ∀ z : H, T z ∈ M ↔ z ∈ L)
    (x : H) :
    Set.image T (delaunayNearestPoints L x) = delaunayNearestPoints M (T x) := by
  apply Set.Subset.antisymm
  · rintro y ⟨v, hv, rfl⟩
    exact (delaunayNearestPoints_transport_mem_iff L M T hm x v).mpr hv
  · intro y hy
    obtain ⟨v, rfl⟩ := T.surjective y
    exact ⟨v, (delaunayNearestPoints_transport_mem_iff L M T hm x v).mp hy, rfl⟩

theorem delaunayCell_transport_image
    (L : Submodule ℤ H) (M : Submodule ℤ K)
    (T : H ≃ₗᵢ[ℝ] K) (hm : ∀ z : H, T z ∈ M ↔ z ∈ L)
    (x : H) :
    Set.image T (delaunayCell L x) = delaunayCell M (T x) := by
  unfold delaunayCell
  change Set.image T.toLinearEquiv.toLinearMap (convexHull ℝ (delaunayNearestPoints L x)) = _
  rw [LinearMap.image_convexHull]
  change convexHull ℝ (Set.image T (delaunayNearestPoints L x)) = _
  rw [delaunayNearestPoints_transport_image L M T hm x]

/-- Relative affine dimension of a Delaunay cell. -/
def delaunayCellDim (L : Submodule ℤ H) (x : H) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ (delaunayCell L x)).direction

theorem delaunayCellDim_transport
    (L : Submodule ℤ H) (M : Submodule ℤ K)
    (T : H ≃ₗᵢ[ℝ] K) (hm : ∀ z : H, T z ∈ M ↔ z ∈ L)
    (x : H) :
    delaunayCellDim M (T x) = delaunayCellDim L x := by
  let A := T.toLinearEquiv.toLinearMap.toAffineMap
  have ha : (affineSpan ℝ (delaunayCell L x)).map A =
      affineSpan ℝ (delaunayCell M (T x)) := by
    rw [AffineSubspace.map_span]
    change affineSpan ℝ (Set.image T (delaunayCell L x)) = _
    rw [delaunayCell_transport_image L M T hm x]
  unfold delaunayCellDim
  rw [← ha, AffineSubspace.map_direction]
  exact T.toLinearEquiv.finrank_map_eq _

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

theorem latticeIsometry_delaunay_transport
    (L : Submodule ℤ H) (M : Submodule ℤ K)
    [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology M] [IsZLattice ℝ M]
    (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H)) :
    ∃ T : H ≃ₗᵢ[ℝ] K,
      (∀ x : L, T (x : H) = (f x : K)) ∧
      (∀ x : H, T x ∈ M ↔ x ∈ L) ∧
      (∀ x : H, Set.image T (delaunayNearestPoints L x) = delaunayNearestPoints M (T x)) ∧
      (∀ x : H, Set.image T (delaunayCell L x) = delaunayCell M (T x)) ∧
      (∀ x : H, delaunayCellDim M (T x) = delaunayCellDim L x) ∧
      (∀ v : H, IsVoronoiRelevant M (T v) ↔ IsVoronoiRelevant L v) := by
  obtain ⟨T, ht, _, _, hm, _, _, hr, _⟩ :=
    latticeIsometry_voronoi_transport L M f hf
  exact ⟨T, ht, hm, delaunayNearestPoints_transport_image L M T hm,
    delaunayCell_transport_image L M T hm,
    delaunayCellDim_transport L M T hm, hr⟩

end DelaunayTransport

end Theorie
namespace Theorie

section DelaunayProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared distances to points in a subspace split into a projected distance and a constant
orthogonal term. -/
theorem delaunay_projection_norm_sq (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (c x : H) (hx : x ∈ S) :
    ‖c - x‖ ^ 2 = ‖S.starProjection c - x‖ ^ 2 + ‖c - S.starProjection c‖ ^ 2 := by
  have hp : S.starProjection x = x := S.starProjection_eq_self_iff.mpr hx
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (c - x) S
  rw [map_sub, hp, S.starProjection_orthogonal_val] at h
  rw [map_sub, hp] at h
  rw [show c - x - (S.starProjection c - x) = c - S.starProjection c by abel] at h
  exact h

/-- Orthogonal projection of the center preserves distance comparisons within the subspace. -/
theorem delaunay_projection_norm_le_iff (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (c x y : H) (hx : x ∈ S) (hy : y ∈ S) :
    ‖c - x‖ ≤ ‖c - y‖ ↔ ‖S.starProjection c - x‖ ≤ ‖S.starProjection c - y‖ := by
  have h1 := delaunay_projection_norm_sq S c x hx
  have h2 := delaunay_projection_norm_sq S c y hy
  constructor <;> intro h <;>
    nlinarith [norm_nonneg (c - x), norm_nonneg (c - y),
      norm_nonneg (S.starProjection c - x), norm_nonneg (S.starProjection c - y)]

end DelaunayProjection

end Theorie

namespace Theorie

section DelaunayProjectionTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Projecting the center onto a subspace containing the lattice preserves all nearest lattice
points. -/
theorem delaunayNearestPoints_projection_eq (L : Submodule ℤ H)
    (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (hL : ∀ v ∈ L, v ∈ S) (c : H) :
    delaunayNearestPoints L c = delaunayNearestPoints L (S.starProjection c) := by
  ext v
  constructor
  · intro hv
    refine ⟨hv.1, ?_⟩
    intro w hw
    exact (delaunay_projection_norm_le_iff S c v w (hL v hv.1) (hL w hw)).mp (hv.2 w hw)
  · intro hv
    refine ⟨hv.1, ?_⟩
    intro w hw
    exact (delaunay_projection_norm_le_iff S c v w (hL v hv.1) (hL w hw)).mpr (hv.2 w hw)

/-- Projecting the center onto a subspace containing the lattice preserves its Delaunay cell. -/
theorem delaunayCell_projection_eq (L : Submodule ℤ H)
    (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (hL : ∀ v ∈ L, v ∈ S) (c : H) :
    delaunayCell L c = delaunayCell L (S.starProjection c) := by
  unfold delaunayCell
  rw [delaunayNearestPoints_projection_eq L S hL c]

end DelaunayProjectionTransport

end Theorie

namespace Theorie

section DelaunaySubmoduleTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nearest lattice points are preserved by the canonical inclusion of a containing subspace. -/
theorem submodule_delaunayNearestPoints_image (S : Submodule ℝ H)
    (L : Submodule ℤ H) (M : Submodule ℤ S)
    (hS : ∀ x : H, x ∈ L → x ∈ S)
    (hm : ∀ x : S, x ∈ M ↔ (x : H) ∈ L) (c : S) :
    Set.image (fun v : S => (v : H)) (delaunayNearestPoints M c) =
      delaunayNearestPoints L (c : H) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(hm v).mp hv.1, ?_⟩
    intro w hw
    let wS : S := ⟨w, hS w hw⟩
    exact hv.2 wS ((hm wS).mpr hw)
  · intro hx
    let xS : S := ⟨x, hS x hx.1⟩
    refine ⟨xS, ⟨(hm xS).mpr hx.1, ?_⟩, rfl⟩
    intro w hw
    exact hx.2 (w : H) ((hm w).mp hw)

/-- Intrinsic Delaunay cells map onto their ambient realizations. -/
theorem submodule_delaunayCell_image (S : Submodule ℝ H)
    (L : Submodule ℤ H) (M : Submodule ℤ S)
    (hS : ∀ x : H, x ∈ L → x ∈ S)
    (hm : ∀ x : S, x ∈ M ↔ (x : H) ∈ L) (c : S) :
    Set.image (fun v : S => (v : H)) (delaunayCell M c) =
      delaunayCell L (c : H) := by
  unfold delaunayCell
  change Set.image S.subtype (convexHull ℝ (delaunayNearestPoints M c)) = _
  rw [LinearMap.image_convexHull]
  exact congrArg (convexHull ℝ) (submodule_delaunayNearestPoints_image S L M hS hm c)

end DelaunaySubmoduleTransport

section DelaunayIntrinsicTransport

variable {E : Type*} [Fintype E]

/-- The intrinsic nearest lattice points map exactly onto the ambient nearest lattice points. -/
theorem intrinsic_delaunayNearestPoints_image (L : Submodule ℤ (E → ℤ))
    (c : euclideanSpan L) :
    Set.image (fun v : euclideanSpan L => (v : EuclideanSpace ℝ E))
      (delaunayNearestPoints (intrinsicLattice L) c) =
        delaunayNearestPoints (euclideanLattice L) (c : EuclideanSpace ℝ E) := by
  exact submodule_delaunayNearestPoints_image (euclideanSpan L) (euclideanLattice L)
    (intrinsicLattice L) (fun _ hx => Submodule.subset_span hx) (fun _ => Iff.rfl) c

end DelaunayIntrinsicTransport

end Theorie

namespace Theorie

section DelaunayIntrinsicCell

variable {E : Type*} [Fintype E]

/-- The canonical inclusion maps an intrinsic Delaunay cell onto its ambient realization. -/
theorem intrinsic_delaunayCell_image (L : Submodule ℤ (E → ℤ))
    (c : euclideanSpan L) :
    Set.image (fun v : euclideanSpan L => (v : EuclideanSpace ℝ E))
      (delaunayCell (intrinsicLattice L) c) =
        delaunayCell (euclideanLattice L) (c : EuclideanSpace ℝ E) := by
  exact submodule_delaunayCell_image (euclideanSpan L) (euclideanLattice L)
    (intrinsicLattice L) (fun _ hx => Submodule.subset_span hx) (fun _ => Iff.rfl) c

end DelaunayIntrinsicCell

end Theorie
namespace Theorie

section DelaunayExchange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The change in total squared distance under opposite translations of two points. -/
theorem delaunay_exchange_norm_sq (c u v s : H) :
    ‖c - (u + s)‖ ^ 2 + ‖c - (v - s)‖ ^ 2 -
      ‖c - u‖ ^ 2 - ‖c - v‖ ^ 2 =
        2 * (‖s‖ ^ 2 - inner ℝ (v - u) s) := by
  rw [show c - (u + s) = (c - u) - s by abel,
      show c - (v - s) = (c - v) + s by abel]
  rw [norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_sub_left]
  ring

end DelaunayExchange

end Theorie

namespace Theorie

section DelaunayExchangeInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The difference of two nearest lattice points satisfies the exchange inequality against every
lattice vector. -/
theorem delaunayNearestPoints_exchange_inner_le (L : Submodule ℤ H)
    (c u v s : H) (hu : u ∈ delaunayNearestPoints L c)
    (hv : v ∈ delaunayNearestPoints L c) (hs : s ∈ L) :
    inner ℝ (v - u) s ≤ ‖s‖ ^ 2 := by
  have hus : u + s ∈ L := L.add_mem hu.1 hs
  have hvs : v - s ∈ L := L.sub_mem hv.1 hs
  have h1 := hu.2 (u + s) hus
  have h2 := hv.2 (v - s) hvs
  have h1sq : ‖c - u‖ ^ 2 ≤ ‖c - (u + s)‖ ^ 2 := by
    nlinarith [norm_nonneg (c - u), norm_nonneg (c - (u + s))]
  have h2sq : ‖c - v‖ ^ 2 ≤ ‖c - (v - s)‖ ^ 2 := by
    nlinarith [norm_nonneg (c - v), norm_nonneg (c - (v - s))]
  have he := delaunay_exchange_norm_sq c u v s
  linarith only [h1sq, h2sq, he]

end DelaunayExchangeInequality

end Theorie
namespace Theorie

section DelaunayDistanceLinearization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a sphere centered at b, squared distance differences from c are linear in the difference
of the two points. -/
theorem delaunay_equidistant_norm_sq_difference (b c x y : H)
    (h : ‖b - x‖ ^ 2 = ‖b - y‖ ^ 2) :
    ‖c - x‖ ^ 2 - ‖c - y‖ ^ 2 =
      2 * inner ℝ (b - c) (x - y) := by
  rw [norm_sub_sq_real b x, norm_sub_sq_real b y] at h
  rw [norm_sub_sq_real c x, norm_sub_sq_real c y]
  simp only [inner_sub_left, inner_sub_right]
  linarith only [h]

end DelaunayDistanceLinearization

end Theorie

namespace Theorie

section DelaunayLinearComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On a sphere centered at b, comparison of distances from c is equivalent to comparison of a
linear functional. -/
theorem delaunay_equidistant_norm_le_iff_inner_le (b c x y : H)
    (h : ‖b - x‖ ^ 2 = ‖b - y‖ ^ 2) :
    ‖c - x‖ ≤ ‖c - y‖ ↔
      inner ℝ (b - c) x ≤ inner ℝ (b - c) y := by
  have he := delaunay_equidistant_norm_sq_difference b c x y h
  rw [inner_sub_right] at he
  constructor
  · intro hn
    have hs : ‖c - x‖ ^ 2 ≤ ‖c - y‖ ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg (c - x)) (norm_nonneg (c - y))).mpr hn
    linarith only [he, hs]
  · intro hi
    have hs : ‖c - x‖ ^ 2 ≤ ‖c - y‖ ^ 2 := by
      linarith only [he, hi]
    exact (sq_le_sq₀ (norm_nonneg (c - x)) (norm_nonneg (c - y))).mp hs

end DelaunayLinearComparison

end Theorie
namespace Theorie

section DelaunayIntrinsicHyperplanes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The intrinsic family of affine hulls of codimension-one Delaunay cells. -/
def delaunayCodimensionOneHyperplanes (L : Submodule ℤ H) : Set (Set H) :=
  {A | ∃ c : H, delaunayCellDim L c + 1 = Module.finrank ℝ H ∧
    A = (affineSpan ℝ (delaunayCell L c) : Set H)}

omit [FiniteDimensional ℝ H] in
/-- In dimension zero there are no codimension-one Delaunay cells. -/
theorem delaunayCodimensionOneHyperplanes_eq_empty_of_finrank_zero
    (L : Submodule ℤ H) (h : Module.finrank ℝ H = 0) :
    delaunayCodimensionOneHyperplanes L = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro A hA
  obtain ⟨c, hc, _⟩ := hA
  omega

end DelaunayIntrinsicHyperplanes

end Theorie

namespace Theorie

section LinearDelaunayHyperplaneTransport

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem delaunayHyperplanes_linear_transport_subset
    (L : Submodule ℤ H) (M : Submodule ℤ K) (T : H ≃ₗ[ℝ] K)
    (hc : ∀ c : H, ∃ d : K, Set.image T (delaunayCell L c) = delaunayCell M d) :
    Set.image (fun A : Set H => Set.image T A) (delaunayCodimensionOneHyperplanes L) ⊆
      delaunayCodimensionOneHyperplanes M := by
  rintro B ⟨A, hA, rfl⟩
  obtain ⟨c, hdim, hAc⟩ := hA
  obtain ⟨d, hd⟩ := hc c
  let f : H →ᵃ[ℝ] K := T.toLinearMap.toAffineMap
  have ha : (affineSpan ℝ (delaunayCell L c)).map f =
      affineSpan ℝ (delaunayCell M d) := by
    rw [AffineSubspace.map_span]
    change affineSpan ℝ (Set.image T (delaunayCell L c)) = _
    rw [hd]
  have hdimEq : delaunayCellDim M d = delaunayCellDim L c := by
    unfold delaunayCellDim
    rw [← ha, AffineSubspace.map_direction]
    exact T.finrank_map_eq _
  refine ⟨d, ?_, ?_⟩
  · rw [hdimEq, ← T.finrank_eq]
    exact hdim
  · rw [hAc, ← ha]
    rfl

theorem delaunayHyperplanes_linear_transport_image
    (L : Submodule ℤ H) (M : Submodule ℤ K) (T : H ≃ₗ[ℝ] K)
    (hc : ∀ A : Set H,
      (∃ c : H, A = delaunayCell L c) ↔
      (∃ d : K, Set.image T A = delaunayCell M d)) :
    Set.image (fun A : Set H => Set.image T A) (delaunayCodimensionOneHyperplanes L) =
      delaunayCodimensionOneHyperplanes M := by
  have hf : ∀ c : H, ∃ d : K, Set.image T (delaunayCell L c) = delaunayCell M d :=
    fun c => (hc (delaunayCell L c)).mp ⟨c, rfl⟩
  have hinv (B : Set K) : Set.image T (Set.image T.symm B) = B := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [T.apply_symm_apply] using hz
    · intro hy
      exact ⟨T.symm y, ⟨y, hy, rfl⟩, T.apply_symm_apply y⟩
  have hb : ∀ d : K, ∃ c : H, Set.image T.symm (delaunayCell M d) = delaunayCell L c := by
    intro d
    apply (hc (Set.image T.symm (delaunayCell M d))).mpr
    exact ⟨d, hinv _⟩
  apply Set.Subset.antisymm
  · exact delaunayHyperplanes_linear_transport_subset L M T hf
  · intro B hB
    have hmem : Set.image T.symm B ∈ delaunayCodimensionOneHyperplanes L :=
      delaunayHyperplanes_linear_transport_subset M L T.symm hb ⟨B, hB, rfl⟩
    exact ⟨Set.image T.symm B, hmem, hinv B⟩

end LinearDelaunayHyperplaneTransport

section DelaunayHyperplaneTransport

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ K] in
/-- A lattice-preserving real linear isometry transports intrinsic codimension-one Delaunay
hyperplanes. -/
theorem delaunayCodimensionOneHyperplanes_transport_subset
    (L : Submodule ℤ H) (M : Submodule ℤ K)
    (T : H ≃ₗᵢ[ℝ] K) (hm : ∀ z : H, T z ∈ M ↔ z ∈ L) :
    Set.image (fun A : Set H => Set.image T A) (delaunayCodimensionOneHyperplanes L) ⊆
      delaunayCodimensionOneHyperplanes M := by
  exact delaunayHyperplanes_linear_transport_subset L M T.toLinearEquiv
    (fun c => ⟨T c, delaunayCell_transport_image L M T hm c⟩)

end DelaunayHyperplaneTransport

end Theorie

namespace Theorie

section DelaunayHyperplaneTransportEquality

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- A lattice-preserving real linear isometry transports the entire intrinsic hyperplane family
bijectively. -/
theorem delaunayCodimensionOneHyperplanes_transport_image
    (L : Submodule ℤ H) (M : Submodule ℤ K)
    (T : H ≃ₗᵢ[ℝ] K) (hm : ∀ z : H, T z ∈ M ↔ z ∈ L) :
    Set.image (fun A : Set H => Set.image T A) (delaunayCodimensionOneHyperplanes L) =
      delaunayCodimensionOneHyperplanes M := by
  apply Set.Subset.antisymm
  · exact delaunayCodimensionOneHyperplanes_transport_subset L M T hm
  · intro B hB
    have hinv : ∀ z : K, T.symm z ∈ L ↔ z ∈ M := by
      simpa only [T.apply_symm_apply] using fun z => (hm (T.symm z)).symm
    have hmem := delaunayCodimensionOneHyperplanes_transport_subset M L T.symm hinv ⟨B, hB, rfl⟩
    refine ⟨Set.image T.symm B, hmem, ?_⟩
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [T.apply_symm_apply] using hz
    · intro hy
      exact ⟨T.symm y, ⟨y, hy, rfl⟩, T.apply_symm_apply y⟩

end DelaunayHyperplaneTransportEquality

end Theorie
