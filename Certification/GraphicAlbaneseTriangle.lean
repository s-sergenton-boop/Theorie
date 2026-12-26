import Graphes.GraphicAlbanese
import Certification.IncidenceLatticeDiscriminant
import Graphes.GraphicLatticeVoronoi
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Albanese torus of the historical unit triangle

Cycle lattice, Voronoi cell and metric circle identification.
-/

noncomputable section

namespace Theorie.Reseaux.TriangleAlbanese

open Theorie
open Theorie.Reseaux.TriangleDiscriminant
open scoped BigOperators Matrix

def triangleIntegralGenerator : metricTriangle.intCycleLattice :=
  ⟨cycleVector, cycleVector_mem⟩

def triangleGenerator : CycleEuclidean metricTriangle :=
  (integralIntrinsicEquiv metricTriangle.intCycleLattice triangleIntegralGenerator).val

theorem generator_mem : triangleGenerator ∈ CycleIntegral metricTriangle :=
  (integralIntrinsicEquiv metricTriangle.intCycleLattice triangleIntegralGenerator).property

theorem generator_inner_self : inner ℝ triangleGenerator triangleGenerator = 3 := by
  unfold triangleGenerator
  rw [cycleLattice_canonical_inner]
  exact cycleVector_inner_self

theorem generator_norm_sq : ‖triangleGenerator‖ ^ 2 = 3 := by
  rw [← real_inner_self_eq_norm_sq]
  exact generator_inner_self

theorem generator_ne_zero : triangleGenerator ≠ 0 := by
  intro h
  have hn := generator_norm_sq
  rw [h, norm_zero] at hn
  norm_num at hn

theorem integralGenerator_generates (x : metricTriangle.intCycleLattice) :
    x = x.val none • triangleIntegralGenerator := by
  apply Subtype.ext
  exact cycleVector_generates x.val x.property

theorem lattice_mem_iff (x : CycleEuclidean metricTriangle) :
    x ∈ CycleIntegral metricTriangle ↔ ∃ n : ℤ, x = n • triangleGenerator := by
  constructor
  · intro hx
    let y : intrinsicLattice metricTriangle.intCycleLattice := ⟨x, hx⟩
    obtain ⟨a, ha⟩ := (integralIntrinsicEquiv metricTriangle.intCycleLattice).surjective y
    refine ⟨a.val none, ?_⟩
    have hv := congrArg Subtype.val ha
    change (integralIntrinsicEquiv metricTriangle.intCycleLattice a).val = x at hv
    rw [← hv]
    conv_lhs => rw [integralGenerator_generates a]
    rw [map_smul]
    rfl
  · rintro ⟨n, rfl⟩
    exact (CycleIntegral metricTriangle).zsmul_mem generator_mem n

theorem real_generates (x : CycleEuclidean metricTriangle) :
    ∃ t : ℝ, x = t • triangleGenerator := by
  have hx := x.property
  change x.val ∈ euclideanSpan metricTriangle.intCycleLattice at hx
  rw [triangle_cycleSpan_eq] at hx
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
  refine ⟨t, Subtype.ext ?_⟩
  change x.val = t • integralEmbedding cycleVector
  exact ht.symm

theorem generator_norm : ‖triangleGenerator‖ = Real.sqrt 3 := by
  have h := generator_norm_sq
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [norm_nonneg triangleGenerator, Real.sqrt_nonneg 3]


theorem voronoi_smul_iff (t : ℝ) :
    t • triangleGenerator ∈ cycleVoronoiCell metricTriangle ↔
      -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 := by
  change t • triangleGenerator ∈ voronoiCell (intrinsicLattice metricTriangle.intCycleLattice) ↔ _
  rw [mem_voronoiCell_iff]
  constructor
  · intro h
    have hp := h triangleGenerator generator_mem
    have hm := h (-triangleGenerator) ((CycleIntegral metricTriangle).neg_mem generator_mem)
    change 2 * inner ℝ (t • triangleGenerator) triangleGenerator ≤ ‖triangleGenerator‖ ^ 2 at hp
    change 2 * inner ℝ (t • triangleGenerator) (-triangleGenerator) ≤ ‖-triangleGenerator‖ ^ 2 at hm
    rw [inner_smul_left triangleGenerator triangleGenerator t,
      generator_inner_self, generator_norm_sq] at hp
    rw [inner_neg_right, inner_smul_left triangleGenerator triangleGenerator t,
      generator_inner_self, norm_neg, generator_norm_sq] at hm
    simp only [starRingEnd_apply, star_trivial] at hp hm
    constructor <;> linarith
  · rintro ⟨hl, hu⟩ v hv
    obtain ⟨n, rfl⟩ := (lattice_mem_iff v).mp hv
    rw [← Int.cast_smul_eq_zsmul ℝ]
    change 2 * inner ℝ (t • triangleGenerator) ((n : ℝ) • triangleGenerator) ≤
      ‖(n : ℝ) • triangleGenerator‖ ^ 2
    rw [inner_smul_left triangleGenerator ((n : ℝ) • triangleGenerator) t,
      inner_smul_right triangleGenerator triangleGenerator (n : ℝ), generator_inner_self,
      norm_smul, mul_pow, generator_norm_sq, Real.norm_eq_abs, sq_abs]
    simp only [starRingEnd_apply, star_trivial]
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ -(n : ℝ) by linarith),
        mul_nonneg (show 0 ≤ -(n : ℝ) by linarith) (show 0 ≤ -(n : ℝ) - 1 by linarith)]
    · simp [hn]
    · have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (n : ℝ) by linarith),
        mul_nonneg (show 0 ≤ (n : ℝ) by linarith) (show 0 ≤ (n : ℝ) - 1 by linarith)]

theorem voronoi_cell_eq :
    cycleVoronoiCell metricTriangle =
      Set.image (fun t : ℝ => t • triangleGenerator) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  ext x
  obtain ⟨t, rfl⟩ := real_generates x
  constructor
  · intro hx
    exact ⟨t, (voronoi_smul_iff t).mp hx, rfl⟩
  · rintro ⟨s, hs, he⟩
    rw [← he]
    exact (voronoi_smul_iff s).mpr hs


def triangleCoordinate (x : CycleEuclidean metricTriangle) : ℝ :=
  inner ℝ triangleGenerator x / Real.sqrt 3

theorem coordinate_smul (t : ℝ) :
    triangleCoordinate (t • triangleGenerator) = t * Real.sqrt 3 := by
  unfold triangleCoordinate
  rw [inner_smul_right triangleGenerator triangleGenerator t, generator_inner_self]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  apply (div_eq_iff hp.ne.symm).2
  nlinarith [congrArg (fun z : ℝ => t * z) hs]

theorem coordinate_dist (x y : CycleEuclidean metricTriangle) :
    dist (triangleCoordinate x) (triangleCoordinate y) = dist x y := by
  obtain ⟨s, rfl⟩ := real_generates x
  obtain ⟨t, rfl⟩ := real_generates y
  rw [coordinate_smul, coordinate_smul, dist_eq_norm, dist_eq_norm,
    ← sub_mul, ← sub_smul, norm_smul, generator_norm, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3), Real.norm_eq_abs]

theorem coordinate_surjective : Function.Surjective triangleCoordinate := by
  intro r
  refine ⟨(r / Real.sqrt 3) • triangleGenerator, ?_⟩
  rw [coordinate_smul]
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  exact div_mul_cancel₀ r (ne_of_gt hp)

def triangleCoordinateIsometry : CycleEuclidean metricTriangle ≃ᵢ ℝ :=
  { Equiv.ofBijective triangleCoordinate
      ⟨(Isometry.of_dist_eq coordinate_dist).injective, coordinate_surjective⟩ with
    isometry_toFun := Isometry.of_dist_eq coordinate_dist }

theorem coordinate_add (x y : CycleEuclidean metricTriangle) :
    triangleCoordinate (x + y) = triangleCoordinate x + triangleCoordinate y := by
  unfold triangleCoordinate
  rw [inner_add_right, add_div]

def triangleCoordinateAddEquiv : CycleEuclidean metricTriangle ≃+ ℝ :=
  { triangleCoordinateIsometry.toEquiv with
    map_add' := coordinate_add }


theorem coordinate_lattice_iff (x : CycleEuclidean metricTriangle) :
    triangleCoordinate x ∈ AddSubgroup.zmultiples (Real.sqrt 3) ↔
      x ∈ CycleIntegral metricTriangle := by
  constructor
  · intro hx
    change ∃ n : ℤ, n • Real.sqrt 3 = triangleCoordinate x at hx
    obtain ⟨n, hn⟩ := hx
    apply (lattice_mem_iff x).mpr
    refine ⟨n, triangleCoordinateIsometry.injective ?_⟩
    change triangleCoordinate x = triangleCoordinate (n • triangleGenerator)
    rw [← Int.cast_smul_eq_zsmul ℝ, coordinate_smul]
    simpa only [zsmul_eq_mul] using hn.symm
  · intro hx
    obtain ⟨n, rfl⟩ := (lattice_mem_iff x).mp hx
    change ∃ k : ℤ, k • Real.sqrt 3 = triangleCoordinate (n • triangleGenerator)
    refine ⟨n, ?_⟩
    calc
      n • Real.sqrt 3 = (n : ℝ) * Real.sqrt 3 := by rw [zsmul_eq_mul]
      _ = triangleCoordinate ((n : ℝ) • triangleGenerator) := (coordinate_smul (n : ℝ)).symm
      _ = triangleCoordinate (n • triangleGenerator) := by rw [Int.cast_smul_eq_zsmul]

theorem coordinate_lattice_image :
    (CycleIntegral metricTriangle).map triangleCoordinateAddEquiv.toAddMonoidHom =
      AddSubgroup.zmultiples (Real.sqrt 3) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (coordinate_lattice_iff x).mpr hx
  · intro hy
    obtain ⟨x, rfl⟩ := coordinate_surjective y
    exact ⟨x, (coordinate_lattice_iff x).mp hy, rfl⟩

def triangleAlbaneseAddEquiv : Albanese metricTriangle ≃+ AddCircle (Real.sqrt 3) :=
  QuotientAddGroup.congr (CycleIntegral metricTriangle)
    (AddSubgroup.zmultiples (Real.sqrt 3)) triangleCoordinateAddEquiv
    coordinate_lattice_image

theorem albanese_coordinate (x : CycleEuclidean metricTriangle) :
    triangleAlbaneseAddEquiv (albaneseProjection metricTriangle x) =
      (triangleCoordinate x : AddCircle (Real.sqrt 3)) := rfl

theorem coordinate_set_image :
    Set.image triangleCoordinate
      (CycleIntegral metricTriangle : Set (CycleEuclidean metricTriangle)) =
      (AddSubgroup.zmultiples (Real.sqrt 3) : Set ℝ) := by
  exact congrArg (fun S : AddSubgroup ℝ => (S : Set ℝ)) coordinate_lattice_image


theorem albanese_isometry : Isometry triangleAlbaneseAddEquiv := by
  have hzero : triangleCoordinateIsometry 0 = 0 := by
    change triangleCoordinate 0 = 0
    unfold triangleCoordinate
    simp
  let e := triangleCoordinateIsometry.toRealLinearIsometryEquivOfMapZero hzero
  have he (x : CycleEuclidean metricTriangle) :
      e x ∈ AddSubgroup.zmultiples (Real.sqrt 3) ↔
        x ∈ CycleIntegral metricTriangle := by
    change triangleCoordinate x ∈ AddSubgroup.zmultiples (Real.sqrt 3) ↔
      x ∈ CycleIntegral metricTriangle
    exact coordinate_lattice_iff x
  obtain ⟨q, _, hcomm⟩ := quotient_exists_quotient_isometry
    (CycleIntegral metricTriangle) (AddSubgroup.zmultiples (Real.sqrt 3)) e he
  have hq (a : Albanese metricTriangle) : q a = triangleAlbaneseAddEquiv a := by
    obtain ⟨x, rfl⟩ := albaneseProjection_surjective metricTriangle a
    have hx := congrFun hcomm x
    change (triangleCoordinate x : AddCircle (Real.sqrt 3)) =
      q (albaneseProjection metricTriangle x) at hx
    exact hx.symm.trans (albanese_coordinate x).symm
  apply Isometry.of_dist_eq
  intro a b
  rw [← hq a, ← hq b]
  exact q.isometry.dist_eq a b

def triangleAlbaneseIsometry : Albanese metricTriangle ≃ᵢ AddCircle (Real.sqrt 3) :=
  { triangleAlbaneseAddEquiv.toEquiv with isometry_toFun := albanese_isometry }

theorem triangle_albanese :
    ∃ f : Albanese metricTriangle ≃ᵢ AddCircle (Real.sqrt 3), f 0 = 0 :=
  ⟨triangleAlbaneseIsometry, triangleAlbaneseAddEquiv.map_zero⟩

end Theorie.Reseaux.TriangleAlbanese
