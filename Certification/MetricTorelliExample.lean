import Graphes.WeightedGraphicAlbanese
import Certification.GraphicAlbaneseTriangle

/-! # Metric Torelli example: a weighted triangle and a weighted quadrilateral -/

noncomputable section

open Theorie
open scoped BigOperators Matrix

namespace Theorie.Reseaux

open Theorie.Reseaux.TriangleDiscriminant

def I5_triangleLength : TriangleEdge → ℝ
  | none => 2
  | some (Sum.inl _) => 3
  | some (Sum.inr _) => 1

theorem I5_triangleLength_pos (e : TriangleEdge) :
    0 < I5_triangleLength e := by
  cases e with
  | none => norm_num [I5_triangleLength]
  | some e => cases e <;> norm_num [I5_triangleLength]

theorem I5_triangleLength_sum :
    (∑ e : TriangleEdge, I5_triangleLength e) = 6 := by
  norm_num [I5_triangleLength, Fintype.sum_option,
    Fintype.sum_sum_type, Fin.sum_univ_one]

def I5_triangleWeightedGenerator :
    weightedCycleSpan metricTriangle I5_triangleLength I5_triangleLength_pos :=
  weightedCycleEquiv metricTriangle I5_triangleLength I5_triangleLength_pos
    TriangleAlbanese.triangleGenerator

theorem I5_triangleWeightedGenerator_inner :
    inner ℝ I5_triangleWeightedGenerator I5_triangleWeightedGenerator = 6 := by
  unfold I5_triangleWeightedGenerator
  rw [weightedCycle_inner]
  change weightedPairing I5_triangleLength (integralEmbedding cycleVector)
    (integralEmbedding cycleVector) = 6
  norm_num [weightedPairing, integralEmbedding, cycleVector, I5_triangleLength,
    Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_one]

theorem I5_triangleWeightedGenerator_real
    (x : weightedCycleSpan metricTriangle I5_triangleLength I5_triangleLength_pos) :
    ∃ t : ℝ, x = t • I5_triangleWeightedGenerator :=
  weightedGenerator_real_generates metricTriangle I5_triangleLength
    I5_triangleLength_pos TriangleAlbanese.triangleGenerator TriangleAlbanese.real_generates x

theorem I5_triangleWeightedGenerator_integral
    (x : weightedCycleSpan metricTriangle I5_triangleLength I5_triangleLength_pos) :
    x ∈ WeightedCycleIntegral metricTriangle I5_triangleLength I5_triangleLength_pos ↔
      ∃ n : ℤ, x = n • I5_triangleWeightedGenerator :=
  weightedGenerator_integral_generates metricTriangle I5_triangleLength
    I5_triangleLength_pos TriangleAlbanese.triangleGenerator TriangleAlbanese.lattice_mem_iff x

def I5_triangleAlbaneseAddEquiv :
    WeightedAlbanese metricTriangle I5_triangleLength I5_triangleLength_pos ≃+
      AddCircle (Real.sqrt 6) :=
  rankOneWeightedAlbaneseAddEquiv metricTriangle I5_triangleLength
    I5_triangleLength_pos I5_triangleWeightedGenerator
    (by norm_num) I5_triangleWeightedGenerator_inner I5_triangleWeightedGenerator_real
    I5_triangleWeightedGenerator_integral

def I5_triangleAlbaneseIsometry :
    WeightedAlbanese metricTriangle I5_triangleLength I5_triangleLength_pos ≃ᵢ
      AddCircle (Real.sqrt 6) :=
  { I5_triangleAlbaneseAddEquiv.toEquiv with
    isometry_toFun := rankOneWeightedAlbanese_isometry metricTriangle
      I5_triangleLength I5_triangleLength_pos I5_triangleWeightedGenerator
      (by norm_num) I5_triangleWeightedGenerator_inner I5_triangleWeightedGenerator_real
      I5_triangleWeightedGenerator_integral }

theorem I5_triangle_albanese :
    ∃ f : WeightedAlbanese metricTriangle I5_triangleLength I5_triangleLength_pos ≃ᵢ
      AddCircle (Real.sqrt 6), f 0 = 0 :=
  ⟨I5_triangleAlbaneseIsometry, I5_triangleAlbaneseAddEquiv.map_zero⟩

def I5_cycleFourVector : Fin 4 → ℤ := fun _ => 1

theorem I5_cycleFourVector_mem :
    I5_cycleFourVector ∈ metricCycleFour.intCycleLattice := by
  change metricCycleFour.incidence ℤ *ᵥ I5_cycleFourVector = 0
  funext v
  fin_cases v <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    metricCycleFour, Network.incidence, I5_cycleFourVector]

theorem I5_cycleFourVector_generates (x : Fin 4 → ℤ)
    (hx : x ∈ metricCycleFour.intCycleLattice) :
    x = x 0 • I5_cycleFourVector := by
  change metricCycleFour.incidence ℤ *ᵥ x = 0 at hx
  have h1 := congrFun hx (1 : Fin 4)
  have h2 := congrFun hx (2 : Fin 4)
  have h3 := congrFun hx (3 : Fin 4)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    metricCycleFour, Network.incidence] at h1 h2 h3
  funext e
  fin_cases e <;> simp [I5_cycleFourVector] <;> omega

def I5_cycleFourIntegralGenerator : metricCycleFour.intCycleLattice :=
  ⟨I5_cycleFourVector, I5_cycleFourVector_mem⟩

theorem I5_cycleFourIntegralGenerator_generates
    (x : metricCycleFour.intCycleLattice) :
    x = x.val 0 • I5_cycleFourIntegralGenerator := by
  apply Subtype.ext
  exact I5_cycleFourVector_generates x.val x.property

theorem I5_cycleFour_cycleSpan_eq :
    euclideanSpan metricCycleFour.intCycleLattice =
      Submodule.span ℝ {integralEmbedding I5_cycleFourVector} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨x, hx, rfl⟩
    rw [I5_cycleFourVector_generates x hx, map_smul]
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact (Submodule.span ℝ {integralEmbedding I5_cycleFourVector}).smul_mem (x 0 : ℝ)
      (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    apply Submodule.subset_span
    exact ⟨I5_cycleFourVector, I5_cycleFourVector_mem, rfl⟩

def I5_cycleFourGenerator : CycleEuclidean metricCycleFour :=
  (integralIntrinsicEquiv metricCycleFour.intCycleLattice I5_cycleFourIntegralGenerator).val

theorem I5_cycleFourGenerator_integral (x : CycleEuclidean metricCycleFour) :
    x ∈ CycleIntegral metricCycleFour ↔ ∃ n : ℤ, x = n • I5_cycleFourGenerator := by
  constructor
  · intro hx
    let y : intrinsicLattice metricCycleFour.intCycleLattice := ⟨x, hx⟩
    obtain ⟨a, ha⟩ := (integralIntrinsicEquiv metricCycleFour.intCycleLattice).surjective y
    refine ⟨a.val 0, ?_⟩
    have hv := congrArg Subtype.val ha
    change (integralIntrinsicEquiv metricCycleFour.intCycleLattice a).val = x at hv
    rw [← hv]
    conv_lhs => rw [I5_cycleFourIntegralGenerator_generates a]
    rw [map_smul]
    rfl
  · rintro ⟨n, rfl⟩
    exact (CycleIntegral metricCycleFour).zsmul_mem
      (integralIntrinsicEquiv metricCycleFour.intCycleLattice I5_cycleFourIntegralGenerator).property n

theorem I5_cycleFourGenerator_real (x : CycleEuclidean metricCycleFour) :
    ∃ t : ℝ, x = t • I5_cycleFourGenerator := by
  have hx := x.property
  change x.val ∈ euclideanSpan metricCycleFour.intCycleLattice at hx
  rw [I5_cycleFour_cycleSpan_eq] at hx
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
  refine ⟨t, Subtype.ext ?_⟩
  change x.val = t • integralEmbedding I5_cycleFourVector
  exact ht.symm

def I5_cycleFourLength (e : Fin 4) : ℝ :=
  if e.val < 2 then 1 else 2

theorem I5_cycleFourLength_pos (e : Fin 4) :
    0 < I5_cycleFourLength e := by
  unfold I5_cycleFourLength
  split <;> norm_num

theorem I5_cycleFourLength_sum :
    (∑ e : Fin 4, I5_cycleFourLength e) = 6 := by
  norm_num [Fin.sum_univ_succ, I5_cycleFourLength]

def I5_cycleFourWeightedGenerator :
    weightedCycleSpan metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos :=
  weightedCycleEquiv metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos
    I5_cycleFourGenerator

theorem I5_cycleFourWeightedGenerator_inner :
    inner ℝ I5_cycleFourWeightedGenerator I5_cycleFourWeightedGenerator = 6 := by
  unfold I5_cycleFourWeightedGenerator
  rw [weightedCycle_inner]
  change weightedPairing I5_cycleFourLength (integralEmbedding I5_cycleFourVector)
    (integralEmbedding I5_cycleFourVector) = 6
  norm_num [weightedPairing, integralEmbedding, I5_cycleFourVector,
    I5_cycleFourLength, Fin.sum_univ_succ]

theorem I5_cycleFourWeightedGenerator_real
    (x : weightedCycleSpan metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos) :
    ∃ t : ℝ, x = t • I5_cycleFourWeightedGenerator :=
  weightedGenerator_real_generates metricCycleFour I5_cycleFourLength
    I5_cycleFourLength_pos I5_cycleFourGenerator I5_cycleFourGenerator_real x

theorem I5_cycleFourWeightedGenerator_integral
    (x : weightedCycleSpan metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos) :
    x ∈ WeightedCycleIntegral metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos ↔
      ∃ n : ℤ, x = n • I5_cycleFourWeightedGenerator :=
  weightedGenerator_integral_generates metricCycleFour I5_cycleFourLength
    I5_cycleFourLength_pos I5_cycleFourGenerator I5_cycleFourGenerator_integral x

def I5_cycleFourAlbaneseAddEquiv :
    WeightedAlbanese metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos ≃+
      AddCircle (Real.sqrt 6) :=
  rankOneWeightedAlbaneseAddEquiv metricCycleFour I5_cycleFourLength
    I5_cycleFourLength_pos I5_cycleFourWeightedGenerator
    (by norm_num) I5_cycleFourWeightedGenerator_inner I5_cycleFourWeightedGenerator_real
    I5_cycleFourWeightedGenerator_integral

def I5_cycleFourAlbaneseIsometry :
    WeightedAlbanese metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos ≃ᵢ
      AddCircle (Real.sqrt 6) :=
  { I5_cycleFourAlbaneseAddEquiv.toEquiv with
    isometry_toFun := rankOneWeightedAlbanese_isometry metricCycleFour
      I5_cycleFourLength I5_cycleFourLength_pos I5_cycleFourWeightedGenerator
      (by norm_num) I5_cycleFourWeightedGenerator_inner I5_cycleFourWeightedGenerator_real
      I5_cycleFourWeightedGenerator_integral }

theorem I5_cycleFour_albanese :
    ∃ f : WeightedAlbanese metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos ≃ᵢ
      AddCircle (Real.sqrt 6), f 0 = 0 :=
  ⟨I5_cycleFourAlbaneseIsometry, I5_cycleFourAlbaneseAddEquiv.map_zero⟩

theorem I5_triangle_quadratic (k : ℤ) :
    ‖k • I5_triangleWeightedGenerator‖ ^ 2 = 6 * (k : ℝ) ^ 2 :=
  rankOne_quadratic I5_triangleWeightedGenerator
    (by norm_num) I5_triangleWeightedGenerator_inner k

theorem I5_cycleFour_quadratic (k : ℤ) :
    ‖k • I5_cycleFourWeightedGenerator‖ ^ 2 = 6 * (k : ℝ) ^ 2 :=
  rankOne_quadratic I5_cycleFourWeightedGenerator
    (by norm_num) I5_cycleFourWeightedGenerator_inner k

theorem I5_quadratic_eq (k : ℤ) :
    ‖k • I5_triangleWeightedGenerator‖ ^ 2 =
      ‖k • I5_cycleFourWeightedGenerator‖ ^ 2 := by
  rw [I5_triangle_quadratic, I5_cycleFour_quadratic]

def I5_triangle_cycleFour_isometry :
    WeightedAlbanese metricTriangle I5_triangleLength I5_triangleLength_pos ≃ᵢ
      WeightedAlbanese metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos :=
  I5_triangleAlbaneseIsometry.trans I5_cycleFourAlbaneseIsometry.symm

theorem I5_triangle_cycleFour_isometry_zero :
    I5_triangle_cycleFour_isometry 0 = 0 := by
  change I5_cycleFourAlbaneseIsometry.symm (I5_triangleAlbaneseIsometry 0) = 0
  have ht : I5_triangleAlbaneseIsometry 0 = 0 := I5_triangleAlbaneseAddEquiv.map_zero
  have hq : I5_cycleFourAlbaneseIsometry 0 = 0 := I5_cycleFourAlbaneseAddEquiv.map_zero
  rw [ht, ← hq]
  exact I5_cycleFourAlbaneseIsometry.symm_apply_apply 0

theorem I5_no_vertex_equiv : ¬ Nonempty (Fin 3 ≃ Fin 4) := by
  rintro ⟨p⟩
  have h := Fintype.card_congr p
  norm_num at h

theorem I5_no_edge_equiv : ¬ Nonempty (TriangleEdge ≃ Fin 4) := by
  rintro ⟨q⟩
  have h := Fintype.card_congr q
  norm_num [TriangleEdge] at h

theorem I5_metric_torelli_example :
    (∃ f : WeightedAlbanese metricTriangle I5_triangleLength I5_triangleLength_pos ≃ᵢ
      WeightedAlbanese metricCycleFour I5_cycleFourLength I5_cycleFourLength_pos,
      f 0 = 0) ∧
    (∀ k : ℤ, ‖k • I5_triangleWeightedGenerator‖ ^ 2 = 6 * (k : ℝ) ^ 2 ∧
      ‖k • I5_cycleFourWeightedGenerator‖ ^ 2 = 6 * (k : ℝ) ^ 2) ∧
    (¬ Nonempty (Fin 3 ≃ Fin 4)) ∧
    (¬ Nonempty (TriangleEdge ≃ Fin 4)) := by
  exact ⟨⟨I5_triangle_cycleFour_isometry, I5_triangle_cycleFour_isometry_zero⟩,
    fun k => ⟨I5_triangle_quadratic k, I5_cycleFour_quadratic k⟩,
    I5_no_vertex_equiv, I5_no_edge_equiv⟩

end Theorie.Reseaux
