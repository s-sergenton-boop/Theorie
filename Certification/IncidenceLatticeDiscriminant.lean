import Reseaux.GroupesCritiques.CriticalDiscriminant
import Certification.IncidenceLatticeMetric

/-!
# Discriminant certification of the historical triangle

Cardinality, marked classes, pairings and additive orders for the historical triangle.
-/

noncomputable section

open Theorie
open Theorie.Reseaux.Elementary
open scoped BigOperators Matrix

namespace Theorie.Reseaux
namespace TriangleDiscriminant

/-- The cycle discriminant of the historical triangle has cardinality three. -/
theorem triangle_cycle_discriminant_card :
    Nat.card (IntrinsicDiscriminant metricTriangle.intCycleLattice) = 3 := by
  rw [intrinsicDiscriminant_card (fundamentalCycleBasis metricTriangle 0 metricTriangleTree
    metricTriangleTree_mem),
    metricTriangle_cycleGram_det]
  decide

/-- The cut discriminant of the historical triangle has cardinality three. -/
theorem triangle_cut_discriminant_card :
    Nat.card (IntrinsicDiscriminant metricTriangle.intCutLattice) = 3 := by
  rw [intrinsicDiscriminant_card (fundamentalCutBasis metricTriangle 0 metricTriangleTree
    metricTriangleTree_mem),
    metricTriangle_cutGram_det]
  decide

theorem triangle_cycle_discriminant_finite :
    Finite (IntrinsicDiscriminant metricTriangle.intCycleLattice) :=
  intrinsicDiscriminant_finite
    (fundamentalCycleBasis metricTriangle 0 metricTriangleTree metricTriangleTree_mem)

theorem triangle_cut_discriminant_finite :
    Finite (IntrinsicDiscriminant metricTriangle.intCutLattice) :=
  intrinsicDiscriminant_finite
    (fundamentalCutBasis metricTriangle 0 metricTriangleTree metricTriangleTree_mem)

def cycleVector : TriangleEdge → ℤ
  | none => 1
  | some _ => -1

theorem cycleVector_mem : cycleVector ∈ metricTriangle.intCycleLattice := by
  change metricTriangle.incidence ℤ *ᵥ cycleVector = 0
  funext v
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv with rfl | rfl | rfl <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_option,
      Fintype.sum_sum_type, Fin.sum_univ_one, metricTriangle, Network.incidence,
      Network.addPolarEdge, Elementary.seriesNetwork, cycleVector,
      (show (0 : Fin 3) ≠ 1 from by decide),
      (show (0 : Fin 3) ≠ 2 from by decide),
      (show (1 : Fin 3) ≠ 0 from by decide),
      (show (1 : Fin 3) ≠ 2 from by decide),
      (show (2 : Fin 3) ≠ 0 from by decide),
      (show (2 : Fin 3) ≠ 1 from by decide)]

private theorem triangle_cycleVector_generates (x : TriangleEdge → ℤ)
    (hx : x ∈ metricTriangle.intCycleLattice) :
    x = x none • cycleVector := by
  change metricTriangle.incidence ℤ *ᵥ x = 0 at hx
  have h0 := congrFun hx (0 : Fin 3)
  have h2 := congrFun hx (2 : Fin 3)
  norm_num [Matrix.mulVec, dotProduct, Fintype.sum_option,
    Fintype.sum_sum_type, Fin.sum_univ_one, metricTriangle, Network.incidence,
    Network.addPolarEdge, Elementary.seriesNetwork,
    (show (0 : Fin 3) ≠ 2 from by decide),
    (show (1 : Fin 3) ≠ 2 from by decide),
    (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide),
    (show (0 : Fin 3) ≠ 1 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide)] at h0 h2
  funext e
  cases e with
  | none => simp [cycleVector]
  | some e =>
    cases e with
    | inl i =>
      fin_cases i
      simp [cycleVector]
      omega
    | inr i =>
      fin_cases i
      simp [cycleVector]
      omega

private theorem cycleVector_embedding_mem :
    integralEmbedding cycleVector ∈ euclideanSpan metricTriangle.intCycleLattice := by
  apply Submodule.subset_span
  exact ⟨cycleVector, cycleVector_mem, rfl⟩

theorem triangle_cycleSpan_eq :
    euclideanSpan metricTriangle.intCycleLattice =
      Submodule.span ℝ {integralEmbedding cycleVector} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨x, hx, rfl⟩
    rw [triangle_cycleVector_generates x hx, map_smul]
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact (Submodule.span ℝ {integralEmbedding cycleVector}).smul_mem (x none : ℝ)
      (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact cycleVector_embedding_mem

theorem cycleVector_inner_self :
    inner ℝ (integralEmbedding cycleVector) (integralEmbedding cycleVector) = 3 := by
  rw [integralEmbedding_inner]
  norm_num [cycleVector, Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_one]

def polarUnit : TriangleEdge → ℤ := Pi.single none 1

private theorem polarUnit_inner_cycleVector :
    inner ℝ (integralEmbedding polarUnit) (integralEmbedding cycleVector) = 1 := by
  rw [integralEmbedding_inner]
  norm_num [polarUnit, cycleVector, Fintype.sum_option, Fintype.sum_sum_type,
    Fin.sum_univ_one, Pi.single_apply]

private theorem polarUnit_inner_self :
    inner ℝ (integralEmbedding polarUnit) (integralEmbedding polarUnit) = 1 := by
  rw [integralEmbedding_inner]
  norm_num [polarUnit, Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.single_apply]

theorem triangle_cycleProjection_polarUnit :
    (euclideanSpan metricTriangle.intCycleLattice).starProjection (integralEmbedding polarUnit) =
      (1 / 3 : ℝ) • integralEmbedding cycleVector := by
  rw [triangle_cycleSpan_eq, Submodule.starProjection_singleton]
  rw [real_inner_comm (integralEmbedding polarUnit) (integralEmbedding cycleVector),
    polarUnit_inner_cycleVector, ← real_inner_self_eq_norm_sq, cycleVector_inner_self]
  norm_num

theorem triangle_cutProjection_polarUnit :
    (euclideanSpan metricTriangle.intCutLattice).starProjection (integralEmbedding polarUnit) =
      integralEmbedding polarUnit - (1 / 3 : ℝ) • integralEmbedding cycleVector := by
  have h := triangle_cycleProjection_polarUnit
  rw [intrinsicCycleProjection_eq_complement metricTriangle] at h
  calc
    _ = integralEmbedding polarUnit
      - (integralEmbedding polarUnit -
        (euclideanSpan metricTriangle.intCutLattice).starProjection
          (integralEmbedding polarUnit)) := by abel
    _ = _ := by rw [h]

theorem triangle_cycleProjection_inner_self :
    inner ℝ ((euclideanSpan metricTriangle.intCycleLattice).starProjection
      (integralEmbedding polarUnit))
      ((euclideanSpan metricTriangle.intCycleLattice).starProjection
        (integralEmbedding polarUnit)) = 1 / 3 := by
  rw [triangle_cycleProjection_polarUnit, real_inner_smul_left, real_inner_smul_right,
    cycleVector_inner_self]
  norm_num

theorem triangle_cutProjection_inner_self :
    inner ℝ ((euclideanSpan metricTriangle.intCutLattice).starProjection
      (integralEmbedding polarUnit))
      ((euclideanSpan metricTriangle.intCutLattice).starProjection
        (integralEmbedding polarUnit)) = 2 / 3 := by
  rw [triangle_cutProjection_polarUnit, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  have hrev : inner ℝ (integralEmbedding cycleVector) (integralEmbedding polarUnit) = 1 := by
    rw [real_inner_comm (integralEmbedding polarUnit) (integralEmbedding cycleVector)]
    exact polarUnit_inner_cycleVector
  simp only [polarUnit_inner_self, polarUnit_inner_cycleVector, hrev, cycleVector_inner_self]
  norm_num

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem triangle_cycleRatPair (p : Module.Basis ι ℤ metricTriangle.intCycleLattice) :
    intrinsicDualRatPair p (intrinsicIntegralProjection metricTriangle.intCycleLattice polarUnit)
      (intrinsicIntegralProjection metricTriangle.intCycleLattice polarUnit) = 1 / 3 := by
  apply Rat.cast_injective (α := ℝ)
  rw [intrinsicDualRatPair_cast]
  change inner ℝ ((euclideanSpan metricTriangle.intCycleLattice).starProjection
    (integralEmbedding polarUnit))
    ((euclideanSpan metricTriangle.intCycleLattice).starProjection
      (integralEmbedding polarUnit)) = _
  rw [triangle_cycleProjection_inner_self]
  norm_num

private theorem triangle_cutRatPair (q : Module.Basis κ ℤ metricTriangle.intCutLattice) :
    intrinsicDualRatPair q (intrinsicIntegralProjection metricTriangle.intCutLattice polarUnit)
      (intrinsicIntegralProjection metricTriangle.intCutLattice polarUnit) = 2 / 3 := by
  apply Rat.cast_injective (α := ℝ)
  rw [intrinsicDualRatPair_cast]
  change inner ℝ ((euclideanSpan metricTriangle.intCutLattice).starProjection
    (integralEmbedding polarUnit))
    ((euclideanSpan metricTriangle.intCutLattice).starProjection (integralEmbedding polarUnit)) = _
  rw [triangle_cutProjection_inner_self]
  norm_num

theorem triangle_cyclePair :
    intrinsicDiscriminantPair metricTriangle.intCycleLattice
      (intrinsicDiscriminantEdgeClass metricTriangle.intCycleLattice none)
      (intrinsicDiscriminantEdgeClass metricTriangle.intCycleLattice none) =
        ((1 / 3 : ℚ) : RationalModInteger) := by
  rw [intrinsicDiscriminantPair_eq_ofBasis
    (fundamentalCycleBasis metricTriangle 0 metricTriangleTree metricTriangleTree_mem)]
  change (intrinsicDualRatPair _
    (intrinsicIntegralProjection metricTriangle.intCycleLattice polarUnit)
    (intrinsicIntegralProjection metricTriangle.intCycleLattice polarUnit) : RationalModInteger) = _
  rw [triangle_cycleRatPair]

theorem triangle_cutPair :
    intrinsicDiscriminantPair metricTriangle.intCutLattice
      (intrinsicDiscriminantEdgeClass metricTriangle.intCutLattice none)
      (intrinsicDiscriminantEdgeClass metricTriangle.intCutLattice none) =
        ((2 / 3 : ℚ) : RationalModInteger) := by
  rw [intrinsicDiscriminantPair_eq_ofBasis
    (fundamentalCutBasis metricTriangle 0 metricTriangleTree metricTriangleTree_mem)]
  change (intrinsicDualRatPair _
    (intrinsicIntegralProjection metricTriangle.intCutLattice polarUnit)
    (intrinsicIntegralProjection metricTriangle.intCutLattice polarUnit) : RationalModInteger) = _
  rw [triangle_cutRatPair]

theorem triangle_polarClasses_correspond :
    intrinsicCycleCutDiscriminantEquiv metricTriangle 0 metricTriangle_reaches
      (intrinsicDiscriminantEdgeClass metricTriangle.intCycleLattice none) =
        intrinsicDiscriminantEdgeClass metricTriangle.intCutLattice none :=
  intrinsicCycleCutDiscriminantEquiv_edgeClass metricTriangle 0 metricTriangle_reaches none

theorem triangle_pair_sum :
    intrinsicDiscriminantPair metricTriangle.intCycleLattice
      (intrinsicDiscriminantEdgeClass metricTriangle.intCycleLattice none)
      (intrinsicDiscriminantEdgeClass metricTriangle.intCycleLattice none) +
    intrinsicDiscriminantPair metricTriangle.intCutLattice
      (intrinsicDiscriminantEdgeClass metricTriangle.intCutLattice none)
      (intrinsicDiscriminantEdgeClass metricTriangle.intCutLattice none) = 0 := by
  rw [triangle_cyclePair, triangle_cutPair, ← AddCircle.coe_add]
  norm_num

theorem triangle_cycleClass_ne_zero :
    intrinsicDiscriminantEdgeClass metricTriangle.intCycleLattice none ≠ 0 := by
  intro h
  have hp := triangle_cyclePair
  rw [h, map_zero] at hp
  have hz : ((1 / 3 : ℚ) : RationalModInteger) = 0 := hp.symm
  rw [AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨n, hn⟩ := hz
  rw [zsmul_eq_mul, mul_one] at hn
  have hh : (3 * n : ℤ) = 1 := by exact_mod_cast (show (3 : ℚ) * (n : ℚ) = 1 by linarith)
  omega

theorem triangle_cutClass_ne_zero :
    intrinsicDiscriminantEdgeClass metricTriangle.intCutLattice none ≠ 0 := by
  intro h
  apply triangle_cycleClass_ne_zero
  apply (intrinsicCycleCutDiscriminantEquiv metricTriangle 0 metricTriangle_reaches).injective
  rw [triangle_polarClasses_correspond, h, map_zero]

theorem triangle_cycleClass_order :
    addOrderOf (intrinsicDiscriminantEdgeClass metricTriangle.intCycleLattice none) = 3 := by
  have hd := addOrderOf_dvd_natCard
    (intrinsicDiscriminantEdgeClass metricTriangle.intCycleLattice none)
  rw [triangle_cycle_discriminant_card] at hd
  rcases (Nat.dvd_prime (show Nat.Prime 3 by decide)).mp hd with h | h
  · exact False.elim (triangle_cycleClass_ne_zero (AddMonoid.addOrderOf_eq_one_iff.mp h))
  · exact h

theorem triangle_cutClass_order :
    addOrderOf (intrinsicDiscriminantEdgeClass metricTriangle.intCutLattice none) = 3 := by
  have hd := addOrderOf_dvd_natCard
    (intrinsicDiscriminantEdgeClass metricTriangle.intCutLattice none)
  rw [triangle_cut_discriminant_card] at hd
  rcases (Nat.dvd_prime (show Nat.Prime 3 by decide)).mp hd with h | h
  · exact False.elim (triangle_cutClass_ne_zero (AddMonoid.addOrderOf_eq_one_iff.mp h))
  · exact h

/-- The historical triangle cycle lattice is generated by its cycle vector. -/
theorem cycleVector_generates (x : TriangleEdge → ℤ)
    (hx : x ∈ metricTriangle.intCycleLattice) :
    x = x none • cycleVector :=
  triangle_cycleVector_generates x hx

end TriangleDiscriminant
end Theorie.Reseaux
