import Fondations.IntegralLatticeCoordinateGeometry
import Graphes.SignedCircuitsCocircuits

/-!
# Delaunay decomposition of graphic lattices

Integral cube sections, Delaunay cells and faces, and intrinsic reconstruction of the generating coordinate hyperplanes.
-/

noncomputable section

namespace Theorie.Reseaux

section DelaunayForestSeparation

variable {V E : Type*} [DecidableEq E]

/-- The separation vector has unit coefficient on the removed forest edge. -/
theorem fundamentalSeparationVector_self_of_forest (G : Network V E)
    (S : Finset E) (hS : G.IsEdgeForest S) (t : E) (ht : t ∈ S) :
    fundamentalSeparationVector G S t t = 1 := by
  classical
  have hn := hS t ht
  have hr : (G.restrictEdges (S.erase t)).Reaches (G.head t) (G.head t) :=
    Relation.ReflTransGen.refl
  simp [fundamentalSeparationVector, Network.forestSignedSeparation,
    Network.forestSeparationIndicator, hn, hr]

/-- A separation vector isolates its distinguished edge within a forest. -/
theorem forestSeparationVector_isolates (G : Network V E)
    (S : Finset E) (hS : G.IsEdgeForest S) (t : E) (ht : t ∈ S)
    (e : E) (he : e ∈ S) :
    fundamentalSeparationVector G S t e = (if e = t then 1 else 0) := by
  by_cases het : e = t
  · subst e
    simpa using fundamentalSeparationVector_self_of_forest G S hS t ht
  · rw [ite_eq_right het]
    exact fundamentalSeparationVector_retained G S t e (Finset.mem_erase.mpr ⟨het, he⟩)

end DelaunayForestSeparation

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators

section DelaunayForestIntegrality

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] in
/-- Integral coordinates outside a forest force every cycle coordinate to be integral. -/
theorem cycle_coordinates_integral_of_forest (G : Network V E)
    (S : Finset E) (hS : G.IsEdgeForest S)
    (x : EuclideanSpace ℝ E) (hx : x ∈ euclideanCycleSpan G)
    (hi : ∀ e ∉ S, ∃ n : ℤ, x e = (n : ℝ)) :
    ∀ e : E, ∃ n : ℤ, x e = (n : ℝ) := by
  classical
  intro t
  by_cases ht : t ∈ S
  · let c := fundamentalSeparationVector G S t
    let a : E → ℤ := fun e => if h : e ∉ S then Classical.choose (hi e h) else 0
    have hc : integralEmbedding c ∈ euclideanCutSpan G := by
      apply Submodule.subset_span
      exact ⟨c, fundamentalSeparationVector_mem G S t, rfl⟩
    have ho := euclideanSpans_orthogonal G (integralEmbedding c) x hc hx
    rw [PiLp.inner_apply] at ho
    have hs : (∑ e : E, (c e : ℝ) * x e) = 0 := by
      simpa [integralEmbedding_apply, real_inner_comm, mul_comm] using ho
    have hterm : ∀ e : E, (c e : ℝ) * x e =
        (if e = t then x t else 0) + ((c e * a e : ℤ) : ℝ) := by
      intro e
      by_cases he : e ∈ S
      · have hz := forestSeparationVector_isolates G S hS t ht e he
        by_cases het : e = t
        · subst e
          simp [c, a, he, hz]
        · simp [c, a, he, het, hz]
      · have het : e ≠ t := fun h => he (h ▸ ht)
        have ha : x e = (a e : ℝ) := by
          simpa [a, he] using Classical.choose_spec (hi e he)
        simp [het, ha, Int.cast_mul]
    simp_rw [hterm] at hs
    rw [Finset.sum_add_distrib] at hs
    have htSum : (∑ e : E, if e = t then x t else 0) = x t := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro e _ he
        simp [he]
      · simp
    rw [htSum, ← Int.cast_sum] at hs
    refine ⟨-(∑ e : E, c e * a e), ?_⟩
    rw [Int.cast_neg]
    linarith only [hs]
  · exact hi t ht

end DelaunayForestIntegrality

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section DelaunayFractionalCircuit

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every nonintegral real circulation contains a circuit of fractional coordinates. -/
theorem cycle_exists_fractional_circuit (G : Network V E)
    (x : EuclideanSpace ℝ E) (hx : x ∈ euclideanCycleSpan G)
    (hn : ∃ e : E, ¬ ∃ n : ℤ, x e = (n : ℝ)) :
    ∃ C : Finset E, IsCircuit G C ∧
      ∀ e ∈ C, ¬ ∃ n : ℤ, x e = (n : ℝ) := by
  classical
  let S := Finset.univ.filter (fun e : E => ¬ ∃ n : ℤ, x e = (n : ℝ))
  have hi : ∀ e ∉ S, ∃ n : ℤ, x e = (n : ℝ) := by
    intro e he
    by_contra h
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)
  have hS : ¬ G.IsEdgeForest S := by
    intro hf
    obtain ⟨e, he⟩ := hn
    exact he (cycle_coordinates_integral_of_forest G S hf x hx hi e)
  obtain ⟨C, hCS, hC⟩ := exists_circuit_subset_of_not_forest G S hS
  exact ⟨C, hC, fun e he => (Finset.mem_filter.mp (hCS he)).2⟩

end DelaunayFractionalCircuit

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section DelaunayFractionalDirection

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A nonintegral circulation admits a nonzero cycle direction supported on fractional
coordinates. -/
theorem cycle_exists_fractional_direction (G : Network V E)
    (x : EuclideanSpace ℝ E) (hx : x ∈ euclideanCycleSpan G)
    (hn : ∃ e : E, ¬ ∃ n : ℤ, x e = (n : ℝ)) :
    ∃ d : EuclideanSpace ℝ E, d ∈ euclideanCycleSpan G ∧ d ≠ 0 ∧
      ∀ e : E, d e ≠ 0 → ¬ ∃ n : ℤ, x e = (n : ℝ) := by
  classical
  obtain ⟨C, hC, hfrac⟩ := cycle_exists_fractional_circuit G x hx hn
  obtain ⟨t, ht⟩ := D1_circuit_nonempty G hC
  obtain ⟨u, hu, hut, hs⟩ := D3_exists_signed_circuit G hC ht
  refine ⟨integralEmbedding u, ?_, ?_, ?_⟩
  · apply Submodule.subset_span
    exact ⟨u, hu.1, rfl⟩
  · intro hz
    have he := congrArg (fun z : EuclideanSpace ℝ E => z t) hz
    change (u t : ℝ) = 0 at he
    rw [hut] at he
    norm_num at he
  · intro e he
    apply hfrac e
    apply (hs e).mp
    intro hz
    apply he
    change (u e : ℝ) = 0
    simp [hz]

end DelaunayFractionalDirection

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section DelaunayCubeSection

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Intersection of the real cycle space with a closed integral unit cube. -/
def cycleCubeSection (G : Network V E) (a : E → ℤ) : Set (EuclideanSpace ℝ E) :=
  {x | x ∈ euclideanCycleSpan G ∧
    ∀ e : E, (a e : ℝ) ≤ x e ∧ x e ≤ (a e : ℝ) + 1}

omit [Fintype V] [DecidableEq E] in
/-- A direction supported on fractional coordinates admits a uniform positive perturbation
radius. -/
theorem cycleCubeSection_exists_radius_of_strict (a : E → ℤ)
    (x d : EuclideanSpace ℝ E)
    (hd : ∀ e : E, d e ≠ 0 → (a e : ℝ) < x e ∧ x e < (a e : ℝ) + 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ e : E, d e ≠ 0 →
      r * |d e| ≤ x e - (a e : ℝ) ∧
      r * |d e| ≤ (a e : ℝ) + 1 - x e := by
  classical
  let b : E → ℝ := fun e => if d e = 0 then 1 else
    min (x e - (a e : ℝ)) ((a e : ℝ) + 1 - x e) / (|d e| + 1)
  have hb : ∀ e : E, 0 < b e := by
    intro e
    by_cases he : d e = 0
    · simp [b, he]
    · obtain ⟨hl, hu⟩ := hd e he
      simp only [b, ite_eq_right he]
      exact div_pos (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)) (by positivity)
  let s : Set ℝ := insert 1 (Set.range b)
  have hs : s.Finite := (Set.finite_range b).insert 1
  have hne : s.Nonempty := ⟨1, Set.mem_insert 1 _⟩
  obtain ⟨r, hr, hmin⟩ := Set.exists_min_image s (fun z : ℝ => z) hs hne
  have hrp : 0 < r := by
    rcases hr with h | ⟨e, h⟩
    · rw [h]
      norm_num
    · rw [← h]
      exact hb e
  refine ⟨r, hrp, ?_⟩
  intro e he
  have hle : r ≤ b e := hmin (b e) (Set.mem_insert_of_mem _ ⟨e, rfl⟩)
  simp only [b, ite_eq_right he] at hle
  have hm := (le_div_iff₀ (show 0 < |d e| + 1 by positivity)).mp hle
  have hleft := hm.trans (min_le_left _ _)
  have hright := hm.trans (min_le_right _ _)
  constructor <;> nlinarith only [hleft, hright, hrp]

omit [Fintype V] [DecidableEq E] in
/-- Fractional coordinates satisfy the strict bounds required for a uniform radius. -/
theorem cycleCubeSection_exists_radius (G : Network V E) (a : E → ℤ)
    (x d : EuclideanSpace ℝ E) (hx : x ∈ cycleCubeSection G a)
    (hd : ∀ e : E, d e ≠ 0 → ¬ ∃ n : ℤ, x e = (n : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ e : E, d e ≠ 0 →
      r * |d e| ≤ x e - (a e : ℝ) ∧
      r * |d e| ≤ (a e : ℝ) + 1 - x e := by
  apply cycleCubeSection_exists_radius_of_strict a x d
  intro e he
  constructor
  · refine lt_of_le_of_ne (hx.2 e).1 ?_
    intro hz
    exact hd e he ⟨a e, hz.symm⟩
  · refine lt_of_le_of_ne (hx.2 e).2 ?_
    intro hz
    exact hd e he ⟨a e + 1, by simpa using hz⟩

end DelaunayCubeSection

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section DelaunayCubePerturbation

variable {V E : Type*} [Fintype E]

/-- A cycle direction supported on strict coordinate constraints admits a positive perturbation
in both directions. -/
theorem cycleCubeSection_exists_perturbation_of_strict (G : Network V E) (a : E → ℤ)
    (x d : EuclideanSpace ℝ E) (hx : x ∈ cycleCubeSection G a)
    (hd : d ∈ euclideanCycleSpan G)
    (hf : ∀ e : E, d e ≠ 0 → (a e : ℝ) < x e ∧ x e < (a e : ℝ) + 1) :
    ∃ r : ℝ, 0 < r ∧ x + r • d ∈ cycleCubeSection G a ∧
      x - r • d ∈ cycleCubeSection G a := by
  obtain ⟨r, hr, hb⟩ := cycleCubeSection_exists_radius_of_strict a x d hf
  have hs : r • d ∈ euclideanCycleSpan G := Submodule.smul_mem _ r hd
  have hbounds : ∀ e : E,
      (a e : ℝ) ≤ x e + r * d e ∧ x e + r * d e ≤ (a e : ℝ) + 1 ∧
      (a e : ℝ) ≤ x e - r * d e ∧ x e - r * d e ≤ (a e : ℝ) + 1 := by
    intro e
    by_cases he : d e = 0
    · rw [he, mul_zero, add_zero, sub_zero]
      exact ⟨(hx.2 e).1, (hx.2 e).2, (hx.2 e).1, (hx.2 e).2⟩
    · obtain ⟨hl, hu⟩ := hb e he
      have hp := mul_le_mul_of_nonneg_left (le_abs_self (d e)) hr.le
      have hn := mul_le_mul_of_nonneg_left (neg_le_abs (d e)) hr.le
      rw [mul_neg] at hn
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hl, hu, hp, hn]
  refine ⟨r, hr, ⟨Submodule.add_mem _ hx.1 hs, ?_⟩,
    ⟨Submodule.sub_mem _ hx.1 hs, ?_⟩⟩
  · intro e
    change (a e : ℝ) ≤ x e + r * d e ∧ x e + r * d e ≤ (a e : ℝ) + 1
    exact ⟨(hbounds e).1, (hbounds e).2.1⟩
  · intro e
    change (a e : ℝ) ≤ x e - r * d e ∧ x e - r * d e ≤ (a e : ℝ) + 1
    exact (hbounds e).2.2

/-- A fractional cycle direction admits a positive perturbation in both directions. -/
theorem cycleCubeSection_exists_perturbation (G : Network V E) (a : E → ℤ)
    (x d : EuclideanSpace ℝ E) (hx : x ∈ cycleCubeSection G a)
    (hd : d ∈ euclideanCycleSpan G)
    (hf : ∀ e : E, d e ≠ 0 → ¬ ∃ n : ℤ, x e = (n : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ x + r • d ∈ cycleCubeSection G a ∧
      x - r • d ∈ cycleCubeSection G a := by
  apply cycleCubeSection_exists_perturbation_of_strict G a x d hx hd
  intro e he
  constructor
  · refine lt_of_le_of_ne (hx.2 e).1 ?_
    intro hz
    exact hf e he ⟨a e, hz.symm⟩
  · refine lt_of_le_of_ne (hx.2 e).2 ?_
    intro hz
    exact hf e he ⟨a e + 1, by simpa using hz⟩

end DelaunayCubePerturbation

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section DelaunayCubeExtremality

variable {V E : Type*} [Fintype E]

/-- A closed integral cube section of the real cycle space is convex. -/
theorem convex_cycleCubeSection (G : Network V E) (a : E → ℤ) :
    Convex ℝ (cycleCubeSection G a) := by
  intro x hx y hy p q hp hq hpq
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ p hx.1)
    (Submodule.smul_mem _ q hy.1), ?_⟩
  intro e
  change (a e : ℝ) ≤ p * x e + q * y e ∧
    p * x e + q * y e ≤ (a e : ℝ) + 1
  obtain ⟨hxl, hxu⟩ := hx.2 e
  obtain ⟨hyl, hyu⟩ := hy.2 e
  have hl := add_le_add (mul_le_mul_of_nonneg_left hxl hp)
    (mul_le_mul_of_nonneg_left hyl hq)
  have hu := add_le_add (mul_le_mul_of_nonneg_left hxu hp)
    (mul_le_mul_of_nonneg_left hyu hq)
  rw [← add_mul, hpq, one_mul] at hl hu
  exact ⟨hl, hu⟩

variable [Fintype V] [DecidableEq E]

/-- Every extreme point of an integral cube section has integral coordinates. -/
theorem cycleCubeSection_extreme_integral (G : Network V E) (a : E → ℤ)
    (x : EuclideanSpace ℝ E)
    (hx : x ∈ (cycleCubeSection G a).extremePoints ℝ) :
    ∀ e : E, ∃ n : ℤ, x e = (n : ℝ) := by
  classical
  have hext := (convex_cycleCubeSection G a).mem_extremePoints_iff_forall_add_sub.mp hx
  intro e
  by_contra hn
  obtain ⟨d, hd, hdne, hf⟩ := cycle_exists_fractional_direction G x hext.1.1 ⟨e, hn⟩
  obtain ⟨r, hr, hp, hm⟩ := cycleCubeSection_exists_perturbation G a x d hext.1 hd hf
  have hz : r • d = 0 := hext.2 (r • d) hp hm
  exact hdne ((smul_eq_zero.mp hz).resolve_left (ne_of_gt hr))

end DelaunayCubeExtremality

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section DelaunayCubeSaturation

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
/-- Integral coordinates in the real cycle span give an integral cycle lattice point. -/
theorem cycleSpan_mem_lattice_of_integral_coordinates (G : Network V E)
    (x : EuclideanSpace ℝ E) (hx : x ∈ euclideanCycleSpan G)
    (hi : ∀ e : E, ∃ n : ℤ, x e = (n : ℝ)) :
    x ∈ euclideanCycleLattice G := by
  classical
  let u : E → ℤ := fun e => Classical.choose (hi e)
  have hu : integralEmbedding u = x := by
    ext e
    change (u e : ℝ) = x e
    exact (Classical.choose_spec (hi e)).symm
  rw [← hu] at hx ⊢
  have hh := euclideanCycleSpan_le_historical G hx
  change (fun e => (u e : ℝ)) ∈ G.cycleSpace ℝ at hh
  exact (integralEmbedding_mem_cycleLattice_iff G u).mpr hh

/-- Every extreme point of an integral cube section belongs to the cycle lattice. -/
theorem cycleCubeSection_extreme_mem_lattice (G : Network V E) (a : E → ℤ)
    (x : EuclideanSpace ℝ E)
    (hx : x ∈ (cycleCubeSection G a).extremePoints ℝ) :
    x ∈ euclideanCycleLattice G := by
  exact cycleSpan_mem_lattice_of_integral_coordinates G x hx.1.1
    (cycleCubeSection_extreme_integral G a x hx)

end DelaunayCubeSaturation

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section DelaunayCubeCompactness

variable {V E : Type*} [Fintype E]

/-- A closed integral cube section of the real cycle space is compact. -/
theorem isCompact_cycleCubeSection (G : Network V E) (a : E → ℤ) :
    IsCompact (cycleCubeSection G a) := by
  let B : Set (E → ℝ) := {y | ∀ e : E, y e ∈ Set.Icc (a e : ℝ) ((a e : ℝ) + 1)}
  have hB : IsCompact B := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hI : IsCompact (Set.image (WithLp.toLp 2) B) :=
    hB.image (PiLp.continuous_toLp 2 (fun _ : E => ℝ))
  have hC : IsClosed (euclideanCycleSpan G : Set (EuclideanSpace ℝ E)) :=
    (euclideanCycleSpan G).isClosed_of_finiteDimensional
  have heq : cycleCubeSection G a =
      Set.image (WithLp.toLp 2) B ∩ (euclideanCycleSpan G : Set (EuclideanSpace ℝ E)) := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨WithLp.ofLp x, ?_, ?_⟩, hx.1⟩
      · exact hx.2
      · rfl
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨hx, hy⟩
  rw [heq]
  exact hI.inter_right hC

end DelaunayCubeCompactness

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section DelaunayCubeFiniteness

variable {V E : Type*} [Fintype E]

/-- A compact integral cube section contains finitely many cycle lattice points. -/
theorem cycleCubeSection_latticePoints_finite (G : Network V E) (a : E → ℤ) :
    (cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))).Finite := by
  let : DiscreteTopology (euclideanCycleLattice G) :=
    euclideanLattice_discrete G.intCycleLattice
  exact lattice_finite_inter_bounded (euclideanCycleLattice G)
    (isCompact_cycleCubeSection G a).isBounded

variable [Fintype V] [DecidableEq E]

/-- An integral cube section has finitely many extreme points. -/
theorem cycleCubeSection_extremePoints_finite (G : Network V E) (a : E → ℤ) :
    ((cycleCubeSection G a).extremePoints ℝ).Finite := by
  apply (cycleCubeSection_latticePoints_finite G a).subset
  intro x hx
  exact ⟨hx.1, cycleCubeSection_extreme_mem_lattice G a x hx⟩

end DelaunayCubeFiniteness

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie

section DelaunayCubeConvexHull

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every integral cube section is the convex hull of its cycle lattice points. -/
theorem cycleCubeSection_eq_convexHull_latticePoints (G : Network V E) (a : E → ℤ) :
    cycleCubeSection G a = convexHull ℝ
      (cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))) := by
  have hc := isCompact_cycleCubeSection G a
  have hv := convex_cycleCubeSection G a
  have hf := cycleCubeSection_extremePoints_finite G a
  have hk := closure_convexHull_extremePoints hc hv
  have hcompact : IsCompact (convexHull ℝ ((cycleCubeSection G a).extremePoints ℝ)) :=
    hf.isCompact_convexHull ℝ
  rw [hcompact.isClosed.closure_eq] at hk
  apply Set.Subset.antisymm
  · calc
      cycleCubeSection G a = convexHull ℝ ((cycleCubeSection G a).extremePoints ℝ) := hk.symm
      _ ⊆ convexHull ℝ (cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))) := by
        apply convexHull_mono
        intro x hx
        exact ⟨hx.1, cycleCubeSection_extreme_mem_lattice G a x hx⟩
  · exact convexHull_min (fun _ hx => hx.1) hv

end DelaunayCubeConvexHull

end Theorie.Reseaux
namespace Theorie.Reseaux

open Theorie
open scoped BigOperators

section DelaunayCycleMinimum

variable {V E : Type*} [Fintype E]

/-- Every cycle lattice point satisfies the universal cube-center distance bound. -/
theorem cycleLattice_cubeCenter_norm_sq_ge (G : Network V E) (a : E → ℤ)
    (x : EuclideanSpace ℝ E) (hx : x ∈ euclideanCycleLattice G) :
    (∑ _e : E, (1 / 4 : ℝ)) ≤ ‖x - integralCubeCenter a‖ ^ 2 := by
  obtain ⟨u, _, rfl⟩ := (mem_euclideanLattice_iff G.intCycleLattice x).mp hx
  exact integralCubeCenter_norm_sq_ge a u

/-- A cycle lattice point attains the cube-center bound exactly when it lies in the cube section. -/
theorem cycleLattice_cubeCenter_norm_sq_eq_iff (G : Network V E) (a : E → ℤ)
    (x : EuclideanSpace ℝ E) (hx : x ∈ euclideanCycleLattice G) :
    ‖x - integralCubeCenter a‖ ^ 2 = (∑ _e : E, (1 / 4 : ℝ)) ↔
      x ∈ cycleCubeSection G a := by
  have hspan : x ∈ euclideanCycleSpan G := Submodule.subset_span hx
  obtain ⟨u, _, rfl⟩ := (mem_euclideanLattice_iff G.intCycleLattice x).mp hx
  rw [integralCubeCenter_norm_sq_eq_iff]
  constructor
  · intro h
    refine ⟨hspan, ?_⟩
    intro e
    change (a e : ℝ) ≤ (u e : ℝ) ∧ (u e : ℝ) ≤ (a e : ℝ) + 1
    rcases h e with he | he <;> rw [he] <;> push_cast <;> constructor <;> linarith
  · intro h e
    have he := h.2 e
    change (a e : ℝ) ≤ (u e : ℝ) ∧ (u e : ℝ) ≤ (a e : ℝ) + 1 at he
    have hl : a e ≤ u e := by exact_mod_cast he.1
    have hu : u e ≤ a e + 1 := by exact_mod_cast he.2
    omega

end DelaunayCycleMinimum

end Theorie.Reseaux

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators

section DelaunayCubeIdentification

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A nonempty cube section contains a cycle lattice point. -/
theorem cycleCubeSection_exists_latticePoint (G : Network V E) (a : E → ℤ)
    (hne : (cycleCubeSection G a).Nonempty) :
    (cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))).Nonempty := by
  by_contra hn
  have he := Set.not_nonempty_iff_eq_empty.mp hn
  have hc := cycleCubeSection_eq_convexHull_latticePoints G a
  rw [he, convexHull_empty] at hc
  rw [hc] at hne
  exact Set.not_nonempty_empty hne

/-- The nearest cycle lattice points to the cube center are exactly the lattice points of the
section. -/
theorem cycleCubeSection_nearestPoints_eq (G : Network V E) (a : E → ℤ)
    (hne : (cycleCubeSection G a).Nonempty) :
    delaunayNearestPoints (euclideanCycleLattice G) (integralCubeCenter a) =
      cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) := by
  obtain ⟨y, hyP, hyL⟩ := cycleCubeSection_exists_latticePoint G a hne
  have hy := (cycleLattice_cubeCenter_norm_sq_eq_iff G a y hyL).mpr hyP
  ext x
  constructor
  · intro hx
    have hxy := hx.2 y hyL
    rw [norm_sub_rev (integralCubeCenter a) x, norm_sub_rev (integralCubeCenter a) y] at hxy
    have hl := cycleLattice_cubeCenter_norm_sq_ge G a x hx.1
    have he : ‖x - integralCubeCenter a‖ ^ 2 = (∑ _e : E, (1 / 4 : ℝ)) := by
      nlinarith [norm_nonneg (x - integralCubeCenter a), norm_nonneg (y - integralCubeCenter a)]
    exact ⟨(cycleLattice_cubeCenter_norm_sq_eq_iff G a x hx.1).mp he, hx.1⟩
  · rintro ⟨hxP, hxL⟩
    refine ⟨hxL, ?_⟩
    intro w hw
    have he := (cycleLattice_cubeCenter_norm_sq_eq_iff G a x hxL).mpr hxP
    have hl := cycleLattice_cubeCenter_norm_sq_ge G a w hw
    rw [norm_sub_rev (integralCubeCenter a) x, norm_sub_rev (integralCubeCenter a) w]
    nlinarith [norm_nonneg (x - integralCubeCenter a), norm_nonneg (w - integralCubeCenter a)]

/-- Every nonempty integral cube section is an ambient Delaunay cell. -/
theorem cycleCubeSection_eq_delaunayCell (G : Network V E) (a : E → ℤ)
    (hne : (cycleCubeSection G a).Nonempty) :
    cycleCubeSection G a = delaunayCell (euclideanCycleLattice G) (integralCubeCenter a) := by
  unfold delaunayCell
  rw [cycleCubeSection_nearestPoints_eq G a hne]
  exact cycleCubeSection_eq_convexHull_latticePoints G a

end DelaunayCubeIdentification

end Theorie.Reseaux
namespace Theorie.Reseaux

open Theorie

section DelaunayIntrinsicCubeIdentification

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every nonempty integral cube section is the ambient image of an intrinsic Delaunay cell. -/
theorem cycleCubeSection_eq_intrinsic_delaunayCell_image (G : Network V E)
    (a : E → ℤ) (hne : (cycleCubeSection G a).Nonempty) :
    ∃ c : euclideanSpan G.intCycleLattice,
      cycleCubeSection G a =
        Set.image (fun v : euclideanSpan G.intCycleLattice => (v : EuclideanSpace ℝ E))
          (delaunayCell (intrinsicLattice G.intCycleLattice) c) := by
  let S := euclideanSpan G.intCycleLattice
  let c : S := S.orthogonalProjectionOnto (integralCubeCenter a)
  refine ⟨c, ?_⟩
  rw [intrinsic_delaunayCell_image]
  calc
    cycleCubeSection G a = delaunayCell (euclideanCycleLattice G) (integralCubeCenter a) :=
      cycleCubeSection_eq_delaunayCell G a hne
    _ = delaunayCell (euclideanCycleLattice G) (S.starProjection (integralCubeCenter a)) :=
      delaunayCell_projection_eq (euclideanCycleLattice G) S
        (fun _ hv => Submodule.subset_span hv) (integralCubeCenter a)
    _ = delaunayCell (euclideanLattice G.intCycleLattice) (c : EuclideanSpace ℝ E) := by
      rfl

end DelaunayIntrinsicCubeIdentification

end Theorie.Reseaux
namespace Theorie.Reseaux

section DelaunayCircuitSelection

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every nonzero coordinate of an integral cycle is met by a conformal signed circuit. -/
theorem cycle_exists_conformal_circuit_at_coordinate (G : Network V E)
    (d : E → ℤ) (hd : d ∈ G.intCycleLattice)
    (e : E) (he : d e ≠ 0) :
    ∃ s : E → ℤ, IsSignedCircuit G s ∧ Conformal s d ∧ s e ≠ 0 := by
  classical
  obtain ⟨ys, hsum, hy⟩ := D5_conformal_circuit_decomposition G d hd
  have hex : ∃ s ∈ ys, s e ≠ 0 := by
    by_contra hn
    have hz : ∀ y ∈ ys, y e = 0 := by
      intro y hym
      by_contra hne
      exact hn ⟨y, hym, hne⟩
    have hzero := delaunay_list_sum_apply_eq_zero ys e hz
    rw [hsum] at hzero
    exact he hzero
  obtain ⟨s, hs, hse⟩ := hex
  exact ⟨s, (hy s hs).2.1, (hy s hs).2.2, hse⟩

end DelaunayCircuitSelection

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayCycleCoordinateGap

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Two nearest integral cycle vectors differ by at most one in every coordinate. -/
theorem cycleNearestPoints_integral_coordinate_gap_le_one (G : Network V E)
    (c : EuclideanSpace ℝ E) (u v : E → ℤ)
    (hu : integralEmbedding u ∈ delaunayNearestPoints (euclideanCycleLattice G) c)
    (hv : integralEmbedding v ∈ delaunayNearestPoints (euclideanCycleLattice G) c)
    (e : E) : |v e - u e| ≤ 1 := by
  have huL : u ∈ G.intCycleLattice :=
    (intCycleLattice_iff_realCycle G u).mpr ((integralEmbedding_mem_cycleLattice_iff G u).mp hu.1)
  have hvL : v ∈ G.intCycleLattice :=
    (intCycleLattice_iff_realCycle G v).mpr ((integralEmbedding_mem_cycleLattice_iff G v).mp hv.1)
  let d : E → ℤ := v - u
  have hdL : d ∈ G.intCycleLattice := G.intCycleLattice.sub_mem hvL huL
  by_contra hn
  have hd : 1 < |d e| := lt_of_not_ge hn
  have hne : d e ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hd
    omega
  obtain ⟨s, hs, hc, hse⟩ := cycle_exists_conformal_circuit_at_coordinate G d hdL e hne
  have hsL : integralEmbedding s ∈ euclideanCycleLattice G :=
    (integralEmbedding_mem_cycleLattice_iff G s).mpr ((intCycleLattice_iff_realCycle G s).mp hs.1)
  have hlt := delaunay_conformal_embedding_inner_lt d s hs.2.1 hc e hse hd
  have hle := delaunayNearestPoints_exchange_inner_le (euclideanCycleLattice G) c
    (integralEmbedding u) (integralEmbedding v) (integralEmbedding s) hu hv hsL
  have hemb : integralEmbedding d = integralEmbedding v - integralEmbedding u := by
    ext f
    simp [d, integralEmbedding_apply]
  rw [hemb] at hlt
  exact (not_lt_of_ge hle) hlt

end DelaunayCycleCoordinateGap

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayEuclideanCoordinateGap

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Any two nearest points of the Euclidean cycle lattice differ by at most one in each
coordinate. -/
theorem cycleNearestPoints_coordinate_gap_le_one (G : Network V E)
    (c x y : EuclideanSpace ℝ E)
    (hx : x ∈ delaunayNearestPoints (euclideanCycleLattice G) c)
    (hy : y ∈ delaunayNearestPoints (euclideanCycleLattice G) c)
    (e : E) : |y e - x e| ≤ 1 := by
  obtain ⟨u, _, rfl⟩ := (mem_euclideanLattice_iff G.intCycleLattice x).mp hx.1
  obtain ⟨v, _, rfl⟩ := (mem_euclideanLattice_iff G.intCycleLattice y).mp hy.1
  have h := cycleNearestPoints_integral_coordinate_gap_le_one G c u v hx hy e
  simp only [integralEmbedding_apply]
  exact_mod_cast h

end DelaunayEuclideanCoordinateGap

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayContainingCube

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- All nearest points of the Euclidean cycle lattice lie in a common integral cube section. -/
theorem cycleNearestPoints_exists_cubeSection (G : Network V E)
    (c : EuclideanSpace ℝ E) :
    ∃ a : E → ℤ, delaunayNearestPoints (euclideanCycleLattice G) c ⊆ cycleCubeSection G a := by
  classical
  let L := euclideanCycleLattice G
  let N := delaunayNearestPoints L c
  let : DiscreteTopology L := euclideanLattice_discrete G.intCycleLattice
  have hf : N.Finite := delaunayNearestPoints_finite L c
  have hn : N.Nonempty := delaunayNearestPoints_nonempty L c
  have hmin : ∀ e : E, ∃ n : ℤ, ∀ x ∈ N,
      (n : ℝ) ≤ x e ∧ x e ≤ (n : ℝ) + 1 := by
    intro e
    obtain ⟨p, hp, hpe⟩ := Set.exists_min_image N (fun x => x e) hf hn
    obtain ⟨u, _, hu⟩ := (mem_euclideanLattice_iff G.intCycleLattice p).mp hp.1
    have hcoord : p e = (u e : ℝ) := by
      rw [← hu, integralEmbedding_apply]
    refine ⟨u e, ?_⟩
    intro x hx
    have hlo := hpe x hx
    have hgap := cycleNearestPoints_coordinate_gap_le_one G c p x hp hx e
    have hup := (abs_le.mp hgap).2
    rw [hcoord] at hlo hup
    exact ⟨hlo, by linarith⟩
  choose a ha using hmin
  refine ⟨a, ?_⟩
  intro x hx
  exact ⟨Submodule.subset_span hx.1, fun e => ha e x hx⟩

end DelaunayContainingCube

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayCellContainingCube

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every Delaunay cell of the Euclidean cycle lattice is contained in an integral cube section. -/
theorem cycleDelaunayCell_exists_cubeSection (G : Network V E)
    (c : EuclideanSpace ℝ E) :
    ∃ a : E → ℤ, delaunayCell (euclideanCycleLattice G) c ⊆ cycleCubeSection G a := by
  obtain ⟨a, ha⟩ := cycleNearestPoints_exists_cubeSection G c
  refine ⟨a, ?_⟩
  unfold delaunayCell
  exact convexHull_min ha (convex_cycleCubeSection G a)

end DelaunayCellContainingCube

end Theorie.Reseaux
namespace Theorie.Reseaux

section DelaunayCubeLinearComparison

variable {V E : Type*} [Fintype E]

/-- On the lattice points of a cube section, distance comparison is equivalent to linear
functional comparison. -/
theorem cycleCubeSection_latticePoints_norm_le_iff_inner_le (G : Network V E)
    (a : E → ℤ) (c x y : EuclideanSpace ℝ E)
    (hx : x ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)))
    (hy : y ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))) :
    ‖c - x‖ ≤ ‖c - y‖ ↔
      inner ℝ (integralCubeCenter a - c) x ≤
        inner ℝ (integralCubeCenter a - c) y := by
  have hxq := (cycleLattice_cubeCenter_norm_sq_eq_iff G a x hx.2).mpr hx.1
  have hyq := (cycleLattice_cubeCenter_norm_sq_eq_iff G a y hy.2).mpr hy.1
  apply delaunay_equidistant_norm_le_iff_inner_le
  rw [norm_sub_rev (integralCubeCenter a) x, norm_sub_rev (integralCubeCenter a) y]
  exact hxq.trans hyq.symm

end DelaunayCubeLinearComparison

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayCubeLinearMinimizers

variable {V E : Type*} [Fintype E]

/-- If all nearest lattice points lie in a cube section, they are exactly its lattice points
minimizing the associated linear functional. -/
theorem cycleNearestPoints_eq_cubeLinearMinimizers (G : Network V E)
    (a : E → ℤ) (c : EuclideanSpace ℝ E)
    (ha : delaunayNearestPoints (euclideanCycleLattice G) c ⊆ cycleCubeSection G a) :
    delaunayNearestPoints (euclideanCycleLattice G) c =
      {x | x ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) ∧
        ∀ y ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)),
          inner ℝ (integralCubeCenter a - c) x ≤ inner ℝ (integralCubeCenter a - c) y} := by
  let : DiscreteTopology (euclideanCycleLattice G) := euclideanLattice_discrete G.intCycleLattice
  ext x
  constructor
  · intro hx
    have hxC : x ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) :=
      ⟨ha hx, hx.1⟩
    refine ⟨hxC, ?_⟩
    intro y hy
    exact (cycleCubeSection_latticePoints_norm_le_iff_inner_le G a c x y hxC hy).mp (hx.2 y hy.2)
  · intro hx
    obtain ⟨p, hp⟩ := delaunayNearestPoints_nonempty (euclideanCycleLattice G) c
    have hpC : p ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) :=
      ⟨ha hp, hp.1⟩
    have hxp := (cycleCubeSection_latticePoints_norm_le_iff_inner_le G a c x p hx.1 hpC).mpr (hx.2 p hpC)
    refine ⟨hx.1.2, ?_⟩
    intro y hy
    exact hxp.trans (hp.2 y hy)

end DelaunayCubeLinearMinimizers

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayExposedFaces

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A Delaunay cell is an exposed face of any integral cube section containing its nearest
points. -/
theorem cycleDelaunayCell_isExposed_of_subset (G : Network V E)
    (a : E → ℤ) (c : EuclideanSpace ℝ E)
    (ha : delaunayNearestPoints (euclideanCycleLattice G) c ⊆ cycleCubeSection G a) :
    IsExposed ℝ (cycleCubeSection G a) (delaunayCell (euclideanCycleLattice G) c) := by
  let P := cycleCubeSection G a
  let N := delaunayNearestPoints (euclideanCycleLattice G) c
  let l := innerSL ℝ (c - integralCubeCenter a)
  let F := l.toExposed P
  have hF : IsExposed ℝ P F := ContinuousLinearMap.toExposed.isExposed
  have hP : Convex ℝ P := convex_cycleCubeSection G a
  have hFc : Convex ℝ F := hF.convex hP
  have hFk : IsCompact F := hF.isCompact (isCompact_cycleCubeSection G a)
  have hlin := cycleNearestPoints_eq_cubeLinearMinimizers G a c ha
  have hsign (x : EuclideanSpace ℝ E) :
      l x = -inner ℝ (integralCubeCenter a - c) x := by
    change inner ℝ (c - integralCubeCenter a) x = _
    rw [inner_sub_left, inner_sub_left]
    ring
  have hNF : N ⊆ F := by
    intro x hx
    change x ∈ delaunayNearestPoints (euclideanCycleLattice G) c at hx
    have hxlin := hlin ▸ hx
    refine ⟨ha hx, ?_⟩
    intro y hy
    have hhalf : Convex ℝ {z : EuclideanSpace ℝ E | l z ≤ l x} :=
      convex_halfSpace_le l.toLinearMap.isLinear (l x)
    have hsub : P ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) ⊆
        {z : EuclideanSpace ℝ E | l z ≤ l x} := by
      intro z hz
      have hh := hxlin.2 z hz
      change l z ≤ l x
      rw [hsign, hsign]
      linarith
    have hHull := convexHull_min hsub hhalf
    have hyHull : y ∈ convexHull ℝ (P ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))) := by
      rw [← cycleCubeSection_eq_convexHull_latticePoints G a]
      exact hy
    exact hHull hyHull
  have hExt : F.extremePoints ℝ ⊆ N := by
    intro x hx
    have hxP := hF.isExtreme.extremePoints_subset_extremePoints hx
    have hxL := cycleCubeSection_extreme_mem_lattice G a x hxP
    change x ∈ delaunayNearestPoints (euclideanCycleLattice G) c
    rw [hlin]
    refine ⟨⟨hxP.1, hxL⟩, ?_⟩
    intro y hy
    have hh := hx.1.2 y hy.1
    rw [hsign, hsign] at hh
    linarith
  have hfinite : (F.extremePoints ℝ).Finite :=
    (cycleCubeSection_extremePoints_finite G a).subset hF.isExtreme.extremePoints_subset_extremePoints
  have hHullF : convexHull ℝ (F.extremePoints ℝ) = F := by
    calc
      convexHull ℝ (F.extremePoints ℝ) = closure (convexHull ℝ (F.extremePoints ℝ)) :=
        (hfinite.isClosed_convexHull ℝ).closure_eq.symm
      _ = F := closure_convexHull_extremePoints hFk hFc
  have heq : delaunayCell (euclideanCycleLattice G) c = F := by
    change convexHull ℝ N = F
    apply Set.Subset.antisymm (convexHull_min hNF hFc)
    rw [← hHullF]
    exact convexHull_mono hExt
  rw [heq]
  exact hF

/-- Every Delaunay cell of the Euclidean cycle lattice is an exposed face of an integral cube
section. -/
theorem cycleDelaunayCell_exists_exposed_cubeSection (G : Network V E)
    (c : EuclideanSpace ℝ E) :
    ∃ a : E → ℤ, IsExposed ℝ (cycleCubeSection G a)
      (delaunayCell (euclideanCycleLattice G) c) := by
  obtain ⟨a, ha⟩ := cycleNearestPoints_exists_cubeSection G c
  exact ⟨a, cycleDelaunayCell_isExposed_of_subset G a c ha⟩

end DelaunayExposedFaces

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayCoordinateFaces

variable {V E : Type*} [Fintype E]

/-- The lower coordinate constraint of a cube section defines an exposed face. -/
theorem cycleCubeSection_lowerFace_isExposed (G : Network V E)
    (a : E → ℤ) (e : E) :
    IsExposed ℝ (cycleCubeSection G a)
      {x ∈ cycleCubeSection G a | x e = (a e : ℝ)} := by
  rintro ⟨p, hp⟩
  refine ⟨-(PiLp.proj 2 (fun _ : E => ℝ) e), ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro y hy
    change -(y e) ≤ -(x e)
    rw [hx.2]
    exact neg_le_neg (hy.2 e).1
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hh := hx.2 p hp.1
    change -(p e) ≤ -(x e) at hh
    rw [hp.2] at hh
    exact le_antisymm (by linarith) (hx.1.2 e).1

/-- The upper coordinate constraint of a cube section defines an exposed face. -/
theorem cycleCubeSection_upperFace_isExposed (G : Network V E)
    (a : E → ℤ) (e : E) :
    IsExposed ℝ (cycleCubeSection G a)
      {x ∈ cycleCubeSection G a | x e = (a e : ℝ) + 1} := by
  rintro ⟨p, hp⟩
  refine ⟨PiLp.proj 2 (fun _ : E => ℝ) e, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro y hy
    change y e ≤ x e
    rw [hx.2]
    exact (hy.2 e).2
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hh := hx.2 p hp.1
    change p e ≤ x e at hh
    rw [hp.2] at hh
    exact le_antisymm (hx.1.2 e).2 hh

end DelaunayCoordinateFaces

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayActiveCoordinates

variable {V E : Type*} [Fintype E]

/-- Coordinate constraints active at a relative interior point remain active throughout the
subset. -/
theorem cycleCubeSection_active_coordinates_constant (G : Network V E)
    (a : E → ℤ) (F : Set (EuclideanSpace ℝ E))
    (hF : F ⊆ cycleCubeSection G a)
    (p : EuclideanSpace ℝ E) (hp : p ∈ intrinsicInterior ℝ F) :
    ∀ x ∈ F, ∀ e : E,
      (p e = (a e : ℝ) → x e = (a e : ℝ)) ∧
      (p e = (a e : ℝ) + 1 → x e = (a e : ℝ) + 1) := by
  have hpP := hF (intrinsicInterior_subset hp)
  intro x hx e
  constructor
  · intro he
    have hs := subset_of_intrinsicInterior_mem_extreme
      (cycleCubeSection_lowerFace_isExposed G a e).isExtreme
      hF hp ⟨hpP, he⟩
    exact (hs hx).2
  · intro he
    have hs := subset_of_intrinsicInterior_mem_extreme
      (cycleCubeSection_upperFace_isExposed G a e).isExtreme
      hF hp ⟨hpP, he⟩
    exact (hs hx).2

end DelaunayActiveCoordinates

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayActiveFaceCharacterization

variable {V E : Type*} [Fintype E]

/-- An extreme face of a cube section is determined by the coordinate constraints active at a
relative interior point. -/
theorem cycleCubeSection_extreme_eq_active_coordinates (G : Network V E)
    (a : E → ℤ) (F : Set (EuclideanSpace ℝ E))
    (hF : IsExtreme ℝ (cycleCubeSection G a) F)
    (p : EuclideanSpace ℝ E) (hp : p ∈ intrinsicInterior ℝ F) :
    F = {x ∈ cycleCubeSection G a | ∀ e : E,
      (p e = (a e : ℝ) → x e = (a e : ℝ)) ∧
      (p e = (a e : ℝ) + 1 → x e = (a e : ℝ) + 1)} := by
  have hpF : p ∈ F := intrinsicInterior_subset hp
  have hpP := hF.subset hpF
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨hF.subset hx,
      cycleCubeSection_active_coordinates_constant G a F hF.subset p hp x hx⟩
  · intro x hx
    let d := p - x
    have hd : d ∈ euclideanCycleSpan G := Submodule.sub_mem _ hpP.1 hx.1.1
    have hf : ∀ e : E, d e ≠ 0 →
        (a e : ℝ) < p e ∧ p e < (a e : ℝ) + 1 := by
      intro e he
      constructor
      · refine lt_of_le_of_ne (hpP.2 e).1 ?_
        intro hz
        have hxe := (hx.2 e).1 hz.symm
        apply he
        change p e - x e = 0
        rw [← hz, hxe, sub_self]
      · refine lt_of_le_of_ne (hpP.2 e).2 ?_
        intro hz
        have hxe := (hx.2 e).2 hz
        apply he
        change p e - x e = 0
        rw [hz, hxe, sub_self]
    obtain ⟨r, hr, hz, _⟩ :=
      cycleCubeSection_exists_perturbation_of_strict G a p d hpP hd hf
    have hseg : p ∈ openSegment ℝ x (p + r • d) := by
      refine ⟨r / (1 + r), 1 / (1 + r), ?_, ?_, ?_, ?_⟩
      · positivity
      · positivity
      · field_simp; ring
      · have hden : 1 + r ≠ 0 := by positivity
        have ha : r / (1 + r) + 1 / (1 + r) = 1 := by field_simp; ring
        have hb : (1 / (1 + r)) * r = r / (1 + r) := by ring
        change (r / (1 + r)) • x + (1 / (1 + r)) • (p + r • (p - x)) = p
        rw [smul_add, smul_smul, hb, smul_sub]
        calc
          _ = (r / (1 + r)) • p + (1 / (1 + r)) • p := by abel
          _ = (r / (1 + r) + 1 / (1 + r)) • p := (add_smul _ _ _).symm
          _ = p := by rw [ha, one_smul]
    exact hF.left_mem_of_mem_openSegment hx.1 hz hpF hseg

end DelaunayActiveFaceCharacterization

end Theorie.Reseaux
namespace Theorie.Reseaux

section DelaunayCycleFaceMinimum

variable {V E : Type*} [Fintype E]

/-- The subset of a cycle cube section determined by the coordinate constraints active at a
point. -/
def cycleCubeActiveFace (G : Network V E) (a : E → ℤ)
    (p : EuclideanSpace ℝ E) : Set (EuclideanSpace ℝ E) :=
  {x ∈ cycleCubeSection G a | ∀ e : E,
    (p e = (a e : ℝ) → x e = (a e : ℝ)) ∧
    (p e = (a e : ℝ) + 1 → x e = (a e : ℝ) + 1)}

/-- Every cycle lattice point satisfies the adapted face distance bound. -/
theorem cycleLattice_faceCenter_norm_sq_ge (G : Network V E) (a : E → ℤ)
    (p x : EuclideanSpace ℝ E) (hx : x ∈ euclideanCycleLattice G) :
    integralFaceMinimum a p ≤ ‖x - integralFaceCenter a p‖ ^ 2 := by
  obtain ⟨u, _, rfl⟩ := (mem_euclideanLattice_iff G.intCycleLattice x).mp hx
  exact integralFaceCenter_norm_sq_ge a u p

/-- A cycle lattice point attains the adapted distance bound exactly when it satisfies all
active coordinate constraints. -/
theorem cycleLattice_faceCenter_norm_sq_eq_iff (G : Network V E) (a : E → ℤ)
    (p x : EuclideanSpace ℝ E) (hx : x ∈ euclideanCycleLattice G) :
    ‖x - integralFaceCenter a p‖ ^ 2 = integralFaceMinimum a p ↔
      x ∈ cycleCubeActiveFace G a p := by
  have hspan : x ∈ euclideanCycleSpan G := Submodule.subset_span hx
  obtain ⟨u, _, rfl⟩ := (mem_euclideanLattice_iff G.intCycleLattice x).mp hx
  rw [integralFaceCenter_norm_sq_eq_iff]
  constructor
  · intro h
    refine ⟨⟨hspan, ?_⟩, ?_⟩
    · intro e
      exact ⟨(h e).1, (h e).2.1⟩
    · intro e
      exact (h e).2.2
  · intro h e
    exact ⟨(h.1.2 e).1, (h.1.2 e).2, (h.2 e).1, (h.2 e).2⟩

end DelaunayCycleFaceMinimum

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayExposedFaceIntegralHull

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every exposed face of an integral cycle cube section is the convex hull of its cycle lattice
points. -/
theorem cycleCubeSection_exposed_eq_convexHull_latticePoints (G : Network V E)
    (a : E → ℤ) (F : Set (EuclideanSpace ℝ E))
    (hF : IsExposed ℝ (cycleCubeSection G a) F) :
    F = convexHull ℝ (F ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))) := by
  have hc : Convex ℝ F := hF.convex (convex_cycleCubeSection G a)
  have hk : IsCompact F := hF.isCompact (isCompact_cycleCubeSection G a)
  have hext : F.extremePoints ℝ ⊆ (cycleCubeSection G a).extremePoints ℝ :=
    hF.isExtreme.extremePoints_subset_extremePoints
  have hfinite : (F.extremePoints ℝ).Finite :=
    (cycleCubeSection_extremePoints_finite G a).subset hext
  have hHull : convexHull ℝ (F.extremePoints ℝ) = F := by
    calc
      convexHull ℝ (F.extremePoints ℝ) = closure (convexHull ℝ (F.extremePoints ℝ)) :=
        (hfinite.isClosed_convexHull ℝ).closure_eq.symm
      _ = F := closure_convexHull_extremePoints hk hc
  have hs : F.extremePoints ℝ ⊆ F ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) := by
    intro x hx
    exact ⟨hx.1, cycleCubeSection_extreme_mem_lattice G a x (hext hx)⟩
  apply Set.Subset.antisymm
  · calc
      F = convexHull ℝ (F.extremePoints ℝ) := hHull.symm
      _ ⊆ convexHull ℝ (F ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))) :=
        convexHull_mono hs
  · exact convexHull_min (fun _ hx => hx.1) hc

/-- Every nonempty exposed face of an integral cycle cube section contains a cycle lattice point. -/
theorem cycleCubeSection_exposed_exists_latticePoint (G : Network V E)
    (a : E → ℤ) (F : Set (EuclideanSpace ℝ E))
    (hF : IsExposed ℝ (cycleCubeSection G a) F) (hne : F.Nonempty) :
    (F ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))).Nonempty := by
  by_contra hn
  have hempty : F ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hn
  have heq := cycleCubeSection_exposed_eq_convexHull_latticePoints G a F hF
  rw [hempty, convexHull_empty] at heq
  exact hne.ne_empty heq

end DelaunayExposedFaceIntegralHull

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayExposedFaceIdentification

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every nonempty exposed face of an integral cycle cube section is an ambient Delaunay cell. -/
theorem cycleCubeSection_exposed_eq_delaunayCell (G : Network V E)
    (a : E → ℤ) (F : Set (EuclideanSpace ℝ E))
    (hF : IsExposed ℝ (cycleCubeSection G a) F) (hne : F.Nonempty) :
    ∃ c : EuclideanSpace ℝ E, F = delaunayCell (euclideanCycleLattice G) c := by
  have hc := hF.convex (convex_cycleCubeSection G a)
  obtain ⟨p, hp⟩ := (intrinsicInterior_nonempty hc).mpr hne
  have hactive : F = cycleCubeActiveFace G a p :=
    cycleCubeSection_extreme_eq_active_coordinates G a F hF.isExtreme p hp
  obtain ⟨y, hyF, hyL⟩ := cycleCubeSection_exposed_exists_latticePoint G a F hF hne
  let c := integralFaceCenter a p
  have hy : ‖y - c‖ ^ 2 = integralFaceMinimum a p :=
    (cycleLattice_faceCenter_norm_sq_eq_iff G a p y hyL).mpr (hactive ▸ hyF)
  have hN : delaunayNearestPoints (euclideanCycleLattice G) c =
      F ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) := by
    ext x
    constructor
    · intro hx
      have hxy := hx.2 y hyL
      rw [norm_sub_rev c x, norm_sub_rev c y] at hxy
      have hsq := (sq_le_sq₀ (norm_nonneg (x - c)) (norm_nonneg (y - c))).mpr hxy
      have hl := cycleLattice_faceCenter_norm_sq_ge G a p x hx.1
      change integralFaceMinimum a p ≤ ‖x - c‖ ^ 2 at hl
      have he : ‖x - c‖ ^ 2 = integralFaceMinimum a p := by linarith only [hsq, hl, hy]
      refine ⟨?_, hx.1⟩
      rw [hactive]
      exact (cycleLattice_faceCenter_norm_sq_eq_iff G a p x hx.1).mp he
    · rintro ⟨hxF, hxL⟩
      refine ⟨hxL, ?_⟩
      intro w hw
      have he : ‖x - c‖ ^ 2 = integralFaceMinimum a p :=
        (cycleLattice_faceCenter_norm_sq_eq_iff G a p x hxL).mpr (hactive ▸ hxF)
      have hl := cycleLattice_faceCenter_norm_sq_ge G a p w hw
      change integralFaceMinimum a p ≤ ‖w - c‖ ^ 2 at hl
      rw [norm_sub_rev c x, norm_sub_rev c w]
      apply (sq_le_sq₀ (norm_nonneg (x - c)) (norm_nonneg (w - c))).mp
      linarith only [he, hl]
  refine ⟨c, ?_⟩
  unfold delaunayCell
  rw [hN]
  exact cycleCubeSection_exposed_eq_convexHull_latticePoints G a F hF

end DelaunayExposedFaceIdentification

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayIntrinsicCharacterization

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The intrinsic Delaunay cells of the cycle lattice are exactly the nonempty exposed faces of
integral cube sections, viewed in the ambient Euclidean space. -/
theorem cycleIntrinsicDelaunayCell_iff_exposed_cubeSection (G : Network V E)
    (F : Set (EuclideanSpace ℝ E)) :
    (∃ c : euclideanSpan G.intCycleLattice,
      F = Set.image (fun v : euclideanSpan G.intCycleLattice => (v : EuclideanSpace ℝ E))
        (delaunayCell (intrinsicLattice G.intCycleLattice) c)) ↔
    F.Nonempty ∧ ∃ a : E → ℤ, IsExposed ℝ (cycleCubeSection G a) F := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [intrinsic_delaunayCell_image]
    let : DiscreteTopology (euclideanCycleLattice G) :=
      euclideanLattice_discrete G.intCycleLattice
    exact ⟨delaunayCell_nonempty (euclideanCycleLattice G) (c : EuclideanSpace ℝ E),
      cycleDelaunayCell_exists_exposed_cubeSection G (c : EuclideanSpace ℝ E)⟩
  · rintro ⟨hne, a, hF⟩
    obtain ⟨c, hc⟩ := cycleCubeSection_exposed_eq_delaunayCell G a F hF hne
    let S := euclideanSpan G.intCycleLattice
    let p : S := S.orthogonalProjectionOnto c
    refine ⟨p, ?_⟩
    rw [intrinsic_delaunayCell_image, hc]
    change delaunayCell (euclideanCycleLattice G) c =
      delaunayCell (euclideanCycleLattice G) (S.starProjection c)
    exact delaunayCell_projection_eq (euclideanCycleLattice G) S
      (fun v hv => Submodule.subset_span hv) c

end DelaunayIntrinsicCharacterization

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayGeneratingHyperplanes

variable {V E : Type*} [Fintype E]

/-- The edge coordinate linear form restricted to the intrinsic real cycle space. -/
def cycleIntrinsicCoordinate (G : Network V E) (e : E) :
    euclideanSpan G.intCycleLattice →ₗ[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : E => ℝ) e).toLinearMap.comp
    (euclideanSpan G.intCycleLattice).subtype

/-- The intrinsic integer level set of an edge coordinate. -/
def cycleIntrinsicCoordinateHyperplane (G : Network V E) (e : E) (k : ℤ) :
    Set (euclideanSpan G.intCycleLattice) :=
  {x | cycleIntrinsicCoordinate G e x = (k : ℝ)}

/-- The generating hyperplanes of the cycle arrangement, excluding zero coordinate forms and
identifying coincident hyperplanes as sets. -/
def cycleIntrinsicGeneratingHyperplanes (G : Network V E) :
    Set (Set (euclideanSpan G.intCycleLattice)) :=
  {H | ∃ e : E, cycleIntrinsicCoordinate G e ≠ 0 ∧
    ∃ k : ℤ, H = cycleIntrinsicCoordinateHyperplane G e k}

/-- Intrinsic coordinate evaluation agrees with ambient edge coordinate evaluation. -/
theorem cycleIntrinsicCoordinate_apply (G : Network V E) (e : E)
    (x : euclideanSpan G.intCycleLattice) :
    cycleIntrinsicCoordinate G e x = (x : EuclideanSpace ℝ E) e := rfl

end DelaunayGeneratingHyperplanes

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayGeneratingHyperplaneDimension

variable {V E : Type*} [Fintype E]

/-- Every nonzero intrinsic coordinate has integer level sets represented by nonempty affine
subspaces of codimension one. -/
theorem cycleIntrinsicCoordinateHyperplane_exists_affineSubspace (G : Network V E)
    (e : E) (k : ℤ) (he : cycleIntrinsicCoordinate G e ≠ 0) :
    ∃ A : AffineSubspace ℝ (euclideanSpan G.intCycleLattice),
      (A : Set (euclideanSpan G.intCycleLattice)) =
        cycleIntrinsicCoordinateHyperplane G e k ∧
      (A : Set (euclideanSpan G.intCycleLattice)).Nonempty ∧
      A.direction = LinearMap.ker (cycleIntrinsicCoordinate G e) ∧
      Module.finrank ℝ A.direction + 1 =
        Module.finrank ℝ (euclideanSpan G.intCycleLattice) := by
  obtain ⟨p, hp⟩ := LinearMap.surjective he (k : ℝ)
  let A := AffineSubspace.mk' p (LinearMap.ker (cycleIntrinsicCoordinate G e))
  have hdir : A.direction = LinearMap.ker (cycleIntrinsicCoordinate G e) :=
    AffineSubspace.direction_mk' _ _
  refine ⟨A, ?_, AffineSubspace.mk'_nonempty _ _, hdir, ?_⟩
  · ext x
    change x ∈ A ↔ cycleIntrinsicCoordinate G e x = (k : ℝ)
    change x ∈ AffineSubspace.mk' p (LinearMap.ker (cycleIntrinsicCoordinate G e)) ↔ _
    rw [AffineSubspace.mem_mk']
    change x - p ∈ LinearMap.ker (cycleIntrinsicCoordinate G e) ↔ _
    rw [LinearMap.mem_ker, map_sub, hp, sub_eq_zero]
  · rw [hdir]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero he

end DelaunayGeneratingHyperplaneDimension

end Theorie.Reseaux
namespace Theorie.Reseaux

section DelaunayActiveNonzeroCoordinate

variable {V E : Type*} [Fintype E]

/-- An extreme face whose active coordinate forms all vanish has full intrinsic affine direction. -/
theorem cycleCubeSection_extreme_direction_eq_top_of_active_zero (G : Network V E)
    (a : E → ℤ) (F : Set (EuclideanSpace ℝ E))
    (hF : IsExtreme ℝ (cycleCubeSection G a) F)
    (p : euclideanSpan G.intCycleLattice)
    (hp : (p : EuclideanSpace ℝ E) ∈ intrinsicInterior ℝ F)
    (hz : ∀ e : E, ((p : EuclideanSpace ℝ E) e = (a e : ℝ) ∨
      (p : EuclideanSpace ℝ E) e = (a e : ℝ) + 1) →
        cycleIntrinsicCoordinate G e = 0) :
    (affineSpan ℝ ((fun x : euclideanSpan G.intCycleLattice =>
      (x : EuclideanSpace ℝ E)) ⁻¹' F)).direction = ⊤ := by
  let S := euclideanSpan G.intCycleLattice
  let B : Set S := (fun x : S => (x : EuclideanSpace ℝ E)) ⁻¹' F
  have hpF : (p : EuclideanSpace ℝ E) ∈ F := intrinsicInterior_subset hp
  have hpP := hF.subset hpF
  have hpB : p ∈ B := hpF
  have hactive := cycleCubeSection_extreme_eq_active_coordinates G a F hF
    (p : EuclideanSpace ℝ E) hp
  change (affineSpan ℝ B).direction = ⊤
  apply top_unique
  intro d _
  have hf : ∀ e : E, (d : EuclideanSpace ℝ E) e ≠ 0 →
      (a e : ℝ) < (p : EuclideanSpace ℝ E) e ∧
      (p : EuclideanSpace ℝ E) e < (a e : ℝ) + 1 := by
    intro e he
    have hn : ¬ ((p : EuclideanSpace ℝ E) e = (a e : ℝ) ∨
        (p : EuclideanSpace ℝ E) e = (a e : ℝ) + 1) := by
      intro ha
      have hzero := hz e ha
      apply he
      rw [← cycleIntrinsicCoordinate_apply G e d, hzero]
      rfl
    exact ⟨lt_of_le_of_ne (hpP.2 e).1 (fun h => hn (Or.inl h.symm)),
      lt_of_le_of_ne (hpP.2 e).2 (fun h => hn (Or.inr h))⟩
  obtain ⟨r, hr, hqP, _⟩ := cycleCubeSection_exists_perturbation_of_strict G a
    (p : EuclideanSpace ℝ E) (d : EuclideanSpace ℝ E) hpP d.property hf
  let q : S := p + r • d
  have hqF : (q : EuclideanSpace ℝ E) ∈ F := by
    rw [hactive]
    refine ⟨hqP, ?_⟩
    intro e
    have hd0 : ((p : EuclideanSpace ℝ E) e = (a e : ℝ) ∨
        (p : EuclideanSpace ℝ E) e = (a e : ℝ) + 1) →
          (d : EuclideanSpace ℝ E) e = 0 := by
      intro ha
      rw [← cycleIntrinsicCoordinate_apply G e d, hz e ha]
      rfl
    constructor
    · intro he
      change (p : EuclideanSpace ℝ E) e + r * (d : EuclideanSpace ℝ E) e = (a e : ℝ)
      rw [hd0 (Or.inl he), mul_zero, add_zero, he]
    · intro he
      change (p : EuclideanSpace ℝ E) e + r * (d : EuclideanSpace ℝ E) e = (a e : ℝ) + 1
      rw [hd0 (Or.inr he), mul_zero, add_zero, he]
  have hqB : q ∈ B := hqF
  have hv := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ B hqB) (subset_affineSpan ℝ B hpB)
  change (p + r • d) - p ∈ (affineSpan ℝ B).direction at hv
  rw [add_sub_cancel_left] at hv
  have hs := Submodule.smul_mem (affineSpan ℝ B).direction r⁻¹ hv
  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul] at hs
  exact hs

end DelaunayActiveNonzeroCoordinate

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayCodimensionOneActiveCoordinate

variable {V E : Type*} [Fintype E]

/-- An extreme face of intrinsic codimension one has a nonzero active coordinate form. -/
theorem cycleCubeSection_extreme_exists_active_nonzero_of_codim_one
    (G : Network V E) (a : E → ℤ) (F : Set (EuclideanSpace ℝ E))
    (hF : IsExtreme ℝ (cycleCubeSection G a) F)
    (p : euclideanSpan G.intCycleLattice)
    (hp : (p : EuclideanSpace ℝ E) ∈ intrinsicInterior ℝ F)
    (hdim : Module.finrank ℝ (affineSpan ℝ
      ((fun x : euclideanSpan G.intCycleLattice =>
        (x : EuclideanSpace ℝ E)) ⁻¹' F)).direction + 1 =
          Module.finrank ℝ (euclideanSpan G.intCycleLattice)) :
    ∃ e : E, cycleIntrinsicCoordinate G e ≠ 0 ∧
      ((p : EuclideanSpace ℝ E) e = (a e : ℝ) ∨
        (p : EuclideanSpace ℝ E) e = (a e : ℝ) + 1) := by
  classical
  by_contra hn
  have hz : ∀ e : E, ((p : EuclideanSpace ℝ E) e = (a e : ℝ) ∨
      (p : EuclideanSpace ℝ E) e = (a e : ℝ) + 1) →
        cycleIntrinsicCoordinate G e = 0 := by
    intro e he
    by_contra hne
    exact hn ⟨e, hne, he⟩
  have ht := cycleCubeSection_extreme_direction_eq_top_of_active_zero G a F hF p hp hz
  rw [ht, finrank_top] at hdim
  omega

end DelaunayCodimensionOneActiveCoordinate

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayCodimensionOneIdentification

variable {V E : Type*} [Fintype E]

/-- The intrinsic affine hull of a codimension-one extreme face is a generating coordinate
hyperplane. -/
theorem cycleCubeSection_extreme_affineSpan_mem_generatingHyperplanes
    (G : Network V E) (a : E → ℤ) (F : Set (EuclideanSpace ℝ E))
    (hF : IsExtreme ℝ (cycleCubeSection G a) F)
    (p : euclideanSpan G.intCycleLattice)
    (hp : (p : EuclideanSpace ℝ E) ∈ intrinsicInterior ℝ F)
    (hdim : Module.finrank ℝ (affineSpan ℝ
      ((fun x : euclideanSpan G.intCycleLattice =>
        (x : EuclideanSpace ℝ E)) ⁻¹' F)).direction + 1 =
          Module.finrank ℝ (euclideanSpan G.intCycleLattice)) :
    ((affineSpan ℝ ((fun x : euclideanSpan G.intCycleLattice =>
      (x : EuclideanSpace ℝ E)) ⁻¹' F)) : Set (euclideanSpan G.intCycleLattice)) ∈
        cycleIntrinsicGeneratingHyperplanes G := by
  let S := euclideanSpan G.intCycleLattice
  let B : Set S := (fun x : S => (x : EuclideanSpace ℝ E)) ⁻¹' F
  obtain ⟨e, he, ha⟩ := cycleCubeSection_extreme_exists_active_nonzero_of_codim_one
    G a F hF p hp hdim
  have hactive := cycleCubeSection_active_coordinates_constant G a F hF.subset
    (p : EuclideanSpace ℝ E) hp
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ x ∈ B,
      cycleIntrinsicCoordinate G e x = (k : ℝ) := by
    rcases ha with hl | hu
    · refine ⟨a e, ?_⟩
      intro x hx
      exact (hactive (x : EuclideanSpace ℝ E) hx e).1 hl
    · refine ⟨a e + 1, ?_⟩
      intro x hx
      rw [Int.cast_add, Int.cast_one]
      exact (hactive (x : EuclideanSpace ℝ E) hx e).2 hu
  obtain ⟨A, hA, _, _, hAdim⟩ :=
    cycleIntrinsicCoordinateHyperplane_exists_affineSubspace G e k he
  have hBA : affineSpan ℝ B ≤ A := by
    apply affineSpan_le.mpr
    intro x hx
    change x ∈ (A : Set S)
    rw [hA]
    exact hk x hx
  have hdir : (affineSpan ℝ B).direction = A.direction := by
    apply Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hBA)
    change Module.finrank ℝ (affineSpan ℝ B).direction + 1 = Module.finrank ℝ S at hdim
    change Module.finrank ℝ A.direction + 1 = Module.finrank ℝ S at hAdim
    change Module.finrank ℝ A.direction ≤ Module.finrank ℝ (affineSpan ℝ B).direction
    exact le_of_eq (Nat.add_right_cancel (hAdim.trans hdim.symm))
  have hpF : (p : EuclideanSpace ℝ E) ∈ F := intrinsicInterior_subset hp
  have hpB : p ∈ B := hpF
  have hspan : affineSpan ℝ B = A := by
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    · exact ⟨p, subset_affineSpan ℝ B hpB⟩
    · exact hBA
  change (affineSpan ℝ B : Set S) ∈ cycleIntrinsicGeneratingHyperplanes G
  exact ⟨e, he, k, by rw [hspan, hA]⟩

end DelaunayCodimensionOneIdentification

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayHyperplaneReconstructionForward

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every intrinsic codimension-one Delaunay hyperplane is a generating coordinate hyperplane. -/
theorem cycleDelaunayHyperplanes_subset_generatingHyperplanes (G : Network V E) :
    delaunayCodimensionOneHyperplanes (intrinsicLattice G.intCycleLattice) ⊆
      cycleIntrinsicGeneratingHyperplanes G := by
  intro A hA
  obtain ⟨c, hc, hAc⟩ := hA
  let S := euclideanSpan G.intCycleLattice
  let B := delaunayCell (intrinsicLattice G.intCycleLattice) c
  let j : S → EuclideanSpace ℝ E := fun x => (x : EuclideanSpace ℝ E)
  let F := Set.image j B
  obtain ⟨hne, a, hF⟩ :=
    (cycleIntrinsicDelaunayCell_iff_exposed_cubeSection G F).mp ⟨c, rfl⟩
  obtain ⟨q, hq⟩ := (intrinsicInterior_nonempty (hF.convex (convex_cycleCubeSection G a))).mpr hne
  have hqF : q ∈ F := intrinsicInterior_subset hq
  obtain ⟨p, _, hpq⟩ := hqF
  have hp : (p : EuclideanSpace ℝ E) ∈ intrinsicInterior ℝ F := by
    change j p ∈ intrinsicInterior ℝ F
    rw [hpq]
    exact hq
  have hpre : j ⁻¹' F = B := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.ext hyx
      simpa only [hxy] using hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hd : Module.finrank ℝ (affineSpan ℝ (j ⁻¹' F)).direction + 1 =
      Module.finrank ℝ S := by
    rw [hpre]
    exact hc
  have hgen := cycleCubeSection_extreme_affineSpan_mem_generatingHyperplanes
    G a F hF.isExtreme p hp hd
  change (affineSpan ℝ (j ⁻¹' F) : Set S) ∈ cycleIntrinsicGeneratingHyperplanes G at hgen
  rw [hpre] at hgen
  rw [hAc]
  exact hgen

end DelaunayHyperplaneReconstructionForward

end Theorie.Reseaux
namespace Theorie.Reseaux

section DelaunayGenericCubePoint

variable {V E : Type*} [Fintype E]

/-- Every generating hyperplane admits a cube point whose active coordinates vanish on its
direction. -/
theorem cycleIntrinsicHyperplane_exists_generic_cubePoint (G : Network V E)
    (e : E) (k : ℤ) (he : cycleIntrinsicCoordinate G e ≠ 0) :
    ∃ (p : euclideanSpan G.intCycleLattice) (a : E → ℤ),
      (p : EuclideanSpace ℝ E) ∈ cycleCubeSection G a ∧
      a e = k ∧ cycleIntrinsicCoordinate G e p = (k : ℝ) ∧
      ∀ f : E, ((p : EuclideanSpace ℝ E) f = (a f : ℝ) ∨
        (p : EuclideanSpace ℝ E) f = (a f : ℝ) + 1) →
        ∀ d ∈ LinearMap.ker (cycleIntrinsicCoordinate G e),
          cycleIntrinsicCoordinate G f d = 0 := by
  obtain ⟨p, hp, hg⟩ := exists_generic_point_on_integral_hyperplane
    (cycleIntrinsicCoordinate G e) he k (cycleIntrinsicCoordinate G)
  let a : E → ℤ := fun f => ⌊cycleIntrinsicCoordinate G f p⌋
  refine ⟨p, a, ?_, ?_, hp, ?_⟩
  · refine ⟨p.property, ?_⟩
    intro f
    change (↑(⌊cycleIntrinsicCoordinate G f p⌋ : ℤ) : ℝ) ≤
      cycleIntrinsicCoordinate G f p ∧ cycleIntrinsicCoordinate G f p ≤
        (↑(⌊cycleIntrinsicCoordinate G f p⌋ : ℤ) : ℝ) + 1
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · change ⌊cycleIntrinsicCoordinate G e p⌋ = k
    rw [hp, Int.floor_intCast]
  · intro f hf
    apply hg f
    rcases hf with h | h
    · exact ⟨a f, h⟩
    · refine ⟨a f + 1, ?_⟩
      rw [Int.cast_add, Int.cast_one]
      exact h

end DelaunayGenericCubePoint

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayLowerFaceDirection

variable {V E : Type*} [Fintype E]

/-- At a generic cube point, the kernel of an active coordinate is contained in the affine
direction of its lower face. -/
theorem cycleCubeLowerFace_ker_le_affineDirection (G : Network V E)
    (a : E → ℤ) (e : E) (p : euclideanSpan G.intCycleLattice)
    (hp : (p : EuclideanSpace ℝ E) ∈ cycleCubeSection G a)
    (he : cycleIntrinsicCoordinate G e p = (a e : ℝ))
    (hg : ∀ f : E, ((p : EuclideanSpace ℝ E) f = (a f : ℝ) ∨
      (p : EuclideanSpace ℝ E) f = (a f : ℝ) + 1) →
      ∀ d ∈ LinearMap.ker (cycleIntrinsicCoordinate G e),
        cycleIntrinsicCoordinate G f d = 0) :
    LinearMap.ker (cycleIntrinsicCoordinate G e) ≤
      (affineSpan ℝ {x : euclideanSpan G.intCycleLattice |
        (x : EuclideanSpace ℝ E) ∈ cycleCubeSection G a ∧
        cycleIntrinsicCoordinate G e x = (a e : ℝ)}).direction := by
  let S := euclideanSpan G.intCycleLattice
  let B : Set S := {x | (x : EuclideanSpace ℝ E) ∈ cycleCubeSection G a ∧
    cycleIntrinsicCoordinate G e x = (a e : ℝ)}
  change LinearMap.ker (cycleIntrinsicCoordinate G e) ≤ (affineSpan ℝ B).direction
  intro d hd
  have hpB : p ∈ B := ⟨hp, he⟩
  have hf : ∀ f : E, (d : EuclideanSpace ℝ E) f ≠ 0 →
      (a f : ℝ) < (p : EuclideanSpace ℝ E) f ∧
      (p : EuclideanSpace ℝ E) f < (a f : ℝ) + 1 := by
    intro f hne
    have hn : ¬ ((p : EuclideanSpace ℝ E) f = (a f : ℝ) ∨
        (p : EuclideanSpace ℝ E) f = (a f : ℝ) + 1) := by
      intro ha
      exact hne (hg f ha d hd)
    exact ⟨lt_of_le_of_ne (hp.2 f).1 (fun h => hn (Or.inl h.symm)),
      lt_of_le_of_ne (hp.2 f).2 (fun h => hn (Or.inr h))⟩
  obtain ⟨r, hr, hqP, _⟩ := cycleCubeSection_exists_perturbation_of_strict G a
    (p : EuclideanSpace ℝ E) (d : EuclideanSpace ℝ E) hp d.property hf
  let q : S := p + r • d
  have hd0 : cycleIntrinsicCoordinate G e d = 0 := hd
  have hqB : q ∈ B := by
    refine ⟨hqP, ?_⟩
    change cycleIntrinsicCoordinate G e (p + r • d) = (a e : ℝ)
    rw [map_add, map_smul, he, hd0, smul_zero, add_zero]
  have hv := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ B hqB) (subset_affineSpan ℝ B hpB)
  change (p + r • d) - p ∈ (affineSpan ℝ B).direction at hv
  rw [add_sub_cancel_left] at hv
  have hs := Submodule.smul_mem (affineSpan ℝ B).direction r⁻¹ hv
  rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul] at hs
  exact hs

end DelaunayLowerFaceDirection

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayLowerFaceDirectionEquality

variable {V E : Type*} [Fintype E]

/-- The lower face at a generic point has exactly the direction of its generating hyperplane. -/
theorem cycleCubeLowerFace_affineDirection_eq_ker (G : Network V E)
    (a : E → ℤ) (e : E) (p : euclideanSpan G.intCycleLattice)
    (hne : cycleIntrinsicCoordinate G e ≠ 0)
    (hp : (p : EuclideanSpace ℝ E) ∈ cycleCubeSection G a)
    (he : cycleIntrinsicCoordinate G e p = (a e : ℝ))
    (hg : ∀ f : E, ((p : EuclideanSpace ℝ E) f = (a f : ℝ) ∨
      (p : EuclideanSpace ℝ E) f = (a f : ℝ) + 1) →
      ∀ d ∈ LinearMap.ker (cycleIntrinsicCoordinate G e),
        cycleIntrinsicCoordinate G f d = 0) :
    let B : Set (euclideanSpan G.intCycleLattice) := {x |
      (x : EuclideanSpace ℝ E) ∈ cycleCubeSection G a ∧
      cycleIntrinsicCoordinate G e x = (a e : ℝ)}
    (affineSpan ℝ B).direction = LinearMap.ker (cycleIntrinsicCoordinate G e) ∧
      Module.finrank ℝ (affineSpan ℝ B).direction + 1 =
        Module.finrank ℝ (euclideanSpan G.intCycleLattice) := by
  let S := euclideanSpan G.intCycleLattice
  let B : Set S := {x | (x : EuclideanSpace ℝ E) ∈ cycleCubeSection G a ∧
    cycleIntrinsicCoordinate G e x = (a e : ℝ)}
  change (affineSpan ℝ B).direction = LinearMap.ker (cycleIntrinsicCoordinate G e) ∧
    Module.finrank ℝ (affineSpan ℝ B).direction + 1 = Module.finrank ℝ S
  obtain ⟨A, hA, _, hAdir, _⟩ :=
    cycleIntrinsicCoordinateHyperplane_exists_affineSubspace G e (a e) hne
  have hBA : affineSpan ℝ B ≤ A := by
    apply affineSpan_le.mpr
    intro x hx
    change x ∈ (A : Set S)
    rw [hA]
    exact hx.2
  have hdir : (affineSpan ℝ B).direction = LinearMap.ker (cycleIntrinsicCoordinate G e) := by
    apply le_antisymm
    · rw [← hAdir]
      exact AffineSubspace.direction_le hBA
    · exact cycleCubeLowerFace_ker_le_affineDirection G a e p hp he hg
  refine ⟨hdir, ?_⟩
  rw [hdir]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hne

end DelaunayLowerFaceDirectionEquality

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayLowerFaceAffineSpan

variable {V E : Type*} [Fintype E]

/-- The affine hull of the lower face at a generic cube point is its generating hyperplane. -/
theorem cycleCubeLowerFace_affineSpan_eq_hyperplane (G : Network V E)
    (a : E → ℤ) (e : E) (p : euclideanSpan G.intCycleLattice)
    (hne : cycleIntrinsicCoordinate G e ≠ 0)
    (hp : (p : EuclideanSpace ℝ E) ∈ cycleCubeSection G a)
    (he : cycleIntrinsicCoordinate G e p = (a e : ℝ))
    (hg : ∀ f : E, ((p : EuclideanSpace ℝ E) f = (a f : ℝ) ∨
      (p : EuclideanSpace ℝ E) f = (a f : ℝ) + 1) →
      ∀ d ∈ LinearMap.ker (cycleIntrinsicCoordinate G e),
        cycleIntrinsicCoordinate G f d = 0) :
    let B : Set (euclideanSpan G.intCycleLattice) := {x |
      (x : EuclideanSpace ℝ E) ∈ cycleCubeSection G a ∧
      cycleIntrinsicCoordinate G e x = (a e : ℝ)}
    (affineSpan ℝ B : Set (euclideanSpan G.intCycleLattice)) =
      cycleIntrinsicCoordinateHyperplane G e (a e) := by
  let S := euclideanSpan G.intCycleLattice
  let B : Set S := {x | (x : EuclideanSpace ℝ E) ∈ cycleCubeSection G a ∧
    cycleIntrinsicCoordinate G e x = (a e : ℝ)}
  change (affineSpan ℝ B : Set S) = cycleIntrinsicCoordinateHyperplane G e (a e)
  obtain ⟨A, hA, _, hAdir, _⟩ :=
    cycleIntrinsicCoordinateHyperplane_exists_affineSubspace G e (a e) hne
  have hBA : affineSpan ℝ B ≤ A := by
    apply affineSpan_le.mpr
    intro x hx
    change x ∈ (A : Set S)
    rw [hA]
    exact hx.2
  have hd := (cycleCubeLowerFace_affineDirection_eq_ker G a e p hne hp he hg).1
  have hdir : (affineSpan ℝ B).direction = A.direction := by
    rw [hAdir]
    exact hd
  have hpB : p ∈ B := ⟨hp, he⟩
  have hspan : affineSpan ℝ B = A := by
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    · exact ⟨p, subset_affineSpan ℝ B hpB⟩
    · exact hBA
  rw [hspan, hA]

end DelaunayLowerFaceAffineSpan

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayHyperplaneReconstructionReverse

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every generating coordinate hyperplane is the affine hull of an intrinsic codimension-one
Delaunay cell. -/
theorem cycleGeneratingHyperplanes_subset_delaunayHyperplanes (G : Network V E) :
    cycleIntrinsicGeneratingHyperplanes G ⊆
      delaunayCodimensionOneHyperplanes (intrinsicLattice G.intCycleLattice) := by
  intro A hA
  obtain ⟨e, he, k, rfl⟩ := hA
  obtain ⟨p, a, hp, hak, hpe, hg⟩ :=
    cycleIntrinsicHyperplane_exists_generic_cubePoint G e k he
  have hpa : cycleIntrinsicCoordinate G e p = (a e : ℝ) := by
    rw [hak]
    exact hpe
  let S := euclideanSpan G.intCycleLattice
  let j : S → EuclideanSpace ℝ E := fun x => (x : EuclideanSpace ℝ E)
  let F : Set (EuclideanSpace ℝ E) :=
    {x ∈ cycleCubeSection G a | x e = (a e : ℝ)}
  let B : Set S := {x | (x : EuclideanSpace ℝ E) ∈ cycleCubeSection G a ∧
    cycleIntrinsicCoordinate G e x = (a e : ℝ)}
  have hF : IsExposed ℝ (cycleCubeSection G a) F :=
    cycleCubeSection_lowerFace_isExposed G a e
  have hne : F.Nonempty := ⟨(p : EuclideanSpace ℝ E), hp, hpa⟩
  obtain ⟨c, hc⟩ := (cycleIntrinsicDelaunayCell_iff_exposed_cubeSection G F).mpr
    ⟨hne, a, hF⟩
  have hB : B = delaunayCell (intrinsicLattice G.intCycleLattice) c := by
    ext x
    constructor
    · intro hx
      have hxF : j x ∈ F := hx
      rw [hc] at hxF
      obtain ⟨y, hy, hyx⟩ := hxF
      have hxy : y = x := Subtype.ext hyx
      simpa only [hxy] using hy
    · intro hx
      have hxF : j x ∈ F := by
        rw [hc]
        exact ⟨x, hx, rfl⟩
      exact hxF
  have hd := (cycleCubeLowerFace_affineDirection_eq_ker G a e p he hp hpa hg).2
  have hs := cycleCubeLowerFace_affineSpan_eq_hyperplane G a e p he hp hpa hg
  change Module.finrank ℝ (affineSpan ℝ B).direction + 1 = Module.finrank ℝ S at hd
  change (affineSpan ℝ B : Set S) = cycleIntrinsicCoordinateHyperplane G e (a e) at hs
  refine ⟨c, ?_, ?_⟩
  · change Module.finrank ℝ (affineSpan ℝ (delaunayCell (intrinsicLattice G.intCycleLattice) c)).direction + 1 = Module.finrank ℝ S
    rw [← hB]
    exact hd
  · rw [← hB, hs, hak]

end DelaunayHyperplaneReconstructionReverse

end Theorie.Reseaux

namespace Theorie.Reseaux

section DelaunayHyperplaneReconstruction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The generating coordinate hyperplanes are intrinsically recovered from the codimension-one
Delaunay cells. -/
theorem cycleDelaunayHyperplanes_eq_generatingHyperplanes (G : Network V E) :
    delaunayCodimensionOneHyperplanes (intrinsicLattice G.intCycleLattice) =
      cycleIntrinsicGeneratingHyperplanes G :=
  Set.Subset.antisymm
    (cycleDelaunayHyperplanes_subset_generatingHyperplanes G)
    (cycleGeneratingHyperplanes_subset_delaunayHyperplanes G)

variable {V₂ E₂ : Type*} [Fintype V₂] [Fintype E₂] [DecidableEq E₂]

/-- An intrinsic real isometry preserving the integral cycle lattices transports their
generating hyperplane arrangements. -/
theorem cycleGeneratingHyperplanes_transport_image
    (G : Network V E) (G₂ : Network V₂ E₂)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ]
      euclideanSpan G₂.intCycleLattice)
    (hm : ∀ x : euclideanSpan G.intCycleLattice,
      T x ∈ intrinsicLattice G₂.intCycleLattice ↔
        x ∈ intrinsicLattice G.intCycleLattice) :
    Set.image (fun A : Set (euclideanSpan G.intCycleLattice) => Set.image T A)
      (cycleIntrinsicGeneratingHyperplanes G) =
        cycleIntrinsicGeneratingHyperplanes G₂ := by
  rw [← cycleDelaunayHyperplanes_eq_generatingHyperplanes G,
    ← cycleDelaunayHyperplanes_eq_generatingHyperplanes G₂]
  exact delaunayCodimensionOneHyperplanes_transport_image
    (intrinsicLattice G.intCycleLattice)
    (intrinsicLattice G₂.intCycleLattice) T hm

end DelaunayHyperplaneReconstruction

end Theorie.Reseaux
