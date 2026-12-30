import Fondations.IntegralLatticeDelaunay
import Fondations.IntegralConformalDecomposition
import Mathlib.Analysis.Real.Cardinality

/-!
# Coordinate geometry of integral lattices

Coordinate minima, conformal inequalities, primitive integral forms and generic points on integral hyperplanes.
-/

noncomputable section

namespace Theorie

section DelaunayHalfInteger

/-- The squared distance from an integer to a half-integer is at least one quarter. -/
theorem integral_halfInteger_sq_ge (a n : ℤ) :
    (1 / 4 : ℝ) ≤ ((n : ℝ) - (a : ℝ) - 1 / 2) ^ 2 := by
  by_cases h : n ≤ a
  · have hr : (n : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg ((n : ℝ) - (a : ℝ))]
  · have hi : a + 1 ≤ n := by omega
    have hr : (a : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
    nlinarith [sq_nonneg ((n : ℝ) - (a : ℝ) - 1)]

/-- Equality occurs precisely at the two endpoints of the integral unit interval. -/
theorem integral_halfInteger_sq_eq_iff (a n : ℤ) :
    ((n : ℝ) - (a : ℝ) - 1 / 2) ^ 2 = (1 / 4 : ℝ) ↔
      n = a ∨ n = a + 1 := by
  constructor
  · intro h
    have hp : ((n : ℝ) - (a : ℝ)) * ((n : ℝ) - (a : ℝ) - 1) = 0 := by
      nlinarith only [h]
    rcases mul_eq_zero.mp hp with h0 | h1
    · left
      have he : (n : ℝ) = (a : ℝ) := by linarith only [h0]
      exact_mod_cast he
    · right
      have he : (n : ℝ) = (a : ℝ) + 1 := by linarith only [h1]
      exact_mod_cast he
  · rintro (rfl | rfl) <;> push_cast <;> ring

end DelaunayHalfInteger

end Theorie

namespace Theorie

open scoped BigOperators

section DelaunayCubeCenter

variable {E : Type*} [Fintype E]

/-- The Euclidean center of an integral unit cube. -/
def integralCubeCenter (a : E → ℤ) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 (fun e => (a e : ℝ) + 1 / 2)

/-- Lower bound for the squared distance of any integral vector to the cube center. -/
theorem integralCubeCenter_norm_sq_ge (a u : E → ℤ) :
    (∑ _e : E, (1 / 4 : ℝ)) ≤ ‖integralEmbedding u - integralCubeCenter a‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro e _
  change (1 / 4 : ℝ) ≤ ((u e : ℝ) - ((a e : ℝ) + 1 / 2)) ^ 2
  rw [sub_add_eq_sub_sub]
  exact integral_halfInteger_sq_ge (a e) (u e)

/-- Integral vectors at cube vertices attain the squared distance lower bound. -/
theorem integralCubeCenter_norm_sq_eq_of_endpoints (a u : E → ℤ)
    (hu : ∀ e : E, u e = a e ∨ u e = a e + 1) :
    ‖integralEmbedding u - integralCubeCenter a‖ ^ 2 = ∑ _e : E, (1 / 4 : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro e _
  change ((u e : ℝ) - ((a e : ℝ) + 1 / 2)) ^ 2 = (1 / 4 : ℝ)
  rw [sub_add_eq_sub_sub]
  exact (integral_halfInteger_sq_eq_iff (a e) (u e)).mpr (hu e)

end DelaunayCubeCenter

end Theorie

namespace Theorie

open scoped BigOperators

section DelaunayCubeMinimum

variable {E : Type*} [Fintype E]

/-- The integral minimizers of the distance to the cube center are exactly its vertices. -/
theorem integralCubeCenter_norm_sq_eq_iff (a u : E → ℤ) :
    ‖integralEmbedding u - integralCubeCenter a‖ ^ 2 = (∑ _e : E, (1 / 4 : ℝ)) ↔
      ∀ e : E, u e = a e ∨ u e = a e + 1 := by
  constructor
  · intro h
    rw [EuclideanSpace.real_norm_sq_eq] at h
    let d : E → ℝ := fun e => ((u e : ℝ) - (a e : ℝ) - 1 / 2) ^ 2 - 1 / 4
    have hd : ∀ e : E, 0 ≤ d e := by
      intro e
      exact sub_nonneg.mpr (integral_halfInteger_sq_ge (a e) (u e))
    have hs : (∑ e : E, d e) = 0 := by
      dsimp [d]
      rw [Finset.sum_sub_distrib]
      have he : (∑ e : E, ((u e : ℝ) - (a e : ℝ) - 1 / 2) ^ 2) =
          ∑ _e : E, (1 / 4 : ℝ) := by
        calc
          _ = ∑ e : E, ((integralEmbedding u - integralCubeCenter a) e) ^ 2 := by
            apply Finset.sum_congr rfl
            intro e _
            change ((u e : ℝ) - (a e : ℝ) - 1 / 2) ^ 2 = ((u e : ℝ) - ((a e : ℝ) + 1 / 2)) ^ 2
            ring
          _ = _ := h
      rw [he, sub_self]
    intro e
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).mp hs e (Finset.mem_univ e)
    apply (integral_halfInteger_sq_eq_iff (a e) (u e)).mp
    exact sub_eq_zero.mp hz
  · exact integralCubeCenter_norm_sq_eq_of_endpoints a u

end DelaunayCubeMinimum

end Theorie
namespace Theorie

section DelaunayConformalCoordinate

variable {E : Type*}

/-- A nonzero conformal unit coefficient gives a strictly positive gap at a coordinate of
magnitude greater than one. -/
theorem delaunay_conformal_coordinate_mul_lt (d s : E → ℤ)
    (hu : UnitCoefficients s) (hc : Conformal s d) (e : E)
    (hs : s e ≠ 0) (hd : 1 < |d e|) :
    s e * s e < d e * s e := by
  obtain ⟨hp, hn⟩ := hc e
  rcases hu e with he | he | he
  · rw [he] at hp hn ⊢
    have hneg : d e < 0 := hn (by decide)
    rw [abs_of_neg hneg] at hd
    omega
  · exact (hs he).elim
  · rw [he] at hp hn ⊢
    have hpos : 0 < d e := hp (by decide)
    rw [abs_of_pos hpos] at hd
    omega

end DelaunayConformalCoordinate

end Theorie

namespace Theorie

section DelaunayConformalSum

variable {E : Type*} [Fintype E]

/-- Strict weighted exchange inequality for conformal unit vectors. -/
theorem weighted_conformal_sum_mul_lt
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (d s : E → ℤ) (hu : UnitCoefficients s) (hc : Conformal s d)
    (e : E) (hs : s e ≠ 0) (hd : 1 < |d e|) :
    (∑ f : E, ell f * ((s f : ℝ) * (s f : ℝ))) <
      ∑ f : E, ell f * ((d f : ℝ) * (s f : ℝ)) := by
  classical
  apply Finset.sum_lt_sum
  · intro f _
    apply mul_le_mul_of_nonneg_left _ (hell f).le
    have hg : 0 ≤ s f * (d f - s f) := by
      apply (coordinate_gap_nonneg_iff (s f) (d f)).mpr
      have hs := hc f
      have hu := hu f
      by_cases h : 0 ≤ d f
      · rw [min_eq_left h, max_eq_right h]
        omega
      · have h : d f ≤ 0 := by omega
        rw [min_eq_right h, max_eq_left h]
        omega
    have hi : s f * s f ≤ d f * s f := by nlinarith only [hg]
    exact_mod_cast hi
  · refine ⟨e, Finset.mem_univ e, ?_⟩
    apply mul_lt_mul_of_pos_left _ (hell e)
    exact_mod_cast delaunay_conformal_coordinate_mul_lt d s hu hc e hs hd

/-- A conformal unit vector has a strictly positive total gap if one of its nonzero coordinates
meets a coordinate of magnitude greater than one. -/
theorem delaunay_conformal_sum_mul_lt (d s : E → ℤ)
    (hu : UnitCoefficients s) (hc : Conformal s d)
    (e : E) (hs : s e ≠ 0) (hd : 1 < |d e|) :
    (∑ f : E, s f * s f) < ∑ f : E, d f * s f := by
  have h := weighted_conformal_sum_mul_lt (fun _ : E => (1 : ℝ))
    (fun _ => by norm_num) d s hu hc e hs hd
  simp only [one_mul] at h
  exact_mod_cast h

end DelaunayConformalSum

end Theorie

namespace Theorie

section DelaunayConformalMetric

variable {E : Type*} [Fintype E]

/-- A conformal unit vector meeting a coordinate of magnitude greater than one has a strictly
positive Euclidean gap. -/
theorem delaunay_conformal_embedding_inner_lt (d s : E → ℤ)
    (hu : UnitCoefficients s) (hc : Conformal s d)
    (e : E) (hs : s e ≠ 0) (hd : 1 < |d e|) :
    ‖integralEmbedding s‖ ^ 2 <
      inner ℝ (integralEmbedding d) (integralEmbedding s) := by
  rw [← real_inner_self_eq_norm_sq, integralEmbedding_inner, integralEmbedding_inner]
  exact_mod_cast delaunay_conformal_sum_mul_lt d s hu hc e hs hd

end DelaunayConformalMetric

end Theorie

namespace Theorie

section DelaunayListCoordinate

variable {E : Type*}

/-- A coordinate vanishes in a list sum if it vanishes in every summand. -/
theorem delaunay_list_sum_apply_eq_zero (ys : List (E → ℤ))
    (e : E) (h : ∀ y ∈ ys, y e = 0) : ys.sum e = 0 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.sum_cons]
    change y e + ys.sum e = 0
    rw [h y (by simp), ih (fun z hz => h z (by simp [hz]))]
    simp

end DelaunayListCoordinate

end Theorie
namespace Theorie

section DelaunayFaceScalarMinimum

/-- The center coordinate associated with the active constraints of an integral unit interval. -/
noncomputable def integralFaceCenterCoordinate (a : ℤ) (p : ℝ) : ℝ :=
  if p = (a : ℝ) then (a : ℝ)
  else if p = (a : ℝ) + 1 then (a : ℝ) + 1
  else (a : ℝ) + 1 / 2

/-- The minimum squared distance from an integer to the adapted center coordinate. -/
noncomputable def integralFaceCoordinateMinimum (a : ℤ) (p : ℝ) : ℝ :=
  if p = (a : ℝ) ∨ p = (a : ℝ) + 1 then 0 else 1 / 4

/-- Every integer satisfies the adapted coordinate distance bound. -/
theorem integralFaceCoordinateMinimum_le (a n : ℤ) (p : ℝ) :
    integralFaceCoordinateMinimum a p ≤
      ((n : ℝ) - integralFaceCenterCoordinate a p) ^ 2 := by
  by_cases hl : p = (a : ℝ)
  · rw [integralFaceCoordinateMinimum, ite_eq_left (Or.inl hl),
      integralFaceCenterCoordinate, ite_eq_left hl]
    exact sq_nonneg _
  · by_cases hu : p = (a : ℝ) + 1
    · rw [integralFaceCoordinateMinimum, ite_eq_left (Or.inr hu),
        integralFaceCenterCoordinate, ite_eq_right hl, ite_eq_left hu]
      exact sq_nonneg _
    · rw [integralFaceCoordinateMinimum, ite_eq_right (not_or.mpr ⟨hl, hu⟩),
        integralFaceCenterCoordinate, ite_eq_right hl, ite_eq_right hu, sub_add_eq_sub_sub]
      exact integral_halfInteger_sq_ge a n

/-- Equality in the adapted coordinate bound is equivalent to satisfying the interval bounds and
all active constraints. -/
theorem integralFaceCoordinateMinimum_eq_iff (a n : ℤ) (p : ℝ) :
    ((n : ℝ) - integralFaceCenterCoordinate a p) ^ 2 =
      integralFaceCoordinateMinimum a p ↔
    (a : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (a : ℝ) + 1 ∧
      (p = (a : ℝ) → (n : ℝ) = (a : ℝ)) ∧
      (p = (a : ℝ) + 1 → (n : ℝ) = (a : ℝ) + 1) := by
  by_cases hl : p = (a : ℝ)
  · rw [integralFaceCoordinateMinimum, ite_eq_left (Or.inl hl),
      integralFaceCenterCoordinate, ite_eq_left hl]
    constructor
    · intro h
      have he : (n : ℝ) = (a : ℝ) := by nlinarith only [h]
      exact ⟨by linarith, by linarith, fun _ => he, fun hz => by linarith⟩
    · intro h
      rw [h.2.2.1 hl, sub_self]
      norm_num
  · by_cases hu : p = (a : ℝ) + 1
    · rw [integralFaceCoordinateMinimum, ite_eq_left (Or.inr hu),
        integralFaceCenterCoordinate, ite_eq_right hl, ite_eq_left hu]
      constructor
      · intro h
        have he : (n : ℝ) = (a : ℝ) + 1 := by nlinarith only [h]
        exact ⟨by linarith, by linarith, fun hz => (hl hz).elim, fun _ => he⟩
      · intro h
        rw [h.2.2.2 hu, sub_self]
        norm_num
    · rw [integralFaceCoordinateMinimum, ite_eq_right (not_or.mpr ⟨hl, hu⟩),
        integralFaceCenterCoordinate, ite_eq_right hl, ite_eq_right hu, sub_add_eq_sub_sub,
        integral_halfInteger_sq_eq_iff]
      constructor
      · intro h
        have hb : (a : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (a : ℝ) + 1 := by
          rcases h with he | he
          · rw [he]
            constructor <;> linarith
          · rw [he]
            push_cast
            constructor <;> linarith
        exact ⟨hb.1, hb.2, fun hz => (hl hz).elim, fun hz => (hu hz).elim⟩
      · intro h
        have hlow : a ≤ n := by exact_mod_cast h.1
        have hupp : n ≤ a + 1 := by exact_mod_cast h.2.1
        omega

end DelaunayFaceScalarMinimum

end Theorie

namespace Theorie

open scoped BigOperators

section DelaunayFaceEuclideanMinimum

variable {E : Type*} [Fintype E]

/-- The adapted Euclidean center associated with the active coordinate constraints. -/
def integralFaceCenter (a : E → ℤ) (p : EuclideanSpace ℝ E) : EuclideanSpace ℝ E :=
  WithLp.toLp 2 (fun e => integralFaceCenterCoordinate (a e) (p e))

/-- The sum of the adapted scalar squared distance minima. -/
def integralFaceMinimum (a : E → ℤ) (p : EuclideanSpace ℝ E) : ℝ :=
  ∑ e : E, integralFaceCoordinateMinimum (a e) (p e)

/-- Every integral vector satisfies the adapted Euclidean distance bound. -/
theorem integralFaceCenter_norm_sq_ge (a u : E → ℤ) (p : EuclideanSpace ℝ E) :
    integralFaceMinimum a p ≤ ‖integralEmbedding u - integralFaceCenter a p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold integralFaceMinimum
  apply Finset.sum_le_sum
  intro e _
  change integralFaceCoordinateMinimum (a e) (p e) ≤
    ((u e : ℝ) - integralFaceCenterCoordinate (a e) (p e)) ^ 2
  exact integralFaceCoordinateMinimum_le (a e) (u e) (p e)

/-- Positive weights preserve the coordinatewise equality conditions. -/
theorem weighted_sum_eq_iff
    (ell b q : E → ℝ) (hell : ∀ e, 0 < ell e)
    (hle : ∀ e, b e ≤ q e) :
    (∑ e : E, ell e * q e) = (∑ e : E, ell e * b e) ↔
      ∀ e : E, q e = b e := by
  classical
  constructor
  · intro h e
    by_contra hn
    have hs : b e < q e := lt_of_le_of_ne (hle e) (Ne.symm hn)
    have ht : (∑ f : E, ell f * b f) < ∑ f : E, ell f * q f := by
      apply Finset.sum_lt_sum
      · intro f _
        exact mul_le_mul_of_nonneg_left (hle f) (hell f).le
      · exact ⟨e, Finset.mem_univ e, mul_lt_mul_of_pos_left hs (hell e)⟩
    exact (ne_of_lt ht) h.symm
  · intro h
    apply Finset.sum_congr rfl
    intro e _
    rw [h e]

/-- Integral vectors attain the adapted distance bound exactly when every coordinate satisfies
its bounds and active constraints. -/
theorem integralFaceCenter_norm_sq_eq_iff (a u : E → ℤ) (p : EuclideanSpace ℝ E) :
    ‖integralEmbedding u - integralFaceCenter a p‖ ^ 2 = integralFaceMinimum a p ↔
    ∀ e : E, (a e : ℝ) ≤ (u e : ℝ) ∧ (u e : ℝ) ≤ (a e : ℝ) + 1 ∧
      (p e = (a e : ℝ) → (u e : ℝ) = (a e : ℝ)) ∧
      (p e = (a e : ℝ) + 1 → (u e : ℝ) = (a e : ℝ) + 1) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ e : E, ((u e : ℝ) - integralFaceCenterCoordinate (a e) (p e)) ^ 2) =
    (∑ e : E, integralFaceCoordinateMinimum (a e) (p e)) ↔ _
  have he := weighted_sum_eq_iff (fun _ : E => (1 : ℝ))
    (fun e => integralFaceCoordinateMinimum (a e) (p e))
    (fun e => ((u e : ℝ) - integralFaceCenterCoordinate (a e) (p e)) ^ 2)
    (fun _ => by norm_num)
    (fun e => integralFaceCoordinateMinimum_le (a e) (u e) (p e))
  simp only [one_mul] at he
  rw [he]
  exact forall_congr' (fun e => integralFaceCoordinateMinimum_eq_iff (a e) (u e) (p e))

end DelaunayFaceEuclideanMinimum

end Theorie
namespace Theorie

/-- A countable family of forbidden real parameters cannot exhaust the real line. -/
theorem exists_real_outside_countable_range {ι : Type*} [Countable ι]
    (f : ι → ℝ) : ∃ t : ℝ, ∀ i : ι, t ≠ f i := by
  by_contra hn
  have hu : Set.range f = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    by_contra ht
    apply hn
    refine ⟨t, ?_⟩
    intro i hi
    exact ht ⟨i, hi.symm⟩
  have hc := Set.countable_range f
  rw [hu] at hc
  exact Set.not_countable_univ hc

end Theorie

namespace Theorie

/-- A finite family of real linear forms admits a vector avoiding every nontrivial kernel. -/
theorem exists_vector_nonzero_linearForms {W ι : Type*}
    [AddCommGroup W] [Module ℝ W] (s : Finset ι)
    (l : ι → W →ₗ[ℝ] ℝ) :
    ∃ d : W, ∀ i ∈ s, l i ≠ 0 → l i d ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d, hd⟩ := ih
    by_cases hz : l i = 0
    · refine ⟨d, ?_⟩
      intro j hj hn
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hn hz).elim
      · exact hd j hj hn
    by_cases hdi : l i d = 0
    · obtain ⟨v, hv⟩ := LinearMap.surjective hz 1
      obtain ⟨t, ht⟩ := exists_real_outside_countable_range
        (fun j : Option {j // j ∈ s} => match j with
          | none => 0
          | some j => -(l j.val d) / l j.val v)
      refine ⟨d + t • v, ?_⟩
      intro j hj hn
      rw [map_add, map_smul]
      change l j d + t * l j v ≠ 0
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hdi, hv, zero_add, mul_one]
        exact ht none
      · by_cases hvj : l j v = 0
        · simpa only [hvj, mul_zero, add_zero] using hd j hj hn
        · intro he
          apply ht (some ⟨j, hj⟩)
          change t = -(l j d) / l j v
          apply (eq_div_iff hvj).mpr
          linarith
    · refine ⟨d, ?_⟩
      intro j hj hn
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hdi
      · exact hd j hj hn

end Theorie

namespace Theorie

/-- On an integral hyperplane, one can avoid every integral level of forms nonzero on its
direction. -/
theorem exists_generic_point_on_integral_hyperplane {W ι : Type*}
    [AddCommGroup W] [Module ℝ W] [Fintype ι]
    (l : W →ₗ[ℝ] ℝ) (hl : l ≠ 0) (k : ℤ)
    (m : ι → W →ₗ[ℝ] ℝ) :
    ∃ p : W, l p = (k : ℝ) ∧
      ∀ i : ι, (∃ n : ℤ, m i p = (n : ℝ)) →
        ∀ v ∈ LinearMap.ker l, m i v = 0 := by
  classical
  obtain ⟨p₀, hp₀⟩ := LinearMap.surjective hl (k : ℝ)
  let K := LinearMap.ker l
  let r : ι → K →ₗ[ℝ] ℝ := fun i => (m i).comp K.subtype
  obtain ⟨d, hd⟩ := exists_vector_nonzero_linearForms Finset.univ r
  obtain ⟨t, ht⟩ := exists_real_outside_countable_range
    (fun z : ι × ℤ => ((z.2 : ℝ) - m z.1 p₀) / m z.1 (d : W))
  refine ⟨p₀ + t • (d : W), ?_, ?_⟩
  · have hdl : l (d : W) = 0 := d.property
    rw [map_add, map_smul, hp₀, hdl, smul_zero, add_zero]
  · intro i hi v hv
    obtain ⟨n, hn⟩ := hi
    by_contra hnv
    have hr : r i ≠ 0 := by
      intro hz
      have he := DFunLike.congr_fun hz (⟨v, hv⟩ : K)
      exact hnv he
    have hdi : m i (d : W) ≠ 0 := hd i (Finset.mem_univ i) hr
    apply ht (i, n)
    change t = ((n : ℝ) - m i p₀) / m i (d : W)
    apply (eq_div_iff hdi).mpr
    rw [map_add, map_smul] at hn
    change m i p₀ + t * m i (d : W) = (n : ℝ) at hn
    linarith

end Theorie
namespace Theorie

section PrimitiveIntegralForms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

/-- Integral primitive linear forms with the same kernel coincide up to sign. -/
theorem primitiveIntegralForms_eq_or_eq_neg_of_ker_eq
    (L : Submodule ℤ H) (l m : H →ₗ[ℝ] ℝ)
    (hl : ∀ x ∈ L, ∃ n : ℤ, l x = (n : ℝ))
    (hm : ∀ x ∈ L, ∃ n : ℤ, m x = (n : ℝ))
    (hpl : ∃ u ∈ L, l u = 1)
    (hpm : ∃ v ∈ L, m v = 1)
    (hk : LinearMap.ker l = LinearMap.ker m) :
    m = l ∨ m = -l := by
  obtain ⟨u, hu, hlu⟩ := hpl
  obtain ⟨v, hv, hmv⟩ := hpm
  have hmu : m u ≠ 0 := by
    intro hz
    have huk : u ∈ LinearMap.ker m := LinearMap.mem_ker.mpr hz
    rw [← hk] at huk
    have hzero := LinearMap.mem_ker.mp huk
    rw [hlu] at hzero
    exact one_ne_zero hzero
  have hprop : m = (m u) • l := by
    apply Module.Dual.eq_of_ker_eq_of_apply_eq u
    · rw [LinearMap.ker_smul l (m u) hmu, hk]
    · simp [LinearMap.smul_apply, hlu]
    · exact hmu
  obtain ⟨a, ha⟩ := hm u hu
  obtain ⟨b, hb⟩ := hl v hv
  have habR : (a : ℝ) * (b : ℝ) = 1 := by
    have h := congrArg (fun f : H →ₗ[ℝ] ℝ => f v) hprop
    change m v = m u * l v at h
    rw [hmv, ha, hb] at h
    exact h.symm
  have hab : a * b = 1 := by exact_mod_cast habR
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with h | h
  · left
    rw [hprop, ha, h]
    simp
  · right
    rw [hprop, ha, h]
    ext x
    change ((-1 : ℝ) * l x) = -(l x)
    ring

end PrimitiveIntegralForms

end Theorie
namespace Theorie

section IntegralFormKernelExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A primitive integral form determines every real linear form vanishing on its lattice kernel,
up to a scalar. -/
theorem integralForm_eq_smul_of_lattice_ker_le
    (L : Submodule ℤ H) [DiscreteTopology L] [IsZLattice ℝ L]
    (l m : H →ₗ[ℝ] ℝ)
    (hl : ∀ x ∈ L, ∃ n : ℤ, l x = (n : ℝ))
    (u : H) (hu : u ∈ L) (hlu : l u = 1)
    (hk : ∀ x ∈ L, l x = 0 → m x = 0) :
    m = (m u) • l := by
  have hspan : Submodule.span ℝ (L : Set H) = ⊤ := IsZLattice.span_top
  have hz : m - (m u) • l = 0 := by
    apply (Submodule.linearMap_eq_zero_iff_of_span_eq_top _ hspan).mpr
    intro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := hl x hx
    let z : H := x - n • u
    have hzL : z ∈ L := L.sub_mem hx (L.smul_mem n hu)
    have hzl : l z = 0 := by
      dsimp [z]
      rw [map_sub, map_zsmul, hn, hlu]
      simp
    have hzm := hk z hzL hzl
    change m (x - n • u) = 0 at hzm
    rw [map_sub, map_zsmul] at hzm
    change m x - m u * l x = 0
    rw [hn]
    simpa [zsmul_eq_mul, mul_comm] using hzm
  exact sub_eq_zero.mp hz

end IntegralFormKernelExtension

end Theorie
