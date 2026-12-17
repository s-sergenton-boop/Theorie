import Interfaces.Rational
import Pavages.Scaling

/-! # Integral representatives of squared rectangles -/
open scoped BigOperators
namespace Theorie.Pavages

/-- A finite collection of rationals admits a positive common denominator. -/
theorem exists_common_denominator (S : Finset ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ q ∈ S, ∃ z : ℤ, (q : ℝ) * (D : ℝ) = (z : ℝ) := by
  classical
  let D : ℕ := ∏ q ∈ S, q.den
  have hD : 0 < D := by
    apply Finset.prod_pos
    intro q _
    exact q.pos
  refine ⟨D, hD, ?_⟩
  intro q hq
  have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem (fun r : ℚ => r.den) hq
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨q.num * (k : ℤ), ?_⟩
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
  rw [hk, Nat.cast_mul, Rat.cast_def, Int.cast_mul, Int.cast_natCast,
    ← mul_assoc, div_mul_cancel₀ _ hden]

variable {W H : ℝ} {n : ℕ}

/-- All dimensions and lower-left tile coordinates are integers. -/
def Tiling.IsIntegral (T : Tiling W H n) : Prop :=
  ∃ a b : ℤ, W = (a : ℝ) ∧ H = (b : ℝ) ∧
    ∀ i : Fin n, ∃ x y s : ℤ,
      (T.tile i).x = (x : ℝ) ∧ (T.tile i).y = (y : ℝ) ∧
      (T.tile i).side = (s : ℝ)

/-- Every finite squared rectangle has an integral positive scaling. -/
theorem Tiling.exists_integral_scale (T : Tiling W H n) :
    ∃ c : ℝ, ∃ hc : 0 < c, (T.scale c hc).IsIntegral := by
  classical
  obtain ⟨qW, hW, htiles⟩ := T.normalized_rational
  choose qx qy qs h using htiles
  let S : Finset ℚ := insert qW
    (Finset.univ.image qx ∪ (Finset.univ.image qy ∪ Finset.univ.image qs))
  have hmemW : qW ∈ S := by simp [S]
  have hmemx (i : Fin n) : qx i ∈ S := by
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hmemy (i : Fin n) : qy i ∈ S := by
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  have hmems (i : Fin n) : qs i ∈ S := by
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  obtain ⟨D, hD, hclear⟩ := exists_common_denominator S
  let c : ℝ := (D : ℝ) / H
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hc : 0 < c := div_pos hDr T.height_pos
  have hscaled (a : ℝ) (q : ℚ) (ha : a / H = (q : ℝ)) (hq : q ∈ S) :
      ∃ z : ℤ, a * c = (z : ℝ) := by
    obtain ⟨z, hz⟩ := hclear q hq
    refine ⟨z, ?_⟩
    calc
      a * c = (a / H) * (D : ℝ) := by dsimp [c]; ring
      _ = (z : ℝ) := by rw [ha, hz]
  obtain ⟨a, ha⟩ := hscaled W qW hW hmemW
  have hH : H * c = ((D : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    change H * ((D : ℝ) / H) = (D : ℝ)
    rw [mul_comm H, div_mul_cancel₀ _ T.height_pos.ne']
  refine ⟨c, hc, ?_⟩
  unfold Tiling.IsIntegral
  refine ⟨a, (D : ℤ), ha, hH, ?_⟩
  intro i
  obtain ⟨x, hx⟩ := hscaled (T.tile i).x (qx i) (h i).1 (hmemx i)
  obtain ⟨y, hy⟩ := hscaled (T.tile i).y (qy i) (h i).2.1 (hmemy i)
  obtain ⟨s, hs⟩ := hscaled (T.tile i).side (qs i) (h i).2.2 (hmems i)
  exact ⟨x, y, s, hx, hy, hs⟩

/-- An integral representative can be chosen without changing perfection. -/
theorem Tiling.exists_integral_scale_preserving_perfection (T : Tiling W H n) :
    ∃ c : ℝ, ∃ hc : 0 < c, (T.scale c hc).IsIntegral ∧
      ((T.scale c hc).IsPerfect ↔ T.IsPerfect) := by
  obtain ⟨c, hc, hi⟩ := T.exists_integral_scale
  exact ⟨c, hc, hi, T.scale_isPerfect_iff c hc⟩

#print axioms exists_common_denominator
#print axioms Tiling.IsIntegral
#print axioms Tiling.exists_integral_scale
#print axioms Tiling.exists_integral_scale_preserving_perfection

end Theorie.Pavages
