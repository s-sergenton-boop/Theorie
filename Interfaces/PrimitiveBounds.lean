import Interfaces.ComponentDeterminant
import Pavages.Bounds
import Reseaux.DeterminantBounds

/-! # Bounds for primitive squared rectangles

The two horizontal networks have `n` indexed edges. Their reduced
integer determinants bound the primitive height by divisibility, and
transposition gives bounds for the width. Integrality and geometric
containment then give bounded natural data for every primitive tiling.
-/

open scoped BigOperators Matrix

namespace Theorie.Pavages

open Theorie.Reseaux HorizontalSides

variable {W H : ℝ} {n : ℕ}

/-- The level determinant is bounded by the powerset of the tiles. -/
theorem Tiling.levelReducedDet_natAbs_le_two_pow (T : Tiling W H n) :
    T.levelReducedDet.natAbs ≤ 2 ^ n := by
  classical
  unfold Tiling.levelReducedDet
  simpa only [Fintype.card_fin] using
    T.levelNetwork.reducedLaplacian_int_det_natAbs_le_two_pow
      ({T.bottomLevel, T.topLevel} : Finset T.Level)

/-- The component determinant satisfies the same bound. -/
theorem Tiling.componentReducedDet_natAbs_le_two_pow (T : Tiling W H n) :
    T.componentReducedDet.natAbs ≤ 2 ^ n := by
  classical
  let : Fintype (HComponent T) := @Fintype.ofFinite _ (finite_components T)
  change ((componentNetwork T).reducedLaplacian
    ({bottomPole T, topPole T} : Finset (HComponent T)) ℤ).det.natAbs ≤ 2 ^ n
  simpa only [Fintype.card_fin] using
    (componentNetwork T).reducedLaplacian_int_det_natAbs_le_two_pow
      ({bottomPole T, topPole T} : Finset (HComponent T))

/-- The primitive height is bounded by the absolute level determinant. -/
theorem Tiling.height_le_levelReducedDet (T : Tiling W H n)
    (hp : T.IsPrimitive) {h : ℕ} (hh : H = (h : ℝ)) :
    h ≤ T.levelReducedDet.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr T.levelReducedDet_ne_zero)
    (T.height_dvd_levelReducedDet hp hh)

/-- The primitive height is bounded by the absolute component determinant. -/
theorem Tiling.height_le_componentReducedDet (T : Tiling W H n)
    (hp : T.IsPrimitive) {h : ℕ} (hh : H = (h : ℝ)) :
    h ≤ T.componentReducedDet.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr T.componentReducedDet_ne_zero)
    (T.height_dvd_componentReducedDet hp hh)

/-- The primitive width is bounded by the transposed level determinant. -/
theorem Tiling.width_le_transpose_levelReducedDet (T : Tiling W H n)
    (hp : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ)) :
    w ≤ T.transpose.levelReducedDet.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr T.transpose.levelReducedDet_ne_zero)
    (T.width_dvd_transpose_levelReducedDet hp hw)

/-- The primitive width is bounded by the transposed component determinant. -/
theorem Tiling.width_le_transpose_componentReducedDet (T : Tiling W H n)
    (hp : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ)) :
    w ≤ T.transpose.componentReducedDet.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr T.transpose.componentReducedDet_ne_zero)
    (T.width_dvd_transpose_componentReducedDet hp hw)

/-- A nonnegative integral real number is the cast of a natural number. -/
theorem exists_nat_eq_of_int_nonneg (r : ℝ) (hr : 0 ≤ r)
    (hi : ∃ z : ℤ, r = (z : ℝ)) : ∃ a : ℕ, r = (a : ℝ) := by
  obtain ⟨z, hz⟩ := hi
  have hz0 : 0 ≤ z := by
    rw [hz] at hr
    exact_mod_cast hr
  refine ⟨z.toNat, ?_⟩
  calc
    r = (z : ℝ) := hz
    _ = (z.toNat : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]

/-- All the data of an integral tiling are nonnegative natural numbers. -/
theorem Tiling.exists_nat_data_of_integral (T : Tiling W H n)
    (hi : T.IsIntegral) :
    ∃ w h : ℕ, W = (w : ℝ) ∧ H = (h : ℝ) ∧
      ∀ i : Fin n, ∃ x y s : ℕ, (T.tile i).x = (x : ℝ) ∧
        (T.tile i).y = (y : ℝ) ∧ (T.tile i).side = (s : ℝ) := by
  obtain ⟨wz, hz, hwz, hhz, ht⟩ := hi
  obtain ⟨w, hw⟩ := exists_nat_eq_of_int_nonneg W T.width_pos.le ⟨wz, hwz⟩
  obtain ⟨h, hh⟩ := exists_nat_eq_of_int_nonneg H T.height_pos.le ⟨hz, hhz⟩
  refine ⟨w, h, hw, hh, ?_⟩
  intro i
  obtain ⟨xz, yz, sz, hxz, hyz, hsz⟩ := ht i
  obtain ⟨hx0, hy0, _, _⟩ := T.coord_bounds i
  obtain ⟨x, hx⟩ := exists_nat_eq_of_int_nonneg _ hx0 ⟨xz, hxz⟩
  obtain ⟨y, hy⟩ := exists_nat_eq_of_int_nonneg _ hy0 ⟨yz, hyz⟩
  obtain ⟨s, hs⟩ := exists_nat_eq_of_int_nonneg _ (T.tile i).side_pos.le ⟨sz, hsz⟩
  exact ⟨x, y, s, hx, hy, hs⟩

/-- Primitive dimensions lie between one and two to the power of the order. -/
theorem Tiling.primitive_dimensions_bounds (T : Tiling W H n)
    (hp : T.IsPrimitive) :
    1 ≤ W ∧ W ≤ ((2 ^ n : ℕ) : ℝ) ∧
    1 ≤ H ∧ H ≤ ((2 ^ n : ℕ) : ℝ) := by
  obtain ⟨w, h, hw, hh, _⟩ := T.exists_nat_data_of_integral hp.isIntegral
  have hwpos : 0 < w := by
    have hpos := T.width_pos
    rw [hw] at hpos
    exact_mod_cast hpos
  have hhpos : 0 < h := by
    have hpos := T.height_pos
    rw [hh] at hpos
    exact_mod_cast hpos
  have hwlo : 1 ≤ w := by omega
  have hhlo : 1 ≤ h := by omega
  have hwu : w ≤ 2 ^ n := (T.width_le_transpose_levelReducedDet hp hw).trans
    T.transpose.levelReducedDet_natAbs_le_two_pow
  have hhu : h ≤ 2 ^ n := (T.height_le_levelReducedDet hp hh).trans
    T.levelReducedDet_natAbs_le_two_pow
  rw [hw, hh]
  exact ⟨by exact_mod_cast hwlo, by exact_mod_cast hwu,
    by exact_mod_cast hhlo, by exact_mod_cast hhu⟩

/-- Primitive tile coordinates and sides satisfy the same exponential bound. -/
theorem Tiling.primitive_tile_bounds (T : Tiling W H n)
    (hp : T.IsPrimitive) (i : Fin n) :
    0 ≤ (T.tile i).x ∧ (T.tile i).x ≤ ((2 ^ n : ℕ) : ℝ) ∧
    0 ≤ (T.tile i).y ∧ (T.tile i).y ≤ ((2 ^ n : ℕ) : ℝ) ∧
    1 ≤ (T.tile i).side ∧ (T.tile i).side ≤ ((2 ^ n : ℕ) : ℝ) := by
  obtain ⟨_, hw, _, hh⟩ := T.primitive_dimensions_bounds hp
  obtain ⟨hx, hy, hright, htop⟩ := T.coord_bounds i
  obtain ⟨a, ha, _⟩ := hp
  have hspos := (T.tile i).side_pos
  have hap : 0 < a i := by
    rw [ha i] at hspos
    exact_mod_cast hspos
  have hal : 1 ≤ a i := by omega
  have hsl : 1 ≤ (T.tile i).side := by
    rw [ha i]
    exact_mod_cast hal
  exact ⟨hx, by linarith, hy, by linarith, hsl,
    (T.side_le_width i).trans hw⟩

/-- Bounded natural witnesses for all primitive tiling data. -/
theorem Tiling.exists_bounded_nat_data (T : Tiling W H n)
    (hp : T.IsPrimitive) :
    ∃ w h : ℕ, W = (w : ℝ) ∧ H = (h : ℝ) ∧
      w ≤ 2 ^ n ∧ h ≤ 2 ^ n ∧
      ∀ i : Fin n, ∃ x y s : ℕ, (T.tile i).x = (x : ℝ) ∧
        (T.tile i).y = (y : ℝ) ∧ (T.tile i).side = (s : ℝ) ∧
        x ≤ 2 ^ n ∧ y ≤ 2 ^ n ∧ s ≤ 2 ^ n := by
  obtain ⟨w, h, hw, hh, ht⟩ := T.exists_nat_data_of_integral hp.isIntegral
  obtain ⟨_, hwu, _, hhu⟩ := T.primitive_dimensions_bounds hp
  rw [hw] at hwu
  rw [hh] at hhu
  refine ⟨w, h, hw, hh, by exact_mod_cast hwu, by exact_mod_cast hhu, ?_⟩
  intro i
  obtain ⟨x, y, s, hx, hy, hs⟩ := ht i
  obtain ⟨_, hxu, _, hyu, _, hsu⟩ := T.primitive_tile_bounds hp i
  rw [hx] at hxu
  rw [hy] at hyu
  rw [hs] at hsu
  exact ⟨x, y, s, hx, hy, hs, by exact_mod_cast hxu,
    by exact_mod_cast hyu, by exact_mod_cast hsu⟩

#print axioms Tiling.levelReducedDet_natAbs_le_two_pow
#print axioms Tiling.componentReducedDet_natAbs_le_two_pow
#print axioms Tiling.height_le_levelReducedDet
#print axioms Tiling.height_le_componentReducedDet
#print axioms Tiling.width_le_transpose_levelReducedDet
#print axioms Tiling.width_le_transpose_componentReducedDet
#print axioms exists_nat_eq_of_int_nonneg
#print axioms Tiling.exists_nat_data_of_integral
#print axioms Tiling.primitive_dimensions_bounds
#print axioms Tiling.primitive_tile_bounds
#print axioms Tiling.exists_bounded_nat_data

end Theorie.Pavages
