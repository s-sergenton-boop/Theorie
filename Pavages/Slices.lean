import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Pavages.Basic

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace Theorie.Pavages

/-- The horizontal line at height h meets the interior of tile i in height. -/
def Tiling.HorizontalActive {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (h : ℝ) (i : Fin n) : Prop :=
  (T.tile i).y < h ∧ h < (T.tile i).y + (T.tile i).side

/-- A regular height is not a horizontal boundary of any tile. -/
def Tiling.IsRegularHeight {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (h : ℝ) : Prop :=
  ∀ i : Fin n, h ≠ (T.tile i).y ∧ h ≠ (T.tile i).y + (T.tile i).side

/-- The closed horizontal interval of an active tile, or the empty set. -/
noncomputable def Tiling.horizontalClosed {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) : Set ℝ := by
  classical
  exact if T.HorizontalActive h i then
    Set.Icc (T.tile i).x ((T.tile i).x + (T.tile i).side) else ∅

/-- The open horizontal interval of an active tile, or the empty set. -/
noncomputable def Tiling.horizontalOpen {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) : Set ℝ := by
  classical
  exact if T.HorizontalActive h i then
    Set.Ioo (T.tile i).x ((T.tile i).x + (T.tile i).side) else ∅

/-- The length contributed by a tile to a regular horizontal section. -/
noncomputable def Tiling.horizontalLength {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) : ℝ := by
  classical
  exact if T.HorizontalActive h i then (T.tile i).side else 0

/-- The closed intervals of active tiles cover the whole horizontal section. -/
theorem Tiling.horizontal_cover {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (h : ℝ) (h0 : 0 ≤ h) (hH : h ≤ H) (hr : T.IsRegularHeight h) :
    Set.Icc 0 W = ⋃ i : Fin n, T.horizontalClosed h i := by
  classical
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    have hp : (x, h) ∈ rectangle W H := ⟨hx.1, hx.2, h0, hH⟩
    obtain ⟨i, hi⟩ := (T.cover _).mp hp
    change (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
      (T.tile i).y ≤ h ∧ h ≤ (T.tile i).y + (T.tile i).side at hi
    have ha : T.HorizontalActive h i :=
      ⟨lt_of_le_of_ne hi.2.2.1 (Ne.symm (hr i).1),
        lt_of_le_of_ne hi.2.2.2 (hr i).2⟩
    refine ⟨i, ?_⟩
    simpa only [horizontalClosed, ite_eq_left ha, Set.mem_Icc] using
      (And.intro hi.1 hi.2.1)
  · rintro ⟨i, hi⟩
    by_cases ha : T.HorizontalActive h i
    · have hx : (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side := by
        simpa only [horizontalClosed, ite_eq_left ha, Set.mem_Icc] using hi
      have hp : (x, h) ∈ (T.tile i).carrier :=
        ⟨hx.1, hx.2, ha.1.le, ha.2.le⟩
      have hb := T.tile_subset i hp
      exact ⟨hb.1, hb.2.1⟩
    · simp [horizontalClosed, ha] at hi

/-- Open section intervals of distinct tiles are disjoint. -/
theorem Tiling.horizontal_open_pairwise {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) :
    Pairwise (fun i j : Fin n => Disjoint (T.horizontalOpen h i) (T.horizontalOpen h j)) := by
  classical
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  by_cases hai : T.HorizontalActive h i
  · by_cases haj : T.HorizontalActive h j
    · have hxi : (T.tile i).x < x ∧ x < (T.tile i).x + (T.tile i).side := by
        simpa only [horizontalOpen, ite_eq_left hai, Set.mem_Ioo] using hi
      have hxj : (T.tile j).x < x ∧ x < (T.tile j).x + (T.tile j).side := by
        simpa only [horizontalOpen, ite_eq_left haj, Set.mem_Ioo] using hj
      have hpi : (x, h) ∈ (T.tile i).interior := ⟨hxi.1, hxi.2, hai.1, hai.2⟩
      have hpj : (x, h) ∈ (T.tile j).interior := ⟨hxj.1, hxj.2, haj.1, haj.2⟩
      exact Set.disjoint_left.mp (T.interiors_disjoint i j hij) hpi hpj
    · simp [horizontalOpen, haj] at hj
  · simp [horizontalOpen, hai] at hi

/-- Open section intervals are included in their closed counterparts. -/
theorem Tiling.horizontal_open_subset_closed {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) :
    T.horizontalOpen h i ⊆ T.horizontalClosed h i := by
  classical
  by_cases ha : T.HorizontalActive h i
  · intro x hx
    have hx' : (T.tile i).x < x ∧ x < (T.tile i).x + (T.tile i).side := by
      simpa only [horizontalOpen, ite_eq_left ha, Set.mem_Ioo] using hx
    simpa only [horizontalClosed, ite_eq_left ha, Set.mem_Icc] using
      (And.intro hx'.1.le hx'.2.le)
  · simp [horizontalOpen, horizontalClosed, ha]

/-- Open section intervals are measurable. -/
theorem Tiling.horizontal_open_measurable {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) :
    MeasurableSet (T.horizontalOpen h i) := by
  classical
  by_cases ha : T.HorizontalActive h i
  · simpa only [horizontalOpen, ite_eq_left ha] using
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (T.tile i).x ((T.tile i).x + (T.tile i).side)))
  · simp [horizontalOpen, ha]

/-- Each contribution to the section length is nonnegative. -/
theorem Tiling.horizontal_length_nonneg {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) : 0 ≤ T.horizontalLength h i := by
  classical
  by_cases ha : T.HorizontalActive h i
  · simpa only [horizontalLength, ite_eq_left ha] using (T.tile i).side_pos.le
  · simp [horizontalLength, ha]

/-- The measure of a closed section interval equals its length. -/
theorem Tiling.horizontal_volume_closed {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) :
    volume (T.horizontalClosed h i) = ENNReal.ofReal (T.horizontalLength h i) := by
  classical
  by_cases ha : T.HorizontalActive h i
  · have hx : (T.tile i).x + (T.tile i).side - (T.tile i).x = (T.tile i).side := by ring
    simp only [horizontalClosed, horizontalLength, ite_eq_left ha, Real.volume_Icc, hx]
  · simp [horizontalClosed, horizontalLength, ha]

/-- The measure of an open section interval equals its length. -/
theorem Tiling.horizontal_volume_open {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) :
    volume (T.horizontalOpen h i) = ENNReal.ofReal (T.horizontalLength h i) := by
  classical
  by_cases ha : T.HorizontalActive h i
  · have hx : (T.tile i).x + (T.tile i).side - (T.tile i).x = (T.tile i).side := by ring
    simp only [horizontalOpen, horizontalLength, ite_eq_left ha, Real.volume_Ioo, hx]
  · simp [horizontalOpen, horizontalLength, ha]

/-- The sum of the sides of tiles crossed at a regular height is the width. -/
theorem Tiling.horizontal_length_eq_sum {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (h0 : 0 ≤ h) (hH : h ≤ H)
    (hr : T.IsRegularHeight h) : W = ∑ i : Fin n, T.horizontalLength h i := by
  classical
  have hvol : volume (⋃ i : Fin n, T.horizontalOpen h i) =
      volume (⋃ i : Fin n, T.horizontalClosed h i) := by
    apply measure_iUnion_congr_of_subset
    · intro i
      exact T.horizontal_open_subset_closed h i
    · intro i
      exact le_of_eq (by rw [T.horizontal_volume_closed, T.horizontal_volume_open])
  have hadd : volume (⋃ i : Fin n, T.horizontalOpen h i) =
      ∑ i : Fin n, volume (T.horizontalOpen h i) := by
    rw [measure_iUnion (T.horizontal_open_pairwise h)
      (fun i => T.horizontal_open_measurable h i), tsum_fintype]
  have he : ENNReal.ofReal W = ∑ i : Fin n, ENNReal.ofReal (T.horizontalLength h i) := by
    calc
      ENNReal.ofReal W = volume (Set.Icc (0 : ℝ) W) := by rw [Real.volume_Icc, sub_zero]
      _ = volume (⋃ i : Fin n, T.horizontalClosed h i) := by rw [T.horizontal_cover h h0 hH hr]
      _ = volume (⋃ i : Fin n, T.horizontalOpen h i) := hvol.symm
      _ = ∑ i : Fin n, volume (T.horizontalOpen h i) := hadd
      _ = ∑ i : Fin n, ENNReal.ofReal (T.horizontalLength h i) := by
        simp only [T.horizontal_volume_open]
  have hnonneg : 0 ≤ ∑ i : Fin n, T.horizontalLength h i :=
    Finset.sum_nonneg (fun i _ => T.horizontal_length_nonneg h i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => T.horizontal_length_nonneg h i)] at he
  have hh := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal T.width_pos.le, ENNReal.toReal_ofReal hnonneg] at hh
  exact hh

#print axioms Tiling.horizontal_cover
#print axioms Tiling.horizontal_open_pairwise
#print axioms Tiling.horizontal_open_subset_closed
#print axioms Tiling.horizontal_open_measurable
#print axioms Tiling.horizontal_length_nonneg
#print axioms Tiling.horizontal_volume_closed
#print axioms Tiling.horizontal_volume_open
#print axioms Tiling.horizontal_length_eq_sum

end Theorie.Pavages
