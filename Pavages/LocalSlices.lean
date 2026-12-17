import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.CompletePartialOrder
import Pavages.CriticalLevels

/-! # Horizontal sections restricted to a measurable set of abscissae

The restricted length of each tile is independent of the height.
Compare two nearby regular heights using those same weights.
-/

open Set MeasureTheory
open scoped ENNReal Classical
namespace Theorie.Pavages

variable {W H : ℝ} {n : ℕ}

/-- Length of the part of the horizontal projection of a square lying in J. -/
noncomputable def Square.widthIn (s : Square) (J : Set ℝ) : ℝ :=
  volume.real (Icc s.x (s.x + s.side) ∩ J)

theorem Square.widthIn_of_subset (s : Square) {J : Set ℝ}
    (hs : Icc s.x (s.x + s.side) ⊆ J) : s.widthIn J = s.side := by
  rw [Square.widthIn, inter_eq_left.mpr hs,
    Real.volume_real_Icc_of_le (le_add_of_nonneg_right s.side_pos.le)]
  ring

theorem Square.widthIn_of_disjoint (s : Square) {J : Set ℝ}
    (hs : Disjoint (Icc s.x (s.x + s.side)) J) : s.widthIn J = 0 := by
  rw [Square.widthIn, Set.disjoint_iff_inter_eq_empty.mp hs, measureReal_empty]

/-- At a regular height the active widths restricted to J add up to its measure. -/
theorem Tiling.horizontal_sum_in (T : Tiling W H n)
    {J : Set ℝ} (hm : MeasurableSet J) (hj : J ⊆ Icc 0 W)
    (h : ℝ) (h0 : 0 ≤ h) (hH : h ≤ H) (hr : T.IsRegularHeight h) :
    (∑ i : Fin n, if T.HorizontalActive h i then (T.tile i).widthIn J else 0)
      = volume.real J := by
  let U := fun i : Fin n => T.horizontalOpen h i ∩ J
  let F := fun i : Fin n => T.horizontalClosed h i ∩ J
  have hsub (i : Fin n) : U i ⊆ F i :=
    fun _ hx => ⟨T.horizontal_open_subset_closed h i hx.1, hx.2⟩
  have he (i : Fin n) : volume (U i) = volume (F i) := by
    by_cases ha : T.HorizontalActive h i
    · simp only [U, F, Tiling.horizontalOpen, Tiling.horizontalClosed, if_pos ha]
      apply measure_congr
      exact ae_eq_set_inter Ioo_ae_eq_Icc (Filter.EventuallyEq.rfl)
    · simp [U, F, Tiling.horizontalOpen, Tiling.horizontalClosed, ha]
  have hcover : (⋃ i, F i) = J := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.2
    · intro hx
      have hw := hj hx
      rw [T.horizontal_cover h h0 hH hr] at hw
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
      exact ⟨i, hi, hx⟩
  have hv : volume (⋃ i, U i) = volume J := by
    calc
      _ = volume (⋃ i, F i) :=
        measure_iUnion_congr_of_subset hsub (fun i => (he i).ge)
      _ = _ := by rw [hcover]
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    exact (T.horizontal_open_pairwise h hij).mono inter_subset_left inter_subset_left
  have hfin (i : Fin n) : volume (U i) ≠ ∞ := by
    have hu : U i ⊆ Icc (0 : ℝ) W := fun _ hx => hj hx.2
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hu)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  calc
    _ = ∑ i : Fin n, volume.real (U i) := by
      apply Finset.sum_congr rfl
      intro i _
      have hreal : volume.real (U i) = volume.real (F i) :=
        congrArg ENNReal.toReal (he i)
      rw [hreal]
      by_cases ha : T.HorizontalActive h i <;>
        simp [F, Tiling.horizontalClosed, ha, Square.widthIn]
    _ = volume.real (⋃ i, U i) :=
      (measureReal_iUnion_fintype (μ := volume) (f := U) hd
        (fun i => (T.horizontal_open_measurable h i).inter hm) hfin).symm
    _ = volume.real J := congrArg ENNReal.toReal hv

/-- Interval form, including the case p = q. -/
theorem Tiling.horizontal_sum_Icc (T : Tiling W H n)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ W)
    (h : ℝ) (h0 : 0 ≤ h) (hH : h ≤ H) (hr : T.IsRegularHeight h) :
    (∑ i : Fin n, if T.HorizontalActive h i then
      (T.tile i).widthIn (Icc p q) else 0) = q - p := by
  have hj : Icc p q ⊆ Icc (0 : ℝ) W :=
    fun _ hx => ⟨hp.trans hx.1, hx.2.trans hq⟩
  exact (T.horizontal_sum_in measurableSet_Icc hj h h0 hH hr).trans
    (Real.volume_real_Icc_of_le hpq)

private theorem local_balance_term (y z w h : ℝ) (hyz : y < z) :
    (if y < h ∧ h ≤ z then w else 0) + (if y = h then w else 0) =
    (if y ≤ h ∧ h < z then w else 0) + (if z = h then w else 0) := by
  by_cases hy : y = h
  · subst y
    simp [hyz, hyz.le, hyz.ne']
  by_cases hz : z = h
  · subst z
    simp [hyz, hyz.le, hyz.ne]
  have h1 : y ≤ h ↔ y < h := le_iff_lt_or_eq.trans (or_iff_left hy)
  have h2 : h ≤ z ↔ h < z := le_iff_lt_or_eq.trans (or_iff_left (Ne.symm hz))
  simp only [hy, hz, if_false, h1, h2]

/-- At every interior height the upper and lower sides have equal total
length inside J, even if several components share this height. -/
theorem Tiling.level_balance_in (T : Tiling W H n)
    {J : Set ℝ} (hm : MeasurableSet J) (hj : J ⊆ Icc 0 W)
    (h : ℝ) (h0 : 0 < h) (hH : h < H) :
    (∑ i : Fin n, if (T.tile i).y + (T.tile i).side = h then
      (T.tile i).widthIn J else 0) =
    ∑ i : Fin n, if (T.tile i).y = h then (T.tile i).widthIn J else 0 := by
  obtain ⟨a, b, ha0, hah, hhb, hbH, har, hbr, ha, hb⟩ :=
    T.exists_regular_neighbors h h0 hH
  have hA := T.horizontal_sum_in hm hj a ha0 (hah.trans hH).le har
  have hB := T.horizontal_sum_in hm hj b (h0.trans hhb).le hbH hbr
  let w := fun i : Fin n => (T.tile i).widthIn J
  have heq : (∑ i : Fin n, ((if T.HorizontalActive a i then w i else 0) +
      (if (T.tile i).y = h then w i else 0))) =
      ∑ i : Fin n, ((if T.HorizontalActive b i then w i else 0) +
      (if (T.tile i).y + (T.tile i).side = h then w i else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [ha i, hb i]
    exact local_balance_term _ _ _ _ (lt_add_of_pos_right _ (T.tile i).side_pos)
  simp only [Finset.sum_add_distrib, w, hA, hB] at heq
  exact (add_left_cancel heq).symm

#print axioms Square.widthIn
#print axioms Square.widthIn_of_subset
#print axioms Square.widthIn_of_disjoint
#print axioms Tiling.horizontal_sum_in
#print axioms Tiling.horizontal_sum_Icc
#print axioms Tiling.level_balance_in

end Theorie.Pavages
