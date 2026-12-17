import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Pavages.Basic

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace Theorie.Pavages

/-- Lebesgue measure of the tiled rectangle. -/
theorem rectangle_volume (W H : ℝ) (hW : 0 ≤ W) :
    volume (rectangle W H) = ENNReal.ofReal (W * H) := by
  have he : rectangle W H = Set.Icc 0 W ×ˢ Set.Icc 0 H := by
    ext p
    change (0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ H) ↔
      ((0 ≤ p.1 ∧ p.1 ≤ W) ∧ (0 ≤ p.2 ∧ p.2 ≤ H))
    tauto
  rw [he, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_mul hW]

/-- Lebesgue measure of a closed square. -/
theorem Square.volume_carrier (s : Square) :
    volume s.carrier = ENNReal.ofReal s.area := by
  have he : s.carrier = Set.Icc s.x (s.x + s.side) ×ˢ
      Set.Icc s.y (s.y + s.side) := by
    ext p
    change (s.x ≤ p.1 ∧ p.1 ≤ s.x + s.side ∧
        s.y ≤ p.2 ∧ p.2 ≤ s.y + s.side) ↔
      ((s.x ≤ p.1 ∧ p.1 ≤ s.x + s.side) ∧
        (s.y ≤ p.2 ∧ p.2 ≤ s.y + s.side))
    tauto
  rw [he, Measure.volume_eq_prod, Measure.prod_prod]
  have hx : s.x + s.side - s.x = s.side := by ring
  have hy : s.y + s.side - s.y = s.side := by ring
  simp only [Real.volume_Icc, hx, hy, Square.area, pow_two,
    ENNReal.ofReal_mul s.side_pos.le]

/-- Lebesgue measure of the open interior of a square. -/
theorem Square.volume_interior (s : Square) :
    volume s.interior = ENNReal.ofReal s.area := by
  have he : s.interior = Set.Ioo s.x (s.x + s.side) ×ˢ
      Set.Ioo s.y (s.y + s.side) := by
    ext p
    simp [Square.interior, and_assoc]
  rw [he, Measure.volume_eq_prod, Measure.prod_prod]
  have hx : s.x + s.side - s.x = s.side := by ring
  have hy : s.y + s.side - s.y = s.side := by ring
  simp only [Real.volume_Ioo, hx, hy, Square.area, pow_two,
    ENNReal.ofReal_mul s.side_pos.le]

/-- Each square interior is measurable. -/
theorem Square.measurableSet_interior (s : Square) :
    MeasurableSet s.interior := by
  have he : s.interior = Set.Ioo s.x (s.x + s.side) ×ˢ
      Set.Ioo s.y (s.y + s.side) := by
    ext p
    simp [Square.interior, and_assoc]
  rw [he]
  exact measurableSet_Ioo.prod measurableSet_Ioo

/-- A tiling covers exactly the closed rectangle. -/
theorem Tiling.rectangle_eq_iUnion {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) :
    rectangle W H = ⋃ i : Fin n, (T.tile i).carrier := by
  ext p
  rw [Set.mem_iUnion]
  exact T.cover p

/-- The area of the tiled rectangle is the sum of the tile areas. -/
theorem Tiling.area_eq_sum {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) : W * H = ∑ i : Fin n, (T.tile i).area := by
  classical
  have hvol : volume (⋃ i : Fin n, (T.tile i).interior) =
      volume (⋃ i : Fin n, (T.tile i).carrier) := by
    apply measure_iUnion_congr_of_subset
    · intro i
      exact (T.tile i).interior_subset_carrier
    · intro i
      exact le_of_eq (by rw [Square.volume_carrier, Square.volume_interior])
  have hd : Pairwise (fun i j : Fin n =>
      Disjoint (T.tile i).interior (T.tile j).interior) := by
    intro i j hij
    exact T.interiors_disjoint i j hij
  have hadd : volume (⋃ i : Fin n, (T.tile i).interior) =
      ∑ i : Fin n, volume (T.tile i).interior := by
    rw [measure_iUnion hd (fun i => (T.tile i).measurableSet_interior),
      tsum_fintype]
  have he : ENNReal.ofReal (W * H) =
      ∑ i : Fin n, ENNReal.ofReal (T.tile i).area := by
    calc
      ENNReal.ofReal (W * H) = volume (rectangle W H) :=
        (rectangle_volume W H T.width_pos.le).symm
      _ = volume (⋃ i : Fin n, (T.tile i).carrier) := by
        rw [T.rectangle_eq_iUnion]
      _ = volume (⋃ i : Fin n, (T.tile i).interior) := hvol.symm
      _ = ∑ i : Fin n, volume (T.tile i).interior := hadd
      _ = ∑ i : Fin n, ENNReal.ofReal (T.tile i).area := by
        simp only [Square.volume_interior]
  have hnonneg : 0 ≤ ∑ i : Fin n, (T.tile i).area :=
    Finset.sum_nonneg (fun i _ => (T.tile i).area_pos.le)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (T.tile i).area_pos.le)] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (mul_nonneg T.width_pos.le T.height_pos.le),
    ENNReal.toReal_ofReal hnonneg] at hr
  exact hr

#print axioms rectangle_volume
#print axioms Square.volume_carrier
#print axioms Square.volume_interior
#print axioms Square.measurableSet_interior
#print axioms Tiling.rectangle_eq_iUnion
#print axioms Tiling.area_eq_sum

end Theorie.Pavages
