import Mathlib.Tactic.Ring
import Pavages.Basic

namespace Theorie.Pavages

/-- Scaling about the origin by a strictly positive factor. -/
def Square.scale (s : Square) (c : ℝ) (hc : 0 < c) : Square where
  x := s.x * c
  y := s.y * c
  side := s.side * c
  side_pos := mul_pos s.side_pos hc

/-- Membership in a scaled rectangle is tested by inverse scaling. -/
theorem rectangle_mem_scale_iff (W H c : ℝ) (hc : 0 < c)
    (p : ℝ × ℝ) :
    p ∈ rectangle (W * c) (H * c) ↔
      (p.1 / c, p.2 / c) ∈ rectangle W H := by
  change (0 ≤ p.1 ∧ p.1 ≤ W * c ∧ 0 ≤ p.2 ∧ p.2 ≤ H * c) ↔
    (0 ≤ p.1 / c ∧ p.1 / c ≤ W ∧ 0 ≤ p.2 / c ∧ p.2 / c ≤ H)
  rw [le_div_iff₀ hc, div_le_iff₀ hc, le_div_iff₀ hc, div_le_iff₀ hc]
  simp only [zero_mul]

/-- Membership in a scaled square is tested by inverse scaling. -/
theorem Square.mem_scale_carrier_iff (s : Square) (c : ℝ) (hc : 0 < c)
    (p : ℝ × ℝ) :
    p ∈ (s.scale c hc).carrier ↔ (p.1 / c, p.2 / c) ∈ s.carrier := by
  change (s.x * c ≤ p.1 ∧ p.1 ≤ s.x * c + s.side * c ∧
      s.y * c ≤ p.2 ∧ p.2 ≤ s.y * c + s.side * c) ↔
    (s.x ≤ p.1 / c ∧ p.1 / c ≤ s.x + s.side ∧
      s.y ≤ p.2 / c ∧ p.2 / c ≤ s.y + s.side)
  rw [le_div_iff₀ hc, div_le_iff₀ hc, le_div_iff₀ hc, div_le_iff₀ hc]
  simp only [add_mul]

/-- Membership in the interior is preserved by positive scaling. -/
theorem Square.mem_scale_interior_iff (s : Square) (c : ℝ) (hc : 0 < c)
    (p : ℝ × ℝ) :
    p ∈ (s.scale c hc).interior ↔ (p.1 / c, p.2 / c) ∈ s.interior := by
  change (s.x * c < p.1 ∧ p.1 < s.x * c + s.side * c ∧
      s.y * c < p.2 ∧ p.2 < s.y * c + s.side * c) ↔
    (s.x < p.1 / c ∧ p.1 / c < s.x + s.side ∧
      s.y < p.2 / c ∧ p.2 / c < s.y + s.side)
  rw [lt_div_iff₀ hc, div_lt_iff₀ hc, lt_div_iff₀ hc, div_lt_iff₀ hc]
  simp only [add_mul]

/-- Scaling a square multiplies its area by the square of the factor. -/
theorem Square.scale_area (s : Square) (c : ℝ) (hc : 0 < c) :
    (s.scale c hc).area = s.area * c ^ 2 := by
  change (s.side * c) ^ 2 = s.side ^ 2 * c ^ 2
  ring

/-- A positive scaling of a tiling is again a tiling of the same order. -/
def Tiling.scale {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (c : ℝ) (hc : 0 < c) : Tiling (W * c) (H * c) n where
  width_pos := mul_pos T.width_pos hc
  height_pos := mul_pos T.height_pos hc
  tile := fun i => (T.tile i).scale c hc
  interiors_disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact Set.disjoint_left.mp (T.interiors_disjoint i j hij)
      (((T.tile i).mem_scale_interior_iff c hc p).mp hi)
      (((T.tile j).mem_scale_interior_iff c hc p).mp hj)
  cover := by
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := (T.cover _).mp ((rectangle_mem_scale_iff W H c hc p).mp hp)
      exact ⟨i, ((T.tile i).mem_scale_carrier_iff c hc p).mpr hi⟩
    · rintro ⟨i, hi⟩
      exact (rectangle_mem_scale_iff W H c hc p).mpr
        ((T.cover _).mpr ⟨i, ((T.tile i).mem_scale_carrier_iff c hc p).mp hi⟩)

/-- The side of a scaled tile is multiplied by the scale factor. -/
theorem Tiling.scale_side {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (c : ℝ) (hc : 0 < c) (i : Fin n) :
    ((T.scale c hc).tile i).side = (T.tile i).side * c := rfl

/-- Positive scaling preserves and reflects perfection. -/
theorem Tiling.scale_isPerfect_iff {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (c : ℝ) (hc : 0 < c) : (T.scale c hc).IsPerfect ↔ T.IsPerfect := by
  constructor
  · intro h i j hij
    apply h
    change (T.tile i).side * c = (T.tile j).side * c
    change (T.tile i).side = (T.tile j).side at hij
    exact congrArg (fun x : ℝ => x * c) hij
  · intro h i j hij
    apply h
    change (T.tile i).side * c = (T.tile j).side * c at hij
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hg
    · exact (ne_of_lt (mul_lt_mul_of_pos_right hl hc)) hij
    · exact (ne_of_gt (mul_lt_mul_of_pos_right hg hc)) hij

#print axioms rectangle_mem_scale_iff
#print axioms Square.mem_scale_carrier_iff
#print axioms Square.mem_scale_interior_iff
#print axioms Square.scale_area
#print axioms Tiling.scale
#print axioms Tiling.scale_side
#print axioms Tiling.scale_isPerfect_iff

end Theorie.Pavages
