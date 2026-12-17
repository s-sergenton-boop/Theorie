import Mathlib.Tactic.Linarith
import Pavages.Basic

namespace Theorie.Pavages

/-- Bounds on the lower and upper coordinates of each tile. -/
theorem Tiling.coord_bounds {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (i : Fin n) :
    0 ≤ (T.tile i).x ∧ 0 ≤ (T.tile i).y ∧
    (T.tile i).x + (T.tile i).side ≤ W ∧
    (T.tile i).y + (T.tile i).side ≤ H := by
  let a := T.tile i
  have hlo : (a.x, a.y) ∈ a.carrier := by
    change a.x ≤ a.x ∧ a.x ≤ a.x + a.side ∧
      a.y ≤ a.y ∧ a.y ≤ a.y + a.side
    exact ⟨le_rfl, by linarith [a.side_pos],
      le_rfl, by linarith [a.side_pos]⟩
  have hhi : (a.x + a.side, a.y + a.side) ∈ a.carrier := by
    change a.x ≤ a.x + a.side ∧ a.x + a.side ≤ a.x + a.side ∧
      a.y ≤ a.y + a.side ∧ a.y + a.side ≤ a.y + a.side
    exact ⟨by linarith [a.side_pos], le_rfl,
      by linarith [a.side_pos], le_rfl⟩
  have hl := T.tile_subset i hlo
  have hh := T.tile_subset i hhi
  change 0 ≤ a.x ∧ a.x ≤ W ∧ 0 ≤ a.y ∧ a.y ≤ H at hl
  change 0 ≤ a.x + a.side ∧ a.x + a.side ≤ W ∧
    0 ≤ a.y + a.side ∧ a.y + a.side ≤ H at hh
  exact ⟨hl.1, hl.2.2.1, hh.2.1, hh.2.2.2⟩

/-- The side of a tile is at most the rectangle width. -/
theorem Tiling.side_le_width {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (i : Fin n) : (T.tile i).side ≤ W := by
  obtain ⟨hx, _, hright, _⟩ := T.coord_bounds i
  linarith

/-- The side of a tile is at most the rectangle height. -/
theorem Tiling.side_le_height {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (i : Fin n) : (T.tile i).side ≤ H := by
  obtain ⟨_, hy, _, htop⟩ := T.coord_bounds i
  linarith

/-- The area of a tile is at most the rectangle area. -/
theorem Tiling.tile_area_le {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (i : Fin n) : (T.tile i).area ≤ W * H := by
  rw [Square.area, pow_two]
  exact mul_le_mul (T.side_le_width i) (T.side_le_height i)
    (T.tile i).side_pos.le T.width_pos.le

/-- Two overlapping open intervals share a point. -/
private theorem overlap_point (a b c d : ℝ)
    (hab : a < b) (hcd : c < d) (had : a < d) (hcb : c < b) :
    ∃ t : ℝ, a < t ∧ t < b ∧ c < t ∧ t < d := by
  have h : max a c < min b d := by
    exact lt_min_iff.mpr ⟨max_lt_iff.mpr ⟨hab, hcb⟩,
      max_lt_iff.mpr ⟨had, hcd⟩⟩
  refine ⟨(max a c + min b d) / 2, ?_, ?_, ?_, ?_⟩
  · linarith [le_max_left a c]
  · linarith [min_le_left b d]
  · linarith [le_max_right a c]
  · linarith [min_le_right b d]

/-- Distinct tiles are separated along at least one coordinate axis. -/
theorem Tiling.tiles_separated {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) {i j : Fin n} (hij : i ≠ j) :
    (T.tile i).x + (T.tile i).side ≤ (T.tile j).x ∨
    (T.tile j).x + (T.tile j).side ≤ (T.tile i).x ∨
    (T.tile i).y + (T.tile i).side ≤ (T.tile j).y ∨
    (T.tile j).y + (T.tile j).side ≤ (T.tile i).y := by
  let a := T.tile i
  let b := T.tile j
  change a.x + a.side ≤ b.x ∨ b.x + b.side ≤ a.x ∨
    a.y + a.side ≤ b.y ∨ b.y + b.side ≤ a.y
  by_contra h
  simp only [not_or, not_le] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨x, hax, hax', hbx, hbx'⟩ :=
    overlap_point a.x (a.x + a.side) b.x (b.x + b.side)
      (by linarith [a.side_pos]) (by linarith [b.side_pos]) h2 h1
  obtain ⟨y, hay, hay', hby, hby'⟩ :=
    overlap_point a.y (a.y + a.side) b.y (b.y + b.side)
      (by linarith [a.side_pos]) (by linarith [b.side_pos]) h4 h3
  have ha : (x, y) ∈ a.interior := ⟨hax, hax', hay, hay'⟩
  have hb : (x, y) ∈ b.interior := ⟨hbx, hbx', hby, hby'⟩
  exact Set.disjoint_left.mp (T.interiors_disjoint i j hij) ha hb

#print axioms Tiling.coord_bounds
#print axioms Tiling.side_le_width
#print axioms Tiling.side_le_height
#print axioms Tiling.tile_area_le
#print axioms Tiling.tiles_separated

end Theorie.Pavages
