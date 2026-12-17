import Pavages.Basic

/-! # Reflection in the diagonal -/
namespace Theorie.Pavages

/-- Exchange the two coordinates of a square. -/
def Square.transpose (s : Square) : Square where
  x := s.y
  y := s.x
  side := s.side
  side_pos := s.side_pos

theorem rectangle_mem_swap_iff (W H : ℝ) (p : ℝ × ℝ) :
    p ∈ rectangle H W ↔ (p.2, p.1) ∈ rectangle W H := by
  change (0 ≤ p.1 ∧ p.1 ≤ H ∧ 0 ≤ p.2 ∧ p.2 ≤ W) ↔
    (0 ≤ p.2 ∧ p.2 ≤ W ∧ 0 ≤ p.1 ∧ p.1 ≤ H)
  tauto

theorem Square.mem_transpose_carrier_iff (s : Square) (p : ℝ × ℝ) :
    p ∈ s.transpose.carrier ↔ (p.2, p.1) ∈ s.carrier := by
  change (s.y ≤ p.1 ∧ p.1 ≤ s.y + s.side ∧ s.x ≤ p.2 ∧ p.2 ≤ s.x + s.side) ↔
    (s.x ≤ p.2 ∧ p.2 ≤ s.x + s.side ∧ s.y ≤ p.1 ∧ p.1 ≤ s.y + s.side)
  tauto

theorem Square.mem_transpose_interior_iff (s : Square) (p : ℝ × ℝ) :
    p ∈ s.transpose.interior ↔ (p.2, p.1) ∈ s.interior := by
  change (s.y < p.1 ∧ p.1 < s.y + s.side ∧ s.x < p.2 ∧ p.2 < s.x + s.side) ↔
    (s.x < p.2 ∧ p.2 < s.x + s.side ∧ s.y < p.1 ∧ p.1 < s.y + s.side)
  tauto

/-- Reflection in the diagonal preserves tilings. -/
def Tiling.transpose {W H : ℝ} {n : ℕ} (T : Tiling W H n) : Tiling H W n where
  width_pos := T.height_pos
  height_pos := T.width_pos
  tile := fun i => (T.tile i).transpose
  interiors_disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact Set.disjoint_left.mp (T.interiors_disjoint i j hij)
      (((T.tile i).mem_transpose_interior_iff p).mp hi)
      (((T.tile j).mem_transpose_interior_iff p).mp hj)
  cover := by
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := (T.cover _).mp ((rectangle_mem_swap_iff W H p).mp hp)
      exact ⟨i, ((T.tile i).mem_transpose_carrier_iff p).mpr hi⟩
    · rintro ⟨i, hi⟩
      exact (rectangle_mem_swap_iff W H p).mpr
        ((T.cover _).mpr ⟨i, ((T.tile i).mem_transpose_carrier_iff p).mp hi⟩)

theorem Tiling.transpose_isPerfect_iff {W H : ℝ} {n : ℕ} (T : Tiling W H n) :
    T.transpose.IsPerfect ↔ T.IsPerfect := Iff.rfl

#print axioms Square.transpose
#print axioms rectangle_mem_swap_iff
#print axioms Square.mem_transpose_carrier_iff
#print axioms Square.mem_transpose_interior_iff
#print axioms Tiling.transpose
#print axioms Tiling.transpose_isPerfect_iff

end Theorie.Pavages
