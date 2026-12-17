import Pavages.Reindex
import Pavages.Transpose

/-! # Reflections and quarter turns of squared rectangles -/
namespace Theorie.Pavages

variable {W H : ℝ} {n : ℕ}

/-- Reflection in the line x = W / 2. -/
def Square.reflectX (s : Square) (W : ℝ) : Square where
  x := W - s.x - s.side
  y := s.y
  side := s.side
  side_pos := s.side_pos

/-- Reflection preserves the ambient rectangle. -/
theorem rectangle_mem_reflectX_iff (W H : ℝ) (p : ℝ × ℝ) :
    p ∈ rectangle W H ↔ (W - p.1, p.2) ∈ rectangle W H := by
  change (0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ H) ↔
    (0 ≤ W - p.1 ∧ W - p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ H)
  constructor <;> rintro ⟨ha, hb, hc, hd⟩ <;> exact ⟨by linarith, by linarith, hc, hd⟩

/-- Membership in the reflected closed square. -/
theorem Square.mem_reflectX_carrier_iff (s : Square) (W : ℝ) (p : ℝ × ℝ) :
    p ∈ (s.reflectX W).carrier ↔ (W - p.1, p.2) ∈ s.carrier := by
  change (W - s.x - s.side ≤ p.1 ∧ p.1 ≤ W - s.x - s.side + s.side ∧
      s.y ≤ p.2 ∧ p.2 ≤ s.y + s.side) ↔
    (s.x ≤ W - p.1 ∧ W - p.1 ≤ s.x + s.side ∧ s.y ≤ p.2 ∧ p.2 ≤ s.y + s.side)
  constructor <;> rintro ⟨ha, hb, hc, hd⟩ <;> exact ⟨by linarith, by linarith, hc, hd⟩

/-- Membership in the reflected open square. -/
theorem Square.mem_reflectX_interior_iff (s : Square) (W : ℝ) (p : ℝ × ℝ) :
    p ∈ (s.reflectX W).interior ↔ (W - p.1, p.2) ∈ s.interior := by
  change (W - s.x - s.side < p.1 ∧ p.1 < W - s.x - s.side + s.side ∧
      s.y < p.2 ∧ p.2 < s.y + s.side) ↔
    (s.x < W - p.1 ∧ W - p.1 < s.x + s.side ∧ s.y < p.2 ∧ p.2 < s.y + s.side)
  constructor <;> rintro ⟨ha, hb, hc, hd⟩ <;> exact ⟨by linarith, by linarith, hc, hd⟩

/-- The reflection of a tiling about its vertical midline. -/
def Tiling.reflectX (T : Tiling W H n) : Tiling W H n where
  width_pos := T.width_pos
  height_pos := T.height_pos
  tile := fun i => (T.tile i).reflectX W
  interiors_disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact Set.disjoint_left.mp (T.interiors_disjoint i j hij)
      (((T.tile i).mem_reflectX_interior_iff W p).mp hi)
      (((T.tile j).mem_reflectX_interior_iff W p).mp hj)
  cover := by
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := (T.cover _).mp ((rectangle_mem_reflectX_iff W H p).mp hp)
      exact ⟨i, ((T.tile i).mem_reflectX_carrier_iff W p).mpr hi⟩
    · rintro ⟨i, hi⟩
      exact (rectangle_mem_reflectX_iff W H p).mpr
        ((T.cover _).mpr ⟨i, ((T.tile i).mem_reflectX_carrier_iff W p).mp hi⟩)

/-- Reflection about the horizontal midline, by conjugating with transpose. -/
def Tiling.reflectY (T : Tiling W H n) : Tiling W H n :=
  T.transpose.reflectX.transpose

/-- Counterclockwise quarter-turn, with the new lower-left corner at zero. -/
def Tiling.rotate90 (T : Tiling W H n) : Tiling H W n :=
  T.transpose.reflectX

/-- A half-turn, with the lower-left corner at zero. -/
def Tiling.rotate180 (T : Tiling W H n) : Tiling W H n :=
  T.reflectX.reflectY

/-- Clockwise quarter-turn. -/
def Tiling.rotate270 (T : Tiling W H n) : Tiling H W n :=
  T.reflectX.transpose

/-- Reflection about the other diagonal in the square case. -/
def Tiling.antiTranspose (T : Tiling W H n) : Tiling H W n :=
  T.rotate180.transpose

/-- All these operations preserve side lengths, so perfection and primitivity
are definitionally invariant. -/
theorem Tiling.reflectX_isPerfect_iff (T : Tiling W H n) :
    T.reflectX.IsPerfect ↔ T.IsPerfect := Iff.rfl

theorem Tiling.reflectY_isPerfect_iff (T : Tiling W H n) :
    T.reflectY.IsPerfect ↔ T.IsPerfect := Iff.rfl

theorem Tiling.rotate90_isPerfect_iff (T : Tiling W H n) :
    T.rotate90.IsPerfect ↔ T.IsPerfect := Iff.rfl

theorem Tiling.rotate180_isPerfect_iff (T : Tiling W H n) :
    T.rotate180.IsPerfect ↔ T.IsPerfect := Iff.rfl

theorem Tiling.rotate270_isPerfect_iff (T : Tiling W H n) :
    T.rotate270.IsPerfect ↔ T.IsPerfect := Iff.rfl

theorem Tiling.antiTranspose_isPerfect_iff (T : Tiling W H n) :
    T.antiTranspose.IsPerfect ↔ T.IsPerfect := Iff.rfl

theorem Tiling.transpose_isPrimitive_iff (T : Tiling W H n) :
    T.transpose.IsPrimitive ↔ T.IsPrimitive := Iff.rfl

theorem Tiling.reflectX_isPrimitive_iff (T : Tiling W H n) :
    T.reflectX.IsPrimitive ↔ T.IsPrimitive := Iff.rfl

theorem Tiling.reflectY_isPrimitive_iff (T : Tiling W H n) :
    T.reflectY.IsPrimitive ↔ T.IsPrimitive := Iff.rfl

theorem Tiling.rotate90_isPrimitive_iff (T : Tiling W H n) :
    T.rotate90.IsPrimitive ↔ T.IsPrimitive := Iff.rfl

theorem Tiling.rotate180_isPrimitive_iff (T : Tiling W H n) :
    T.rotate180.IsPrimitive ↔ T.IsPrimitive := Iff.rfl

theorem Tiling.rotate270_isPrimitive_iff (T : Tiling W H n) :
    T.rotate270.IsPrimitive ↔ T.IsPrimitive := Iff.rfl

theorem Tiling.antiTranspose_isPrimitive_iff (T : Tiling W H n) :
    T.antiTranspose.IsPrimitive ↔ T.IsPrimitive := Iff.rfl

/-- The coordinates of a counterclockwise quarter-turn. -/
theorem Tiling.rotate90_coords (T : Tiling W H n) (i : Fin n) :
    (T.rotate90.tile i).x = H - (T.tile i).y - (T.tile i).side ∧
    (T.rotate90.tile i).y = (T.tile i).x ∧
    (T.rotate90.tile i).side = (T.tile i).side := ⟨rfl, rfl, rfl⟩

#print axioms Square.reflectX
#print axioms rectangle_mem_reflectX_iff
#print axioms Square.mem_reflectX_carrier_iff
#print axioms Square.mem_reflectX_interior_iff
#print axioms Tiling.reflectX
#print axioms Tiling.reflectY
#print axioms Tiling.rotate90
#print axioms Tiling.rotate180
#print axioms Tiling.rotate270
#print axioms Tiling.antiTranspose
#print axioms Tiling.reflectX_isPerfect_iff
#print axioms Tiling.reflectY_isPerfect_iff
#print axioms Tiling.rotate90_isPerfect_iff
#print axioms Tiling.rotate180_isPerfect_iff
#print axioms Tiling.rotate270_isPerfect_iff
#print axioms Tiling.antiTranspose_isPerfect_iff
#print axioms Tiling.transpose_isPrimitive_iff
#print axioms Tiling.reflectX_isPrimitive_iff
#print axioms Tiling.reflectY_isPrimitive_iff
#print axioms Tiling.rotate90_isPrimitive_iff
#print axioms Tiling.rotate180_isPrimitive_iff
#print axioms Tiling.rotate270_isPrimitive_iff
#print axioms Tiling.antiTranspose_isPrimitive_iff
#print axioms Tiling.rotate90_coords

end Theorie.Pavages
