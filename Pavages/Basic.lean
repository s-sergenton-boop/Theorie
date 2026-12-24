import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.BooleanAlgebra

namespace Theorie.Pavages

/-- A closed rectangle with lower-left corner at the origin. -/
def rectangle (W H : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ W ∧
       0 ≤ p.2 ∧ p.2 ≤ H}

/-- An axis-aligned square of positive side length. -/
structure Square where
  x : ℝ
  y : ℝ
  side : ℝ
  side_pos : 0 < side

/-- The closed region occupied by a square. -/
def Square.carrier (s : Square) : Set (ℝ × ℝ) :=
  {p | s.x ≤ p.1 ∧ p.1 ≤ s.x + s.side ∧
       s.y ≤ p.2 ∧ p.2 ≤ s.y + s.side}

/-- The open interior of a square. -/
def Square.interior (s : Square) : Set (ℝ × ℝ) :=
  {p | s.x < p.1 ∧ p.1 < s.x + s.side ∧
       s.y < p.2 ∧ p.2 < s.y + s.side}

/-- The area of a square. -/
def Square.area (s : Square) : ℝ :=
  s.side ^ 2

/-- A finite tiling of a rectangle by squares. -/
structure Tiling (W H : ℝ) (n : ℕ) where
  width_pos : 0 < W
  height_pos : 0 < H
  tile : Fin n → Square
  interiors_disjoint :
    ∀ i j, i ≠ j →
      Disjoint (tile i).interior (tile j).interior
  cover :
    ∀ p : ℝ × ℝ,
      p ∈ rectangle W H ↔
        ∃ i : Fin n, p ∈ (tile i).carrier

/-- A tiling is perfect when all side lengths differ. -/
def Tiling.IsPerfect {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) : Prop :=
  Function.Injective (fun i => (T.tile i).side)

/-- Every square has strictly positive area. -/
theorem Square.area_pos (s : Square) :
    0 < s.area := by
  unfold Square.area
  exact pow_pos s.side_pos 2

/-- The interior of a square is contained in its carrier. -/
theorem Square.interior_subset_carrier (s : Square) :
    s.interior ⊆ s.carrier := by
  intro p hp
  change s.x < p.1 ∧ p.1 < s.x + s.side ∧
    s.y < p.2 ∧ p.2 < s.y + s.side at hp
  change s.x ≤ p.1 ∧ p.1 ≤ s.x + s.side ∧
    s.y ≤ p.2 ∧ p.2 ≤ s.y + s.side
  exact ⟨hp.1.le, hp.2.1.le,
    hp.2.2.1.le, hp.2.2.2.le⟩

/-- Every tile is contained in the tiled rectangle. -/
theorem Tiling.tile_subset {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (i : Fin n) :
    (T.tile i).carrier ⊆ rectangle W H := by
  intro p hp
  exact (T.cover p).2 ⟨i, hp⟩

/-- Distinct tiles of a perfect tiling have
    distinct side lengths. -/
theorem Tiling.side_ne {W H : ℝ} {n : ℕ}
    (T : Tiling W H n)
    (hT : T.IsPerfect)
    {i j : Fin n} (hij : i ≠ j) :
    (T.tile i).side ≠ (T.tile j).side := by
  intro h
  exact hij (hT h)

/-- Every tiling contains at least one square. -/
theorem Tiling.order_pos {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) :
    0 < n := by
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ rectangle W H := by
    change (0 : ℝ) ≤ 0 ∧ 0 ≤ W ∧ 0 ≤ 0 ∧ 0 ≤ H
    exact ⟨le_rfl, T.width_pos.le,
      le_rfl, T.height_pos.le⟩
  obtain ⟨i, _⟩ := (T.cover _).1 hp
  have hi := i.isLt
  omega

end Theorie.Pavages
