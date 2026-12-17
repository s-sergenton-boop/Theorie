import Mathlib.Data.Fintype.Card
import Pavages.Basic

/-! # Simple and compound squared rectangles -/
namespace Theorie.Pavages

/-- An axis-aligned rectangle whose lower-left corner need not be the origin. -/
def translatedRectangle (x y w h : ℝ) : Set (ℝ × ℝ) :=
  {p | x ≤ p.1 ∧ p.1 ≤ x + w ∧ y ≤ p.2 ∧ p.2 ≤ y + h}

variable {W H : ℝ} {n : ℕ}

/-- A compound tiling has a proper rectangular subfamily containing at least
 two squares. Single tiles and the entire family are excluded. -/
def Tiling.IsComposite (T : Tiling W H n) : Prop :=
  ∃ s : Finset (Fin n), 1 < s.card ∧ s ⊂ Finset.univ ∧
    ∃ x y w h : ℝ, 0 < w ∧ 0 < h ∧
      (⋃ i ∈ s, (T.tile i).carrier) = translatedRectangle x y w h

/-- A simple tiling has no nontrivial proper rectangular subfamily. -/
def Tiling.IsSimple (T : Tiling W H n) : Prop := ¬ T.IsComposite

/-- A compound tiling must contain at least three squares. -/
theorem Tiling.order_ge_three_of_composite (T : Tiling W H n)
    (h : T.IsComposite) : 3 ≤ n := by
  obtain ⟨s, hs, hp, _⟩ := h
  have hlt : s.card < n := by
    simpa using (Finset.card_lt_card hp)
  omega

/-- Every tiling of order at most two is simple. -/
theorem Tiling.isSimple_of_order_le_two (T : Tiling W H n) (hn : n ≤ 2) :
    T.IsSimple := by
  intro h
  have := T.order_ge_three_of_composite h
  omega

#print axioms translatedRectangle
#print axioms Tiling.IsComposite
#print axioms Tiling.IsSimple
#print axioms Tiling.order_ge_three_of_composite
#print axioms Tiling.isSimple_of_order_le_two

end Theorie.Pavages
