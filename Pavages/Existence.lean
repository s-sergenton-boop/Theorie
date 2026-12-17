import Exemples.Rectangle32x33.Example32x33

/-! # Existence of non-square perfect squared rectangles -/
namespace Theorie.Pavages

/-- There is a non-square, nontrivial perfect primitive squared rectangle. -/
theorem exists_nontrivial_perfect_nonsquare_rectangle :
    ∃ W H : ℝ, ∃ n : ℕ, W ≠ H ∧ 1 < n ∧ ∃ T : Tiling W H n,
      T.IsPerfect ∧ T.IsPrimitive := by
  exact ⟨32, 33, 9, by norm_num, by decide, exists_perfect_rectangle_order_nine⟩

#print axioms exists_nontrivial_perfect_nonsquare_rectangle

end Theorie.Pavages
