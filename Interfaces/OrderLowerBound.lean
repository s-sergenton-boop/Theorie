import Interfaces.LevelNetwork
import Reseaux.InteriorCount

/-! # A first lower bound for nontrivial perfect tilings -/

namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ}

/-- The degree count already excludes orders two through four. -/
theorem Tiling.five_le_order_of_perfect (T : Tiling W H n)
    (h : T.IsPerfect) (hn : 1 < n) : 5 ≤ n := by
  have hu : ∀ v : T.Level, v ∉ ({T.bottomLevel, T.topLevel} : Set T.Level) →
      T.levelNetwork.divergence (Tiling.levelPotential (T := T)) v = 0 := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have hb := T.level_bounds v
    have h0 : v.val ≠ 0 := fun he => hv (Or.inl (Subtype.ext he))
    have hH : v.val ≠ H := fun he => hv (Or.inr (Subtype.ext he))
    exact T.levelNetwork_kirchhoff v (lt_of_le_of_ne hb.1 h0.symm) (lt_of_le_of_ne hb.2 hH)
  have hi : Function.Injective (fun i =>
      |T.levelNetwork.current (Tiling.levelPotential (T := T)) i|) := by
    intro i j hij
    change |T.levelNetwork.current (Tiling.levelPotential (T := T)) i| =
      |T.levelNetwork.current (Tiling.levelPotential (T := T)) j| at hij
    rw [T.levelNetwork_current, T.levelNetwork_current, abs_of_pos (T.tile i).side_pos,
      abs_of_pos (T.tile j).side_pos] at hij
    exact h hij
  have hnz : ∀ i, T.levelNetwork.current (Tiling.levelPotential (T := T)) i ≠ 0 := by
    intro i
    rw [T.levelNetwork_current]
    exact (T.tile i).side_pos.ne'
  simpa only [Fintype.card_fin] using T.levelNetwork.five_le_card_of_one_lt
    T.bottomLevel T.topLevel (Tiling.levelPotential (T := T)) hu hnz hi
    (by simpa only [Fintype.card_fin] using hn)

end Theorie.Pavages

#print axioms Theorie.Pavages.Tiling.five_le_order_of_perfect
