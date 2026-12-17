import Interfaces.LevelOrderBounds
import Reseaux.TriangleExclusion

namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ}

theorem Tiling.eight_le_order_of_perfect (T : Tiling W H n)
    (h : T.IsPerfect) (hn : 1 < n) : 8 ≤ n := by
  simpa only [Fintype.card_fin] using T.levelNetwork.eight_le_card_of_one_lt
    T.bottomLevel T.topLevel (Tiling.levelPotential (T := T)) T.level_harmonic_off_poles
    T.level_current_ne_zero (T.level_abs_current_injective h)
    (by simpa only [Fintype.card_fin] using hn)

end Theorie.Pavages

#print axioms Theorie.Pavages.Tiling.eight_le_order_of_perfect
