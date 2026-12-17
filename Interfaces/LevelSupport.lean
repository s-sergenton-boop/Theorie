import Interfaces.LevelDirichlet
import Graphes.SimpleSupport

/-! # Simple support of the network of heights -/

namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- This graph may identify tiles in an imperfect tiling. -/
noncomputable def Tiling.levelSupport : SimpleGraph T.Level :=
  T.levelNetwork.simpleSupport T.levelNetwork_no_loop

theorem Tiling.levelSupport_reaches_bottom (v : T.Level) :
    T.levelSupport.Reachable v T.bottomLevel :=
  (T.levelNetwork.simpleSupport_reachable T.levelNetwork_no_loop v T.bottomLevel).mpr
    (T.levelNetwork_reaches_bottom v)

theorem Tiling.level_edgePair_injective (h : T.IsPerfect) :
    Function.Injective T.levelNetwork.edgePair := by
  apply T.levelNetwork.edgePair_injective_of_abs_current
    (u := Tiling.levelPotential (T := T))
  intro i j hij
  change |T.levelNetwork.current (Tiling.levelPotential (T := T)) i| =
    |T.levelNetwork.current (Tiling.levelPotential (T := T)) j| at hij
  rw [T.levelNetwork_current, T.levelNetwork_current, abs_of_pos (T.tile i).side_pos,
    abs_of_pos (T.tile j).side_pos] at hij
  exact h hij

/-- The order equals the number of simple edges for a perfect tiling. -/
theorem Tiling.card_levelSupport_edgeSet (h : T.IsPerfect) :
    Nat.card T.levelSupport.edgeSet = n := by
  have e : Fin n ≃ T.levelSupport.edgeSet :=
    T.levelNetwork.supportEdgeEquiv T.levelNetwork_no_loop (T.level_edgePair_injective h)
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

end Theorie.Pavages

#print axioms Theorie.Pavages.Tiling.levelSupport
#print axioms Theorie.Pavages.Tiling.levelSupport_reaches_bottom
#print axioms Theorie.Pavages.Tiling.level_edgePair_injective
#print axioms Theorie.Pavages.Tiling.card_levelSupport_edgeSet
