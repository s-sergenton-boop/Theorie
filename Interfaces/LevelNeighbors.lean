import Interfaces.LevelSupport
import Reseaux.NeighborSums

/-! # Interior vertices of a perfect tiling's level support -/

open scoped Classical BigOperators
namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

theorem Tiling.levelSupport_harmonic (h : T.IsPerfect) (v : T.Level)
    (h0 : 0 < v.val) (hH : v.val < H) :
    (∑ w ∈ T.levelSupport.neighborFinset v, (v.val - w.val)) = 0 := by
  exact (T.levelNetwork.divergence_eq_sum_neighbors T.levelNetwork_no_loop
    (T.level_edgePair_injective h) (Tiling.levelPotential (T := T)) v).symm.trans
      (T.levelNetwork_kirchhoff v h0 hH)

/-- The bound is for interior levels only. -/
theorem Tiling.three_le_levelSupport_degree (h : T.IsPerfect) (v : T.Level)
    (h0 : 0 < v.val) (hH : v.val < H) : 3 ≤ T.levelSupport.degree v := by
  have hb : T.bottomLevel ∉ ({v} : Set T.Level) := by
    intro he
    have hv : T.bottomLevel = v := he
    have hz : (0 : ℝ) = v.val := congrArg Subtype.val hv
    exact (ne_of_lt h0) hz
  have hd := T.levelNetwork.card_singleton_cut_eq_degree T.levelNetwork_no_loop
    (T.level_edgePair_injective h) v
  refine le_trans ?_ hd.le
  refine T.levelNetwork.three_le_card_cutEdges_of_current
    (u := Tiling.levelPotential (T := T)) (show v ∈ ({v} : Set T.Level) from rfl) hb
    (T.levelNetwork_reaches_bottom v) ?_ ?_ ?_
  · intro w hw
    have he : w = v := hw
    rw [he]
    exact T.levelNetwork_kirchhoff v h0 hH
  · intro i
    rw [T.levelNetwork_current]
    exact (T.tile i).side_pos.ne'
  · intro i j hij
    change |T.levelNetwork.current (Tiling.levelPotential (T := T)) i| =
      |T.levelNetwork.current (Tiling.levelPotential (T := T)) j| at hij
    rw [T.levelNetwork_current, T.levelNetwork_current, abs_of_pos (T.tile i).side_pos,
      abs_of_pos (T.tile j).side_pos] at hij
    exact h hij

end Theorie.Pavages

#print axioms Theorie.Pavages.Tiling.levelSupport_harmonic
#print axioms Theorie.Pavages.Tiling.three_le_levelSupport_degree
