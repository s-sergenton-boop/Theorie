import Interfaces.LevelSupport
import Reseaux.SupportSymmetry

/-! # Edge rigidity of the level graph of a perfect tiling -/

namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- An automorphism preserving the pair of poles fixes every unordered edge. -/
theorem Tiling.levelSupport_edge_fixed (h : T.IsPerfect)
    (σ : T.levelSupport ≃g T.levelSupport)
    (hp : (σ T.bottomLevel = T.bottomLevel ∧ σ T.topLevel = T.topLevel) ∨
      (σ T.bottomLevel = T.topLevel ∧ σ T.topLevel = T.bottomLevel))
    (x y : T.Level) (hxy : T.levelSupport.Adj x y) :
    s(σ x, σ y) = s(x, y) := by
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
  have fixEdge := T.levelNetwork.edgePair_fixed_of_supportIso T.levelNetwork_no_loop σ
    T.bottomLevel T.topLevel (Tiling.levelPotential (T := T)) hu hi hp
  change T.levelNetwork.Adj x y at hxy
  rcases hxy with ⟨i, ht, hh⟩ | ⟨i, ht, hh⟩
  · rw [← ht, ← hh]
    exact fixEdge i
  · rw [← ht, ← hh]
    exact Sym2.eq_swap.trans ((fixEdge i).trans Sym2.eq_swap)

end Theorie.Pavages

#print axioms Theorie.Pavages.Tiling.levelSupport_edge_fixed
