import Interfaces.PrimitiveCurrentReduction
import Reseaux.ReductionDivisibility

/-! # Arithmetic divisibility for actual primitive tilings. -/

namespace Theorie.Pavages

open Theorie.Reseaux HorizontalSides

variable {W H : ℝ} {n : ℕ}

/-- The gcd of the primitive dimensions divides the full-current content
of the level network (B02 6.13). -/
theorem Tiling.primitive_level_dimensionGcd_dvd_currentReduction (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ)) :
    Nat.gcd w h ∣ T.levelNetwork.currentReduction T.topLevel T.bottomLevel := by
  classical
  have hne : T.topLevel ≠ T.bottomLevel := by
    intro he
    have hh' := congrArg Subtype.val he
    change H = 0 at hh'
    exact T.height_pos.ne' hh'
  let G := T.levelNetwork
  let m := G.currentReduction T.topLevel T.bottomLevel
  obtain ⟨ht, hf⟩ := T.primitive_level_counts_eq_currentReduction_mul_dimensions hp hw hh
  have hg := G.treeForestFactor_dvd_currentReduction_sq T.topLevel T.bottomLevel hne T.levelNetwork_reaches_bottom
  change Nat.gcd (G.spanningTrees T.bottomLevel).card
    (G.rootedSpanningForests {T.topLevel,T.bottomLevel}).card ∣ m^2 at hg
  rw [ht, hf, Nat.gcd_mul_left, pow_two] at hg
  exact Nat.dvd_of_mul_dvd_mul_left
    (G.currentReduction_pos T.topLevel T.bottomLevel hne T.levelNetwork_reaches_bottom) hg

/-- A primitive square side divides the full-current content of its
level network (B02 6.14). -/
theorem Tiling.primitive_level_squareSide_dvd_currentReduction (T : Tiling W H n)
    (hp : T.IsPrimitive) {s : ℕ} (hw : W = (s : ℝ)) (hh : H = (s : ℝ)) :
    s ∣ T.levelNetwork.currentReduction T.topLevel T.bottomLevel := by
  simpa only [Nat.gcd_self] using T.primitive_level_dimensionGcd_dvd_currentReduction hp hw hh

#print axioms Tiling.primitive_level_dimensionGcd_dvd_currentReduction
#print axioms Tiling.primitive_level_squareSide_dvd_currentReduction

end Theorie.Pavages
