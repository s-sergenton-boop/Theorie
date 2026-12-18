import Reseaux.GroupesCritiques.CurrentReductionCritical
import Interfaces.PrimitiveCriticalGroupCard

/-! # The content of the full currents of a primitive tiling. -/

namespace Theorie.Pavages

open Theorie.Reseaux HorizontalSides

variable {W H : ℝ} {n : ℕ}

/-- The gcd of the full level currents equals the arithmetic multiplier
of the actual primitive dimensions. -/
theorem Tiling.primitive_level_currentReduction_eq_multiplier (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ)) :
    T.levelNetwork.currentReduction T.topLevel T.bottomLevel = T.levelElectricalMultiplier h := by
  classical
  have hne : T.topLevel ≠ T.bottomLevel := by
    intro he
    have hh' := congrArg Subtype.val he
    change H = 0 at hh'
    exact T.height_pos.ne' hh'
  rw [T.levelNetwork.currentReduction_eq_polarIndex T.topLevel T.bottomLevel hne T.levelNetwork_reaches_bottom]
  exact T.primitive_level_polar_index_eq_multiplier hp hw hh

/-- For a primitive tiling, the full width and height counts factor
through the intrinsic content of the full current family. -/
theorem Tiling.primitive_level_counts_eq_currentReduction_mul_dimensions (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ)) :
    (T.levelNetwork.spanningTrees T.bottomLevel).card =
      T.levelNetwork.currentReduction T.topLevel T.bottomLevel * w ∧
    (T.levelNetwork.rootedSpanningForests {T.topLevel,T.bottomLevel}).card =
      T.levelNetwork.currentReduction T.topLevel T.bottomLevel * h := by
  rw [T.primitive_level_currentReduction_eq_multiplier hp hw hh]
  obtain ⟨_, ht, hf, _⟩ := T.primitive_level_multiplier hp hw hh
  exact ⟨ht, hf⟩

#print axioms Tiling.primitive_level_currentReduction_eq_multiplier
#print axioms Tiling.primitive_level_counts_eq_currentReduction_mul_dimensions

end Theorie.Pavages
