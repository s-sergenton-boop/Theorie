import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Normalization of metric isometries by translation -/

namespace Theorie

/-- An isometry into a normed additive commutative group can be normalized at the origin. -/
theorem isometryEquiv_exists_zero_iff
    {X Y : Type*} [MetricSpace X] [Zero X] [NormedAddCommGroup Y] :
    Nonempty (X ≃ᵢ Y) ↔ ∃ f : X ≃ᵢ Y, f 0 = 0 := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.trans (IsometryEquiv.addLeft (-f 0)), ?_⟩
    change -f 0 + f 0 = 0
    exact neg_add_cancel _
  · rintro ⟨f, _⟩
    exact ⟨f⟩

end Theorie
