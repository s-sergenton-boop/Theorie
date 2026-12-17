import Certification.Certificate
import Pavages.Primitive

/-! # An explicit perfect squared rectangle of order nine -/
open scoped BigOperators
namespace Theorie.Pavages

/-- Coordinates measured from the lower-left corner. -/
def example32x33Data : Fin 9 → NatSquare :=
  ![⟨0, 0, 18⟩, ⟨18, 0, 14⟩, ⟨18, 14, 4⟩,
    ⟨22, 14, 10⟩, ⟨0, 18, 15⟩, ⟨15, 18, 7⟩,
    ⟨22, 24, 1⟩, ⟨23, 24, 9⟩, ⟨15, 25, 8⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Exact natural-number checks certify the rectangle. -/
noncomputable def example32x33 : Tiling 32 33 9 :=
  Tiling.ofNatCertificate (W := 32) (H := 33) example32x33Data (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The nine sides are distinct. -/
theorem example32x33_isPerfect : example32x33.IsPerfect := by
  have h : ∀ i j : Fin 9, (example32x33Data i).side =
      (example32x33Data j).side → i = j := by decide
  intro i j hij
  change ((example32x33Data i).side : ℝ) = ((example32x33Data j).side : ℝ) at hij
  exact h i j (by exact_mod_cast hij)

/-- The example is primitive. -/
theorem example32x33_isPrimitive : example32x33.IsPrimitive := by
  refine ⟨fun i => (example32x33Data i).side, ?_, ?_⟩
  · intro i
    rfl
  · decide

/-- A nontrivial perfect squared rectangle exists. -/
theorem exists_perfect_rectangle_order_nine :
    ∃ T : Tiling 32 33 9, T.IsPerfect ∧ T.IsPrimitive :=
  ⟨example32x33, example32x33_isPerfect, example32x33_isPrimitive⟩

#print axioms example32x33Data
#print axioms example32x33
#print axioms example32x33_isPerfect
#print axioms example32x33_isPrimitive
#print axioms exists_perfect_rectangle_order_nine

end Theorie.Pavages
