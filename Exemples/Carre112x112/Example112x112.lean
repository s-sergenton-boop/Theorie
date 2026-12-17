import Certification.Certificate
import Pavages.Primitive

/-! # Duijvestijn's perfect squared square of order 21 (1978)

Bouwkamp code: (50,35,27)(8,19)(15,17,11)(6,24)(29,25,9,2)
(7,18)(16)(42)(4,37)(33).
Source: https://oeis.org/A014530 and
https://squaring.net/sq/ss/spss/o21/spsso21.html
Coordinates are measured from the lower-left corner.
This certificate proves existence, perfection and primitivity, not
simplicity, minimality or uniqueness among different tilings.
-/
open scoped BigOperators
namespace Theorie.Pavages

/-- Integer coordinates of the 21 constituent squares. -/
def example112x112Data : Fin 21 → NatSquare :=
  ![⟨0, 62, 50⟩, ⟨50, 77, 35⟩, ⟨85, 85, 27⟩,
    ⟨85, 77, 8⟩, ⟨93, 66, 19⟩, ⟨50, 62, 15⟩,
    ⟨65, 60, 17⟩, ⟨82, 66, 11⟩, ⟨82, 60, 6⟩,
    ⟨88, 42, 24⟩, ⟨0, 33, 29⟩, ⟨29, 37, 25⟩,
    ⟨54, 53, 9⟩, ⟨63, 60, 2⟩, ⟨63, 53, 7⟩,
    ⟨70, 42, 18⟩, ⟨54, 37, 16⟩, ⟨70, 0, 42⟩,
    ⟨29, 33, 4⟩, ⟨33, 0, 37⟩, ⟨0, 0, 33⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Exact natural-number checks certify the square. -/
noncomputable def example112x112 : Tiling 112 112 21 :=
  Tiling.ofNatCertificate (W := 112) (H := 112) example112x112Data
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The 21 side lengths are distinct. -/
theorem example112x112_isPerfect : example112x112.IsPerfect := by
  have h : ∀ i j : Fin 21, (example112x112Data i).side =
      (example112x112Data j).side → i = j := by decide
  intro i j hij
  change ((example112x112Data i).side : ℝ) = ((example112x112Data j).side : ℝ) at hij
  exact h i j (by exact_mod_cast hij)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The 21 side lengths have greatest common divisor one. -/
theorem example112x112_isPrimitive : example112x112.IsPrimitive := by
  refine ⟨fun i => (example112x112Data i).side, ?_, ?_⟩
  · intro i
    rfl
  · decide

/-- A perfect primitive squared square of order 21 exists. -/
theorem exists_perfect_square_order_twenty_one :
    ∃ T : Tiling 112 112 21, T.IsPerfect ∧ T.IsPrimitive :=
  ⟨example112x112, example112x112_isPerfect, example112x112_isPrimitive⟩

/-- There is a nontrivial perfect squared square. -/
theorem exists_nontrivial_perfect_square :
    ∃ W : ℝ, ∃ n : ℕ, 1 < n ∧ ∃ T : Tiling W W n,
      T.IsPerfect ∧ T.IsPrimitive := by
  exact ⟨112, 21, by decide, exists_perfect_square_order_twenty_one⟩

#print axioms example112x112Data
#print axioms example112x112
#print axioms example112x112_isPerfect
#print axioms example112x112_isPrimitive
#print axioms exists_perfect_square_order_twenty_one
#print axioms exists_nontrivial_perfect_square

end Theorie.Pavages
