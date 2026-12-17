import Certification.NatSimplicityCertificate
import Exemples.Rectangle32x33.Example32x33
import Exemples.Carre112x112.Example112x112

/-! # Independent geometric simplicity certificates for the two historical examples -/
namespace Theorie.Pavages

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem example32x33_cornerTest : NatCornerSimplicityTest example32x33Data := by
  decide

/-- A second proof of simplicity, independent of the order lower bound. -/
theorem example32x33_isSimple_of_cornerTest : example32x33.IsSimple := by
  have hp : ∀ i, 0 < (example32x33Data i).side := by decide
  exact (example32x33.isSimple_iff_natCornerTest example32x33Data hp (fun _ => rfl)).mpr
    example32x33_cornerTest

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem example112x112_cornerTest : NatCornerSimplicityTest example112x112Data := by
  decide

/-- Duijvestijn's explicit square is simple. No minimality or uniqueness claim. -/
theorem example112x112_isSimple : example112x112.IsSimple := by
  have hp : ∀ i, 0 < (example112x112Data i).side := by decide
  exact (example112x112.isSimple_iff_natCornerTest example112x112Data hp (fun _ => rfl)).mpr
    example112x112_cornerTest

theorem exists_simple_perfect_primitive_square_order_twenty_one :
    ∃ T : Tiling 112 112 21, T.IsSimple ∧ T.IsPerfect ∧ T.IsPrimitive :=
  ⟨example112x112,example112x112_isSimple,example112x112_isPerfect,example112x112_isPrimitive⟩

#print axioms example32x33_cornerTest
#print axioms example32x33_isSimple_of_cornerTest
#print axioms example112x112_cornerTest
#print axioms example112x112_isSimple
#print axioms exists_simple_perfect_primitive_square_order_twenty_one

end Theorie.Pavages
