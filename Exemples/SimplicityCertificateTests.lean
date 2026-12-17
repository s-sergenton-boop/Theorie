import Certification.NatSimplicityCertificate

/-! # Positive and negative tests of the exact simplicity criterion -/
namespace Theorie.Pavages

/-- Unit squares in a horizontal strip, with a fixed explicit index order. -/
def stripData (n : ℕ) (i : Fin n) : NatSquare := ⟨i.val,0,1⟩

noncomputable def stripOne : Tiling ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) 1 :=
  Tiling.ofNatCertificate (W := 1) (H := 1) (stripData 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

noncomputable def stripTwo : Tiling ((2 : ℕ) : ℝ) ((1 : ℕ) : ℝ) 2 :=
  Tiling.ofNatCertificate (W := 2) (H := 1) (stripData 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

noncomputable def stripThree : Tiling ((3 : ℕ) : ℝ) ((1 : ℕ) : ℝ) 3 :=
  Tiling.ofNatCertificate (W := 3) (H := 1) (stripData 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem stripOne_cornerTest : NatCornerSimplicityTest (stripData 1) := by decide

theorem stripTwo_cornerTest : NatCornerSimplicityTest (stripData 2) := by decide

theorem stripThree_not_cornerTest : ¬ NatCornerSimplicityTest (stripData 3) := by decide

theorem stripOne_isSimple : stripOne.IsSimple := by
  exact (stripOne.isSimple_iff_natCornerTest (stripData 1) (by decide) (fun _ => rfl)).mpr
    stripOne_cornerTest

theorem stripTwo_isSimple : stripTwo.IsSimple := by
  exact (stripTwo.isSimple_iff_natCornerTest (stripData 2) (by decide) (fun _ => rfl)).mpr
    stripTwo_cornerTest

/-- The negative certificate certifies actual composition, not just rejection. -/
theorem stripThree_isComposite : stripThree.IsComposite := by
  by_contra h
  exact stripThree_not_cornerTest
    ((stripThree.isSimple_iff_natCornerTest (stripData 3) (by decide) (fun _ => rfl)).mp h)

theorem stripOne_isPerfect : stripOne.IsPerfect := by
  intro i j _
  exact Subsingleton.elim i j

theorem stripTwo_not_isPerfect : ¬ stripTwo.IsPerfect := by
  intro h
  exact (show (0 : Fin 2) ≠ 1 by decide) (h (show (stripTwo.tile 0).side = (stripTwo.tile 1).side from rfl))

theorem stripThree_not_isPerfect : ¬ stripThree.IsPerfect := by
  intro h
  exact (show (0 : Fin 3) ≠ 1 by decide) (h (show (stripThree.tile 0).side = (stripThree.tile 1).side from rfl))

#print axioms stripData
#print axioms stripOne
#print axioms stripTwo
#print axioms stripThree
#print axioms stripOne_cornerTest
#print axioms stripTwo_cornerTest
#print axioms stripThree_not_cornerTest
#print axioms stripOne_isSimple
#print axioms stripTwo_isSimple
#print axioms stripThree_isComposite
#print axioms stripOne_isPerfect
#print axioms stripTwo_not_isPerfect
#print axioms stripThree_not_isPerfect

end Theorie.Pavages
