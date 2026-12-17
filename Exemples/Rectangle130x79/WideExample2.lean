import Constructions.WideRectangleStructure
import Certification.NatSimplicityCertificate
import Certification.SimplicityReindex
import Mathlib.Tactic.FinCases

/-! # Explicit instances, with certified labels in the original WidePiece family -/


namespace Theorie.Pavages

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def wideExample2Data : Fin 10 → NatSquare :=
  ![⟨0, 0, 38⟩, ⟨0, 38, 41⟩, ⟨38, 35, 3⟩, ⟨38, 0, 35⟩, ⟨41, 35, 44⟩, ⟨73, 23, 12⟩, ⟨73, 0, 23⟩, ⟨96, 0, 34⟩, ⟨85, 23, 11⟩, ⟨85, 34, 45⟩]

def wideExample2Label : Fin 10 → WidePiece 2 :=
  ![Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2), Sum.inl (1, 0), Sum.inl (1, 1), Sum.inl (1, 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]

theorem wideExample2Label_bijective : Function.Bijective wideExample2Label := by
  constructor
  · change ∀ i j : Fin 10, wideExample2Label i = wideExample2Label j → i = j
    decide
  · change ∀ a : WidePiece 2, ∃ i : Fin 10, wideExample2Label i = a
    decide

noncomputable def wideExample2LabelEquiv : Fin 10 ≃ WidePiece 2 :=
  Equiv.ofBijective wideExample2Label wideExample2Label_bijective

noncomputable def wideExample2 : Tiling ((130 : ℕ) : ℝ) ((79 : ℕ) : ℝ) 10 :=
  Tiling.ofNatCertificate (W := 130) (H := 79) wideExample2Data
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem wideExample2_side_pos : ∀ i : Fin 10, 0 < (wideExample2Data i).side := by decide

theorem wideExample2_isPerfect : wideExample2.IsPerfect := by
  have h : ∀ i j : Fin 10, (wideExample2Data i).side = (wideExample2Data j).side → i = j := by decide
  intro i j hij
  change ((wideExample2Data i).side : ℝ) = ((wideExample2Data j).side : ℝ) at hij
  exact h i j (by exact_mod_cast hij)

theorem wideExample2_cornerTest : NatCornerSimplicityTest wideExample2Data := by decide

theorem wideExample2_isSimple : wideExample2.IsSimple :=
  (wideExample2.isSimple_iff_natCornerTest wideExample2Data wideExample2_side_pos (fun _ => rfl)).mpr
    wideExample2_cornerTest

theorem wideExample2_gcd : Finset.univ.gcd (fun i => (wideExample2Data i).side) = 1 := by decide

theorem wideExample2_isPrimitive : wideExample2.IsPrimitive :=
  ⟨fun i => (wideExample2Data i).side, fun _ => rfl, wideExample2_gcd⟩

theorem wideExample2_left (k : Fin 4) : wideLeft 2 k = (![0, 38, 73, 96] : Fin 4 → ℝ) k := by
  fin_cases k
  · change wideLeft 2 0 = 0
    have h := wideLeft_twice 2 0
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
  · change wideLeft 2 1 = 38
    have h := wideLeft_twice 2 1
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
  · change wideLeft 2 2 = 73
    have h := wideLeft_twice 2 2
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
  · change wideLeft 2 3 = 96
    have h := wideLeft_twice 2 3
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
theorem wideExample2_tile_wide (i : Fin 10) :
    (wideExample2).tile i = wideSquare 2 (wideExample2Label i) := by
  apply square_eq_of_coordinates
  · fin_cases i
    · change ((0 : ℕ) : ℝ) = wideLeft 2 0
      have h := wideExample2_left 0
      change wideLeft 2 0 = 0 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = wideRight 2 0
      unfold wideRight
      have h := wideExample2_left 0
      change wideLeft 2 0 = 0 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((38 : ℕ) : ℝ) = wideLeft 2 1
      have h := wideExample2_left 1
      change wideLeft 2 1 = 38 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((38 : ℕ) : ℝ) = wideLeft 2 1
      have h := wideExample2_left 1
      change wideLeft 2 1 = 38 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((41 : ℕ) : ℝ) = wideRight 2 1
      unfold wideRight
      have h := wideExample2_left 1
      change wideLeft 2 1 = 38 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((73 : ℕ) : ℝ) = wideLeft 2 2
      have h := wideExample2_left 2
      change wideLeft 2 2 = 73 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((73 : ℕ) : ℝ) = wideLeft 2 2
      have h := wideExample2_left 2
      change wideLeft 2 2 = 73 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((96 : ℕ) : ℝ) = wideLeft 2 3
      have h := wideExample2_left 3
      change wideLeft 2 3 = 96 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((85 : ℕ) : ℝ) = wideRight 2 2
      unfold wideRight
      have h := wideExample2_left 2
      change wideLeft 2 2 = 73 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((85 : ℕ) : ℝ) = wideRight 2 2
      unfold wideRight
      have h := wideExample2_left 2
      change wideLeft 2 2 = 73 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
  · fin_cases i
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((38 : ℕ) : ℝ) = wideBottom 2 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((35 : ℕ) : ℝ) = wideBottom 2 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((35 : ℕ) : ℝ) = wideBottom 2 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((23 : ℕ) : ℝ) = wideBottom 2 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((23 : ℕ) : ℝ) = wideBottom 2 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((34 : ℕ) : ℝ) = wideLastBottom 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
  · fin_cases i
    · change ((38 : ℕ) : ℝ) = wideBottom 2 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((41 : ℕ) : ℝ) = wideTop 2 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((3 : ℕ) : ℝ) = wideConnector 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((35 : ℕ) : ℝ) = wideBottom 2 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((44 : ℕ) : ℝ) = wideTop 2 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((12 : ℕ) : ℝ) = wideConnector 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((23 : ℕ) : ℝ) = wideBottom 2 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((34 : ℕ) : ℝ) = wideLastBottom 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((11 : ℕ) : ℝ) = wideJoin 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((45 : ℕ) : ℝ) = wideLastTop 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]

noncomputable def wideExample2Reindex : Fin 10 ≃ Fin (3*2+4) :=
  wideExample2LabelEquiv.trans (widePieceEquiv 2).symm

theorem wideExample2_reindex_tile (i : Fin 10) :
    ((wideTiling 2).reindex wideExample2Reindex).tile i = wideExample2.tile i := by
  rw [Tiling.reindex_tile, wideTiling_tile, wideExample2_tile_wide]
  change wideSquare 2 (widePieceEquiv 2 ((widePieceEquiv 2).symm (wideExample2Label i))) = _
  rw [Equiv.apply_symm_apply]

/-- Simplicity is transferred to the original wide family despite the independent indexing. -/
theorem wideTiling_2_isSimple : (wideTiling 2).IsSimple := by
  apply ((wideTiling 2).reindex_isSimple_iff wideExample2Reindex).mp
  apply (((wideTiling 2).reindex wideExample2Reindex).isSimple_iff_cornerTest).mpr
  have h := (wideExample2.isSimple_iff_cornerTest).mp wideExample2_isSimple
  simpa only [wideExample2_reindex_tile] using h

theorem wideTiling_2_isPrimitive : (wideTiling 2).IsPrimitive :=
  wideTiling_primitive_of_join 2 (by decide) (by decide)

#print axioms Theorie.Pavages.wideTiling_2_isPrimitive
#print axioms Theorie.Pavages.wideExample2Data
#print axioms Theorie.Pavages.wideExample2Label
#print axioms Theorie.Pavages.wideExample2Label_bijective
#print axioms Theorie.Pavages.wideExample2LabelEquiv
#print axioms Theorie.Pavages.wideExample2
#print axioms Theorie.Pavages.wideExample2_side_pos
#print axioms Theorie.Pavages.wideExample2_isPerfect
#print axioms Theorie.Pavages.wideExample2_cornerTest
#print axioms Theorie.Pavages.wideExample2_isSimple
#print axioms Theorie.Pavages.wideExample2_gcd
#print axioms Theorie.Pavages.wideExample2_isPrimitive
#print axioms Theorie.Pavages.wideExample2_left
#print axioms Theorie.Pavages.wideExample2_tile_wide
#print axioms Theorie.Pavages.wideExample2Reindex
#print axioms Theorie.Pavages.wideExample2_reindex_tile
#print axioms Theorie.Pavages.wideTiling_2_isSimple

end Theorie.Pavages
