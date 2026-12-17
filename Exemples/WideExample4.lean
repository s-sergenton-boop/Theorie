import Constructions.WideRectangleStructure
import Certification.NatSimplicityCertificate
import Certification.SimplicityReindex
import Mathlib.Tactic.FinCases

/-! # Explicit instances, with certified labels in the original WidePiece family -/


namespace Theorie.Pavages

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def wideExample4Data : Fin 16 → NatSquare :=
  ![⟨0, 0, 549⟩, ⟨0, 549, 552⟩, ⟨549, 546, 3⟩, ⟨549, 0, 546⟩, ⟨552, 546, 555⟩, ⟨1095, 534, 12⟩, ⟨1095, 0, 534⟩, ⟨1107, 534, 567⟩, ⟨1629, 489, 45⟩, ⟨1629, 0, 489⟩, ⟨1674, 489, 612⟩, ⟨2118, 321, 168⟩, ⟨2118, 0, 321⟩, ⟨2439, 0, 474⟩, ⟨2286, 321, 153⟩, ⟨2286, 474, 627⟩]

def wideExample4Label : Fin 16 → WidePiece 4 :=
  ![Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2), Sum.inl (1, 0), Sum.inl (1, 1), Sum.inl (1, 2), Sum.inl (2, 0), Sum.inl (2, 1), Sum.inl (2, 2), Sum.inl (3, 0), Sum.inl (3, 1), Sum.inl (3, 2), Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]

theorem wideExample4Label_bijective : Function.Bijective wideExample4Label := by
  constructor
  · change ∀ i j : Fin 16, wideExample4Label i = wideExample4Label j → i = j
    decide
  · change ∀ a : WidePiece 4, ∃ i : Fin 16, wideExample4Label i = a
    decide

noncomputable def wideExample4LabelEquiv : Fin 16 ≃ WidePiece 4 :=
  Equiv.ofBijective wideExample4Label wideExample4Label_bijective

noncomputable def wideExample4 : Tiling ((2913 : ℕ) : ℝ) ((1101 : ℕ) : ℝ) 16 :=
  Tiling.ofNatCertificate (W := 2913) (H := 1101) wideExample4Data
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem wideExample4_side_pos : ∀ i : Fin 16, 0 < (wideExample4Data i).side := by decide

theorem wideExample4_isPerfect : wideExample4.IsPerfect := by
  have h : ∀ i j : Fin 16, (wideExample4Data i).side = (wideExample4Data j).side → i = j := by decide
  intro i j hij
  change ((wideExample4Data i).side : ℝ) = ((wideExample4Data j).side : ℝ) at hij
  exact h i j (by exact_mod_cast hij)

theorem wideExample4_cornerTest : NatCornerSimplicityTest wideExample4Data := by decide

theorem wideExample4_isSimple : wideExample4.IsSimple :=
  (wideExample4.isSimple_iff_natCornerTest wideExample4Data wideExample4_side_pos (fun _ => rfl)).mpr
    wideExample4_cornerTest

theorem wideExample4_gcd : Finset.univ.gcd (fun i => (wideExample4Data i).side) = 3 := by decide

theorem wideExample4_not_isPrimitive : ¬ wideExample4.IsPrimitive := by
  rintro ⟨a, ha, hg⟩
  have he : a = fun i => (wideExample4Data i).side := by
    funext i
    have hi := ha i
    change ((wideExample4Data i).side : ℝ) = (a i : ℝ) at hi
    exact_mod_cast hi.symm
  rw [he, wideExample4_gcd] at hg
  omega

theorem wideExample4_left (k : Fin 6) : wideLeft 4 k = (![0, 549, 1095, 1629, 2118, 2439] : Fin 6 → ℝ) k := by
  fin_cases k
  · change wideLeft 4 0 = 0
    have h := wideLeft_twice 4 0
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
  · change wideLeft 4 1 = 549
    have h := wideLeft_twice 4 1
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
  · change wideLeft 4 2 = 1095
    have h := wideLeft_twice 4 2
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
  · change wideLeft 4 3 = 1629
    have h := wideLeft_twice 4 3
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
  · change wideLeft 4 4 = 2118
    have h := wideLeft_twice 4 4
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
  · change wideLeft 4 5 = 2439
    have h := wideLeft_twice 4 5
    norm_num [wideQ, wideHeight, widePrevious, wideA, wideB, widePair] at h
    linarith
theorem wideExample4_tile_wide (i : Fin 16) :
    (wideExample4).tile i = wideSquare 4 (wideExample4Label i) := by
  apply square_eq_of_coordinates
  · fin_cases i
    · change ((0 : ℕ) : ℝ) = wideLeft 4 0
      have h := wideExample4_left 0
      change wideLeft 4 0 = 0 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = wideRight 4 0
      unfold wideRight
      have h := wideExample4_left 0
      change wideLeft 4 0 = 0 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((549 : ℕ) : ℝ) = wideLeft 4 1
      have h := wideExample4_left 1
      change wideLeft 4 1 = 549 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((549 : ℕ) : ℝ) = wideLeft 4 1
      have h := wideExample4_left 1
      change wideLeft 4 1 = 549 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((552 : ℕ) : ℝ) = wideRight 4 1
      unfold wideRight
      have h := wideExample4_left 1
      change wideLeft 4 1 = 549 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((1095 : ℕ) : ℝ) = wideLeft 4 2
      have h := wideExample4_left 2
      change wideLeft 4 2 = 1095 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((1095 : ℕ) : ℝ) = wideLeft 4 2
      have h := wideExample4_left 2
      change wideLeft 4 2 = 1095 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((1107 : ℕ) : ℝ) = wideRight 4 2
      unfold wideRight
      have h := wideExample4_left 2
      change wideLeft 4 2 = 1095 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((1629 : ℕ) : ℝ) = wideLeft 4 3
      have h := wideExample4_left 3
      change wideLeft 4 3 = 1629 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((1629 : ℕ) : ℝ) = wideLeft 4 3
      have h := wideExample4_left 3
      change wideLeft 4 3 = 1629 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((1674 : ℕ) : ℝ) = wideRight 4 3
      unfold wideRight
      have h := wideExample4_left 3
      change wideLeft 4 3 = 1629 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((2118 : ℕ) : ℝ) = wideLeft 4 4
      have h := wideExample4_left 4
      change wideLeft 4 4 = 2118 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((2118 : ℕ) : ℝ) = wideLeft 4 4
      have h := wideExample4_left 4
      change wideLeft 4 4 = 2118 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((2439 : ℕ) : ℝ) = wideLeft 4 5
      have h := wideExample4_left 5
      change wideLeft 4 5 = 2439 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((2286 : ℕ) : ℝ) = wideRight 4 4
      unfold wideRight
      have h := wideExample4_left 4
      change wideLeft 4 4 = 2118 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((2286 : ℕ) : ℝ) = wideRight 4 4
      unfold wideRight
      have h := wideExample4_left 4
      change wideLeft 4 4 = 2118 at h
      norm_num [h, wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
  · fin_cases i
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((549 : ℕ) : ℝ) = wideBottom 4 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((546 : ℕ) : ℝ) = wideBottom 4 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((546 : ℕ) : ℝ) = wideBottom 4 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((534 : ℕ) : ℝ) = wideBottom 4 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((534 : ℕ) : ℝ) = wideBottom 4 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((489 : ℕ) : ℝ) = wideBottom 4 3
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((489 : ℕ) : ℝ) = wideBottom 4 3
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((321 : ℕ) : ℝ) = wideBottom 4 4
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((0 : ℕ) : ℝ) = 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((321 : ℕ) : ℝ) = wideBottom 4 4
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((474 : ℕ) : ℝ) = wideLastBottom 4
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
  · fin_cases i
    · change ((549 : ℕ) : ℝ) = wideBottom 4 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((552 : ℕ) : ℝ) = wideTop 4 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((3 : ℕ) : ℝ) = wideConnector 0
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((546 : ℕ) : ℝ) = wideBottom 4 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((555 : ℕ) : ℝ) = wideTop 4 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((12 : ℕ) : ℝ) = wideConnector 1
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((534 : ℕ) : ℝ) = wideBottom 4 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((567 : ℕ) : ℝ) = wideTop 4 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((45 : ℕ) : ℝ) = wideConnector 2
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((489 : ℕ) : ℝ) = wideBottom 4 3
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((612 : ℕ) : ℝ) = wideTop 4 3
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((168 : ℕ) : ℝ) = wideConnector 3
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((321 : ℕ) : ℝ) = wideBottom 4 4
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((474 : ℕ) : ℝ) = wideLastBottom 4
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((153 : ℕ) : ℝ) = wideJoin 4
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]
    · change ((627 : ℕ) : ℝ) = wideLastTop 4
      norm_num [wideBottom, wideTop, wideConnector, widePrevious, wideLastBottom, wideLastTop, wideJoin, wideQ, wideHeight, wideA, wideB, widePair]

noncomputable def wideExample4Reindex : Fin 16 ≃ Fin (3*4+4) :=
  wideExample4LabelEquiv.trans (widePieceEquiv 4).symm

theorem wideExample4_reindex_tile (i : Fin 16) :
    ((wideTiling 4).reindex wideExample4Reindex).tile i = wideExample4.tile i := by
  rw [Tiling.reindex_tile, wideTiling_tile, wideExample4_tile_wide]
  change wideSquare 4 (widePieceEquiv 4 ((widePieceEquiv 4).symm (wideExample4Label i))) = _
  rw [Equiv.apply_symm_apply]

/-- Simplicity is transferred to the original wide family despite the independent indexing. -/
theorem wideTiling_4_isSimple : (wideTiling 4).IsSimple := by
  apply ((wideTiling 4).reindex_isSimple_iff wideExample4Reindex).mp
  apply (((wideTiling 4).reindex wideExample4Reindex).isSimple_iff_cornerTest).mpr
  have h := (wideExample4.isSimple_iff_cornerTest).mp wideExample4_isSimple
  simpa only [wideExample4_reindex_tile] using h

theorem wideTiling_4_not_isPrimitive : ¬ (wideTiling 4).IsPrimitive := by
  intro h
  obtain ⟨a,ha,hg⟩ := ((wideTiling 4).reindex_isPrimitive_iff wideExample4Reindex).mpr h
  exact wideExample4_not_isPrimitive
    ⟨a, fun i => (congrArg Square.side (wideExample4_reindex_tile i)).symm.trans (ha i), hg⟩

#print axioms Theorie.Pavages.wideTiling_4_not_isPrimitive
#print axioms Theorie.Pavages.wideExample4Data
#print axioms Theorie.Pavages.wideExample4Label
#print axioms Theorie.Pavages.wideExample4Label_bijective
#print axioms Theorie.Pavages.wideExample4LabelEquiv
#print axioms Theorie.Pavages.wideExample4
#print axioms Theorie.Pavages.wideExample4_side_pos
#print axioms Theorie.Pavages.wideExample4_isPerfect
#print axioms Theorie.Pavages.wideExample4_cornerTest
#print axioms Theorie.Pavages.wideExample4_isSimple
#print axioms Theorie.Pavages.wideExample4_gcd
#print axioms Theorie.Pavages.wideExample4_not_isPrimitive
#print axioms Theorie.Pavages.wideExample4_left
#print axioms Theorie.Pavages.wideExample4_tile_wide
#print axioms Theorie.Pavages.wideExample4Reindex
#print axioms Theorie.Pavages.wideExample4_reindex_tile
#print axioms Theorie.Pavages.wideTiling_4_isSimple

end Theorie.Pavages
