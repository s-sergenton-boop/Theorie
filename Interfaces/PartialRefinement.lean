import Interfaces.PartialNetwork
import Interfaces.SplitNetwork

/-! # Refinement and coarsening of selected horizontal cuts
A larger set of selected crossings refines the partition; the canonical
coarsening maps preserve sides and the geometric potential. -/
open Set Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)
variable (S R : Finset (ℝ × ℝ))

theorem partialStarts_mono (h : S ⊆ R) (c : HComponent T) :
    partialStarts T S c ⊆ partialStarts T R c := by
  classical
  intro x hx
  rcases Finset.mem_insert.mp hx with he | he
  · exact Finset.mem_insert.mpr (Or.inl he)
  · exact Finset.mem_insert.mpr (Or.inr (selectedCuts_mono T S h c he))

theorem partialStops_mono (h : S ⊆ R) (c : HComponent T) :
    partialStops T S c ⊆ partialStops T R c := by
  classical
  intro x hx
  rcases Finset.mem_insert.mp hx with he | he
  · exact Finset.mem_insert.mpr (Or.inl he)
  · exact Finset.mem_insert.mpr (Or.inr (selectedCuts_mono T S h c he))

theorem partialStarts_empty (c : HComponent T) :
    partialStarts T ∅ c = {(segmentData T c).1} := by
  classical
  simp [partialStarts, selectedCuts_empty]

theorem partialStops_empty (c : HComponent T) :
    partialStops T ∅ c = {(segmentData T c).2.1} := by
  classical
  simp [partialStops, selectedCuts_empty]

theorem partialStarts_full (c : HComponent T) :
    partialStarts T T.crossingPoints c = splitStarts T c := by
  classical
  simp [partialStarts, splitStarts, selectedCuts_full]

theorem partialStops_full (c : HComponent T) :
    partialStops T T.crossingPoints c = splitStops T c := by
  classical
  simp [partialStops, splitStops, selectedCuts_full]

theorem partial_eq_first_of_no_cuts (s : PartialComponent T S)
    (h : selectedCuts T S s.1 = ∅) : s = partialFirst T S s.1 := by
  classical
  refine partialComponent_ext T S s (partialFirst T S s.1) rfl ?_
  change s.2.val = (segmentData T s.1).1
  have hm := s.2.property
  simpa [partialStarts, h] using hm

theorem partialRight_eq_end_of_no_cuts (s : PartialComponent T S)
    (h : selectedCuts T S s.1 = ∅) : partialRight T S s = (segmentData T s.1).2.1 := by
  classical
  have hm := (partialRight_spec T S s).1
  simpa [partialStops, h] using hm

theorem partialSupport_eq_support_of_no_cuts (s : PartialComponent T S)
    (h : selectedCuts T S s.1 = ∅) : partialSupport T S s = support T s.1 := by
  have hl : s.2.val = (segmentData T s.1).1 := by
    have he := partial_eq_first_of_no_cuts T S s h
    exact congrArg (fun t : PartialComponent T S => t.2.val) he
  rw [partialSupport, partialRight_eq_end_of_no_cuts T S s h, hl, (segmentData_spec T s.1).2]

noncomputable def emptyPartialEquiv : PartialComponent T ∅ ≃ HComponent T where
  toFun s := s.1
  invFun := partialFirst T ∅
  left_inv s := (partial_eq_first_of_no_cuts T ∅ s (selectedCuts_empty T s.1)).symm
  right_inv _ := rfl

noncomputable def fullPartialEquiv : PartialComponent T T.crossingPoints ≃ SplitComponent T where
  toFun s := ⟨s.1, ⟨s.2.val, by rw [← partialStarts_full T]; exact s.2.property⟩⟩
  invFun s := ⟨s.1, ⟨s.2.val, by rw [partialStarts_full T]; exact s.2.property⟩⟩
  left_inv s := partialComponent_ext T T.crossingPoints _ _ rfl rfl
  right_inv s := splitComponent_ext T _ _ rfl rfl

theorem fullPartialEquiv_right (s : PartialComponent T T.crossingPoints) :
    splitRight T (fullPartialEquiv T s) = partialRight T T.crossingPoints s := by
  apply le_antisymm
  · apply splitRight_le T
    · change partialRight T T.crossingPoints s ∈ splitStops T s.1
      rw [← partialStops_full T]
      exact (partialRight_spec T T.crossingPoints s).1
    · exact (partialRight_spec T T.crossingPoints s).2
  · apply partialRight_le T T.crossingPoints s
    · rw [partialStops_full T]
      exact (splitRight_spec T (fullPartialEquiv T s)).1
    · exact (splitRight_spec T (fullPartialEquiv T s)).2

theorem fullPartialEquiv_support (s : PartialComponent T T.crossingPoints) :
    splitSupport T (fullPartialEquiv T s) = partialSupport T T.crossingPoints s := by
  unfold splitSupport partialSupport
  rw [fullPartialEquiv_right T]; rfl

theorem fullPartialEquiv_side (j : SideIndex n) :
    fullPartialEquiv T (partialSide T T.crossingPoints j) = splitSide T j := by
  have hs := partialSide_spec T T.crossingPoints j
  have ht := splitSide_spec T j
  apply split_at_unique T _ _ (hs.1.trans ht.1.symm) (T.tile j.1).x
  · refine ⟨hs.2.1, ?_⟩
    rw [fullPartialEquiv_right T]
    linarith [hs.2.2, (T.tile j.1).side_pos]
  · exact ⟨ht.2.1, by linarith [ht.2.2, (T.tile j.1).side_pos]⟩

theorem fullPartialEquiv_edges (i : Fin n) :
    fullPartialEquiv T ((partialNetwork T T.crossingPoints).tail i) = (splitNetwork T).tail i ∧
    fullPartialEquiv T ((partialNetwork T T.crossingPoints).head i) = (splitNetwork T).head i :=
  ⟨fullPartialEquiv_side T (i, .upper), fullPartialEquiv_side T (i, .lower)⟩

theorem emptyPartialEquiv_edges (i : Fin n) :
    emptyPartialEquiv T ((partialNetwork T ∅).tail i) = (componentNetwork T).tail i ∧
    emptyPartialEquiv T ((partialNetwork T ∅).head i) = (componentNetwork T).head i :=
  partial_projection_edges T ∅ i

/-- The cut in S containing the left endpoint of a cut in R. -/
noncomputable def partialCoarsen (s : PartialComponent T R) : PartialComponent T S :=
  partialAt T S s.1 s.2.val (partialStarts_bounds T R s.1 s.2.property).1

theorem partialCoarsen_spec (s : PartialComponent T R) :
    (partialCoarsen T S R s).1 = s.1 ∧
    (partialCoarsen T S R s).2.val ≤ s.2.val ∧
    s.2.val < partialRight T S (partialCoarsen T S R s) :=
  partialAt_spec T S s.1 s.2.val _ (partialStarts_bounds T R s.1 s.2.property).2

theorem partialCoarsen_right (h : S ⊆ R) (s : PartialComponent T R) :
    partialRight T R s ≤ partialRight T S (partialCoarsen T S R s) := by
  apply partialRight_le T R s
  · have hm := (partialRight_spec T S (partialCoarsen T S R s)).1
    rw [(partialCoarsen_spec T S R s).1] at hm
    exact partialStops_mono T S R h s.1 hm
  · exact (partialCoarsen_spec T S R s).2.2

theorem partialCoarsen_support (h : S ⊆ R) (s : PartialComponent T R) :
    partialSupport T R s ⊆ partialSupport T S (partialCoarsen T S R s) := by
  intro p hp
  have hs := partialCoarsen_spec T S R s
  refine ⟨⟨hs.2.1.trans hp.1.1, hp.1.2.trans (partialCoarsen_right T S R h s)⟩, ?_⟩
  change p.2 = (segmentData T (partialCoarsen T S R s).1).2.2
  rw [hs.1]
  exact hp.2

theorem partialCoarsen_surjective (h : S ⊆ R) :
    Function.Surjective (partialCoarsen T S R) := by
  intro s
  let t : PartialComponent T R := ⟨s.1, ⟨s.2.val, partialStarts_mono T S R h s.1 s.2.property⟩⟩
  refine ⟨t, ?_⟩
  have ht := partialCoarsen_spec T S R t
  exact partial_at_unique T S _ s ht.1 s.2.val ht.2
    ⟨le_rfl, (partialRight_spec T S s).2⟩

theorem partialCoarsen_side (h : S ⊆ R) (j : SideIndex n) :
    partialCoarsen T S R (partialSide T R j) = partialSide T S j := by
  have hs := partialSide_spec T S j
  have ht := partialSide_spec T R j
  have hc := partialCoarsen_spec T S R (partialSide T R j)
  exact partial_at_unique T S _ _ (hc.1.trans (ht.1.trans hs.1.symm)) (T.tile j.1).x
    ⟨hc.2.1.trans ht.2.1, lt_of_lt_of_le (by linarith [(T.tile j.1).side_pos, ht.2.2])
      (partialCoarsen_right T S R h _)⟩
    ⟨hs.2.1, by linarith [(T.tile j.1).side_pos, hs.2.2]⟩

theorem partialCoarsen_edges (h : S ⊆ R) (i : Fin n) :
    partialCoarsen T S R ((partialNetwork T R).tail i) = (partialNetwork T S).tail i ∧
    partialCoarsen T S R ((partialNetwork T R).head i) = (partialNetwork T S).head i :=
  ⟨partialCoarsen_side T S R h (i, .upper), partialCoarsen_side T S R h (i, .lower)⟩

theorem partialCoarsen_potential (s : PartialComponent T R) :
    partialPotential T S (partialCoarsen T S R s) = partialPotential T R s := by
  unfold partialPotential
  rw [(partialCoarsen_spec T S R s).1]

theorem partialCoarsen_first (c : HComponent T) :
    partialCoarsen T S R (partialFirst T R c) = partialFirst T S c := by
  have h := partialCoarsen_spec T S R (partialFirst T R c)
  exact partial_at_unique T S _ _ h.1 (segmentData T c).1 h.2
    ⟨le_rfl, (partialRight_spec T S (partialFirst T S c)).2⟩

theorem partialCoarsen_bottom : partialCoarsen T S R (partialBottom T R) = partialBottom T S :=
  partialCoarsen_first T S R _

theorem partialCoarsen_top : partialCoarsen T S R (partialTop T R) = partialTop T S :=
  partialCoarsen_first T S R _

theorem partialCoarsen_completed_edges (h : S ⊆ R) (e : Option (Fin n)) :
    partialCoarsen T S R ((partialCompletedNetwork T R).tail e) = (partialCompletedNetwork T S).tail e ∧
    partialCoarsen T S R ((partialCompletedNetwork T R).head e) = (partialCompletedNetwork T S).head e := by
  cases e with
  | none => exact ⟨partialCoarsen_top T S R, partialCoarsen_bottom T S R⟩
  | some i => exact partialCoarsen_edges T S R h i

theorem partialCoarsen_self (s : PartialComponent T S) : partialCoarsen T S S s = s := by
  have h := partialCoarsen_spec T S S s
  exact partial_at_unique T S _ _ h.1 s.2.val h.2 ⟨le_rfl, (partialRight_spec T S s).2⟩

theorem partialCoarsen_comp (U : Finset (ℝ × ℝ)) (h : S ⊆ R) (_h' : R ⊆ U)
    (s : PartialComponent T U) :
    partialCoarsen T S R (partialCoarsen T R U s) = partialCoarsen T S U s := by
  have a := partialCoarsen_spec T R U s
  have b := partialCoarsen_spec T S R (partialCoarsen T R U s)
  have c := partialCoarsen_spec T S U s
  apply partial_at_unique T S _ _ (b.1.trans (a.1.trans c.1.symm)) s.2.val
  · exact ⟨b.2.1.trans a.2.1, a.2.2.trans_le (partialCoarsen_right T S R h _)⟩
  · exact c.2

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.partialStarts_mono
#print axioms Theorie.Pavages.HorizontalSides.partialStops_mono
#print axioms Theorie.Pavages.HorizontalSides.partialStarts_empty
#print axioms Theorie.Pavages.HorizontalSides.partialStops_empty
#print axioms Theorie.Pavages.HorizontalSides.partialStarts_full
#print axioms Theorie.Pavages.HorizontalSides.partialStops_full
#print axioms Theorie.Pavages.HorizontalSides.partial_eq_first_of_no_cuts
#print axioms Theorie.Pavages.HorizontalSides.partialRight_eq_end_of_no_cuts
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_eq_support_of_no_cuts
#print axioms Theorie.Pavages.HorizontalSides.emptyPartialEquiv
#print axioms Theorie.Pavages.HorizontalSides.fullPartialEquiv
#print axioms Theorie.Pavages.HorizontalSides.fullPartialEquiv_right
#print axioms Theorie.Pavages.HorizontalSides.fullPartialEquiv_support
#print axioms Theorie.Pavages.HorizontalSides.fullPartialEquiv_side
#print axioms Theorie.Pavages.HorizontalSides.fullPartialEquiv_edges
#print axioms Theorie.Pavages.HorizontalSides.emptyPartialEquiv_edges
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_spec
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_right
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_support
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_surjective
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_side
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_edges
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_potential
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_first
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_bottom
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_top
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_completed_edges
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_self
#print axioms Theorie.Pavages.HorizontalSides.partialCoarsen_comp
