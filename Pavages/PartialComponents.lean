import Pavages.SplitComponents

/-! # Horizontal cuts at a selected subset of crossings
The existing closed components and full Biggs splitting are unchanged.
The parameter is a finite set of points; non-crossing points have no effect. -/
open Set
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n) (S : Finset (ℝ × ℝ))

noncomputable def selectedCuts (c : HComponent T) : Finset ℝ := by
  classical
  exact (crossingAbscissae T c).filter (fun x => (x, (segmentData T c).2.2) ∈ S)

theorem mem_selectedCuts_iff (c : HComponent T) (x : ℝ) :
    x ∈ selectedCuts T S c ↔ x ∈ crossingAbscissae T c ∧
      (x, (segmentData T c).2.2) ∈ S := by
  classical
  exact Finset.mem_filter

theorem selectedCuts_subset (c : HComponent T) :
    selectedCuts T S c ⊆ crossingAbscissae T c :=
  fun _ hx => ((mem_selectedCuts_iff T S c _).mp hx).1

theorem selectedCuts_mono {R : Finset (ℝ × ℝ)} (h : S ⊆ R) (c : HComponent T) :
    selectedCuts T S c ⊆ selectedCuts T R c := by
  intro x hx
  obtain ⟨hc, hs⟩ := (mem_selectedCuts_iff T S c x).mp hx
  exact (mem_selectedCuts_iff T R c x).mpr ⟨hc, h hs⟩

theorem selectedCuts_empty (c : HComponent T) : selectedCuts T ∅ c = ∅ := by
  classical
  ext x
  simp [mem_selectedCuts_iff]

theorem selectedCuts_full (c : HComponent T) :
    selectedCuts T T.crossingPoints c = crossingAbscissae T c := by
  classical
  ext x
  rw [mem_selectedCuts_iff]
  exact ⟨And.left, fun hx => ⟨hx, ((mem_crossingAbscissae_iff T c x).mp hx).1⟩⟩

noncomputable def partialStarts (c : HComponent T) : Finset ℝ := by
  classical
  exact insert (segmentData T c).1 (selectedCuts T S c)

noncomputable def partialStops (c : HComponent T) : Finset ℝ := by
  classical
  exact insert (segmentData T c).2.1 (selectedCuts T S c)

theorem partialStarts_bounds (c : HComponent T) {x : ℝ} (hx : x ∈ partialStarts T S c) :
    (segmentData T c).1 ≤ x ∧ x < (segmentData T c).2.1 := by
  classical
  apply splitStarts_bounds T c
  rcases Finset.mem_insert.mp hx with he | he
  · exact Finset.mem_insert.mpr (Or.inl he)
  · exact Finset.mem_insert.mpr (Or.inr (selectedCuts_subset T S c he))

theorem partialStops_bounds (c : HComponent T) {x : ℝ} (hx : x ∈ partialStops T S c) :
    (segmentData T c).1 < x ∧ x ≤ (segmentData T c).2.1 := by
  classical
  apply splitStops_bounds T c
  rcases Finset.mem_insert.mp hx with he | he
  · exact Finset.mem_insert.mpr (Or.inl he)
  · exact Finset.mem_insert.mpr (Or.inr (selectedCuts_subset T S c he))

abbrev PartialComponent := Σ c : HComponent T, {x : ℝ // x ∈ partialStarts T S c}

noncomputable def partialFirst (c : HComponent T) : PartialComponent T S := by
  classical
  exact ⟨c, ⟨(segmentData T c).1, Finset.mem_insert_self _ _⟩⟩

theorem partialComponent_ext (s t : PartialComponent T S) (hc : s.1 = t.1)
    (hx : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨c,x⟩
  rcases t with ⟨d,y⟩
  dsimp at hc hx
  subst d
  exact congrArg (fun z : {x : ℝ // x ∈ partialStarts T S c} =>
    (⟨c,z⟩ : PartialComponent T S)) (Subtype.ext hx)

noncomputable def partialNextStops (s : PartialComponent T S) : Finset ℝ := by
  classical
  exact (partialStops T S s.1).filter (fun x => s.2.val < x)

theorem partialNextStops_nonempty (s : PartialComponent T S) :
    (partialNextStops T S s).Nonempty := by
  classical
  exact ⟨(segmentData T s.1).2.1, Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _, (partialStarts_bounds T S s.1 s.2.property).2⟩⟩

noncomputable def partialRight (s : PartialComponent T S) : ℝ :=
  (partialNextStops T S s).min' (partialNextStops_nonempty T S s)

theorem partialRight_spec (s : PartialComponent T S) :
    partialRight T S s ∈ partialStops T S s.1 ∧ s.2.val < partialRight T S s := by
  have hm : partialRight T S s ∈ partialNextStops T S s := Finset.min'_mem _ _
  exact Finset.mem_filter.mp hm

theorem partialRight_le (s : PartialComponent T S) {x : ℝ}
    (hx : x ∈ partialStops T S s.1) (hl : s.2.val < x) : partialRight T S s ≤ x := by
  have hm : x ∈ partialNextStops T S s := Finset.mem_filter.mpr ⟨hx, hl⟩
  exact Finset.min'_le _ _ hm

theorem partial_no_start_between (s : PartialComponent T S) {x : ℝ}
    (hx : x ∈ partialStarts T S s.1) : ¬ (s.2.val < x ∧ x < partialRight T S s) := by
  classical
  rintro ⟨hl, hr⟩
  rcases Finset.mem_insert.mp hx with he | he
  · rw [he] at hl
    exact (not_lt_of_ge (partialStarts_bounds T S s.1 s.2.property).1) hl
  · exact (not_lt_of_ge (partialRight_le T S s (Finset.mem_insert.mpr (Or.inr he)) hl)) hr

noncomputable def partialSupport (s : PartialComponent T S) : Set (ℝ × ℝ) :=
  Icc s.2.val (partialRight T S s) ×ˢ ({(segmentData T s.1).2.2} : Set ℝ)

theorem partialSupport_subset (s : PartialComponent T S) :
    partialSupport T S s ⊆ support T s.1 := by
  intro p hp
  rw [(segmentData_spec T s.1).2]
  have hl := partialStarts_bounds T S s.1 s.2.property
  have hr := partialStops_bounds T S s.1 (partialRight_spec T S s).1
  exact ⟨⟨hl.1.trans hp.1.1, hp.1.2.trans hr.2⟩, hp.2⟩

/-- The cut starting at the greatest retained start no larger than x. -/
noncomputable def startsBefore (c : HComponent T) (x : ℝ) : Finset ℝ := by
  classical
  exact (partialStarts T S c).filter (fun z => z ≤ x)

theorem startsBefore_nonempty (c : HComponent T) (x : ℝ)
    (hx : (segmentData T c).1 ≤ x) : (startsBefore T S c x).Nonempty := by
  classical
  exact ⟨(segmentData T c).1, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hx⟩⟩

noncomputable def partialAt (c : HComponent T) (x : ℝ)
    (hx : (segmentData T c).1 ≤ x) : PartialComponent T S := by
  classical
  let A := startsBefore T S c x
  let z := A.max' (startsBefore_nonempty T S c x hx)
  have hz : z ∈ A := Finset.max'_mem _ _
  exact ⟨c, ⟨z, (Finset.mem_filter.mp hz).1⟩⟩

theorem partialAt_spec (c : HComponent T) (x : ℝ) (hx : (segmentData T c).1 ≤ x)
    (hr : x < (segmentData T c).2.1) :
    (partialAt T S c x hx).1 = c ∧
      (partialAt T S c x hx).2.val ≤ x ∧ x < partialRight T S (partialAt T S c x hx) := by
  classical
  let s := partialAt T S c x hx
  let A := startsBefore T S c x
  have hs : s.1 = c := rfl
  have hz : s.2.val = A.max' (startsBefore_nonempty T S c x hx) := rfl
  have hm : s.2.val ∈ A := by rw [hz]; exact Finset.max'_mem _ _
  have hle : s.2.val ≤ x := (Finset.mem_filter.mp hm).2
  refine ⟨hs, hle, ?_⟩
  by_contra hn
  have hq : partialRight T S s ≤ x := le_of_not_gt hn
  have hstop := (partialRight_spec T S s).1
  rw [hs] at hstop
  rcases Finset.mem_insert.mp hstop with he | he
  · rw [he] at hq
    exact (not_le_of_gt hr) hq
  · have hmem : partialRight T S s ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_insert.mpr (Or.inr he), hq⟩
    have hb : partialRight T S s ≤ s.2.val := by
      rw [hz]
      exact Finset.le_max' _ _ hmem
    exact (not_le_of_gt (partialRight_spec T S s).2) hb

/-- A horizontal tile side is contained in the cut chosen at its left end. -/
noncomputable def partialSide (j : SideIndex n) : PartialComponent T S :=
  partialAt T S (sideComponent T j) (T.tile j.1).x (side_segment_bounds T j).1

theorem partialSide_spec (j : SideIndex n) :
    (partialSide T S j).1 = sideComponent T j ∧
      (partialSide T S j).2.val ≤ (T.tile j.1).x ∧
      (T.tile j.1).x + (T.tile j.1).side ≤ partialRight T S (partialSide T S j) := by
  classical
  have hb := side_segment_bounds T j
  have hpos := (T.tile j.1).side_pos
  have hr : (T.tile j.1).x < (segmentData T (sideComponent T j)).2.1 := by linarith [hb.2.1]
  have hs := partialAt_spec T S (sideComponent T j) (T.tile j.1).x hb.1 hr
  change (partialSide T S j).1 = sideComponent T j ∧
    (partialSide T S j).2.val ≤ (T.tile j.1).x ∧
      (T.tile j.1).x < partialRight T S (partialSide T S j) at hs
  refine ⟨hs.1, hs.2.1, ?_⟩
  by_contra hn
  have hlt : partialRight T S (partialSide T S j) < (T.tile j.1).x + (T.tile j.1).side := lt_of_not_ge hn
  have hm := (partialRight_spec T S (partialSide T S j)).1
  rw [hs.1] at hm
  rcases Finset.mem_insert.mp hm with he | he
  · rw [he] at hlt
    exact (not_lt_of_ge hb.2.1) hlt
  · exact crossingAbscissae_not_strict_side T (sideComponent T j)
      (selectedCuts_subset T S _ he) j hb.2.2 ⟨hs.2.2, hlt⟩

theorem sideSet_subset_partialSupport (j : SideIndex n) :
    sideSet T j ⊆ partialSupport T S (partialSide T S j) := by
  intro p hp
  have hs := partialSide_spec T S j
  have hb := side_segment_bounds T j
  refine ⟨⟨hs.2.1.trans hp.1.1, hp.1.2.trans hs.2.2⟩, ?_⟩
  change p.2 = (segmentData T (partialSide T S j).1).2.2
  rw [hs.1, ← hb.2.2]
  exact hp.2

/-- The half-open intervals of one component form a disjoint partition. -/
theorem partial_at_unique (s t : PartialComponent T S) (hc : s.1 = t.1) (x : ℝ)
    (hs : s.2.val ≤ x ∧ x < partialRight T S s)
    (ht : t.2.val ≤ x ∧ x < partialRight T S t) : s = t := by
  apply partialComponent_ext T S s t hc
  rcases lt_trichotomy s.2.val t.2.val with h | h | h
  · have hm : t.2.val ∈ partialStarts T S s.1 := by
      rw [hc]
      exact t.2.property
    exact False.elim ((partial_no_start_between T S s hm) ⟨h, ht.1.trans_lt hs.2⟩)
  · exact h
  · have hm : s.2.val ∈ partialStarts T S t.1 := by
      rw [← hc]
      exact s.2.property
    exact False.elim ((partial_no_start_between T S t hm) ⟨h, hs.1.trans_lt ht.2⟩)

theorem existsUnique_partial_side (j : SideIndex n) : ∃! s : PartialComponent T S,
    s.1 = sideComponent T j ∧ s.2.val ≤ (T.tile j.1).x ∧
      (T.tile j.1).x + (T.tile j.1).side ≤ partialRight T S s := by
  refine ⟨partialSide T S j, partialSide_spec T S j, ?_⟩
  intro t ht
  have hs := partialSide_spec T S j
  have hpos := (T.tile j.1).side_pos
  exact partial_at_unique T S t (partialSide T S j) (ht.1.trans hs.1.symm)
    (T.tile j.1).x ⟨ht.2.1, by linarith [ht.2.2]⟩ ⟨hs.2.1, by linarith [hs.2.2]⟩

/-- Sides with overlapping relative interiors in one closed component are
assigned to the same partial cut. -/
theorem partialSide_eq_of_overlap (j k : SideIndex n)
    (hc : sideComponent T j = sideComponent T k) (x : ℝ)
    (hj : (T.tile j.1).x < x ∧ x < (T.tile j.1).x + (T.tile j.1).side)
    (hk : (T.tile k.1).x < x ∧ x < (T.tile k.1).x + (T.tile k.1).side) :
    partialSide T S j = partialSide T S k := by
  have h₁ := partialSide_spec T S j
  have h₂ := partialSide_spec T S k
  exact partial_at_unique T S _ _ (h₁.1.trans (hc.trans h₂.1.symm)) x
    ⟨h₁.2.1.trans hj.1.le, hj.2.trans_le h₁.2.2⟩
    ⟨h₂.2.1.trans hk.1.le, hk.2.trans_le h₂.2.2⟩

theorem finite_partialComponents : Finite (PartialComponent T S) := by
  classical
  let : Finite (HComponent T) := finite_components T
  let : Fintype (HComponent T) := Fintype.ofFinite _
  infer_instance

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.selectedCuts
#print axioms Theorie.Pavages.HorizontalSides.mem_selectedCuts_iff
#print axioms Theorie.Pavages.HorizontalSides.selectedCuts_subset
#print axioms Theorie.Pavages.HorizontalSides.selectedCuts_mono
#print axioms Theorie.Pavages.HorizontalSides.selectedCuts_empty
#print axioms Theorie.Pavages.HorizontalSides.selectedCuts_full
#print axioms Theorie.Pavages.HorizontalSides.partialStarts
#print axioms Theorie.Pavages.HorizontalSides.partialStops
#print axioms Theorie.Pavages.HorizontalSides.partialStarts_bounds
#print axioms Theorie.Pavages.HorizontalSides.partialStops_bounds
#print axioms Theorie.Pavages.HorizontalSides.PartialComponent
#print axioms Theorie.Pavages.HorizontalSides.partialFirst
#print axioms Theorie.Pavages.HorizontalSides.partialComponent_ext
#print axioms Theorie.Pavages.HorizontalSides.partialNextStops
#print axioms Theorie.Pavages.HorizontalSides.partialNextStops_nonempty
#print axioms Theorie.Pavages.HorizontalSides.partialRight
#print axioms Theorie.Pavages.HorizontalSides.partialRight_spec
#print axioms Theorie.Pavages.HorizontalSides.partialRight_le
#print axioms Theorie.Pavages.HorizontalSides.partial_no_start_between
#print axioms Theorie.Pavages.HorizontalSides.partialSupport
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_subset
#print axioms Theorie.Pavages.HorizontalSides.startsBefore
#print axioms Theorie.Pavages.HorizontalSides.startsBefore_nonempty
#print axioms Theorie.Pavages.HorizontalSides.partialAt
#print axioms Theorie.Pavages.HorizontalSides.partialAt_spec
#print axioms Theorie.Pavages.HorizontalSides.partialSide
#print axioms Theorie.Pavages.HorizontalSides.partialSide_spec
#print axioms Theorie.Pavages.HorizontalSides.sideSet_subset_partialSupport
#print axioms Theorie.Pavages.HorizontalSides.partial_at_unique
#print axioms Theorie.Pavages.HorizontalSides.existsUnique_partial_side
#print axioms Theorie.Pavages.HorizontalSides.partialSide_eq_of_overlap
#print axioms Theorie.Pavages.HorizontalSides.finite_partialComponents
