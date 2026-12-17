import Pavages.CrossingGeometry

/-! # Horizontal cuts split at crossings
The left endpoint indexes each cut. Closed neighbouring supports may meet at
one point, but a horizontal tile side belongs to exactly one cut. -/

open scoped BigOperators
open Set Theorie.Topologie Theorie.Reseaux
namespace Theorie.Pavages
namespace HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

noncomputable def splitStarts (c : HComponent T) : Finset ℝ := by
  classical
  exact insert (segmentData T c).1 (crossingAbscissae T c)

noncomputable def splitStops (c : HComponent T) : Finset ℝ := by
  classical
  exact insert (segmentData T c).2.1 (crossingAbscissae T c)

theorem splitStarts_bounds (c : HComponent T) {x : ℝ} (hx : x ∈ splitStarts T c) :
    (segmentData T c).1 ≤ x ∧ x < (segmentData T c).2.1 := by
  classical
  rcases Finset.mem_insert.mp hx with he | he
  · subst x
    exact ⟨le_rfl, (segmentData_spec T c).1⟩
  · have h := crossingAbscissae_strict T c he
    exact ⟨h.1.le, h.2⟩

theorem splitStops_bounds (c : HComponent T) {x : ℝ} (hx : x ∈ splitStops T c) :
    (segmentData T c).1 < x ∧ x ≤ (segmentData T c).2.1 := by
  classical
  rcases Finset.mem_insert.mp hx with he | he
  · subst x
    exact ⟨(segmentData_spec T c).1, le_rfl⟩
  · have h := crossingAbscissae_strict T c he
    exact ⟨h.1, h.2.le⟩

abbrev SplitComponent := Σ c : HComponent T, {x : ℝ // x ∈ splitStarts T c}

noncomputable def firstSplit (c : HComponent T) : SplitComponent T := by
  classical
  exact ⟨c, ⟨(segmentData T c).1, Finset.mem_insert_self _ _⟩⟩

theorem splitComponent_ext (s t : SplitComponent T) (hc : s.1 = t.1)
    (hx : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨c, x⟩
  rcases t with ⟨d, y⟩
  change c = d at hc
  subst d
  have he : x = y := Subtype.ext hx
  subst y
  rfl

noncomputable def nextStops (s : SplitComponent T) : Finset ℝ := by
  classical
  exact (splitStops T s.1).filter (fun x => s.2.val < x)

theorem nextStops_nonempty (s : SplitComponent T) : (nextStops T s).Nonempty := by
  classical
  refine ⟨(segmentData T s.1).2.1, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_insert_self _ _
  · exact (splitStarts_bounds T s.1 s.2.property).2

noncomputable def splitRight (s : SplitComponent T) : ℝ :=
  (nextStops T s).min' (nextStops_nonempty T s)

theorem splitRight_spec (s : SplitComponent T) :
    splitRight T s ∈ splitStops T s.1 ∧ s.2.val < splitRight T s := by
  have hm : splitRight T s ∈ nextStops T s := Finset.min'_mem _ _
  exact Finset.mem_filter.mp hm

theorem splitRight_le (s : SplitComponent T) {x : ℝ} (hx : x ∈ splitStops T s.1)
    (hl : s.2.val < x) : splitRight T s ≤ x := by
  have hm : x ∈ nextStops T s := Finset.mem_filter.mpr ⟨hx, hl⟩
  exact Finset.min'_le _ _ hm

theorem split_no_start_between (s : SplitComponent T) {x : ℝ}
    (hx : x ∈ splitStarts T s.1) : ¬ (s.2.val < x ∧ x < splitRight T s) := by
  classical
  intro h
  rcases Finset.mem_insert.mp hx with he | he
  · have hl := (splitStarts_bounds T s.1 s.2.property).1
    rw [he] at h
    exact (not_lt_of_ge hl) h.1
  · exact (not_lt_of_ge (splitRight_le T s (Finset.mem_insert_of_mem he) h.1)) h.2

noncomputable def splitSupport (s : SplitComponent T) : Set (ℝ × ℝ) :=
  Icc s.2.val (splitRight T s) ×ˢ ({(segmentData T s.1).2.2} : Set ℝ)

theorem splitSupport_subset (s : SplitComponent T) : splitSupport T s ⊆ support T s.1 := by
  intro p hp
  rw [(segmentData_spec T s.1).2]
  have hl := splitStarts_bounds T s.1 s.2.property
  have hr := splitStops_bounds T s.1 (splitRight_spec T s).1
  exact ⟨⟨hl.1.trans hp.1.1, hp.1.2.trans hr.2⟩, hp.2⟩

theorem split_original_support_mem_rectangle (c : HComponent T) {p : ℝ × ℝ}
    (hp : p ∈ support T c) : p ∈ rectangle W H := by
  obtain ⟨j, _, hj⟩ := (mem_componentUnion (sideSet T) c p).mp hp
  exact T.tile_subset j.1 (side_subset_tile T j hj)

/-- Half-open intervals provide unique indices; closed supports are retained for geometry. -/
theorem split_at_unique (s t : SplitComponent T) (hc : s.1 = t.1) (x : ℝ)
    (hs : s.2.val ≤ x ∧ x < splitRight T s)
    (ht : t.2.val ≤ x ∧ x < splitRight T t) : s = t := by
  apply splitComponent_ext T s t hc
  rcases lt_trichotomy s.2.val t.2.val with h | h | h
  · have hm : t.2.val ∈ splitStarts T s.1 := by
      rw [hc]
      exact t.2.property
    exact (split_no_start_between T s hm ⟨h, lt_of_le_of_lt ht.1 hs.2⟩).elim
  · exact h
  · have hm : s.2.val ∈ splitStarts T t.1 := by
      rw [← hc]
      exact s.2.property
    exact (split_no_start_between T t hm ⟨h, lt_of_le_of_lt hs.1 ht.2⟩).elim

theorem exists_split_at (c : HComponent T) (x : ℝ)
    (hx : (segmentData T c).1 ≤ x ∧ x < (segmentData T c).2.1) :
    ∃ s : SplitComponent T, s.1 = c ∧ s.2.val ≤ x ∧ x < splitRight T s := by
  classical
  let S := (splitStarts T c).filter (fun z => z ≤ x)
  have hS : S.Nonempty := ⟨(segmentData T c).1,
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hx.1⟩⟩
  let z := S.max' hS
  have hz : z ∈ S := Finset.max'_mem _ _
  let s : SplitComponent T := ⟨c, ⟨z, (Finset.mem_filter.mp hz).1⟩⟩
  refine ⟨s, rfl, (Finset.mem_filter.mp hz).2, ?_⟩
  by_contra hn
  have hr : splitRight T s ≤ x := le_of_not_gt hn
  rcases Finset.mem_insert.mp (splitRight_spec T s).1 with he | he
  · exact (not_le_of_gt hx.2) (he ▸ hr)
  · have hm : splitRight T s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem he, hr⟩
    exact (not_le_of_gt (splitRight_spec T s).2) (Finset.le_max' _ _ hm)

/-- Every tile side has both endpoints in its original support. -/
theorem side_segment_bounds (j : SideIndex n) :
    (segmentData T (sideComponent T j)).1 ≤ (T.tile j.1).x ∧
    (T.tile j.1).x + (T.tile j.1).side ≤ (segmentData T (sideComponent T j)).2.1 ∧
    sideHeight T j = (segmentData T (sideComponent T j)).2.2 := by
  have hs := (T.tile j.1).side_pos
  have hl : ((T.tile j.1).x, sideHeight T j) ∈ support T (sideComponent T j) :=
    sideSet_subset_support T j ⟨⟨le_rfl, by linarith⟩, rfl⟩
  have hr : ((T.tile j.1).x + (T.tile j.1).side, sideHeight T j) ∈
      support T (sideComponent T j) :=
    sideSet_subset_support T j ⟨⟨by linarith, le_rfl⟩, rfl⟩
  rw [(segmentData_spec T (sideComponent T j)).2] at hl hr
  exact ⟨hl.1.1, hr.1.2, hl.2⟩

/-- The cut containing the left endpoint contains the entire tile side. -/
theorem existsUnique_split_side (j : SideIndex n) : ∃! s : SplitComponent T,
    s.1 = sideComponent T j ∧ s.2.val ≤ (T.tile j.1).x ∧
      (T.tile j.1).x + (T.tile j.1).side ≤ splitRight T s := by
  classical
  have hb := side_segment_bounds T j
  have hpos := (T.tile j.1).side_pos
  obtain ⟨s, hc, hl, hr⟩ := exists_split_at T (sideComponent T j) (T.tile j.1).x
    ⟨hb.1, by linarith [hb.2.1]⟩
  refine ⟨s, ⟨hc, hl, ?_⟩, ?_⟩
  · by_contra hn
    have hlt : splitRight T s < (T.tile j.1).x + (T.tile j.1).side := lt_of_not_ge hn
    rcases Finset.mem_insert.mp (splitRight_spec T s).1 with he | he
    · rw [hc] at he
      exact (not_lt_of_ge hb.2.1) (he ▸ hlt)
    · exact crossingAbscissae_not_strict_side T s.1 he j (by rw [hc]; exact hb.2.2) ⟨hr, hlt⟩
  · intro t ht
    exact split_at_unique T t s (ht.1.trans hc.symm) _
      ⟨ht.2.1, by linarith [ht.2.2]⟩ ⟨hl, hr⟩

noncomputable def splitSide (j : SideIndex n) : SplitComponent T :=
  Classical.choose (existsUnique_split_side T j).exists

theorem splitSide_spec (j : SideIndex n) :
    (splitSide T j).1 = sideComponent T j ∧ (splitSide T j).2.val ≤ (T.tile j.1).x ∧
      (T.tile j.1).x + (T.tile j.1).side ≤ splitRight T (splitSide T j) :=
  Classical.choose_spec (existsUnique_split_side T j).exists

theorem sideSet_subset_splitSupport (j : SideIndex n) : sideSet T j ⊆ splitSupport T (splitSide T j) := by
  intro p hp
  have hs := splitSide_spec T j
  have hy : p.2 = sideHeight T j := hp.2
  exact ⟨⟨hs.2.1.trans hp.1.1, hp.1.2.trans hs.2.2⟩,
    hy.trans (by rw [hs.1]; exact (side_segment_bounds T j).2.2)⟩

/-- A side meeting the relative interior of a cut is assigned to that cut. -/
theorem splitSide_eq_of_interior (j : SideIndex n) (s : SplitComponent T) (p : ℝ × ℝ)
    (hp : p ∈ sideSet T j) (hs : p ∈ splitSupport T s)
    (hx : s.2.val < p.1 ∧ p.1 < splitRight T s) : splitSide T j = s := by
  have hss := sideSet_subset_splitSupport T j hp
  have hc : (splitSide T j).1 = s.1 := by
    by_contra hn
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn)
      (splitSupport_subset T _ hss) (splitSupport_subset T _ hs)
  -- If p is the right endpoint of its side, use a point a little to its left.
  let x := (max (splitSide T j).2.val s.2.val + p.1) / 2
  by_cases he : p.1 < splitRight T (splitSide T j)
  · exact split_at_unique T _ _ hc p.1 ⟨hss.1.1, he⟩ ⟨hx.1.le, hx.2⟩
  · have hlt : (splitSide T j).2.val < p.1 := by
      have hh := (splitRight_spec T (splitSide T j)).2
      exact hh.trans_le (le_of_not_gt he)
    have hm : max (splitSide T j).2.val s.2.val < p.1 := max_lt_iff.mpr ⟨hlt, hx.1⟩
    have hmx : max (splitSide T j).2.val s.2.val ≤ x := by dsimp [x]; linarith
    have hxp : x < p.1 := by dsimp [x]; linarith
    exact split_at_unique T _ _ hc x
      ⟨(le_max_left _ _).trans hmx, hxp.trans_le hss.1.2⟩
      ⟨(le_max_right _ _).trans hmx, hxp.trans hx.2⟩

/-- The closed support is exactly the union of the sides assigned to the cut. -/
theorem splitSupport_eq_union_sides (s : SplitComponent T) :
    splitSupport T s = ⋃ j : {j : SideIndex n // splitSide T j = s}, sideSet T j.val := by
  ext p
  constructor
  · intro hp
    have hc := splitSupport_subset T s hp
    have hz := segmentData_spec T s.1
    have hl := splitStarts_bounds T s.1 s.2.property
    have hr := splitStops_bounds T s.1 (splitRight_spec T s).1
    by_cases h : p.1 < splitRight T s
    · have hRay : RayPresent T p true :=
        (rayPresent_iff_germ_at_support T s.1 _ _ _ hz.1 hz.2 p hc true).mpr
          ⟨hl.1.trans hp.1.1, h.trans_le hr.2⟩
      obtain ⟨j, hy, hj⟩ := hRay
      have hpj : p ∈ sideSet T j := ⟨axisGerm_closed hj, hy⟩
      change (T.tile j.1).x ≤ p.1 ∧ p.1 < (T.tile j.1).x + (T.tile j.1).side at hj
      let z := (p.1 + min (splitRight T s) ((T.tile j.1).x + (T.tile j.1).side)) / 2
      have hm : p.1 < min (splitRight T s) ((T.tile j.1).x + (T.tile j.1).side) :=
        lt_min_iff.mpr ⟨h, hj.2⟩
      have hz1 : p.1 < z := by dsimp [z]; linarith
      have hz2 : z < min (splitRight T s) ((T.tile j.1).x + (T.tile j.1).side) := by
        dsimp [z]; linarith
      have hzs : s.2.val < z ∧ z < splitRight T s :=
        ⟨hp.1.1.trans_lt hz1, hz2.trans_le (min_le_left _ _)⟩
      have hq : (z, p.2) ∈ splitSupport T s := ⟨⟨hzs.1.le, hzs.2.le⟩, hp.2⟩
      have hqj : (z, p.2) ∈ sideSet T j :=
        ⟨⟨hj.1.trans hz1.le, hz2.le.trans (min_le_right _ _)⟩, hy⟩
      have he := splitSide_eq_of_interior T j s (z, p.2) hqj hq hzs
      exact Set.mem_iUnion.mpr ⟨⟨j, he⟩, hpj⟩
    · have hpl : s.2.val < p.1 := (splitRight_spec T s).2.trans_le (le_of_not_gt h)
      have hRay : RayPresent T p false :=
        (rayPresent_iff_germ_at_support T s.1 _ _ _ hz.1 hz.2 p hc false).mpr
          ⟨hl.1.trans_lt hpl, hp.1.2.trans hr.2⟩
      obtain ⟨j, hy, hj⟩ := hRay
      have hpj : p ∈ sideSet T j := ⟨axisGerm_closed hj, hy⟩
      change (T.tile j.1).x < p.1 ∧ p.1 ≤ (T.tile j.1).x + (T.tile j.1).side at hj
      let z := (max s.2.val (T.tile j.1).x + p.1) / 2
      have hm : max s.2.val (T.tile j.1).x < p.1 := max_lt_iff.mpr ⟨hpl, hj.1⟩
      have hz1 : max s.2.val (T.tile j.1).x < z := by dsimp [z]; linarith
      have hz2 : z < p.1 := by dsimp [z]; linarith
      have hzs : s.2.val < z ∧ z < splitRight T s :=
        ⟨(le_max_left _ _).trans_lt hz1, hz2.trans_le hp.1.2⟩
      have hq : (z, p.2) ∈ splitSupport T s := ⟨⟨hzs.1.le, hzs.2.le⟩, hp.2⟩
      have hqj : (z, p.2) ∈ sideSet T j :=
        ⟨⟨(le_max_right _ _).trans hz1.le, hz2.le.trans hj.2⟩, hy⟩
      have he := splitSide_eq_of_interior T j s (z, p.2) hqj hq hzs
      exact Set.mem_iUnion.mpr ⟨⟨j, he⟩, hpj⟩
  · intro hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    have h := sideSet_subset_splitSupport T j.val hj
    rw [j.property] at h
    exact h

/-- All starts except the original left endpoint are genuine crossings. -/
theorem card_splitStarts (c : HComponent T) :
    (splitStarts T c).card = 1 + (crossingAbscissae T c).card := by
  classical
  have hn : (segmentData T c).1 ∉ crossingAbscissae T c := by
    intro h
    exact (lt_irrefl _) (crossingAbscissae_strict T c h).1
  change (insert (segmentData T c).1 (crossingAbscissae T c)).card = _
  rw [Finset.card_insert_of_notMem hn, Nat.add_comm]

/-- Crossings are indexed exactly once by their support and abscissa. -/
theorem sum_crossingAbscissae_card [Fintype (HComponent T)] :
    (∑ c : HComponent T, (crossingAbscissae T c).card) = T.crossingPoints.card := by
  classical
  let F (c : HComponent T) := T.crossingPoints.filter (fun p => p ∈ support T c)
  have hd : ((Finset.univ : Finset (HComponent T)) : Set (HComponent T)).PairwiseDisjoint F := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hcd)
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hu : (Finset.univ : Finset (HComponent T)).biUnion F = T.crossingPoints := by
    ext p
    constructor
    · intro hp
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hc).1
    · intro hp
      obtain ⟨c, hc, _⟩ := T.crossing_unique_horizontalComponent hp
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hc⟩⟩
  have hcard (c : HComponent T) : (crossingAbscissae T c).card = (F c).card := by
    change ((F c).image Prod.fst).card = _
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    rw [(segmentData_spec T c).2] at h1 h2
    exact Prod.ext he (h1.2.trans h2.2.symm)
  simp_rw [hcard]
  rw [← Finset.card_biUnion hd, hu]

theorem finite_splitComponents : Finite (SplitComponent T) := by
  classical
  let : Finite (HComponent T) := finite_components T
  let : Fintype (HComponent T) := Fintype.ofFinite _
  infer_instance

theorem card_splitComponents : Nat.card (SplitComponent T) =
    Nat.card (HComponent T) + T.crossingPoints.card := by
  classical
  let : Finite (HComponent T) := finite_components T
  let : Fintype (HComponent T) := Fintype.ofFinite _
  change Nat.card (Σ c : HComponent T, {x : ℝ // x ∈ splitStarts T c}) = _
  rw [Nat.card_sigma]
  have hcard (c : HComponent T) : Nat.card {x : ℝ // x ∈ splitStarts T c} =
      (splitStarts T c).card := Nat.card_eq_finsetCard _
  simp_rw [hcard, card_splitStarts]
  rw [Finset.sum_add_distrib, sum_crossingAbscissae_card T]
  simp [Nat.card_eq_fintype_card]

theorem split_component_count : Nat.card (SplitComponent T) +
    Nat.card (HComponent T.transpose) = n + 3 := by
  rw [card_splitComponents T]
  have h := T.component_count_add_crossings
  change Nat.card (HComponent T) + Nat.card (HComponent T.transpose) + T.crossingPoints.card = _ at h
  omega

/-- The leftmost cut of a component is the only cut if there are no crossings. -/
theorem eq_firstSplit_of_no_crossings (s : SplitComponent T)
    (h : crossingAbscissae T s.1 = ∅) : s = firstSplit T s.1 := by
  classical
  apply splitComponent_ext T s (firstSplit T s.1) rfl
  change s.2.val = (segmentData T s.1).1
  have hs := s.2.property
  change s.2.val ∈ insert (segmentData T s.1).1 (crossingAbscissae T s.1) at hs
  rw [h] at hs
  simpa using hs

/-- The geometric height is unchanged by scission. -/
theorem segmentData_height (c : HComponent T) : (segmentData T c).2.2 = componentPotential T c := by
  change (endpointPoint T (c, true)).2 = componentPotential T c
  exact componentPotential_spec T c (p := endpointPoint T (c, true))
    (endpointPoint_mem_support T (c, true))

end HorizontalSides

#print axioms HorizontalSides.splitStarts
#print axioms HorizontalSides.splitStops
#print axioms HorizontalSides.splitStarts_bounds
#print axioms HorizontalSides.splitStops_bounds
#print axioms HorizontalSides.SplitComponent
#print axioms HorizontalSides.firstSplit
#print axioms HorizontalSides.splitComponent_ext
#print axioms HorizontalSides.nextStops
#print axioms HorizontalSides.nextStops_nonempty
#print axioms HorizontalSides.splitRight
#print axioms HorizontalSides.splitRight_spec
#print axioms HorizontalSides.splitRight_le
#print axioms HorizontalSides.split_no_start_between
#print axioms HorizontalSides.splitSupport
#print axioms HorizontalSides.splitSupport_subset
#print axioms HorizontalSides.split_original_support_mem_rectangle
#print axioms HorizontalSides.split_at_unique
#print axioms HorizontalSides.exists_split_at
#print axioms HorizontalSides.side_segment_bounds
#print axioms HorizontalSides.existsUnique_split_side
#print axioms HorizontalSides.splitSide
#print axioms HorizontalSides.splitSide_spec
#print axioms HorizontalSides.sideSet_subset_splitSupport
#print axioms HorizontalSides.splitSide_eq_of_interior
#print axioms HorizontalSides.splitSupport_eq_union_sides
#print axioms HorizontalSides.card_splitStarts
#print axioms HorizontalSides.sum_crossingAbscissae_card
#print axioms HorizontalSides.finite_splitComponents
#print axioms HorizontalSides.card_splitComponents
#print axioms HorizontalSides.split_component_count
#print axioms HorizontalSides.eq_firstSplit_of_no_crossings
#print axioms HorizontalSides.segmentData_height

end Theorie.Pavages
