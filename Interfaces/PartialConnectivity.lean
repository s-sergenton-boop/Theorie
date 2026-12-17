import Interfaces.PartialRefinement
import Pavages.IncidentRegion

/-! # Geometry and connectivity of partially resolved networks -/
open Set Theorie.Reseaux Theorie.Topologie Relation
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n) (S : Finset (ℝ × ℝ))

theorem partialSide_eq_of_interior (j : SideIndex n) (s : PartialComponent T S)
    (p : ℝ × ℝ) (hp : p ∈ sideSet T j) (hs : p ∈ partialSupport T S s)
    (hx : s.2.val < p.1 ∧ p.1 < partialRight T S s) : partialSide T S j = s := by
  have h₂ := sideSet_subset_partialSupport T S j hp
  have hc : (partialSide T S j).1 = s.1 := by
    by_contra hn
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn)
      (partialSupport_subset T S _ h₂) (partialSupport_subset T S _ hs)
  apply partialComponent_ext T S _ _ hc
  rcases lt_trichotomy (partialSide T S j).2.val s.2.val with h | h | h
  · have hm : s.2.val ∈ partialStarts T S (partialSide T S j).1 := by
      rw [hc]
      exact s.2.property
    exact False.elim ((partial_no_start_between T S _ hm) ⟨h, hx.1.trans_le h₂.1.2⟩)
  · exact h
  · have hm : (partialSide T S j).2.val ∈ partialStarts T S s.1 := by
      rw [← hc]
      exact (partialSide T S j).2.property
    exact False.elim ((partial_no_start_between T S s hm) ⟨h, h₂.1.1.trans_lt hx.2⟩)

theorem partialPotential_side (j : SideIndex n) :
    partialPotential T S (partialSide T S j) = sideHeight T j := by
  unfold partialPotential
  rw [(partialSide_spec T S j).1, componentPotential_side T]

theorem partialPotential_tail (i : Fin n) :
    partialPotential T S ((partialNetwork T S).tail i) = (T.tile i).y + (T.tile i).side :=
  partialPotential_side T S (i, .upper)

theorem partialPotential_head (i : Fin n) :
    partialPotential T S ((partialNetwork T S).head i) = (T.tile i).y :=
  partialPotential_side T S (i, .lower)

theorem partialPotential_mem_Icc (s : PartialComponent T S) :
    partialPotential T S s ∈ Icc (0 : ℝ) H := componentPotential_mem_Icc T s.1

theorem partial_eq_bottom_of_height (s : PartialComponent T S) (h : partialPotential T S s = 0) :
    s = partialBottom T S := by
  have hp := endpointPoint_mem_support T (s.1, true)
  have hy : (segmentData T s.1).2.2 = 0 := (segmentData_height T s.1).trans h
  have hr := split_original_support_mem_rectangle T s.1 hp
  have hpb : endpointPoint T (s.1, true) ∈ support T (bottomPole T) := by
    rw [support_bottomPole T]
    exact ⟨⟨hr.1, hr.2.1⟩, hy⟩
  have hc : s.1 = bottomPole T := by
    by_contra hn
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn) hp hpb
  have hn := crossingAbscissae_eq_empty_of_boundary_height T s.1 (Or.inl hy)
  have hz : selectedCuts T S s.1 = ∅ := by
    classical
    ext x
    constructor
    · intro hx
      have hm := selectedCuts_subset T S s.1 hx
      rw [hn] at hm
      exact hm
    · intro hx
      simp at hx
  simpa [partialBottom, hc] using partial_eq_first_of_no_cuts T S s hz

theorem partial_eq_top_of_height (s : PartialComponent T S) (h : partialPotential T S s = H) :
    s = partialTop T S := by
  have hp := endpointPoint_mem_support T (s.1, true)
  have hy : (segmentData T s.1).2.2 = H := (segmentData_height T s.1).trans h
  have hr := split_original_support_mem_rectangle T s.1 hp
  have hpt : endpointPoint T (s.1, true) ∈ support T (topPole T) := by
    rw [support_topPole T]
    exact ⟨⟨hr.1, hr.2.1⟩, hy⟩
  have hc : s.1 = topPole T := by
    by_contra hn
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn) hp hpt
  have hn := crossingAbscissae_eq_empty_of_boundary_height T s.1 (Or.inr hy)
  have hz : selectedCuts T S s.1 = ∅ := by
    classical
    ext x
    constructor
    · intro hx
      have hm := selectedCuts_subset T S s.1 hx
      rw [hn] at hm
      exact hm
    · intro hx
      simp at hx
  simpa [partialTop, hc] using partial_eq_first_of_no_cuts T S s hz

theorem partialSupport_mem_rectangle (s : PartialComponent T S) {p : ℝ × ℝ}
    (hp : p ∈ partialSupport T S s) : p ∈ rectangle W H :=
  split_original_support_mem_rectangle T s.1 (partialSupport_subset T S s hp)

theorem partial_left_mem (s : PartialComponent T S) :
    (s.2.val, partialPotential T S s) ∈ partialSupport T S s :=
  ⟨⟨le_rfl, (partialRight_spec T S s).2.le⟩, (segmentData_height T s.1).symm⟩

theorem partial_right_mem (s : PartialComponent T S) :
    (partialRight T S s, partialPotential T S s) ∈ partialSupport T S s :=
  ⟨⟨(partialRight_spec T S s).2.le, le_rfl⟩, (segmentData_height T s.1).symm⟩

theorem partial_midpoint_mem (s : PartialComponent T S) :
    ((s.2.val + partialRight T S s) / 2, partialPotential T S s) ∈ partialSupport T S s := by
  refine ⟨⟨?_, ?_⟩, (segmentData_height T s.1).symm⟩ <;>
    linarith [(partialRight_spec T S s).2]

theorem partialSupport_isCompact (s : PartialComponent T S) : IsCompact (partialSupport T S s) :=
  isCompact_Icc.prod isCompact_singleton

theorem partialSupport_isConnected (s : PartialComponent T S) : IsConnected (partialSupport T S s) :=
  (isConnected_Icc (partialRight_spec T S s).2.le).prod isConnected_singleton

theorem partialSupport_height (s : PartialComponent T S) {p : ℝ × ℝ}
    (hp : p ∈ partialSupport T S s) : p.2 = partialPotential T S s :=
  componentPotential_spec T s.1 (partialSupport_subset T S s hp)

theorem partialSupport_interior_disjoint (s t : PartialComponent T S) (hne : s ≠ t)
    {p : ℝ × ℝ} (hs : p ∈ partialSupport T S s) (ht : p ∈ partialSupport T S t)
    (hxs : s.2.val < p.1 ∧ p.1 < partialRight T S s)
    (hxt : t.2.val < p.1 ∧ p.1 < partialRight T S t) : False := by
  have hc : s.1 = t.1 := by
    by_contra hn
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn)
      (partialSupport_subset T S s hs) (partialSupport_subset T S t ht)
  exact hne (partial_at_unique T S s t hc p.1 ⟨hxs.1.le, hxs.2⟩ ⟨hxt.1.le, hxt.2⟩)

/-- The selected cuts retain all downward incidences away from the bottom. -/
theorem partial_exists_tail (s : PartialComponent T S) (hb : s ≠ partialBottom T S) :
    ∃ i : Fin n, (partialNetwork T S).tail i = s := by
  let x := (s.2.val + partialRight T S s) / 2
  let p : ℝ × ℝ := (x, (segmentData T s.1).2.2)
  have hlt := (partialRight_spec T S s).2
  have hx : s.2.val < x ∧ x < partialRight T S s := by dsimp [x]; constructor <;> linarith
  have hp : p ∈ partialSupport T S s := ⟨⟨hx.1.le, hx.2.le⟩, rfl⟩
  have hc := partialSupport_subset T S s hp
  have hr := split_original_support_mem_rectangle T s.1 hc
  have hy : 0 < p.2 := by
    apply lt_of_le_of_ne hr.2.2.1
    intro he
    apply hb
    apply partial_eq_bottom_of_height T S s
    exact (segmentData_height T s.1).symm.trans he.symm
  have hxr : x < W := by
    have hpr : (partialRight T S s, p.2) ∈ partialSupport T S s := ⟨⟨hlt.le, le_rfl⟩, rfl⟩
    exact hx.2.trans_le (partialSupport_mem_rectangle T S s hpr).2.1
  have hq : quadrantInside W H p (true, false) := ⟨⟨hr.1, hxr⟩, ⟨hy, hr.2.2.2⟩⟩
  obtain ⟨i, hi, _⟩ := T.existsUnique_quadrant_tile p (true, false) hq
  have hRay : RayPresent T p true := (rayPresent_iff_germ_at_support T s.1 _ _ _
    (segmentData_spec T s.1).1 (segmentData_spec T s.1).2 p hc true).mpr
    ⟨(partialStarts_bounds T S s.1 s.2.property).1.trans hx.1.le,
      hx.2.trans_le (partialStops_bounds T S s.1 (partialRight_spec T S s).1).2⟩
  have hn := (T.horizontalRay_iff_not_other p true false i hi).mp hRay
  have he : p.2 = (T.tile i).y + (T.tile i).side := by
    rcases lt_or_eq_of_le hi.2.2 with hh | hh
    · exact (hn ⟨hi.1, ⟨hi.2.1.le, hh⟩⟩).elim
    · exact hh
  have hside : p ∈ sideSet T (i, .upper) := ⟨axisGerm_closed hi.1, he⟩
  exact ⟨i, partialSide_eq_of_interior T S (i, .upper) s p hside hp hx⟩

/-- The upward version of the same quadrant argument. -/
theorem partial_exists_head (s : PartialComponent T S) (ht : s ≠ partialTop T S) :
    ∃ i : Fin n, (partialNetwork T S).head i = s := by
  let x := (s.2.val + partialRight T S s) / 2
  let p : ℝ × ℝ := (x, (segmentData T s.1).2.2)
  have hlt := (partialRight_spec T S s).2
  have hx : s.2.val < x ∧ x < partialRight T S s := by dsimp [x]; constructor <;> linarith
  have hp : p ∈ partialSupport T S s := ⟨⟨hx.1.le, hx.2.le⟩, rfl⟩
  have hc := partialSupport_subset T S s hp
  have hr := split_original_support_mem_rectangle T s.1 hc
  have hy : p.2 < H := by
    apply lt_of_le_of_ne hr.2.2.2
    intro he
    apply ht
    apply partial_eq_top_of_height T S s
    exact (segmentData_height T s.1).symm.trans he
  have hxr : x < W := by
    have hpr : (partialRight T S s, p.2) ∈ partialSupport T S s := ⟨⟨hlt.le, le_rfl⟩, rfl⟩
    exact hx.2.trans_le (partialSupport_mem_rectangle T S s hpr).2.1
  have hq : quadrantInside W H p (true, true) := ⟨⟨hr.1, hxr⟩, ⟨hr.2.2.1, hy⟩⟩
  obtain ⟨i, hi, _⟩ := T.existsUnique_quadrant_tile p (true, true) hq
  have hRay : RayPresent T p true := (rayPresent_iff_germ_at_support T s.1 _ _ _
    (segmentData_spec T s.1).1 (segmentData_spec T s.1).2 p hc true).mpr
    ⟨(partialStarts_bounds T S s.1 s.2.property).1.trans hx.1.le,
      hx.2.trans_le (partialStops_bounds T S s.1 (partialRight_spec T S s).1).2⟩
  have hn := (T.horizontalRay_iff_not_other p true true i hi).mp hRay
  have he : p.2 = (T.tile i).y := by
    rcases lt_or_eq_of_le hi.2.1 with hh | hh
    · exact (hn ⟨hi.1, ⟨hh, hi.2.2.le⟩⟩).elim
    · exact hh.symm
  have hside : p ∈ sideSet T (i, .lower) := ⟨axisGerm_closed hi.1, he⟩
  exact ⟨i, partialSide_eq_of_interior T S (i, .lower) s p hside hp hx⟩

theorem partial_directed_to_bottom (s : PartialComponent T S) :
    ReflTransGen (partialNetwork T S).Step s (partialBottom T S) := by
  let : Finite (PartialComponent T S) := finite_partialComponents T S
  exact (partialNetwork T S).directed_to_sink (partialPotential T S) (partialBottom T S)
    (partial_current_pos T S) (partial_exists_tail T S) s

theorem partial_connected (s t : PartialComponent T S) : (partialNetwork T S).Reaches s t :=
  (partialNetwork T S).reaches_of_common_sink (partial_directed_to_bottom T S s)
    (partial_directed_to_bottom T S t)

theorem partial_exists_distinct_edges (s : PartialComponent T S) (hb : s ≠ partialBottom T S)
    (ht : s ≠ partialTop T S) :
    ∃ i j : Fin n, i ≠ j ∧ (partialNetwork T S).tail i = s ∧ (partialNetwork T S).head j = s := by
  obtain ⟨i,hi⟩ := partial_exists_tail T S s hb
  obtain ⟨j,hj⟩ := partial_exists_head T S s ht
  refine ⟨i,j,?_,hi,hj⟩
  intro he
  subst j
  exact partial_no_loop T S i (hi.trans hj.symm)

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.partialSide_eq_of_interior
#print axioms Theorie.Pavages.HorizontalSides.partialPotential_side
#print axioms Theorie.Pavages.HorizontalSides.partialPotential_tail
#print axioms Theorie.Pavages.HorizontalSides.partialPotential_head
#print axioms Theorie.Pavages.HorizontalSides.partialPotential_mem_Icc
#print axioms Theorie.Pavages.HorizontalSides.partial_eq_bottom_of_height
#print axioms Theorie.Pavages.HorizontalSides.partial_eq_top_of_height
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_mem_rectangle
#print axioms Theorie.Pavages.HorizontalSides.partial_left_mem
#print axioms Theorie.Pavages.HorizontalSides.partial_right_mem
#print axioms Theorie.Pavages.HorizontalSides.partial_midpoint_mem
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_isCompact
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_isConnected
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_height
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_interior_disjoint
#print axioms Theorie.Pavages.HorizontalSides.partial_exists_tail
#print axioms Theorie.Pavages.HorizontalSides.partial_exists_head
#print axioms Theorie.Pavages.HorizontalSides.partial_directed_to_bottom
#print axioms Theorie.Pavages.HorizontalSides.partial_connected
#print axioms Theorie.Pavages.HorizontalSides.partial_exists_distinct_edges
