import Pavages.SplitComponents

/-! # The horizontally split network and its connectivity -/
open scoped BigOperators
open Set Theorie.Topologie Theorie.Reseaux
namespace Theorie.Pavages
namespace HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

noncomputable def splitNetwork : Network (SplitComponent T) (Fin n) :=
  ⟨fun i => splitSide T (i, .upper), fun i => splitSide T (i, .lower)⟩

noncomputable def splitPotential (s : SplitComponent T) : ℝ := componentPotential T s.1

noncomputable def splitBottom : SplitComponent T := firstSplit T (bottomPole T)
noncomputable def splitTop : SplitComponent T := firstSplit T (topPole T)

theorem split_projection_surjective : Function.Surjective (fun s : SplitComponent T => s.1) := by
  intro c
  exact ⟨firstSplit T c, rfl⟩

theorem split_projection_edges (i : Fin n) :
    ((splitNetwork T).tail i).1 = (componentNetwork T).tail i ∧
    ((splitNetwork T).head i).1 = (componentNetwork T).head i :=
  ⟨(splitSide_spec T (i, .upper)).1, (splitSide_spec T (i, .lower)).1⟩

theorem split_current (i : Fin n) : (splitNetwork T).current (splitPotential T) i = (T.tile i).side := by
  change componentPotential T ((splitNetwork T).tail i).1 -
    componentPotential T ((splitNetwork T).head i).1 = _
  rw [(split_projection_edges T i).1, (split_projection_edges T i).2]
  exact componentNetwork_current T i

theorem split_current_pos (i : Fin n) : 0 < (splitNetwork T).current (splitPotential T) i := by
  rw [split_current T]
  exact (T.tile i).side_pos

theorem splitPotential_bottom : splitPotential T (splitBottom T) = 0 := componentPotential_bottom T

theorem splitPotential_top : splitPotential T (splitTop T) = H := componentPotential_top T

theorem split_no_loop (i : Fin n) : (splitNetwork T).tail i ≠ (splitNetwork T).head i := by
  intro he
  have hp := split_current_pos T i
  rw [Network.current, he, sub_self] at hp
  exact (lt_irrefl _) hp

theorem splitTop_ne_splitBottom : splitTop T ≠ splitBottom T := by
  intro h
  exact topPole_ne_bottomPole T (congrArg Sigma.fst h)

theorem split_eq_bottom_of_height (s : SplitComponent T) (h : splitPotential T s = 0) :
    s = splitBottom T := by
  have hp : endpointPoint T (s.1, true) ∈ support T s.1 :=
    endpointPoint_mem_support T (s.1, true)
  have hy : (segmentData T s.1).2.2 = 0 := (segmentData_height T s.1).trans h
  have hR := split_original_support_mem_rectangle T s.1 hp
  have hpb : endpointPoint T (s.1, true) ∈ support T (bottomPole T) := by
    rw [support_bottomPole T]
    exact ⟨⟨hR.1, hR.2.1⟩, hy⟩
  have hc : s.1 = bottomPole T := by
    by_contra hn
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn) hp hpb
  have hn := crossingAbscissae_eq_empty_of_boundary_height T s.1 (Or.inl hy)
  simpa [splitBottom, hc] using eq_firstSplit_of_no_crossings T s hn

theorem split_eq_top_of_height (s : SplitComponent T) (h : splitPotential T s = H) :
    s = splitTop T := by
  have hp : endpointPoint T (s.1, true) ∈ support T s.1 :=
    endpointPoint_mem_support T (s.1, true)
  have hy : (segmentData T s.1).2.2 = H := (segmentData_height T s.1).trans h
  have hR := split_original_support_mem_rectangle T s.1 hp
  have hpt : endpointPoint T (s.1, true) ∈ support T (topPole T) := by
    rw [support_topPole T]
    exact ⟨⟨hR.1, hR.2.1⟩, hy⟩
  have hc : s.1 = topPole T := by
    by_contra hn
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn) hp hpt
  have hn := crossingAbscissae_eq_empty_of_boundary_height T s.1 (Or.inr hy)
  simpa [splitTop, hc] using eq_firstSplit_of_no_crossings T s hn

/-- Every cut other than the bottom has a tile immediately below it. -/
theorem split_exists_tail (s : SplitComponent T) (hb : s ≠ splitBottom T) :
    ∃ i : Fin n, (splitNetwork T).tail i = s := by
  let x := (s.2.val + splitRight T s) / 2
  let p : ℝ × ℝ := (x, (segmentData T s.1).2.2)
  have hlt := (splitRight_spec T s).2
  have hx : s.2.val < x ∧ x < splitRight T s := by dsimp [x]; constructor <;> linarith
  have hp : p ∈ splitSupport T s := ⟨⟨hx.1.le, hx.2.le⟩, rfl⟩
  have hc := splitSupport_subset T s hp
  have hr := split_original_support_mem_rectangle T s.1 hc
  have hy : 0 < p.2 := by
    apply lt_of_le_of_ne hr.2.2.1
    intro he
    apply hb
    apply split_eq_bottom_of_height T s
    exact (segmentData_height T s.1).symm.trans he.symm
  have hxr : x < W := by
    have hpr : (splitRight T s, p.2) ∈ splitSupport T s := ⟨⟨hlt.le, le_rfl⟩, rfl⟩
    exact hx.2.trans_le (split_original_support_mem_rectangle T s.1 (splitSupport_subset T s hpr)).2.1
  have hq : quadrantInside W H p (true, false) := ⟨⟨hr.1, hxr⟩, ⟨hy, hr.2.2.2⟩⟩
  obtain ⟨i, hi, _⟩ := T.existsUnique_quadrant_tile p (true, false) hq
  have hRay : RayPresent T p true := (rayPresent_iff_germ_at_support T s.1 _ _ _
    (segmentData_spec T s.1).1 (segmentData_spec T s.1).2 p hc true).mpr
    ⟨(splitStarts_bounds T s.1 s.2.property).1.trans hx.1.le,
      hx.2.trans_le (splitStops_bounds T s.1 (splitRight_spec T s).1).2⟩
  have hn := (T.horizontalRay_iff_not_other p true false i hi).mp hRay
  have he : p.2 = (T.tile i).y + (T.tile i).side := by
    rcases lt_or_eq_of_le hi.2.2 with hh | hh
    · exact (hn ⟨hi.1, ⟨hi.2.1.le, hh⟩⟩).elim
    · exact hh
  have hside : p ∈ sideSet T (i, .upper) := ⟨axisGerm_closed hi.1, he⟩
  exact ⟨i, splitSide_eq_of_interior T (i, .upper) s p hside hp hx⟩

open Relation in
theorem split_directed_to_bottom (s : SplitComponent T) :
    ReflTransGen (splitNetwork T).Step s (splitBottom T) := by
  let : Finite (SplitComponent T) := finite_splitComponents T
  exact (splitNetwork T).directed_to_sink (splitPotential T) (splitBottom T)
    (split_current_pos T) (split_exists_tail T) s

theorem split_connected (s t : SplitComponent T) : (splitNetwork T).Reaches s t :=
  (splitNetwork T).reaches_of_common_sink (split_directed_to_bottom T s) (split_directed_to_bottom T t)

end HorizontalSides

#print axioms HorizontalSides.splitNetwork
#print axioms HorizontalSides.splitPotential
#print axioms HorizontalSides.splitBottom
#print axioms HorizontalSides.splitTop
#print axioms HorizontalSides.split_projection_surjective
#print axioms HorizontalSides.split_projection_edges
#print axioms HorizontalSides.split_current
#print axioms HorizontalSides.split_current_pos
#print axioms HorizontalSides.splitPotential_bottom
#print axioms HorizontalSides.splitPotential_top
#print axioms HorizontalSides.split_no_loop
#print axioms HorizontalSides.splitTop_ne_splitBottom
#print axioms HorizontalSides.split_eq_bottom_of_height
#print axioms HorizontalSides.split_eq_top_of_height
#print axioms HorizontalSides.split_exists_tail
#print axioms HorizontalSides.split_directed_to_bottom
#print axioms HorizontalSides.split_connected

end Theorie.Pavages
