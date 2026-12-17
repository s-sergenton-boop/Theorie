import Graphes.TrackContraction
import Pavages.RectangularFamilies
import Pavages.PartialCutGeometry

/-! # Horizontal track layouts for partially resolved tilings
No perfection or simplicity hypothesis. The tile midline supplies a track,
and each partial support supplies the interval at its vertex. -/
open Set Theorie.Reseaux Theorie.Topologie
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n) (S : Finset (ℝ × ℝ))

noncomputable def tileTrack (i : Fin n) : ℝ := (T.tile i).x + (T.tile i).side/2

theorem tileTrack_mem (i : Fin n) : tileTrack T i ∈ Ioo (T.tile i).x ((T.tile i).x+(T.tile i).side) := by
  unfold tileTrack
  constructor <;> linarith [(T.tile i).side_pos]

theorem tileTrack_interior (i : Fin n) {y : ℝ}
    (hl : (T.tile i).y < y) (hr : y < (T.tile i).y+(T.tile i).side) :
    (tileTrack T i,y) ∈ (T.tile i).interior :=
  ⟨(tileTrack_mem T i).1,(tileTrack_mem T i).2,hl,hr⟩

/-- The interior of a tile is disjoint from every horizontal side, including
its own sides. -/
theorem interior_disjoint_side (i : Fin n) (j : SideIndex n) :
    Disjoint (T.tile i).interior (sideSet T j) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  by_cases he : i = j.1
  · obtain ⟨k,d⟩ := j
    change i = k at he
    subst k
    cases d
    · have h : p.2 = (T.tile i).y := hq.2
      exact (ne_of_gt hp.2.2.1) h
    · have h : p.2 = (T.tile i).y+(T.tile i).side := hq.2
      exact (ne_of_lt hp.2.2.2) h
  · exact Set.disjoint_left.mp (T.interiors_disjoint_other_carrier he) hp (side_subset_tile T j hq)

theorem interior_disjoint_partialSupport (i : Fin n) (v : PartialComponent T S) :
    Disjoint (T.tile i).interior (partialSupport T S v) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  rw [partialSupport_eq_union_sides T S v] at hq
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hq
  exact Set.disjoint_left.mp (interior_disjoint_side T i j.val) hp hj

theorem partial_intervals_separated (u v : PartialComponent T S) (hne : u ≠ v)
    (hy : partialPotential T S u = partialPotential T S v) :
    partialRight T S u ≤ v.2.val ∨ partialRight T S v ≤ u.2.val := by
  by_contra hn
  have h₁ : v.2.val < partialRight T S u := lt_of_not_ge (fun h => hn (Or.inl h))
  have h₂ : u.2.val < partialRight T S v := lt_of_not_ge (fun h => hn (Or.inr h))
  let x := (max u.2.val v.2.val + min (partialRight T S u) (partialRight T S v))/2
  have hm : max u.2.val v.2.val < min (partialRight T S u) (partialRight T S v) :=
    lt_min (max_lt (partialRight_spec T S u).2 h₁) (max_lt h₂ (partialRight_spec T S v).2)
  have hx₁ : max u.2.val v.2.val < x := by dsimp [x]; linarith
  have hx₂ : x < min (partialRight T S u) (partialRight T S v) := by dsimp [x]; linarith
  have hu : u.2.val < x ∧ x < partialRight T S u :=
    ⟨(le_max_left _ _).trans_lt hx₁,hx₂.trans_le (min_le_left _ _)⟩
  have hv : v.2.val < x ∧ x < partialRight T S v :=
    ⟨(le_max_right _ _).trans_lt hx₁,hx₂.trans_le (min_le_right _ _)⟩
  let p : ℝ × ℝ := (x,partialPotential T S u)
  have hpu : p ∈ partialSupport T S u := ⟨⟨hu.1.le,hu.2.le⟩,(segmentData_height T u.1).symm⟩
  have hpv : p ∈ partialSupport T S v :=
    ⟨⟨hv.1.le,hv.2.le⟩,hy.trans (segmentData_height T v.1).symm⟩
  exact partialSupport_interior_disjoint T S u v hne hpu hpv hu hv

theorem tileTrack_mem_partialSide (j : SideIndex n) :
    tileTrack T j.1 ∈ Ioo (partialSide T S j).2.val (partialRight T S (partialSide T S j)) :=
  ⟨(partialSide_spec T S j).2.1.trans_lt (tileTrack_mem T j.1).1,
    (tileTrack_mem T j.1).2.trans_le (partialSide_spec T S j).2.2⟩

theorem tileTrack_avoids_partial (i : Fin n) (v : PartialComponent T S)
    (hl : (T.tile i).y < partialPotential T S v)
    (hr : partialPotential T S v < (T.tile i).y+(T.tile i).side) :
    tileTrack T i ≤ v.2.val ∨ partialRight T S v ≤ tileTrack T i := by
  by_contra hn
  have h₁ : v.2.val < tileTrack T i := lt_of_not_ge (fun h => hn (Or.inl h))
  have h₂ : tileTrack T i < partialRight T S v := lt_of_not_ge (fun h => hn (Or.inr h))
  have hp : (tileTrack T i,partialPotential T S v) ∈ partialSupport T S v :=
    ⟨⟨h₁.le,h₂.le⟩,(segmentData_height T v.1).symm⟩
  exact Set.disjoint_left.mp (interior_disjoint_partialSupport T S i v) (tileTrack_interior T i hl hr) hp

theorem tileTrack_ne_of_overlap (i j : Fin n) (hne : i ≠ j) (y : ℝ)
    (hi : (T.tile i).y < y) (hi' : y < (T.tile i).y+(T.tile i).side)
    (hj : (T.tile j).y < y) (hj' : y < (T.tile j).y+(T.tile j).side) :
    tileTrack T i ≠ tileTrack T j := by
  intro he
  have hp := tileTrack_interior T i hi hi'
  have hq := tileTrack_interior T j hj hj'
  rw [← he] at hq
  exact Set.disjoint_left.mp (T.interiors_disjoint i j hne) hp hq

noncomputable def partialTrackLayout : (partialNetwork T S).TrackLayout where
  height := partialPotential T S
  left v := v.2.val
  right := partialRight T S
  track := tileTrack T
  nondegenerate v := (partialRight_spec T S v).2
  descends i := by
    rw [partialPotential_head T S,partialPotential_tail T S]
    linarith [(T.tile i).side_pos]
  ports i := ⟨tileTrack_mem_partialSide T S (i,.upper),tileTrack_mem_partialSide T S (i,.lower)⟩
  separated := partial_intervals_separated T S
  through_avoids := by
    intro i v hl hr
    rw [partialPotential_head T S] at hl
    rw [partialPotential_tail T S] at hr
    exact tileTrack_avoids_partial T S i v hl hr
  tracks_distinct := by
    intro i j h y hi hi' hj hj'
    rw [partialPotential_head T S] at hi hj
    rw [partialPotential_tail T S] at hi' hj'
    exact tileTrack_ne_of_overlap T i j h y hi hi' hj hj'

theorem partialNetwork_isPlaneDrawable : (partialNetwork T S).IsPlaneDrawable := by
  let : Finite (PartialComponent T S) := finite_partialComponents T S
  exact (partialTrackLayout T S).isPlaneDrawable

theorem exists_partialPlaneDrawing_in_rectangle :
    ∃ P : (partialNetwork T S).PlaneDrawing,
      (∀ v, P.vertex v = ((v.2.val+partialRight T S v)/2,partialPotential T S v)) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → P.curve i t ∈ rectangle W H := by
  let : Finite (PartialComponent T S) := finite_partialComponents T S
  let L := partialTrackLayout T S
  have hl (v : PartialComponent T S) : 0 ≤ L.left v :=
    (partialSupport_mem_rectangle T S v (partial_left_mem T S v)).1
  have hr (v : PartialComponent T S) : L.right v ≤ W :=
    (partialSupport_mem_rectangle T S v (partial_right_mem T S v)).2.1
  obtain ⟨P,hv,he⟩ := L.exists_planeDrawing_in_box 0 W 0 H hl hr (partialPotential_mem_Icc T S)
  refine ⟨P,hv,?_⟩
  intro i t ht
  have hp := he i t ht
  exact ⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2⟩

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.tileTrack
#print axioms Theorie.Pavages.HorizontalSides.tileTrack_mem
#print axioms Theorie.Pavages.HorizontalSides.tileTrack_interior
#print axioms Theorie.Pavages.HorizontalSides.interior_disjoint_side
#print axioms Theorie.Pavages.HorizontalSides.interior_disjoint_partialSupport
#print axioms Theorie.Pavages.HorizontalSides.partial_intervals_separated
#print axioms Theorie.Pavages.HorizontalSides.tileTrack_mem_partialSide
#print axioms Theorie.Pavages.HorizontalSides.tileTrack_avoids_partial
#print axioms Theorie.Pavages.HorizontalSides.tileTrack_ne_of_overlap
#print axioms Theorie.Pavages.HorizontalSides.partialTrackLayout
#print axioms Theorie.Pavages.HorizontalSides.partialNetwork_isPlaneDrawable
#print axioms Theorie.Pavages.HorizontalSides.exists_partialPlaneDrawing_in_rectangle
