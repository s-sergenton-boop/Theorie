import Pavages.RectangleBoundary

/-! # Crossings along the vertical boundary of a rectangular family
No square straddles a vertical boundary at a strictly intermediate height.
Thus a horizontal component spanning that boundary has four local rays. -/
open Set Theorie.Topologie
namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- A square that straddles the left boundary cannot meet an intermediate
height of the subrectangle. -/
theorem familyRectangle_no_straddle_left {F : Set (Fin n)} {l r a b y : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (hy : y ∈ Ioo a b)
    (i : Fin n) (hyi : y ∈ tileYInterval T i) :
    ¬ ((T.tile i).x < l ∧ l < (T.tile i).x + (T.tile i).side) := by
  rintro ⟨hleft,hright⟩
  by_cases hi : i ∈ F
  · exact (not_lt_of_ge (familyRectangle_tile_bounds T h hi).1) hleft
  · let x := (l + min r ((T.tile i).x+(T.tile i).side))/2
    have hm : l < min r ((T.tile i).x+(T.tile i).side) := lt_min hlr hright
    have hxl : l < x := by dsimp [x]; linarith
    have hxr : x < min r ((T.tile i).x+(T.tile i).side) := by dsimp [x]; linarith
    have hpi : (x,y) ∈ (T.tile i).carrier :=
      ⟨hleft.le.trans hxl.le,hxr.le.trans (min_le_right _ _),hyi.1,hyi.2⟩
    exact Set.disjoint_left.mp (familyRectangle_exterior_carrier_disjoint T h hi) hpi
      ⟨⟨hxl,hxr.trans_le (min_le_left _ _)⟩,hy⟩

theorem familyRectangle_no_straddle_right {F : Set (Fin n)} {l r a b y : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (hy : y ∈ Ioo a b)
    (i : Fin n) (hyi : y ∈ tileYInterval T i) :
    ¬ ((T.tile i).x < r ∧ r < (T.tile i).x + (T.tile i).side) := by
  rintro ⟨hleft,hright⟩
  by_cases hi : i ∈ F
  · exact (not_lt_of_ge (familyRectangle_tile_bounds T h hi).2.1) hright
  · let x := (max l (T.tile i).x + r)/2
    have hm : max l (T.tile i).x < r := max_lt hlr hleft
    have hxl : max l (T.tile i).x < x := by dsimp [x]; linarith
    have hxr : x < r := by dsimp [x]; linarith
    have hpi : (x,y) ∈ (T.tile i).carrier :=
      ⟨(le_max_right _ _).trans hxl.le,hxr.le.trans hright.le,hyi.1,hyi.2⟩
    exact Set.disjoint_left.mp (familyRectangle_exterior_carrier_disjoint T h hi) hpi
      ⟨⟨(le_max_left _ _).trans_lt hxl,hxr⟩,hy⟩

theorem familyRectangle_no_straddle {F : Set (Fin n)} {l r a b : ℝ} {p : ℝ × ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r)
    (hx : p.1 = l ∨ p.1 = r) (hy : p.2 ∈ Ioo a b)
    (i : Fin n) (hyi : p.2 ∈ tileYInterval T i) :
    ¬ ((T.tile i).x < p.1 ∧ p.1 < (T.tile i).x + (T.tile i).side) := by
  rcases hx with hx | hx
  · rw [hx]; exact familyRectangle_no_straddle_left T h hlr hy i hyi
  · rw [hx]; exact familyRectangle_no_straddle_right T h hlr hy i hyi

namespace HorizontalSides

theorem support_strict_x_inside (c : HComponent T) {p : ℝ × ℝ}
    (hp : p ∈ support T c)
    (hx : (segmentData T c).1 < p.1 ∧ p.1 < (segmentData T c).2.1) :
    0 < p.1 ∧ p.1 < W := by
  have hs := (segmentData_spec T c).2
  have hy : p.2 = (segmentData T c).2.2 := by rw [hs] at hp; exact hp.2
  have hl : ((segmentData T c).1,p.2) ∈ support T c := by
    rw [hs]; exact ⟨⟨le_rfl,(segmentData_spec T c).1.le⟩,hy⟩
  have hr : ((segmentData T c).2.1,p.2) ∈ support T c := by
    rw [hs]; exact ⟨⟨(segmentData_spec T c).1.le,le_rfl⟩,hy⟩
  exact ⟨(split_original_support_mem_rectangle T c hl).1.trans_lt hx.1,
    hx.2.trans_le (split_original_support_mem_rectangle T c hr).2.1⟩

theorem support_strict_horizontalRays (c : HComponent T) {p : ℝ × ℝ}
    (hp : p ∈ support T c)
    (hx : (segmentData T c).1 < p.1 ∧ p.1 < (segmentData T c).2.1) (d : Bool) :
    RayPresent T p d :=
  (rayPresent_iff_germ_at_support T c _ _ _ (segmentData_spec T c).1
    (segmentData_spec T c).2 p hp d).mpr (axisGerm_of_strict hx d)

theorem familyRectangle_verticalRay {F : Set (Fin n)} {l r a b : ℝ} {p : ℝ × ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (hx : p.1 = l ∨ p.1 = r)
    (hy : p.2 ∈ Ioo a b) (hxp : 0 < p.1 ∧ p.1 < W) (d : Bool) :
    T.VerticalRayPresent p d := by
  have hb := familyRectangle_outer_bounds T h hlr (hy.1.trans hy.2)
  have hyp : 0 < p.2 ∧ p.2 < H := ⟨hb.2.2.1.trans_lt hy.1,hy.2.trans_le hb.2.2.2⟩
  have hq : quadrantInside W H p (true,d) := ⟨axisGerm_of_strict hxp true,axisGerm_of_strict hyp d⟩
  obtain ⟨i,hi,_⟩ := T.existsUnique_quadrant_tile p (true,d) hq
  apply (T.verticalRay_iff_not_other p true d i hi).mpr
  intro hj
  exact familyRectangle_no_straddle T h hlr hx hy i (axisGerm_closed hi.2)
    ((axisGerm_both_iff _ _ _).mp ⟨hj.1,hi.1⟩)

/-- At a point with all four rays, the upper-right quadrant is occupied by
a tile whose lower left corner is that point. -/
theorem exists_lower_left_of_four_rays {p : ℝ × ℝ}
    (hx : 0 < p.1 ∧ p.1 < W) (hy : 0 < p.2 ∧ p.2 < H)
    (hh : RayPresent T p true) (hv : T.VerticalRayPresent p true) :
    ∃ i : Fin n, p = ((T.tile i).x,(T.tile i).y) := by
  have hq : quadrantInside W H p (true,true) := ⟨axisGerm_of_strict hx true,axisGerm_of_strict hy true⟩
  obtain ⟨i,hi,_⟩ := T.existsUnique_quadrant_tile p (true,true) hq
  have hx' : (T.tile i).x ≤ p.1 ∧ p.1 < (T.tile i).x + (T.tile i).side := hi.1
  have hy' : (T.tile i).y ≤ p.2 ∧ p.2 < (T.tile i).y + (T.tile i).side := hi.2
  have hxl : p.1 = (T.tile i).x := by
    apply le_antisymm _ hx'.1
    by_contra hn
    have hlt : (T.tile i).x < p.1 := lt_of_not_ge hn
    exact ((T.verticalRay_iff_not_other p true true i hi).mp hv)
      ⟨axisGerm_of_strict ⟨hlt,hx'.2⟩ false,hi.2⟩
  have hyl : p.2 = (T.tile i).y := by
    apply le_antisymm _ hy'.1
    by_contra hn
    have hlt : (T.tile i).y < p.2 := lt_of_not_ge hn
    exact ((T.horizontalRay_iff_not_other p true true i hi).mp hh)
      ⟨hi.1,axisGerm_of_strict ⟨hlt,hy'.2⟩ false⟩
  exact ⟨i,Prod.ext hxl hyl⟩

/-- Four rays at a known corner give a crossing by the local junction count. -/
theorem crossing_of_corner_four_rays {p : ℝ × ℝ} (hc : p ∈ T.cornerPoints)
    (hh : ∀ d : Bool, RayPresent T p d) (hv : ∀ d : Bool, T.VerticalRayPresent p d) :
    p ∈ T.crossingPoints := by
  classical
  have he : T.horizontalRaySigns p = Finset.univ := by
    ext d
    exact ⟨fun _ => Finset.mem_univ _,fun _ => (T.mem_horizontalRaySigns p d).mpr (hh d)⟩
  have hf : T.verticalRaySigns p = Finset.univ := by
    ext d
    exact ⟨fun _ => Finset.mem_univ _,fun _ => (T.mem_verticalRaySigns p d).mpr (hv d)⟩
  have h₁ : (T.horizontalRaySigns p).card = 2 := by rw [he]; decide
  have h₂ : (T.verticalRaySigns p).card = 2 := by rw [hf]; decide
  have hj := T.junction_ray_counts hc
  rw [h₁,h₂] at hj
  apply (T.mem_crossingPoints_iff p).mpr
  refine ⟨hc,?_⟩
  omega

/-- The lower-left corner is among the indexed corner points. -/
theorem lower_left_mem_cornerPoints (i : Fin n) :
    ((T.tile i).x,(T.tile i).y) ∈ T.cornerPoints := by
  classical
  exact Finset.mem_image.mpr ⟨⟨i,true,true⟩,Finset.mem_univ _,rfl⟩

/-- A closed horizontal support spanning the vertical boundary of a
rectangular family at an intermediate height meets it at a crossing. -/
theorem familyRectangle_crossing_of_strict_support {F : Set (Fin n)} {l r a b : ℝ}
    {p : ℝ × ℝ} (h : FamilyRectangle T F l r a b) (hlr : l < r)
    (hx : p.1 = l ∨ p.1 = r) (hy : p.2 ∈ Ioo a b)
    (c : HComponent T) (hp : p ∈ support T c)
    (hs : (segmentData T c).1 < p.1 ∧ p.1 < (segmentData T c).2.1) :
    p ∈ T.crossingPoints := by
  have hxp := support_strict_x_inside T c hp hs
  have hb := familyRectangle_outer_bounds T h hlr (hy.1.trans hy.2)
  have hyp : 0 < p.2 ∧ p.2 < H := ⟨hb.2.2.1.trans_lt hy.1,hy.2.trans_le hb.2.2.2⟩
  have hh (d : Bool) : RayPresent T p d := support_strict_horizontalRays T c hp hs d
  have hv (d : Bool) : T.VerticalRayPresent p d := familyRectangle_verticalRay T h hlr hx hy hxp d
  obtain ⟨i,hi⟩ := exists_lower_left_of_four_rays T hxp hyp (hh true) (hv true)
  have hc : p ∈ T.cornerPoints := by rw [hi]; exact lower_left_mem_cornerPoints T i
  exact crossing_of_corner_four_rays T hc hh hv

/-- The crossing just identified is retained in the chosen resolution. -/
theorem familyRectangle_selectedCut {F : Set (Fin n)} {l r a b x : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (hx : x = l ∨ x = r)
    (c : HComponent T) (hy : (segmentData T c).2.2 ∈ Ioo a b)
    (hs : (segmentData T c).1 < x ∧ x < (segmentData T c).2.1) :
    x ∈ selectedCuts T (rectangleCuts T l r a b) c := by
  let p : ℝ × ℝ := (x,(segmentData T c).2.2)
  have hp : p ∈ support T c := by
    rw [(segmentData_spec T c).2]
    exact ⟨⟨hs.1.le,hs.2.le⟩,rfl⟩
  have hc := familyRectangle_crossing_of_strict_support T (p := p) h hlr hx hy c hp hs
  exact (mem_selectedCuts_iff T _ c x).mpr
    ⟨(mem_crossingAbscissae_iff T c x).mpr ⟨hc,hp⟩,
      (mem_rectangleCuts_iff T l r a b p).mpr ⟨hc,hx,hy.1,hy.2⟩⟩

end HorizontalSides
end Theorie.Pavages

#print axioms Theorie.Pavages.familyRectangle_no_straddle_left
#print axioms Theorie.Pavages.familyRectangle_no_straddle_right
#print axioms Theorie.Pavages.familyRectangle_no_straddle
#print axioms Theorie.Pavages.HorizontalSides.support_strict_x_inside
#print axioms Theorie.Pavages.HorizontalSides.support_strict_horizontalRays
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_verticalRay
#print axioms Theorie.Pavages.HorizontalSides.exists_lower_left_of_four_rays
#print axioms Theorie.Pavages.HorizontalSides.crossing_of_corner_four_rays
#print axioms Theorie.Pavages.HorizontalSides.lower_left_mem_cornerPoints
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_crossing_of_strict_support
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_selectedCut
