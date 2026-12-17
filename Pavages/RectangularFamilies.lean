import Pavages.TileFamilies
import Pavages.PartialCutGeometry

/-! # Rectangular subfamilies and their exterior
Preparatory lemmas for the composition-to-separation implication. No
converse is claimed here; the crossing analysis remains a separate step. -/
open Set
namespace Theorie.Pavages

/-- An open interval meeting a nondegenerate closed interval also meets
its interior. -/
theorem exists_strict_interval_overlap {a b c d x : ℝ} (hx : x ∈ Ioo a b)
    (hy : x ∈ Icc c d) (hcd : c < d) : ∃ t ∈ Ioo a b, t ∈ Ioo c d := by
  have h : max a c < min b d := by
    apply max_lt_iff.mpr
    exact ⟨lt_min (hx.1.trans hx.2) (hx.1.trans_le hy.2),
      lt_min (hy.1.trans_lt hx.2) hcd⟩
  let t := (max a c + min b d) / 2
  have hl : max a c < t := by dsimp [t]; linarith
  have hr : t < min b d := by dsimp [t]; linarith
  exact ⟨t,⟨(le_max_left _ _).trans_lt hl,hr.trans_le (min_le_left _ _)⟩,
    ⟨(le_max_right _ _).trans_lt hl,hr.trans_le (min_le_right _ _)⟩⟩

/-- A square interior meeting another closed square forces their interiors
 to meet. -/
theorem Square.interiors_meet_of_interior_carrier {s t : Square} {p : ℝ × ℝ}
    (hs : p ∈ s.interior) (ht : p ∈ t.carrier) : (s.interior ∩ t.interior).Nonempty := by
  obtain ⟨x,hxs,hxt⟩ := exists_strict_interval_overlap (x := p.1)
    (show p.1 ∈ Ioo s.x (s.x+s.side) from ⟨hs.1,hs.2.1⟩)
    (show p.1 ∈ Icc t.x (t.x+t.side) from ⟨ht.1,ht.2.1⟩) (by linarith [t.side_pos])
  obtain ⟨y,hys,hyt⟩ := exists_strict_interval_overlap (x := p.2)
    (show p.2 ∈ Ioo s.y (s.y+s.side) from hs.2.2)
    (show p.2 ∈ Icc t.y (t.y+t.side) from ht.2.2) (by linarith [t.side_pos])
  exact ⟨(x,y),⟨hxs.1,hxs.2,hys.1,hys.2⟩,⟨hxt.1,hxt.2,hyt.1,hyt.2⟩⟩

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

theorem Tiling.interiors_disjoint_other_carrier {i j : Fin n} (hne : i ≠ j) :
    Disjoint (T.tile i).interior (T.tile j).carrier := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  obtain ⟨q,hqi,hqj⟩ := Square.interiors_meet_of_interior_carrier hi hj
  exact Set.disjoint_left.mp (T.interiors_disjoint i j hne) hqi hqj

theorem tile_interior_disjoint_other_family {F : Set (Fin n)} {i : Fin n} (hi : i ∉ F) :
    Disjoint (T.tile i).interior (tileFamilyRegion T F) := by
  apply Set.disjoint_left.mpr
  intro p hp hF
  obtain ⟨j,hj,hjp⟩ := (mem_tileFamilyRegion T).mp hF
  have hne : i ≠ j := fun h => hi (by rw [h]; exact hj)
  exact Set.disjoint_left.mp (T.interiors_disjoint_other_carrier hne) hp hjp

def FamilyRectangle (F : Set (Fin n)) (l r a b : ℝ) : Prop :=
  tileFamilyRegion T F = Icc l r ×ˢ Icc a b

theorem familyRectangle_tile_subset {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) {i : Fin n} (hi : i ∈ F) :
    (T.tile i).carrier ⊆ Icc l r ×ˢ Icc a b := by
  intro p hp
  rw [← h]
  exact (mem_tileFamilyRegion T).mpr ⟨i,hi,hp⟩

theorem familyRectangle_tile_bounds {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) {i : Fin n} (hi : i ∈ F) :
    l ≤ (T.tile i).x ∧ (T.tile i).x + (T.tile i).side ≤ r ∧
      a ≤ (T.tile i).y ∧ (T.tile i).y + (T.tile i).side ≤ b := by
  have hlo : ((T.tile i).x, (T.tile i).y) ∈ (T.tile i).carrier := by
    change (T.tile i).x ≤ (T.tile i).x ∧ (T.tile i).x ≤ (T.tile i).x + (T.tile i).side ∧
      (T.tile i).y ≤ (T.tile i).y ∧ (T.tile i).y ≤ (T.tile i).y + (T.tile i).side
    exact ⟨le_rfl, by linarith [(T.tile i).side_pos], le_rfl, by linarith [(T.tile i).side_pos]⟩
  have hhi : ((T.tile i).x + (T.tile i).side, (T.tile i).y + (T.tile i).side) ∈ (T.tile i).carrier := by
    change (T.tile i).x ≤ (T.tile i).x + (T.tile i).side ∧
      (T.tile i).x + (T.tile i).side ≤ (T.tile i).x + (T.tile i).side ∧
      (T.tile i).y ≤ (T.tile i).y + (T.tile i).side ∧
      (T.tile i).y + (T.tile i).side ≤ (T.tile i).y + (T.tile i).side
    exact ⟨by linarith [(T.tile i).side_pos], le_rfl, by linarith [(T.tile i).side_pos], le_rfl⟩
  have hl := familyRectangle_tile_subset T h hi hlo
  have hr := familyRectangle_tile_subset T h hi hhi
  exact ⟨hl.1.1,hr.1.2,hl.2.1,hr.2.2⟩

theorem familyRectangle_xInterval_subset {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) {i : Fin n} (hi : i ∈ F) : tileXInterval T i ⊆ Icc l r := by
  intro x hx
  have hb := familyRectangle_tile_bounds T h hi
  exact ⟨hb.1.trans hx.1,hx.2.trans hb.2.1⟩

theorem familyRectangle_yInterval_subset {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) {i : Fin n} (hi : i ∈ F) : tileYInterval T i ⊆ Icc a b := by
  intro y hy
  have hb := familyRectangle_tile_bounds T h hi
  exact ⟨hb.2.2.1.trans hy.1,hy.2.trans hb.2.2.2⟩

theorem familyRectangle_inBand {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) : FamilyInBand T F a b :=
  fun _i hi => (familyRectangle_tile_bounds T h hi).2.2

theorem familyRectangle_regularFull {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) : FamilyRegularFull T F a b := by
  intro x z y _ hz hy
  rw [h] at hz ⊢
  exact ⟨hz.1,hy⟩

theorem familyRectangle_side_le_width {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) {i : Fin n} (hi : i ∈ F) : (T.tile i).side ≤ r-l := by
  have hb := familyRectangle_tile_bounds T h hi
  linarith [hb.1,hb.2.1]

theorem familyRectangle_side_le_height {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) {i : Fin n} (hi : i ∈ F) : (T.tile i).side ≤ b-a := by
  have hb := familyRectangle_tile_bounds T h hi
  linarith [hb.2.2.1,hb.2.2.2]

/-- An exterior square cannot meet the open subrectangle, even on its
own boundary. This follows by perturbing into the square's interior. -/
theorem familyRectangle_exterior_carrier_disjoint {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) {i : Fin n} (hi : i ∉ F) :
    Disjoint (T.tile i).carrier (Ioo l r ×ˢ Ioo a b) := by
  apply Set.disjoint_left.mpr
  intro p hp hrect
  obtain ⟨x,hxr,hxi⟩ := exists_strict_interval_overlap hrect.1
    (show p.1 ∈ Icc (T.tile i).x ((T.tile i).x+(T.tile i).side) from ⟨hp.1,hp.2.1⟩)
    (by linarith [(T.tile i).side_pos])
  obtain ⟨y,hyr,hyi⟩ := exists_strict_interval_overlap hrect.2
    (show p.2 ∈ Icc (T.tile i).y ((T.tile i).y+(T.tile i).side) from hp.2.2)
    (by linarith [(T.tile i).side_pos])
  have hI : (x,y) ∈ (T.tile i).interior := ⟨hxi.1,hxi.2,hyi.1,hyi.2⟩
  have hF : (x,y) ∈ tileFamilyRegion T F := by
    rw [h]
    exact ⟨⟨hxr.1.le,hxr.2.le⟩,⟨hyr.1.le,hyr.2.le⟩⟩
  exact Set.disjoint_left.mp (tile_interior_disjoint_other_family T hi) hI hF

namespace HorizontalSides

theorem familyRectangle_selected_side_height {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (j : SideIndex n) (hj : j.1 ∈ F) : sideHeight T j ∈ Icc a b := by
  have hb := familyRectangle_tile_bounds T h hj
  rcases j with ⟨i,k⟩
  cases k with
  | lower =>
    change a ≤ (T.tile i).y ∧ (T.tile i).y ≤ b
    exact ⟨hb.2.2.1,by linarith [hb.2.2.2,(T.tile i).side_pos]⟩
  | upper =>
    change a ≤ (T.tile i).y + (T.tile i).side ∧ (T.tile i).y + (T.tile i).side ≤ b
    exact ⟨by linarith [hb.2.2.1,(T.tile i).side_pos],hb.2.2.2⟩

theorem familyRectangle_exterior_side_disjoint {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (j : SideIndex n) (hj : j.1 ∉ F)
    (hy : sideHeight T j ∈ Ioo a b) : Disjoint (tileXInterval T j.1) (Ioo l r) := by
  apply Set.disjoint_left.mpr
  intro x hx hxr
  have hp : (x,sideHeight T j) ∈ sideSet T j := ⟨hx,rfl⟩
  exact Set.disjoint_left.mp (familyRectangle_exterior_carrier_disjoint T h hj)
    (side_subset_tile T j hp) ⟨hxr,hy⟩

/-- At intermediate heights every exterior horizontal side lies to one
side of the subrectangle. -/
theorem familyRectangle_exterior_side_left_or_right {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (j : SideIndex n) (hj : j.1 ∉ F)
    (hy : sideHeight T j ∈ Ioo a b) :
    (T.tile j.1).x + (T.tile j.1).side ≤ l ∨ r ≤ (T.tile j.1).x := by
  by_contra hn
  push Not at hn
  have hlt : max l (T.tile j.1).x < min r ((T.tile j.1).x+(T.tile j.1).side) := by
    apply max_lt_iff.mpr
    exact ⟨lt_min hlr hn.1,lt_min hn.2 (by linarith [(T.tile j.1).side_pos])⟩
  let x := (max l (T.tile j.1).x + min r ((T.tile j.1).x+(T.tile j.1).side))/2
  have hl : max l (T.tile j.1).x < x := by dsimp [x]; linarith
  have hr : x < min r ((T.tile j.1).x+(T.tile j.1).side) := by dsimp [x]; linarith
  have hxi : x ∈ tileXInterval T j.1 := ⟨(le_max_right _ _).trans hl.le,hr.le.trans (min_le_right _ _)⟩
  have hxr : x ∈ Ioo l r := ⟨(le_max_left _ _).trans_lt hl,hr.trans_le (min_le_left _ _)⟩
  exact Set.disjoint_left.mp (familyRectangle_exterior_side_disjoint T h j hj hy) hxi hxr

end HorizontalSides
end Theorie.Pavages

#print axioms Theorie.Pavages.exists_strict_interval_overlap
#print axioms Theorie.Pavages.Square.interiors_meet_of_interior_carrier
#print axioms Theorie.Pavages.Tiling.interiors_disjoint_other_carrier
#print axioms Theorie.Pavages.tile_interior_disjoint_other_family
#print axioms Theorie.Pavages.FamilyRectangle
#print axioms Theorie.Pavages.familyRectangle_tile_subset
#print axioms Theorie.Pavages.familyRectangle_tile_bounds
#print axioms Theorie.Pavages.familyRectangle_xInterval_subset
#print axioms Theorie.Pavages.familyRectangle_yInterval_subset
#print axioms Theorie.Pavages.familyRectangle_inBand
#print axioms Theorie.Pavages.familyRectangle_regularFull
#print axioms Theorie.Pavages.familyRectangle_side_le_width
#print axioms Theorie.Pavages.familyRectangle_side_le_height
#print axioms Theorie.Pavages.familyRectangle_exterior_carrier_disjoint
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_selected_side_height
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_exterior_side_disjoint
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_exterior_side_left_or_right
