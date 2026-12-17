import Pavages.RectangularFamilies
import Interfaces.PartialSeparatingSections

/-! # Horizontal boundaries of rectangular tile families
A boundary segment of a nondegenerate rectangular family is covered by
its horizontal tile sides and is contained in a single closed component. -/
open Set Theorie.Topologie
namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- The nondegenerate subrectangle is inside the ambient rectangle. -/
theorem familyRectangle_outer_bounds {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (hab : a < b) :
    0 ≤ l ∧ r ≤ W ∧ 0 ≤ a ∧ b ≤ H := by
  have h₁ : (l,a) ∈ tileFamilyRegion T F := by
    rw [h]; exact ⟨⟨le_rfl,hlr.le⟩,⟨le_rfl,hab.le⟩⟩
  have h₂ : (r,b) ∈ tileFamilyRegion T F := by
    rw [h]; exact ⟨⟨hlr.le,le_rfl⟩,⟨hab.le,le_rfl⟩⟩
  have hp := tileFamilyRegion_subset_rectangle T F h₁
  have hq := tileFamilyRegion_subset_rectangle T F h₂
  exact ⟨hp.1,hq.2.1,hp.2.2.1,hq.2.2.2⟩

/-- Every point on the lower boundary lies on a lower side of a selected tile. -/
theorem familyRectangle_exists_lower_side {F : Set (Fin n)} {l r a b x : ℝ}
    (h : FamilyRectangle T F l r a b) (hab : a ≤ b) (hx : x ∈ Icc l r) :
    ∃ i ∈ F, (x,a) ∈ HorizontalSides.sideSet T (i,.lower) := by
  have hp : (x,a) ∈ tileFamilyRegion T F := by rw [h]; exact ⟨hx,le_rfl,hab⟩
  obtain ⟨i,hi,hpi⟩ := (mem_tileFamilyRegion T).mp hp
  have hb := familyRectangle_tile_bounds T h hi
  exact ⟨i,hi,⟨⟨hpi.1,hpi.2.1⟩,le_antisymm hb.2.2.1 hpi.2.2.1⟩⟩

/-- Every point on the upper boundary lies on an upper side of a selected tile. -/
theorem familyRectangle_exists_upper_side {F : Set (Fin n)} {l r a b x : ℝ}
    (h : FamilyRectangle T F l r a b) (hab : a ≤ b) (hx : x ∈ Icc l r) :
    ∃ i ∈ F, (x,b) ∈ HorizontalSides.sideSet T (i,.upper) := by
  have hp : (x,b) ∈ tileFamilyRegion T F := by rw [h]; exact ⟨hx,hab,le_rfl⟩
  obtain ⟨i,hi,hpi⟩ := (mem_tileFamilyRegion T).mp hp
  have hb := familyRectangle_tile_bounds T h hi
  exact ⟨i,hi,⟨⟨hpi.1,hpi.2.1⟩,le_antisymm hpi.2.2.2 hb.2.2.2⟩⟩

namespace HorizontalSides

theorem familyRectangle_boundary_subset_sides {F : Set (Fin n)} {l r a b y : ℝ}
    (h : FamilyRectangle T F l r a b) (hab : a ≤ b) (hy : y = a ∨ y = b) :
    Icc l r ×ˢ ({y} : Set ℝ) ⊆ ⋃ j, sideSet T j := by
  rintro ⟨x,z⟩ hp
  have he : z = y := hp.2
  subst z
  rcases hy with rfl | rfl
  · obtain ⟨i,_,hi⟩ := familyRectangle_exists_lower_side T h hab hp.1
    exact Set.mem_iUnion.mpr ⟨(i,.lower),hi⟩
  · obtain ⟨i,_,hi⟩ := familyRectangle_exists_upper_side T h hab hp.1
    exact Set.mem_iUnion.mpr ⟨(i,.upper),hi⟩

/-- Any connected horizontal segment contained in the side union is contained
in the component of each of its points. -/
theorem horizontal_segment_subset_support {l r y : ℝ} (hlr : l ≤ r)
    (h : Icc l r ×ˢ ({y} : Set ℝ) ⊆ ⋃ j, sideSet T j)
    (c : HComponent T) {p : ℝ × ℝ} (hp : p ∈ Icc l r ×ˢ ({y} : Set ℝ))
    (hc : p ∈ support T c) : Icc l r ×ˢ ({y} : Set ℝ) ⊆ support T c := by
  rw [support_eq_component T c hc]
  exact ((isConnected_Icc hlr).prod isConnected_singleton).isPreconnected.subset_connectedComponentIn hp h

theorem familyRectangle_boundary_component {F : Set (Fin n)} {l r a b y : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l ≤ r) (hab : a ≤ b) (hy : y = a ∨ y = b) :
    ∃ c : HComponent T, Icc l r ×ˢ ({y} : Set ℝ) ⊆ support T c := by
  have hs := familyRectangle_boundary_subset_sides T h hab hy
  have hp : (l,y) ∈ Icc l r ×ˢ ({y} : Set ℝ) := ⟨⟨le_rfl,hlr⟩,rfl⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hs hp)
  exact ⟨sideComponent T j,horizontal_segment_subset_support T hlr hs _ hp
    (sideSet_subset_support T j hj)⟩

theorem familyRectangle_boundary_component_height {l r y : ℝ} {c : HComponent T}
    (hlr : l ≤ r) (h : Icc l r ×ˢ ({y} : Set ℝ) ⊆ support T c) :
    componentPotential T c = y :=
  (componentPotential_spec T c (h (show (l,y) ∈ Icc l r ×ˢ ({y} : Set ℝ) from ⟨⟨le_rfl,hlr⟩,rfl⟩))).symm

theorem familyRectangle_sideComponent_eq_boundary {F : Set (Fin n)} {l r a b y : ℝ}
    (h : FamilyRectangle T F l r a b) (c : HComponent T)
    (hc : Icc l r ×ˢ ({y} : Set ℝ) ⊆ support T c)
    (j : SideIndex n) (hj : j.1 ∈ F) (hy : sideHeight T j = y) :
    sideComponent T j = c := by
  have hb := familyRectangle_tile_bounds T h hj
  have hp : ((T.tile j.1).x,sideHeight T j) ∈ sideSet T j :=
    ⟨⟨le_rfl,by linarith [(T.tile j.1).side_pos]⟩,rfl⟩
  have hpc : ((T.tile j.1).x,sideHeight T j) ∈ support T c :=
    hc ⟨⟨hb.1,by linarith [hb.2.1,(T.tile j.1).side_pos]⟩,hy⟩
  by_contra hn
  exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn)
    (sideSet_subset_support T j hp) hpc

/-- Only crossings on the vertical boundary at strictly intermediate
heights are retained. The horizontal boundary is never cut. -/
noncomputable def rectangleCuts (l r a b : ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact T.crossingPoints.filter (fun p => (p.1 = l ∨ p.1 = r) ∧ a < p.2 ∧ p.2 < b)

theorem mem_rectangleCuts_iff (l r a b : ℝ) (p : ℝ × ℝ) :
    p ∈ rectangleCuts T l r a b ↔ p ∈ T.crossingPoints ∧
      (p.1 = l ∨ p.1 = r) ∧ a < p.2 ∧ p.2 < b := by
  classical
  exact Finset.mem_filter

theorem rectangleCuts_subset (l r a b : ℝ) : rectangleCuts T l r a b ⊆ T.crossingPoints :=
  fun p hp => ((mem_rectangleCuts_iff T l r a b p).mp hp).1

theorem selectedCuts_rectangle_empty_of_height {l r a b : ℝ} (c : HComponent T)
    (hy : componentPotential T c = a ∨ componentPotential T c = b) :
    selectedCuts T (rectangleCuts T l r a b) c = ∅ := by
  classical
  ext x
  constructor
  · intro hx
    have hp := ((mem_selectedCuts_iff T (rectangleCuts T l r a b) c x).mp hx).2
    have hm := (mem_rectangleCuts_iff T l r a b (x,(segmentData T c).2.2)).mp hp
    have he := segmentData_height T c
    exfalso
    rcases hy with ha | hb <;> linarith [hm.2.2.1,hm.2.2.2]
  · intro hx
    simp at hx

theorem familyRectangle_partialSide_eq_boundary {F : Set (Fin n)} {l r a b y : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l ≤ r) (c : HComponent T)
    (hc : Icc l r ×ˢ ({y} : Set ℝ) ⊆ support T c) (hy : y = a ∨ y = b)
    (j : SideIndex n) (hj : j.1 ∈ F) (hjh : sideHeight T j = y) :
    partialSide T (rectangleCuts T l r a b) j = partialFirst T (rectangleCuts T l r a b) c := by
  have he := familyRectangle_sideComponent_eq_boundary T h c hc j hj hjh
  have hheight := familyRectangle_boundary_component_height T hlr hc
  have hn := selectedCuts_rectangle_empty_of_height T (l := l) (r := r) c
    (by rwa [hheight])
  rw [partialSide_eq_first_of_no_cuts T _ j (by rw [he]; exact hn),he]

end HorizontalSides
end Theorie.Pavages

#print axioms Theorie.Pavages.familyRectangle_outer_bounds
#print axioms Theorie.Pavages.familyRectangle_exists_lower_side
#print axioms Theorie.Pavages.familyRectangle_exists_upper_side
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_boundary_subset_sides
#print axioms Theorie.Pavages.HorizontalSides.horizontal_segment_subset_support
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_boundary_component
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_boundary_component_height
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_sideComponent_eq_boundary
#print axioms Theorie.Pavages.HorizontalSides.rectangleCuts
#print axioms Theorie.Pavages.HorizontalSides.mem_rectangleCuts_iff
#print axioms Theorie.Pavages.HorizontalSides.rectangleCuts_subset
#print axioms Theorie.Pavages.HorizontalSides.selectedCuts_rectangle_empty_of_height
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_partialSide_eq_boundary
