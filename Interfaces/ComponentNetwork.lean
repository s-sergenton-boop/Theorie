import Pavages.HorizontalSides
import Reseaux.Basic

/-! # The abstract network of horizontal components

One edge per tile, directed from the upper component to the lower one.
No embedding or local conservation law is assumed here. See B02 §§1.1–1.2.
-/

open Set Theorie.Topologie Theorie.Reseaux
namespace Theorie.Pavages
namespace HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Geometric potential of a component. -/
noncomputable def componentPotential (c : HComponent T) : ℝ :=
  Classical.choose (unique_height T c).exists

theorem componentPotential_spec (c : HComponent T) {p : ℝ × ℝ}
    (hp : p ∈ support T c) : p.2 = componentPotential T c :=
  Classical.choose_spec (unique_height T c).exists p hp

/-- Component containing the entire lower edge of the rectangle. -/
noncomputable def bottomPole : HComponent T :=
  Classical.choose (unique_boundary_component T (h := 0) (Or.inl rfl)).exists

/-- Component containing the entire upper edge of the rectangle. -/
noncomputable def topPole : HComponent T :=
  Classical.choose (unique_boundary_component T (h := H) (Or.inr rfl)).exists

theorem support_bottomPole :
    support T (bottomPole T) = Icc (0 : ℝ) W ×ˢ ({0} : Set ℝ) :=
  Classical.choose_spec (unique_boundary_component T (h := 0) (Or.inl rfl)).exists

theorem support_topPole :
    support T (topPole T) = Icc (0 : ℝ) W ×ˢ ({H} : Set ℝ) :=
  Classical.choose_spec (unique_boundary_component T (h := H) (Or.inr rfl)).exists

theorem componentPotential_bottom :
    componentPotential T (bottomPole T) = 0 := by
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ support T (bottomPole T) := by
    rw [support_bottomPole T]
    exact ⟨⟨le_rfl, T.width_pos.le⟩, rfl⟩
  exact (componentPotential_spec T (bottomPole T) hp).symm

theorem componentPotential_top :
    componentPotential T (topPole T) = H := by
  have hp : ((0 : ℝ), H) ∈ support T (topPole T) := by
    rw [support_topPole T]
    exact ⟨⟨le_rfl, T.width_pos.le⟩, rfl⟩
  exact (componentPotential_spec T (topPole T) hp).symm

theorem topPole_ne_bottomPole : topPole T ≠ bottomPole T := by
  intro he
  have h := congrArg (componentPotential T) he
  rw [componentPotential_top T, componentPotential_bottom T] at h
  exact T.height_pos.ne' h

/-- Vertex belonging to an indexed horizontal side. -/
noncomputable def sideComponent (j : SideIndex n) : HComponent T :=
  (intersectionGraph (sideSet T)).connectedComponentMk j

theorem sideSet_subset_support (j : SideIndex n) :
    sideSet T j ⊆ support T (sideComponent T j) := by
  intro p hp
  exact (mem_componentUnion (sideSet T) (sideComponent T j) p).mpr ⟨j, rfl, hp⟩

theorem componentPotential_side (j : SideIndex n) :
    componentPotential T (sideComponent T j) = sideHeight T j := by
  obtain ⟨p, hp⟩ := (side_connected T j).nonempty
  have hy : p.2 = sideHeight T j := hp.2
  exact (componentPotential_spec T (sideComponent T j)
    (sideSet_subset_support T j hp)).symm.trans hy

/-- Each tile is one edge. The two poles are specified separately. -/
noncomputable def componentNetwork : Network (HComponent T) (Fin n) :=
  ⟨fun i => sideComponent T (i, .upper), fun i => sideComponent T (i, .lower)⟩

theorem componentNetwork_current (i : Fin n) :
    (componentNetwork T).current (componentPotential T) i = (T.tile i).side := by
  change componentPotential T (sideComponent T (i, .upper)) -
    componentPotential T (sideComponent T (i, .lower)) = (T.tile i).side
  rw [componentPotential_side T, componentPotential_side T]
  change (T.tile i).y + (T.tile i).side - (T.tile i).y = (T.tile i).side
  ring

theorem componentNetwork_current_pos (i : Fin n) :
    0 < (componentNetwork T).current (componentPotential T) i := by
  rw [componentNetwork_current T]
  exact (T.tile i).side_pos

theorem componentNetwork_no_loop (i : Fin n) :
    (componentNetwork T).tail i ≠ (componentNetwork T).head i := by
  intro he
  have hp := componentNetwork_current_pos T i
  rw [Network.current, he, sub_self] at hp
  exact (lt_irrefl (0 : ℝ)) hp

/-- Perfection makes the ordered endpoint pair determine the tile. -/
theorem eq_of_same_endpoints (hT : T.IsPerfect) {i j : Fin n}
    (hu : (componentNetwork T).tail i = (componentNetwork T).tail j)
    (hl : (componentNetwork T).head i = (componentNetwork T).head j) : i = j := by
  apply hT
  change (T.tile i).side = (T.tile j).side
  rw [← componentNetwork_current T i, ← componentNetwork_current T j]
  unfold Network.current
  rw [hu, hl]

end HorizontalSides

#print axioms HorizontalSides.componentPotential
#print axioms HorizontalSides.componentPotential_spec
#print axioms HorizontalSides.bottomPole
#print axioms HorizontalSides.topPole
#print axioms HorizontalSides.support_bottomPole
#print axioms HorizontalSides.support_topPole
#print axioms HorizontalSides.componentPotential_bottom
#print axioms HorizontalSides.componentPotential_top
#print axioms HorizontalSides.topPole_ne_bottomPole
#print axioms HorizontalSides.sideComponent
#print axioms HorizontalSides.sideSet_subset_support
#print axioms HorizontalSides.componentPotential_side
#print axioms HorizontalSides.componentNetwork
#print axioms HorizontalSides.componentNetwork_current
#print axioms HorizontalSides.componentNetwork_current_pos
#print axioms HorizontalSides.componentNetwork_no_loop
#print axioms HorizontalSides.eq_of_same_endpoints

end Theorie.Pavages
