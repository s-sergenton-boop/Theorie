import Interfaces.ComponentNetwork
import Pavages.LocalSlices

/-! # Kirchhoff's current law on horizontal components
The localized balance is applied separately to each component, including
when several disjoint horizontal segments have the same height.
See B02 (1.21) and (1.23). -/

open Set Theorie.Topologie Theorie.Reseaux
open scoped Classical
namespace Theorie.Pavages
namespace HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

theorem support_subset_rectangle (c : HComponent T) :
    support T c ⊆ rectangle W H := by
  intro p hp
  obtain ⟨j, _, hj⟩ := (mem_componentUnion (sideSet T) c p).mp hp
  exact T.tile_subset j.1 (side_subset_tile T j hj)

/-- Every non-polar component has strictly interior height. -/
theorem interior_height (c : HComponent T)
    (hb : c ≠ bottomPole T) (ht : c ≠ topPole T) :
    0 < componentPotential T c ∧ componentPotential T c < H := by
  obtain ⟨p, hp⟩ := (componentUnion_isConnected (sideSet T) (side_connected T) c).nonempty
  have hr := support_subset_rectangle T c hp
  rw [← componentPotential_spec T c hp]
  constructor
  · apply lt_of_le_of_ne hr.2.2.1
    intro he
    have hm : p ∈ support T (bottomPole T) := by
      rw [support_bottomPole T]
      exact ⟨⟨hr.1, hr.2.1⟩, he.symm⟩
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hb) hp hm
  · apply lt_of_le_of_ne hr.2.2.2
    intro he
    have hm : p ∈ support T (topPole T) := by
      rw [support_topPole T]
      exact ⟨⟨hr.1, hr.2.1⟩, he⟩
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) ht) hp hm

/-- At height h, intersecting with J retains exactly the sides in c. -/
theorem side_contribution {c : HComponent T} {J : Set ℝ} {h : ℝ}
    (hs : support T c = J ×ˢ ({h} : Set ℝ)) (j : SideIndex n) :
    (if sideComponent T j = c then (T.tile j.1).side else 0) =
    (if sideHeight T j = h then (T.tile j.1).widthIn J else 0) := by
  by_cases hc : sideComponent T j = c
  · have hin := sideSet_subset_support T j
    rw [hc, hs] at hin
    obtain ⟨p, hp⟩ := (side_connected T j).nonempty
    have hy : p.2 = sideHeight T j := hp.2
    have hh : p.2 = h := (hin hp).2
    rw [ite_eq_left hc, ite_eq_left (hy.symm.trans hh)]
    symm
    apply Square.widthIn_of_subset
    intro x hx
    exact (hin (show (x, sideHeight T j) ∈ sideSet T j from ⟨hx, rfl⟩)).1
  · rw [ite_eq_right hc]
    by_cases hh : sideHeight T j = h
    · rw [ite_eq_left hh]
      symm
      apply Square.widthIn_of_disjoint
      apply Set.disjoint_left.mpr
      intro x hx hxJ
      have hp : (x, sideHeight T j) ∈ sideSet T j := ⟨hx, rfl⟩
      have hq : (x, sideHeight T j) ∈ support T c := by
        rw [hs]
        exact ⟨hxJ, hh⟩
      exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hc)
        (sideSet_subset_support T j hp) hq
    · rw [ite_eq_right hh]

/-- Divergence as the difference of the two localized sums. -/
theorem componentNetwork_divergence {c : HComponent T} {J : Set ℝ} {h : ℝ}
    (hs : support T c = J ×ˢ ({h} : Set ℝ)) :
    (componentNetwork T).divergence (componentPotential T) c =
      (∑ i : Fin n, if (T.tile i).y + (T.tile i).side = h then
        (T.tile i).widthIn J else 0) -
      ∑ i : Fin n, if (T.tile i).y = h then (T.tile i).widthIn J else 0 := by
  simp only [Network.divergence, componentNetwork_current]
  apply congrArg₂ (fun x y : ℝ => x - y)
  · apply Finset.sum_congr rfl
    intro i _
    exact side_contribution T hs (i, .upper)
  · apply Finset.sum_congr rfl
    intro i _
    exact side_contribution T hs (i, .lower)

/-- Kirchhoff's current law holds separately at every non-polar component. -/
theorem componentNetwork_kirchhoff (c : HComponent T)
    (hb : c ≠ bottomPole T) (ht : c ≠ topPole T) :
    (componentNetwork T).divergence (componentPotential T) c = 0 := by
  obtain ⟨a, b, h, hab, hs⟩ := support_segment T c
  have hp (x : ℝ) (hx : x ∈ Icc a b) : (x, h) ∈ support T c := by
    rw [hs]
    exact ⟨hx, rfl⟩
  have hj : Icc a b ⊆ Icc (0 : ℝ) W := by
    intro x hx
    have hr := support_subset_rectangle T c (hp x hx)
    exact ⟨hr.1, hr.2.1⟩
  have he : h = componentPotential T c :=
    componentPotential_spec T c (hp a ⟨le_rfl, hab.le⟩)
  have hh := interior_height T c hb ht
  rw [← he] at hh
  rw [componentNetwork_divergence T hs,
    T.level_balance_in measurableSet_Icc hj h hh.1 hh.2, sub_self]

theorem widthIn_full (i : Fin n) : (T.tile i).widthIn (Icc 0 W) = (T.tile i).side := by
  apply Square.widthIn_of_subset
  intro x hx
  obtain ⟨hl, _, hr, _⟩ := T.coord_bounds i
  exact ⟨hl.trans hx.1, hx.2.trans hr⟩

theorem componentNetwork_top :
    (componentNetwork T).divergence (componentPotential T) (topPole T) = W := by
  rw [componentNetwork_divergence T (support_topPole T)]
  simp only [widthIn_full T]
  change (∑ i : Fin n, T.endingLength H i) - (∑ i : Fin n, T.startingLength H i) = W
  simp [T.top_flux, T.top_starting_zero]

theorem componentNetwork_bottom :
    (componentNetwork T).divergence (componentPotential T) (bottomPole T) = -W := by
  rw [componentNetwork_divergence T (support_bottomPole T)]
  simp only [widthIn_full T]
  change (∑ i : Fin n, T.endingLength 0 i) - (∑ i : Fin n, T.startingLength 0 i) = -W
  simp [T.bottom_flux, T.bottom_ending_zero]

end HorizontalSides

#print axioms HorizontalSides.support_subset_rectangle
#print axioms HorizontalSides.interior_height
#print axioms HorizontalSides.side_contribution
#print axioms HorizontalSides.componentNetwork_divergence
#print axioms HorizontalSides.componentNetwork_kirchhoff
#print axioms HorizontalSides.widthIn_full
#print axioms HorizontalSides.componentNetwork_top
#print axioms HorizontalSides.componentNetwork_bottom

end Theorie.Pavages
