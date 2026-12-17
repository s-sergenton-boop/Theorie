import Interfaces.ComponentNetwork
import Mathlib.Data.Set.Finite.Lemmas

/-! # Vertical sections and adjacency across horizontal sides

A finite cover supplies a tile extending strictly above (or below) an
interior height. The proof uses an extremum over the finite family, not a
choice of a numerical epsilon. At a regular abscissa, disjoint interiors
then force the horizontal sides to meet at the chosen height.
-/
open Set Theorie.Topologie
namespace Theorie.Pavages

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- The vertical line does not contain a vertical side of a tile. -/
def Tiling.IsRegularAbscissa (x : ℝ) : Prop :=
  ∀ i : Fin n, x ≠ (T.tile i).x ∧ x ≠ (T.tile i).x + (T.tile i).side

/-- A closed horizontal interval becomes open at a regular abscissa. -/
theorem Tiling.regular_abscissa_strict {x : ℝ} (hx : T.IsRegularAbscissa x)
    (i : Fin n) (hl : (T.tile i).x ≤ x) (hr : x ≤ (T.tile i).x + (T.tile i).side) :
    (T.tile i).x < x ∧ x < (T.tile i).x + (T.tile i).side :=
  ⟨lt_of_le_of_ne hl (hx i).1.symm, lt_of_le_of_ne hr (hx i).2⟩

/-- At every abscissa in the rectangle, a tile reaches a prescribed height
from strictly above, provided the height is below the upper boundary. -/
theorem Tiling.exists_tile_above_height {x h : ℝ} (hx : x ∈ Icc (0 : ℝ) W)
    (hh0 : 0 ≤ h) (hhH : h < H) :
    ∃ i : Fin n, (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
      (T.tile i).y ≤ h ∧ h < (T.tile i).y + (T.tile i).side := by
  let C : Set (Fin n) := {i | (T.tile i).x ≤ x ∧
    x ≤ (T.tile i).x + (T.tile i).side ∧ h < (T.tile i).y + (T.tile i).side}
  have hC : C.Nonempty := by
    have hp : (x, (h + H) / 2) ∈ rectangle W H := by
      change 0 ≤ x ∧ x ≤ W ∧ 0 ≤ (h + H) / 2 ∧ (h + H) / 2 ≤ H
      exact ⟨hx.1, hx.2, by linarith, by linarith⟩
    obtain ⟨i, hi⟩ := (T.cover _).mp hp
    change (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
      (T.tile i).y ≤ (h + H) / 2 ∧ (h + H) / 2 ≤ (T.tile i).y + (T.tile i).side at hi
    exact ⟨i, hi.1, hi.2.1, by linarith [hi.2.2.2]⟩
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image C (fun j => (T.tile j).y) (Set.toFinite C) hC
  change (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
    h < (T.tile i).y + (T.tile i).side at hi
  refine ⟨i, hi.1, hi.2.1, ?_, hi.2.2⟩
  by_contra hn
  have hlt : h < (T.tile i).y := lt_of_not_ge hn
  let z := (h + min H (T.tile i).y) / 2
  have hzlo : h < z := by
    dsimp [z]
    have hm : h < min H (T.tile i).y := lt_min hhH hlt
    linarith
  have hzH : z ≤ H := by
    dsimp [z]
    linarith [min_le_left H (T.tile i).y]
  have hzI : z < (T.tile i).y := by
    dsimp [z]
    linarith [min_le_right H (T.tile i).y]
  have hp : (x, z) ∈ rectangle W H := by
    change 0 ≤ x ∧ x ≤ W ∧ 0 ≤ z ∧ z ≤ H
    exact ⟨hx.1, hx.2, by linarith, hzH⟩
  obtain ⟨j, hj⟩ := (T.cover _).mp hp
  change (T.tile j).x ≤ x ∧ x ≤ (T.tile j).x + (T.tile j).side ∧
    (T.tile j).y ≤ z ∧ z ≤ (T.tile j).y + (T.tile j).side at hj
  have hjC : j ∈ C := ⟨hj.1, hj.2.1, lt_of_lt_of_le hzlo hj.2.2.2⟩
  have hji := hmin j hjC
  change (T.tile i).y ≤ (T.tile j).y at hji
  linarith [hj.2.2.1]

/-- The downward version of `exists_tile_above_height`. -/
theorem Tiling.exists_tile_below_height {x h : ℝ} (hx : x ∈ Icc (0 : ℝ) W)
    (hh0 : 0 < h) (hhH : h ≤ H) :
    ∃ i : Fin n, (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
      (T.tile i).y < h ∧ h ≤ (T.tile i).y + (T.tile i).side := by
  let C : Set (Fin n) := {i | (T.tile i).x ≤ x ∧
    x ≤ (T.tile i).x + (T.tile i).side ∧ (T.tile i).y < h}
  have hC : C.Nonempty := by
    have hp : (x, h / 2) ∈ rectangle W H := by
      change 0 ≤ x ∧ x ≤ W ∧ 0 ≤ h / 2 ∧ h / 2 ≤ H
      exact ⟨hx.1, hx.2, by linarith, by linarith⟩
    obtain ⟨i, hi⟩ := (T.cover _).mp hp
    change (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
      (T.tile i).y ≤ h / 2 ∧ h / 2 ≤ (T.tile i).y + (T.tile i).side at hi
    exact ⟨i, hi.1, hi.2.1, by linarith [hi.2.2.1]⟩
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image C
    (fun j => (T.tile j).y + (T.tile j).side) (Set.toFinite C) hC
  change (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧ (T.tile i).y < h at hi
  refine ⟨i, hi.1, hi.2.1, hi.2.2, ?_⟩
  by_contra hn
  have hlt : (T.tile i).y + (T.tile i).side < h := lt_of_not_ge hn
  let z := (h + max 0 ((T.tile i).y + (T.tile i).side)) / 2
  have hzhi : z < h := by
    dsimp [z]
    have hm : max 0 ((T.tile i).y + (T.tile i).side) < h := max_lt hh0 hlt
    linarith
  have hz0 : 0 ≤ z := by
    dsimp [z]
    linarith [le_max_left 0 ((T.tile i).y + (T.tile i).side)]
  have hzI : (T.tile i).y + (T.tile i).side < z := by
    dsimp [z]
    linarith [le_max_right 0 ((T.tile i).y + (T.tile i).side)]
  have hp : (x, z) ∈ rectangle W H := by
    change 0 ≤ x ∧ x ≤ W ∧ 0 ≤ z ∧ z ≤ H
    exact ⟨hx.1, hx.2, hz0, by linarith⟩
  obtain ⟨j, hj⟩ := (T.cover _).mp hp
  change (T.tile j).x ≤ x ∧ x ≤ (T.tile j).x + (T.tile j).side ∧
    (T.tile j).y ≤ z ∧ z ≤ (T.tile j).y + (T.tile j).side at hj
  have hjC : j ∈ C := ⟨hj.1, hj.2.1, lt_of_le_of_lt hj.2.2.1 hzhi⟩
  have hji := hmax j hjC
  change (T.tile j).y + (T.tile j).side ≤ (T.tile i).y + (T.tile i).side at hji
  linarith [hj.2.2.2]

namespace HorizontalSides

/-- At a regular abscissa an interior upper side meets the lower side of
another tile. The horizontal components of those sides are identical. -/
theorem exists_tile_above_side (i : Fin n) {x : ℝ}
    (hx : T.IsRegularAbscissa x) (hp : (x, (T.tile i).y + (T.tile i).side) ∈ sideSet T (i, .upper))
    (hH : (T.tile i).y + (T.tile i).side < H) :
    ∃ j : Fin n, j ≠ i ∧ (T.tile j).x < x ∧ x < (T.tile j).x + (T.tile j).side ∧
      (T.tile j).y = (T.tile i).y + (T.tile i).side ∧
      sideComponent T (j, .lower) = sideComponent T (i, .upper) := by
  have hr := T.tile_subset i (side_subset_tile T (i, .upper) hp)
  change 0 ≤ x ∧ x ≤ W ∧ 0 ≤ (T.tile i).y + (T.tile i).side ∧
    (T.tile i).y + (T.tile i).side ≤ H at hr
  obtain ⟨j, hjl, hjr, hjy, hjt⟩ := T.exists_tile_above_height ⟨hr.1, hr.2.1⟩ hr.2.2.1 hH
  have hne : j ≠ i := by
    intro he
    subst j
    exact (lt_irrefl _) hjt
  have hxi := T.regular_abscissa_strict hx i hp.1.1 hp.1.2
  have hxj := T.regular_abscissa_strict hx j hjl hjr
  have hy : (T.tile j).y = (T.tile i).y + (T.tile i).side := by
    apply le_antisymm hjy
    by_contra hn
    have hjlt : (T.tile j).y < (T.tile i).y + (T.tile i).side := lt_of_not_ge hn
    let z := (max (T.tile i).y (T.tile j).y + ((T.tile i).y + (T.tile i).side)) / 2
    have hm : max (T.tile i).y (T.tile j).y < (T.tile i).y + (T.tile i).side :=
      max_lt (by linarith [(T.tile i).side_pos]) hjlt
    have hzi : (x, z) ∈ (T.tile i).interior := by
      change (T.tile i).x < x ∧ x < (T.tile i).x + (T.tile i).side ∧
        (T.tile i).y < z ∧ z < (T.tile i).y + (T.tile i).side
      refine ⟨hxi.1, hxi.2, ?_, ?_⟩ <;> dsimp [z] <;>
        linarith [le_max_left (T.tile i).y (T.tile j).y]
    have hzj : (x, z) ∈ (T.tile j).interior := by
      change (T.tile j).x < x ∧ x < (T.tile j).x + (T.tile j).side ∧
        (T.tile j).y < z ∧ z < (T.tile j).y + (T.tile j).side
      refine ⟨hxj.1, hxj.2, ?_, ?_⟩ <;> dsimp [z] <;>
        linarith [le_max_right (T.tile i).y (T.tile j).y]
    exact (Set.disjoint_left.mp (T.interiors_disjoint i j hne.symm)) hzi hzj
  have hpj : (x, (T.tile i).y + (T.tile i).side) ∈ sideSet T (j, .lower) := by
    change x ∈ Icc (T.tile j).x ((T.tile j).x + (T.tile j).side) ∧
      (T.tile i).y + (T.tile i).side = (T.tile j).y
    exact ⟨⟨hjl, hjr⟩, hy.symm⟩
  refine ⟨j, hne, hxj.1, hxj.2, hy, ?_⟩
  exact component_eq_of_intersection (sideSet T) ⟨_, hpj, hp⟩

/-- At a regular abscissa an interior lower side meets the upper side of
another tile, in the same horizontal component. -/
theorem exists_tile_below_side (i : Fin n) {x : ℝ}
    (hx : T.IsRegularAbscissa x) (hp : (x, (T.tile i).y) ∈ sideSet T (i, .lower))
    (h0 : 0 < (T.tile i).y) :
    ∃ j : Fin n, j ≠ i ∧ (T.tile j).x < x ∧ x < (T.tile j).x + (T.tile j).side ∧
      (T.tile j).y + (T.tile j).side = (T.tile i).y ∧
      sideComponent T (j, .upper) = sideComponent T (i, .lower) := by
  have hr := T.tile_subset i (side_subset_tile T (i, .lower) hp)
  change 0 ≤ x ∧ x ≤ W ∧ 0 ≤ (T.tile i).y ∧ (T.tile i).y ≤ H at hr
  obtain ⟨j, hjl, hjr, hjy, hjt⟩ := T.exists_tile_below_height ⟨hr.1, hr.2.1⟩ h0 hr.2.2.2
  have hne : j ≠ i := by
    intro he
    subst j
    exact (lt_irrefl _) hjy
  have hxi := T.regular_abscissa_strict hx i hp.1.1 hp.1.2
  have hxj := T.regular_abscissa_strict hx j hjl hjr
  have hy : (T.tile j).y + (T.tile j).side = (T.tile i).y := by
    apply le_antisymm _ hjt
    by_contra hn
    have hjlt : (T.tile i).y < (T.tile j).y + (T.tile j).side := lt_of_not_ge hn
    let z := ((T.tile i).y + min ((T.tile i).y + (T.tile i).side)
      ((T.tile j).y + (T.tile j).side)) / 2
    have hm : (T.tile i).y < min ((T.tile i).y + (T.tile i).side)
        ((T.tile j).y + (T.tile j).side) :=
      lt_min (by linarith [(T.tile i).side_pos]) hjlt
    have hzi : (x, z) ∈ (T.tile i).interior := by
      change (T.tile i).x < x ∧ x < (T.tile i).x + (T.tile i).side ∧
        (T.tile i).y < z ∧ z < (T.tile i).y + (T.tile i).side
      refine ⟨hxi.1, hxi.2, ?_, ?_⟩ <;> dsimp [z] <;>
        linarith [min_le_left ((T.tile i).y + (T.tile i).side) ((T.tile j).y + (T.tile j).side)]
    have hzj : (x, z) ∈ (T.tile j).interior := by
      change (T.tile j).x < x ∧ x < (T.tile j).x + (T.tile j).side ∧
        (T.tile j).y < z ∧ z < (T.tile j).y + (T.tile j).side
      refine ⟨hxj.1, hxj.2, ?_, ?_⟩ <;> dsimp [z] <;>
        linarith [min_le_right ((T.tile i).y + (T.tile i).side) ((T.tile j).y + (T.tile j).side)]
    exact (Set.disjoint_left.mp (T.interiors_disjoint i j hne.symm)) hzi hzj
  have hpj : (x, (T.tile i).y) ∈ sideSet T (j, .upper) := by
    change x ∈ Icc (T.tile j).x ((T.tile j).x + (T.tile j).side) ∧
      (T.tile i).y = (T.tile j).y + (T.tile j).side
    exact ⟨⟨hjl, hjr⟩, hy.symm⟩
  refine ⟨j, hne, hxj.1, hxj.2, hy, ?_⟩
  exact component_eq_of_intersection (sideSet T) ⟨_, hpj, hp⟩

end HorizontalSides
end Theorie.Pavages

#print axioms Theorie.Pavages.Tiling.IsRegularAbscissa
#print axioms Theorie.Pavages.Tiling.regular_abscissa_strict
#print axioms Theorie.Pavages.Tiling.exists_tile_above_height
#print axioms Theorie.Pavages.Tiling.exists_tile_below_height
#print axioms Theorie.Pavages.HorizontalSides.exists_tile_above_side
#print axioms Theorie.Pavages.HorizontalSides.exists_tile_below_side
