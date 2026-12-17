import Pavages.BiggsCounting

/-! # Crossings and closed horizontal components
Local prerequisites for the horizontal scission of Biggs (1969, §4).
No side is split and the original component type is unchanged. -/

open Set Theorie.Topologie
namespace Theorie.Pavages

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Crossings are the junctions with four indexed corners. -/
noncomputable def Tiling.crossingPoints : Finset (ℝ × ℝ) :=
  T.junctionPointsOfMultiplicity 4

theorem Tiling.mem_crossingPoints_iff (p : ℝ × ℝ) :
    p ∈ T.crossingPoints ↔ p ∈ T.cornerPoints ∧ (T.cornerFiber p).card = 4 := by
  classical
  exact Finset.mem_filter

/-- At a crossing both sets of ray signs are the full Boolean type. -/
theorem Tiling.crossing_raySigns {p : ℝ × ℝ} (hp : p ∈ T.crossingPoints) :
    T.horizontalRaySigns p = Finset.univ ∧ T.verticalRaySigns p = Finset.univ := by
  have h := (T.mem_crossingPoints_iff p).mp hp
  have hj := T.junction_ray_counts h.1
  have hh : (T.horizontalRaySigns p).card = 2 := by omega
  have hv : (T.verticalRaySigns p).card = 2 := by omega
  constructor
  · apply Finset.eq_of_subset_of_card_le (fun _ _ => Finset.mem_univ _)
    simp [hh]
  · apply Finset.eq_of_subset_of_card_le (fun _ _ => Finset.mem_univ _)
    simp [hv]

theorem Tiling.crossing_horizontalRay {p : ℝ × ℝ} (hp : p ∈ T.crossingPoints) (d : Bool) :
    HorizontalSides.RayPresent T p d := by
  apply (T.mem_horizontalRaySigns p d).mp
  rw [(T.crossing_raySigns hp).1]
  exact Finset.mem_univ _

theorem Tiling.crossing_verticalRay {p : ℝ × ℝ} (hp : p ∈ T.crossingPoints) (d : Bool) :
    T.VerticalRayPresent p d := by
  apply (T.mem_verticalRaySigns p d).mp
  rw [(T.crossing_raySigns hp).2]
  exact Finset.mem_univ _

/-- No crossing is on the outer boundary. -/
theorem Tiling.crossing_strict_rectangle {p : ℝ × ℝ} (hp : p ∈ T.crossingPoints) :
    (0 < p.1 ∧ p.1 < W) ∧ (0 < p.2 ∧ p.2 < H) := by
  exact ⟨(HorizontalSides.axisGerm_both_iff 0 W p.1).mp
    ⟨T.horizontalRay_admissible p false (T.crossing_horizontalRay hp false),
      T.horizontalRay_admissible p true (T.crossing_horizontalRay hp true)⟩,
    (HorizontalSides.axisGerm_both_iff 0 H p.2).mp
    ⟨T.verticalRay_admissible p false (T.crossing_verticalRay hp false),
      T.verticalRay_admissible p true (T.crossing_verticalRay hp true)⟩⟩

/-- A crossing belongs to one and only one closed horizontal support. -/
theorem Tiling.crossing_unique_horizontalComponent {p : ℝ × ℝ} (hp : p ∈ T.crossingPoints) :
    ∃! c : HorizontalSides.HComponent T, p ∈ HorizontalSides.support T c := by
  obtain ⟨c, a, b, h, _, hs, hy, hx⟩ :=
    (HorizontalSides.rayPresent_iff_support_germ T p true).mp (T.crossing_horizontalRay hp true)
  have hc : p ∈ HorizontalSides.support T c := by
    rw [hs]
    exact ⟨axisGerm_closed hx, hy⟩
  refine ⟨c, hc, ?_⟩
  intro j hj
  by_contra hn
  exact Set.disjoint_left.mp (componentUnion_disjoint (HorizontalSides.sideSet T) hn) hj hc

namespace HorizontalSides

/-- Crossings in a closed support lie strictly between its endpoints. -/
theorem crossing_strict_support {p : ℝ × ℝ} (hp : p ∈ T.crossingPoints)
    (c : HComponent T) (hc : p ∈ support T c) :
    (segmentData T c).1 < p.1 ∧ p.1 < (segmentData T c).2.1 := by
  have hs := segmentData_spec T c
  apply (axisGerm_both_iff _ _ _).mp
  exact ⟨(rayPresent_iff_germ_at_support T c _ _ _ hs.1 hs.2 p hc false).mp
      (T.crossing_horizontalRay hp false),
    (rayPresent_iff_germ_at_support T c _ _ _ hs.1 hs.2 p hc true).mp
      (T.crossing_horizontalRay hp true)⟩

/-- A horizontal tile side cannot contain a crossing in its relative interior. -/
theorem crossing_not_strict_side {p : ℝ × ℝ} (hp : p ∈ T.crossingPoints)
    (j : SideIndex n) (hy : p.2 = sideHeight T j) :
    ¬ ((T.tile j.1).x < p.1 ∧ p.1 < (T.tile j.1).x + (T.tile j.1).side) := by
  intro hx
  obtain ⟨i, k⟩ := j
  have hpos := (T.tile i).side_pos
  cases k
  · change p.2 = (T.tile i).y at hy
    have he : axisGerm (T.tile i).y ((T.tile i).y + (T.tile i).side) p.2 true := by
      change (T.tile i).y ≤ p.2 ∧ p.2 < (T.tile i).y + (T.tile i).side
      constructor <;> linarith
    have hi : (T.tile i).OccupiesQuadrant p (false, true) := ⟨axisGerm_of_strict hx false, he⟩
    exact ((T.verticalRay_iff_not_other p false true i hi).mp
      (T.crossing_verticalRay hp true)) ⟨axisGerm_of_strict hx true, he⟩
  · change p.2 = (T.tile i).y + (T.tile i).side at hy
    have he : axisGerm (T.tile i).y ((T.tile i).y + (T.tile i).side) p.2 false := by
      change (T.tile i).y < p.2 ∧ p.2 ≤ (T.tile i).y + (T.tile i).side
      constructor <;> linarith
    have hi : (T.tile i).OccupiesQuadrant p (false, false) := ⟨axisGerm_of_strict hx false, he⟩
    exact ((T.verticalRay_iff_not_other p false false i hi).mp
      (T.crossing_verticalRay hp false)) ⟨axisGerm_of_strict hx true, he⟩

/-- Finite abscissae of crossings belonging to a specified closed support. -/
noncomputable def crossingAbscissae (c : HComponent T) : Finset ℝ := by
  classical
  exact (T.crossingPoints.filter (fun p => p ∈ support T c)).image Prod.fst

theorem mem_crossingAbscissae_iff (c : HComponent T) (x : ℝ) :
    x ∈ crossingAbscissae T c ↔
      (x, (segmentData T c).2.2) ∈ T.crossingPoints ∧
      (x, (segmentData T c).2.2) ∈ support T c := by
  classical
  unfold crossingAbscissae
  constructor
  · intro hx
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_filter.mp hp
    have hs := (segmentData_spec T c).2
    have hc := h.2
    rw [hs] at hc
    have hp' : p = (x, (segmentData T c).2.2) := Prod.ext he hc.2
    rw [← hp']
    exact h
  · intro hx
    exact Finset.mem_image.mpr ⟨(x, (segmentData T c).2.2), Finset.mem_filter.mpr hx, rfl⟩

theorem crossingAbscissae_strict (c : HComponent T) {x : ℝ} (hx : x ∈ crossingAbscissae T c) :
    (segmentData T c).1 < x ∧ x < (segmentData T c).2.1 := by
  have h := (mem_crossingAbscissae_iff T c x).mp hx
  exact crossing_strict_support T h.1 c h.2

/-- A horizontal side at the support height does not straddle any cut abscissa. -/
theorem crossingAbscissae_not_strict_side (c : HComponent T) {x : ℝ}
    (hx : x ∈ crossingAbscissae T c) (j : SideIndex n)
    (hy : sideHeight T j = (segmentData T c).2.2) :
    ¬ ((T.tile j.1).x < x ∧ x < (T.tile j.1).x + (T.tile j.1).side) := by
  exact crossing_not_strict_side T ((mem_crossingAbscissae_iff T c x).mp hx).1 j hy.symm

/-- A support at the bottom or top height has no crossing abscissae. -/
theorem crossingAbscissae_eq_empty_of_boundary_height (c : HComponent T)
    (hy : (segmentData T c).2.2 = 0 ∨ (segmentData T c).2.2 = H) :
    crossingAbscissae T c = ∅ := by
  classical
  ext x
  constructor
  · intro hx
    have h := T.crossing_strict_rectangle ((mem_crossingAbscissae_iff T c x).mp hx).1
    have hv : 0 < (segmentData T c).2.2 ∧ (segmentData T c).2.2 < H := h.2
    exfalso
    rcases hy with he | he <;> linarith [hv.1, hv.2]
  · intro hx
    simp at hx

end HorizontalSides

#print axioms Tiling.crossingPoints
#print axioms Tiling.mem_crossingPoints_iff
#print axioms Tiling.crossing_raySigns
#print axioms Tiling.crossing_horizontalRay
#print axioms Tiling.crossing_verticalRay
#print axioms Tiling.crossing_strict_rectangle
#print axioms Tiling.crossing_unique_horizontalComponent
#print axioms HorizontalSides.crossing_strict_support
#print axioms HorizontalSides.crossing_not_strict_side
#print axioms HorizontalSides.crossingAbscissae
#print axioms HorizontalSides.mem_crossingAbscissae_iff
#print axioms HorizontalSides.crossingAbscissae_strict
#print axioms HorizontalSides.crossingAbscissae_not_strict_side
#print axioms HorizontalSides.crossingAbscissae_eq_empty_of_boundary_height

end Theorie.Pavages
