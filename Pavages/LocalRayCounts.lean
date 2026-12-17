import Pavages.LocalRays
import Pavages.Transpose

/-! # Local ray counts and geometric junctions
The corner multiplicity is the product of the numbers of horizontal and
vertical ray signs. Vertical rays reuse horizontal rays after transposition.
See ETUDE-100.md, V.2b. -/

namespace Theorie.Pavages

/-- Transposition exchanges the two quadrant signs. -/
theorem Square.occupiesQuadrant_transpose_iff (s : Square) (p : ℝ × ℝ) (q : Quadrant) :
    s.transpose.OccupiesQuadrant (p.2, p.1) (q.2, q.1) ↔ s.OccupiesQuadrant p q := by
  change (axisGerm s.y (s.y + s.side) p.2 q.2 ∧
    axisGerm s.x (s.x + s.side) p.1 q.1) ↔
    (axisGerm s.x (s.x + s.side) p.1 q.1 ∧
      axisGerm s.y (s.y + s.side) p.2 q.2)
  exact and_comm

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- A vertical ray is a horizontal ray in the transposed tiling. -/
def Tiling.VerticalRayPresent (p : ℝ × ℝ) (d : Bool) : Prop :=
  HorizontalSides.RayPresent T.transpose (p.2, p.1) d

/-- At an occupied quadrant, the adjacent horizontal ray exists exactly when
that tile does not extend into the other vertical quadrant. -/
theorem Tiling.horizontalRay_iff_not_other (p : ℝ × ℝ) (d e : Bool) (i : Fin n)
    (hi : (T.tile i).OccupiesQuadrant p (d, e)) :
    HorizontalSides.RayPresent T p d ↔ ¬ (T.tile i).OccupiesQuadrant p (d, !e) := by
  constructor
  · intro hr hn
    obtain ⟨j, f, hj, hjn⟩ := (HorizontalSides.rayPresent_iff_occupies T p d).mp hr
    have hall (b : Bool) : (T.tile i).OccupiesQuadrant p (d, b) := by
      cases e <;> cases b <;> first | exact hi | exact hn
    obtain ⟨k, _, hk⟩ := T.existsUnique_quadrant_tile p (d, f)
      (T.occupied_quadrant_inside p (d, f) j hj)
    have he : j = i := (hk j hj).trans (hk i (hall f)).symm
    subst j
    exact hjn (hall (!f))
  · intro hn
    exact (HorizontalSides.rayPresent_iff_occupies T p d).mpr ⟨i, e, hi, hn⟩

/-- The vertical version of the occupied-quadrant ray criterion. -/
theorem Tiling.verticalRay_iff_not_other (p : ℝ × ℝ) (d e : Bool) (i : Fin n)
    (hi : (T.tile i).OccupiesQuadrant p (d, e)) :
    T.VerticalRayPresent p e ↔ ¬ (T.tile i).OccupiesQuadrant p (!d, e) := by
  have hi' : (T.transpose.tile i).OccupiesQuadrant (p.2, p.1) (e, d) :=
    ((T.tile i).occupiesQuadrant_transpose_iff p (d, e)).mpr hi
  unfold Tiling.VerticalRayPresent
  exact (T.transpose.horizontalRay_iff_not_other (p.2, p.1) e d i hi').trans
    (not_congr ((T.tile i).occupiesQuadrant_transpose_iff p (!d, e)))

/-- A horizontal ray has an admissible horizontal sign in the rectangle. -/
theorem Tiling.horizontalRay_admissible (p : ℝ × ℝ) (d : Bool)
    (h : HorizontalSides.RayPresent T p d) : axisGerm 0 W p.1 d := by
  obtain ⟨i, e, hi, _⟩ := (HorizontalSides.rayPresent_iff_occupies T p d).mp h
  exact (T.occupied_quadrant_inside p (d, e) i hi).1

/-- A vertical ray has an admissible vertical sign in the rectangle. -/
theorem Tiling.verticalRay_admissible (p : ℝ × ℝ) (e : Bool)
    (h : T.VerticalRayPresent p e) : axisGerm 0 H p.2 e :=
  T.transpose.horizontalRay_admissible (p.2, p.1) e h

/-- An indexed corner is precisely an occupied quadrant bounded by both rays. -/
theorem Tiling.mem_cornerFiber_iff_rays (p : ℝ × ℝ) (i : Fin n) (d e : Bool) :
    (i, (d, e)) ∈ T.cornerFiber p ↔
      (T.tile i).OccupiesQuadrant p (d, e) ∧
      HorizontalSides.RayPresent T p d ∧ T.VerticalRayPresent p e := by
  rw [T.mem_cornerFiber_iff p (i, (d, e)),
    (T.tile i).quadrantFiber_eq_singleton_iff]
  constructor
  · intro hp
    have hi : (T.tile i).OccupiesQuadrant p (d, e) := by
      rw [hp]
      exact ((T.tile i).occupies_localCorner_iff (d, e) (d, e)).mpr rfl
    refine ⟨hi, (T.horizontalRay_iff_not_other p d e i hi).mpr ?_,
      (T.verticalRay_iff_not_other p d e i hi).mpr ?_⟩
    · intro hn
      rw [hp] at hn
      have he := congrArg Prod.snd (((T.tile i).occupies_localCorner_iff (d, e) (d, !e)).mp hn)
      change (!e) = e at he
      cases e <;> simp at he
    · intro hn
      rw [hp] at hn
      have he := congrArg Prod.fst (((T.tile i).occupies_localCorner_iff (d, e) (!d, e)).mp hn)
      change (!d) = d at he
      cases d <;> simp at he
  · rintro ⟨hi, hh, hv⟩
    have hneY := (T.horizontalRay_iff_not_other p d e i hi).mp hh
    have hneX := (T.verticalRay_iff_not_other p d e i hi).mp hv
    have hx : p.1 = axisCorner (T.tile i).x ((T.tile i).x + (T.tile i).side) d := by
      rcases axisGerm_eq_corner_or_strict hi.1 with h | h
      · exact h
      · exact (hneX ⟨axisGerm_of_strict h _, hi.2⟩).elim
    have hy : p.2 = axisCorner (T.tile i).y ((T.tile i).y + (T.tile i).side) e := by
      rcases axisGerm_eq_corner_or_strict hi.2 with h | h
      · exact h
      · exact (hneY ⟨hi.1, axisGerm_of_strict h _⟩).elim
    exact Prod.ext hx hy

/-- Present horizontal signs at a point. -/
noncomputable def Tiling.horizontalRaySigns (p : ℝ × ℝ) : Finset Bool := by
  classical
  exact Finset.univ.filter (HorizontalSides.RayPresent T p)

/-- Present vertical signs at a point. -/
noncomputable def Tiling.verticalRaySigns (p : ℝ × ℝ) : Finset Bool := by
  classical
  exact Finset.univ.filter (T.VerticalRayPresent p)

theorem Tiling.mem_horizontalRaySigns (p : ℝ × ℝ) (d : Bool) :
    d ∈ T.horizontalRaySigns p ↔ HorizontalSides.RayPresent T p d := by
  classical
  simp [Tiling.horizontalRaySigns]

theorem Tiling.mem_verticalRaySigns (p : ℝ × ℝ) (d : Bool) :
    d ∈ T.verticalRaySigns p ↔ T.VerticalRayPresent p d := by
  classical
  simp [Tiling.verticalRaySigns]

/-- Corner occurrences are in bijection with pairs of present ray signs. -/
theorem Tiling.card_cornerFiber_eq_ray_product (p : ℝ × ℝ) :
    (T.cornerFiber p).card = (T.horizontalRaySigns p).card * (T.verticalRaySigns p).card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_bij (fun j _ => j.2)
  · intro j hj
    obtain ⟨_, hh, hv⟩ := (T.mem_cornerFiber_iff_rays p j.1 j.2.1 j.2.2).mp hj
    exact Finset.mem_product.mpr ⟨(T.mem_horizontalRaySigns p _).mpr hh,
      (T.mem_verticalRaySigns p _).mpr hv⟩
  · intro i hi j hj he
    exact T.cornerFiber_sign_injective p hi hj he
  · intro q hq
    have hh := (T.mem_horizontalRaySigns p q.1).mp (Finset.mem_product.mp hq).1
    have hv := (T.mem_verticalRaySigns p q.2).mp (Finset.mem_product.mp hq).2
    have hq' : quadrantInside W H p q :=
      ⟨T.horizontalRay_admissible p q.1 hh, T.verticalRay_admissible p q.2 hv⟩
    obtain ⟨i, hi, _⟩ := T.existsUnique_quadrant_tile p q hq'
    exact ⟨(i, q), (T.mem_cornerFiber_iff_rays p i q.1 q.2).mpr ⟨hi, hh, hv⟩, rfl⟩

/-- A set of signs has cardinal one exactly when precisely one sign is present. -/
theorem card_signs_eq_one_iff (S : Finset Bool) :
    S.card = 1 ↔ (false ∈ S ∧ true ∉ S) ∨ (true ∈ S ∧ false ∉ S) := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h
    rw [hd]
    cases d <;> simp
  · intro h
    apply Finset.card_eq_one.mpr
    rcases h with hl | hr
    · refine ⟨false, ?_⟩
      ext d
      cases d
      · simp [hl.1]
      · simp [hl.2]
    · refine ⟨true, ?_⟩
      ext d
      cases d
      · simp [hr.2]
      · simp [hr.1]

/-- A single horizontal ray forces a tile corner at the point. -/
theorem Tiling.horizontal_one_ray_mem_cornerPoints (p : ℝ × ℝ) (d : Bool)
    (hd : HorizontalSides.RayPresent T p d)
    (hn : ¬ HorizontalSides.RayPresent T p (!d)) : p ∈ T.cornerPoints := by
  classical
  obtain ⟨⟨i, k⟩, hy, hx⟩ := hd
  have hx' : p.1 = axisCorner (T.tile i).x ((T.tile i).x + (T.tile i).side) d := by
    rcases axisGerm_eq_corner_or_strict hx with h | h
    · exact h
    · exact (hn ⟨(i, k), hy, axisGerm_of_strict h _⟩).elim
  unfold Tiling.cornerPoints
  cases k
  · refine Finset.mem_image.mpr ⟨(i, (d, true)), Finset.mem_univ _, ?_⟩
    exact Prod.ext hx'.symm hy.symm
  · refine Finset.mem_image.mpr ⟨(i, (d, false)), Finset.mem_univ _, ?_⟩
    exact Prod.ext hx'.symm hy.symm

/-- Geometric corner points correspond under transposition. -/
theorem Tiling.mem_cornerPoints_transpose_iff (p : ℝ × ℝ) :
    (p.2, p.1) ∈ T.transpose.cornerPoints ↔ p ∈ T.cornerPoints := by
  classical
  unfold Tiling.cornerPoints
  constructor
  · intro hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨(j.1, (j.2.2, j.2.1)), Finset.mem_univ _, ?_⟩
    exact Prod.ext (congrArg Prod.snd hj) (congrArg Prod.fst hj)
  · intro hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨(j.1, (j.2.2, j.2.1)), Finset.mem_univ _, ?_⟩
    exact Prod.ext (congrArg Prod.snd hj) (congrArg Prod.fst hj)

/-- A single vertical ray also forces a tile corner. -/
theorem Tiling.vertical_one_ray_mem_cornerPoints (p : ℝ × ℝ) (d : Bool)
    (hd : T.VerticalRayPresent p d) (hn : ¬ T.VerticalRayPresent p (!d)) :
    p ∈ T.cornerPoints :=
  (T.mem_cornerPoints_transpose_iff p).mp
    (T.transpose.horizontal_one_ray_mem_cornerPoints (p.2, p.1) d hd hn)

/-- The possible ray counts at a junction, classified by corner multiplicity. -/
theorem Tiling.junction_ray_counts {p : ℝ × ℝ} (hp : p ∈ T.cornerPoints) :
    ((T.cornerFiber p).card = 1 ∧ (T.horizontalRaySigns p).card = 1 ∧
      (T.verticalRaySigns p).card = 1) ∨
    ((T.cornerFiber p).card = 2 ∧
      (((T.horizontalRaySigns p).card = 1 ∧ (T.verticalRaySigns p).card = 2) ∨
        ((T.horizontalRaySigns p).card = 2 ∧ (T.verticalRaySigns p).card = 1))) ∨
    ((T.cornerFiber p).card = 4 ∧ (T.horizontalRaySigns p).card = 2 ∧
      (T.verticalRaySigns p).card = 2) := by
  have hh : (T.horizontalRaySigns p).card ≤ 2 := by
    simpa using Finset.card_le_univ (T.horizontalRaySigns p)
  have hv : (T.verticalRaySigns p).card ≤ 2 := by
    simpa using Finset.card_le_univ (T.verticalRaySigns p)
  have hp' := (T.mem_cornerPoints_iff_pos p).mp hp
  have hm := T.card_cornerFiber_eq_ray_product p
  have hhc : (T.horizontalRaySigns p).card = 0 ∨ (T.horizontalRaySigns p).card = 1 ∨
      (T.horizontalRaySigns p).card = 2 := by omega
  have hvc : (T.verticalRaySigns p).card = 0 ∨ (T.verticalRaySigns p).card = 1 ∨
      (T.verticalRaySigns p).card = 2 := by omega
  rcases hhc with h | h | h <;> rcases hvc with v | v | v <;>
    rw [h, v] at hm <;> omega

#print axioms Square.occupiesQuadrant_transpose_iff
#print axioms Tiling.VerticalRayPresent
#print axioms Tiling.horizontalRay_iff_not_other
#print axioms Tiling.verticalRay_iff_not_other
#print axioms Tiling.horizontalRay_admissible
#print axioms Tiling.verticalRay_admissible
#print axioms Tiling.mem_cornerFiber_iff_rays
#print axioms Tiling.horizontalRaySigns
#print axioms Tiling.verticalRaySigns
#print axioms Tiling.mem_horizontalRaySigns
#print axioms Tiling.mem_verticalRaySigns
#print axioms Tiling.card_cornerFiber_eq_ray_product
#print axioms card_signs_eq_one_iff
#print axioms Tiling.horizontal_one_ray_mem_cornerPoints
#print axioms Tiling.mem_cornerPoints_transpose_iff
#print axioms Tiling.vertical_one_ray_mem_cornerPoints
#print axioms Tiling.junction_ray_counts

end Theorie.Pavages
