import Pavages.LocalRayCounts
import Interfaces.ComponentPaths

/-! # Indexed endpoints of closed component supports
The inward sign indexes the two endpoints of a nondegenerate support.
Horizontal endpoint points correspond to the unique-ray junctions;
vertical endpoints reuse the horizontal result under transposition. -/

open Set Theorie.Topologie
namespace Theorie.Pavages
namespace HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- The three coordinates of a horizontal component segment. -/
theorem exists_segmentData (c : HComponent T) :
    ∃ z : ℝ × ℝ × ℝ, z.1 < z.2.1 ∧
      support T c = Icc z.1 z.2.1 ×ˢ ({z.2.2} : Set ℝ) := by
  obtain ⟨a, b, h, hab, hs⟩ := support_segment T c
  exact ⟨(a, b, h), hab, hs⟩

/-- Choose the segment coordinates, without changing the component type. -/
noncomputable def segmentData (c : HComponent T) : ℝ × ℝ × ℝ :=
  Classical.choose (exists_segmentData T c)

theorem segmentData_spec (c : HComponent T) :
    (segmentData T c).1 < (segmentData T c).2.1 ∧
      support T c = Icc (segmentData T c).1 (segmentData T c).2.1 ×ˢ
        ({(segmentData T c).2.2} : Set ℝ) :=
  Classical.choose_spec (exists_segmentData T c)

/-- An endpoint indexed by the component and the inward horizontal sign. -/
noncomputable def endpointPoint (j : HComponent T × Bool) : ℝ × ℝ :=
  (axisCorner (segmentData T j.1).1 (segmentData T j.1).2.1 j.2,
    (segmentData T j.1).2.2)

theorem endpointPoint_mem_support (j : HComponent T × Bool) :
    endpointPoint T j ∈ support T j.1 := by
  have hs := segmentData_spec T j.1
  rw [hs.2]
  refine ⟨axisGerm_closed ((axisGerm_corner_iff _ _ hs.1 j.2 j.2).mpr rfl), rfl⟩

/-- Only the inward ray is present at an endpoint. -/
theorem endpointPoint_ray_iff (j : HComponent T × Bool) (d : Bool) :
    RayPresent T (endpointPoint T j) d ↔ d = j.2 := by
  have hs := segmentData_spec T j.1
  exact (rayPresent_iff_germ_at_support T j.1 _ _ _ hs.1 hs.2 _
    (endpointPoint_mem_support T j) d).trans (axisGerm_corner_iff _ _ hs.1 j.2 d)

/-- Different indexed horizontal endpoints are different points. -/
theorem endpointPoint_injective : Function.Injective (endpointPoint T) := by
  intro i j he
  have hc : i.1 = j.1 := by
    by_contra hn
    have hj : endpointPoint T i ∈ support T j.1 := by
      rw [he]
      exact endpointPoint_mem_support T j
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn)
      (endpointPoint_mem_support T i) hj
  have hr : RayPresent T (endpointPoint T i) i.2 :=
    (endpointPoint_ray_iff T i i.2).mpr rfl
  rw [he] at hr
  have hd : i.2 = j.2 := (endpointPoint_ray_iff T j i.2).mp hr
  exact Prod.ext hc hd

/-- A point with just one horizontal ray is the corresponding endpoint. -/
theorem exists_endpointPoint_of_one_ray (p : ℝ × ℝ) (d : Bool)
    (hr : RayPresent T p d) (hn : ¬ RayPresent T p (!d)) :
    ∃ j : HComponent T × Bool, endpointPoint T j = p := by
  obtain ⟨c, a, b, h, _, hs, hy, hx⟩ := (rayPresent_iff_support_germ T p d).mp hr
  have hp : p ∈ support T c := by
    rw [hs]
    exact ⟨axisGerm_closed hx, hy⟩
  have hz := segmentData_spec T c
  have hg := (rayPresent_iff_germ_at_support T c _ _ _ hz.1 hz.2 p hp d).mp hr
  have he : p.1 = axisCorner (segmentData T c).1 (segmentData T c).2.1 d := by
    rcases axisGerm_eq_corner_or_strict hg with he | he
    · exact he
    · exact (hn ((rayPresent_iff_germ_at_support T c _ _ _ hz.1 hz.2 p hp (!d)).mpr
        (axisGerm_of_strict he _))).elim
  have hp' : p ∈ Icc (segmentData T c).1 (segmentData T c).2.1 ×ˢ
      ({(segmentData T c).2.2} : Set ℝ) := by
    rw [← hz.2]
    exact hp
  exact ⟨(c, d), Prod.ext he.symm hp'.2.symm⟩

end HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Geometric horizontal endpoints, identified among indexed corner points. -/
noncomputable def Tiling.horizontalEndpointPoints : Finset (ℝ × ℝ) := by
  classical
  exact T.cornerPoints.filter (fun p => (T.horizontalRaySigns p).card = 1)

/-- The horizontal endpoint set is exactly the image of the indexed endpoints. -/
theorem Tiling.mem_horizontalEndpointPoints_iff (p : ℝ × ℝ) :
    p ∈ T.horizontalEndpointPoints ↔
      ∃ j : HorizontalSides.HComponent T × Bool, HorizontalSides.endpointPoint T j = p := by
  classical
  constructor
  · intro hp
    have hc := (Finset.mem_filter.mp hp).2
    rcases (card_signs_eq_one_iff _).mp hc with h | h
    · exact HorizontalSides.exists_endpointPoint_of_one_ray T p false
        ((T.mem_horizontalRaySigns p false).mp h.1)
        (fun hr => h.2 ((T.mem_horizontalRaySigns p true).mpr hr))
    · exact HorizontalSides.exists_endpointPoint_of_one_ray T p true
        ((T.mem_horizontalRaySigns p true).mp h.1)
        (fun hr => h.2 ((T.mem_horizontalRaySigns p false).mpr hr))
  · rintro ⟨j, rfl⟩
    have hr := (HorizontalSides.endpointPoint_ray_iff T j j.2).mpr rfl
    have hn : ¬ HorizontalSides.RayPresent T (HorizontalSides.endpointPoint T j) (!j.2) := by
      intro h
      have he := (HorizontalSides.endpointPoint_ray_iff T j (!j.2)).mp h
      cases hd : j.2 <;> simp [hd] at he
    apply Finset.mem_filter.mpr
    refine ⟨T.horizontal_one_ray_mem_cornerPoints _ j.2 hr hn, ?_⟩
    apply Finset.card_eq_one.mpr
    refine ⟨j.2, ?_⟩
    ext d
    rw [T.mem_horizontalRaySigns, HorizontalSides.endpointPoint_ray_iff, Finset.mem_singleton]

/-- Two distinct horizontal endpoints for every closed horizontal component. -/
theorem Tiling.card_horizontalEndpointPoints :
    T.horizontalEndpointPoints.card = 2 * Nat.card (HorizontalSides.HComponent T) := by
  classical
  let : Finite (HorizontalSides.HComponent T) := HorizontalSides.finite_components T
  let : Fintype (HorizontalSides.HComponent T) := Fintype.ofFinite _
  have hc : (Finset.univ : Finset (HorizontalSides.HComponent T × Bool)).card =
      T.horizontalEndpointPoints.card := by
    apply Finset.card_bij (fun j _ => HorizontalSides.endpointPoint T j)
    · intro j _
      exact (T.mem_horizontalEndpointPoints_iff _).mpr ⟨j, rfl⟩
    · intro i _ j _ he
      exact HorizontalSides.endpointPoint_injective T he
    · intro p hp
      obtain ⟨j, hj⟩ := (T.mem_horizontalEndpointPoints_iff p).mp hp
      exact ⟨j, Finset.mem_univ _, hj⟩
  rw [Finset.card_univ, Fintype.card_prod] at hc
  rw [Nat.card_eq_fintype_card]
  simpa [Nat.mul_comm] using hc.symm

/-- Vertical endpoint points are characterized by the single vertical ray. -/
noncomputable def Tiling.verticalEndpointPoints : Finset (ℝ × ℝ) := by
  classical
  exact T.cornerPoints.filter (fun p => (T.verticalRaySigns p).card = 1)

theorem Tiling.verticalRaySigns_eq_transpose (p : ℝ × ℝ) :
    T.verticalRaySigns p = T.transpose.horizontalRaySigns (p.2, p.1) := by
  ext d
  exact (T.mem_verticalRaySigns p d).trans
    (T.transpose.mem_horizontalRaySigns (p.2, p.1) d).symm

theorem Tiling.mem_verticalEndpointPoints_iff_transpose (p : ℝ × ℝ) :
    p ∈ T.verticalEndpointPoints ↔ (p.2, p.1) ∈ T.transpose.horizontalEndpointPoints := by
  classical
  change (p ∈ T.cornerPoints.filter (fun q => (T.verticalRaySigns q).card = 1)) ↔
    (p.2, p.1) ∈ T.transpose.cornerPoints.filter (fun q => (T.transpose.horizontalRaySigns q).card = 1)
  rw [Finset.mem_filter, Finset.mem_filter, T.mem_cornerPoints_transpose_iff,
    T.verticalRaySigns_eq_transpose]

/-- Two distinct vertical endpoints for every closed vertical component. -/
theorem Tiling.card_verticalEndpointPoints :
    T.verticalEndpointPoints.card = 2 * Nat.card (HorizontalSides.HComponent T.transpose) := by
  classical
  rw [← T.transpose.card_horizontalEndpointPoints]
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    exact (T.mem_verticalEndpointPoints_iff_transpose p).mp hp
  · intro p _ q _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro q hq
    exact ⟨(q.2, q.1), (T.mem_verticalEndpointPoints_iff_transpose (q.2, q.1)).mpr hq, rfl⟩

#print axioms HorizontalSides.exists_segmentData
#print axioms HorizontalSides.segmentData
#print axioms HorizontalSides.segmentData_spec
#print axioms HorizontalSides.endpointPoint
#print axioms HorizontalSides.endpointPoint_mem_support
#print axioms HorizontalSides.endpointPoint_ray_iff
#print axioms HorizontalSides.endpointPoint_injective
#print axioms HorizontalSides.exists_endpointPoint_of_one_ray
#print axioms Tiling.horizontalEndpointPoints
#print axioms Tiling.mem_horizontalEndpointPoints_iff
#print axioms Tiling.card_horizontalEndpointPoints
#print axioms Tiling.verticalEndpointPoints
#print axioms Tiling.verticalRaySigns_eq_transpose
#print axioms Tiling.mem_verticalEndpointPoints_iff_transpose
#print axioms Tiling.card_verticalEndpointPoints

end Theorie.Pavages
