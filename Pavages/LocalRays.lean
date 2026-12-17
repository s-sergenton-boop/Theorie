import Pavages.LocalJunctions
import Interfaces.ComponentNetwork

/-! # Local horizontal rays and closed component supports
A ray records a one-sided germ of an indexed side, not an infinite line.
See ETUDE-100.md, V.2b. -/

open Set Theorie.Topologie
namespace Theorie.Pavages
namespace HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- A horizontal side extends from the point in the specified direction. -/
def RayPresent (p : ℝ × ℝ) (d : Bool) : Prop :=
  ∃ j : SideIndex n, p.2 = sideHeight T j ∧
    axisGerm (T.tile j.1).x ((T.tile j.1).x + (T.tile j.1).side) p.1 d

/-- A side germ separates an occupied quadrant from the opposite vertical
quadrant of the same horizontal sign, which that tile does not occupy. -/
theorem rayPresent_iff_occupies (p : ℝ × ℝ) (d : Bool) :
    RayPresent T p d ↔ ∃ (i : Fin n) (e : Bool),
      (T.tile i).OccupiesQuadrant p (d, e) ∧
      ¬ (T.tile i).OccupiesQuadrant p (d, !e) := by
  constructor
  · rintro ⟨⟨i, k⟩, hy, hx⟩
    have hs := (T.tile i).side_pos
    cases k
    · change p.2 = (T.tile i).y at hy
      refine ⟨i, true, ⟨hx, ?_⟩, ?_⟩
      · change (T.tile i).y ≤ p.2 ∧ p.2 < (T.tile i).y + (T.tile i).side
        constructor <;> linarith
      · intro h
        have h' : (T.tile i).y < p.2 ∧ p.2 ≤ (T.tile i).y + (T.tile i).side := h.2
        linarith [h'.1]
    · change p.2 = (T.tile i).y + (T.tile i).side at hy
      refine ⟨i, false, ⟨hx, ?_⟩, ?_⟩
      · change (T.tile i).y < p.2 ∧ p.2 ≤ (T.tile i).y + (T.tile i).side
        constructor <;> linarith
      · intro h
        have h' : (T.tile i).y ≤ p.2 ∧ p.2 < (T.tile i).y + (T.tile i).side := h.2
        linarith [h'.2]
  · rintro ⟨i, e, hi, hn⟩
    rcases axisGerm_eq_corner_or_strict hi.2 with he | he
    · cases e
      · exact ⟨(i, .upper), he, hi.1⟩
      · exact ⟨(i, .lower), he, hi.1⟩
    · exact (hn ⟨hi.1, axisGerm_of_strict he _⟩).elim

/-- At two admissible adjacent quadrants, a ray exists exactly when their
occupants are distinct. -/
theorem rayPresent_iff_distinct_tiles (p : ℝ × ℝ) (d : Bool) (i j : Fin n)
    (hi : (T.tile i).OccupiesQuadrant p (d, false))
    (hj : (T.tile j).OccupiesQuadrant p (d, true)) :
    RayPresent T p d ↔ i ≠ j := by
  have unique (q : Quadrant) (a b : Fin n)
      (ha : (T.tile a).OccupiesQuadrant p q)
      (hb : (T.tile b).OccupiesQuadrant p q) : a = b := by
    obtain ⟨k, _, hk⟩ := T.existsUnique_quadrant_tile p q
      (T.occupied_quadrant_inside p q a ha)
    exact (hk a ha).trans (hk b hb).symm
  rw [rayPresent_iff_occupies]
  constructor
  · rintro ⟨k, e, hk, hn⟩ he
    subst j
    cases e
    · have h := unique (d, false) k i hk hi
      subst k
      exact hn hj
    · have h := unique (d, true) k i hk hj
      subst k
      exact hn hi
  · intro hn
    refine ⟨i, false, hi, ?_⟩
    intro h
    exact hn (unique (d, true) i j h hj)

/-- An occupied quadrant adjacent to an inadmissible quadrant forces a ray. -/
theorem rayPresent_of_boundary_quadrant (p : ℝ × ℝ) (d e : Bool) (i : Fin n)
    (hi : (T.tile i).OccupiesQuadrant p (d, e))
    (ho : ¬ quadrantInside W H p (d, !e)) : RayPresent T p d := by
  apply (rayPresent_iff_occupies T p d).mpr
  exact ⟨i, e, hi, fun h => ho (T.occupied_quadrant_inside p _ i h)⟩

/-- The germs of the indexed sides are exactly those of the closed component
supports. The reverse implication uses the finite set of critical abscissae. -/
theorem rayPresent_iff_support_germ (p : ℝ × ℝ) (d : Bool) :
    RayPresent T p d ↔ ∃ (c : HComponent T) (a b h : ℝ),
      a < b ∧ support T c = Icc a b ×ˢ ({h} : Set ℝ) ∧
      p.2 = h ∧ axisGerm a b p.1 d := by
  classical
  constructor
  · rintro ⟨j, hy, hx⟩
    obtain ⟨a, b, h, hab, hs⟩ := support_segment T (sideComponent T j)
    have hp : p ∈ sideSet T j := ⟨axisGerm_closed hx, hy⟩
    have hp' := sideSet_subset_support T j hp
    rw [hs] at hp'
    have hl : ((T.tile j.1).x, sideHeight T j) ∈ sideSet T j :=
      ⟨⟨le_rfl, le_add_of_nonneg_right (T.tile j.1).side_pos.le⟩, rfl⟩
    have hr : ((T.tile j.1).x + (T.tile j.1).side, sideHeight T j) ∈ sideSet T j :=
      ⟨⟨le_add_of_nonneg_right (T.tile j.1).side_pos.le, le_rfl⟩, rfl⟩
    have hl' := sideSet_subset_support T j hl
    have hr' := sideSet_subset_support T j hr
    rw [hs] at hl' hr'
    refine ⟨sideComponent T j, a, b, h, hab, hs, hp'.2, ?_⟩
    cases d
    · exact ⟨hl'.1.1.trans_lt hx.1, hp'.1.2⟩
    · exact ⟨hp'.1.1, hx.2.trans_le hr'.1.2⟩
  · rintro ⟨c, a, b, h, _, hs, hy, hx⟩
    let C : Finset ℝ := insert a (insert b T.criticalX)
    obtain ⟨δ, hd, hg⟩ := exists_finite_coordinate_gap C p.1
    have ha : a ∈ C := by simp [C]
    have hb : b ∈ C := by simp [C]
    have hp : (axisProbe p.1 δ d, p.2) ∈ support T c := by
      rw [hs]
      exact ⟨(axisGerm_probe_iff a b p.1 δ d hd (hg a ha) (hg b hb)).2.mp hx, hy⟩
    obtain ⟨j, _, hj⟩ := (mem_componentUnion (sideSet T) c _).mp hp
    let s := T.tile j.1
    have hl : s.x ∈ T.criticalX := by
      unfold Tiling.criticalX
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨j.1, Finset.mem_univ _, rfl⟩))))
    have hr : s.x + s.side ∈ T.criticalX := by
      unfold Tiling.criticalX
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨j.1, Finset.mem_univ _, rfl⟩))))
    have hl' : s.x ∈ C := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl)
    have hr' : s.x + s.side ∈ C := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)
    exact ⟨j, hj.2, (axisGerm_probe_iff s.x (s.x + s.side) p.1 δ d hd
      (hg _ hl') (hg _ hr')).2.mpr hj.1⟩

/-- Both horizontal germs of the same closed segment occur precisely at a
strictly interior point of that segment. -/
theorem axisGerm_both_iff (a b x : ℝ) :
    axisGerm a b x false ∧ axisGerm a b x true ↔ a < x ∧ x < b := by
  change (a < x ∧ x ≤ b) ∧ (a ≤ x ∧ x < b) ↔ _
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, ⟨h.1.le, h.2⟩⟩⟩

/-- At a point of a specified component, its segment alone determines the ray. -/
theorem rayPresent_iff_germ_at_support (c : HComponent T) (a b h : ℝ)
    (hab : a < b) (hs : support T c = Icc a b ×ˢ ({h} : Set ℝ))
    (p : ℝ × ℝ) (hp : p ∈ support T c) (d : Bool) :
    RayPresent T p d ↔ axisGerm a b p.1 d := by
  have hpc : p ∈ Icc a b ×ˢ ({h} : Set ℝ) := by
    rw [← hs]
    exact hp
  constructor
  · intro hray
    obtain ⟨c', a', b', h', hab', hs', hy', hg'⟩ :=
      (rayPresent_iff_support_germ T p d).mp hray
    have hp' : p ∈ support T c' := by
      rw [hs']
      exact ⟨axisGerm_closed hg', hy'⟩
    have he : c' = c := by
      by_contra hn
      exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn) hp' hp
    subst c'
    have hl : (a', h') ∈ support T c := by
      rw [hs']
      exact ⟨⟨le_rfl, hab'.le⟩, rfl⟩
    have hr : (b', h') ∈ support T c := by
      rw [hs']
      exact ⟨⟨hab'.le, le_rfl⟩, rfl⟩
    rw [hs] at hl hr
    cases d
    · exact ⟨hl.1.1.trans_lt hg'.1, hpc.1.2⟩
    · exact ⟨hpc.1.1, hg'.2.trans_le hr.1.2⟩
  · intro hg
    exact (rayPresent_iff_support_germ T p d).mpr ⟨c, a, b, h, hab, hs, hpc.2, hg⟩

/-- A point of a nondegenerate horizontal component is an endpoint exactly
when one of its two horizontal rays, and not the other, is present. -/
theorem endpoint_iff_one_ray (c : HComponent T) (a b h : ℝ)
    (hab : a < b) (hs : support T c = Icc a b ×ˢ ({h} : Set ℝ))
    (p : ℝ × ℝ) (hp : p ∈ support T c) :
    ((RayPresent T p false ∧ ¬ RayPresent T p true) ∨
      (RayPresent T p true ∧ ¬ RayPresent T p false)) ↔ p.1 = a ∨ p.1 = b := by
  rw [rayPresent_iff_germ_at_support T c a b h hab hs p hp false,
    rayPresent_iff_germ_at_support T c a b h hab hs p hp true]
  change (((a < p.1 ∧ p.1 ≤ b) ∧ ¬ (a ≤ p.1 ∧ p.1 < b)) ∨
    ((a ≤ p.1 ∧ p.1 < b) ∧ ¬ (a < p.1 ∧ p.1 ≤ b))) ↔ _
  constructor
  · intro hr
    rcases hr with hleft | hright
    · obtain ⟨hm, hn⟩ := hleft
      right
      exact le_antisymm hm.2 (le_of_not_gt (fun ht => hn ⟨hm.1.le, ht⟩))
    · obtain ⟨hm, hn⟩ := hright
      left
      exact le_antisymm (le_of_not_gt (fun ht => hn ⟨ht, hm.2.le⟩)) hm.1
  · intro he
    rcases he with ha | hb
    · right
      exact ⟨⟨ha.ge, by linarith⟩, fun ht => (ne_of_lt ht.1) ha.symm⟩
    · left
      exact ⟨⟨by linarith, hb.le⟩, fun ht => (ne_of_lt ht.2) hb⟩

end HorizontalSides

#print axioms HorizontalSides.RayPresent
#print axioms HorizontalSides.rayPresent_iff_occupies
#print axioms HorizontalSides.rayPresent_iff_distinct_tiles
#print axioms HorizontalSides.rayPresent_of_boundary_quadrant
#print axioms HorizontalSides.rayPresent_iff_support_germ
#print axioms HorizontalSides.axisGerm_both_iff
#print axioms HorizontalSides.rayPresent_iff_germ_at_support
#print axioms HorizontalSides.endpoint_iff_one_ray

end Theorie.Pavages
