import Cartes.MapCuttings
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section Belts

variable {E : Type u} (M : RotationMap E)

def beltNext {k : ℕ} (i : Fin k) : Fin k := finRotate k i

theorem beltNext_eq_mod {k : ℕ} (i : Fin k) :
    Theorie.Reseaux.beltNext i = ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  let _ := i.neZero
  rw [Theorie.Reseaux.beltNext, finRotate_apply]
  apply Fin.ext
  simp [Fin.add_def]

structure Belt (k : ℕ) where
  positive : 0 < k
  alpha : Fin k → Angle M
  beta : Fin k → Angle M
  face : Fin k → M.Face
  face_injective : Function.Injective face
  alpha_ne_beta : ∀ i j, alpha i ≠ beta j
  alpha_face : ∀ i, angleFace M (alpha i) = face i
  beta_face : ∀ i, angleFace M (beta i) = face i
  vertex_incidence : ∀ i,
    angleVertex M (beta i) = angleVertex M (alpha (beltNext i))

theorem Belt.alpha_injective {k : ℕ} (B : Belt M k) : Function.Injective B.alpha := by
  intro i j h
  exact B.face_injective ((B.alpha_face i).symm.trans ((congrArg (angleFace M) h).trans (B.alpha_face j)))

theorem Belt.beta_injective {k : ℕ} (B : Belt M k) : Function.Injective B.beta := by
  intro i j h
  exact B.face_injective ((B.beta_face i).symm.trans ((congrArg (angleFace M) h).trans (B.beta_face j)))

variable {k : ℕ} (B : Belt M k)

def beltVertex (i : Fin k) : M.Vertex :=
  angleVertex M (B.beta i)

def IsCircularBelt : Prop :=
  Function.Injective (beltVertex M B)

theorem belt_alpha_next_ne_beta (i : Fin k) :
    B.alpha (beltNext i) ≠ B.beta i :=
  B.alpha_ne_beta _ _

theorem belt_alpha_next_vertex (i : Fin k) :
    angleVertex M (B.alpha (beltNext i)) = beltVertex M B i :=
  (B.vertex_incidence i).symm

theorem belt_alpha_beta_ne (i : Fin k) :
    B.alpha i ≠ B.beta i :=
  B.alpha_ne_beta i i

end Belts


section BeltSectors

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

omit [Fintype E] [DecidableEq E] in theorem belt_sector_sameCycle (i : Fin k) :
    M.rotation.SameCycle (B.alpha (beltNext i)) (B.beta i) :=
  (M.vertexOf_eq_iff _ _).mp (B.vertex_incidence i).symm

noncomputable def beltLeftSector (i : Fin k) : List (Dart E) :=
  tutteSector M (B.alpha (beltNext i)) (B.beta i) (belt_sector_sameCycle M B i)

noncomputable def beltRightSector (i : Fin k) : List (Dart E) :=
  tutteSector M (B.beta i) (B.alpha (beltNext i)) (belt_sector_sameCycle M B i).symm

def beltLeftSupport (i : Fin k) : Set (Dart E) :=
  {d | d ∈ beltLeftSector M B i}

def beltRightSupport (i : Fin k) : Set (Dart E) :=
  {d | d ∈ beltRightSector M B i}

def IsAdmissibleBelt : Prop :=
  ∀ i j : Fin k, i ≠ j → Disjoint (beltLeftSupport M B i) (beltLeftSupport M B j)

theorem beltLeftSupport_subset_vertex (i : Fin k) :
    beltLeftSupport M B i ⊆ vertexSupport M (beltVertex M B i) := by
  intro d hd
  have hv := tutteSectorSupport_subset_vertex M (B.alpha (beltNext i))
    (B.beta i) (belt_sector_sameCycle M B i) hd
  exact hv.trans (B.vertex_incidence i).symm

theorem beltRightSupport_subset_vertex (i : Fin k) :
    beltRightSupport M B i ⊆ vertexSupport M (beltVertex M B i) :=
  tutteSectorSupport_subset_vertex M (B.beta i) (B.alpha (beltNext i))
    (belt_sector_sameCycle M B i).symm

theorem circularBelt_admissible (h : IsCircularBelt M B) :
    IsAdmissibleBelt M B := by
  intro i j hij
  exact Theorie.RelationalSurgery.disjoint_of_injective_fiber_labels M.vertexOf
    (beltVertex M B) (beltLeftSupport M B) h
    (beltLeftSupport_subset_vertex M B) hij

end BeltSectors


section BeltSectorProperties

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltLeftSector_nonempty (i : Fin k) :
    beltLeftSector M B i ≠ [] :=
  tutteSector_nonempty M _ _ (belt_sector_sameCycle M B i)

theorem beltRightSector_nonempty (i : Fin k) :
    beltRightSector M B i ≠ [] :=
  tutteSector_nonempty M _ _ (belt_sector_sameCycle M B i).symm

theorem beltLeftSector_nodup (i : Fin k) :
    (beltLeftSector M B i).Nodup :=
  tutteSector_nodup M _ _ (belt_sector_sameCycle M B i)

theorem beltRightSector_nodup (i : Fin k) :
    (beltRightSector M B i).Nodup :=
  tutteSector_nodup M _ _ (belt_sector_sameCycle M B i).symm

theorem belt_oppositeSectors_disjoint (i : Fin k) :
    Disjoint (beltLeftSupport M B i) (beltRightSupport M B i) :=
  tutteSectorSupport_opposite_disjoint M _ _ (belt_sector_sameCycle M B i)
    (belt_alpha_next_ne_beta M B i)

theorem belt_oppositeSectors_union (i : Fin k) :
    beltLeftSupport M B i ∪ beltRightSupport M B i =
      vertexSupport M (beltVertex M B i) := by
  change tutteSectorSupport M _ _ (belt_sector_sameCycle M B i) ∪
    tutteSectorSupport M _ _ (belt_sector_sameCycle M B i).symm = _
  rw [tutteSectorSupport_opposite_union M _ _ (belt_sector_sameCycle M B i)
    (belt_alpha_next_ne_beta M B i)]
  exact congrArg (vertexSupport M) (B.vertex_incidence i).symm

end BeltSectorProperties


section BeltDualIncidence

variable {E : Type u} (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem belt_dual_angles_sameCycle (i : Fin k) :
    M.dual.rotation.SameCycle (dualAngleEquiv M (B.alpha i))
      (dualAngleEquiv M (B.beta i)) := by
  apply (M.dual.vertexOf_eq_iff _ _).mp
  change angleVertex M.dual (dualAngleEquiv M (B.alpha i)) =
    angleVertex M.dual (dualAngleEquiv M (B.beta i))
  rw [dualAngle_vertex, dualAngle_vertex, B.alpha_face, B.beta_face]

theorem belt_dual_angles_ne (i : Fin k) :
    dualAngleEquiv M (B.alpha i) ≠ dualAngleEquiv M (B.beta i) := by
  intro h
  exact B.alpha_ne_beta i i ((dualAngleEquiv M).injective h)

end BeltDualIncidence

section BeltSegments

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

noncomputable def beltLeftSegment (i : Fin k) : List (Dart E) :=
  tutteSector M.dual (dualAngleEquiv M (B.alpha i))
    (dualAngleEquiv M (B.beta i)) (belt_dual_angles_sameCycle M B i)

noncomputable def beltRightSegment (i : Fin k) : List (Dart E) :=
  tutteSector M.dual (dualAngleEquiv M (B.beta i))
    (dualAngleEquiv M (B.alpha i)) (belt_dual_angles_sameCycle M B i).symm

def beltLeftSegmentSupport (i : Fin k) : Set (Dart E) :=
  {d | d ∈ beltLeftSegment M B i}

def beltRightSegmentSupport (i : Fin k) : Set (Dart E) :=
  {d | d ∈ beltRightSegment M B i}

theorem beltLeftSegment_nonempty (i : Fin k) :
    beltLeftSegment M B i ≠ [] :=
  tutteSector_nonempty M.dual _ _ (belt_dual_angles_sameCycle M B i)

theorem beltRightSegment_nonempty (i : Fin k) :
    beltRightSegment M B i ≠ [] :=
  tutteSector_nonempty M.dual _ _ (belt_dual_angles_sameCycle M B i).symm

theorem beltLeftSegment_nodup (i : Fin k) :
    (beltLeftSegment M B i).Nodup :=
  tutteSector_nodup M.dual _ _ (belt_dual_angles_sameCycle M B i)

theorem beltRightSegment_nodup (i : Fin k) :
    (beltRightSegment M B i).Nodup :=
  tutteSector_nodup M.dual _ _ (belt_dual_angles_sameCycle M B i).symm

theorem belt_oppositeSegments_disjoint (i : Fin k) :
    Disjoint (beltLeftSegmentSupport M B i) (beltRightSegmentSupport M B i) :=
  tutteSectorSupport_opposite_disjoint M.dual _ _
    (belt_dual_angles_sameCycle M B i) (belt_dual_angles_ne M B i)

end BeltSegments


section BeltSegmentProperties

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltLeftSegment_subset_face (i : Fin k) :
    beltLeftSegmentSupport M B i ⊆ vertexSupport M.dual (B.face i) := by
  intro d hd
  have hv := tutteSectorSupport_subset_vertex M.dual _ _
    (belt_dual_angles_sameCycle M B i) hd
  change M.dual.vertexOf d = B.face i
  exact hv.trans ((dualAngle_vertex M (B.alpha i)).trans (B.alpha_face i))

theorem beltRightSegment_subset_face (i : Fin k) :
    beltRightSegmentSupport M B i ⊆ vertexSupport M.dual (B.face i) := by
  intro d hd
  have hv := tutteSectorSupport_subset_vertex M.dual _ _
    (belt_dual_angles_sameCycle M B i).symm hd
  change M.dual.vertexOf d = B.face i
  exact hv.trans ((dualAngle_vertex M (B.beta i)).trans (B.beta_face i))

theorem belt_oppositeSegments_union (i : Fin k) :
    beltLeftSegmentSupport M B i ∪ beltRightSegmentSupport M B i =
      vertexSupport M.dual (B.face i) := by
  change tutteSectorSupport M.dual _ _ (belt_dual_angles_sameCycle M B i) ∪
    tutteSectorSupport M.dual _ _ (belt_dual_angles_sameCycle M B i).symm = _
  rw [tutteSectorSupport_opposite_union M.dual _ _
    (belt_dual_angles_sameCycle M B i) (belt_dual_angles_ne M B i)]
  exact congrArg (vertexSupport M.dual)
    ((dualAngle_vertex M (B.alpha i)).trans (B.alpha_face i))

theorem beltLeftSegments_pairwise_disjoint {i j : Fin k} (h : i ≠ j) :
    Disjoint (beltLeftSegmentSupport M B i) (beltLeftSegmentSupport M B j) := by
  exact Theorie.RelationalSurgery.disjoint_of_injective_fiber_labels M.dual.vertexOf
    B.face (beltLeftSegmentSupport M B) B.face_injective
    (beltLeftSegment_subset_face M B) h

theorem beltRightSegments_pairwise_disjoint {i j : Fin k} (h : i ≠ j) :
    Disjoint (beltRightSegmentSupport M B i) (beltRightSegmentSupport M B j) := by
  exact Theorie.RelationalSurgery.disjoint_of_injective_fiber_labels M.dual.vertexOf
    B.face (beltRightSegmentSupport M B) B.face_injective
    (beltRightSegment_subset_face M B) h

theorem beltLeftRightSegments_disjoint (i j : Fin k) :
    Disjoint (beltLeftSegmentSupport M B i) (beltRightSegmentSupport M B j) := by
  by_cases h : i = j
  · subst j
    exact belt_oppositeSegments_disjoint M B i
  · apply Set.disjoint_left.mpr
    intro d hi hj
    exact h (B.face_injective ((beltLeftSegment_subset_face M B i hi).symm.trans
      (beltRightSegment_subset_face M B j hj)))

end BeltSegmentProperties
section BeltBoundaryLists

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

noncomputable def beltLeftSwirlList : List (Dart E) :=
  (List.finRange k).flatMap (beltLeftSegment M B)

noncomputable def beltRightSwirlList : List (Dart E) :=
  (List.finRange k).reverse.flatMap (beltRightSegment M B)

noncomputable def beltLeftSweepList : List (Dart E) :=
  (List.finRange k).reverse.flatMap (beltLeftSector M B)

theorem beltLeftSwirlList_nodup : (beltLeftSwirlList M B).Nodup :=
  nodup_flatMap_of_disjoint_supports (List.finRange k) (beltLeftSegment M B) (List.nodup_finRange k)
    (beltLeftSegment_nodup M B)
    (fun _ _ h => beltLeftSegments_pairwise_disjoint M B h)

theorem beltRightSwirlList_nodup : (beltRightSwirlList M B).Nodup :=
  nodup_flatMap_of_disjoint_supports (List.finRange k).reverse (beltRightSegment M B)
    (List.nodup_reverse.mpr (List.nodup_finRange k))
    (beltRightSegment_nodup M B)
    (fun _ _ h => beltRightSegments_pairwise_disjoint M B h)

theorem beltLeftSweepList_nodup (h : IsAdmissibleBelt M B) :
    (beltLeftSweepList M B).Nodup :=
  nodup_flatMap_of_disjoint_supports (List.finRange k).reverse (beltLeftSector M B)
    (List.nodup_reverse.mpr (List.nodup_finRange k))
    (beltLeftSector_nodup M B) h

theorem beltLeftSwirlList_nonempty : beltLeftSwirlList M B ≠ [] :=
  flatMap_nonempty_of_member (List.finRange k) (beltLeftSegment M B) ⟨0, B.positive⟩
    (List.mem_finRange _) (beltLeftSegment_nonempty M B _)

theorem beltRightSwirlList_nonempty : beltRightSwirlList M B ≠ [] :=
  flatMap_nonempty_of_member (List.finRange k).reverse (beltRightSegment M B) ⟨0, B.positive⟩
    (by simp) (beltRightSegment_nonempty M B _)

theorem beltLeftSweepList_nonempty : beltLeftSweepList M B ≠ [] :=
  flatMap_nonempty_of_member (List.finRange k).reverse (beltLeftSector M B) ⟨0, B.positive⟩
    (by simp) (beltLeftSector_nonempty M B _)

end BeltBoundaryLists


section BeltBoundaryCycles

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

noncomputable def beltLeftSwirl : Equiv.Perm (Dart E) :=
  (beltLeftSwirlList M B).formPerm

noncomputable def beltRightSwirl : Equiv.Perm (Dart E) :=
  (beltRightSwirlList M B).formPerm

noncomputable def beltLeftSweep : Equiv.Perm (Dart E) :=
  (beltLeftSweepList M B).formPerm

def beltLeftSwirlSupport : Set (Dart E) :=
  {d | d ∈ beltLeftSwirlList M B}

def beltRightSwirlSupport : Set (Dart E) :=
  {d | d ∈ beltRightSwirlList M B}

def beltLeftSweepSupport : Set (Dart E) :=
  {d | d ∈ beltLeftSweepList M B}

theorem mem_beltLeftSwirlSupport (d : Dart E) :
    d ∈ beltLeftSwirlSupport M B ↔ ∃ i : Fin k, d ∈ beltLeftSegmentSupport M B i := by
  change d ∈ (List.finRange k).flatMap (beltLeftSegment M B) ↔ _
  apply mem_flatMap_of_exhaustive_indices
  intro i
  simp

theorem mem_beltRightSwirlSupport (d : Dart E) :
    d ∈ beltRightSwirlSupport M B ↔ ∃ i : Fin k, d ∈ beltRightSegmentSupport M B i := by
  change d ∈ (List.finRange k).reverse.flatMap (beltRightSegment M B) ↔ _
  apply mem_flatMap_of_exhaustive_indices
  intro i
  simp

theorem mem_beltLeftSweepSupport (d : Dart E) :
    d ∈ beltLeftSweepSupport M B ↔ ∃ i : Fin k, d ∈ beltLeftSupport M B i := by
  change d ∈ (List.finRange k).reverse.flatMap (beltLeftSector M B) ↔ _
  apply mem_flatMap_of_exhaustive_indices
  intro i
  simp

theorem beltSwirlSupports_disjoint :
    Disjoint (beltLeftSwirlSupport M B) (beltRightSwirlSupport M B) := by
  apply Set.disjoint_left.mpr
  intro d hl hr
  obtain ⟨i, hi⟩ := (mem_beltLeftSwirlSupport M B d).mp hl
  obtain ⟨j, hj⟩ := (mem_beltRightSwirlSupport M B d).mp hr
  exact (Set.disjoint_left.mp (beltLeftRightSegments_disjoint M B i j)) hi hj

theorem beltSwirlSupports_union :
    beltLeftSwirlSupport M B ∪ beltRightSwirlSupport M B =
      {d | ∃ i : Fin k, M.dual.vertexOf d = B.face i} := by
  ext d
  constructor
  · intro hd
    rcases hd with hl | hr
    · obtain ⟨i, hi⟩ := (mem_beltLeftSwirlSupport M B d).mp hl
      exact ⟨i, beltLeftSegment_subset_face M B i hi⟩
    · obtain ⟨i, hi⟩ := (mem_beltRightSwirlSupport M B d).mp hr
      exact ⟨i, beltRightSegment_subset_face M B i hi⟩
  · rintro ⟨i, hi⟩
    have hm : d ∈ beltLeftSegmentSupport M B i ∪ beltRightSegmentSupport M B i := by
      rw [belt_oppositeSegments_union M B i]
      exact hi
    rcases hm with hl | hr
    · exact Or.inl ((mem_beltLeftSwirlSupport M B d).mpr ⟨i, hl⟩)
    · exact Or.inr ((mem_beltRightSwirlSupport M B d).mpr ⟨i, hr⟩)

end BeltBoundaryCycles
section BeltBoundaryOrbits

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltLeftSwirl_sameCycle_iff {a b : Dart E}
    (ha : a ∈ beltLeftSwirlSupport M B) :
    (beltLeftSwirl M B).SameCycle a b ↔ b ∈ beltLeftSwirlSupport M B :=
  formPerm_sameCycle_iff_mem_of_nodup _ (beltLeftSwirlList_nodup M B) ha

theorem beltRightSwirl_sameCycle_iff {a b : Dart E}
    (ha : a ∈ beltRightSwirlSupport M B) :
    (beltRightSwirl M B).SameCycle a b ↔ b ∈ beltRightSwirlSupport M B :=
  formPerm_sameCycle_iff_mem_of_nodup _ (beltRightSwirlList_nodup M B) ha

theorem beltLeftSweep_sameCycle_iff (h : IsAdmissibleBelt M B) {a b : Dart E}
    (ha : a ∈ beltLeftSweepSupport M B) :
    (beltLeftSweep M B).SameCycle a b ↔ b ∈ beltLeftSweepSupport M B :=
  formPerm_sameCycle_iff_mem_of_nodup _ (beltLeftSweepList_nodup M B h) ha

theorem beltLeftSwirl_fixes_outside {d : Dart E}
    (h : d ∉ beltLeftSwirlSupport M B) : beltLeftSwirl M B d = d :=
  List.formPerm_apply_of_notMem h

theorem beltRightSwirl_fixes_outside {d : Dart E}
    (h : d ∉ beltRightSwirlSupport M B) : beltRightSwirl M B d = d :=
  List.formPerm_apply_of_notMem h

theorem beltLeftSweep_fixes_outside (_h : IsAdmissibleBelt M B) {d : Dart E}
    (hd : d ∉ beltLeftSweepSupport M B) : beltLeftSweep M B d = d :=
  List.formPerm_apply_of_notMem hd

end BeltBoundaryOrbits


section BeltDualRelations

variable {E : Type u} (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem belt_dual_alpha_vertex (i : Fin k) :
    angleVertex M.dual (dualAngleEquiv M (B.alpha i)) = B.face i :=
  (dualAngle_vertex M (B.alpha i)).trans (B.alpha_face i)

theorem belt_dual_beta_vertex (i : Fin k) :
    angleVertex M.dual (dualAngleEquiv M (B.beta i)) = B.face i :=
  (dualAngle_vertex M (B.beta i)).trans (B.beta_face i)

theorem belt_dual_beta_face (i : Fin k) :
    HEq (angleFace M.dual (dualAngleEquiv M (B.beta i))) (beltVertex M B i) :=
  dualAngle_face_class M (B.beta i)

theorem belt_dual_next_alpha_face (i : Fin k) :
    HEq (angleFace M.dual (dualAngleEquiv M (B.alpha (beltNext i))))
      (beltVertex M B i) := by
  have h := dualAngle_face_class M (B.alpha (beltNext i))
  rw [belt_alpha_next_vertex M B i] at h
  exact h

theorem belt_dual_passage_face (i : Fin k) :
    angleFace M.dual (dualAngleEquiv M (B.beta i)) =
      angleFace M.dual (dualAngleEquiv M (B.alpha (beltNext i))) :=
  eq_of_heq ((belt_dual_beta_face M B i).trans
    (belt_dual_next_alpha_face M B i).symm)

theorem belt_dual_face_vertices_injective :
    Function.Injective (fun i : Fin k =>
      angleVertex M.dual (dualAngleEquiv M (B.alpha i))) := by
  intro i j h
  apply B.face_injective
  change angleVertex M.dual (dualAngleEquiv M (B.alpha i)) = angleVertex M.dual (dualAngleEquiv M (B.alpha j)) at h
  exact (belt_dual_alpha_vertex M B i).symm.trans (h.trans (belt_dual_alpha_vertex M B j))

end BeltDualRelations

end Theorie.Reseaux

namespace Theorie.Reseaux

theorem beltNext_last_eq_zero (n : ℕ) :
    beltNext (Fin.last n) = 0 := by
  apply Fin.ext
  rw [beltNext_eq_mod]
  change (n + 1) % (n + 1) = 0
  exact Nat.mod_self _

section BeltReversedIndex

theorem beltNext_rev_next {k : ℕ} (i : Fin k) :
    beltNext (beltNext i).rev = i.rev := by
  apply Fin.ext
  rw [beltNext_eq_mod]
  change ((beltNext i).rev.val + 1) % k = i.rev.val
  simp only [Fin.val_rev]
  rw [beltNext_eq_mod]
  change (k - ((i.val + 1) % k + 1) + 1) % k = k - (i.val + 1)
  by_cases hi : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi]
    have hj : k - (i.val + 1 + 1) + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hj]
    omega
  · have he : i.val + 1 = k := by omega
    rw [he, Nat.mod_self]
    have hz : k - 1 + 1 = k := by omega
    change (k - 1 + 1) % k = k - k
    rw [hz, Nat.mod_self, Nat.sub_self]

theorem beltNext_injective {k : ℕ} :
    Function.Injective (@beltNext k) := by
  exact (finRotate k).injective

theorem beltNext_bijective {k : ℕ} :
    Function.Bijective (@beltNext k) := by
  exact (finRotate k).bijective

end BeltReversedIndex

end Theorie.Reseaux
