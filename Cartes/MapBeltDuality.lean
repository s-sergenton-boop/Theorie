import Cartes.MapBeltSweep

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section CircularBeltDuality

variable {E : Type u} (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

def circularBeltDual (h : IsCircularBelt M B) : Belt M.dual k where
  positive := B.positive
  alpha := fun i => dualAngleEquiv M (B.alpha (beltNext i.rev))
  beta := fun i => dualAngleEquiv M (B.beta i.rev)
  face := fun i => angleFace M.dual (dualAngleEquiv M (B.beta i.rev))
  face_injective := by
    intro i j hij
    apply Fin.rev_injective
    apply h
    exact eq_of_heq ((belt_dual_beta_face M B i.rev).symm.trans
      ((heq_of_eq hij).trans (belt_dual_beta_face M B j.rev)))
  alpha_ne_beta := by
    intro i j he
    exact B.alpha_ne_beta (beltNext i.rev) j.rev ((dualAngleEquiv M).injective he)
  alpha_face := fun i => (belt_dual_passage_face M B i.rev).symm
  beta_face := fun _ => rfl
  vertex_incidence := by
    intro i
    rw [beltNext_rev_next]
    exact (belt_dual_beta_vertex M B i.rev).trans (belt_dual_alpha_vertex M B i.rev).symm

theorem circularBeltDual_circular (h : IsCircularBelt M B) :
    IsCircularBelt M.dual (circularBeltDual M B h) := by
  intro i j hij
  apply Fin.rev_injective
  apply B.face_injective
  change angleVertex M.dual (dualAngleEquiv M (B.beta i.rev)) =
    angleVertex M.dual (dualAngleEquiv M (B.beta j.rev)) at hij
  exact (belt_dual_beta_vertex M B i.rev).symm.trans
    (hij.trans (belt_dual_beta_vertex M B j.rev))

end CircularBeltDuality
section CircularBeltDualSectors

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (h : IsCircularBelt M B)

theorem circularBeltDual_leftSector (i : Fin k) :
    beltLeftSector M.dual (circularBeltDual M B h) i =
      beltLeftSegment M B i.rev := by
  unfold beltLeftSector beltLeftSegment
  simp only [circularBeltDual, beltNext_rev_next]

theorem circularBeltDual_rightSector (i : Fin k) :
    beltRightSector M.dual (circularBeltDual M B h) i =
      beltRightSegment M B i.rev := by
  unfold beltRightSector beltRightSegment
  simp only [circularBeltDual, beltNext_rev_next]

theorem circularBeltDual_leftSupport (i : Fin k) :
    beltLeftSupport M.dual (circularBeltDual M B h) i =
      beltLeftSegmentSupport M B i.rev := by
  unfold beltLeftSupport beltLeftSegmentSupport
  rw [circularBeltDual_leftSector M B h i]

theorem circularBeltDual_rightSupport (i : Fin k) :
    beltRightSupport M.dual (circularBeltDual M B h) i =
      beltRightSegmentSupport M B i.rev := by
  unfold beltRightSupport beltRightSegmentSupport
  rw [circularBeltDual_rightSector M B h i]

end CircularBeltDualSectors
section BeltInverseConstruction

variable {E : Type u} (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

def beltInverse : Belt M k where
  positive := B.positive
  alpha := fun i => B.beta i.rev
  beta := fun i => B.alpha i.rev
  face := fun i => B.face i.rev
  face_injective := fun _ _ h => Fin.rev_injective (B.face_injective h)
  alpha_ne_beta := fun i j h => B.alpha_ne_beta j.rev i.rev h.symm
  alpha_face := fun i => B.beta_face i.rev
  beta_face := fun i => B.alpha_face i.rev
  vertex_incidence := by
    intro i
    have he := (B.vertex_incidence (beltNext i).rev).symm
    rw [beltNext_rev_next] at he
    exact he

theorem beltInverse_vertex (i : Fin k) :
    beltVertex M (beltInverse M B) i = beltVertex M B (beltNext i).rev := by
  change angleVertex M (B.alpha i.rev) = angleVertex M (B.beta (beltNext i).rev)
  have he := (B.vertex_incidence (beltNext i).rev).symm
  rw [beltNext_rev_next] at he
  exact he

theorem beltInverse_circular (h : IsCircularBelt M B) :
    IsCircularBelt M (beltInverse M B) := by
  intro i j hij
  rw [beltInverse_vertex M B i, beltInverse_vertex M B j] at hij
  exact beltNext_injective (Fin.rev_injective (h hij))

end BeltInverseConstruction
section BeltInverseSectors

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltInverse_leftSector (i : Fin k) :
    beltLeftSector M (beltInverse M B) i = beltRightSector M B (beltNext i).rev := by
  unfold beltLeftSector beltRightSector
  simp only [beltInverse, beltNext_rev_next]

theorem beltInverse_rightSector (i : Fin k) :
    beltRightSector M (beltInverse M B) i = beltLeftSector M B (beltNext i).rev := by
  unfold beltRightSector beltLeftSector
  simp only [beltInverse, beltNext_rev_next]

theorem beltInverse_leftSegment (i : Fin k) :
    beltLeftSegment M (beltInverse M B) i = beltRightSegment M B i.rev := by
  rfl

theorem beltInverse_rightSegment (i : Fin k) :
    beltRightSegment M (beltInverse M B) i = beltLeftSegment M B i.rev := by
  rfl

theorem beltInverse_leftSupport (i : Fin k) :
    beltLeftSupport M (beltInverse M B) i = beltRightSupport M B (beltNext i).rev := by
  unfold beltLeftSupport beltRightSupport
  rw [beltInverse_leftSector M B i]

theorem beltInverse_rightSupport (i : Fin k) :
    beltRightSupport M (beltInverse M B) i = beltLeftSupport M B (beltNext i).rev := by
  unfold beltRightSupport beltLeftSupport
  rw [beltInverse_rightSector M B i]

theorem beltInverse_leftSegmentSupport (i : Fin k) :
    beltLeftSegmentSupport M (beltInverse M B) i = beltRightSegmentSupport M B i.rev := by
  unfold beltLeftSegmentSupport beltRightSegmentSupport
  rw [beltInverse_leftSegment M B i]

theorem beltInverse_rightSegmentSupport (i : Fin k) :
    beltRightSegmentSupport M (beltInverse M B) i = beltLeftSegmentSupport M B i.rev := by
  unfold beltRightSegmentSupport beltLeftSegmentSupport
  rw [beltInverse_rightSegment M B i]

end BeltInverseSectors
section BeltInverseDualCompatibility

variable {E : Type u} (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (h : IsCircularBelt M B)

theorem beltInverseDual_alpha (i : Fin k) :
    (circularBeltDual M (beltInverse M B) (beltInverse_circular M B h)).alpha (beltNext i) =
      (beltInverse M.dual (circularBeltDual M B h)).alpha i := by
  simp only [circularBeltDual, beltInverse, beltNext_rev_next, Fin.rev_rev]

theorem beltInverseDual_beta (i : Fin k) :
    (circularBeltDual M (beltInverse M B) (beltInverse_circular M B h)).beta (beltNext i) =
      (beltInverse M.dual (circularBeltDual M B h)).beta i := by
  simp only [circularBeltDual, beltInverse, Fin.rev_rev]

theorem beltInverseDual_face (i : Fin k) :
    (circularBeltDual M (beltInverse M B) (beltInverse_circular M B h)).face (beltNext i) =
      (beltInverse M.dual (circularBeltDual M B h)).face i := by
  rw [← (circularBeltDual M (beltInverse M B) (beltInverse_circular M B h)).beta_face (beltNext i)]
  rw [← (beltInverse M.dual (circularBeltDual M B h)).beta_face i]
  rw [beltInverseDual_beta M B h i]

variable [Fintype E] [DecidableEq E]

theorem beltInverseDual_leftSector (i : Fin k) :
    beltLeftSector M.dual
      (circularBeltDual M (beltInverse M B) (beltInverse_circular M B h)) (beltNext i) =
    beltLeftSector M.dual (beltInverse M.dual (circularBeltDual M B h)) i := by
  unfold beltLeftSector
  simp only [beltInverseDual_alpha M B h, beltInverseDual_beta M B h]

theorem beltInverseDual_leftSupport (i : Fin k) :
    beltLeftSupport M.dual
      (circularBeltDual M (beltInverse M B) (beltInverse_circular M B h)) (beltNext i) =
    beltLeftSupport M.dual (beltInverse M.dual (circularBeltDual M B h)) i := by
  unfold beltLeftSupport
  rw [beltInverseDual_leftSector M B h i]

end BeltInverseDualCompatibility

end Theorie.Reseaux
