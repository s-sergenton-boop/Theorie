import Cartes.MapComponents

namespace Theorie.Reseaux

universe u

section Angles

variable {E : Type u} (M : RotationMap E)

/-- An angle is indexed by the dart preceding it in the vertex rotation. -/
def Angle (_M : RotationMap E) := Dart E

def angleOf (d : Dart E) : Angle M := d

def angleBefore (a : Angle M) : Dart E := a

def angleAfter (a : Angle M) : Dart E := M.rotation (angleBefore M a)

def angleVertex (a : Angle M) : M.Vertex := M.vertexOf (angleBefore M a)

def angleFace (a : Angle M) : M.Face := M.faceOf (Dart.reverse (angleBefore M a))

@[simp] theorem angleBefore_angleOf (d : Dart E) :
    angleBefore M (angleOf M d) = d := rfl

@[simp] theorem angleOf_angleBefore (a : Angle M) :
    angleOf M (angleBefore M a) = a := rfl

theorem angle_vertex_incidence (a : Angle M) :
    M.vertexOf (angleAfter M a) = angleVertex M a := by
  exact M.vertexOf_rotation (angleBefore M a)

theorem angle_face_incidence (a : Angle M) :
    M.faceOf (angleAfter M a) = angleFace M a := by
  exact M.faceOf_rotation (angleBefore M a)

def angleBeforeEquiv : Angle M ≃ Dart E where
  toFun := angleBefore M
  invFun := angleOf M
  left_inv := angleOf_angleBefore M
  right_inv := angleBefore_angleOf M

def angleAfterEquiv : Angle M ≃ Dart E :=
  (angleBeforeEquiv M).trans M.rotation

theorem angleVertex_surjective : Function.Surjective (angleVertex M) := by
  intro q
  obtain ⟨d, hd⟩ := M.vertexOf_surjective q
  exact ⟨angleOf M d, hd⟩

theorem angleFace_surjective : Function.Surjective (angleFace M) := by
  intro q
  obtain ⟨d, hd⟩ := M.faceOf_surjective q
  refine ⟨angleOf M (Dart.reverse d), ?_⟩
  change M.faceOf (Dart.reverse (Dart.reverse d)) = q
  simpa only [Dart.reverse_reverse] using hd

def dualAngleEquiv : Angle M ≃ Angle M.dual :=
  ((angleBeforeEquiv M).trans Dart.reverse).trans (angleBeforeEquiv M.dual).symm

@[simp] theorem dualAngle_before (a : Angle M) :
    angleBefore M.dual (dualAngleEquiv M a) = Dart.reverse (angleBefore M a) := rfl

theorem dualAngle_after (a : Angle M) :
    angleAfter M.dual (dualAngleEquiv M a) = angleAfter M a := by
  change M.facePerm (Dart.reverse (angleBefore M a)) = M.rotation (angleBefore M a)
  exact M.facePerm_reverse (angleBefore M a)

theorem dualAngle_vertex (a : Angle M) :
    angleVertex M.dual (dualAngleEquiv M a) = angleFace M a := rfl

theorem dualAngle_face_class (a : Angle M) :
    HEq (angleFace M.dual (dualAngleEquiv M a)) (angleVertex M a) := by
  change HEq (PermutationOrbits.classOf M.dual.facePerm
    (Dart.reverse (Dart.reverse (angleBefore M a))))
    (PermutationOrbits.classOf M.rotation (angleBefore M a))
  rw [M.dual_facePerm, Dart.reverse_reverse]

theorem card_angles : Nat.card (Angle M) = 2 * Nat.card E := by
  rw [Nat.card_congr (angleBeforeEquiv M)]
  change Nat.card (E × Bool) = _
  rw [Nat.card_prod]
  simp [Nat.mul_comm]

end Angles

end Theorie.Reseaux
