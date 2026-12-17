import Certification.OrbitCertificates
import Graphes.MapDuality

/-! # Two exact dart labels and uniqueness of rotation
The successor has the same primal origin and the face of the reversed dart.
The pair of labels need not be injective in a general map. -/

namespace Theorie.Reseaux.RotationMap

variable {E V U : Type*} (M : RotationMap E) (G : Network V E) (D : Network U E)

def pairedOrigin (d : Dart E) : V × U := (G.dartOrigin d, D.dartOrigin d)

theorem successor_labels (hG : M.Realizes G) (hD : M.dual.Realizes D) (d : Dart E) :
    pairedOrigin G D (M.rotation d) = (G.dartOrigin d, D.dartOrigin (Dart.reverse d)) := by
  apply Prod.ext
  · exact M.realizes_origin_rotation hG d
  · change D.dartOrigin (M.rotation d) = D.dartOrigin (Dart.reverse d)
    have h := M.dual.realizes_origin_rotation hD (Dart.reverse d)
    simpa only [dual_rotation, facePerm_reverse] using h

/-- Exact labels determine the rotation whenever a primal-face label pair
identifies at most one dart. This is not a general uniqueness theorem. -/
theorem rotation_eq_of_pair_injective (N : RotationMap E)
    (hG : M.Realizes G) (hD : M.dual.Realizes D)
    (kG : N.Realizes G) (kD : N.dual.Realizes D)
    (hinj : Function.Injective (pairedOrigin G D)) : M.rotation = N.rotation := by
  apply Equiv.ext
  intro d
  apply hinj
  exact (M.successor_labels G D hG hD d).trans (N.successor_labels G D kG kD d).symm

theorem map_eq_of_pair_injective (N : RotationMap E)
    (hG : M.Realizes G) (hD : M.dual.Realizes D)
    (kG : N.Realizes G) (kD : N.dual.Realizes D)
    (hinj : Function.Injective (pairedOrigin G D)) : M = N := by
  have h := M.rotation_eq_of_pair_injective G D N hG hD kG kD hinj
  cases M
  cases N
  exact congrArg RotationMap.mk h

#print axioms Theorie.Reseaux.RotationMap.pairedOrigin
#print axioms Theorie.Reseaux.RotationMap.successor_labels
#print axioms Theorie.Reseaux.RotationMap.rotation_eq_of_pair_injective
#print axioms Theorie.Reseaux.RotationMap.map_eq_of_pair_injective

end Theorie.Reseaux.RotationMap
