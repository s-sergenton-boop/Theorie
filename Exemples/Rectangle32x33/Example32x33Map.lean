import Exemples.Rectangle32x33.Example32x33Reconstruction
import Certification.RotationPairCertificates
import Interfaces.MarkedMapPresentation

/-! # Exact marked map with both vertex and face labels certified -/
open Theorie.Reseaux

namespace Theorie.Pavages.Example32x33

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def rotationStep (d : Dart (Option (Fin 9))) : Dart (Option (Fin 9)) :=
  (if d.2 then d.1.elim (some 0, true) (![(some 1, true), (none, true), (some 3, true), (some 1, false), (some 5, true), (some 2, false), (some 7, true), (some 3, false), (some 6, false)])
    else d.1.elim (some 7, false) (![(some 4, true), (some 2, true), (some 0, false), (some 6, true), (none, false), (some 8, true), (some 5, false), (some 8, false), (some 4, false)]))

def rotationBack (d : Dart (Option (Fin 9))) : Dart (Option (Fin 9)) :=
  (if d.2 then d.1.elim (some 1, true) (![(none, true), (some 0, true), (some 1, false), (some 2, true), (some 0, false), (some 4, true), (some 3, false), (some 6, true), (some 5, false)])
    else d.1.elim (some 4, false) (![(some 2, false), (some 3, true), (some 5, true), (some 7, true), (some 8, false), (some 6, false), (some 8, true), (none, false), (some 7, false)]))

theorem rotation_left_inv : Function.LeftInverse rotationBack rotationStep := by
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem rotation_right_inv : Function.RightInverse rotationBack rotationStep := by
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

def rotationMap : RotationMap (Option (Fin 9)) :=
  ⟨⟨rotationStep, rotationBack, rotation_left_inv, rotation_right_inv⟩⟩

def vertexRep : Fin 6 → Dart (Option (Fin 9)) := ![(some 0, true), (some 1, false), (some 0, false), (some 3, false), (some 5, false), (some 4, false)]

def vertexDist (d : Dart (Option (Fin 9))) : ℕ :=
  (if d.2 then d.1.elim 2 (![0, 1, 1, 2, 1, 2, 1, 2, 1])
    else d.1.elim 1 (![0, 0, 3, 0, 0, 0, 2, 2, 3]))

def faceRep : Fin 6 → Dart (Option (Fin 9)) := ![(some 0, true), (some 4, false), (some 0, false), (some 2, false), (some 6, false), (some 1, false)]

def faceDist (d : Dart (Option (Fin 9))) : ℕ :=
  (if d.2 then d.1.elim 1 (![0, 1, 2, 1, 1, 1, 2, 1, 2])
    else d.1.elim 2 (![0, 0, 0, 3, 0, 3, 0, 2, 2]))

theorem vertex_invariant (d : Dart (Option (Fin 9))) :
    hCompleted.dartOrigin (rotationMap.rotation d) = hCompleted.dartOrigin d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem face_invariant (d : Dart (Option (Fin 9))) :
    vCompleted.dartOrigin (rotationMap.facePerm d) = vCompleted.dartOrigin d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem vertex_rep (v : Fin 6) : hCompleted.dartOrigin (vertexRep v) = v := by
  fin_cases v <;> rfl

theorem face_rep (v : Fin 6) : vCompleted.dartOrigin (faceRep v) = v := by
  fin_cases v <;> rfl

theorem vertex_forward (d : Dart (Option (Fin 9))) :
    PermutationOrbits.forward rotationMap.rotation (vertexDist d) (vertexRep (hCompleted.dartOrigin d)) = d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem face_forward (d : Dart (Option (Fin 9))) :
    PermutationOrbits.forward rotationMap.facePerm (faceDist d) (faceRep (vCompleted.dartOrigin d)) = d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem hRealizes : rotationMap.Realizes hCompleted :=
  PermutationOrbits.labels_of_forward rotationMap.rotation hCompleted.dartOrigin vertexRep vertexDist
    vertex_invariant vertex_rep vertex_forward

theorem vRealizes : rotationMap.dual.Realizes vCompleted :=
  PermutationOrbits.labels_of_forward rotationMap.facePerm vCompleted.dartOrigin faceRep faceDist
    face_invariant face_rep face_forward

theorem vertex_card : Nat.card rotationMap.Vertex = 6 := by
  rw [rotationMap.realizes_card hRealizes]
  simp

theorem face_card : Nat.card rotationMap.Face = 6 := by
  change Nat.card rotationMap.dual.Vertex = 6
  rw [rotationMap.dual.realizes_card vRealizes]
  simp

theorem euler : rotationMap.eulerCharacteristic = 2 := by
  rw [rotationMap.euler_of_realizes hRealizes vRealizes]
  norm_num [Nat.card_eq_fintype_card]

/-- Values at unused pairs are arbitrary; the left inverse is used only on actual darts. -/
def dartFromLabels (p : Fin 6 × Fin 6) : Dart (Option (Fin 9)) :=
  (![![(some 0, true), (some 0, false), (some 1, true), (some 0, false), (some 0, false), (none, true)], ![(some 0, false), (some 0, false), (some 2, true), (some 3, true), (some 0, false), (some 1, false)], ![(some 4, true), (some 5, true), (some 0, false), (some 2, false), (some 0, false), (some 0, false)], ![(some 0, false), (some 0, false), (some 0, false), (some 6, true), (some 7, true), (some 3, false)], ![(some 0, false), (some 8, true), (some 0, false), (some 5, false), (some 6, false), (some 0, false)], ![(none, false), (some 4, false), (some 0, false), (some 0, false), (some 8, false), (some 7, false)]] p.1) p.2

theorem dartFromLabels_left_inv : Function.LeftInverse dartFromLabels
    (RotationMap.pairedOrigin hCompleted vCompleted) := by
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem pairedOrigin_injective : Function.Injective (RotationMap.pairedOrigin hCompleted vCompleted) :=
  dartFromLabels_left_inv.injective

theorem rotation_unique (M : RotationMap (Option (Fin 9)))
    (hM : M.Realizes hCompleted) (vM : M.dual.Realizes vCompleted) : M = rotationMap :=
  M.map_eq_of_pair_injective hCompleted vCompleted rotationMap hM vM hRealizes vRealizes pairedOrigin_injective

theorem mapConnectedEuler : rotationMap.DartConnected ∧ rotationMap.eulerCharacteristic = 2 :=
  (rotationMap.realizes_dual_iff hRealizes vRealizes).mp completedDual

theorem map_top_ne_bottom : rotationMap.polarTop ≠ rotationMap.polarBottom := by
  intro h
  have hh : (5 : Fin 6) = 0 := congrArg (rotationMap.vertexEquiv hRealizes) h
  exact (by decide : (5 : Fin 6) ≠ 0) hh

theorem map_right_ne_left : rotationMap.polarRight ≠ rotationMap.polarLeft := by
  intro h
  have hh : (5 : Fin 6) = 0 := congrArg (rotationMap.dual.vertexEquiv vRealizes) h
  exact (by decide : (5 : Fin 6) ≠ 0) hh

#print axioms Theorie.Pavages.Example32x33.rotationStep
#print axioms Theorie.Pavages.Example32x33.rotationBack
#print axioms Theorie.Pavages.Example32x33.rotation_left_inv
#print axioms Theorie.Pavages.Example32x33.rotation_right_inv
#print axioms Theorie.Pavages.Example32x33.rotationMap
#print axioms Theorie.Pavages.Example32x33.vertexRep
#print axioms Theorie.Pavages.Example32x33.vertexDist
#print axioms Theorie.Pavages.Example32x33.faceRep
#print axioms Theorie.Pavages.Example32x33.faceDist
#print axioms Theorie.Pavages.Example32x33.vertex_invariant
#print axioms Theorie.Pavages.Example32x33.face_invariant
#print axioms Theorie.Pavages.Example32x33.vertex_rep
#print axioms Theorie.Pavages.Example32x33.face_rep
#print axioms Theorie.Pavages.Example32x33.vertex_forward
#print axioms Theorie.Pavages.Example32x33.face_forward
#print axioms Theorie.Pavages.Example32x33.hRealizes
#print axioms Theorie.Pavages.Example32x33.vRealizes
#print axioms Theorie.Pavages.Example32x33.vertex_card
#print axioms Theorie.Pavages.Example32x33.face_card
#print axioms Theorie.Pavages.Example32x33.euler
#print axioms Theorie.Pavages.Example32x33.dartFromLabels
#print axioms Theorie.Pavages.Example32x33.dartFromLabels_left_inv
#print axioms Theorie.Pavages.Example32x33.pairedOrigin_injective
#print axioms Theorie.Pavages.Example32x33.rotation_unique
#print axioms Theorie.Pavages.Example32x33.mapConnectedEuler
#print axioms Theorie.Pavages.Example32x33.map_top_ne_bottom
#print axioms Theorie.Pavages.Example32x33.map_right_ne_left

end Theorie.Pavages.Example32x33
