import Certification.RotationPairCertificates
import Mathlib.Tactic.FinCases

/-! # Three parallel indexed edges with two different cyclic orders
One map has three faces; the other has one. No topological embedding asserted. -/

namespace Theorie.Reseaux.ParallelMapExamples

def parallelThree : Network (Fin 2) (Option (Fin 2)) := ⟨fun _ => 0, fun _ => 1⟩

def planeDualNetwork : Network (Fin 3) (Option (Fin 2)) :=
  ⟨fun e => e.elim 2 ![0, 1], fun e => e.elim 0 ![1, 2]⟩
def planeRotationStep (d : Dart (Option (Fin 2))) : Dart (Option (Fin 2)) :=
  (if d.2 then d.1.elim (some 1, true) (![(none, true), (some 0, true)])
    else d.1.elim (some 0, false) (![(some 1, false), (none, false)]))

def planeRotationBack (d : Dart (Option (Fin 2))) : Dart (Option (Fin 2)) :=
  (if d.2 then d.1.elim (some 0, true) (![(some 1, true), (none, true)])
    else d.1.elim (some 1, false) (![(none, false), (some 0, false)]))

theorem planeRotation_left_inv : Function.LeftInverse planeRotationBack planeRotationStep := by
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem planeRotation_right_inv : Function.RightInverse planeRotationBack planeRotationStep := by
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

def planeRotationMap : RotationMap (Option (Fin 2)) :=
  ⟨⟨planeRotationStep, planeRotationBack, planeRotation_left_inv, planeRotation_right_inv⟩⟩

def planeVertexRep : Fin 2 → Dart (Option (Fin 2)) := ![(some 0, false), (some 0, true)]

def planeVertexDist (d : Dart (Option (Fin 2))) : ℕ :=
  (if d.2 then d.1.elim 1 (![0, 2])
    else d.1.elim 2 (![0, 1]))

def planeFaceRep : Fin 3 → Dart (Option (Fin 2)) := ![(some 0, false), (some 0, true), (some 1, true)]

def planeFaceDist (d : Dart (Option (Fin 2))) : ℕ :=
  (if d.2 then d.1.elim 1 (![0, 0])
    else d.1.elim 1 (![0, 1]))

theorem planeVertex_invariant (d : Dart (Option (Fin 2))) :
    parallelThree.dartOrigin (planeRotationMap.rotation d) = parallelThree.dartOrigin d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem planeFace_invariant (d : Dart (Option (Fin 2))) :
    planeDualNetwork.dartOrigin (planeRotationMap.facePerm d) = planeDualNetwork.dartOrigin d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem planeVertex_rep (v : Fin 2) : parallelThree.dartOrigin (planeVertexRep v) = v := by
  fin_cases v <;> rfl

theorem planeFace_rep (v : Fin 3) : planeDualNetwork.dartOrigin (planeFaceRep v) = v := by
  fin_cases v <;> rfl

theorem planeVertex_forward (d : Dart (Option (Fin 2))) :
    PermutationOrbits.forward planeRotationMap.rotation (planeVertexDist d) (planeVertexRep (parallelThree.dartOrigin d)) = d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem planeFace_forward (d : Dart (Option (Fin 2))) :
    PermutationOrbits.forward planeRotationMap.facePerm (planeFaceDist d) (planeFaceRep (planeDualNetwork.dartOrigin d)) = d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem planeHRealizes : planeRotationMap.Realizes parallelThree :=
  PermutationOrbits.labels_of_forward planeRotationMap.rotation parallelThree.dartOrigin planeVertexRep planeVertexDist
    planeVertex_invariant planeVertex_rep planeVertex_forward

theorem planeVRealizes : planeRotationMap.dual.Realizes planeDualNetwork :=
  PermutationOrbits.labels_of_forward planeRotationMap.facePerm planeDualNetwork.dartOrigin planeFaceRep planeFaceDist
    planeFace_invariant planeFace_rep planeFace_forward

theorem planeVertex_card : Nat.card planeRotationMap.Vertex = 2 := by
  rw [planeRotationMap.realizes_card planeHRealizes]
  simp

theorem planeFace_card : Nat.card planeRotationMap.Face = 3 := by
  change Nat.card planeRotationMap.dual.Vertex = 3
  rw [planeRotationMap.dual.realizes_card planeVRealizes]
  simp

theorem planeEuler : planeRotationMap.eulerCharacteristic = 2 := by
  rw [planeRotationMap.euler_of_realizes planeHRealizes planeVRealizes]
  norm_num [Nat.card_eq_fintype_card]

def oneFaceDualNetwork : Network (Fin 1) (Option (Fin 2)) :=
  ⟨fun e => e.elim 0 ![0, 0], fun e => e.elim 0 ![0, 0]⟩
def oneFaceRotationStep (d : Dart (Option (Fin 2))) : Dart (Option (Fin 2)) :=
  (if d.2 then d.1.elim (some 0, true) (![(some 1, true), (none, true)])
    else d.1.elim (some 0, false) (![(some 1, false), (none, false)]))

def oneFaceRotationBack (d : Dart (Option (Fin 2))) : Dart (Option (Fin 2)) :=
  (if d.2 then d.1.elim (some 1, true) (![(none, true), (some 0, true)])
    else d.1.elim (some 1, false) (![(none, false), (some 0, false)]))

theorem oneFaceRotation_left_inv : Function.LeftInverse oneFaceRotationBack oneFaceRotationStep := by
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem oneFaceRotation_right_inv : Function.RightInverse oneFaceRotationBack oneFaceRotationStep := by
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

def oneFaceRotationMap : RotationMap (Option (Fin 2)) :=
  ⟨⟨oneFaceRotationStep, oneFaceRotationBack, oneFaceRotation_left_inv, oneFaceRotation_right_inv⟩⟩

def oneFaceVertexRep : Fin 2 → Dart (Option (Fin 2)) := ![(some 0, false), (some 0, true)]

def oneFaceVertexDist (d : Dart (Option (Fin 2))) : ℕ :=
  (if d.2 then d.1.elim 2 (![0, 1])
    else d.1.elim 2 (![0, 1]))

def oneFaceFaceRep : Fin 1 → Dart (Option (Fin 2)) := ![(some 0, false)]

def oneFaceFaceDist (d : Dart (Option (Fin 2))) : ℕ :=
  (if d.2 then d.1.elim 5 (![3, 1])
    else d.1.elim 2 (![0, 4]))

theorem oneFaceVertex_invariant (d : Dart (Option (Fin 2))) :
    parallelThree.dartOrigin (oneFaceRotationMap.rotation d) = parallelThree.dartOrigin d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem oneFaceFace_invariant (d : Dart (Option (Fin 2))) :
    oneFaceDualNetwork.dartOrigin (oneFaceRotationMap.facePerm d) = oneFaceDualNetwork.dartOrigin d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem oneFaceVertex_rep (v : Fin 2) : parallelThree.dartOrigin (oneFaceVertexRep v) = v := by
  fin_cases v <;> rfl

theorem oneFaceFace_rep (v : Fin 1) : oneFaceDualNetwork.dartOrigin (oneFaceFaceRep v) = v := by
  fin_cases v
  rfl

theorem oneFaceVertex_forward (d : Dart (Option (Fin 2))) :
    PermutationOrbits.forward oneFaceRotationMap.rotation (oneFaceVertexDist d) (oneFaceVertexRep (parallelThree.dartOrigin d)) = d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem oneFaceFace_forward (d : Dart (Option (Fin 2))) :
    PermutationOrbits.forward oneFaceRotationMap.facePerm (oneFaceFaceDist d) (oneFaceFaceRep (oneFaceDualNetwork.dartOrigin d)) = d := by
  revert d
  rintro ⟨e, b⟩
  cases e with
  | none => cases b <;> rfl
  | some e => fin_cases e <;> cases b <;> rfl

theorem oneFaceHRealizes : oneFaceRotationMap.Realizes parallelThree :=
  PermutationOrbits.labels_of_forward oneFaceRotationMap.rotation parallelThree.dartOrigin oneFaceVertexRep oneFaceVertexDist
    oneFaceVertex_invariant oneFaceVertex_rep oneFaceVertex_forward

theorem oneFaceVRealizes : oneFaceRotationMap.dual.Realizes oneFaceDualNetwork :=
  PermutationOrbits.labels_of_forward oneFaceRotationMap.facePerm oneFaceDualNetwork.dartOrigin oneFaceFaceRep oneFaceFaceDist
    oneFaceFace_invariant oneFaceFace_rep oneFaceFace_forward

theorem oneFaceVertex_card : Nat.card oneFaceRotationMap.Vertex = 2 := by
  rw [oneFaceRotationMap.realizes_card oneFaceHRealizes]
  simp

theorem oneFaceFace_card : Nat.card oneFaceRotationMap.Face = 1 := by
  change Nat.card oneFaceRotationMap.dual.Vertex = 1
  rw [oneFaceRotationMap.dual.realizes_card oneFaceVRealizes]
  simp

theorem oneFaceEuler : oneFaceRotationMap.eulerCharacteristic = 0 := by
  rw [oneFaceRotationMap.euler_of_realizes oneFaceHRealizes oneFaceVRealizes]
  norm_num [Nat.card_eq_fintype_card]

theorem plane_ne_oneFace : planeRotationMap ≠ oneFaceRotationMap := by
  intro h
  have he := congrArg RotationMap.eulerCharacteristic h
  rw [planeEuler, oneFaceEuler] at he
  norm_num at he

theorem oneFace_not_dual : ¬ parallelThree.IsIncidenceDual oneFaceDualNetwork := by
  intro h
  have he := ((oneFaceRotationMap.realizes_dual_iff oneFaceHRealizes oneFaceVRealizes).mp h).2
  rw [oneFaceEuler] at he
  norm_num at he

theorem parallelThree_connected : parallelThree.connectivityGraph.Connected := by
  refine { nonempty := ⟨0⟩, preconnected := ?_ }
  intro x y
  apply (parallelThree.connectivityGraph_reachable x y).mpr
  fin_cases x <;> fin_cases y
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inl ⟨none, rfl, rfl⟩)
  · exact Relation.ReflTransGen.single (Or.inr ⟨none, rfl, rfl⟩)
  · exact Relation.ReflTransGen.refl

theorem plane_connected : planeRotationMap.DartConnected :=
  (planeRotationMap.connected_iff_networkGraph planeHRealizes).mpr parallelThree_connected

theorem oneFace_connected : oneFaceRotationMap.DartConnected :=
  (oneFaceRotationMap.connected_iff_networkGraph oneFaceHRealizes).mpr parallelThree_connected

theorem plane_dual : parallelThree.IsIncidenceDual planeDualNetwork :=
  (planeRotationMap.realizes_dual_iff planeHRealizes planeVRealizes).mpr
    ⟨plane_connected, planeEuler⟩

#print axioms Theorie.Reseaux.ParallelMapExamples.parallelThree
#print axioms Theorie.Reseaux.ParallelMapExamples.planeDualNetwork
#print axioms Theorie.Reseaux.ParallelMapExamples.planeRotationStep
#print axioms Theorie.Reseaux.ParallelMapExamples.planeRotationBack
#print axioms Theorie.Reseaux.ParallelMapExamples.planeRotation_left_inv
#print axioms Theorie.Reseaux.ParallelMapExamples.planeRotation_right_inv
#print axioms Theorie.Reseaux.ParallelMapExamples.planeRotationMap
#print axioms Theorie.Reseaux.ParallelMapExamples.planeVertexRep
#print axioms Theorie.Reseaux.ParallelMapExamples.planeVertexDist
#print axioms Theorie.Reseaux.ParallelMapExamples.planeFaceRep
#print axioms Theorie.Reseaux.ParallelMapExamples.planeFaceDist
#print axioms Theorie.Reseaux.ParallelMapExamples.planeVertex_invariant
#print axioms Theorie.Reseaux.ParallelMapExamples.planeFace_invariant
#print axioms Theorie.Reseaux.ParallelMapExamples.planeVertex_rep
#print axioms Theorie.Reseaux.ParallelMapExamples.planeFace_rep
#print axioms Theorie.Reseaux.ParallelMapExamples.planeVertex_forward
#print axioms Theorie.Reseaux.ParallelMapExamples.planeFace_forward
#print axioms Theorie.Reseaux.ParallelMapExamples.planeHRealizes
#print axioms Theorie.Reseaux.ParallelMapExamples.planeVRealizes
#print axioms Theorie.Reseaux.ParallelMapExamples.planeVertex_card
#print axioms Theorie.Reseaux.ParallelMapExamples.planeFace_card
#print axioms Theorie.Reseaux.ParallelMapExamples.planeEuler
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceDualNetwork
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceRotationStep
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceRotationBack
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceRotation_left_inv
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceRotation_right_inv
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceRotationMap
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceVertexRep
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceVertexDist
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceFaceRep
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceFaceDist
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceVertex_invariant
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceFace_invariant
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceVertex_rep
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceFace_rep
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceVertex_forward
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceFace_forward
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceHRealizes
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceVRealizes
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceVertex_card
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceFace_card
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFaceEuler
#print axioms Theorie.Reseaux.ParallelMapExamples.plane_ne_oneFace
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFace_not_dual
#print axioms Theorie.Reseaux.ParallelMapExamples.parallelThree_connected
#print axioms Theorie.Reseaux.ParallelMapExamples.plane_connected
#print axioms Theorie.Reseaux.ParallelMapExamples.oneFace_connected
#print axioms Theorie.Reseaux.ParallelMapExamples.plane_dual

end Theorie.Reseaux.ParallelMapExamples
