import Cartes.MapGenusRestriction

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section EdgeDeletion

variable {E : Type u} [Finite E] (M : RotationMap E)

abbrev DeletedEdge (e : E) := RestrictedEdge (fun f : E => f ≠ e)

noncomputable def deleteEdge (e : E) : RotationMap (DeletedEdge e) :=
  restrictedMap M (fun f => f ≠ e)

theorem deleteEdge_card_edges (e : E) :
    Nat.card (DeletedEdge e) + 1 = Nat.card E :=
  natCard_remove_one e

noncomputable def deleteEdgeVertexInclusion (e : E) :
    (deleteEdge M e).Vertex → M.Vertex :=
  restrictedVertexInclusion M (fun f => f ≠ e)

theorem deleteEdgeVertexInclusion_injective (e : E) :
    Function.Injective (deleteEdgeVertexInclusion M e) :=
  restrictedVertexInclusion_injective M (fun f => f ≠ e)

def DeletionPreservesVertices (e : E) : Prop :=
  ∀ v : M.Vertex, ∃ d : Dart E, d.1 ≠ e ∧ M.vertexOf d = v

theorem deleteEdgeVertexInclusion_surjective (e : E)
    (h : DeletionPreservesVertices M e) :
    Function.Surjective (deleteEdgeVertexInclusion M e) := by
  exact (restrictedVertexInclusion_surjective_iff M (fun f => f ≠ e)).mpr h

noncomputable def deleteEdgeVertexEquiv (e : E)
    (h : DeletionPreservesVertices M e) :
    (deleteEdge M e).Vertex ≃ M.Vertex :=
  Equiv.ofBijective (deleteEdgeVertexInclusion M e)
    ⟨deleteEdgeVertexInclusion_injective M e, deleteEdgeVertexInclusion_surjective M e h⟩

theorem deleteEdge_card_vertices (e : E)
    (h : DeletionPreservesVertices M e) :
    Nat.card (deleteEdge M e).Vertex = Nat.card M.Vertex :=
  Nat.card_congr (deleteEdgeVertexEquiv M e h)

theorem deleteEdge_planar (e : E) (hp : CombinatoriallyPlanar M) :
    CombinatoriallyPlanar (deleteEdge M e) := by
  have h := combinatorialGenus_restricted_le M (fun f => f ≠ e)
  change combinatorialGenus M = 0 at hp
  change combinatorialGenus (restrictedMap M (fun f => f ≠ e)) = 0
  omega

end EdgeDeletion

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section DeletionFacePermutation

variable {E : Type u} [DecidableEq E]

def deletionReverse (e : E) : Equiv.Perm (Dart E) :=
  swapSuccessors Dart.reverse (e, false) (e, true)

@[simp] theorem deletionReverse_false (e : E) :
    deletionReverse e (e, false) = (e, false) := by
  simp [deletionReverse]

@[simp] theorem deletionReverse_true (e : E) :
    deletionReverse e (e, true) = (e, true) := by
  simp [deletionReverse]

theorem deletionReverse_other (e : E) (d : Dart E) (hd : d.1 ≠ e) :
    deletionReverse e d = Dart.reverse d := by
  apply swapSuccessors_other
  · intro h
    exact hd (congrArg Prod.fst h)
  · intro h
    exact hd (congrArg Prod.fst h)

theorem deletionReverse_apply_of_removed (e : E) (d : Dart E)
    (hd : d.1 = e) : deletionReverse e d = d := by
  rcases d with ⟨f, b⟩
  change f = e at hd
  subst f
  cases b <;> simp

def deletionFaceAux (M : RotationMap E) (e : E) : Equiv.Perm (Dart E) :=
  swapSuccessors M.facePerm (e, false) (e, true)

theorem deletionFaceAux_eq (M : RotationMap E) (e : E) :
    deletionFaceAux M e = (deletionReverse e).trans M.rotation := by
  apply Equiv.ext
  intro d
  by_cases hd : d.1 = e
  · rcases d with ⟨f, b⟩
    change f = e at hd
    subst f
    cases b <;> simp [deletionFaceAux]
  · have h₁ : d ≠ (e, false) := fun h => hd (congrArg Prod.fst h)
    have h₂ : d ≠ (e, true) := fun h => hd (congrArg Prod.fst h)
    rw [deletionFaceAux, swapSuccessors_other _ _ _ _ h₁ h₂,
      Equiv.trans_apply, deletionReverse_other e d hd, RotationMap.facePerm_apply]

theorem deletionFaceAux_removed (M : RotationMap E) (e : E)
    (d : Dart E) (hd : d.1 = e) :
    deletionFaceAux M e d = M.rotation d := by
  rw [deletionFaceAux_eq, Equiv.trans_apply, deletionReverse_apply_of_removed e d hd]

theorem deletionFaceAux_retained (M : RotationMap E) (e : E)
    (d : Dart E) (hd : d.1 ≠ e) :
    deletionFaceAux M e d = M.facePerm d := by
  rw [deletionFaceAux_eq, Equiv.trans_apply, deletionReverse_other e d hd,
    RotationMap.facePerm_apply]

end DeletionFacePermutation

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section DeletionFaceReturn

variable {E : Type u} [Finite E] [DecidableEq E]

def deletionRetained (e : E) (d : Dart E) : Prop := d.1 ≠ e

def deletionRetainedReverse (e : E) (d : Subtype (deletionRetained e)) :
    Subtype (deletionRetained e) :=
  ⟨Dart.reverse d.val, by
    change (Dart.reverse d.val).1 ≠ e
    rw [Dart.reverse_fst]
    exact d.property⟩

theorem deletionFaceAux_pow_eq (M : RotationMap E) (e : E)
    (d : Subtype (deletionRetained e)) (n : ℕ)
    (hn : n < firstReturnTime M.rotation (deletionRetained e) (deletionRetainedReverse e d)) :
    (deletionFaceAux M e ^ (n + 1)) d.val =
      (M.rotation ^ (n + 1)) (deletionRetainedReverse e d).val := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_one]
    rw [deletionFaceAux_retained M e d.val d.property, RotationMap.facePerm_apply]
    rfl
  | succ n ih =>
    have hlt : n < firstReturnTime M.rotation (deletionRetained e) (deletionRetainedReverse e d) := by omega
    have he := ih hlt
    have hnr : ¬ deletionRetained e ((M.rotation ^ (n + 1)) (deletionRetainedReverse e d).val) := by
      exact firstReturnTime_noIntermediate M.rotation (deletionRetained e)
        (deletionRetainedReverse e d) (n + 1) (by omega) (by omega)
    have hr : ((M.rotation ^ (n + 1)) (deletionRetainedReverse e d).val).1 = e := by
      by_contra h
      exact hnr h
    rw [pow_succ', Equiv.Perm.mul_apply, he,
      deletionFaceAux_removed M e _ hr]
    simp only [pow_succ', Equiv.Perm.mul_apply]

end DeletionFaceReturn

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section DeletionFaceInduced

variable {E : Type u} [Finite E] [DecidableEq E]

theorem deletionFaceAux_pow_eq_of_pos (M : RotationMap E) (e : E)
    (d : Subtype (deletionRetained e)) (n : ℕ) (hn : 0 < n)
    (hle : n ≤ firstReturnTime M.rotation (deletionRetained e) (deletionRetainedReverse e d)) :
    (deletionFaceAux M e ^ n) d.val =
      (M.rotation ^ n) (deletionRetainedReverse e d).val := by
  cases n with
  | zero => omega
  | succ k => exact deletionFaceAux_pow_eq M e d k (by omega)

theorem deletionFaceAux_firstReturnTime (M : RotationMap E) (e : E)
    (d : Subtype (deletionRetained e)) :
    firstReturnTime (deletionFaceAux M e) (deletionRetained e) d =
      firstReturnTime M.rotation (deletionRetained e) (deletionRetainedReverse e d) := by
  apply firstReturnTime_eq_of_path_eq
  intro n hn hle
  exact deletionFaceAux_pow_eq_of_pos M e d n hn hle

theorem deletionFaceAux_firstReturn (M : RotationMap E) (e : E)
    (d : Subtype (deletionRetained e)) :
    firstReturn (deletionFaceAux M e) (deletionRetained e) d =
      firstReturn M.rotation (deletionRetained e) (deletionRetainedReverse e d) := by
  apply firstReturn_eq_of_path_eq
  intro n hn hle
  exact deletionFaceAux_pow_eq_of_pos M e d n hn hle

theorem deletionFaceAux_inducedPerm_apply (M : RotationMap E) (e : E)
    (d : Subtype (deletionRetained e)) :
    inducedPerm (deletionFaceAux M e) (deletionRetained e) d =
      inducedPerm M.rotation (deletionRetained e) (deletionRetainedReverse e d) := by
  simp only [inducedPerm_apply]
  exact deletionFaceAux_firstReturn M e d

end DeletionFaceInduced

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section DeletionFaceTransport

variable {E : Type u} [Finite E] [DecidableEq E]

omit [Finite E] [DecidableEq E] in theorem deletionRetainedReverse_equiv (e : E) (d : Dart (DeletedEdge e)) :
    deletionRetainedReverse e (restrictedDartEquiv (fun f => f ≠ e) d) =
      restrictedDartEquiv (fun f => f ≠ e) (Dart.reverse d) := by
  apply Subtype.ext
  change Dart.reverse (restrictedDartInclusion (fun f => f ≠ e) d) =
    restrictedDartInclusion (fun f => f ≠ e) (Dart.reverse d)
  exact (restrictedDartInclusion_reverse (fun f => f ≠ e) d).symm

theorem deleteEdge_facePerm_transport_apply (M : RotationMap E) (e : E)
    (d : Dart (DeletedEdge e)) :
    restrictedDartEquiv (fun f => f ≠ e) ((deleteEdge M e).facePerm d) =
      inducedPerm (deletionFaceAux M e) (deletionRetained e)
        (restrictedDartEquiv (fun f => f ≠ e) d) := by
  have h₁ := restrictedMap_rotation_transport M (fun f => f ≠ e) (Dart.reverse d)
  have h₂ := deletionFaceAux_inducedPerm_apply M e (restrictedDartEquiv (fun f => f ≠ e) d)
  have h₃ := congrArg (fun z : Subtype (deletionRetained e) => inducedPerm M.rotation (deletionRetained e) z) (deletionRetainedReverse_equiv e d)
  exact h₁.trans (h₃.symm.trans h₂.symm)

theorem deleteEdge_facePerm_transport (M : RotationMap E) (e : E) :
    (restrictedDartEquiv (fun f => f ≠ e)).permCongr (deleteEdge M e).facePerm =
      inducedPerm (deletionFaceAux M e) (deletionRetained e) := by
  apply Equiv.ext
  intro d
  obtain ⟨a, rfl⟩ := (restrictedDartEquiv (fun f => f ≠ e)).surjective d
  change restrictedDartEquiv (fun f => f ≠ e) ((deleteEdge M e).facePerm ((restrictedDartEquiv (fun f => f ≠ e)).symm (restrictedDartEquiv (fun f => f ≠ e) a))) = _
  rw [Equiv.symm_apply_apply]
  exact deleteEdge_facePerm_transport_apply M e a

noncomputable def deleteEdgeFaceEquiv (M : RotationMap E) (e : E) :
    (deleteEdge M e).Face ≃ RetainedOrbit (deletionFaceAux M e) (deletionRetained e) := by
  let i := transportClasses (restrictedDartEquiv (fun f => f ≠ e)) (deleteEdge M e).facePerm
  have he := deleteEdge_facePerm_transport M e
  exact i.trans ((Equiv.cast (congrArg PermutationOrbits.Classes he)).trans
    (inducedOrbitEquiv (deletionFaceAux M e) (deletionRetained e)))

theorem deleteEdge_card_faces_retained (M : RotationMap E) (e : E) :
    Nat.card (deleteEdge M e).Face =
      Nat.card (RetainedOrbit (deletionFaceAux M e) (deletionRetained e)) :=
  Nat.card_congr (deleteEdgeFaceEquiv M e)

end DeletionFaceTransport

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section DeletionOrbitRetention

variable {E : Type u} [Finite E] [DecidableEq E]

theorem deletionFaceAux_exists_retained (M : RotationMap E) (e : E)
    (h : DeletionPreservesVertices M e) (d : Dart E) :
    ∃ z : Dart E, deletionRetained e z ∧ (deletionFaceAux M e).SameCycle d z := by
  by_contra hn
  have hall : ∀ z : Dart E, (deletionFaceAux M e).SameCycle d z → z.1 = e := by
    intro z hz
    by_contra he
    exact hn ⟨z, he, hz⟩
  have hp : ∀ n : ℕ, (M.rotation ^ n) d = (deletionFaceAux M e ^ n) d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hc : (deletionFaceAux M e).SameCycle d ((deletionFaceAux M e ^ n) d) :=
        ⟨(n : ℤ), by simp⟩
      have hr := hall _ hc
      simp only [pow_succ', Equiv.Perm.mul_apply]
      rw [ih, deletionFaceAux_removed M e _ hr]
  obtain ⟨z, hz, hv⟩ := h (M.vertexOf d)
  have hc : M.rotation.SameCycle d z := (M.vertexOf_eq_iff d z).mp hv.symm
  obtain ⟨n, he⟩ := hc.exists_nat_pow_eq
  have haux : (deletionFaceAux M e).SameCycle d z := by
    refine ⟨(n : ℤ), ?_⟩
    simpa using (hp n).symm.trans he
  exact hz (hall z haux)

noncomputable def deletionRetainedOrbitEquiv (M : RotationMap E) (e : E)
    (h : DeletionPreservesVertices M e) :
    RetainedOrbit (deletionFaceAux M e) (deletionRetained e) ≃
      PermutationOrbits.Classes (deletionFaceAux M e) :=
  retainedOrbitEquivOfAll (deletionFaceAux M e) (deletionRetained e)
    (deletionFaceAux_exists_retained M e h)

theorem deleteEdge_card_faces_aux (M : RotationMap E) (e : E)
    (h : DeletionPreservesVertices M e) :
    Nat.card (deleteEdge M e).Face = orbitCount (deletionFaceAux M e) := by
  rw [deleteEdge_card_faces_retained]
  exact Nat.card_congr (deletionRetainedOrbitEquiv M e h)

end DeletionOrbitRetention

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section DeletionEuler

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

theorem deleteEdge_faces_of_distinct_faces
    (hv : DeletionPreservesVertices M e)
    (hf : M.faceOf (e, false) ≠ M.faceOf (e, true)) :
    Nat.card (deleteEdge M e).Face + 1 = Nat.card M.Face := by
  rw [deleteEdge_card_faces_aux M e hv]
  have hn : ¬ M.facePerm.SameCycle (e, false) (e, true) := by
    intro hc
    exact hf ((M.faceOf_eq_iff _ _).mpr hc)
  exact orbitCount_swap_merge M.facePerm (e, false) (e, true) hn

theorem deleteEdge_faces_of_same_face
    (hv : DeletionPreservesVertices M e)
    (hf : M.faceOf (e, false) = M.faceOf (e, true)) :
    Nat.card (deleteEdge M e).Face = Nat.card M.Face + 1 := by
  rw [deleteEdge_card_faces_aux M e hv]
  have hn : (e, false) ≠ (e, true) := by
    intro he
    have hc := congrArg Prod.snd he
    cases hc
  exact orbitCount_swap_split M.facePerm (e, false) (e, true) hn
    ((M.faceOf_eq_iff _ _).mp hf)

theorem deleteEdge_euler_of_distinct_faces
    (hv : DeletionPreservesVertices M e)
    (hf : M.faceOf (e, false) ≠ M.faceOf (e, true)) :
    (deleteEdge M e).eulerCharacteristic = M.eulerCharacteristic := by
  have he := deleteEdge_card_edges e
  have hc := deleteEdge_card_vertices M e hv
  have hd := deleteEdge_faces_of_distinct_faces M e hv hf
  unfold RotationMap.eulerCharacteristic
  change (Nat.card (deleteEdge M e).Vertex : ℤ) - Nat.card (DeletedEdge e) +
    Nat.card (deleteEdge M e).Face = (Nat.card M.Vertex : ℤ) - Nat.card E + Nat.card M.Face
  omega

theorem deleteEdge_euler_of_same_face
    (hv : DeletionPreservesVertices M e)
    (hf : M.faceOf (e, false) = M.faceOf (e, true)) :
    (deleteEdge M e).eulerCharacteristic = M.eulerCharacteristic + 2 := by
  have he := deleteEdge_card_edges e
  have hc := deleteEdge_card_vertices M e hv
  have hd := deleteEdge_faces_of_same_face M e hv hf
  unfold RotationMap.eulerCharacteristic
  change (Nat.card (deleteEdge M e).Vertex : ℤ) - Nat.card (DeletedEdge e) +
    Nat.card (deleteEdge M e).Face = (Nat.card M.Vertex : ℤ) - Nat.card E + Nat.card M.Face + 2
  omega

end DeletionEuler

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section DeletionDualSwitch

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

def deletionDualSwitch : RotationMap E :=
  vertexSwitch M.dual (e, false) (e, true)

omit [Finite E] in theorem deletionDualSwitch_rotation :
    (deletionDualSwitch M e).rotation = deletionFaceAux M e := rfl

omit [Finite E] in theorem deletionDualSwitch_facePerm :
    (deletionDualSwitch M e).facePerm =
      swapSuccessors M.rotation (e, true) (e, false) := by
  unfold deletionDualSwitch
  rw [vertexSwitch_facePerm, RotationMap.dual_facePerm]
  rfl

theorem deletionDualSwitch_componentCount :
    componentCount (deletionDualSwitch M e) = componentCount M := by
  have h₁ : M.dual.Walk (e, false) (e, true) := by
    simpa using M.dual.walk_reverse (e, false)
  have h₂ : (deletionDualSwitch M e).Walk (e, false) (e, true) := by
    simpa using (deletionDualSwitch M e).walk_reverse (e, false)
  have hc := vertexSwitch_component_unchanged M.dual (e, false) (e, true) h₁ h₂
  rw [componentCount_dual] at hc
  exact hc

end DeletionDualSwitch

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits
universe u

section DeletionWalk

variable {E : Type u} [DecidableEq E]
variable (M : RotationMap E) (e : E)

def DeletionMove (a b : Dart E) : Prop :=
  b = M.rotation a ∨ b = deletionReverse e a

def DeletionWalk : Dart E → Dart E → Prop :=
  Relation.ReflTransGen (DeletionMove M e)

theorem deletionWalk_rotation (d : Dart E) :
    DeletionWalk M e d (M.rotation d) :=
  Relation.ReflTransGen.single (Or.inl rfl)

theorem deletionWalk_reverse_retained (d : Dart E) (hd : d.1 ≠ e) :
    DeletionWalk M e d (Dart.reverse d) := by
  apply Relation.ReflTransGen.single
  exact Or.inr (deletionReverse_other e d hd).symm

theorem deletionWalk_pow (d : Dart E) (n : ℕ) :
    DeletionWalk M e d ((M.rotation ^ n) d) :=
  Theorie.RelationalSurgery.walk_perm_pow M.rotation (deletionWalk_rotation M e) d n

theorem deletionWalk_to_walk {a b : Dart E} (h : DeletionWalk M e a b) :
    M.Walk a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hm ih =>
    rcases hm with hr | hr
    · rw [hr]
      exact ih.trans (M.walk_rotation _)
    · rw [hr]
      by_cases hd : b.1 = e
      · rw [deletionReverse_apply_of_removed e b hd]
        exact ih
      · rw [deletionReverse_other e b hd]
        exact ih.trans (M.walk_reverse _)

end DeletionWalk

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits
universe u

section DeletionWalkTransport

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

theorem deletionWalk_of_sameCycle {a b : Dart E}
    (h : M.rotation.SameCycle a b) : DeletionWalk M e a b :=
  Theorie.RelationalSurgery.walk_of_perm_sameCycle M.rotation (deletionWalk_rotation M e) h

theorem deletionWalk_symm {a b : Dart E}
    (h : DeletionWalk M e a b) : DeletionWalk M e b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hm ih =>
    have hc : DeletionWalk M e c b := by
      rcases hm with hr | hr
      · subst c
        apply deletionWalk_of_sameCycle
        exact ⟨-1, by simp⟩
      · subst c
        by_cases hd : b.1 = e
        · rw [deletionReverse_apply_of_removed e b hd]
          exact Relation.ReflTransGen.refl
        · rw [deletionReverse_other e b hd]
          have hrd : (Dart.reverse b).1 ≠ e := by simpa using hd
          simpa using deletionWalk_reverse_retained M e (Dart.reverse b) hrd
    exact hc.trans ih

theorem deleteEdge_rotation_deletionWalk (d : Dart (DeletedEdge e)) :
    DeletionWalk M e
      (restrictedDartInclusion (fun f => f ≠ e) d)
      (restrictedDartInclusion (fun f => f ≠ e) ((deleteEdge M e).rotation d)) := by
  have h := restrictedMap_rotation_transport M (fun f => f ≠ e) d
  have hv := congrArg Subtype.val h
  change restrictedDartInclusion (fun f => f ≠ e) ((deleteEdge M e).rotation d) =
    (inducedPerm M.rotation (fun d : Dart E => d.1 ≠ e)
      (restrictedDartEquiv (fun f => f ≠ e) d)).val at hv
  have he := inducedPerm_apply_val M.rotation (fun d : Dart E => d.1 ≠ e)
    (restrictedDartEquiv (fun f => f ≠ e) d)
  exact (hv.trans he).symm ▸ (deletionWalk_pow M e
    (restrictedDartInclusion (fun f => f ≠ e) d) _)

theorem deleteEdge_walk_forward {a b : Dart (DeletedEdge e)}
    (h : (deleteEdge M e).Walk a b) :
    DeletionWalk M e
      (restrictedDartInclusion (fun f => f ≠ e) a)
      (restrictedDartInclusion (fun f => f ≠ e) b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hm ih =>
    rcases hm with hr | hr
    · subst c
      exact ih.trans (deleteEdge_rotation_deletionWalk M e b)
    · subst c
      rw [restrictedDartInclusion_reverse]
      exact ih.trans (deletionWalk_reverse_retained M e _
        (restrictedDartInclusion_mem (fun f => f ≠ e) b))

end DeletionWalkTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits
universe u

section DeletionWalkLift

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

theorem deleteEdge_walk_lift (a : Dart (DeletedEdge e)) {b : Dart E}
    (h : DeletionWalk M e (restrictedDartInclusion (fun f => f ≠ e) a) b) :
    ∃ c : Dart (DeletedEdge e), (deleteEdge M e).Walk a c ∧
      M.rotation.SameCycle (restrictedDartInclusion (fun f => f ≠ e) c) b := by
  induction h with
  | refl =>
    exact ⟨a, Relation.ReflTransGen.refl, Equiv.Perm.SameCycle.refl _ _⟩
  | @tail b z hab hm ih =>
    obtain ⟨c, hw, hc⟩ := ih
    rcases hm with hr | hr
    · subst z
      exact ⟨c, hw, hc.trans ⟨1, by simp⟩⟩
    · subst z
      by_cases hd : b.1 = e
      · rw [deletionReverse_apply_of_removed e b hd]
        exact ⟨c, hw, hc⟩
      · rw [deletionReverse_other e b hd]
        let d : Dart (DeletedEdge e) := (restrictedDartEquiv (fun f => f ≠ e)).symm ⟨b, hd⟩
        have hdi : restrictedDartInclusion (fun f => f ≠ e) d = b :=
          congrArg Subtype.val ((restrictedDartEquiv (fun f => f ≠ e)).apply_symm_apply ⟨b, hd⟩)
        have hcd : (deleteEdge M e).rotation.SameCycle c d := by
          apply (restrictedMap_sameCycle_iff M (fun f => f ≠ e) c d).mpr
          rw [hdi]
          exact hc
        have hwd := hw.trans ((deleteEdge M e).walk_of_sameCycle hcd)
        refine ⟨Dart.reverse d, hwd.trans ((deleteEdge M e).walk_reverse d), ?_⟩
        rw [restrictedDartInclusion_reverse, hdi]

theorem deleteEdge_walk_iff (a b : Dart (DeletedEdge e)) :
    (deleteEdge M e).Walk a b ↔ DeletionWalk M e
      (restrictedDartInclusion (fun f => f ≠ e) a)
      (restrictedDartInclusion (fun f => f ≠ e) b) := by
  constructor
  · exact deleteEdge_walk_forward M e
  · intro h
    obtain ⟨c, hw, hc⟩ := deleteEdge_walk_lift M e a h
    have hcb : (deleteEdge M e).rotation.SameCycle c b :=
      (restrictedMap_sameCycle_iff M (fun f => f ≠ e) c b).mpr hc
    exact hw.trans ((deleteEdge M e).walk_of_sameCycle hcb)

end DeletionWalkLift

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits
universe u

section DeletionConnectivity

variable {E : Type u} [DecidableEq E]
variable (M : RotationMap E) (e : E)

def DeletionAugmentedMove (a b : Dart E) : Prop :=
  Theorie.RelationalSurgery.AugmentedMove (DeletionMove M e) (e, false) (e, true) a b

def DeletionAugmentedWalk : Dart E → Dart E → Prop :=
  Theorie.RelationalSurgery.AugmentedWalk (DeletionMove M e) (e, false) (e, true)

theorem walk_to_deletionAugmentedWalk {a b : Dart E}
    (h : M.Walk a b) : DeletionAugmentedWalk M e a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hm ih =>
    apply ih.trans
    apply Relation.ReflTransGen.single
    rcases hm with hr | hr
    · exact Or.inl (Or.inl hr)
    · subst c
      by_cases hd : b.1 = e
      · rcases b with ⟨f, k⟩
        change f = e at hd
        subst f
        cases k
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr (deletionReverse_other e b hd).symm)

theorem deletionAugmentedWalk_to_walk {a b : Dart E}
    (h : DeletionAugmentedWalk M e a b) : M.Walk a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hm ih =>
    apply ih.trans
    rcases hm with hm | hm | hm
    · exact deletionWalk_to_walk M e (Relation.ReflTransGen.single hm)
    · rcases hm with ⟨rfl, rfl⟩
      exact M.walk_reverse (e, false)
    · rcases hm with ⟨rfl, rfl⟩
      exact M.walk_reverse (e, true)

theorem deletionAugmentedWalk_iff (a b : Dart E) :
    DeletionAugmentedWalk M e a b ↔ M.Walk a b :=
  ⟨deletionAugmentedWalk_to_walk M e, walk_to_deletionAugmentedWalk M e⟩

variable [Finite E]

theorem deletionWalk_iff_of_joined
    (hj : DeletionWalk M e (e, false) (e, true)) (a b : Dart E) :
    DeletionWalk M e a b ↔ M.Walk a b :=
  (Theorie.RelationalSurgery.augmentedWalk_eq_walk_of_walk (DeletionMove M e)
    (fun h => deletionWalk_symm M e h) (e, false) (e, true) hj a b).symm.trans
      (deletionAugmentedWalk_iff M e a b)

end DeletionConnectivity

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits
universe u

section DeletionComponents

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

def deletionComponentSetoid : Setoid (Dart E) :=
  Theorie.RelationalSurgery.relationSetoid (DeletionWalk M e)
    ⟨fun _ => Relation.ReflTransGen.refl, fun h => deletionWalk_symm M e h,
      fun h₁ h₂ => h₁.trans h₂⟩

def DeletionComponent := Quotient (deletionComponentSetoid M e)

def deletionComponentOf (d : Dart E) : DeletionComponent M e :=
  Quotient.mk (deletionComponentSetoid M e) d

theorem deletionComponentOf_eq_iff (a b : Dart E) :
    deletionComponentOf M e a = deletionComponentOf M e b ↔ DeletionWalk M e a b :=
  ⟨fun h => Quotient.exact h, fun h => @Quotient.sound (Dart E) (deletionComponentSetoid M e) a b h⟩

theorem deletionComponentOf_surjective :
    Function.Surjective (deletionComponentOf M e) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro d
  exact ⟨d, rfl⟩

instance finiteDeletionComponent : Finite (DeletionComponent M e) :=
  Finite.of_surjective _ (deletionComponentOf_surjective M e)

def RetainedDeletionComponent :=
  Theorie.RelationalSurgery.RetainedLabel (deletionComponentOf M e) (fun d => d.1 ≠ e)

def deleteEdgeComponentLabel (d : Dart (DeletedEdge e)) : RetainedDeletionComponent M e :=
  Theorie.RelationalSurgery.retainedLabel (deletionComponentOf M e)
    (fun d => d.1 ≠ e) (restrictedDartEquiv (fun f => f ≠ e) d)

theorem deleteEdgeComponentLabel_eq_iff (a b : Dart (DeletedEdge e)) :
    deleteEdgeComponentLabel M e a = deleteEdgeComponentLabel M e b ↔
      (deleteEdge M e).Walk a b := by
  constructor
  · intro h
    apply (deleteEdge_walk_iff M e a b).mpr
    exact (deletionComponentOf_eq_iff M e _ _).mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact (deletionComponentOf_eq_iff M e _ _).mpr ((deleteEdge_walk_iff M e a b).mp h)

theorem deleteEdgeComponentLabel_surjective :
    Function.Surjective (deleteEdgeComponentLabel M e) := by
  intro q
  obtain ⟨d, hd, he⟩ := q.property
  let a := (restrictedDartEquiv (fun f => f ≠ e)).symm ⟨d, hd⟩
  refine ⟨a, Subtype.ext ?_⟩
  have hi : restrictedDartInclusion (fun f => f ≠ e) a = d :=
    congrArg Subtype.val ((restrictedDartEquiv (fun f => f ≠ e)).apply_symm_apply ⟨d, hd⟩)
  change deletionComponentOf M e (restrictedDartInclusion (fun f => f ≠ e) a) = q.val
  rw [hi, he]

noncomputable def deleteEdgeComponentMap : Component (deleteEdge M e) → RetainedDeletionComponent M e :=
  Quotient.lift (deleteEdgeComponentLabel M e)
    (fun a b h => (deleteEdgeComponentLabel_eq_iff M e a b).mpr h)

noncomputable def deleteEdgeComponentEquiv :
    Component (deleteEdge M e) ≃ RetainedDeletionComponent M e := by
  apply Equiv.ofBijective (deleteEdgeComponentMap M e)
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := componentOf_surjective (deleteEdge M e) x
    obtain ⟨b, rfl⟩ := componentOf_surjective (deleteEdge M e) y
    apply (componentOf_eq_iff (deleteEdge M e) a b).mpr
    exact (deleteEdgeComponentLabel_eq_iff M e a b).mp h
  · intro q
    obtain ⟨a, ha⟩ := deleteEdgeComponentLabel_surjective M e q
    exact ⟨componentOf (deleteEdge M e) a, ha⟩

theorem deleteEdge_componentCount_retained :
    componentCount (deleteEdge M e) = Nat.card (RetainedDeletionComponent M e) :=
  Nat.card_congr (deleteEdgeComponentEquiv M e)

end DeletionComponents

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits
universe u

section DeletionComponentPreservation

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

theorem deletionComponent_exists_retained
    (hv : DeletionPreservesVertices M e) (q : DeletionComponent M e) :
    ∃ d : Dart E, d.1 ≠ e ∧ deletionComponentOf M e d = q := by
  obtain ⟨a, rfl⟩ := deletionComponentOf_surjective M e q
  obtain ⟨d, hd, he⟩ := hv (M.vertexOf a)
  have hc : M.rotation.SameCycle d a := (M.vertexOf_eq_iff d a).mp he
  exact ⟨d, hd, (deletionComponentOf_eq_iff M e d a).mpr
    (deletionWalk_of_sameCycle M e hc)⟩

noncomputable def retainedDeletionComponentEquiv
    (hv : DeletionPreservesVertices M e) :
    RetainedDeletionComponent M e ≃ DeletionComponent M e :=
  Theorie.RelationalSurgery.retainedLabelEquivOfAll (deletionComponentOf M e)
    (fun d => d.1 ≠ e) (deletionComponent_exists_retained M e hv)

theorem deleteEdge_componentCount_neutralized
    (hv : DeletionPreservesVertices M e) :
    componentCount (deleteEdge M e) = Nat.card (DeletionComponent M e) :=
  Nat.card_congr ((deleteEdgeComponentEquiv M e).trans
    (retainedDeletionComponentEquiv M e hv))

def deletionComponentToComponent : DeletionComponent M e → Component M :=
  Quotient.lift (componentOf M) (fun a b h =>
    (componentOf_eq_iff M a b).mpr (deletionWalk_to_walk M e h))

@[simp] theorem deletionComponentToComponent_classOf (d : Dart E) :
    deletionComponentToComponent M e (deletionComponentOf M e d) = componentOf M d := rfl

theorem deletionComponentToComponent_surjective :
    Function.Surjective (deletionComponentToComponent M e) := by
  intro q
  obtain ⟨d, rfl⟩ := componentOf_surjective M q
  exact ⟨deletionComponentOf M e d, rfl⟩

theorem deletionComponentToComponent_injective_of_joined
    (hj : DeletionWalk M e (e, false) (e, true)) :
    Function.Injective (deletionComponentToComponent M e) := by
  intro x y h
  obtain ⟨a, rfl⟩ := deletionComponentOf_surjective M e x
  obtain ⟨b, rfl⟩ := deletionComponentOf_surjective M e y
  apply (deletionComponentOf_eq_iff M e a b).mpr
  apply (deletionWalk_iff_of_joined M e hj a b).mpr
  exact (componentOf_eq_iff M a b).mp h

noncomputable def deletionComponentEquivOfJoined
    (hj : DeletionWalk M e (e, false) (e, true)) :
    DeletionComponent M e ≃ Component M :=
  Equiv.ofBijective (deletionComponentToComponent M e)
    ⟨deletionComponentToComponent_injective_of_joined M e hj,
      deletionComponentToComponent_surjective M e⟩

theorem deleteEdge_componentCount_of_joined
    (hv : DeletionPreservesVertices M e)
    (hj : DeletionWalk M e (e, false) (e, true)) :
    componentCount (deleteEdge M e) = componentCount M := by
  rw [deleteEdge_componentCount_neutralized M e hv]
  exact Nat.card_congr (deletionComponentEquivOfJoined M e hj)

end DeletionComponentPreservation

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits
universe u

section DeletionWalkNormalForm

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

theorem walk_deletion_normal_form {a b : Dart E} (h : M.Walk a b) :
    DeletionWalk M e a b ∨
      (DeletionWalk M e a (e, false) ∧ DeletionWalk M e (e, true) b) ∨
      (DeletionWalk M e a (e, true) ∧ DeletionWalk M e (e, false) b) :=
  (Theorie.RelationalSurgery.augmentedWalk_iff (DeletionMove M e)
    (fun h => deletionWalk_symm M e h) (e, false) (e, true) a b).mp
      (walk_to_deletionAugmentedWalk M e h)

theorem walk_iff_deletion_normal_form (a b : Dart E) :
    M.Walk a b ↔ DeletionWalk M e a b ∨
      (DeletionWalk M e a (e, false) ∧ DeletionWalk M e (e, true) b) ∨
      (DeletionWalk M e a (e, true) ∧ DeletionWalk M e (e, false) b) := by
  constructor
  · exact walk_deletion_normal_form M e
  · intro h
    rcases h with h | h | h
    · exact deletionWalk_to_walk M e h
    · exact (deletionWalk_to_walk M e h.1).trans
        ((M.walk_reverse (e, false)).trans (deletionWalk_to_walk M e h.2))
    · exact (deletionWalk_to_walk M e h.1).trans
        ((M.walk_reverse (e, true)).trans (deletionWalk_to_walk M e h.2))

theorem deletionComponentToComponent_eq_iff (x y : DeletionComponent M e) :
    deletionComponentToComponent M e x = deletionComponentToComponent M e y ↔
      x = y ∨
      (x = deletionComponentOf M e (e, false) ∧ y = deletionComponentOf M e (e, true)) ∨
      (x = deletionComponentOf M e (e, true) ∧ y = deletionComponentOf M e (e, false)) := by
  obtain ⟨a, rfl⟩ := deletionComponentOf_surjective M e x
  obtain ⟨b, rfl⟩ := deletionComponentOf_surjective M e y
  simp only [deletionComponentToComponent_classOf, componentOf_eq_iff,
    deletionComponentOf_eq_iff]
  constructor
  · intro h
    rcases walk_deletion_normal_form M e h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1, deletionWalk_symm M e h.2⟩)
    · exact Or.inr (Or.inr ⟨h.1, deletionWalk_symm M e h.2⟩)
  · intro h
    apply (walk_iff_deletion_normal_form M e a b).mpr
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1, deletionWalk_symm M e h.2⟩)
    · exact Or.inr (Or.inr ⟨h.1, deletionWalk_symm M e h.2⟩)

end DeletionWalkNormalForm

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits
universe u

section DeletionSeparatedComponents

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

noncomputable def deletionComponentEquivOfSeparated
    (hs : ¬ DeletionWalk M e (e, false) (e, true)) :
    {q : DeletionComponent M e // q ≠ deletionComponentOf M e (e, true)} ≃ Component M :=
  Theorie.RelationalSurgery.removeMergedLabelEquiv (deletionComponentToComponent M e)
    (deletionComponentToComponent_surjective M e) (deletionComponentOf M e (e, false))
    (deletionComponentOf M e (e, true))
    (fun h => hs ((deletionComponentOf_eq_iff M e _ _).mp h))
    (deletionComponentToComponent_eq_iff M e)

theorem deletionComponent_card_of_separated
    (hs : ¬ DeletionWalk M e (e, false) (e, true)) :
    Nat.card (DeletionComponent M e) = componentCount M + 1 := by
  have h₁ := Nat.card_congr (deletionComponentEquivOfSeparated M e hs)
  have h₂ := natCard_remove_one (deletionComponentOf M e (e, true))
  change Nat.card {q : DeletionComponent M e // q ≠ deletionComponentOf M e (e, true)} =
    componentCount M at h₁
  omega

theorem deleteEdge_componentCount_of_separated
    (hv : DeletionPreservesVertices M e)
    (hs : ¬ DeletionWalk M e (e, false) (e, true)) :
    componentCount (deleteEdge M e) = componentCount M + 1 := by
  rw [deleteEdge_componentCount_neutralized M e hv]
  exact deletionComponent_card_of_separated M e hs

theorem deleteEdge_componentCount_cases
    (hv : DeletionPreservesVertices M e) :
    componentCount (deleteEdge M e) = componentCount M ∨
      componentCount (deleteEdge M e) = componentCount M + 1 := by
  classical
  by_cases hj : DeletionWalk M e (e, false) (e, true)
  · exact Or.inl (deleteEdge_componentCount_of_joined M e hv hj)
  · exact Or.inr (deleteEdge_componentCount_of_separated M e hv hj)

end DeletionSeparatedComponents

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits
universe u

section DeletionGenus

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

omit [Finite E] in theorem deletionWalk_faceAux (d : Dart E) :
    DeletionWalk M e d (deletionFaceAux M e d) := by
  rw [deletionFaceAux_eq, Equiv.trans_apply]
  have hr : DeletionWalk M e d (deletionReverse e d) :=
    Relation.ReflTransGen.single (Or.inr rfl)
  exact hr.trans (deletionWalk_rotation M e _)

omit [Finite E] in theorem deletionWalk_faceAux_pow (d : Dart E) (n : ℕ) :
    DeletionWalk M e d ((deletionFaceAux M e ^ n) d) :=
  Theorie.RelationalSurgery.walk_perm_pow (deletionFaceAux M e) (deletionWalk_faceAux M e) d n

theorem deletionWalk_joined_of_distinct_faces
    (hf : M.faceOf (e, false) ≠ M.faceOf (e, true)) :
    DeletionWalk M e (e, false) (e, true) := by
  have hn : ¬ M.facePerm.SameCycle (e, false) (e, true) :=
    fun h => hf ((M.faceOf_eq_iff _ _).mpr h)
  have hc : (deletionFaceAux M e).SameCycle (e, false) (e, true) :=
    swapSuccessors_merge_sameCycle M.facePerm (e, false) (e, true) hn
  obtain ⟨n, he⟩ := hc.exists_nat_pow_eq
  rw [← he]
  exact deletionWalk_faceAux_pow M e _ n

theorem deletion_separated_requires_same_face
    (hs : ¬ DeletionWalk M e (e, false) (e, true)) :
    M.faceOf (e, false) = M.faceOf (e, true) := by
  by_contra hf
  exact hs (deletionWalk_joined_of_distinct_faces M e hf)

theorem deleteEdge_componentCount_of_distinct_faces
    (hv : DeletionPreservesVertices M e)
    (hf : M.faceOf (e, false) ≠ M.faceOf (e, true)) :
    componentCount (deleteEdge M e) = componentCount M :=
  deleteEdge_componentCount_of_joined M e hv (deletionWalk_joined_of_distinct_faces M e hf)

theorem deleteEdge_genus_of_distinct_faces
    (hv : DeletionPreservesVertices M e)
    (hf : M.faceOf (e, false) ≠ M.faceOf (e, true)) :
    combinatorialGenus (deleteEdge M e) = combinatorialGenus M := by
  have hc := deleteEdge_componentCount_of_distinct_faces M e hv hf
  have he := deleteEdge_euler_of_distinct_faces M e hv hf
  have h₁ := euler_eq_two_components_sub_genus M
  have h₂ := euler_eq_two_components_sub_genus (deleteEdge M e)
  omega

theorem deleteEdge_genus_of_same_face_joined
    (hv : DeletionPreservesVertices M e)
    (hf : M.faceOf (e, false) = M.faceOf (e, true))
    (hj : DeletionWalk M e (e, false) (e, true)) :
    combinatorialGenus (deleteEdge M e) + 1 = combinatorialGenus M := by
  have hc := deleteEdge_componentCount_of_joined M e hv hj
  have he := deleteEdge_euler_of_same_face M e hv hf
  have h₁ := euler_eq_two_components_sub_genus M
  have h₂ := euler_eq_two_components_sub_genus (deleteEdge M e)
  omega

theorem deleteEdge_genus_of_separated
    (hv : DeletionPreservesVertices M e)
    (hs : ¬ DeletionWalk M e (e, false) (e, true)) :
    combinatorialGenus (deleteEdge M e) = combinatorialGenus M := by
  have hc := deleteEdge_componentCount_of_separated M e hv hs
  have he := deleteEdge_euler_of_same_face M e hv (deletion_separated_requires_same_face M e hs)
  have h₁ := euler_eq_two_components_sub_genus M
  have h₂ := euler_eq_two_components_sub_genus (deleteEdge M e)
  omega

end DeletionGenus

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section LostDeletionOrbits

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

def EntirelyRemovedOrbit (s : Equiv.Perm (Dart E)) (d : Dart E) : Prop :=
  Theorie.RelationalSurgery.EntirelyExcluded s.SameCycle (fun z => z.1 ≠ e) d
omit [Finite E] in theorem deletionAux_pow_eq_of_entirelyRemoved (d : Dart E)
    (h : EntirelyRemovedOrbit e M.rotation d) (n : ℕ) :
    (deletionFaceAux M e ^ n) d = (M.rotation ^ n) d :=
  pow_eq_of_entirelyExcluded M.rotation (deletionFaceAux M e) (deletionRetained e)
    (fun a ha => deletionFaceAux_removed M e a (not_not.mp ha)) d h n
omit [Finite E] in theorem rotation_pow_eq_of_aux_entirelyRemoved (d : Dart E)
    (h : EntirelyRemovedOrbit e (deletionFaceAux M e) d) (n : ℕ) :
    (M.rotation ^ n) d = (deletionFaceAux M e ^ n) d :=
  pow_eq_of_entirelyExcluded (deletionFaceAux M e) M.rotation (deletionRetained e)
    (fun a ha => (deletionFaceAux_removed M e a (not_not.mp ha)).symm) d h n
theorem deletionAux_entirelyRemoved_iff (d : Dart E) :
    EntirelyRemovedOrbit e (deletionFaceAux M e) d ↔ EntirelyRemovedOrbit e M.rotation d := by
  constructor
  · intro h z hz
    obtain ⟨n, hn⟩ := hz.exists_nat_pow_eq
    have he := rotation_pow_eq_of_aux_entirelyRemoved M e d h n
    apply h z
    refine ⟨(n : ℤ), ?_⟩
    simpa using he.symm.trans hn
  · intro h z hz
    obtain ⟨n, hn⟩ := hz.exists_nat_pow_eq
    have he := deletionAux_pow_eq_of_entirelyRemoved M e d h n
    apply h z
    refine ⟨(n : ℤ), ?_⟩
    simpa using he.symm.trans hn

theorem deletionAux_sameCycle_of_entirelyRemoved (d z : Dart E)
    (h : EntirelyRemovedOrbit e M.rotation d) :
    (deletionFaceAux M e).SameCycle d z ↔ M.rotation.SameCycle d z := by
  have ha := (deletionAux_entirelyRemoved_iff M e d).mpr h
  constructor
  · intro hc
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    simpa using (rotation_pow_eq_of_aux_entirelyRemoved M e d ha n).trans hn
  · intro hc
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    simpa using (deletionAux_pow_eq_of_entirelyRemoved M e d h n).trans hn

end LostDeletionOrbits

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section LostOrbitEquivalence

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

def LostOrbit (s : Equiv.Perm (Dart E)) :=
  Theorie.RelationalSurgery.LostLabel (PermutationOrbits.classOf s) (deletionRetained e)
omit [Finite E] [DecidableEq E] in theorem lostOrbit_classOf_iff
    (s : Equiv.Perm (Dart E)) (d : Dart E) :
    (∀ z : Dart E, PermutationOrbits.classOf s z = PermutationOrbits.classOf s d → z.1 = e) ↔
      EntirelyRemovedOrbit e s d := by
  simpa only [EntirelyRemovedOrbit, Theorie.RelationalSurgery.EntirelyExcluded, deletionRetained, not_not] using
    (Theorie.RelationalSurgery.lostLabel_classOf_iff (PermutationOrbits.classOf s)
      (deletionRetained e) s.SameCycle (PermutationOrbits.classOf_eq_iff s) d)
noncomputable def lostOrbitRep (s : Equiv.Perm (Dart E)) (q : LostOrbit e s) : Dart E :=
  Theorie.RelationalSurgery.lostLabelRep (PermutationOrbits.classOf s)
    (deletionRetained e) (PermutationOrbits.classOf_surjective s) q
omit [Finite E] [DecidableEq E] in theorem lostOrbitRep_spec
    (s : Equiv.Perm (Dart E)) (q : LostOrbit e s) :
    PermutationOrbits.classOf s (lostOrbitRep e s q) = q.val :=
  Theorie.RelationalSurgery.lostLabelRep_spec (PermutationOrbits.classOf s)
    (deletionRetained e) (PermutationOrbits.classOf_surjective s) q

omit [Finite E] [DecidableEq E] in theorem lostOrbitRep_entirelyRemoved
    (s : Equiv.Perm (Dart E)) (q : LostOrbit e s) :
    EntirelyRemovedOrbit e s (lostOrbitRep e s q) :=
  Theorie.RelationalSurgery.lostLabelRep_excluded (PermutationOrbits.classOf s)
    (deletionRetained e) (PermutationOrbits.classOf_surjective s)
    s.SameCycle (PermutationOrbits.classOf_eq_iff s) q
noncomputable def lostOrbitForward (q : LostOrbit e M.rotation) :
    LostOrbit e (deletionFaceAux M e) :=
  Theorie.RelationalSurgery.lostLabelTransportForward
    (PermutationOrbits.classOf M.rotation) (PermutationOrbits.classOf (deletionFaceAux M e))
    (deletionRetained e) (PermutationOrbits.classOf_surjective M.rotation)
    (fun a ha b => by
      have hr : EntirelyRemovedOrbit e M.rotation a := fun z hz =>
        ha z ((PermutationOrbits.classOf_eq_iff _ _ _).mpr hz)
      rw [PermutationOrbits.classOf_eq_iff, PermutationOrbits.classOf_eq_iff]
      exact (deletionAux_sameCycle_of_entirelyRemoved M e a b hr).symm) q
noncomputable def lostOrbitEquiv : LostOrbit e M.rotation ≃ LostOrbit e (deletionFaceAux M e) :=
  Theorie.RelationalSurgery.lostLabelTransport
    (PermutationOrbits.classOf M.rotation) (PermutationOrbits.classOf (deletionFaceAux M e))
    (deletionRetained e) (PermutationOrbits.classOf_surjective M.rotation)
    (PermutationOrbits.classOf_surjective (deletionFaceAux M e))
    (fun a ha b => by
      have hr : EntirelyRemovedOrbit e M.rotation a := fun z hz =>
        ha z ((PermutationOrbits.classOf_eq_iff _ _ _).mpr hz)
      rw [PermutationOrbits.classOf_eq_iff, PermutationOrbits.classOf_eq_iff]
      exact (deletionAux_sameCycle_of_entirelyRemoved M e a b hr).symm)
    (fun a ha b => by
      have hr : EntirelyRemovedOrbit e (deletionFaceAux M e) a := fun z hz =>
        ha z ((PermutationOrbits.classOf_eq_iff _ _ _).mpr hz)
      rw [PermutationOrbits.classOf_eq_iff, PermutationOrbits.classOf_eq_iff]
      exact deletionAux_sameCycle_of_entirelyRemoved M e a b ((deletionAux_entirelyRemoved_iff M e a).mp hr))
theorem lostOrbit_card_eq :
    Nat.card (LostOrbit e M.rotation) = Nat.card (LostOrbit e (deletionFaceAux M e)) :=
  Nat.card_congr (lostOrbitEquiv M e)

end LostOrbitEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section DeletionOrbitCardinality

variable {E : Type u} [Finite E]
variable (e : E)

noncomputable def retainedLostOrbitEquiv (s : Equiv.Perm (Dart E)) :
    RetainedOrbit s (deletionRetained e) ⊕ LostOrbit e s ≃ PermutationOrbits.Classes s :=
  Theorie.RelationalSurgery.retainedLostLabelEquiv (PermutationOrbits.classOf s) (deletionRetained e)

theorem retainedLostOrbit_card (s : Equiv.Perm (Dart E)) :
    Nat.card (RetainedOrbit s (deletionRetained e)) + Nat.card (LostOrbit e s) =
      orbitCount s := by
  let : Finite (PermutationOrbits.Classes s) := PermutationOrbits.finite_classes s
  exact Theorie.RelationalSurgery.retainedLostLabel_card (PermutationOrbits.classOf s) (deletionRetained e)

variable (M : RotationMap E)

noncomputable def lostVertexCount : ℕ := Nat.card (LostOrbit e M.rotation)

noncomputable def retainedVertexOrbitEquiv :
    RetainedVertex M (fun f => f ≠ e) ≃ RetainedOrbit M.rotation (deletionRetained e) := by
  exact Equiv.refl _

theorem deleteEdge_card_vertices_general :
    Nat.card (deleteEdge M e).Vertex + lostVertexCount e M = Nat.card M.Vertex := by
  have h := Nat.card_congr ((restrictedVertexEquiv M (fun f => f ≠ e)).trans
    (retainedVertexOrbitEquiv e M))
  have hp := retainedLostOrbit_card e M.rotation
  change Nat.card (RetainedOrbit M.rotation (deletionRetained e)) +
    lostVertexCount e M = Nat.card M.Vertex at hp
  change Nat.card (deleteEdge M e).Vertex = Nat.card (RetainedOrbit M.rotation (deletionRetained e)) at h
  rw [h]
  exact hp

variable [DecidableEq E]

theorem deleteEdge_card_faces_general :
    Nat.card (deleteEdge M e).Face + lostVertexCount e M =
      orbitCount (deletionFaceAux M e) := by
  have h := deleteEdge_card_faces_retained M e
  have hp := retainedLostOrbit_card e (deletionFaceAux M e)
  have hl := lostOrbit_card_eq M e
  change lostVertexCount e M = Nat.card (LostOrbit e (deletionFaceAux M e)) at hl
  omega

theorem deleteEdge_faces_distinct_general
    (hf : M.faceOf (e, false) ≠ M.faceOf (e, true)) :
    Nat.card (deleteEdge M e).Face + lostVertexCount e M + 1 = Nat.card M.Face := by
  have h := deleteEdge_card_faces_general e M
  have hn : ¬ M.facePerm.SameCycle (e, false) (e, true) :=
    fun hc => hf ((M.faceOf_eq_iff _ _).mpr hc)
  have hm := orbitCount_swap_merge M.facePerm (e, false) (e, true) hn
  change orbitCount (deletionFaceAux M e) + 1 = Nat.card M.Face at hm
  omega

theorem deleteEdge_faces_same_general
    (hf : M.faceOf (e, false) = M.faceOf (e, true)) :
    Nat.card (deleteEdge M e).Face + lostVertexCount e M = Nat.card M.Face + 1 := by
  have h := deleteEdge_card_faces_general e M
  have hn : (e, false) ≠ (e, true) := by
    intro he
    have hc := congrArg Prod.snd he
    cases hc
  have hs := orbitCount_swap_split M.facePerm (e, false) (e, true) hn
    ((M.faceOf_eq_iff _ _).mp hf)
  change orbitCount (deletionFaceAux M e) = Nat.card M.Face + 1 at hs
  omega

end DeletionOrbitCardinality

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section GeneralDeletionEuler

variable {E : Type u} [Finite E]
variable (M : RotationMap E) (e : E)

theorem lostVertexCount_eq_zero_iff :
    lostVertexCount e M = 0 ↔ DeletionPreservesVertices M e := by
  constructor
  · intro h v
    classical
    by_contra hn
    have hl : ∀ d : Dart E, M.vertexOf d = v → d.1 = e := by
      intro d hd
      by_contra he
      exact hn ⟨d, he, hd⟩
    let q : LostOrbit e M.rotation := ⟨v, fun d hd hn => hn (hl d hd)⟩
    have : Nonempty (LostOrbit e M.rotation) := ⟨q⟩
    have hf : Finite M.Vertex := M.finite_vertex
    have : Finite (LostOrbit e M.rotation) := by
      unfold LostOrbit Theorie.RelationalSurgery.LostLabel
      infer_instance
    have hp : 0 < Nat.card (LostOrbit e M.rotation) :=
      Nat.card_pos (α := LostOrbit e M.rotation)
    change Nat.card (LostOrbit e M.rotation) = 0 at h
    omega
  · intro h
    have hv := deleteEdge_card_vertices M e h
    have hg := deleteEdge_card_vertices_general e M
    omega

variable [DecidableEq E]

theorem deleteEdge_euler_distinct_general
    (hf : M.faceOf (e, false) ≠ M.faceOf (e, true)) :
    (deleteEdge M e).eulerCharacteristic + 2 * (lostVertexCount e M : ℤ) =
      M.eulerCharacteristic := by
  have hv := deleteEdge_card_vertices_general e M
  have he := deleteEdge_card_edges e
  have hf := deleteEdge_faces_distinct_general e M hf
  unfold RotationMap.eulerCharacteristic
  change (Nat.card (deleteEdge M e).Vertex : ℤ) - Nat.card (DeletedEdge e) +
    Nat.card (deleteEdge M e).Face + 2 * (lostVertexCount e M : ℤ) =
      (Nat.card M.Vertex : ℤ) - Nat.card E + Nat.card M.Face
  omega

theorem deleteEdge_euler_same_general
    (hf : M.faceOf (e, false) = M.faceOf (e, true)) :
    (deleteEdge M e).eulerCharacteristic + 2 * (lostVertexCount e M : ℤ) =
      M.eulerCharacteristic + 2 := by
  have hv := deleteEdge_card_vertices_general e M
  have he := deleteEdge_card_edges e
  have hf := deleteEdge_faces_same_general e M hf
  unfold RotationMap.eulerCharacteristic
  change (Nat.card (deleteEdge M e).Vertex : ℤ) - Nat.card (DeletedEdge e) +
    Nat.card (deleteEdge M e).Face + 2 * (lostVertexCount e M : ℤ) =
      (Nat.card M.Vertex : ℤ) - Nat.card E + Nat.card M.Face + 2
  omega

end GeneralDeletionEuler

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section LostDeletionComponents

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

def EntirelyRemovedComponent (d : Dart E) : Prop :=
  Theorie.RelationalSurgery.EntirelyExcluded (DeletionWalk M e) (deletionRetained e) d

omit [Finite E] in theorem deletionWalk_sameCycle_of_entirelyRemoved (d : Dart E)
    (hd : EntirelyRemovedOrbit e M.rotation d) {z : Dart E}
    (h : DeletionWalk M e d z) : M.rotation.SameCycle d z := by
  induction h with
  | refl => exact Equiv.Perm.SameCycle.refl _ _
  | @tail b c hab hm ih =>
    rcases hm with hr | hr
    · rw [hr]
      exact (Equiv.Perm.sameCycle_apply_right).mpr ih
    · have hb := hd b ih
      rw [hr, deletionReverse_apply_of_removed e b (not_not.mp hb)]
      exact ih

theorem entirelyRemovedComponent_iff (d : Dart E) :
    EntirelyRemovedComponent M e d ↔ EntirelyRemovedOrbit e M.rotation d := by
  constructor
  · intro h z hz
    exact h z (deletionWalk_of_sameCycle M e hz)
  · intro h z hz
    exact h z (deletionWalk_sameCycle_of_entirelyRemoved M e d h hz)

theorem deletionWalk_iff_sameCycle_of_entirelyRemoved (d z : Dart E)
    (hd : EntirelyRemovedOrbit e M.rotation d) :
    DeletionWalk M e d z ↔ M.rotation.SameCycle d z :=
  ⟨deletionWalk_sameCycle_of_entirelyRemoved M e d hd,
    deletionWalk_of_sameCycle M e⟩

end LostDeletionComponents

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section LostComponentEquivalence

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

def LostDeletionComponent :=
  Theorie.RelationalSurgery.LostLabel (deletionComponentOf M e) (deletionRetained e)

theorem lostDeletionComponent_classOf_iff (d : Dart E) :
    (∀ z : Dart E, deletionComponentOf M e z = deletionComponentOf M e d → z.1 = e) ↔
      EntirelyRemovedComponent M e d := by
  simpa only [EntirelyRemovedComponent, Theorie.RelationalSurgery.EntirelyExcluded, deletionRetained, not_not] using
    (Theorie.RelationalSurgery.lostLabel_classOf_iff (deletionComponentOf M e)
      (deletionRetained e) (DeletionWalk M e) (deletionComponentOf_eq_iff M e) d)

noncomputable def lostDeletionComponentForward (q : LostOrbit e M.rotation) :
    LostDeletionComponent M e :=
  Theorie.RelationalSurgery.lostLabelTransportForward
    (PermutationOrbits.classOf M.rotation) (deletionComponentOf M e)
    (deletionRetained e) (PermutationOrbits.classOf_surjective M.rotation)
    (fun a ha b => by
      have hr : EntirelyRemovedOrbit e M.rotation a := fun z hz =>
        ha z ((PermutationOrbits.classOf_eq_iff _ _ _).mpr hz)
      rw [PermutationOrbits.classOf_eq_iff, deletionComponentOf_eq_iff]
      exact (deletionWalk_iff_sameCycle_of_entirelyRemoved M e a b hr).symm) q

noncomputable def lostDeletionComponentEquiv :
    LostOrbit e M.rotation ≃ LostDeletionComponent M e :=
  Theorie.RelationalSurgery.lostLabelTransport
    (PermutationOrbits.classOf M.rotation) (deletionComponentOf M e)
    (deletionRetained e) (PermutationOrbits.classOf_surjective M.rotation)
    (deletionComponentOf_surjective M e)
    (fun a ha b => by
      have hr : EntirelyRemovedOrbit e M.rotation a := fun z hz =>
        ha z ((PermutationOrbits.classOf_eq_iff _ _ _).mpr hz)
      rw [PermutationOrbits.classOf_eq_iff, deletionComponentOf_eq_iff]
      exact (deletionWalk_iff_sameCycle_of_entirelyRemoved M e a b hr).symm)
    (fun a ha b => by
      have hc : EntirelyRemovedComponent M e a := fun z hz =>
        ha z ((deletionComponentOf_eq_iff M e _ _).mpr hz)
      rw [deletionComponentOf_eq_iff, PermutationOrbits.classOf_eq_iff]
      exact deletionWalk_iff_sameCycle_of_entirelyRemoved M e a b
        ((entirelyRemovedComponent_iff M e a).mp hc))

theorem lostDeletionComponent_card :
    Nat.card (LostDeletionComponent M e) = lostVertexCount e M :=
  (Nat.card_congr (lostDeletionComponentEquiv M e)).symm

end LostComponentEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section GeneralDeletionComponents

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

noncomputable def retainedLostDeletionComponentEquiv :
    RetainedDeletionComponent M e ⊕ LostDeletionComponent M e ≃ DeletionComponent M e :=
  Theorie.RelationalSurgery.retainedLostLabelEquiv (deletionComponentOf M e) (deletionRetained e)

theorem retainedLostDeletionComponent_card :
    Nat.card (RetainedDeletionComponent M e) + Nat.card (LostDeletionComponent M e) =
      Nat.card (DeletionComponent M e) := by
  exact Theorie.RelationalSurgery.retainedLostLabel_card (deletionComponentOf M e) (deletionRetained e)

theorem deleteEdge_componentCount_general :
    componentCount (deleteEdge M e) + lostVertexCount e M =
      Nat.card (DeletionComponent M e) := by
  rw [deleteEdge_componentCount_retained M e, ← lostDeletionComponent_card M e]
  exact retainedLostDeletionComponent_card M e

theorem deleteEdge_componentCount_joined_general
    (hj : DeletionWalk M e (e, false) (e, true)) :
    componentCount (deleteEdge M e) + lostVertexCount e M = componentCount M := by
  rw [deleteEdge_componentCount_general M e]
  exact Nat.card_congr (deletionComponentEquivOfJoined M e hj)

theorem deleteEdge_componentCount_separated_general
    (hs : ¬ DeletionWalk M e (e, false) (e, true)) :
    componentCount (deleteEdge M e) + lostVertexCount e M = componentCount M + 1 := by
  rw [deleteEdge_componentCount_general M e]
  exact deletionComponent_card_of_separated M e hs

theorem deleteEdge_componentCount_distinct_faces_general
    (hf : M.faceOf (e, false) ≠ M.faceOf (e, true)) :
    componentCount (deleteEdge M e) + lostVertexCount e M = componentCount M :=
  deleteEdge_componentCount_joined_general M e (deletionWalk_joined_of_distinct_faces M e hf)

end GeneralDeletionComponents

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section GeneralDeletionGenus

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

theorem deleteEdge_genus_distinct_faces_general
    (hf : M.faceOf (e, false) ≠ M.faceOf (e, true)) :
    combinatorialGenus (deleteEdge M e) = combinatorialGenus M := by
  have hc := deleteEdge_componentCount_distinct_faces_general M e hf
  have he := deleteEdge_euler_distinct_general M e hf
  have h₁ := euler_eq_two_components_sub_genus M
  have h₂ := euler_eq_two_components_sub_genus (deleteEdge M e)
  omega

theorem deleteEdge_genus_same_face_joined_general
    (hf : M.faceOf (e, false) = M.faceOf (e, true))
    (hj : DeletionWalk M e (e, false) (e, true)) :
    combinatorialGenus (deleteEdge M e) + 1 = combinatorialGenus M := by
  have hc := deleteEdge_componentCount_joined_general M e hj
  have he := deleteEdge_euler_same_general M e hf
  have h₁ := euler_eq_two_components_sub_genus M
  have h₂ := euler_eq_two_components_sub_genus (deleteEdge M e)
  omega

theorem deleteEdge_genus_separated_general
    (hs : ¬ DeletionWalk M e (e, false) (e, true)) :
    combinatorialGenus (deleteEdge M e) = combinatorialGenus M := by
  have hc := deleteEdge_componentCount_separated_general M e hs
  have he := deleteEdge_euler_same_general M e (deletion_separated_requires_same_face M e hs)
  have h₁ := euler_eq_two_components_sub_genus M
  have h₂ := euler_eq_two_components_sub_genus (deleteEdge M e)
  omega

theorem deleteEdge_genus_cases :
    combinatorialGenus (deleteEdge M e) = combinatorialGenus M ∨
      combinatorialGenus (deleteEdge M e) + 1 = combinatorialGenus M := by
  classical
  by_cases hf : M.faceOf (e, false) = M.faceOf (e, true)
  · by_cases hj : DeletionWalk M e (e, false) (e, true)
    · exact Or.inr (deleteEdge_genus_same_face_joined_general M e hf hj)
    · exact Or.inl (deleteEdge_genus_separated_general M e hj)
  · exact Or.inl (deleteEdge_genus_distinct_faces_general M e hf)

theorem deleteEdge_genus_bounds :
    combinatorialGenus (deleteEdge M e) ≤ combinatorialGenus M ∧
      combinatorialGenus M ≤ combinatorialGenus (deleteEdge M e) + 1 := by
  rcases deleteEdge_genus_cases M e with h | h <;> omega

theorem deleteEdge_genus_drop_iff :
    combinatorialGenus (deleteEdge M e) + 1 = combinatorialGenus M ↔
      M.faceOf (e, false) = M.faceOf (e, true) ∧
        DeletionWalk M e (e, false) (e, true) := by
  classical
  constructor
  · intro h
    have hf : M.faceOf (e, false) = M.faceOf (e, true) := by
      by_contra hn
      have he := deleteEdge_genus_distinct_faces_general M e hn
      omega
    have hj : DeletionWalk M e (e, false) (e, true) := by
      by_contra hn
      have he := deleteEdge_genus_separated_general M e hn
      omega
    exact ⟨hf, hj⟩
  · intro h
    exact deleteEdge_genus_same_face_joined_general M e h.1 h.2

end GeneralDeletionGenus

end Theorie.Reseaux
