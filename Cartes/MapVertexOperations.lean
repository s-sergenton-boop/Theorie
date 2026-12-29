import Cartes.MapCyclicOrder
import Cartes.MapComponents
import Fondations.PermutationSurgery

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeRestriction

variable {E : Type u} (M : RotationMap E)

def RestrictedEdge (P : E → Prop) := Subtype P

def RestrictedDart (P : E → Prop) := {d : Dart E // P d.1}

def restrictedDartEquiv (P : E → Prop) :

    Dart (RestrictedEdge P) ≃ RestrictedDart P :=

  Equiv.prodSubtypeFstEquivSubtypeProd.symm

def restrictedDartInclusion (P : E → Prop)
    (d : Dart (RestrictedEdge P)) : Dart E :=
  (restrictedDartEquiv P d).val

theorem restrictedDartInclusion_injective (P : E → Prop) :
    Function.Injective (restrictedDartInclusion P) := by
  intro a b h
  apply (restrictedDartEquiv P).injective
  exact Subtype.ext h

@[simp] theorem restrictedDartInclusion_reverse (P : E → Prop)
    (d : Dart (RestrictedEdge P)) :
    restrictedDartInclusion P (Dart.reverse d) =
      Dart.reverse (restrictedDartInclusion P d) := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

theorem restrictedDartInclusion_mem (P : E → Prop)
    (d : Dart (RestrictedEdge P)) :
    P (restrictedDartInclusion P d).1 :=
  (restrictedDartEquiv P d).property

variable [Finite E]

noncomputable def restrictedMap (P : E → Prop) :
    RotationMap (RestrictedEdge P) where
  rotation := (restrictedDartEquiv P).symm.permCongr
    (inducedPerm M.rotation (fun d : Dart E => P d.1))

theorem restrictedMap_rotation_transport (P : E → Prop)
    (d : Dart (RestrictedEdge P)) :
    restrictedDartEquiv P ((restrictedMap M P).rotation d) =
      inducedPerm M.rotation (fun d : Dart E => P d.1)
        (restrictedDartEquiv P d) := by
  simp [restrictedMap]; rfl

theorem restrictedMap_sameCycle_iff (P : E → Prop)
    (a b : Dart (RestrictedEdge P)) :
    (restrictedMap M P).rotation.SameCycle a b ↔
      M.rotation.SameCycle (restrictedDartInclusion P a)
        (restrictedDartInclusion P b) := by
  unfold restrictedMap
  simpa only [restrictedDartInclusion, Equiv.symm_apply_apply] using
    ((permCongr_sameCycle_iff (restrictedDartEquiv P).symm
      (inducedPerm M.rotation (fun d : Dart E => P d.1))
      (restrictedDartEquiv P a) (restrictedDartEquiv P b)).trans
      (inducedPerm_sameCycle_iff M.rotation (fun d : Dart E => P d.1)
        (restrictedDartEquiv P a) (restrictedDartEquiv P b)))

end EdgeRestriction

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

variable {E : Type u} (M : RotationMap E)

def RetainedVertex (P : E → Prop) :=
  {v : M.Vertex // ∃ d : Dart E, P d.1 ∧ M.vertexOf d = v}

def restrictedVertexLabel (P : E → Prop)
    (d : Dart (RestrictedEdge P)) : RetainedVertex M P :=
  ⟨M.vertexOf (restrictedDartInclusion P d),
    ⟨restrictedDartInclusion P d, restrictedDartInclusion_mem P d, rfl⟩⟩

theorem restrictedVertexLabel_surjective (P : E → Prop) :
    Function.Surjective (restrictedVertexLabel M P) := by
  intro v
  obtain ⟨d, hd, hv⟩ := v.property
  let a := (restrictedDartEquiv P).symm ⟨d, hd⟩
  refine ⟨a, Subtype.ext ?_⟩
  change M.vertexOf (restrictedDartInclusion P a) = v.val
  have he : restrictedDartInclusion P a = d := by
    exact congrArg (fun x : RestrictedDart P => x.val)
      ((restrictedDartEquiv P).apply_symm_apply (⟨d, hd⟩ : RestrictedDart P))
  rw [he, hv]

variable [Finite E]

theorem restrictedVertexLabel_labels (P : E → Prop) :
    PermutationOrbits.Labels (restrictedMap M P).rotation
      (restrictedVertexLabel M P) := by
  refine ⟨restrictedVertexLabel_surjective M P, ?_⟩
  intro a b
  rw [restrictedMap_sameCycle_iff]
  constructor
  · intro h
    exact (M.vertexOf_eq_iff _ _).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((M.vertexOf_eq_iff _ _).mpr h)

noncomputable def restrictedVertexEquiv (P : E → Prop) :
    (restrictedMap M P).Vertex ≃ RetainedVertex M P :=
  PermutationOrbits.labelEquiv _ _ (restrictedVertexLabel_labels M P)

@[simp] theorem restrictedVertexEquiv_vertexOf (P : E → Prop)
    (d : Dart (RestrictedEdge P)) :
    restrictedVertexEquiv M P ((restrictedMap M P).vertexOf d) =
      restrictedVertexLabel M P d := rfl

noncomputable def restrictedVertexInclusion (P : E → Prop)
    (v : (restrictedMap M P).Vertex) : M.Vertex :=
  (restrictedVertexEquiv M P v).val

theorem restrictedVertexInclusion_injective (P : E → Prop) :
    Function.Injective (restrictedVertexInclusion M P) := by
  intro a b h
  apply (restrictedVertexEquiv M P).injective
  exact Subtype.ext h

@[simp] theorem restrictedVertexInclusion_vertexOf (P : E → Prop)
    (d : Dart (RestrictedEdge P)) :
    restrictedVertexInclusion M P ((restrictedMap M P).vertexOf d) =
      M.vertexOf (restrictedDartInclusion P d) := rfl

theorem card_restrictedVertices (P : E → Prop) :
    Nat.card (restrictedMap M P).Vertex = Nat.card (RetainedVertex M P) :=
  Nat.card_congr (restrictedVertexEquiv M P)

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

variable {E : Type u} [Finite E] (M : RotationMap E)

theorem restrictedVertexInclusion_range_iff (P : E → Prop)
    (v : M.Vertex) :
    (∃ w : (restrictedMap M P).Vertex, restrictedVertexInclusion M P w = v) ↔
      ∃ d : Dart E, P d.1 ∧ M.vertexOf d = v := by
  constructor
  · rintro ⟨w, hw⟩
    have h := (restrictedVertexEquiv M P w).property
    change (restrictedVertexEquiv M P w).val = v at hw
    rw [hw] at h
    exact h
  · intro h
    let w : RetainedVertex M P := ⟨v, h⟩
    refine ⟨(restrictedVertexEquiv M P).symm w, ?_⟩
    exact congrArg (fun x : RetainedVertex M P => x.val)
      ((restrictedVertexEquiv M P).apply_symm_apply w)

theorem restrictedMap_origin (P : E → Prop)
    (d : Dart (RestrictedEdge P)) :
    restrictedVertexInclusion M P ((restrictedMap M P).toNetwork.dartOrigin d) =
      M.toNetwork.dartOrigin (restrictedDartInclusion P d) := by
  rw [RotationMap.toNetwork_origin, RotationMap.toNetwork_origin]
  exact restrictedVertexInclusion_vertexOf M P d

theorem restrictedMap_target (P : E → Prop)
    (d : Dart (RestrictedEdge P)) :
    restrictedVertexInclusion M P ((restrictedMap M P).toNetwork.dartTarget d) =
      M.toNetwork.dartTarget (restrictedDartInclusion P d) := by
  change restrictedVertexInclusion M P
    ((restrictedMap M P).toNetwork.dartOrigin (Dart.reverse d)) =
      M.toNetwork.dartOrigin (Dart.reverse (restrictedDartInclusion P d))
  rw [restrictedMap_origin, restrictedDartInclusion_reverse]

theorem restrictedMap_tail (P : E → Prop) (e : RestrictedEdge P) :
    restrictedVertexInclusion M P ((restrictedMap M P).toNetwork.tail e) =
      M.toNetwork.tail e.val :=
  restrictedMap_origin M P (e, false)

theorem restrictedMap_head (P : E → Prop) (e : RestrictedEdge P) :
    restrictedVertexInclusion M P ((restrictedMap M P).toNetwork.head e) =
      M.toNetwork.head e.val :=
  restrictedMap_origin M P (e, true)

theorem restrictedVertexInclusion_surjective_iff (P : E → Prop) :
    Function.Surjective (restrictedVertexInclusion M P) ↔
      ∀ v : M.Vertex, ∃ d : Dart E, P d.1 ∧ M.vertexOf d = v := by
  constructor
  · intro h v
    exact (restrictedVertexInclusion_range_iff M P v).mp (h v)
  · intro h v
    exact (restrictedVertexInclusion_range_iff M P v).mpr (h v)

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section VertexOperations

variable {E : Type u} [DecidableEq E] (M : RotationMap E)

def vertexSwitch (a b : Dart E) : RotationMap E where
  rotation := swapSuccessors M.rotation a b

def switchAtAngles (a b : Angle M) : RotationMap E :=
  vertexSwitch M (angleBefore M a) (angleBefore M b)

@[simp] theorem vertexSwitch_rotation_left (a b : Dart E) :
    (vertexSwitch M a b).rotation a = M.rotation b :=
  swapSuccessors_left M.rotation a b

@[simp] theorem vertexSwitch_rotation_right (a b : Dart E) :
    (vertexSwitch M a b).rotation b = M.rotation a :=
  swapSuccessors_right M.rotation a b

theorem vertexSwitch_rotation_other (a b d : Dart E)
    (ha : d ≠ a) (hb : d ≠ b) :
    (vertexSwitch M a b).rotation d = M.rotation d :=
  swapSuccessors_other M.rotation a b d ha hb

@[simp] theorem vertexSwitch_involutive (a b : Dart E) :
    vertexSwitch (vertexSwitch M a b) a b = M := by
  cases M with
  | mk s =>
    change RotationMap.mk (swapSuccessors (swapSuccessors s a b) a b) =
      RotationMap.mk s
    rw [swapSuccessors_involutive]

variable [Finite E]

theorem vertexSwitch_vertexOf_eq_iff (a b : Dart E) (hab : a ≠ b) :
    (vertexSwitch M a b).vertexOf a = (vertexSwitch M a b).vertexOf b ↔
      M.vertexOf a ≠ M.vertexOf b := by
  simp only [ne_eq, RotationMap.vertexOf_eq_iff]
  exact swapSuccessors_sameCycle_iff_not M.rotation a b hab

theorem vertexSwitch_split_card (a b : Dart E)
    (hab : a ≠ b) (h : M.vertexOf a = M.vertexOf b) :
    Nat.card (vertexSwitch M a b).Vertex = Nat.card M.Vertex + 1 :=
  orbitCount_swap_split M.rotation a b hab ((M.vertexOf_eq_iff a b).mp h)

theorem vertexSwitch_merge_card (a b : Dart E)
    (h : M.vertexOf a ≠ M.vertexOf b) :
    Nat.card (vertexSwitch M a b).Vertex + 1 = Nat.card M.Vertex :=
  orbitCount_swap_merge M.rotation a b
    (fun hc => h ((M.vertexOf_eq_iff a b).mpr hc))

theorem switchAtAngles_split_card (a b : Angle M)
    (hab : a ≠ b) (h : angleVertex M a = angleVertex M b) :
    Nat.card (switchAtAngles M a b).Vertex = Nat.card M.Vertex + 1 :=
  vertexSwitch_split_card M (angleBefore M a) (angleBefore M b)
    (fun he => hab ((angleBeforeEquiv M).injective he)) h

theorem switchAtAngles_merge_card (a b : Angle M)
    (h : angleVertex M a ≠ angleVertex M b) :
    Nat.card (switchAtAngles M a b).Vertex + 1 = Nat.card M.Vertex :=
  vertexSwitch_merge_card M (angleBefore M a) (angleBefore M b) h

end VertexOperations

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

variable {E : Type u} [Finite E] [DecidableEq E] (M : RotationMap E)

theorem vertexSwitch_unaffected_vertex_iff (a b x y : Dart E)
    (ha : M.vertexOf x ≠ M.vertexOf a)
    (hb : M.vertexOf x ≠ M.vertexOf b) :
    (vertexSwitch M a b).vertexOf x = (vertexSwitch M a b).vertexOf y ↔
      M.vertexOf x = M.vertexOf y := by
  simp only [ne_eq, RotationMap.vertexOf_eq_iff] at ha hb ⊢
  exact swapSuccessors_unaffected_sameCycle_iff M.rotation a b x y ⟨ha, hb⟩

theorem vertexSwitch_split_inverse_merge (a b : Dart E)
    (hab : a ≠ b) (h : M.vertexOf a = M.vertexOf b) :
    (vertexSwitch M a b).vertexOf a ≠ (vertexSwitch M a b).vertexOf b ∧
      vertexSwitch (vertexSwitch M a b) a b = M := by
  refine ⟨?_, vertexSwitch_involutive M a b⟩
  intro he
  exact ((vertexSwitch_vertexOf_eq_iff M a b hab).mp he) h

theorem vertexSwitch_merge_inverse_split (a b : Dart E)
    (h : M.vertexOf a ≠ M.vertexOf b) :
    (vertexSwitch M a b).vertexOf a = (vertexSwitch M a b).vertexOf b ∧
      vertexSwitch (vertexSwitch M a b) a b = M := by
  have hab : a ≠ b := fun he => h (congrArg M.vertexOf he)
  exact ⟨(vertexSwitch_vertexOf_eq_iff M a b hab).mpr h,
    vertexSwitch_involutive M a b⟩

omit [Finite E] in
theorem vertexSwitch_split_sector_vertices [Fintype E]
    (a b x : Dart E) (hab : a ≠ b)
    (h : M.rotation.SameCycle a b) (hx : M.rotation.SameCycle a x) :
    ((vertexSwitch M a b).vertexOf b =
        (vertexSwitch M a b).vertexOf (M.rotation x) ↔
      x ∈ sectorBetween M.rotation a b h) ∧
    ((vertexSwitch M a b).vertexOf a =
        (vertexSwitch M a b).vertexOf (M.rotation x) ↔
      x ∈ sectorBetween M.rotation b a h.symm) := by
  simp only [RotationMap.vertexOf_eq_iff]
  exact swapSuccessors_split_sector_partition M.rotation a b x hab h hx

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section FaceSwitch

variable {E : Type u} [DecidableEq E] (M : RotationMap E)

theorem vertexSwitch_facePerm (a b : Dart E) :
    (vertexSwitch M a b).facePerm =
      swapSuccessors M.facePerm (Dart.reverse a) (Dart.reverse b) := by
  apply Equiv.ext
  intro d
  classical
  by_cases ha : d = Dart.reverse a
  · subst d
    simp [RotationMap.facePerm_apply]
  · by_cases hb : d = Dart.reverse b
    · subst d
      simp [RotationMap.facePerm_apply]
    · have hda : Dart.reverse d ≠ a := by
        intro he
        apply ha
        simpa using congrArg (fun x => Dart.reverse x) he
      have hdb : Dart.reverse d ≠ b := by
        intro he
        apply hb
        simpa using congrArg (fun x => Dart.reverse x) he
      rw [RotationMap.facePerm_apply, vertexSwitch_rotation_other M a b _ hda hdb,
        swapSuccessors_other M.facePerm _ _ d ha hb, RotationMap.facePerm_apply]

theorem vertexSwitch_dual (a b : Dart E) :
    (vertexSwitch M a b).dual =
      vertexSwitch M.dual (Dart.reverse a) (Dart.reverse b) := by
  change RotationMap.mk (vertexSwitch M a b).facePerm =
    RotationMap.mk (swapSuccessors M.facePerm (Dart.reverse a) (Dart.reverse b))
  rw [vertexSwitch_facePerm]

variable [Finite E]

theorem vertexSwitch_face_split_card (a b : Dart E)
    (hab : a ≠ b)
    (h : M.faceOf (Dart.reverse a) = M.faceOf (Dart.reverse b)) :
    Nat.card (vertexSwitch M a b).Face = Nat.card M.Face + 1 := by
  have hr : Dart.reverse a ≠ Dart.reverse b :=
    fun he => hab (Dart.reverse.injective he)
  have hc := orbitCount_swap_split M.facePerm (Dart.reverse a) (Dart.reverse b)
    hr ((M.faceOf_eq_iff _ _).mp h)
  change orbitCount (vertexSwitch M a b).facePerm = orbitCount M.facePerm + 1
  rw [vertexSwitch_facePerm]
  exact hc

theorem vertexSwitch_face_merge_card (a b : Dart E)
    (h : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b)) :
    Nat.card (vertexSwitch M a b).Face + 1 = Nat.card M.Face := by
  have hc := orbitCount_swap_merge M.facePerm (Dart.reverse a) (Dart.reverse b)
    (fun he => h ((M.faceOf_eq_iff _ _).mpr he))
  change orbitCount (vertexSwitch M a b).facePerm + 1 = orbitCount M.facePerm
  rw [vertexSwitch_facePerm]
  exact hc

end FaceSwitch

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section AugmentedWalk

variable {E : Type u} [DecidableEq E] (M : RotationMap E)

def AugmentedMove (a b : Dart E) (x y : Dart E) : Prop :=
  Theorie.RelationalSurgery.AugmentedMove M.Move a b x y

def AugmentedWalk (a b : Dart E) : Dart E → Dart E → Prop :=
  Theorie.RelationalSurgery.AugmentedWalk M.Move a b

omit [DecidableEq E] in
theorem augmentedWalk_of_walk (a b : Dart E) {x y : Dart E}
    (h : M.Walk x y) : AugmentedWalk M a b x y :=
  Theorie.RelationalSurgery.augmentedWalk_of_walk M.Move a b h

theorem augmentedWalk_switch_move (a b x y : Dart E)
    (h : (vertexSwitch M a b).Move x y) :
    AugmentedWalk M a b x y := by
  rcases h with hr | hr
  · subst y
    by_cases ha : x = a
    · subst x
      rw [vertexSwitch_rotation_left]
      have hh : AugmentedWalk M a b a b :=
        Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact hh.tail (Or.inl (Or.inl rfl))
    · by_cases hb : x = b
      · subst x
        rw [vertexSwitch_rotation_right]
        have hh : AugmentedWalk M a b b a :=
          Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
        exact hh.tail (Or.inl (Or.inl rfl))
      · rw [vertexSwitch_rotation_other M a b x ha hb]
        exact Relation.ReflTransGen.single (Or.inl (Or.inl rfl))
  · exact Relation.ReflTransGen.single (Or.inl (Or.inr hr))

theorem augmentedWalk_switch_forward (a b : Dart E) {x y : Dart E}
    (h : AugmentedWalk (vertexSwitch M a b) a b x y) :
    AugmentedWalk M a b x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih =>
    rcases hm with hm | hm
    · exact ih.trans (augmentedWalk_switch_move M a b _ _ hm)
    · exact ih.tail (Or.inr hm)

theorem augmentedWalk_switch_iff (a b x y : Dart E) :
    AugmentedWalk (vertexSwitch M a b) a b x y ↔
      AugmentedWalk M a b x y := by
  constructor
  · exact augmentedWalk_switch_forward M a b
  · intro h
    have he := augmentedWalk_switch_forward (vertexSwitch M a b) a b (x := x) (y := y)
    rw [vertexSwitch_involutive] at he
    exact he h

end AugmentedWalk

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section AugmentedComponents

variable {E : Type u} [Finite E] (M : RotationMap E)

theorem augmentedWalk_iff (a b x y : Dart E) :
    AugmentedWalk M a b x y ↔
      M.Walk x y ∨
        (M.Walk x a ∧ M.Walk b y) ∨
        (M.Walk x b ∧ M.Walk a y) :=
  Theorie.RelationalSurgery.augmentedWalk_iff M.Move (fun h => walk_symm M h) a b x y

theorem augmentedWalk_eq_walk_of_walk (a b : Dart E)
    (hab : M.Walk a b) (x y : Dart E) :
    AugmentedWalk M a b x y ↔ M.Walk x y :=
  Theorie.RelationalSurgery.augmentedWalk_eq_walk_of_walk M.Move (fun h => walk_symm M h) a b hab x y

end AugmentedComponents

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section SwitchComponents

variable {E : Type u} [Finite E] [DecidableEq E] (M : RotationMap E)

theorem vertexSwitch_walk_iff_of_joined (a b x y : Dart E)
    (h₁ : M.Walk a b) (h₂ : (vertexSwitch M a b).Walk a b) :
    (vertexSwitch M a b).Walk x y ↔ M.Walk x y := by
  rw [← augmentedWalk_eq_walk_of_walk (vertexSwitch M a b) a b h₂ x y,
    augmentedWalk_switch_iff M a b x y,
    augmentedWalk_eq_walk_of_walk M a b h₁ x y]

theorem vertexSwitch_avoids_forward (a b x : Dart E)
    (ha : ¬ M.Walk x a) (hb : ¬ M.Walk x b) :
    ¬ (vertexSwitch M a b).Walk x a ∧
      ¬ (vertexSwitch M a b).Walk x b := by
  constructor
  · intro h
    have he := (augmentedWalk_switch_iff M a b x a).mp
      (augmentedWalk_of_walk (vertexSwitch M a b) a b h)
    rcases (augmentedWalk_iff M a b x a).mp he with hw | ⟨hw, _⟩ | ⟨hw, _⟩
    · exact ha hw
    · exact ha hw
    · exact hb hw
  · intro h
    have he := (augmentedWalk_switch_iff M a b x b).mp
      (augmentedWalk_of_walk (vertexSwitch M a b) a b h)
    rcases (augmentedWalk_iff M a b x b).mp he with hw | ⟨hw, _⟩ | ⟨hw, _⟩
    · exact hb hw
    · exact ha hw
    · exact hb hw

theorem vertexSwitch_avoids_iff (a b x : Dart E) :
    (¬ (vertexSwitch M a b).Walk x a ∧ ¬ (vertexSwitch M a b).Walk x b) ↔
      (¬ M.Walk x a ∧ ¬ M.Walk x b) := by
  constructor
  · intro h
    have he := vertexSwitch_avoids_forward (vertexSwitch M a b) a b x h.1 h.2
    rwa [vertexSwitch_involutive] at he
  · intro h
    exact vertexSwitch_avoids_forward M a b x h.1 h.2

theorem vertexSwitch_unaffected_walk_iff (a b x y : Dart E)
    (ha : ¬ M.Walk x a) (hb : ¬ M.Walk x b) :
    (vertexSwitch M a b).Walk x y ↔ M.Walk x y := by
  constructor
  · intro h
    have he := (augmentedWalk_switch_iff M a b x y).mp
      (augmentedWalk_of_walk (vertexSwitch M a b) a b h)
    rcases (augmentedWalk_iff M a b x y).mp he with hw | ⟨hw, _⟩ | ⟨hw, _⟩
    · exact hw
    · exact False.elim (ha hw)
    · exact False.elim (hb hw)
  · intro h
    have hh := vertexSwitch_avoids_forward M a b x ha hb
    have he := (augmentedWalk_switch_iff M a b x y).mpr
      (augmentedWalk_of_walk M a b h)
    rcases (augmentedWalk_iff (vertexSwitch M a b) a b x y).mp he with hw | ⟨hw, _⟩ | ⟨hw, _⟩
    · exact hw
    · exact False.elim (hh.1 hw)
    · exact False.elim (hh.2 hw)

end SwitchComponents

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ComponentTransport

variable {E : Type u} [Finite E] (M : RotationMap E)

def UnaffectedComponent (a b : Dart E) :=
  {c : Component M // c ≠ componentOf M a ∧ c ≠ componentOf M b}

theorem unaffectedComponent_classOf_iff (a b x : Dart E) :
    (componentOf M x ≠ componentOf M a ∧ componentOf M x ≠ componentOf M b) ↔
      (¬ M.Walk x a ∧ ¬ M.Walk x b) := by
  simp only [ne_eq, componentOf_eq_iff]

variable [DecidableEq E]

theorem vertexSwitch_walk_joined_of_distinct (a b : Dart E)
    (h : ¬ M.Walk a b) :
    (vertexSwitch M a b).Walk a b := by
  have hc : ¬ M.rotation.SameCycle a b :=
    fun he => h (M.walk_of_sameCycle he)
  exact (vertexSwitch M a b).walk_of_sameCycle
    (swapSuccessors_merge_sameCycle M.rotation a b hc)

theorem vertexSwitch_walk_iff_of_distinct (a b x y : Dart E)
    (h : ¬ M.Walk a b) :
    (vertexSwitch M a b).Walk x y ↔ AugmentedWalk M a b x y := by
  rw [← augmentedWalk_switch_iff M a b x y]
  exact (augmentedWalk_eq_walk_of_walk (vertexSwitch M a b) a b
    (vertexSwitch_walk_joined_of_distinct M a b h) x y).symm

def unaffectedComponentForward (a b : Dart E) (x : Dart E)
    (hx : componentOf M x ≠ componentOf M a ∧ componentOf M x ≠ componentOf M b) :
    UnaffectedComponent (vertexSwitch M a b) a b :=
  ⟨componentOf (vertexSwitch M a b) x,
    (unaffectedComponent_classOf_iff (vertexSwitch M a b) a b x).mpr
      ((vertexSwitch_avoids_iff M a b x).mpr
        ((unaffectedComponent_classOf_iff M a b x).mp hx))⟩

theorem unaffectedComponentForward_eq_iff (a b x y : Dart E)
    (hx : componentOf M x ≠ componentOf M a ∧ componentOf M x ≠ componentOf M b)
    (hy : componentOf M y ≠ componentOf M a ∧ componentOf M y ≠ componentOf M b) :
    unaffectedComponentForward M a b x hx = unaffectedComponentForward M a b y hy ↔
      componentOf M x = componentOf M y := by
  have hh := (unaffectedComponent_classOf_iff M a b x).mp hx
  constructor
  · intro h
    have he := (componentOf_eq_iff (vertexSwitch M a b) x y).mp
      (congrArg Subtype.val h)
    exact (componentOf_eq_iff M x y).mpr
      ((vertexSwitch_unaffected_walk_iff M a b x y hh.1 hh.2).mp he)
  · intro h
    apply Subtype.ext
    exact (componentOf_eq_iff (vertexSwitch M a b) x y).mpr
      ((vertexSwitch_unaffected_walk_iff M a b x y hh.1 hh.2).mpr
        ((componentOf_eq_iff M x y).mp h))

end ComponentTransport

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ComponentEquivalence

variable {E : Type u} [Finite E] [DecidableEq E] (M : RotationMap E)

noncomputable def unaffectedComponentRep (a b : Dart E)
    (c : UnaffectedComponent M a b) : Dart E :=
  Classical.choose (componentOf_surjective M c.val)

omit [DecidableEq E] in
theorem unaffectedComponentRep_spec (a b : Dart E)
    (c : UnaffectedComponent M a b) :
    componentOf M (unaffectedComponentRep M a b c) = c.val :=
  Classical.choose_spec (componentOf_surjective M c.val)

omit [DecidableEq E] in
theorem unaffectedComponentRep_avoids (a b : Dart E)
    (c : UnaffectedComponent M a b) :
    componentOf M (unaffectedComponentRep M a b c) ≠ componentOf M a ∧
      componentOf M (unaffectedComponentRep M a b c) ≠ componentOf M b := by
  rw [unaffectedComponentRep_spec]
  exact c.property

noncomputable def unaffectedComponentMap (a b : Dart E)
    (c : UnaffectedComponent M a b) :
    UnaffectedComponent (vertexSwitch M a b) a b :=
  unaffectedComponentForward M a b (unaffectedComponentRep M a b c)
    (unaffectedComponentRep_avoids M a b c)

theorem unaffectedComponentMap_injective (a b : Dart E) :
    Function.Injective (unaffectedComponentMap M a b) := by
  intro c d h
  have he := (unaffectedComponentForward_eq_iff M a b
    (unaffectedComponentRep M a b c) (unaffectedComponentRep M a b d)
    (unaffectedComponentRep_avoids M a b c)
    (unaffectedComponentRep_avoids M a b d)).mp h
  rw [unaffectedComponentRep_spec, unaffectedComponentRep_spec] at he
  exact Subtype.ext he

theorem unaffectedComponentMap_surjective (a b : Dart E) :
    Function.Surjective (unaffectedComponentMap M a b) := by
  intro c
  obtain ⟨x, hx⟩ := componentOf_surjective (vertexSwitch M a b) c.val
  have hh := c.property
  rw [← hx] at hh
  have ht := (unaffectedComponent_classOf_iff (vertexSwitch M a b) a b x).mp hh
  have hs := (unaffectedComponent_classOf_iff M a b x).mpr
    ((vertexSwitch_avoids_iff M a b x).mp ht)
  let d : UnaffectedComponent M a b := ⟨componentOf M x, hs⟩
  refine ⟨d, ?_⟩
  have he : unaffectedComponentMap M a b d =
      unaffectedComponentForward M a b x hs := by
    apply (unaffectedComponentForward_eq_iff M a b _ _ _ _).mpr
    exact unaffectedComponentRep_spec M a b d
  exact he.trans (Subtype.ext hx)

noncomputable def unaffectedComponentEquiv (a b : Dart E) :
    UnaffectedComponent M a b ≃ UnaffectedComponent (vertexSwitch M a b) a b := by
  let X := {x : Dart E // componentOf M x ≠ componentOf M a ∧ componentOf M x ≠ componentOf M b}
  let f : X → UnaffectedComponent M a b := fun x => ⟨componentOf M x.val, x.property⟩
  let g : X → UnaffectedComponent (vertexSwitch M a b) a b := fun x => unaffectedComponentForward M a b x.val x.property
  have hf : Function.Surjective f := by
    intro c
    refine ⟨⟨unaffectedComponentRep M a b c, unaffectedComponentRep_avoids M a b c⟩, ?_⟩
    exact Subtype.ext (unaffectedComponentRep_spec M a b c)
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨d, hd⟩ := unaffectedComponentMap_surjective M a b c
    exact ⟨⟨unaffectedComponentRep M a b d, unaffectedComponentRep_avoids M a b d⟩, hd⟩
  apply Theorie.RelationalSurgery.labelTransport f g hf hg
  intro x y
  exact Subtype.ext_iff.trans (unaffectedComponentForward_eq_iff M a b x.val y.val x.property y.property).symm

theorem card_unaffectedComponent_eq (a b : Dart E) :
    Nat.card (UnaffectedComponent M a b) =
      Nat.card (UnaffectedComponent (vertexSwitch M a b) a b) :=
  Nat.card_congr (unaffectedComponentEquiv M a b)

end ComponentEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ComponentVariation

variable {E : Type u} [Finite E] (M : RotationMap E)

theorem componentCount_of_joined (a b : Dart E)
    (h : M.Walk a b) :
    Nat.card (UnaffectedComponent M a b) + 1 = componentCount M := by
  have he := (componentOf_eq_iff M a b).mpr h
  unfold UnaffectedComponent componentCount
  rw [← he]
  exact natCard_remove_two_equal (componentOf M a) (componentOf M a) rfl

theorem componentCount_of_separated (a b : Dart E)
    (h : ¬ M.Walk a b) :
    Nat.card (UnaffectedComponent M a b) + 2 = componentCount M := by
  have he : componentOf M a ≠ componentOf M b :=
    fun hh => h ((componentOf_eq_iff M a b).mp hh)
  unfold UnaffectedComponent componentCount
  exact natCard_remove_two_distinct (componentOf M a) (componentOf M b) he

variable [DecidableEq E]

theorem vertexSwitch_component_merge (a b : Dart E)
    (h : ¬ M.Walk a b) :
    componentCount (vertexSwitch M a b) + 1 = componentCount M := by
  have h₁ := componentCount_of_separated M a b h
  have h₂ := componentCount_of_joined (vertexSwitch M a b) a b
    (vertexSwitch_walk_joined_of_distinct M a b h)
  have h₃ := card_unaffectedComponent_eq M a b
  omega

theorem vertexSwitch_component_split (a b : Dart E)
    (h : ¬ (vertexSwitch M a b).Walk a b) :
    componentCount (vertexSwitch M a b) = componentCount M + 1 := by
  have he := vertexSwitch_component_merge (vertexSwitch M a b) a b h
  rw [vertexSwitch_involutive] at he
  exact he.symm

theorem vertexSwitch_component_unchanged (a b : Dart E)
    (h₁ : M.Walk a b) (h₂ : (vertexSwitch M a b).Walk a b) :
    componentCount (vertexSwitch M a b) = componentCount M := by
  have ha := componentCount_of_joined M a b h₁
  have hb := componentCount_of_joined (vertexSwitch M a b) a b h₂
  have hc := card_unaffectedComponent_eq M a b
  omega

end ComponentVariation

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section SplitConsequences

variable {E : Type u} [Finite E] [DecidableEq E] (M : RotationMap E)

theorem vertexSwitch_walk_joined_of_distinct_faces (a b : Dart E)
    (h : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b)) :
    (vertexSwitch M a b).Walk a b := by
  have hd : ¬ M.dual.rotation.SameCycle (Dart.reverse a) (Dart.reverse b) :=
    fun he => h ((M.faceOf_eq_iff _ _).mpr he)
  have hw := (vertexSwitch M.dual (Dart.reverse a) (Dart.reverse b)).walk_of_sameCycle
    (swapSuccessors_merge_sameCycle M.dual.rotation (Dart.reverse a) (Dart.reverse b) hd)
  rw [← vertexSwitch_dual M a b] at hw
  have hp := ((vertexSwitch M a b).dual_walk_iff (Dart.reverse a) (Dart.reverse b)).mp hw
  have ha := (vertexSwitch M a b).walk_reverse a
  have hb := (vertexSwitch M a b).walk_reverse (Dart.reverse b)
  rw [Dart.reverse_reverse] at hb
  exact ha.trans (hp.trans hb)

theorem vertexSwitch_split_component_of_distinct_faces (a b : Dart E)
    (hv : M.vertexOf a = M.vertexOf b)
    (hf : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b)) :
    componentCount (vertexSwitch M a b) = componentCount M := by
  exact vertexSwitch_component_unchanged M a b
    (M.walk_of_vertexOf_eq hv)
    (vertexSwitch_walk_joined_of_distinct_faces M a b hf)

theorem vertexSwitch_split_euler_of_distinct_faces (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b)
    (hf : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b)) :
    (vertexSwitch M a b).eulerCharacteristic = M.eulerCharacteristic := by
  have h₁ := vertexSwitch_split_card M a b hab hv
  have h₂ := vertexSwitch_face_merge_card M a b hf
  unfold RotationMap.eulerCharacteristic
  omega

theorem vertexSwitch_split_euler_of_same_face (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b)
    (hf : M.faceOf (Dart.reverse a) = M.faceOf (Dart.reverse b)) :
    (vertexSwitch M a b).eulerCharacteristic = M.eulerCharacteristic + 2 := by
  have h₁ := vertexSwitch_split_card M a b hab hv
  have h₂ := vertexSwitch_face_split_card M a b hab hf
  unfold RotationMap.eulerCharacteristic
  omega

theorem vertexSwitch_split_component_cases (a b : Dart E)
    (hv : M.vertexOf a = M.vertexOf b) :
    componentCount (vertexSwitch M a b) = componentCount M ∨
      componentCount (vertexSwitch M a b) = componentCount M + 1 := by
  by_cases h : (vertexSwitch M a b).Walk a b
  · exact Or.inl (vertexSwitch_component_unchanged M a b (M.walk_of_vertexOf_eq hv) h)
  · exact Or.inr (vertexSwitch_component_split M a b h)

theorem vertexSwitch_split_disconnect_requires_same_face (a b : Dart E)
    (h : ¬ (vertexSwitch M a b).Walk a b) :
    M.faceOf (Dart.reverse a) = M.faceOf (Dart.reverse b) := by
  by_contra hf
  exact h (vertexSwitch_walk_joined_of_distinct_faces M a b hf)

end SplitConsequences

end Theorie.Reseaux

namespace Theorie.Reseaux

universe u

instance finiteRestrictedEdge {E : Type u} [Finite E] (P : E → Prop) :
    Finite (RestrictedEdge P) := by
  unfold RestrictedEdge
  infer_instance

end Theorie.Reseaux
