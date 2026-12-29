import Cartes.MapEdgeContraction

/-! # Elementary edge extensions of rotation maps. -/

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section SubdivisionExtension

variable {E : Type u}

abbrev ExtendedEdge (E : Type u) := E ⊕ Unit

def oldDart (d : Dart E) : Dart (ExtendedEdge E) :=
  (Sum.inl d.1, d.2)

def newDart (b : Bool) : Dart (ExtendedEdge E) :=
  (Sum.inr (), b)

def extendedDartEquiv : Dart (ExtendedEdge E) ≃ Dart E ⊕ Bool where
  toFun d := match d.1 with
    | Sum.inl e => Sum.inl (e, d.2)
    | Sum.inr _ => Sum.inr d.2
  invFun d := match d with
    | Sum.inl a => oldDart a
    | Sum.inr b => newDart b
  left_inv := by
    rintro ⟨e, b⟩
    cases e with
    | inl e => rfl
    | inr e => cases e; rfl
  right_inv := by
    intro d
    cases d <;> rfl

@[simp] theorem extendedDartEquiv_old (d : Dart E) :
    extendedDartEquiv (oldDart d) = Sum.inl d := rfl

@[simp] theorem extendedDartEquiv_new (b : Bool) :
    extendedDartEquiv (newDart (E := E) b) = Sum.inr b := rfl

theorem oldDart_injective : Function.Injective (oldDart (E := E)) := by
  intro a b h
  exact Sum.inl.inj (congrArg extendedDartEquiv h)

theorem oldDart_ne_newDart (d : Dart E) (b : Bool) :
    oldDart d ≠ newDart b := by
  intro h
  have hh := congrArg extendedDartEquiv h
  change Sum.inl d = (Sum.inr b : Dart E ⊕ Bool) at hh
  cases hh

@[simp] theorem reverse_oldDart (d : Dart E) :
    Dart.reverse (oldDart d) = oldDart (Dart.reverse d) := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

@[simp] theorem reverse_newDart (b : Bool) :
    Dart.reverse (newDart (E := E) b) = newDart (!b) := by
  cases b <;> rfl

def extendedMap (M : RotationMap E) : RotationMap (ExtendedEdge E) where
  rotation := extendedDartEquiv.symm.permCongr
    (Equiv.Perm.sumCongr M.rotation (1 : Equiv.Perm Bool))

@[simp] theorem extendedMap_rotation_old (M : RotationMap E) (d : Dart E) :
    (extendedMap M).rotation (oldDart d) = oldDart (M.rotation d) := by
  change extendedDartEquiv.symm.permCongr _
    (extendedDartEquiv.symm (Sum.inl d)) = _
  rw [Equiv.permCongr_apply]
  rfl

@[simp] theorem extendedMap_rotation_new (M : RotationMap E) (b : Bool) :
    (extendedMap M).rotation (newDart b) = newDart b := by
  change extendedDartEquiv.symm.permCongr _
    (extendedDartEquiv.symm (Sum.inr b)) = _
  rw [Equiv.permCongr_apply]
  rfl

@[simp] theorem extendedMap_facePerm_old (M : RotationMap E) (d : Dart E) :
    (extendedMap M).facePerm (oldDart d) = oldDart (M.facePerm d) := by
  simp only [RotationMap.facePerm_apply, reverse_oldDart, extendedMap_rotation_old]

@[simp] theorem extendedMap_facePerm_new (M : RotationMap E) (b : Bool) :
    (extendedMap M).facePerm (newDart b) = newDart (!b) := by
  simp only [RotationMap.facePerm_apply, reverse_newDart, extendedMap_rotation_new]

theorem extendedMap_card_edges [Finite E] :
    Nat.card (ExtendedEdge E) = Nat.card E + 1 := by
  rw [Nat.card_sum]
  simp

end SubdivisionExtension

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u v

variable {A : Type u} {B : Type v} [Finite A] [Finite B]


end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section ExtendedMapOrbitCounts

variable {E : Type u} [Finite E]
variable (M : RotationMap E)

omit [Finite E] in theorem extendedMap_facePerm_transport :
    (extendedMap M).facePerm = extendedDartEquiv.symm.permCongr
      (Equiv.Perm.sumCongr M.facePerm boolFlip) := by
  apply Equiv.ext
  intro d
  obtain ⟨a, rfl⟩ := extendedDartEquiv.symm.surjective d
  cases a with
  | inl a =>
    rw [Equiv.permCongr_apply]
    exact extendedMap_facePerm_old M a
  | inr b =>
    rw [Equiv.permCongr_apply]
    change (extendedMap M).facePerm (newDart b) = newDart (boolFlip b)
    rw [extendedMap_facePerm_new, boolFlip_apply]

theorem extendedMap_card_vertices :
    Nat.card (extendedMap M).Vertex = Nat.card M.Vertex + 2 := by
  change orbitCount (extendedDartEquiv.symm.permCongr
    (Equiv.Perm.sumCongr M.rotation (1 : Equiv.Perm Bool))) = orbitCount M.rotation + 2
  unfold orbitCount
  rw [← Nat.card_congr (transportClasses extendedDartEquiv.symm _)]
  change orbitCount (Equiv.Perm.sumCongr M.rotation (1 : Equiv.Perm Bool)) = orbitCount M.rotation + 2
  rw [orbitCount_sumPerm, orbitCount_boolIdentity]

theorem extendedMap_card_faces :
    Nat.card (extendedMap M).Face = Nat.card M.Face + 1 := by
  change orbitCount (extendedMap M).facePerm = orbitCount M.facePerm + 1
  rw [extendedMap_facePerm_transport]
  unfold orbitCount
  rw [← Nat.card_congr (transportClasses extendedDartEquiv.symm _)]
  change orbitCount (Equiv.Perm.sumCongr M.facePerm boolFlip) = orbitCount M.facePerm + 1
  rw [orbitCount_sumPerm, orbitCount_boolFlip]

end ExtendedMapOrbitCounts

end Theorie.Reseaux


namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ExtendedMapWalks

variable {E : Type u}
variable (M : RotationMap E)

theorem extendedMap_walk_old_forward {a b : Dart E} (h : M.Walk a b) :
    (extendedMap M).Walk (oldDart a) (oldDart b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
    apply Relation.ReflTransGen.tail ih
    rcases hyz with hr | hr
    · exact Or.inl (by rw [extendedMap_rotation_old, hr])
    · exact Or.inr (by rw [reverse_oldDart, hr])

theorem extendedMap_walk_old_lift (a : Dart E) {d : Dart (ExtendedEdge E)}
    (h : (extendedMap M).Walk (oldDart a) d) :
    ∃ b : Dart E, d = oldDart b ∧ M.Walk a b := by
  induction h with
  | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
  | tail hxy hyz ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    rcases hyz with hr | hr
    · refine ⟨M.rotation b, hr.trans (extendedMap_rotation_old M b), ?_⟩
      exact Relation.ReflTransGen.tail hb (Or.inl rfl)
    · refine ⟨Dart.reverse b, hr.trans (reverse_oldDart b), ?_⟩
      exact Relation.ReflTransGen.tail hb (Or.inr rfl)

theorem extendedMap_walk_old_iff (a b : Dart E) :
    (extendedMap M).Walk (oldDart a) (oldDart b) ↔ M.Walk a b := by
  constructor
  · intro h
    obtain ⟨c, hc, hw⟩ := extendedMap_walk_old_lift M a h
    have he := oldDart_injective hc
    rw [he]
    exact hw
  · exact extendedMap_walk_old_forward M

theorem extendedMap_walk_old_new_false (a : Dart E) (b : Bool) :
    ¬ (extendedMap M).Walk (oldDart a) (newDart b) := by
  intro h
  obtain ⟨c, hc, _⟩ := extendedMap_walk_old_lift M a h
  exact oldDart_ne_newDart c b hc.symm

theorem extendedMap_walk_new (a b : Bool) :
    (extendedMap M).Walk (newDart a) (newDart b) := by
  cases a <;> cases b
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inr rfl)
  · exact Relation.ReflTransGen.single (Or.inr rfl)
  · exact Relation.ReflTransGen.refl

end ExtendedMapWalks

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ExtendedMapComponents

variable {E : Type u} [Finite E]
variable (M : RotationMap E)

def extendedComponentLabel (d : Dart (ExtendedEdge E)) : Component M ⊕ Unit :=
  Theorie.RelationalSurgery.sumLabel (componentOf M) (fun _ : Bool => ()) (extendedDartEquiv d)

theorem extendedComponentLabel_eq_iff (d f : Dart (ExtendedEdge E)) :
    extendedComponentLabel M d = extendedComponentLabel M f ↔ (extendedMap M).Walk d f := by
  obtain ⟨a, rfl⟩ := extendedDartEquiv.symm.surjective d
  obtain ⟨b, rfl⟩ := extendedDartEquiv.symm.surjective f
  unfold extendedComponentLabel
  simp only [Equiv.apply_symm_apply, Theorie.RelationalSurgery.sumLabel_eq_iff]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change componentOf M a = componentOf M b ↔ _
      rw [componentOf_eq_iff]
      exact (extendedMap_walk_old_iff M a b).symm
    | inr b =>
      exact ⟨False.elim, extendedMap_walk_old_new_false M a b⟩
  | inr a =>
    cases b with
    | inl b =>
      exact ⟨False.elim, fun h => extendedMap_walk_old_new_false M b a (walk_symm (extendedMap M) h)⟩
    | inr b =>
      exact ⟨fun _ => extendedMap_walk_new M a b, fun _ => True.intro⟩

def extendedComponentMap : Component (extendedMap M) → Component M ⊕ Unit :=
  Theorie.RelationalSurgery.quotientLabel (componentSetoid (extendedMap M))
    (extendedComponentLabel M)
    (fun _ _ h => (extendedComponentLabel_eq_iff M _ _).mpr h)

theorem extendedComponentMap_bijective : Function.Bijective (extendedComponentMap M) := by
  apply Theorie.RelationalSurgery.quotientLabel_bijective
  · exact extendedComponentLabel_eq_iff M
  · exact (Theorie.RelationalSurgery.sumLabel_surjective (componentOf M)
      (fun _ : Bool => ()) (componentOf_surjective M)
      (fun q => ⟨false, Subsingleton.elim _ q⟩)).comp extendedDartEquiv.surjective

noncomputable def extendedComponentEquiv : Component (extendedMap M) ≃ Component M ⊕ Unit :=
  Equiv.ofBijective (extendedComponentMap M) (extendedComponentMap_bijective M)

theorem extendedMap_componentCount :
    componentCount (extendedMap M) = componentCount M + 1 := by
  unfold componentCount
  rw [Nat.card_congr (extendedComponentEquiv M), Nat.card_sum]
  simp

theorem extendedMap_euler :
    (extendedMap M).eulerCharacteristic = M.eulerCharacteristic + 2 := by
  unfold RotationMap.eulerCharacteristic
  rw [extendedMap_card_vertices, extendedMap_card_edges, extendedMap_card_faces]
  push_cast
  ring

theorem extendedMap_genus :
    combinatorialGenus (extendedMap M) = combinatorialGenus M := by
  have h₁ := euler_eq_two_components_sub_genus (extendedMap M)
  have h₂ := euler_eq_two_components_sub_genus M
  rw [extendedMap_euler, extendedMap_componentCount] at h₁
  omega

end ExtendedMapComponents

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section PendantInsertion

variable {E : Type u}
variable (M : RotationMap E)

noncomputable def pendantMap (a : Dart E) : RotationMap (ExtendedEdge E) := by
  classical
  exact vertexSwitch (extendedMap M) (oldDart a) (newDart false)

variable [Finite E]

theorem extendedMap_old_new_distinct_components (a : Dart E) (b : Bool) :
    componentOf (extendedMap M) (oldDart a) ≠
      componentOf (extendedMap M) (newDart b) := by
  intro h
  exact extendedMap_walk_old_new_false M a b
    ((componentOf_eq_iff (extendedMap M) _ _).mp h)

theorem extendedMap_old_new_distinct_vertices (a : Dart E) (b : Bool) :
    (extendedMap M).vertexOf (oldDart a) ≠
      (extendedMap M).vertexOf (newDart b) := by
  intro h
  exact extendedMap_walk_old_new_false M a b
    ((extendedMap M).walk_of_vertexOf_eq h)

theorem extendedMap_old_new_distinct_faces (a : Dart E) (b : Bool) :
    (extendedMap M).faceOf (oldDart a) ≠
      (extendedMap M).faceOf (newDart b) := by
  intro h
  have hc := congrArg (faceComponent (extendedMap M)) h
  rw [faceComponent_faceOf, faceComponent_faceOf] at hc
  exact extendedMap_old_new_distinct_components M a b hc

theorem pendantMap_card_vertices (a : Dart E) :
    Nat.card (pendantMap M a).Vertex = Nat.card M.Vertex + 1 := by
  classical
  have h := vertexSwitch_merge_card (extendedMap M) (oldDart a) (newDart false)
    (extendedMap_old_new_distinct_vertices M a false)
  change Nat.card (pendantMap M a).Vertex + 1 = Nat.card (extendedMap M).Vertex at h
  rw [extendedMap_card_vertices] at h
  omega

theorem pendantMap_card_faces (a : Dart E) :
    Nat.card (pendantMap M a).Face = Nat.card M.Face := by
  classical
  have hf : (extendedMap M).faceOf (Dart.reverse (oldDart a)) ≠
      (extendedMap M).faceOf (Dart.reverse (newDart false)) := by
    rw [reverse_oldDart, reverse_newDart]
    exact extendedMap_old_new_distinct_faces M (Dart.reverse a) true
  have h := vertexSwitch_face_merge_card (extendedMap M) (oldDart a) (newDart false) hf
  change Nat.card (pendantMap M a).Face + 1 = Nat.card (extendedMap M).Face at h
  rw [extendedMap_card_faces] at h
  omega

end PendantInsertion

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section PendantInvariants

variable {E : Type u} (M : RotationMap E)

theorem pendantMap_rotation_anchor (a : Dart E) :
    (pendantMap M a).rotation (oldDart a) = newDart false := by
  classical
  unfold pendantMap
  rw [vertexSwitch_rotation_left, extendedMap_rotation_new]

theorem pendantMap_rotation_new_false (a : Dart E) :
    (pendantMap M a).rotation (newDart false) = oldDart (M.rotation a) := by
  classical
  unfold pendantMap
  rw [vertexSwitch_rotation_right, extendedMap_rotation_old]

theorem pendantMap_rotation_old_other (a d : Dart E) (h : d ≠ a) :
    (pendantMap M a).rotation (oldDart d) = oldDart (M.rotation d) := by
  classical
  unfold pendantMap
  rw [vertexSwitch_rotation_other]
  · exact extendedMap_rotation_old M d
  · intro he; exact h (oldDart_injective he)
  · exact oldDart_ne_newDart d false

theorem pendantMap_rotation_new_true (a : Dart E) :
    (pendantMap M a).rotation (newDart true) = newDart true := by
  classical
  unfold pendantMap
  rw [vertexSwitch_rotation_other]
  · exact extendedMap_rotation_new M true
  · exact Ne.symm (oldDart_ne_newDart a true)
  · intro h
    have hb := congrArg Prod.snd h
    cases hb

variable [Finite E]

theorem pendantMap_componentCount (a : Dart E) :
    componentCount (pendantMap M a) = componentCount M := by
  classical
  have hn : ¬ (extendedMap M).Walk (oldDart a) (newDart false) :=
    extendedMap_walk_old_new_false M a false
  have h := vertexSwitch_component_merge (extendedMap M) (oldDart a) (newDart false) hn
  change componentCount (pendantMap M a) + 1 = componentCount (extendedMap M) at h
  rw [extendedMap_componentCount] at h
  omega

theorem pendantMap_euler (a : Dart E) :
    (pendantMap M a).eulerCharacteristic = M.eulerCharacteristic := by
  unfold RotationMap.eulerCharacteristic
  rw [pendantMap_card_vertices, pendantMap_card_faces, extendedMap_card_edges]
  push_cast
  ring

theorem pendantMap_genus (a : Dart E) :
    combinatorialGenus (pendantMap M a) = combinatorialGenus M := by
  have h₁ := euler_eq_two_components_sub_genus (pendantMap M a)
  have h₂ := euler_eq_two_components_sub_genus M
  rw [pendantMap_euler, pendantMap_componentCount] at h₁
  omega

end PendantInvariants

end Theorie.Reseaux
