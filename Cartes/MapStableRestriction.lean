import Cartes.MapVertexOperations

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section StableRestriction

variable {E : Type u} [Finite E] (M : RotationMap E) (P : E → Prop)

omit [Finite E] in theorem stableEdgeFamily_walk
    (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)
    {a b : Dart E} (hw : M.Walk a b) (ha : P a.1) : P b.1 := by
  induction hw with
  | refl => exact ha
  | tail _ hm ih =>
    rcases hm with hr | hr
    · rw [hr]
      exact hs _ ih
    · rw [hr, Dart.reverse_fst]
      exact ih

theorem stableEdgeFamily_walk_iff
    (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)
    {a b : Dart E} (hw : M.Walk a b) : P a.1 ↔ P b.1 :=
  ⟨stableEdgeFamily_walk M P hs hw,
    stableEdgeFamily_walk M P hs (walk_symm M hw)⟩

theorem stableEdgeFamily_component
    (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)
    (a b : Dart E) (hc : componentOf M a = componentOf M b) :
    P a.1 ↔ P b.1 :=
  stableEdgeFamily_walk_iff M P hs ((componentOf_eq_iff M a b).mp hc)

theorem restrictedMap_rotation_of_stable
    (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)
    (d : Dart (RestrictedEdge P)) :
    restrictedDartInclusion P ((restrictedMap M P).rotation d) =
      M.rotation (restrictedDartInclusion P d) := by
  change (restrictedDartEquiv P ((restrictedMap M P).rotation d)).val = _
  rw [restrictedMap_rotation_transport]
  exact inducedPerm_eq_apply M.rotation (fun z : Dart E => P z.1)
    (restrictedDartEquiv P d) (hs _ (restrictedDartEquiv P d).property)

theorem restrictedMap_facePerm_of_stable
    (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)
    (d : Dart (RestrictedEdge P)) :
    restrictedDartInclusion P ((restrictedMap M P).facePerm d) =
      M.facePerm (restrictedDartInclusion P d) := by
  rw [RotationMap.facePerm_apply, restrictedMap_rotation_of_stable M P hs,
    restrictedDartInclusion_reverse, RotationMap.facePerm_apply]

theorem restrictedMap_walk_forward_of_stable
    (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)
    {a b : Dart (RestrictedEdge P)} (hw : (restrictedMap M P).Walk a b) :
    M.Walk (restrictedDartInclusion P a) (restrictedDartInclusion P b) := by
  induction hw with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih =>
    apply ih.tail
    rcases hm with hr | hr
    · left
      rw [hr, restrictedMap_rotation_of_stable M P hs]
    · right
      rw [hr, restrictedDartInclusion_reverse]

end StableRestriction
section StableRestrictionLift

variable {E : Type u} [Finite E] (M : RotationMap E) (P : E → Prop)

theorem restrictedMap_walk_lift_of_stable
    (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)
    (a : Dart (RestrictedEdge P)) {b : Dart E}
    (hw : M.Walk (restrictedDartInclusion P a) b) :
    ∃ z : Dart (RestrictedEdge P), restrictedDartInclusion P z = b ∧
      (restrictedMap M P).Walk a z := by
  induction hw with
  | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hm ih =>
    obtain ⟨z, hz, hwz⟩ := ih
    rcases hm with hr | hr
    · refine ⟨(restrictedMap M P).rotation z, ?_, hwz.tail (Or.inl rfl)⟩
      rw [restrictedMap_rotation_of_stable M P hs, hz, hr]
    · refine ⟨Dart.reverse z, ?_, hwz.tail (Or.inr rfl)⟩
      rw [restrictedDartInclusion_reverse, hz, hr]

theorem restrictedMap_walk_iff_of_stable
    (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)
    (a b : Dart (RestrictedEdge P)) :
    (restrictedMap M P).Walk a b ↔
      M.Walk (restrictedDartInclusion P a) (restrictedDartInclusion P b) := by
  constructor
  · exact restrictedMap_walk_forward_of_stable M P hs
  · intro hw
    obtain ⟨z, hz, hwz⟩ := restrictedMap_walk_lift_of_stable M P hs a hw
    have he : z = b := restrictedDartInclusion_injective P hz
    exact he ▸ hwz

end StableRestrictionLift
section StableComponentIdentification

variable {E : Type u} [Finite E] (M : RotationMap E) (P : E → Prop)
variable (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)

noncomputable def restrictedComponentInclusion : Component (restrictedMap M P) → Component M :=
  Quotient.lift (fun d => componentOf M (restrictedDartInclusion P d)) (by
    intro a b h
    change (restrictedMap M P).Walk a b at h
    exact (componentOf_eq_iff M _ _).mpr
      (restrictedMap_walk_forward_of_stable M P hs h))

@[simp] theorem restrictedComponentInclusion_componentOf
    (d : Dart (RestrictedEdge P)) :
    restrictedComponentInclusion M P hs (componentOf (restrictedMap M P) d) =
      componentOf M (restrictedDartInclusion P d) := rfl

theorem restrictedComponentInclusion_injective :
    Function.Injective (restrictedComponentInclusion M P hs) := by
  intro c d h
  obtain ⟨a, rfl⟩ := componentOf_surjective (restrictedMap M P) c
  obtain ⟨b, rfl⟩ := componentOf_surjective (restrictedMap M P) d
  simp only [restrictedComponentInclusion_componentOf] at h
  apply (componentOf_eq_iff (restrictedMap M P) a b).mpr
  exact (restrictedMap_walk_iff_of_stable M P hs a b).mpr
    ((componentOf_eq_iff M _ _).mp h)

noncomputable def restrictedComponentDartInclusion (c : Component (restrictedMap M P)) :
    ComponentDart (restrictedMap M P) c →
      ComponentDart M (restrictedComponentInclusion M P hs c) :=
  fun d => ⟨restrictedDartInclusion P d.val, by
    rw [← restrictedComponentInclusion_componentOf M P hs, d.property]⟩

theorem restrictedComponentDartInclusion_bijective
    (c : Component (restrictedMap M P)) :
    Function.Bijective (restrictedComponentDartInclusion M P hs c) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply restrictedDartInclusion_injective P
    have he := congrArg (fun d : ComponentDart M (restrictedComponentInclusion M P hs c) => d.val) h
    exact he
  · intro b
    obtain ⟨a, ha⟩ := componentOf_surjective (restrictedMap M P) c
    have hc : componentOf M (restrictedDartInclusion P a) = componentOf M b.val := by
      rw [← restrictedComponentInclusion_componentOf M P hs, ha, b.property]
    obtain ⟨z, hz, hw⟩ := restrictedMap_walk_lift_of_stable M P hs a
      ((componentOf_eq_iff M _ _).mp hc)
    have hzc : componentOf (restrictedMap M P) z = c :=
      ((componentOf_eq_iff (restrictedMap M P) a z).mpr hw).symm.trans ha
    exact ⟨⟨z, hzc⟩, Subtype.ext hz⟩

noncomputable def restrictedComponentDartEquiv
    (c : Component (restrictedMap M P)) :
    ComponentDart (restrictedMap M P) c ≃
      ComponentDart M (restrictedComponentInclusion M P hs c) :=
  Equiv.ofBijective (restrictedComponentDartInclusion M P hs c)
    (restrictedComponentDartInclusion_bijective M P hs c)

end StableComponentIdentification
section StableComponentIso

variable {E : Type u} [Finite E] (M : RotationMap E) (P : E → Prop)
variable (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1)

noncomputable def restrictedComponentIsoDarts (c : Component (restrictedMap M P)) :
    Dart (ComponentEdge (restrictedMap M P) c) ≃
      Dart (ComponentEdge M (restrictedComponentInclusion M P hs c)) :=
  ((componentDartEquiv (restrictedMap M P) c).trans
    (restrictedComponentDartEquiv M P hs c)).trans
    (componentDartEquiv M (restrictedComponentInclusion M P hs c)).symm

theorem restrictedComponentIsoDarts_inclusion
    (c : Component (restrictedMap M P))
    (d : Dart (ComponentEdge (restrictedMap M P) c)) :
    componentDartInclusion M (restrictedComponentInclusion M P hs c)
      (restrictedComponentIsoDarts M P hs c d) =
      restrictedDartInclusion P (componentDartInclusion (restrictedMap M P) c d) := by
  let e := componentDartEquiv M (restrictedComponentInclusion M P hs c)
  let z := restrictedComponentDartEquiv M P hs c ((componentDartEquiv (restrictedMap M P) c) d)
  have he : e (e.symm z) = z := e.apply_symm_apply z
  exact congrArg (fun w : ComponentDart M (restrictedComponentInclusion M P hs c) => w.val) he

noncomputable def restrictedComponentIso (c : Component (restrictedMap M P)) :
    MapIso (componentMap (restrictedMap M P) c)
      (componentMap M (restrictedComponentInclusion M P hs c)) where
  darts := restrictedComponentIsoDarts M P hs c
  rotation_comm := by
    intro d
    apply componentDartInclusion_injective M (restrictedComponentInclusion M P hs c)
    rw [restrictedComponentIsoDarts_inclusion, componentDartInclusion_rotation,
      restrictedMap_rotation_of_stable M P hs, componentDartInclusion_rotation,
      restrictedComponentIsoDarts_inclusion]
  reverse_comm := by
    intro d
    apply componentDartInclusion_injective M (restrictedComponentInclusion M P hs c)
    rw [restrictedComponentIsoDarts_inclusion, componentDartInclusion_reverse,
      restrictedDartInclusion_reverse, componentDartInclusion_reverse,
      restrictedComponentIsoDarts_inclusion]


end StableComponentIso

end Theorie.Reseaux
