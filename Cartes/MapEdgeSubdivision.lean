import Cartes.MapEdgeExtension

/-! # Edge subdivision of rotation maps. -/

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivision

variable {E : Type u} (M : RotationMap E)

noncomputable def subdivisionSwap (a : Dart E) : Equiv.Perm (Dart (ExtendedEdge E)) := by
  classical
  exact Equiv.swap (oldDart a) (newDart false)

noncomputable def subdivisionRelocatedMap (a : Dart E) : RotationMap (ExtendedEdge E) where
  rotation := (subdivisionSwap a).permCongr (extendedMap M).rotation

noncomputable def subdivideEdge (a : Dart E) : RotationMap (ExtendedEdge E) := by
  classical
  exact vertexSwitch (subdivisionRelocatedMap M a) (oldDart a) (newDart true)

theorem subdivisionSwap_old_anchor (a : Dart E) :
    subdivisionSwap a (oldDart a) = newDart false := by
  classical
  exact Equiv.swap_apply_left _ _

theorem subdivisionSwap_new_false (a : Dart E) :
    subdivisionSwap a (newDart false) = oldDart a := by
  classical
  exact Equiv.swap_apply_right _ _

theorem subdivisionSwap_old_other (a d : Dart E) (h : d ≠ a) :
    subdivisionSwap a (oldDart d) = oldDart d := by
  classical
  unfold subdivisionSwap
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he; exact h (oldDart_injective he)
  · exact oldDart_ne_newDart d false

theorem subdivisionSwap_new_true (a : Dart E) :
    subdivisionSwap a (newDart true) = newDart true := by
  classical
  unfold subdivisionSwap
  apply Equiv.swap_apply_of_ne_of_ne
  · exact Ne.symm (oldDart_ne_newDart a true)
  · intro h
    have hb := congrArg Prod.snd h
    cases hb

theorem subdivisionRelocatedMap_rotation_anchor (a : Dart E) :
    (subdivisionRelocatedMap M a).rotation (oldDart a) = oldDart a := by
  have h := permCongr_apply_image (subdivisionSwap a) (extendedMap M).rotation (newDart false)
  rw [extendedMap_rotation_new, subdivisionSwap_new_false] at h
  exact h

theorem subdivisionRelocatedMap_rotation_new_true (a : Dart E) :
    (subdivisionRelocatedMap M a).rotation (newDart true) = newDart true := by
  have h := permCongr_apply_image (subdivisionSwap a) (extendedMap M).rotation (newDart true)
  rw [extendedMap_rotation_new, subdivisionSwap_new_true] at h
  exact h

theorem subdivideEdge_rotation_middle_old (a : Dart E) :
    (subdivideEdge M a).rotation (oldDart a) = newDart true := by
  classical
  unfold subdivideEdge
  rw [vertexSwitch_rotation_left, subdivisionRelocatedMap_rotation_new_true]

theorem subdivideEdge_rotation_middle_new (a : Dart E) :
    (subdivideEdge M a).rotation (newDart true) = oldDart a := by
  classical
  unfold subdivideEdge
  rw [vertexSwitch_rotation_right, subdivisionRelocatedMap_rotation_anchor]

end EdgeSubdivision

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivisionStructure

variable {E : Type u} (M : RotationMap E)

noncomputable def subdivisionOldDart (a d : Dart E) : Dart (ExtendedEdge E) :=
  subdivisionSwap a (oldDart d)

theorem subdivisionOldDart_injective (a : Dart E) :
    Function.Injective (subdivisionOldDart a) :=
  (subdivisionSwap a).injective.comp oldDart_injective

theorem subdivisionOldDart_ne_middle_old (a d : Dart E) :
    subdivisionOldDart a d ≠ oldDart a := by
  intro h
  unfold subdivisionOldDart at h
  rw [← subdivisionSwap_new_false a] at h
  exact oldDart_ne_newDart d false ((subdivisionSwap a).injective h)

theorem subdivisionOldDart_ne_middle_new (a d : Dart E) :
    subdivisionOldDart a d ≠ newDart true := by
  intro h
  unfold subdivisionOldDart at h
  rw [← subdivisionSwap_new_true a] at h
  exact oldDart_ne_newDart d true ((subdivisionSwap a).injective h)

theorem subdivisionRelocatedMap_rotation_old (a d : Dart E) :
    (subdivisionRelocatedMap M a).rotation (subdivisionOldDart a d) =
      subdivisionOldDart a (M.rotation d) := by
  have h := permCongr_apply_image (subdivisionSwap a) (extendedMap M).rotation (oldDart d)
  rw [extendedMap_rotation_old] at h
  exact h

theorem subdivideEdge_rotation_old (a d : Dart E) :
    (subdivideEdge M a).rotation (subdivisionOldDart a d) =
      subdivisionOldDart a (M.rotation d) := by
  classical
  unfold subdivideEdge
  rw [vertexSwitch_rotation_other]
  · exact subdivisionRelocatedMap_rotation_old M a d
  · exact subdivisionOldDart_ne_middle_old a d
  · exact subdivisionOldDart_ne_middle_new a d

theorem subdivideEdge_middle_pow (a : Dart E) (n : ℕ) :
    ((subdivideEdge M a).rotation ^ n) (oldDart a) = oldDart a ∨
      ((subdivideEdge M a).rotation ^ n) (oldDart a) = newDart true := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with h | h
    · right; rw [h, subdivideEdge_rotation_middle_old]
    · left; rw [h, subdivideEdge_rotation_middle_new]

variable [Finite E]

theorem subdivideEdge_middle_orbit (a : Dart E) (d : Dart (ExtendedEdge E)) :
    (subdivideEdge M a).rotation.SameCycle (oldDart a) d ↔
      d = oldDart a ∨ d = newDart true := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    exact subdivideEdge_middle_pow M a n
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simpa only [zpow_one] using subdivideEdge_rotation_middle_old M a⟩

end EdgeSubdivisionStructure

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivisionVertexCounts

variable {E : Type u} [Finite E] (M : RotationMap E)

theorem subdivideEdge_middle_degree (a : Dart E) :
    vertexDegree (subdivideEdge M a) ((subdivideEdge M a).vertexOf (oldDart a)) = 2 := by
  classical
  let T := {d : Dart (ExtendedEdge E) // (subdivideEdge M a).vertexOf d = (subdivideEdge M a).vertexOf (oldDart a)}
  have hc (d : Dart (ExtendedEdge E)) :
      (subdivideEdge M a).vertexOf d = (subdivideEdge M a).vertexOf (oldDart a) ↔
        d = oldDart a ∨ d = newDart true := by
    rw [eq_comm, RotationMap.vertexOf_eq_iff, subdivideEdge_middle_orbit]
  let f : Bool → T := fun b => if b then
    ⟨newDart true, (hc _).mpr (Or.inr rfl)⟩ else
    ⟨oldDart a, (hc _).mpr (Or.inl rfl)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      cases b <;> cases c
      · rfl
      · exact False.elim (oldDart_ne_newDart a true (congrArg Subtype.val h))
      · exact False.elim (oldDart_ne_newDart a true (congrArg Subtype.val h).symm)
      · rfl
    · intro d
      rcases (hc d.val).mp d.property with h | h
      · exact ⟨false, Subtype.ext h.symm⟩
      · exact ⟨true, Subtype.ext h.symm⟩
  change Nat.card T = 2
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
  decide

theorem subdivisionRelocatedMap_card_vertices (a : Dart E) :
    Nat.card (subdivisionRelocatedMap M a).Vertex = Nat.card M.Vertex + 2 := by
  change Nat.card (PermutationOrbits.Classes ((subdivisionSwap a).permCongr (extendedMap M).rotation)) = _
  rw [← Nat.card_congr (transportClasses (subdivisionSwap a) (extendedMap M).rotation)]
  exact extendedMap_card_vertices M

omit [Finite E] in theorem subdivisionRelocatedMap_distinct_middle_vertices (a : Dart E) :
    (subdivisionRelocatedMap M a).vertexOf (oldDart a) ≠
      (subdivisionRelocatedMap M a).vertexOf (newDart true) := by
  intro h
  have hc := (RotationMap.vertexOf_eq_iff _ _ _).mp h
  have he := hc.eq_of_left (subdivisionRelocatedMap_rotation_anchor M a)
  exact oldDart_ne_newDart a true he

theorem subdivideEdge_card_vertices (a : Dart E) :
    Nat.card (subdivideEdge M a).Vertex = Nat.card M.Vertex + 1 := by
  classical
  have h := vertexSwitch_merge_card (subdivisionRelocatedMap M a) (oldDart a) (newDart true)
    (subdivisionRelocatedMap_distinct_middle_vertices M a)
  change Nat.card (subdivideEdge M a).Vertex + 1 = Nat.card (subdivisionRelocatedMap M a).Vertex at h
  rw [subdivisionRelocatedMap_card_vertices] at h
  omega

end EdgeSubdivisionVertexCounts

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivisionFaces

variable {E : Type u} (M : RotationMap E)

theorem subdivisionOldDart_anchor (a : Dart E) :
    subdivisionOldDart a a = newDart false :=
  subdivisionSwap_old_anchor a

theorem subdivisionOldDart_other (a d : Dart E) (h : d ≠ a) :
    subdivisionOldDart a d = oldDart d :=
  subdivisionSwap_old_other a d h

theorem subdivideEdge_facePerm_reverse_anchor (a : Dart E) :
    (subdivideEdge M a).facePerm (oldDart (Dart.reverse a)) = newDart true := by
  rw [RotationMap.facePerm_apply, reverse_oldDart, Dart.reverse_reverse]
  exact subdivideEdge_rotation_middle_old M a

theorem subdivideEdge_facePerm_new_false (a : Dart E) :
    (subdivideEdge M a).facePerm (newDart false) = oldDart a := by
  rw [RotationMap.facePerm_apply, reverse_newDart]
  exact subdivideEdge_rotation_middle_new M a

theorem subdivideEdge_facePerm_new_true (a : Dart E) :
    (subdivideEdge M a).facePerm (newDart true) = subdivisionOldDart a (M.rotation a) := by
  rw [RotationMap.facePerm_apply, reverse_newDart]
  change (subdivideEdge M a).rotation (newDart false) = _
  rw [← subdivisionOldDart_anchor a]
  exact subdivideEdge_rotation_old M a a

theorem subdivideEdge_facePerm_old_other (a d : Dart E) (h : Dart.reverse d ≠ a) :
    (subdivideEdge M a).facePerm (oldDart d) = subdivisionOldDart a (M.facePerm d) := by
  rw [RotationMap.facePerm_apply, reverse_oldDart, ← subdivisionOldDart_other a (Dart.reverse d) h]
  exact subdivideEdge_rotation_old M a (Dart.reverse d)

end EdgeSubdivisionFaces

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivisionFaceReturn

variable {E : Type u} (M : RotationMap E)

def subdivisionRetained (d : Dart (ExtendedEdge E)) : Prop :=
  d ∈ Set.range (oldDart : Dart E → Dart (ExtendedEdge E))

theorem subdivisionRetained_old (d : Dart E) :
    subdivisionRetained (oldDart d) := ⟨d, rfl⟩

theorem subdivisionRetained_not_new (b : Bool) :
    ¬ subdivisionRetained (newDart (E := E) b) := by
  rintro ⟨d, hd⟩
  exact oldDart_ne_newDart d b hd

theorem subdivideEdge_facePerm_old_regular (a d : Dart E)
    (h₁ : Dart.reverse d ≠ a) (h₂ : M.facePerm d ≠ a) :
    (subdivideEdge M a).facePerm (oldDart d) = oldDart (M.facePerm d) := by
  rw [subdivideEdge_facePerm_old_other M a d h₁, subdivisionOldDart_other a _ h₂]

theorem subdivideEdge_facePerm_old_insert (a d : Dart E)
    (h₁ : Dart.reverse d ≠ a) (h₂ : M.facePerm d = a) :
    (subdivideEdge M a).facePerm (oldDart d) = newDart false := by
  rw [subdivideEdge_facePerm_old_other M a d h₁, h₂, subdivisionOldDart_anchor]

theorem subdivideEdge_facePerm_new_true_regular (a : Dart E)
    (h : M.rotation a ≠ a) :
    (subdivideEdge M a).facePerm (newDart true) = oldDart (M.rotation a) := by
  rw [subdivideEdge_facePerm_new_true, subdivisionOldDart_other a _ h]

theorem subdivideEdge_facePerm_new_true_insert (a : Dart E)
    (h : M.rotation a = a) :
    (subdivideEdge M a).facePerm (newDart true) = newDart false := by
  rw [subdivideEdge_facePerm_new_true, h, subdivisionOldDart_anchor]

theorem subdivideEdge_face_return_cases (a d : Dart E) :
    let s := (subdivideEdge M a).facePerm
    let x := oldDart d
    let y := oldDart (M.facePerm d)
    s x = y ∨
      (¬ subdivisionRetained (s x) ∧ s (s x) = y) ∨
      (¬ subdivisionRetained (s x) ∧ ¬ subdivisionRetained (s (s x)) ∧ s (s (s x)) = y) := by
  dsimp only
  by_cases h : Dart.reverse d = a
  · have hd : d = Dart.reverse a := by
      rw [← h, Dart.reverse_reverse]
    subst d
    rw [RotationMap.facePerm_reverse, subdivideEdge_facePerm_reverse_anchor]
    by_cases hr : M.rotation a = a
    · right; right
      rw [subdivideEdge_facePerm_new_true_insert M a hr, subdivideEdge_facePerm_new_false, hr]
      exact ⟨subdivisionRetained_not_new true, subdivisionRetained_not_new false, rfl⟩
    · right; left
      rw [subdivideEdge_facePerm_new_true_regular M a hr]
      exact ⟨subdivisionRetained_not_new true, rfl⟩
  · by_cases hf : M.facePerm d = a
    · right; left
      rw [subdivideEdge_facePerm_old_insert M a d h hf, subdivideEdge_facePerm_new_false, hf]
      exact ⟨subdivisionRetained_not_new false, rfl⟩
    · left
      exact subdivideEdge_facePerm_old_regular M a d h hf

end EdgeSubdivisionFaceReturn

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivisionInducedFaces

variable {E : Type u} [Finite E] (M : RotationMap E)

def subdivisionRetainedDart (d : Dart E) : Subtype (@subdivisionRetained E) :=
  Set.rangeFactorization oldDart d

theorem subdivideEdge_inducedFace_apply (a d : Dart E) :
    (inducedPerm (subdivideEdge M a).facePerm subdivisionRetained
      (subdivisionRetainedDart d)).val = oldDart (M.facePerm d) := by
  let s := (subdivideEdge M a).facePerm
  let x := subdivisionRetainedDart d
  let y := oldDart (M.facePerm d)
  let k := firstReturnTime s subdivisionRetained x
  change (s ^ k) x.val = y
  have hp : 0 < k := firstReturnTime_pos s subdivisionRetained x
  have hm : subdivisionRetained ((s ^ k) x.val) :=
    firstReturnTime_mem s subdivisionRetained x
  have hy : subdivisionRetained y := subdivisionRetained_old _
  have hc := subdivideEdge_face_return_cases M a d
  change s x.val = y ∨
    (¬ subdivisionRetained (s x.val) ∧ s (s x.val) = y) ∨
    (¬ subdivisionRetained (s x.val) ∧ ¬ subdivisionRetained (s (s x.val)) ∧ s (s (s x.val)) = y) at hc
  rcases hc with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
  · have hk : k = 1 := firstReturnTime_eq_one s subdivisionRetained x (h.symm ▸ hy)
    rw [hk, pow_one]
    exact h
  · have he : (s ^ 2) x.val = y := by
      rw [show (2 : ℕ) = 1 + 1 by decide, pow_succ, pow_one, Equiv.Perm.mul_apply]
      exact h₂
    have hle : k ≤ 2 := firstReturnTime_min s subdivisionRetained x 2 (by decide) (he.symm ▸ hy)
    have hn : k ≠ 1 := by
      intro hk
      rw [hk, pow_one] at hm
      exact h₁ hm
    have hk : k = 2 := by omega
    rw [hk]
    exact he
  · have he₂ : (s ^ 2) x.val = s (s x.val) := by
      rw [show (2 : ℕ) = 1 + 1 by decide, pow_succ, pow_one, Equiv.Perm.mul_apply]
    have he₃ : (s ^ 3) x.val = y := by
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ', Equiv.Perm.mul_apply, he₂]
      exact h₃
    have hle : k ≤ 3 := firstReturnTime_min s subdivisionRetained x 3 (by decide) (he₃.symm ▸ hy)
    have hn₁ : k ≠ 1 := by
      intro hk
      rw [hk, pow_one] at hm
      exact h₁ hm
    have hn₂ : k ≠ 2 := by
      intro hk
      rw [hk, he₂] at hm
      exact h₂ hm
    have hk : k = 3 := by omega
    rw [hk]
    exact he₃

end EdgeSubdivisionInducedFaces

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivisionFaceEquivalence

variable {E : Type u}

noncomputable def subdivisionRetainedEquiv : Dart E ≃ Subtype (@subdivisionRetained E) :=
  Equiv.ofInjective oldDart oldDart_injective

variable [Finite E] (M : RotationMap E)

theorem subdivideEdge_inducedFace_transport (a : Dart E) :
    subdivisionRetainedEquiv.permCongr M.facePerm =
      inducedPerm (subdivideEdge M a).facePerm subdivisionRetained := by
  apply Equiv.ext
  intro d
  obtain ⟨x, rfl⟩ := subdivisionRetainedEquiv.surjective d
  rw [permCongr_apply_image]
  apply Subtype.ext
  exact (subdivideEdge_inducedFace_apply M a x).symm

omit [Finite E] in theorem subdivideEdge_face_has_old (a : Dart E) (d : Dart (ExtendedEdge E)) :
    ∃ x : Dart E, (subdivideEdge M a).facePerm.SameCycle d (oldDart x) := by
  obtain ⟨z, rfl⟩ := extendedDartEquiv.symm.surjective d
  cases z with
  | inl x =>
    change ∃ y : Dart E, (subdivideEdge M a).facePerm.SameCycle (oldDart x) (oldDart y)
    exact ⟨x, ⟨0, by simp⟩⟩
  | inr b =>
    cases b
    · refine ⟨a, ⟨1, ?_⟩⟩
      rw [zpow_one]
      exact subdivideEdge_facePerm_new_false M a
    · by_cases h : M.rotation a = a
      · refine ⟨a, ⟨2, ?_⟩⟩
        rw [show (2 : ℤ) = 1 + 1 by decide, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        change (subdivideEdge M a).facePerm ((subdivideEdge M a).facePerm (newDart true)) = oldDart a
        rw [subdivideEdge_facePerm_new_true_insert M a h, subdivideEdge_facePerm_new_false]
      · refine ⟨M.rotation a, ⟨1, ?_⟩⟩
        rw [zpow_one]
        exact subdivideEdge_facePerm_new_true_regular M a h

noncomputable def subdivideEdge_retainedFaceEquiv (a : Dart E) :
    RetainedOrbit (subdivideEdge M a).facePerm subdivisionRetained ≃ (subdivideEdge M a).Face :=
  retainedOrbitEquivOfAll _ _ (fun d => by
    obtain ⟨x, hx⟩ := subdivideEdge_face_has_old M a d
    exact ⟨oldDart x, subdivisionRetained_old x, hx⟩)

noncomputable def subdivideEdge_faceEquiv (a : Dart E) : M.Face ≃ (subdivideEdge M a).Face := by
  let e := transportClasses subdivisionRetainedEquiv M.facePerm
  rw [subdivideEdge_inducedFace_transport M a] at e
  exact e.trans ((inducedOrbitEquiv (subdivideEdge M a).facePerm subdivisionRetained).trans (subdivideEdge_retainedFaceEquiv M a))

theorem subdivideEdge_card_faces (a : Dart E) :
    Nat.card (subdivideEdge M a).Face = Nat.card M.Face :=
  (Nat.card_congr (subdivideEdge_faceEquiv M a)).symm

end EdgeSubdivisionFaceEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivisionConnectivity

variable {E : Type u} (M : RotationMap E)

def subdivisionProjection (a : Dart E) (d : Dart (ExtendedEdge E)) : Dart E :=
  match extendedDartEquiv d with
  | Sum.inl x => x
  | Sum.inr _ => a

theorem subdivisionProjection_old (a d : Dart E) :
    subdivisionProjection a (oldDart d) = d := rfl

theorem subdivisionProjection_new (a : Dart E) (b : Bool) :
    subdivisionProjection a (newDart b) = a := rfl

theorem subdivisionProjection_modified (a d : Dart E) :
    subdivisionProjection a (subdivisionOldDart a d) = d := by
  classical
  by_cases h : d = a
  · subst d
    rw [subdivisionOldDart_anchor, subdivisionProjection_new]
  · rw [subdivisionOldDart_other a d h, subdivisionProjection_old]

theorem subdivisionDart_cases (a : Dart E) (d : Dart (ExtendedEdge E)) :
    (∃ x : Dart E, d = subdivisionOldDart a x) ∨
      d = oldDart a ∨ d = newDart true := by
  classical
  obtain ⟨z, rfl⟩ := extendedDartEquiv.symm.surjective d
  cases z with
  | inl x =>
    change (∃ y : Dart E, oldDart x = subdivisionOldDart a y) ∨ oldDart x = oldDart a ∨ oldDart x = newDart true
    by_cases h : x = a
    · right; left; rw [h]
    · left; exact ⟨x, (subdivisionOldDart_other a x h).symm⟩
  | inr b =>
    cases b
    · left; exact ⟨a, (subdivisionOldDart_anchor a).symm⟩
    · right; right; rfl

theorem subdivisionProjection_rotation_walk (a : Dart E) (d : Dart (ExtendedEdge E)) :
    M.Walk (subdivisionProjection a d) (subdivisionProjection a ((subdivideEdge M a).rotation d)) := by
  rcases subdivisionDart_cases a d with ⟨x, rfl⟩ | rfl | rfl
  · rw [subdivideEdge_rotation_old, subdivisionProjection_modified, subdivisionProjection_modified]
    exact M.walk_rotation x
  · rw [subdivideEdge_rotation_middle_old, subdivisionProjection_old, subdivisionProjection_new]
    exact Relation.ReflTransGen.refl
  · rw [subdivideEdge_rotation_middle_new, subdivisionProjection_new, subdivisionProjection_old]
    exact Relation.ReflTransGen.refl

theorem subdivisionProjection_reverse_walk (a : Dart E) (d : Dart (ExtendedEdge E)) :
    M.Walk (subdivisionProjection a d) (subdivisionProjection a (Dart.reverse d)) := by
  obtain ⟨z, rfl⟩ := extendedDartEquiv.symm.surjective d
  cases z with
  | inl x =>
    change M.Walk (subdivisionProjection a (oldDart x)) (subdivisionProjection a (Dart.reverse (oldDart x)))
    rw [reverse_oldDart, subdivisionProjection_old, subdivisionProjection_old]
    exact M.walk_reverse x
  | inr b =>
    change M.Walk (subdivisionProjection a (newDart b)) (subdivisionProjection a (Dart.reverse (newDart b)))
    rw [reverse_newDart, subdivisionProjection_new, subdivisionProjection_new]
    exact Relation.ReflTransGen.refl

theorem subdivisionProjection_walk (a : Dart E) {d f : Dart (ExtendedEdge E)}
    (h : (subdivideEdge M a).Walk d f) :
    M.Walk (subdivisionProjection a d) (subdivisionProjection a f) :=
  Theorie.RelationalSurgery.walk_map_of_generators (subdivisionProjection a)
    (subdivideEdge M a).rotation Dart.reverse
    (subdivisionProjection_rotation_walk M a)
    (subdivisionProjection_reverse_walk M a) h

end EdgeSubdivisionConnectivity

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivisionWalkLift

variable {E : Type u} (M : RotationMap E)

theorem subdivisionOldDart_rotation_walk (a d : Dart E) :
    (subdivideEdge M a).Walk (subdivisionOldDart a d) (subdivisionOldDart a (M.rotation d)) := by
  rw [← subdivideEdge_rotation_old M a d]
  exact (subdivideEdge M a).walk_rotation _

theorem subdivisionOldDart_reverse_anchor_walk (a : Dart E) :
    (subdivideEdge M a).Walk (subdivisionOldDart a a) (subdivisionOldDart a (Dart.reverse a)) := by
  rw [subdivisionOldDart_anchor, subdivisionOldDart_other a _ (Dart.reverse_ne a)]
  have h₁ := (subdivideEdge M a).walk_reverse (newDart false)
  have h₂ := (subdivideEdge M a).walk_rotation (newDart true)
  have h₃ := (subdivideEdge M a).walk_reverse (oldDart a)
  rw [reverse_newDart] at h₁
  change (subdivideEdge M a).Walk (newDart false) (newDart true) at h₁
  rw [subdivideEdge_rotation_middle_new] at h₂
  rw [reverse_oldDart] at h₃
  exact Relation.ReflTransGen.trans h₁ (Relation.ReflTransGen.trans h₂ h₃)

variable [Finite E]

theorem subdivisionOldDart_reverse_walk (a d : Dart E) :
    (subdivideEdge M a).Walk (subdivisionOldDart a d) (subdivisionOldDart a (Dart.reverse d)) := by
  classical
  by_cases h : d = a
  · subst d
    exact subdivisionOldDart_reverse_anchor_walk M a
  · by_cases hr : Dart.reverse d = a
    · have hd : d = Dart.reverse a := by rw [← hr, Dart.reverse_reverse]
      subst d
      rw [Dart.reverse_reverse]
      exact walk_symm (subdivideEdge M a) (subdivisionOldDart_reverse_anchor_walk M a)
    · rw [subdivisionOldDart_other a d h, subdivisionOldDart_other a _ hr, ← reverse_oldDart]
      exact (subdivideEdge M a).walk_reverse _

theorem subdivisionOldDart_walk (a : Dart E) {d f : Dart E} (h : M.Walk d f) :
    (subdivideEdge M a).Walk (subdivisionOldDart a d) (subdivisionOldDart a f) :=
  Theorie.RelationalSurgery.walk_map_of_generators (subdivisionOldDart a)
    M.rotation Dart.reverse
    (subdivisionOldDart_rotation_walk M a)
    (subdivisionOldDart_reverse_walk M a) h

omit [Finite E] in theorem subdivisionProjection_walk_to_modified (a : Dart E) (d : Dart (ExtendedEdge E)) :
    (subdivideEdge M a).Walk d (subdivisionOldDart a (subdivisionProjection a d)) := by
  rcases subdivisionDart_cases a d with ⟨x, rfl⟩ | rfl | rfl
  · rw [subdivisionProjection_modified]
    exact Relation.ReflTransGen.refl
  · rw [subdivisionProjection_old, subdivisionOldDart_anchor]
    have h₁ := (subdivideEdge M a).walk_rotation (oldDart a)
    have h₂ := (subdivideEdge M a).walk_reverse (newDart true)
    rw [subdivideEdge_rotation_middle_old] at h₁
    rw [reverse_newDart] at h₂
    exact Relation.ReflTransGen.trans h₁ h₂
  · rw [subdivisionProjection_new, subdivisionOldDart_anchor, ← show Dart.reverse (newDart (E := E) true) = newDart false by rfl]
    exact (subdivideEdge M a).walk_reverse _

theorem subdivisionProjection_walk_iff (a : Dart E) (d f : Dart (ExtendedEdge E)) :
    (subdivideEdge M a).Walk d f ↔ M.Walk (subdivisionProjection a d) (subdivisionProjection a f) := by
  constructor
  · exact subdivisionProjection_walk M a
  · intro h
    exact Relation.ReflTransGen.trans (subdivisionProjection_walk_to_modified M a d)
      (Relation.ReflTransGen.trans (subdivisionOldDart_walk M a h)
        (walk_symm (subdivideEdge M a) (subdivisionProjection_walk_to_modified M a f)))

end EdgeSubdivisionWalkLift

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeSubdivisionInvariants

variable {E : Type u} [Finite E] (M : RotationMap E)

noncomputable def subdivideEdge_componentMap (a : Dart E) : Component (subdivideEdge M a) → Component M :=
  Theorie.RelationalSurgery.quotientLabel (componentSetoid (subdivideEdge M a))
    (fun d => componentOf M (subdivisionProjection a d))
    (fun d f h => (componentOf_eq_iff M (subdivisionProjection a d) (subdivisionProjection a f)).mpr (subdivisionProjection_walk M a h))

theorem subdivideEdge_componentMap_bijective (a : Dart E) :
    Function.Bijective (subdivideEdge_componentMap M a) := by
  apply Theorie.RelationalSurgery.quotientLabel_bijective
  · intro d f
    exact (componentOf_eq_iff M _ _).trans (subdivisionProjection_walk_iff M a d f).symm
  · intro q
    obtain ⟨d, rfl⟩ := componentOf_surjective M q
    exact ⟨oldDart d, rfl⟩

noncomputable def subdivideEdge_componentEquiv (a : Dart E) :
    Component (subdivideEdge M a) ≃ Component M :=
  Equiv.ofBijective (subdivideEdge_componentMap M a) (subdivideEdge_componentMap_bijective M a)

theorem subdivideEdge_componentCount (a : Dart E) :
    componentCount (subdivideEdge M a) = componentCount M :=
  Nat.card_congr (subdivideEdge_componentEquiv M a)

theorem subdivideEdge_euler (a : Dart E) :
    (subdivideEdge M a).eulerCharacteristic = M.eulerCharacteristic := by
  unfold RotationMap.eulerCharacteristic
  rw [subdivideEdge_card_vertices, extendedMap_card_edges, subdivideEdge_card_faces]
  push_cast
  ring

theorem subdivideEdge_genus (a : Dart E) :
    combinatorialGenus (subdivideEdge M a) = combinatorialGenus M := by
  have h₁ := euler_eq_two_components_sub_genus (subdivideEdge M a)
  have h₂ := euler_eq_two_components_sub_genus M
  rw [subdivideEdge_euler, subdivideEdge_componentCount] at h₁
  omega

theorem subdivideEdge_planar_iff (a : Dart E) :
    CombinatoriallyPlanar (subdivideEdge M a) ↔ CombinatoriallyPlanar M := by
  unfold CombinatoriallyPlanar
  rw [subdivideEdge_genus]

end EdgeSubdivisionInvariants

end Theorie.Reseaux
