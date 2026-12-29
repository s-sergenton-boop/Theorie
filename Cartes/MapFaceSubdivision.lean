import Cartes.MapEdgeSubdivision



namespace Theorie.Reseaux
open PermutationOrbits

universe u

section FaceSubdivision

variable {E : Type u} (M : RotationMap E)

noncomputable def subdivideFace (a b : Dart E) : RotationMap (ExtendedEdge E) := by
  classical
  exact vertexSwitch (pendantMap M a) (oldDart b) (newDart true)

def FaceSubdivisionDomain (a b : Dart E) : Prop :=
  M.faceOf (Dart.reverse a) = M.faceOf (Dart.reverse b)

theorem subdivideFace_rotation_second_anchor (a b : Dart E) :
    (subdivideFace M a b).rotation (oldDart b) = newDart true := by
  classical
  unfold subdivideFace
  rw [vertexSwitch_rotation_left, pendantMap_rotation_new_true]

theorem subdivideFace_rotation_new_true (a b : Dart E) :
    (subdivideFace M a b).rotation (newDart true) = (pendantMap M a).rotation (oldDart b) := by
  classical
  unfold subdivideFace
  rw [vertexSwitch_rotation_right]

theorem subdivideFace_rotation_first_anchor (a b : Dart E) (h : a ≠ b) :
    (subdivideFace M a b).rotation (oldDart a) = newDart false := by
  classical
  unfold subdivideFace
  rw [vertexSwitch_rotation_other]
  · exact pendantMap_rotation_anchor M a
  · intro he; exact h (oldDart_injective he)
  · exact oldDart_ne_newDart a true

theorem subdivideFace_rotation_new_false (a b : Dart E) :
    (subdivideFace M a b).rotation (newDart false) = oldDart (M.rotation a) := by
  classical
  unfold subdivideFace
  rw [vertexSwitch_rotation_other]
  · exact pendantMap_rotation_new_false M a
  · exact Ne.symm (oldDart_ne_newDart b false)
  · intro h
    have hb := congrArg Prod.snd h
    cases hb

theorem subdivideFace_rotation_old_other (a b d : Dart E) (ha : d ≠ a) (hb : d ≠ b) :
    (subdivideFace M a b).rotation (oldDart d) = oldDart (M.rotation d) := by
  classical
  unfold subdivideFace
  rw [vertexSwitch_rotation_other]
  · exact pendantMap_rotation_old_other M a d ha
  · intro h; exact hb (oldDart_injective h)
  · exact oldDart_ne_newDart d true

theorem subdivideFace_rotation_coincident (a : Dart E) :
    (subdivideFace M a a).rotation (newDart true) = newDart false := by
  rw [subdivideFace_rotation_new_true, pendantMap_rotation_anchor]

end FaceSubdivision

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section FaceSubdivisionVertexComponents

variable {E : Type u} (M : RotationMap E)

theorem pendantMap_distinct_second_vertex (a b : Dart E) :
    (pendantMap M a).vertexOf (oldDart b) ≠ (pendantMap M a).vertexOf (newDart true) := by
  intro h
  have hc := (RotationMap.vertexOf_eq_iff _ _ _).mp h
  have he := hc.symm.eq_of_left (pendantMap_rotation_new_true M a)
  exact oldDart_ne_newDart b true he.symm

variable [Finite E]

theorem subdivideFace_card_vertices (a b : Dart E) :
    Nat.card (subdivideFace M a b).Vertex = Nat.card M.Vertex := by
  classical
  have h := vertexSwitch_merge_card (pendantMap M a) (oldDart b) (newDart true)
    (pendantMap_distinct_second_vertex M a b)
  change Nat.card (subdivideFace M a b).Vertex + 1 = Nat.card (pendantMap M a).Vertex at h
  rw [pendantMap_card_vertices] at h
  omega

omit [Finite E] in theorem pendantMap_anchor_to_new (a : Dart E) :
    (pendantMap M a).Walk (oldDart a) (newDart true) := by
  have h₁ := (pendantMap M a).walk_rotation (oldDart a)
  have h₂ := (pendantMap M a).walk_reverse (newDart false)
  rw [pendantMap_rotation_anchor] at h₁
  rw [reverse_newDart] at h₂
  exact Relation.ReflTransGen.trans h₁ h₂

omit [Finite E] in theorem pendantMap_walk_old_forward (a : Dart E) {d f : Dart E} (h : M.Walk d f) :
    (pendantMap M a).Walk (oldDart d) (oldDart f) := by
  classical
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hxy hyz ih =>
    apply Relation.ReflTransGen.trans ih
    rcases hyz with hr | hr
    · rw [hr]
      by_cases he : y = a
      · subst y
        have h₁ := (pendantMap M a).walk_rotation (oldDart a)
        have h₂ := (pendantMap M a).walk_rotation (newDart false)
        rw [pendantMap_rotation_anchor] at h₁
        rw [pendantMap_rotation_new_false] at h₂
        exact Relation.ReflTransGen.trans h₁ h₂
      · rw [← pendantMap_rotation_old_other M a y he]
        exact (pendantMap M a).walk_rotation _
    · rw [hr, ← reverse_oldDart]
      exact (pendantMap M a).walk_reverse _

theorem faceSubdivisionDomain_walk (a b : Dart E) (h : FaceSubdivisionDomain M a b) :
    M.Walk b a := by
  have hc := congrArg (faceComponent M) h
  rw [faceComponent_faceOf, faceComponent_faceOf, componentOf_reverse, componentOf_reverse] at hc
  exact (componentOf_eq_iff M b a).mp hc.symm

theorem pendantMap_second_joined (a b : Dart E) (h : FaceSubdivisionDomain M a b) :
    (pendantMap M a).Walk (oldDart b) (newDart true) :=
  Relation.ReflTransGen.trans (pendantMap_walk_old_forward M a (faceSubdivisionDomain_walk M a b h))
    (pendantMap_anchor_to_new M a)

end FaceSubdivisionVertexComponents

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section FaceSubdivisionInvariants

variable {E : Type u} [Finite E] (M : RotationMap E)

omit [Finite E] in
theorem extendedMap_face_sameCycle_old (a b : Dart E) :
    (extendedMap M).facePerm.SameCycle (oldDart a) (oldDart b) ↔ M.facePerm.SameCycle a b := by
  rw [extendedMap_facePerm_transport]
  change (extendedDartEquiv.symm.permCongr (Equiv.Perm.sumCongr M.facePerm boolFlip)).SameCycle
    (extendedDartEquiv.symm (Sum.inl a)) (extendedDartEquiv.symm (Sum.inl b)) ↔ _
  rw [permCongr_sameCycle_iff, sumPerm_sameCycle_inl]

theorem pendantMap_second_same_face (a b : Dart E) (h : FaceSubdivisionDomain M a b) :
    (pendantMap M a).faceOf (Dart.reverse (oldDart b)) =
      (pendantMap M a).faceOf (Dart.reverse (newDart true)) := by
  classical
  have hc : M.facePerm.SameCycle (Dart.reverse a) (Dart.reverse b) :=
    (M.faceOf_eq_iff _ _).mp h
  have he := (extendedMap_face_sameCycle_old M (Dart.reverse a) (Dart.reverse b)).mpr hc
  have hn := extendedMap_old_new_distinct_faces M (Dart.reverse a) true
  have hd : ¬ (extendedMap M).facePerm.SameCycle (oldDart (Dart.reverse a)) (newDart true) :=
    fun hh => hn ((RotationMap.faceOf_eq_iff _ _ _).mpr hh)
  have hm := swapMerge_original_orbit_included (extendedMap M).facePerm
    (oldDart (Dart.reverse a)) (newDart true) (oldDart (Dart.reverse b)) he hd
  have hf : (pendantMap M a).facePerm =
      swapSuccessors (extendedMap M).facePerm (oldDart (Dart.reverse a)) (newDart true) := by
    unfold pendantMap
    rw [vertexSwitch_facePerm, reverse_oldDart, reverse_newDart]
    rfl
  rw [RotationMap.faceOf_eq_iff, reverse_oldDart, reverse_newDart]
  have ht : (pendantMap M a).facePerm.SameCycle (newDart true) (oldDart (Dart.reverse b)) := by
    rw [hf]
    exact hm
  have hs : (pendantMap M a).facePerm.SameCycle (newDart false) (newDart true) := by
    refine ⟨1, ?_⟩
    rw [zpow_one, RotationMap.facePerm_apply, reverse_newDart]
    exact pendantMap_rotation_new_true M a
  exact ht.symm.trans hs.symm

theorem subdivideFace_card_faces (a b : Dart E) (h : FaceSubdivisionDomain M a b) :
    Nat.card (subdivideFace M a b).Face = Nat.card M.Face + 1 := by
  classical
  have hf := vertexSwitch_face_split_card (pendantMap M a) (oldDart b) (newDart true)
    (oldDart_ne_newDart b true) (pendantMap_second_same_face M a b h)
  change Nat.card (subdivideFace M a b).Face = Nat.card (pendantMap M a).Face + 1 at hf
  rw [pendantMap_card_faces] at hf
  exact hf

omit [Finite E] in theorem subdivideFace_second_joined (a b : Dart E) :
    (subdivideFace M a b).Walk (oldDart b) (newDart true) := by
  have hw := (subdivideFace M a b).walk_rotation (oldDart b)
  rw [subdivideFace_rotation_second_anchor] at hw
  exact hw

theorem subdivideFace_componentCount (a b : Dart E) (h : FaceSubdivisionDomain M a b) :
    componentCount (subdivideFace M a b) = componentCount M := by
  classical
  have hc := vertexSwitch_component_unchanged (pendantMap M a) (oldDart b) (newDart true)
    (pendantMap_second_joined M a b h) (subdivideFace_second_joined M a b)
  change componentCount (subdivideFace M a b) = componentCount (pendantMap M a) at hc
  rw [pendantMap_componentCount] at hc
  exact hc

theorem subdivideFace_euler (a b : Dart E) (h : FaceSubdivisionDomain M a b) :
    (subdivideFace M a b).eulerCharacteristic = M.eulerCharacteristic := by
  unfold RotationMap.eulerCharacteristic
  rw [subdivideFace_card_vertices, extendedMap_card_edges, subdivideFace_card_faces M a b h]
  push_cast
  ring

theorem subdivideFace_genus (a b : Dart E) (h : FaceSubdivisionDomain M a b) :
    combinatorialGenus (subdivideFace M a b) = combinatorialGenus M := by
  have h₁ := euler_eq_two_components_sub_genus (subdivideFace M a b)
  have h₂ := euler_eq_two_components_sub_genus M
  rw [subdivideFace_euler M a b h, subdivideFace_componentCount M a b h] at h₁
  omega

theorem subdivideFace_planar_iff (a b : Dart E) (h : FaceSubdivisionDomain M a b) :
    CombinatoriallyPlanar (subdivideFace M a b) ↔ CombinatoriallyPlanar M := by
  unfold CombinatoriallyPlanar
  rw [subdivideFace_genus M a b h]

end FaceSubdivisionInvariants


end Theorie.Reseaux
