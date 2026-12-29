import Cartes.MapVertexOperations

open scoped BigOperators

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ElementaryMap

variable {E : Type u}

def elementaryMap (E : Type u) : RotationMap E where
  rotation := 1

@[simp] theorem elementaryMap_rotation (d : Dart E) :
    (elementaryMap E).rotation d = d := rfl

theorem elementaryMap_facePerm :
    (elementaryMap E).facePerm = Dart.reverse := by
  apply Equiv.ext
  intro d
  rw [RotationMap.facePerm_apply, elementaryMap_rotation]

theorem elementaryMap_vertex_labels :
    PermutationOrbits.Labels (elementaryMap E).rotation (id : Dart E → Dart E) := by
  refine ⟨Function.surjective_id, ?_⟩
  intro a b
  constructor
  · intro h
    change a = b at h
    subst b
    exact Equiv.Perm.SameCycle.refl _ _
  · intro h
    exact h.eq_of_left (by rfl)

noncomputable def elementaryMap_vertexEquiv :
    (elementaryMap E).Vertex ≃ Dart E :=
  PermutationOrbits.labelEquiv _ _ elementaryMap_vertex_labels

variable [Finite E]

theorem elementaryMap_face_sameCycle_iff (a b : Dart E) :
    (elementaryMap E).facePerm.SameCycle a b ↔ a.1 = b.1 := by
  rw [elementaryMap_facePerm]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have he : ∀ k : ℕ, ((Dart.reverse ^ k) a).1 = a.1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Dart.reverse_fst]
        exact ih
    exact (he n).symm.trans (congrArg Prod.fst hn)
  · intro h
    rcases a with ⟨e, i⟩
    rcases b with ⟨f, j⟩
    change e = f at h
    subst f
    cases i <;> cases j
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact Equiv.Perm.SameCycle.refl _ _

end ElementaryMap

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ElementaryCounts

variable {E : Type u} [Finite E]

theorem elementaryMap_face_labels :
    PermutationOrbits.Labels (elementaryMap E).facePerm (Prod.fst : Dart E → E) := by
  refine ⟨?_, ?_⟩
  · intro e
    exact ⟨(e, false), rfl⟩
  · intro a b
    exact (elementaryMap_face_sameCycle_iff a b).symm

noncomputable def elementaryMap_faceEquiv :
    (elementaryMap E).Face ≃ E :=
  PermutationOrbits.labelEquiv _ _ elementaryMap_face_labels

theorem elementaryMap_walk_iff (a b : Dart E) :
    (elementaryMap E).Walk a b ↔ a.1 = b.1 := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hm ih =>
      rcases hm with hr | hr
      · rw [hr, elementaryMap_rotation]
        exact ih
      · rw [hr, Dart.reverse_fst]
        exact ih
  · intro h
    have hc := (elementaryMap_face_sameCycle_iff a b).mpr h
    exact ((elementaryMap E).dual_walk_iff a b).mp
      ((elementaryMap E).dual.walk_of_sameCycle hc)

def elementaryMap_componentEdge : Component (elementaryMap E) → E :=
  Quotient.lift Prod.fst (fun a b h => (elementaryMap_walk_iff a b).mp h)

@[simp] theorem elementaryMap_componentEdge_componentOf (d : Dart E) :
    elementaryMap_componentEdge (componentOf (elementaryMap E) d) = d.1 := rfl

def elementaryMap_componentEquiv : Component (elementaryMap E) ≃ E where
  toFun := elementaryMap_componentEdge
  invFun := fun e => componentOf (elementaryMap E) (e, false)
  left_inv := by
    intro c
    obtain ⟨d, rfl⟩ := componentOf_surjective (elementaryMap E) c
    apply (componentOf_eq_iff (elementaryMap E) _ _).mpr
    exact (elementaryMap_walk_iff _ _).mpr rfl
  right_inv := fun _ => rfl

omit [Finite E] in
theorem elementaryMap_card_vertices :
    Nat.card (elementaryMap E).Vertex = 2 * Nat.card E := by
  rw [Nat.card_congr elementaryMap_vertexEquiv]
  change Nat.card (E × Bool) = _
  rw [Nat.card_prod]
  simp
  omega

theorem elementaryMap_card_faces :
    Nat.card (elementaryMap E).Face = Nat.card E :=
  Nat.card_congr elementaryMap_faceEquiv

theorem elementaryMap_componentCount :
    componentCount (elementaryMap E) = Nat.card E :=
  Nat.card_congr elementaryMap_componentEquiv

theorem elementaryMap_euler :
    (elementaryMap E).eulerCharacteristic = 2 * (componentCount (elementaryMap E) : ℤ) := by
  unfold RotationMap.eulerCharacteristic
  rw [elementaryMap_card_vertices, elementaryMap_card_faces, elementaryMap_componentCount]
  push_cast
  omega

end ElementaryCounts

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section SplittingMeasure

variable {E : Type u} [Finite E] (M : RotationMap E)

theorem vertexCount_le_dartCount :
    Nat.card M.Vertex ≤ 2 * Nat.card E := by
  have h := PermutationOrbits.card_classes_le M.rotation
  change Nat.card M.Vertex ≤ Nat.card (E × Bool) at h
  rw [Nat.card_prod] at h
  simp at h
  omega

noncomputable def vertexDeficit : ℕ :=
  2 * Nat.card E - Nat.card M.Vertex

theorem vertexDeficit_add_vertices :
    vertexDeficit M + Nat.card M.Vertex = 2 * Nat.card E := by
  unfold vertexDeficit
  have h := vertexCount_le_dartCount M
  omega

omit [Finite E] in
theorem exists_nontrivial_rotation_of_ne_elementary
    (h : M ≠ elementaryMap E) :
    ∃ a : Dart E, M.rotation a ≠ a := by
  classical
  by_contra hn
  push Not at hn
  have he : M.rotation = (elementaryMap E).rotation := by
    apply Equiv.ext
    intro a
    rw [elementaryMap_rotation]
    exact hn a
  apply h
  cases M
  cases he
  rfl

omit [Finite E] in
theorem exists_vertex_split_of_ne_elementary
    (h : M ≠ elementaryMap E) :
    ∃ a b : Dart E, a ≠ b ∧ M.vertexOf a = M.vertexOf b := by
  obtain ⟨a, ha⟩ := exists_nontrivial_rotation_of_ne_elementary M h
  exact ⟨a, M.rotation a, Ne.symm ha, (M.vertexOf_rotation a).symm⟩

variable [DecidableEq E]

theorem vertexDeficit_split (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b) :
    vertexDeficit (vertexSwitch M a b) + 1 = vertexDeficit M := by
  have h₁ := vertexSwitch_split_card M a b hab hv
  have h₂ := vertexDeficit_add_vertices M
  have h₃ := vertexDeficit_add_vertices (vertexSwitch M a b)
  omega

theorem vertexDeficit_split_lt (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b) :
    vertexDeficit (vertexSwitch M a b) < vertexDeficit M := by
  have h := vertexDeficit_split M a b hab hv
  omega

end SplittingMeasure

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EulerBounds

variable {E : Type u} [Finite E]

theorem euler_even_and_le_components (M : RotationMap E) :
    (∃ k : ℤ, M.eulerCharacteristic = 2 * k) ∧
      M.eulerCharacteristic ≤ 2 * (componentCount M : ℤ) := by
  classical
  by_cases h : M = elementaryMap E
  · subst M
    have he := elementaryMap_euler (E := E)
    exact ⟨⟨(componentCount (elementaryMap E) : ℤ), he⟩, le_of_eq he⟩
  · obtain ⟨a, b, hab, hv⟩ := exists_vertex_split_of_ne_elementary M h
    have hd := vertexDeficit_split_lt M a b hab hv
    obtain ⟨⟨k, hk⟩, hle⟩ :=
      euler_even_and_le_components (vertexSwitch M a b)
    by_cases hf : M.faceOf (Dart.reverse a) = M.faceOf (Dart.reverse b)
    · have he := vertexSwitch_split_euler_of_same_face M a b hab hv hf
      have hc := vertexSwitch_split_component_cases M a b hv
      constructor
      · exact ⟨k - 1, by omega⟩
      · rcases hc with hc | hc <;> omega
    · have he := vertexSwitch_split_euler_of_distinct_faces M a b hab hv hf
      have hc := vertexSwitch_split_component_of_distinct_faces M a b hv hf
      exact ⟨⟨k, by omega⟩, by omega⟩
termination_by vertexDeficit M
decreasing_by exact hd

theorem euler_even (M : RotationMap E) :
    ∃ k : ℤ, M.eulerCharacteristic = 2 * k :=
  (euler_even_and_le_components M).1

theorem euler_le_two_components (M : RotationMap E) :
    M.eulerCharacteristic ≤ 2 * (componentCount M : ℤ) :=
  (euler_even_and_le_components M).2

theorem euler_defect_nonneg (M : RotationMap E) :
    0 ≤ 2 * (componentCount M : ℤ) - M.eulerCharacteristic := by
  have h := euler_le_two_components M
  omega

theorem euler_defect_even (M : RotationMap E) :
    ∃ k : ℤ, 2 * (componentCount M : ℤ) - M.eulerCharacteristic = 2 * k := by
  obtain ⟨k, hk⟩ := euler_even M
  exact ⟨(componentCount M : ℤ) - k, by omega⟩

end EulerBounds

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section CombinatorialGenus

variable {E : Type u} [Finite E] (M : RotationMap E)

theorem exists_genus (M : RotationMap E) :
    ∃ g : ℕ, 2 * (componentCount M : ℤ) - M.eulerCharacteristic = 2 * (g : ℤ) := by
  obtain ⟨k, hk⟩ := euler_defect_even M
  have hn := euler_defect_nonneg M
  have hk0 : 0 ≤ k := by omega
  refine ⟨k.toNat, ?_⟩
  rw [Int.toNat_of_nonneg hk0]
  exact hk

theorem existsUnique_genus (M : RotationMap E) :
    ∃! g : ℕ, 2 * (componentCount M : ℤ) - M.eulerCharacteristic = 2 * (g : ℤ) := by
  obtain ⟨g, hg⟩ := exists_genus M
  refine ⟨g, hg, ?_⟩
  intro n hn
  omega

noncomputable def combinatorialGenus : ℕ :=
  (2 * (componentCount M : ℤ) - M.eulerCharacteristic).toNat / 2

theorem combinatorialGenus_defect :
    2 * (componentCount M : ℤ) - M.eulerCharacteristic =
      2 * (combinatorialGenus M : ℤ) := by
  obtain ⟨g, hg⟩ := exists_genus M
  unfold combinatorialGenus
  rw [hg]
  omega

theorem euler_eq_two_components_sub_genus :
    M.eulerCharacteristic = 2 * (componentCount M : ℤ) - 2 * (combinatorialGenus M : ℤ) := by
  have h := combinatorialGenus_defect M
  omega

theorem combinatorialGenus_eq_iff (g : ℕ) :
    combinatorialGenus M = g ↔
      M.eulerCharacteristic = 2 * (componentCount M : ℤ) - 2 * (g : ℤ) := by
  have h := euler_eq_two_components_sub_genus M
  constructor
  · intro hg
    rw [hg] at h
    exact h
  · intro hg
    omega

theorem combinatorialGenus_zero_iff :
    combinatorialGenus M = 0 ↔ M.eulerCharacteristic = 2 * (componentCount M : ℤ) := by
  simpa using combinatorialGenus_eq_iff M 0

theorem combinatorialGenus_elementary :
    combinatorialGenus (elementaryMap E) = 0 :=
  (combinatorialGenus_zero_iff (elementaryMap E)).mpr elementaryMap_euler

theorem combinatorialGenus_dual :
    combinatorialGenus M.dual = combinatorialGenus M := by
  apply (combinatorialGenus_eq_iff M.dual (combinatorialGenus M)).mpr
  rw [componentCount_dual, RotationMap.euler_dual]
  exact euler_eq_two_components_sub_genus M

end CombinatorialGenus

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section Planarity

variable {E : Type u} [Finite E] (M : RotationMap E)


theorem combinatorialGenus_components [Fintype (Component M)] :
    combinatorialGenus M = ∑ c : Component M, combinatorialGenus (componentMap M c) := by
  classical
  have he := euler_components M
  have hm := euler_eq_two_components_sub_genus M
  have hc : ∀ c : Component M, (componentMap M c).eulerCharacteristic =
      2 - 2 * (combinatorialGenus (componentMap M c) : ℤ) := by
    intro c
    rw [euler_eq_two_components_sub_genus, componentMap_componentCount]
    norm_num
  simp only [hc, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at he
  have hn : Fintype.card (Component M) = componentCount M := by
    unfold componentCount
    exact Nat.card_eq_fintype_card.symm
  rw [hn] at he
  have hcast : (∑ c : Component M, (combinatorialGenus (componentMap M c) : ℤ)) = ((∑ c : Component M, combinatorialGenus (componentMap M c) : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast] at he
  omega

def CombinatoriallyPlanar : Prop := combinatorialGenus M = 0

theorem combinatoriallyPlanar_iff_euler :
    CombinatoriallyPlanar M ↔ M.eulerCharacteristic = 2 * (componentCount M : ℤ) :=
  combinatorialGenus_zero_iff M

theorem combinatoriallyPlanar_dual_iff :
    CombinatoriallyPlanar M.dual ↔ CombinatoriallyPlanar M := by
  unfold CombinatoriallyPlanar
  rw [combinatorialGenus_dual]

theorem combinatoriallyPlanar_connected_iff (h : M.DartConnected) :
    CombinatoriallyPlanar M ↔ M.eulerCharacteristic = 2 := by
  rw [combinatoriallyPlanar_iff_euler, componentCount_eq_one_of_connected M h]
  norm_num

theorem combinatoriallyPlanar_components_iff :
    CombinatoriallyPlanar M ↔ ∀ c : Component M, CombinatoriallyPlanar (componentMap M c) := by
  classical
  let := Fintype.ofFinite (Component M)
  unfold CombinatoriallyPlanar
  rw [combinatorialGenus_components]
  constructor
  · intro h c
    have he := Finset.single_le_sum (f := fun d : Component M => combinatorialGenus (componentMap M d))
      (fun d _ => Nat.zero_le _) (Finset.mem_univ c)
    omega
  · intro h
    simp [h]

end Planarity

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section GenusUnderSplit

variable {E : Type u} [Finite E] [DecidableEq E] (M : RotationMap E)

theorem combinatorialGenus_split_of_distinct_faces (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b)
    (hf : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b)) :
    combinatorialGenus (vertexSwitch M a b) = combinatorialGenus M := by
  apply (combinatorialGenus_eq_iff _ _).mpr
  rw [vertexSwitch_split_euler_of_distinct_faces M a b hab hv hf,
    vertexSwitch_split_component_of_distinct_faces M a b hv hf]
  exact euler_eq_two_components_sub_genus M

theorem combinatorialGenus_split_of_same_face_joined (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b)
    (hf : M.faceOf (Dart.reverse a) = M.faceOf (Dart.reverse b))
    (hw : (vertexSwitch M a b).Walk a b) :
    combinatorialGenus (vertexSwitch M a b) + 1 = combinatorialGenus M := by
  have he := vertexSwitch_split_euler_of_same_face M a b hab hv hf
  have hc := vertexSwitch_component_unchanged M a b (M.walk_of_vertexOf_eq hv) hw
  have h₁ := euler_eq_two_components_sub_genus M
  have h₂ := euler_eq_two_components_sub_genus (vertexSwitch M a b)
  omega

theorem combinatorialGenus_split_of_separated (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b)
    (hw : ¬ (vertexSwitch M a b).Walk a b) :
    combinatorialGenus (vertexSwitch M a b) = combinatorialGenus M := by
  have hf := vertexSwitch_split_disconnect_requires_same_face M a b hw
  have he := vertexSwitch_split_euler_of_same_face M a b hab hv hf
  have hc := vertexSwitch_component_split M a b hw
  have h₁ := euler_eq_two_components_sub_genus M
  have h₂ := euler_eq_two_components_sub_genus (vertexSwitch M a b)
  omega

theorem combinatorialGenus_split_le (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b) :
    combinatorialGenus (vertexSwitch M a b) ≤ combinatorialGenus M := by
  by_cases hw : (vertexSwitch M a b).Walk a b
  · by_cases hf : M.faceOf (Dart.reverse a) = M.faceOf (Dart.reverse b)
    · have h := combinatorialGenus_split_of_same_face_joined M a b hab hv hf hw
      omega
    · exact le_of_eq (combinatorialGenus_split_of_distinct_faces M a b hab hv hf)
  · exact le_of_eq (combinatorialGenus_split_of_separated M a b hab hv hw)

theorem combinatoriallyPlanar_split (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b)
    (hp : CombinatoriallyPlanar M) :
    CombinatoriallyPlanar (vertexSwitch M a b) := by
  have h := combinatorialGenus_split_le M a b hab hv
  unfold CombinatoriallyPlanar at hp ⊢
  omega

end GenusUnderSplit

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section SplitSequences

variable {E : Type u} [Finite E] [DecidableEq E]

inductive VertexSplitSequence : RotationMap E → RotationMap E → Prop where
  | refl (M : RotationMap E) : VertexSplitSequence M M
  | step {M N : RotationMap E} (a b : Dart E)
      (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b)
      (h : VertexSplitSequence (vertexSwitch M a b) N) :
      VertexSplitSequence M N

omit [Finite E] in theorem VertexSplitSequence.trans {M N L : RotationMap E}
    (h : VertexSplitSequence M N) (k : VertexSplitSequence N L) :
    VertexSplitSequence M L := by
  induction h with
  | refl => exact k
  | step a b hab hv _ ih => exact VertexSplitSequence.step a b hab hv (ih k)

theorem VertexSplitSequence.genus_le {M N : RotationMap E}
    (h : VertexSplitSequence M N) :
    combinatorialGenus N ≤ combinatorialGenus M := by
  induction h with
  | refl => exact le_rfl
  | step a b hab hv _ ih =>
    exact ih.trans (combinatorialGenus_split_le _ a b hab hv)

theorem VertexSplitSequence.planar {M N : RotationMap E}
    (h : VertexSplitSequence M N) (hp : CombinatoriallyPlanar M) :
    CombinatoriallyPlanar N := by
  have hg := h.genus_le
  unfold CombinatoriallyPlanar at hp ⊢
  omega

theorem VertexSplitSequence.euler_mono_of_connected {M N : RotationMap E}
    (h : VertexSplitSequence M N) (hm : M.DartConnected)
    (hn : N.DartConnected) : M.eulerCharacteristic ≤ N.eulerCharacteristic := by
  have hg := h.genus_le
  have heM := euler_eq_two_components_sub_genus M
  have heN := euler_eq_two_components_sub_genus N
  rw [componentCount_eq_one_of_connected M hm] at heM
  rw [componentCount_eq_one_of_connected N hn] at heN
  omega

end SplitSequences
section SectorReconstruction

variable {E : Type u} [Fintype E] [DecidableEq E]

theorem vertexSplitSequence_of_uniqueOrbitExit (M N : RotationMap E)
    (h : HasUniqueOrbitExit M.rotation N.rotation) :
    VertexSplitSequence M N := by
  classical
  by_cases he : M = N
  · subst N
    exact VertexSplitSequence.refl M
  · have hex : ∃ a : Dart E, M.rotation a ≠ N.rotation a := by
      by_contra hn
      push Not at hn
      apply he
      cases M with
      | mk s =>
        cases N with
        | mk t =>
          congr
          exact Equiv.ext hn
    obtain ⟨a, ha⟩ := hex
    let b := M.rotation.symm (N.rotation a)
    have hp := uniqueOrbitExit_correction_pair M.rotation N.rotation h a ha
    have hv : M.vertexOf a = M.vertexOf b :=
      (M.vertexOf_eq_iff a b).2 hp.2.1
    apply VertexSplitSequence.step a b hp.1 hv
    apply vertexSplitSequence_of_uniqueOrbitExit
    exact uniqueOrbitExit_correction_preserved M.rotation N.rotation h a ha
termination_by successorDefect M.rotation N.rotation
decreasing_by
  exact successorDefect_correction_lt M.rotation N.rotation a ha

end SectorReconstruction

end Theorie.Reseaux
