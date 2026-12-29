import Cartes.MapBelts
import Cartes.MapComponentOrbits
import Cartes.MapSectorGeometry

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section BeltReductionLocal

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

def beltReductionMap (i : Fin k) : RotationMap E :=
  vertexSwitch M (B.alpha (beltNext i)) (B.beta i)

omit [Fintype E] [DecidableEq E] in
theorem beltNext_ne_self (hk : 1 < k) (i : Fin k) : beltNext i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  rw [beltNext_eq_mod] at he
  change (i.val + 1) % k = i.val at he
  by_cases hi : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi] at he
    omega
  · have hh : i.val + 1 = k := by omega
    rw [hh, Nat.mod_self] at he
    omega

omit [Fintype E] [DecidableEq E] in
theorem beltReduction_distinct_faces (hk : 1 < k) (i : Fin k) :
    angleFace M (B.alpha (beltNext i)) ≠ angleFace M (B.beta i) := by
  rw [B.alpha_face, B.beta_face]
  intro h
  exact beltNext_ne_self hk i (B.face_injective h)

theorem beltReduction_vertex_card (i : Fin k) :
    Nat.card (beltReductionMap M B i).Vertex = Nat.card M.Vertex + 1 :=
  vertexSwitch_split_card M _ _ (belt_alpha_next_ne_beta M B i)
    (belt_alpha_next_vertex M B i)

theorem beltReduction_face_card (hk : 1 < k) (i : Fin k) :
    Nat.card (beltReductionMap M B i).Face + 1 = Nat.card M.Face :=
  vertexSwitch_face_merge_card M _ _ (beltReduction_distinct_faces M B hk i)

theorem beltReduction_componentCount (hk : 1 < k) (i : Fin k) :
    componentCount (beltReductionMap M B i) = componentCount M :=
  vertexSwitch_split_component_of_distinct_faces M _ _
    (belt_alpha_next_vertex M B i) (beltReduction_distinct_faces M B hk i)

theorem beltReduction_euler (hk : 1 < k) (i : Fin k) :
    (beltReductionMap M B i).eulerCharacteristic = M.eulerCharacteristic :=
  vertexSwitch_split_euler_of_distinct_faces M _ _
    (belt_alpha_next_ne_beta M B i) (belt_alpha_next_vertex M B i)
    (beltReduction_distinct_faces M B hk i)

theorem beltReduction_genus (hk : 1 < k) (i : Fin k) :
    combinatorialGenus (beltReductionMap M B i) = combinatorialGenus M :=
  combinatorialGenus_split_of_distinct_faces M _ _
    (belt_alpha_next_ne_beta M B i) (belt_alpha_next_vertex M B i)
    (beltReduction_distinct_faces M B hk i)

theorem beltReduction_planar (i : Fin k) (hp : CombinatoriallyPlanar M) :
    CombinatoriallyPlanar (beltReductionMap M B i) :=
  combinatoriallyPlanar_split M _ _ (belt_alpha_next_ne_beta M B i)
    (belt_alpha_next_vertex M B i) hp

end BeltReductionLocal


section ReductionConnectivity

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltReduction_connected (hk : 1 < k) (i : Fin k)
    (hm : M.DartConnected) : (beltReductionMap M B i).DartConnected := by
  refine ⟨hm.1, ?_⟩
  intro x y
  exact (vertexSwitch_walk_iff_of_joined M _ _ x y (hm.2 _ _)
    (vertexSwitch_walk_joined_of_distinct_faces M _ _
      (beltReduction_distinct_faces M B hk i))).mpr (hm.2 x y)

omit [Fintype E] in
theorem split_rotation_preserves_ambient_vertex (a b : Dart E)
    (hv : M.vertexOf a = M.vertexOf b) (d : Dart E) :
    M.vertexOf ((vertexSwitch M a b).rotation d) = M.vertexOf d := by
  by_cases ha : d = a
  · subst d
    rw [vertexSwitch_rotation_left, M.vertexOf_rotation]
    exact hv.symm
  · by_cases hb : d = b
    · subst d
      rw [vertexSwitch_rotation_right, M.vertexOf_rotation]
      exact hv
    · rw [vertexSwitch_rotation_other M a b d ha hb, M.vertexOf_rotation]

theorem split_vertex_refines_ambient (a b : Dart E)
    (hv : M.vertexOf a = M.vertexOf b) {x y : Dart E}
    (h : (vertexSwitch M a b).vertexOf x = (vertexSwitch M a b).vertexOf y) :
    M.vertexOf x = M.vertexOf y := by
  have hc := ((vertexSwitch M a b).vertexOf_eq_iff x y).mp h
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  have hp : ∀ m : ℕ,
      M.vertexOf (((vertexSwitch M a b).rotation ^ m) x) = M.vertexOf x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply,
        split_rotation_preserves_ambient_vertex M a b hv, ih]
  rw [← hn]
  exact (hp n).symm

theorem beltReduction_detached_support (i : Fin k) :
    vertexSupport (beltReductionMap M B i)
      ((beltReductionMap M B i).vertexOf (B.beta i)) =
      beltLeftSupport M B i := by
  ext d
  let a := B.alpha (beltNext i)
  let b := B.beta i
  have hv : M.vertexOf a = M.vertexOf b := belt_alpha_next_vertex M B i
  change (vertexSwitch M a b).vertexOf d = (vertexSwitch M a b).vertexOf b ↔
    d ∈ tutteSectorSupport M a b (belt_sector_sameCycle M B i)
  constructor
  · intro hd
    have hdv := (split_vertex_refines_ambient M a b hv hd).trans hv.symm
    exact (tutteSectorSupport_split_membership M a b d
      (belt_sector_sameCycle M B i) (belt_alpha_next_ne_beta M B i) hdv).mpr hd.symm
  · intro hd
    have hdv := tutteSectorSupport_subset_vertex M a b
      (belt_sector_sameCycle M B i) hd
    exact ((tutteSectorSupport_split_membership M a b d
      (belt_sector_sameCycle M B i) (belt_alpha_next_ne_beta M B i) hdv).mp hd).symm

end ReductionConnectivity










section RemainingLeftSectors

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltReduction_preserves_left_path (hB : IsAdmissibleBelt M B)
    (i j : Fin k) (hij : i ≠ j) (n : ℕ)
    (hn : n < (cyclicIndex M.rotation (B.alpha (beltNext i))
      (B.beta i) (belt_sector_sameCycle M B i)).val) :
    (beltReductionMap M B j).rotation ((M.rotation ^ n) (B.alpha (beltNext i))) =
      M.rotation ((M.rotation ^ n) (B.alpha (beltNext i))) := by
  let a : Dart E := B.alpha (beltNext i)
  let b : Dart E := B.beta i
  let c : Dart E := B.alpha (beltNext j)
  let d : Dart E := B.beta j
  let x := (M.rotation ^ n) a
  have hnab : n < (cyclicIndex M.rotation a b (belt_sector_sameCycle M B i)).val := hn
  have hdj : d ∈ beltLeftSupport M B j :=
    properSector_end_mem M c d (belt_sector_sameCycle M B j)
      (belt_alpha_next_ne_beta M B j)
  have hxd : x ≠ d := by
    intro he
    rcases properSector_predecessor_cases M a b (belt_sector_sameCycle M B i)
      (belt_alpha_next_ne_beta M B i) n hn with ha | ⟨hm, _⟩
    · exact B.alpha_ne_beta (beltNext i) j (ha.symm.trans he)
    · have hmi : x ∈ beltLeftSupport M B i := hm
      exact Set.disjoint_left.mp (hB i j hij) hmi (he.symm ▸ hdj)
  have hxc : x ≠ c := by
    intro he
    have hmi : M.rotation x ∈ beltLeftSupport M B i := by
      change M.rotation ((M.rotation ^ n) a) ∈ tutteSector M a b (belt_sector_sameCycle M B i)
      have hp : (M.rotation ^ (n + 1)) (a : Dart E) = M.rotation ((M.rotation ^ n) (a : Dart E)) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [← hp]
      exact properSector_pow_mem M a b (belt_sector_sameCycle M B i)
        (belt_alpha_next_ne_beta M B i) (n + 1) (by omega) (Nat.succ_le_of_lt hnab)
    have hmj : M.rotation c ∈ beltLeftSupport M B j := by
      change M.rotation c ∈ tutteSector M c d (belt_sector_sameCycle M B j)
      have hp := sectorBetween_length_pos M.rotation c d
        (belt_sector_sameCycle M B j) (belt_alpha_next_ne_beta M B j)
      unfold sectorBetween cyclicSector at hp
      rw [List.length_take] at hp
      simpa only [pow_one] using properSector_pow_mem M c d
        (belt_sector_sameCycle M B j) (belt_alpha_next_ne_beta M B j)
        1 (by omega) (by omega)
    exact Set.disjoint_left.mp (hB i j hij) hmi (by simpa only [he] using hmj)
  exact vertexSwitch_rotation_other M c d x hxc hxd

theorem beltReduction_preserves_left_sector (hB : IsAdmissibleBelt M B)
    (i j : Fin k) (hij : i ≠ j) :
    ∃ h : (beltReductionMap M B j).rotation.SameCycle
        (B.alpha (beltNext i)) (B.beta i),
      tutteSector (beltReductionMap M B j) (B.alpha (beltNext i)) (B.beta i) h =
        beltLeftSector M B i := by
  have ha := beltReduction_preserves_left_path M B hB i j hij
  refine ⟨properSector_sameCycle_of_agreement M (beltReductionMap M B j)
    _ _ (belt_sector_sameCycle M B i) ha, ?_⟩
  exact properSector_eq_of_agreement M (beltReductionMap M B j) _ _
    (belt_sector_sameCycle M B i) (belt_alpha_next_ne_beta M B i) ha

end RemainingLeftSectors


section FaceMerge

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem switch_merges_distinct_faces (a b : Dart E)
    (h : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b)) :
    (vertexSwitch M a b).faceOf (Dart.reverse a) =
      (vertexSwitch M a b).faceOf (Dart.reverse b) := by
  apply ((vertexSwitch M a b).faceOf_eq_iff _ _).mpr
  rw [vertexSwitch_facePerm]
  exact swapSuccessors_merge_sameCycle M.facePerm _ _
    (fun he => h ((M.faceOf_eq_iff _ _).mpr he))

theorem switch_unaffected_face_iff (a b x y : Dart E)
    (ha : M.faceOf x ≠ M.faceOf (Dart.reverse a))
    (hb : M.faceOf x ≠ M.faceOf (Dart.reverse b)) :
    (vertexSwitch M a b).faceOf x = (vertexSwitch M a b).faceOf y ↔
      M.faceOf x = M.faceOf y := by
  rw [(vertexSwitch M a b).faceOf_eq_iff, M.faceOf_eq_iff, vertexSwitch_facePerm]
  apply swapSuccessors_unaffected_sameCycle_iff
  exact ⟨fun h => ha ((M.faceOf_eq_iff _ _).mpr h),
    fun h => hb ((M.faceOf_eq_iff _ _).mpr h)⟩

theorem switch_merged_face_no_external (a b x : Dart E)
    (h : (vertexSwitch M a b).faceOf x =
      (vertexSwitch M a b).faceOf (Dart.reverse a)) :
    M.faceOf x = M.faceOf (Dart.reverse a) ∨
      M.faceOf x = M.faceOf (Dart.reverse b) := by
  simp only [RotationMap.faceOf_eq_iff, vertexSwitch_facePerm] at h
  simp only [RotationMap.faceOf_eq_iff]
  rcases swapMerge_sameCycle_subset_union M.facePerm (Dart.reverse a) (Dart.reverse b) x h.symm with ha | hb
  · exact Or.inl ha.symm
  · exact Or.inr hb.symm

end FaceMerge


section FaceMergeExact

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem switch_merged_face_contains (a b x : Dart E)
    (hab : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b))
    (hx : M.faceOf x = M.faceOf (Dart.reverse a) ∨
      M.faceOf x = M.faceOf (Dart.reverse b)) :
    (vertexSwitch M a b).faceOf x =
      (vertexSwitch M a b).faceOf (Dart.reverse a) := by
  simp only [RotationMap.faceOf_eq_iff] at hab hx
  rw [RotationMap.faceOf_eq_iff, vertexSwitch_facePerm]
  apply Equiv.Perm.SameCycle.symm
  apply (swapMerge_union_iff M.facePerm (Dart.reverse a) (Dart.reverse b) (fun h => hab ((M.faceOf_eq_iff _ _).mpr h)) x).mpr
  exact hx.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

theorem switch_merged_face_iff (a b x : Dart E)
    (hab : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b)) :
    (vertexSwitch M a b).faceOf x =
      (vertexSwitch M a b).faceOf (Dart.reverse a) ↔
    M.faceOf x = M.faceOf (Dart.reverse a) ∨
      M.faceOf x = M.faceOf (Dart.reverse b) :=
  ⟨switch_merged_face_no_external M a b x,
    switch_merged_face_contains M a b x hab⟩

theorem switch_merged_face_support (a b : Dart E)
    (hab : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b)) :
    {x : Dart E | (vertexSwitch M a b).faceOf x =
      (vertexSwitch M a b).faceOf (Dart.reverse a)} =
    {x : Dart E | M.faceOf x = M.faceOf (Dart.reverse a)} ∪
    {x : Dart E | M.faceOf x = M.faceOf (Dart.reverse b)} := by
  ext x
  exact switch_merged_face_iff M a b x hab

end FaceMergeExact


section BeltFaceReduction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltReduction_merged_angles (hk : 1 < k) (j : Fin k)
    (x : Angle M) :
    angleFace (beltReductionMap M B j) x =
      angleFace (beltReductionMap M B j) (B.alpha (beltNext j)) ↔
    angleFace M x = B.face (beltNext j) ∨ angleFace M x = B.face j := by
  rw [← B.alpha_face (beltNext j), ← B.beta_face j]
  exact switch_merged_face_iff M (B.alpha (beltNext j)) (B.beta j)
    (Dart.reverse x) (beltReduction_distinct_faces M B hk j)

theorem beltReduction_unaffected_angles (j : Fin k) (x y : Angle M)
    (ha : angleFace M x ≠ B.face (beltNext j))
    (hb : angleFace M x ≠ B.face j) :
    angleFace (beltReductionMap M B j) x =
      angleFace (beltReductionMap M B j) y ↔ angleFace M x = angleFace M y := by
  rw [← B.alpha_face (beltNext j)] at ha
  rw [← B.beta_face j] at hb
  exact switch_unaffected_face_iff M (B.alpha (beltNext j)) (B.beta j)
    (Dart.reverse x) (Dart.reverse y) ha hb

theorem beltReduction_preserves_face_incidence (hk : 1 < k)
    (i j : Fin k) :
    angleFace (beltReductionMap M B j) (B.alpha i) =
      angleFace (beltReductionMap M B j) (B.beta i) := by
  by_cases hi : i = j
  · have ha := (beltReduction_merged_angles M B hk j (B.alpha i)).mpr
      (Or.inr ((B.alpha_face i).trans (congrArg B.face hi)))
    have hb := (beltReduction_merged_angles M B hk j (B.beta i)).mpr
      (Or.inr ((B.beta_face i).trans (congrArg B.face hi)))
    exact ha.trans hb.symm
  · by_cases hn : i = beltNext j
    · have ha := (beltReduction_merged_angles M B hk j (B.alpha i)).mpr
        (Or.inl ((B.alpha_face i).trans (congrArg B.face hn)))
      have hb := (beltReduction_merged_angles M B hk j (B.beta i)).mpr
        (Or.inl ((B.beta_face i).trans (congrArg B.face hn)))
      exact ha.trans hb.symm
    · apply (beltReduction_unaffected_angles M B j (B.alpha i) (B.beta i)
        (fun h => hn (B.face_injective ((B.alpha_face i).symm.trans h)))
        (fun h => hi (B.face_injective ((B.alpha_face i).symm.trans h)))).mpr
      exact (B.alpha_face i).trans (B.beta_face i).symm

end BeltFaceReduction


section ReductionIndices

def reducedAlphaIndex {n : ℕ} (i : Fin (n + 1)) : Fin (n + 2) :=
  ⟨if i.val = 0 then 0 else i.val + 1, by split <;> omega⟩

def reducedBetaIndex {n : ℕ} (i : Fin (n + 1)) : Fin (n + 2) :=
  ⟨i.val + 1, by omega⟩

theorem reducedAlphaIndex_eq_succAbove {n : ℕ} (i : Fin (n + 1)) :
    reducedAlphaIndex i = (1 : Fin (n + 2)).succAbove i := by
  by_cases hi : i.val = 0
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < 1; omega)]
    apply Fin.ext
    change (if i.val = 0 then 0 else i.val + 1) = i.val
    simp [hi]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by change 1 ≤ i.val; omega)]
    apply Fin.ext
    change (if i.val = 0 then 0 else i.val + 1) = i.val + 1
    simp [hi]

theorem reducedBetaIndex_eq_succ {n : ℕ} (i : Fin (n + 1)) :
    reducedBetaIndex i = i.succ := rfl

theorem reducedAlphaIndex_injective (n : ℕ) :
    Function.Injective (@reducedAlphaIndex n) := by
  intro i j h
  apply Fin.succAbove_right_injective (p := (1 : Fin (n + 2)))
  simpa only [reducedAlphaIndex_eq_succAbove] using h

theorem reducedBetaIndex_injective (n : ℕ) :
    Function.Injective (@reducedBetaIndex n) := by
  intro i j h
  apply Fin.succ_injective
  simpa only [reducedBetaIndex_eq_succ] using h

theorem reducedAlphaIndex_ne_one {n : ℕ} (i : Fin (n + 1)) :
    (reducedAlphaIndex i).val ≠ 1 := by
  intro h
  apply Fin.succAbove_ne (1 : Fin (n + 2)) i
  rw [← reducedAlphaIndex_eq_succAbove]
  exact Fin.ext h

theorem reducedBetaIndex_ne_zero {n : ℕ} (i : Fin (n + 1)) :
    reducedBetaIndex i ≠ 0 := by
  rw [reducedBetaIndex_eq_succ]
  exact Fin.succ_ne_zero i

theorem reducedAlphaIndex_next {n : ℕ} (i : Fin (n + 1)) :
    reducedAlphaIndex (beltNext i) = beltNext (reducedBetaIndex i) := by
  rw [beltNext_eq_mod i, beltNext_eq_mod (reducedBetaIndex i)]
  apply Fin.ext
  change (if (i.val + 1) % (n + 1) = 0 then 0
    else (i.val + 1) % (n + 1) + 1) = (i.val + 1 + 1) % (n + 2)
  by_cases hi : i.val + 1 < n + 1
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show i.val + 1 + 1 < n + 2 by omega)]
    simp
  · have he : i.val + 1 = n + 1 := by omega
    rw [he, Nat.mod_self]
    have hh : n + 1 + 1 = n + 2 := by omega
    rw [hh, Nat.mod_self]
    simp

end ReductionIndices


section ReducedFaceData

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

def reducedMap : RotationMap E := beltReductionMap M B 0

def reducedFace (i : Fin (n + 1)) : (reducedMap M B).Face :=
  angleFace (reducedMap M B) (B.beta (reducedBetaIndex i))

theorem reducedFace_alpha (i : Fin (n + 1)) :
    angleFace (reducedMap M B) (B.alpha (reducedAlphaIndex i)) =
      reducedFace M B i := by
  by_cases hi : i.val = 0
  · have ha : reducedAlphaIndex i = 0 := by
      apply Fin.ext
      simp [reducedAlphaIndex, hi]
    have hb : reducedBetaIndex i = beltNext (0 : Fin (n + 2)) := by
      apply Fin.ext
      change i.val + 1 = (0 + 1) % (n + 2)
      rw [hi, Nat.mod_eq_of_lt (show 0 + 1 < n + 2 by omega)]
    change angleFace (beltReductionMap M B 0) (B.alpha (reducedAlphaIndex i)) =
      angleFace (beltReductionMap M B 0) (B.beta (reducedBetaIndex i))
    rw [ha, hb]
    have h₁ := (beltReduction_merged_angles M B (by omega) 0 (B.alpha 0)).mpr
      (Or.inr (B.alpha_face 0))
    have h₂ := (beltReduction_merged_angles M B (by omega) 0
      (B.beta (beltNext 0))).mpr (Or.inl (B.beta_face (beltNext 0)))
    exact h₁.trans h₂.symm
  · have he : reducedAlphaIndex i = reducedBetaIndex i := by
      apply Fin.ext
      simp [reducedAlphaIndex, reducedBetaIndex, hi]
    change angleFace (beltReductionMap M B 0) (B.alpha (reducedAlphaIndex i)) =
      angleFace (beltReductionMap M B 0) (B.beta (reducedBetaIndex i))
    rw [he]
    exact beltReduction_preserves_face_incidence M B (by omega) (reducedBetaIndex i) 0

theorem reducedFace_injective : Function.Injective (reducedFace M B) := by
  intro i j h
  have hn : ∀ t : Fin (n + 1), t.val ≠ 0 →
      reducedBetaIndex t ≠ beltNext (0 : Fin (n + 2)) := by
    intro t ht he
    have hv := congrArg Fin.val he
    change t.val + 1 = (0 + 1) % (n + 2) at hv
    rw [Nat.mod_eq_of_lt (show 0 + 1 < n + 2 by omega)] at hv
    omega
  have haux : ∀ p q : Fin (n + 1), p.val ≠ 0 →
      reducedFace M B p = reducedFace M B q → p = q := by
    intro p q hp he
    apply reducedBetaIndex_injective n
    apply B.face_injective
    have hf := (beltReduction_unaffected_angles M B 0
      (B.beta (reducedBetaIndex p)) (B.beta (reducedBetaIndex q))
      (fun hh => hn p hp (B.face_injective ((B.beta_face _).symm.trans hh)))
      (fun hh => reducedBetaIndex_ne_zero p
        (B.face_injective ((B.beta_face _).symm.trans hh)))).mp he
    exact (B.beta_face _).symm.trans (hf.trans (B.beta_face _))
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · exact (haux j i hj h.symm).symm
  · exact haux i j hi h

end ReducedFaceData



section ReducedBeltConstruction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

def reducedBelt (hB : IsAdmissibleBelt M B) :
    Belt (reducedMap M B) (n + 1) where
  positive := by omega
  alpha := fun i => B.alpha (reducedAlphaIndex i)
  beta := fun i => B.beta (reducedBetaIndex i)
  face := reducedFace M B
  face_injective := reducedFace_injective M B
  alpha_ne_beta := fun i j => B.alpha_ne_beta (reducedAlphaIndex i) (reducedBetaIndex j)
  alpha_face := reducedFace_alpha M B
  beta_face := fun _ => rfl
  vertex_incidence := by
    intro i
    change (reducedMap M B).vertexOf (B.beta (reducedBetaIndex i)) =
      (reducedMap M B).vertexOf (B.alpha (reducedAlphaIndex (beltNext i)))
    rw [reducedAlphaIndex_next]
    obtain ⟨h, _⟩ := beltReduction_preserves_left_sector M B hB
      (reducedBetaIndex i) 0 (reducedBetaIndex_ne_zero i)
    exact ((reducedMap M B).vertexOf_eq_iff _ _).mpr h.symm

theorem reducedBelt_leftSector (hB : IsAdmissibleBelt M B)
    (i : Fin (n + 1)) :
    beltLeftSector (reducedMap M B) (reducedBelt M B hB) i =
      beltLeftSector M B (reducedBetaIndex i) := by
  obtain ⟨h, he⟩ := beltReduction_preserves_left_sector M B hB
    (reducedBetaIndex i) 0 (reducedBetaIndex_ne_zero i)
  unfold beltLeftSector
  change tutteSector (reducedMap M B)
    (B.alpha (reducedAlphaIndex (beltNext i))) (B.beta (reducedBetaIndex i)) _ =
      tutteSector M (B.alpha (beltNext (reducedBetaIndex i)))
        (B.beta (reducedBetaIndex i)) _
  calc
    _ = tutteSector (reducedMap M B) (B.alpha (beltNext (reducedBetaIndex i))) (B.beta (reducedBetaIndex i)) h :=
      tutteSector_endpoint_congr (reducedMap M B) _ _ _ _ _ h (congrArg B.alpha (reducedAlphaIndex_next i)) rfl
    _ = _ := he

theorem reducedBelt_leftSupport (hB : IsAdmissibleBelt M B)
    (i : Fin (n + 1)) :
    beltLeftSupport (reducedMap M B) (reducedBelt M B hB) i =
      beltLeftSupport M B (reducedBetaIndex i) := by
  unfold beltLeftSupport
  rw [reducedBelt_leftSector M B hB i]

theorem reducedBelt_admissible (hB : IsAdmissibleBelt M B) :
    IsAdmissibleBelt (reducedMap M B) (reducedBelt M B hB) := by
  intro i j hij
  rw [reducedBelt_leftSupport M B hB i, reducedBelt_leftSupport M B hB j]
  exact hB _ _ (fun h => hij (reducedBetaIndex_injective n h))

end ReducedBeltConstruction










section SectorMergeLength

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_merge_length (a b c d : Dart E)
    (hab : M.rotation.SameCycle a b) (hbc : ¬ M.rotation.SameCycle b c)
    (hcd : M.rotation.SameCycle c d) (habne : a ≠ b) (hcdne : c ≠ d)
    (hq : 0 < (cyclicIndex M.rotation c d hcd).val) :
    (tutteSector (vertexSwitch M b c) a d
      (merge_path_sameCycle M.rotation a b c d hab hbc hcd hq)).length =
    (tutteSector M a b hab).length + (tutteSector M c d hcd).length := by
  have had : a ≠ d := by
    intro he
    apply hbc
    exact hab.symm.trans (he ▸ hcd.symm)
  calc
    _ = (cyclicIndex (vertexSwitch M b c).rotation a d (merge_path_sameCycle M.rotation a b c d hab hbc hcd hq)).val :=
      properSector_length (vertexSwitch M b c) a d _ had
    _ = (cyclicIndex M.rotation a b hab).val + (cyclicIndex M.rotation c d hcd).val :=
      cyclicIndex_merge_add M.rotation a b c d hab hbc hcd hq
    _ = _ := congrArg₂ Nat.add (properSector_length M a b hab habne).symm (properSector_length M c d hcd hcdne).symm

end SectorMergeLength


section SectorMergeConcatenation

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_merge_append (a b c d : Dart E)
    (hab : M.rotation.SameCycle a b) (hbc : ¬ M.rotation.SameCycle b c)
    (hcd : M.rotation.SameCycle c d) (habne : a ≠ b) (hcdne : c ≠ d)
    (hq : 0 < (cyclicIndex M.rotation c d hcd).val) :
    tutteSector (vertexSwitch M b c) a d
      (merge_path_sameCycle M.rotation a b c d hab hbc hcd hq) =
    tutteSector M a b hab ++ tutteSector M c d hcd := by
  have had : a ≠ d := by
    intro he
    apply hbc
    exact hab.symm.trans (he ▸ hcd.symm)
  let N := vertexSwitch M b c
  let ht : N.rotation.SameCycle a d :=
    merge_path_sameCycle M.rotation a b c d hab hbc hcd hq
  let L := tutteSector M a b hab
  let R := tutteSector M c d hcd
  have hp : L.length = (cyclicIndex M.rotation a b hab).val :=
    properSector_length M a b hab habne
  have hr : R.length = (cyclicIndex M.rotation c d hcd).val :=
    properSector_length M c d hcd hcdne
  change tutteSector N a d ht = L ++ R
  apply List.ext_getElem
  · rw [List.length_append]
    exact properSector_merge_length M a b c d hab hbc hcd habne hcdne hq
  · intro j hj hk
    rw [properSector_getElem_pow N a d ht had j hj]
    by_cases hl : j < L.length
    · rw [List.getElem_append_left hl]
      change (N.rotation ^ (j + 1)) a = (tutteSector M a b hab)[j]
      rw [properSector_getElem_pow M a b hab habne j hl]
      exact merge_path_before_switch M.rotation a b c hab hbc (j + 1) (by omega)
    · rw [List.getElem_append_right (Nat.le_of_not_gt hl)]
      have hm : j - L.length < R.length := by
        rw [List.length_append] at hk
        omega
      change (N.rotation ^ (j + 1)) a = (tutteSector M c d hcd)[j - L.length]
      rw [properSector_getElem_pow M c d hcd hcdne (j - L.length) hm]
      have he := merge_path_composed M.rotation a b c d hab hbc hcd
        (j - L.length) (by omega)
      have ha : (cyclicIndex M.rotation a b hab).val + (j - L.length + 1) = j + 1 := by omega
      rw [ha] at he
      exact he

end SectorMergeConcatenation


section DualReductionPreparation

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)


omit [Fintype E] [DecidableEq E] in
theorem dualAngleEquiv_eq_reverse (a : Angle M) :
    (dualAngleEquiv M a : Dart E) = Dart.reverse a := by
  rfl

variable {k : ℕ} (B : Belt M k)

omit [Fintype E] in
theorem beltReduction_dual_switch (j : Fin k) :
    (beltReductionMap M B j).dual =
      vertexSwitch M.dual (dualAngleEquiv M (B.alpha (beltNext j)))
        (dualAngleEquiv M (B.beta j)) := by
  exact vertexSwitch_dual M (B.alpha (beltNext j)) (B.beta j)

omit [Fintype E] [DecidableEq E] in
theorem beltReduction_dual_distinct_orbits (hk : 1 < k) (j : Fin k) :
    ¬ M.dual.rotation.SameCycle (dualAngleEquiv M (B.beta j))
      (dualAngleEquiv M (B.alpha (beltNext j))) := by
  intro h
  have he := (M.dual.vertexOf_eq_iff _ _).mpr h
  change angleVertex M.dual (dualAngleEquiv M (B.beta j)) =
    angleVertex M.dual (dualAngleEquiv M (B.alpha (beltNext j))) at he
  rw [belt_dual_beta_vertex M B j, belt_dual_alpha_vertex M B (beltNext j)] at he
  exact beltNext_ne_self hk j (B.face_injective he.symm)

end DualReductionPreparation


section DualLeftSegmentMerge

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltReduction_leftSegment_merge (hk : 1 < k) (j : Fin k) :
    ∃ h : (vertexSwitch M.dual (dualAngleEquiv M (B.beta j))
        (dualAngleEquiv M (B.alpha (beltNext j)))).rotation.SameCycle
        (dualAngleEquiv M (B.alpha j)) (dualAngleEquiv M (B.beta (beltNext j))),
      tutteSector (vertexSwitch M.dual (dualAngleEquiv M (B.beta j))
        (dualAngleEquiv M (B.alpha (beltNext j))))
        (dualAngleEquiv M (B.alpha j)) (dualAngleEquiv M (B.beta (beltNext j))) h =
      beltLeftSegment M B j ++ beltLeftSegment M B (beltNext j) := by
  let a : Dart E := dualAngleEquiv M (B.alpha j)
  let b : Dart E := dualAngleEquiv M (B.beta j)
  let c : Dart E := dualAngleEquiv M (B.alpha (beltNext j))
  let d : Dart E := dualAngleEquiv M (B.beta (beltNext j))
  have hab : M.dual.rotation.SameCycle a b := belt_dual_angles_sameCycle M B j
  have hcd : M.dual.rotation.SameCycle c d := belt_dual_angles_sameCycle M B (beltNext j)
  have hbc : ¬ M.dual.rotation.SameCycle b c := beltReduction_dual_distinct_orbits M B hk j
  have habne : a ≠ b := belt_dual_angles_ne M B j
  have hcdne : c ≠ d := belt_dual_angles_ne M B (beltNext j)
  have hq := properSector_index_pos M.dual c d hcd hcdne
  refine ⟨merge_path_sameCycle M.dual.rotation a b c d hab hbc hcd hq, ?_⟩
  exact properSector_merge_append M.dual a b c d hab hbc hcd habne hcdne hq

end DualLeftSegmentMerge


section DualRightSegmentMerge

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltReduction_rightSegment_merge (hk : 1 < k) (j : Fin k) :
    ∃ h : (vertexSwitch M.dual (dualAngleEquiv M (B.alpha (beltNext j)))
        (dualAngleEquiv M (B.beta j))).rotation.SameCycle
        (dualAngleEquiv M (B.beta (beltNext j))) (dualAngleEquiv M (B.alpha j)),
      tutteSector (vertexSwitch M.dual (dualAngleEquiv M (B.alpha (beltNext j)))
        (dualAngleEquiv M (B.beta j)))
        (dualAngleEquiv M (B.beta (beltNext j))) (dualAngleEquiv M (B.alpha j)) h =
      beltRightSegment M B (beltNext j) ++ beltRightSegment M B j := by
  let a : Dart E := dualAngleEquiv M (B.beta (beltNext j))
  let b : Dart E := dualAngleEquiv M (B.alpha (beltNext j))
  let c : Dart E := dualAngleEquiv M (B.beta j)
  let d : Dart E := dualAngleEquiv M (B.alpha j)
  have hab : M.dual.rotation.SameCycle a b := (belt_dual_angles_sameCycle M B (beltNext j)).symm
  have hcd : M.dual.rotation.SameCycle c d := (belt_dual_angles_sameCycle M B j).symm
  have hbc : ¬ M.dual.rotation.SameCycle b c := by
    intro h
    exact beltReduction_dual_distinct_orbits M B hk j h.symm
  have habne : a ≠ b := Ne.symm (belt_dual_angles_ne M B (beltNext j))
  have hcdne : c ≠ d := Ne.symm (belt_dual_angles_ne M B j)
  have hq := properSector_index_pos M.dual c d hcd hcdne
  refine ⟨merge_path_sameCycle M.dual.rotation a b c d hab hbc hcd hq, ?_⟩
  exact properSector_merge_append M.dual a b c d hab hbc hcd habne hcdne hq

end DualRightSegmentMerge


section SectorTransport

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

omit [Fintype E] in
theorem vertexSwitch_commute_arguments (a b : Dart E) :
    vertexSwitch M a b = vertexSwitch M b a := by
  have hr : (vertexSwitch M a b).rotation = (vertexSwitch M b a).rotation :=
    swapSuccessors_comm M.rotation a b
  cases M
  exact congrArg RotationMap.mk hr

theorem tutteSector_map_congr (N : RotationMap E) (he : M = N)
    (a b : Dart E) (hM : M.rotation.SameCycle a b)
    (hN : N.rotation.SameCycle a b) :
    tutteSector M a b hM = tutteSector N a b hN := by
  subst N
  rfl

variable {k : ℕ} (B : Belt M k)

omit [Fintype E] in
theorem beltReduction_dual_switch_reversed (j : Fin k) :
    (beltReductionMap M B j).dual =
      vertexSwitch M.dual (dualAngleEquiv M (B.beta j))
        (dualAngleEquiv M (B.alpha (beltNext j))) := by
  exact (beltReduction_dual_switch M B j).trans
    (vertexSwitch_commute_arguments M.dual _ _)

end SectorTransport


section DualMergedSegmentTransport

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltReduction_leftSegment_transport (hk : 1 < k) (j : Fin k)
    (h : (beltReductionMap M B j).dual.rotation.SameCycle
      (dualAngleEquiv M (B.alpha j)) (dualAngleEquiv M (B.beta (beltNext j)))) :
    tutteSector (beltReductionMap M B j).dual
      (dualAngleEquiv M (B.alpha j)) (dualAngleEquiv M (B.beta (beltNext j))) h =
      beltLeftSegment M B j ++ beltLeftSegment M B (beltNext j) := by
  obtain ⟨ht, he⟩ := beltReduction_leftSegment_merge M B hk j
  exact (tutteSector_map_congr (beltReductionMap M B j).dual _
    (beltReduction_dual_switch_reversed M B j) _ _ h ht).trans he

theorem beltReduction_rightSegment_transport (hk : 1 < k) (j : Fin k)
    (h : (beltReductionMap M B j).dual.rotation.SameCycle
      (dualAngleEquiv M (B.beta (beltNext j))) (dualAngleEquiv M (B.alpha j))) :
    tutteSector (beltReductionMap M B j).dual
      (dualAngleEquiv M (B.beta (beltNext j))) (dualAngleEquiv M (B.alpha j)) h =
      beltRightSegment M B (beltNext j) ++ beltRightSegment M B j := by
  obtain ⟨ht, he⟩ := beltReduction_rightSegment_merge M B hk j
  exact (tutteSector_map_congr (beltReductionMap M B j).dual _
    (beltReduction_dual_switch M B j) _ _ h ht).trans he

end DualMergedSegmentTransport


section UnaffectedSector

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem switch_unaffected_sector_path (a b c d : Dart E)
    (hab : M.rotation.SameCycle a b)
    (hc : ¬ M.rotation.SameCycle a c)
    (hd : ¬ M.rotation.SameCycle a d)
    (j : ℕ) (_hj : j < (cyclicIndex M.rotation a b hab).val) :
    (vertexSwitch M c d).rotation ((M.rotation ^ j) a) =
      M.rotation ((M.rotation ^ j) a) := by
  have hx : M.rotation.SameCycle a ((M.rotation ^ j) a) := by
    refine ⟨(j : ℤ), ?_⟩
    rw [zpow_natCast]
  apply vertexSwitch_rotation_other
  · intro he
    exact hc (he ▸ hx)
  · intro he
    exact hd (he ▸ hx)

theorem switch_unaffected_sector (a b c d : Dart E)
    (hab : M.rotation.SameCycle a b) (hne : a ≠ b)
    (hc : ¬ M.rotation.SameCycle a c)
    (hd : ¬ M.rotation.SameCycle a d) :
    ∃ h : (vertexSwitch M c d).rotation.SameCycle a b,
      tutteSector (vertexSwitch M c d) a b h = tutteSector M a b hab := by
  have hp := switch_unaffected_sector_path M a b c d hab hc hd
  refine ⟨properSector_sameCycle_of_agreement M (vertexSwitch M c d) a b hab hp, ?_⟩
  exact properSector_eq_of_agreement M (vertexSwitch M c d) a b hab hne hp

end UnaffectedSector

section DualUnaffectedSegments

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

omit [Fintype E] [DecidableEq E] in
theorem beltReduction_dual_unaffected_orbits (i j : Fin k)
    (hij : i ≠ j) (hin : i ≠ beltNext j) :
    (¬ M.dual.rotation.SameCycle (dualAngleEquiv M (B.alpha i))
      (dualAngleEquiv M (B.beta j))) ∧
    (¬ M.dual.rotation.SameCycle (dualAngleEquiv M (B.alpha i))
      (dualAngleEquiv M (B.alpha (beltNext j)))) := by
  constructor
  · intro h
    have he := (M.dual.vertexOf_eq_iff _ _).mpr h
    change angleVertex M.dual (dualAngleEquiv M (B.alpha i)) =
      angleVertex M.dual (dualAngleEquiv M (B.beta j)) at he
    rw [belt_dual_alpha_vertex M B i, belt_dual_beta_vertex M B j] at he
    exact hij (B.face_injective he)
  · intro h
    have he := (M.dual.vertexOf_eq_iff _ _).mpr h
    change angleVertex M.dual (dualAngleEquiv M (B.alpha i)) =
      angleVertex M.dual (dualAngleEquiv M (B.alpha (beltNext j))) at he
    rw [belt_dual_alpha_vertex M B i, belt_dual_alpha_vertex M B (beltNext j)] at he
    exact hin (B.face_injective he)

theorem beltReduction_leftSegment_unaffected (i j : Fin k)
    (hij : i ≠ j) (hin : i ≠ beltNext j)
    (h : (beltReductionMap M B j).dual.rotation.SameCycle
      (dualAngleEquiv M (B.alpha i)) (dualAngleEquiv M (B.beta i))) :
    tutteSector (beltReductionMap M B j).dual
      (dualAngleEquiv M (B.alpha i)) (dualAngleEquiv M (B.beta i)) h =
      beltLeftSegment M B i := by
  obtain ⟨hb, ha⟩ := beltReduction_dual_unaffected_orbits M B i j hij hin
  obtain ⟨ht, he⟩ := switch_unaffected_sector M.dual
    (dualAngleEquiv M (B.alpha i)) (dualAngleEquiv M (B.beta i))
    (dualAngleEquiv M (B.alpha (beltNext j))) (dualAngleEquiv M (B.beta j))
    (belt_dual_angles_sameCycle M B i) (belt_dual_angles_ne M B i) ha hb
  exact (tutteSector_map_congr (beltReductionMap M B j).dual _
    (beltReduction_dual_switch M B j) _ _ h ht).trans he

theorem beltReduction_rightSegment_unaffected (i j : Fin k)
    (hij : i ≠ j) (hin : i ≠ beltNext j)
    (h : (beltReductionMap M B j).dual.rotation.SameCycle
      (dualAngleEquiv M (B.beta i)) (dualAngleEquiv M (B.alpha i))) :
    tutteSector (beltReductionMap M B j).dual
      (dualAngleEquiv M (B.beta i)) (dualAngleEquiv M (B.alpha i)) h =
      beltRightSegment M B i := by
  obtain ⟨hb, ha⟩ := beltReduction_dual_unaffected_orbits M B i j hij hin
  have hi := belt_dual_angles_sameCycle M B i
  obtain ⟨ht, he⟩ := switch_unaffected_sector M.dual
    (dualAngleEquiv M (B.beta i)) (dualAngleEquiv M (B.alpha i))
    (dualAngleEquiv M (B.alpha (beltNext j))) (dualAngleEquiv M (B.beta j))
    hi.symm (Ne.symm (belt_dual_angles_ne M B i))
    (fun hx => ha (hi.trans hx)) (fun hx => hb (hi.trans hx))
  exact (tutteSector_map_congr (beltReductionMap M B j).dual _
    (beltReduction_dual_switch M B j) _ _ h ht).trans he

end DualUnaffectedSegments


section ReducedBeltMergedSegments

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedBelt_leftSegment_zero (hB : IsAdmissibleBelt M B) :
    beltLeftSegment (reducedMap M B) (reducedBelt M B hB) 0 =
      beltLeftSegment M B 0 ++ beltLeftSegment M B 1 := by
  have hn : beltNext (0 : Fin (n + 2)) = 1 := by
    apply Fin.ext
    simp [beltNext, Nat.mod_eq_of_lt (show 1 < n + 2 by omega)]
  have ha : (dualAngleEquiv (reducedMap M B) ((reducedBelt M B hB).alpha 0) : Dart E) =
      dualAngleEquiv M (B.alpha 0) := by
    rfl
  have hb : (dualAngleEquiv (reducedMap M B) ((reducedBelt M B hB).beta 0) : Dart E) =
      dualAngleEquiv M (B.beta (beltNext 0)) := by
    rw [hn]
    rfl
  have ht := belt_dual_angles_sameCycle (reducedMap M B) (reducedBelt M B hB) 0
  have hs : (reducedMap M B).dual.rotation.SameCycle
      (dualAngleEquiv M (B.alpha 0)) (dualAngleEquiv M (B.beta (beltNext 0))) := by
    rw [← ha, ← hb]
    exact ht
  calc
    _ = tutteSector (reducedMap M B).dual _ _ hs :=
      tutteSector_endpoint_congr (reducedMap M B).dual _ _ _ _ ht hs ha hb
    _ = beltLeftSegment M B 0 ++ beltLeftSegment M B (beltNext 0) :=
      beltReduction_leftSegment_transport M B (by omega) 0 hs
    _ = _ := by rw [hn]

theorem reducedBelt_rightSegment_zero (hB : IsAdmissibleBelt M B) :
    beltRightSegment (reducedMap M B) (reducedBelt M B hB) 0 =
      beltRightSegment M B 1 ++ beltRightSegment M B 0 := by
  have hn : beltNext (0 : Fin (n + 2)) = 1 := by
    apply Fin.ext
    simp [beltNext, Nat.mod_eq_of_lt (show 1 < n + 2 by omega)]
  have ha : (dualAngleEquiv (reducedMap M B) ((reducedBelt M B hB).alpha 0) : Dart E) =
      dualAngleEquiv M (B.alpha 0) := by
    rfl
  have hb : (dualAngleEquiv (reducedMap M B) ((reducedBelt M B hB).beta 0) : Dart E) =
      dualAngleEquiv M (B.beta (beltNext 0)) := by
    rw [hn]
    rfl
  have ht := (belt_dual_angles_sameCycle (reducedMap M B) (reducedBelt M B hB) 0).symm
  have hs : (reducedMap M B).dual.rotation.SameCycle
      (dualAngleEquiv M (B.beta (beltNext 0))) (dualAngleEquiv M (B.alpha 0)) := by
    rw [← hb, ← ha]
    exact ht
  calc
    _ = tutteSector (reducedMap M B).dual _ _ hs :=
      tutteSector_endpoint_congr (reducedMap M B).dual _ _ _ _ ht hs hb ha
    _ = beltRightSegment M B (beltNext 0) ++ beltRightSegment M B 0 :=
      beltReduction_rightSegment_transport M B (by omega) 0 hs
    _ = _ := by rw [hn]

end ReducedBeltMergedSegments


section ReducedBeltUnaffectedSegments

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedIndices_eq_of_ne_zero (i : Fin (n + 1)) (hi : i ≠ 0) :
    reducedAlphaIndex i = reducedBetaIndex i := by
  have hv : i.val ≠ 0 := by
    intro h
    apply hi
    exact Fin.ext h
  apply Fin.ext
  simp [reducedAlphaIndex, reducedBetaIndex, hv]

theorem reducedBetaIndex_ne_next_zero (i : Fin (n + 1)) (hi : i ≠ 0) :
    reducedBetaIndex i ≠ beltNext (0 : Fin (n + 2)) := by
  intro h
  have hv := congrArg Fin.val h
  have hn : (beltNext (0 : Fin (n + 2))).val = 1 := by
    simp [beltNext, Nat.mod_eq_of_lt (show 1 < n + 2 by omega)]
  rw [hn] at hv
  change i.val + 1 = 1 at hv
  apply hi
  apply Fin.ext
  change i.val = 0
  omega

theorem reducedBelt_leftSegment_nonzero (hB : IsAdmissibleBelt M B)
    (i : Fin (n + 1)) (hi : i ≠ 0) :
    beltLeftSegment (reducedMap M B) (reducedBelt M B hB) i =
      beltLeftSegment M B (reducedBetaIndex i) := by
  have ha : (dualAngleEquiv (reducedMap M B) ((reducedBelt M B hB).alpha i) : Dart E) =
      dualAngleEquiv M (B.alpha (reducedBetaIndex i)) := by
    change Dart.reverse (B.alpha (reducedAlphaIndex i)) = Dart.reverse (B.alpha (reducedBetaIndex i))
    rw [reducedIndices_eq_of_ne_zero i hi]
  have hb : (dualAngleEquiv (reducedMap M B) ((reducedBelt M B hB).beta i) : Dart E) =
      dualAngleEquiv M (B.beta (reducedBetaIndex i)) := by rfl
  have ht := belt_dual_angles_sameCycle (reducedMap M B) (reducedBelt M B hB) i
  have hs : (reducedMap M B).dual.rotation.SameCycle
      (dualAngleEquiv M (B.alpha (reducedBetaIndex i)))
      (dualAngleEquiv M (B.beta (reducedBetaIndex i))) := by
    rw [← ha, ← hb]
    exact ht
  have hz : reducedBetaIndex i ≠ 0 := by
    intro h
    exact reducedBetaIndex_ne_zero i h
  calc
    _ = tutteSector (reducedMap M B).dual _ _ hs :=
      tutteSector_endpoint_congr (reducedMap M B).dual _ _ _ _ ht hs ha hb
    _ = _ := beltReduction_leftSegment_unaffected M B (reducedBetaIndex i) 0
      hz (reducedBetaIndex_ne_next_zero i hi) hs

theorem reducedBelt_rightSegment_nonzero (hB : IsAdmissibleBelt M B)
    (i : Fin (n + 1)) (hi : i ≠ 0) :
    beltRightSegment (reducedMap M B) (reducedBelt M B hB) i =
      beltRightSegment M B (reducedBetaIndex i) := by
  have ha : (dualAngleEquiv (reducedMap M B) ((reducedBelt M B hB).alpha i) : Dart E) =
      dualAngleEquiv M (B.alpha (reducedBetaIndex i)) := by
    change Dart.reverse (B.alpha (reducedAlphaIndex i)) = Dart.reverse (B.alpha (reducedBetaIndex i))
    rw [reducedIndices_eq_of_ne_zero i hi]
  have hb : (dualAngleEquiv (reducedMap M B) ((reducedBelt M B hB).beta i) : Dart E) =
      dualAngleEquiv M (B.beta (reducedBetaIndex i)) := by rfl
  have ht := (belt_dual_angles_sameCycle (reducedMap M B) (reducedBelt M B hB) i).symm
  have hs : (reducedMap M B).dual.rotation.SameCycle
      (dualAngleEquiv M (B.beta (reducedBetaIndex i)))
      (dualAngleEquiv M (B.alpha (reducedBetaIndex i))) := by
    rw [← hb, ← ha]
    exact ht
  have hz : reducedBetaIndex i ≠ 0 := by
    intro h
    exact reducedBetaIndex_ne_zero i h
  calc
    _ = tutteSector (reducedMap M B).dual _ _ hs :=
      tutteSector_endpoint_congr (reducedMap M B).dual _ _ _ _ ht hs hb ha
    _ = _ := beltReduction_rightSegment_unaffected M B (reducedBetaIndex i) 0
      hz (reducedBetaIndex_ne_next_zero i hi) hs

end ReducedBeltUnaffectedSegments



section ReducedLeftSwirl

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedBelt_leftSwirlList (hB : IsAdmissibleBelt M B) :
    beltLeftSwirlList (reducedMap M B) (reducedBelt M B hB) =
      beltLeftSwirlList M B := by
  unfold beltLeftSwirlList
  apply finRange_flatMap_merge_first
  · exact reducedBelt_leftSegment_zero M B hB
  · intro i
    have hi : i.succ ≠ (0 : Fin (n + 1)) := by
      intro h
      have hv := congrArg Fin.val h
      change i.val + 1 = 0 at hv
      omega
    have he : reducedBetaIndex i.succ = i.succ.succ := by
      apply Fin.ext
      rfl
    rw [reducedBelt_leftSegment_nonzero M B hB i.succ hi, he]

theorem reducedBelt_leftSwirl (hB : IsAdmissibleBelt M B) :
    beltLeftSwirl (reducedMap M B) (reducedBelt M B hB) =
      beltLeftSwirl M B := by
  unfold beltLeftSwirl
  exact congrArg List.formPerm (reducedBelt_leftSwirlList M B hB)

end ReducedLeftSwirl



section ReducedRightSwirl

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedBelt_rightSwirlList (hB : IsAdmissibleBelt M B) :
    beltRightSwirlList (reducedMap M B) (reducedBelt M B hB) =
      beltRightSwirlList M B := by
  unfold beltRightSwirlList
  apply finRange_reverse_flatMap_merge_first
  · exact reducedBelt_rightSegment_zero M B hB
  · intro i
    have hi : i.succ ≠ (0 : Fin (n + 1)) := by
      intro h
      have hv := congrArg Fin.val h
      change i.val + 1 = 0 at hv
      omega
    have he : reducedBetaIndex i.succ = i.succ.succ := by
      apply Fin.ext
      rfl
    rw [reducedBelt_rightSegment_nonzero M B hB i.succ hi, he]

theorem reducedBelt_rightSwirl (hB : IsAdmissibleBelt M B) :
    beltRightSwirl (reducedMap M B) (reducedBelt M B hB) =
      beltRightSwirl M B := by
  unfold beltRightSwirl
  exact congrArg List.formPerm (reducedBelt_rightSwirlList M B hB)

end ReducedRightSwirl



section ReducedLeftSweep

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedBelt_leftSweepList_decomposition (hB : IsAdmissibleBelt M B) :
    beltLeftSweepList M B =
      beltLeftSweepList (reducedMap M B) (reducedBelt M B hB) ++
        beltLeftSector M B 0 := by
  unfold beltLeftSweepList
  rw [finRange_reverse_flatMap_remove_first]
  apply congrArg (fun L : List (Dart E) => L ++ beltLeftSector M B 0)
  apply List.flatMap_congr
  intro i _
  have he : reducedBetaIndex i = i.succ := by
    apply Fin.ext
    rfl
  exact ((reducedBelt_leftSector M B hB i).trans
    (congrArg (beltLeftSector M B) he)).symm

end ReducedLeftSweep


section Tutte83Reduction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem tutte83_reduction (hB : IsAdmissibleBelt M B) :
    IsAdmissibleBelt (reducedMap M B) (reducedBelt M B hB) ∧
    (∀ i : Fin (n + 1),
      beltLeftSector (reducedMap M B) (reducedBelt M B hB) i =
        beltLeftSector M B (reducedBetaIndex i)) ∧
    beltLeftSwirl (reducedMap M B) (reducedBelt M B hB) = beltLeftSwirl M B ∧
    beltRightSwirl (reducedMap M B) (reducedBelt M B hB) = beltRightSwirl M B := by
  exact ⟨reducedBelt_admissible M B hB,
    reducedBelt_leftSector M B hB,
    reducedBelt_leftSwirl M B hB,
    reducedBelt_rightSwirl M B hB⟩

theorem tutte83_reduction_connected_planar
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M) :
    (reducedMap M B).DartConnected ∧ CombinatoriallyPlanar (reducedMap M B) := by
  exact ⟨beltReduction_connected M B (by omega) 0 hm,
    beltReduction_planar M B 0 hp⟩

end Tutte83Reduction


section PlanarSeparatingSplit

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem planar_same_face_split_separates (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b)
    (hf : M.faceOf (Dart.reverse a) = M.faceOf (Dart.reverse b))
    (hp : CombinatoriallyPlanar M) :
    ¬ (vertexSwitch M a b).Walk a b := by
  intro hw
  have hg := combinatorialGenus_split_of_same_face_joined M a b hab hv hf hw
  unfold CombinatoriallyPlanar at hp
  omega

theorem planar_same_face_split_two_components (a b : Dart E)
    (hab : a ≠ b) (hv : M.vertexOf a = M.vertexOf b)
    (hf : M.faceOf (Dart.reverse a) = M.faceOf (Dart.reverse b))
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M) :
    componentCount (vertexSwitch M a b) = 2 := by
  rw [vertexSwitch_component_split M a b
    (planar_same_face_split_separates M a b hab hv hf hp),
    componentCount_eq_one_of_connected M hm]

end PlanarSeparatingSplit

section UnitBeltSeparation

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

def unitBeltSplitMap : RotationMap E :=
  vertexSwitch M (B.alpha 0) (B.beta 0)

theorem unitBelt_next_zero : beltNext (0 : Fin 1) = 0 := by
  exact Subsingleton.elim _ _

omit [Fintype E] [DecidableEq E] in
theorem unitBelt_same_vertex :
    M.vertexOf (B.alpha 0) = M.vertexOf (B.beta 0) := by
  have h := B.vertex_incidence 0
  rw [unitBelt_next_zero] at h
  exact h.symm

omit [Fintype E] [DecidableEq E] in
theorem unitBelt_same_face :
    M.faceOf (Dart.reverse (B.alpha 0)) = M.faceOf (Dart.reverse (B.beta 0)) := by
  exact (B.alpha_face 0).trans (B.beta_face 0).symm

theorem unitBelt_split_separates (hp : CombinatoriallyPlanar M) :
    ¬ (unitBeltSplitMap M B).Walk (B.alpha 0) (B.beta 0) := by
  exact planar_same_face_split_separates M _ _ (B.alpha_ne_beta 0 0)
    (unitBelt_same_vertex M B) (unitBelt_same_face M B) hp

theorem unitBelt_split_two_components (hm : M.DartConnected)
    (hp : CombinatoriallyPlanar M) :
    componentCount (unitBeltSplitMap M B) = 2 := by
  exact planar_same_face_split_two_components M _ _ (B.alpha_ne_beta 0 0)
    (unitBelt_same_vertex M B) (unitBelt_same_face M B) hm hp

theorem unitBelt_split_distinct_components (hp : CombinatoriallyPlanar M) :
    componentOf (unitBeltSplitMap M B) (B.alpha 0) ≠
      componentOf (unitBeltSplitMap M B) (B.beta 0) := by
  intro h
  exact unitBelt_split_separates M B hp
    ((componentOf_eq_iff (unitBeltSplitMap M B) _ _).mp h)

end UnitBeltSeparation


section UnitBeltComponentDomains

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

def unitBeltLeftComponent : Component (unitBeltSplitMap M B) :=
  componentOf (unitBeltSplitMap M B) (B.beta 0)

def unitBeltRightComponent : Component (unitBeltSplitMap M B) :=
  componentOf (unitBeltSplitMap M B) (B.alpha 0)

def unitBeltLeftEdges : Set E :=
  {e | edgeComponent (unitBeltSplitMap M B) e = unitBeltLeftComponent M B}

def unitBeltRightEdges : Set E :=
  {e | edgeComponent (unitBeltSplitMap M B) e = unitBeltRightComponent M B}

theorem unitBelt_mem_leftEdges_iff (d : Dart E) :
    d.1 ∈ unitBeltLeftEdges M B ↔
      componentOf (unitBeltSplitMap M B) d = unitBeltLeftComponent M B := by
  exact componentEdgeDomain_mem_iff _ _ d

theorem unitBelt_mem_rightEdges_iff (d : Dart E) :
    d.1 ∈ unitBeltRightEdges M B ↔
      componentOf (unitBeltSplitMap M B) d = unitBeltRightComponent M B := by
  exact componentEdgeDomain_mem_iff _ _ d

theorem unitBelt_leftEdges_nonempty : (unitBeltLeftEdges M B).Nonempty := by
  exact componentEdgeDomain_nonempty (unitBeltSplitMap M B) (B.beta 0)

theorem unitBelt_rightEdges_nonempty : (unitBeltRightEdges M B).Nonempty := by
  exact componentEdgeDomain_nonempty (unitBeltSplitMap M B) (B.alpha 0)

theorem unitBelt_edgeDomains_disjoint (hp : CombinatoriallyPlanar M) :
    Disjoint (unitBeltLeftEdges M B) (unitBeltRightEdges M B) := by
  rw [Set.disjoint_left]
  intro e hl hr
  change edgeComponent (unitBeltSplitMap M B) e = unitBeltLeftComponent M B at hl
  change edgeComponent (unitBeltSplitMap M B) e = unitBeltRightComponent M B at hr
  exact unitBelt_split_distinct_components M B hp (hr.symm.trans hl)

theorem unitBelt_leftEdges_stable (d : Dart E)
    (hd : d.1 ∈ unitBeltLeftEdges M B) :
    ((unitBeltSplitMap M B).rotation d).1 ∈ unitBeltLeftEdges M B := by
  exact componentEdgeDomain_stable _ _ d hd

theorem unitBelt_rightEdges_stable (d : Dart E)
    (hd : d.1 ∈ unitBeltRightEdges M B) :
    ((unitBeltSplitMap M B).rotation d).1 ∈ unitBeltRightEdges M B := by
  exact componentEdgeDomain_stable _ _ d hd

end UnitBeltComponentDomains



section UnitBeltComponentExhaustion

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_components_exhaustive (hm : M.DartConnected)
    (hp : CombinatoriallyPlanar M) (c : Component (unitBeltSplitMap M B)) :
    c = unitBeltLeftComponent M B ∨ c = unitBeltRightComponent M B := by
  apply eq_one_of_two_of_card
  · exact Ne.symm (unitBelt_split_distinct_components M B hp)
  · exact unitBelt_split_two_components M B hm hp

theorem unitBelt_edgeDomains_union (hm : M.DartConnected)
    (hp : CombinatoriallyPlanar M) :
    unitBeltLeftEdges M B ∪ unitBeltRightEdges M B = Set.univ := by
  apply Set.eq_univ_of_forall
  intro e
  exact unitBelt_components_exhaustive M B hm hp
    (edgeComponent (unitBeltSplitMap M B) e)

theorem unitBelt_rightEdges_eq_compl (hm : M.DartConnected)
    (hp : CombinatoriallyPlanar M) :
    unitBeltRightEdges M B = (unitBeltLeftEdges M B)ᶜ := by
  ext e
  change e ∈ unitBeltRightEdges M B ↔ e ∉ unitBeltLeftEdges M B
  constructor
  · intro hr hl
    exact Set.disjoint_left.mp (unitBelt_edgeDomains_disjoint M B hp) hl hr
  · intro hl
    have he : e ∈ unitBeltLeftEdges M B ∪ unitBeltRightEdges M B := by
      rw [unitBelt_edgeDomains_union M B hm hp]
      exact Set.mem_univ e
    exact he.resolve_left hl

end UnitBeltComponentExhaustion








section UnaffectedVertexOrbit

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem split_unaffected_orbit_mem_iff (a b d x : Dart E)
    (ha : M.vertexOf d ≠ M.vertexOf a)
    (hb : M.vertexOf d ≠ M.vertexOf b) :
    x ∈ orbitList (vertexSwitch M a b).rotation d ↔
      x ∈ orbitList M.rotation d := by
  rw [mem_orbitList_iff, mem_orbitList_iff,
    ← RotationMap.vertexOf_eq_iff, ← RotationMap.vertexOf_eq_iff]
  exact vertexSwitch_unaffected_vertex_iff M a b d x ha hb

omit [Fintype E] in
theorem split_unaffected_pow (a b d : Dart E)
    (ha : M.vertexOf d ≠ M.vertexOf a)
    (hb : M.vertexOf d ≠ M.vertexOf b) (n : ℕ) :
    ((vertexSwitch M a b).rotation ^ n) d = (M.rotation ^ n) d := by
  change ((swapSuccessors M.rotation a b) ^ n) d = _
  apply swapSuccessors_pow_eq_of_avoids
  intro j hj
  have hc : M.rotation.SameCycle d ((M.rotation ^ j) d) := by
    refine ⟨(j : ℤ), ?_⟩
    rw [zpow_natCast]
  have hv := (M.vertexOf_eq_iff _ _).mpr hc
  exact ⟨fun he => ha (hv.trans (congrArg M.vertexOf he)), fun he => hb (hv.trans (congrArg M.vertexOf he))⟩

theorem split_unaffected_orbitList (a b d : Dart E)
    (ha : M.vertexOf d ≠ M.vertexOf a)
    (hb : M.vertexOf d ≠ M.vertexOf b) :
    orbitList (vertexSwitch M a b).rotation d = orbitList M.rotation d := by
  apply list_eq_of_nodup_mem_getElem
  · exact orbitList_nodup _ _
  · exact orbitList_nodup _ _
  · intro x; exact split_unaffected_orbit_mem_iff M a b d x
      ha hb
  · intro n hn hm
    rw [orbitList_getElem, orbitList_getElem]
    exact split_unaffected_pow M a b d ha hb n

end UnaffectedVertexOrbit


section FullSectorOrbit

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem orbitList_isTutteSectorCycle (d : Dart E) :
    IsTutteSectorCycle M (orbitList M.rotation d) := by
  let a := M.rotation.symm d
  refine ⟨a, a, Equiv.Perm.SameCycle.refl M.rotation a, 0, ?_⟩
  rw [List.rotate_zero, tutteSector_self]
  have ha : M.rotation a = d := M.rotation.apply_symm_apply d
  rw [ha]

theorem split_unaffected_isTutteSectorCycle (a b d : Dart E)
    (ha : M.vertexOf d ≠ M.vertexOf a)
    (hb : M.vertexOf d ≠ M.vertexOf b) :
    IsTutteSectorCycle M (orbitList (vertexSwitch M a b).rotation d) := by
  rw [split_unaffected_orbitList M a b d ha hb]
  exact orbitList_isTutteSectorCycle M d

end FullSectorOrbit


section SplitProperSectorOrbit

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem split_sector_vertexSupport (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    vertexSupport (vertexSwitch M a b) ((vertexSwitch M a b).vertexOf b) =
      tutteSectorSupport M a b h := by
  ext d
  have hv := (M.vertexOf_eq_iff _ _).mpr h
  change (vertexSwitch M a b).vertexOf d = (vertexSwitch M a b).vertexOf b ↔
    d ∈ tutteSectorSupport M a b h
  constructor
  · intro hd
    have hdv := (split_vertex_refines_ambient M a b hv hd).trans hv.symm
    exact (tutteSectorSupport_split_membership M a b d h hab hdv).mpr hd.symm
  · intro hd
    have hdv := tutteSectorSupport_subset_vertex M a b h hd
    exact ((tutteSectorSupport_split_membership M a b d h hab hdv).mp hd).symm

omit [Fintype E] in
theorem split_sector_root_vertex (a b : Dart E) :
    (vertexSwitch M a b).vertexOf (M.rotation a) =
      (vertexSwitch M a b).vertexOf b := by
  rw [← vertexSwitch_rotation_right M a b]
  exact (vertexSwitch M a b).vertexOf_rotation b

theorem split_sector_internal_pow (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) (n : ℕ)
    (hn : n < (tutteSector M a b h).length) :
    ((vertexSwitch M a b).rotation ^ n) (M.rotation a) =
      (M.rotation ^ (n + 1)) a := by
  change ((swapSuccessors M.rotation a b) ^ n) (M.rotation a) = _
  rw [swapSuccessors_pow_eq_of_avoids]
  · rw [pow_succ, Equiv.Perm.mul_apply]
  · intro j hj
    rw [← Equiv.Perm.mul_apply, ← pow_succ]
    have hl := properSector_length M a b h hab
    refine ⟨?_, orbitList_pow_ne_before_index M.rotation a b h _ (by omega)⟩
    exact orbitList_pow_ne_root M.rotation a _ (by omega) (by have hi := (cyclicIndex M.rotation a b h).isLt; omega)

end SplitProperSectorOrbit


section SplitSectorListIdentification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem split_sector_orbit_mem_iff (a b d : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    d ∈ orbitList (vertexSwitch M a b).rotation (M.rotation a) ↔
      d ∈ tutteSector M a b h := by
  rw [mem_orbitList_iff, ← RotationMap.vertexOf_eq_iff,
    split_sector_root_vertex M a b]
  have hs := Set.ext_iff.mp (split_sector_vertexSupport M a b h hab) d
  change (vertexSwitch M a b).vertexOf d = (vertexSwitch M a b).vertexOf b ↔
    d ∈ tutteSector M a b h at hs
  rw [eq_comm]
  exact hs

theorem split_sector_orbitList (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    orbitList (vertexSwitch M a b).rotation (M.rotation a) =
      tutteSector M a b h := by
  apply list_eq_of_nodup_mem_getElem
  · exact orbitList_nodup _ _
  · exact tutteSector_nodup M a b h
  · intro d
    exact split_sector_orbit_mem_iff M a b d h hab
  · intro n hn hm
    rw [orbitList_getElem, properSector_getElem_pow M a b h hab]
    exact split_sector_internal_pow M a b h hab n hm

theorem split_sector_orbitList_rotate (a b d : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b)
    (hd : d ∈ tutteSector M a b h) :
    ∃ k : ℕ, orbitList (vertexSwitch M a b).rotation d =
      (tutteSector M a b h).rotate k := by
  have hc := (mem_orbitList_iff (vertexSwitch M a b).rotation (M.rotation a) d).mp
    ((split_sector_orbit_mem_iff M a b d h hab).mpr hd)
  refine ⟨(cyclicIndex _ _ _ hc).val, ?_⟩
  rw [orbitList_rotate _ _ _ hc]
  exact congrArg (fun L : List (Dart E) => L.rotate (cyclicIndex _ _ _ hc).val)
    (split_sector_orbitList M a b h hab)

end SplitSectorListIdentification


section SplitSectorClassification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem split_orbit_isTutteSectorCycle (a b d : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    IsTutteSectorCycle M (orbitList (vertexSwitch M a b).rotation d) := by
  have hv := (M.vertexOf_eq_iff _ _).mpr h
  by_cases hd : M.vertexOf d = M.vertexOf a
  · have hm : d ∈ tutteSectorSupport M a b h ∪ tutteSectorSupport M b a h.symm := by
      rw [tutteSectorSupport_opposite_union M a b h hab]
      exact hd
    rcases hm with hl | hr
    · obtain ⟨k, hk⟩ := split_sector_orbitList_rotate M a b d h hab hl
      exact ⟨a, b, h, k, hk⟩
    · obtain ⟨k, hk⟩ := split_sector_orbitList_rotate M b a d h.symm hab.symm hr
      rw [vertexSwitch_commute_arguments M b a] at hk
      exact ⟨b, a, h.symm, k, hk⟩
  · have hdb : M.vertexOf d ≠ M.vertexOf b := by
      intro he
      exact hd (he.trans hv.symm)
    exact split_unaffected_isTutteSectorCycle M a b d hd hdb

end SplitSectorClassification


section UnitBeltLeftCutting

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)
variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]

omit [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))] [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))] in
theorem unitBelt_leftInclusion_eq
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))) :
    componentDartInclusion (unitBeltSplitMap M B) (unitBeltLeftComponent M B) d =
      restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d := by
  rfl

noncomputable def unitBeltLeftCutting : Cutting M (unitBeltLeftEdges M B) := by
  letI : Fintype (ComponentEdge (unitBeltSplitMap M B) (unitBeltLeftComponent M B)) := inferInstanceAs (Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
  letI : DecidableEq (ComponentEdge (unitBeltSplitMap M B) (unitBeltLeftComponent M B)) := inferInstanceAs (DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
  exact {
    map := componentMap (unitBeltSplitMap M B) (unitBeltLeftComponent M B)
    connected := componentMap_connected (unitBeltSplitMap M B) (unitBeltLeftComponent M B)
    sectorCycles := by
      intro d
      have he := component_vertexOrbitList (unitBeltSplitMap M B)
        (unitBeltLeftComponent M B) d
      change IsTutteSectorCycle M
        ((orbitList (componentMap (unitBeltSplitMap M B)
          (unitBeltLeftComponent M B)).rotation d).map
          (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B)))
      change IsTutteSectorCycle M ((orbitList (componentMap (unitBeltSplitMap M B) (unitBeltLeftComponent M B)).rotation d).map (componentDartInclusion (unitBeltSplitMap M B) (unitBeltLeftComponent M B)))
      have hs := split_orbit_isTutteSectorCycle M (B.alpha 0) (B.beta 0) (componentDartInclusion (unitBeltSplitMap M B) (unitBeltLeftComponent M B) d) ((M.vertexOf_eq_iff _ _).mp (unitBelt_same_vertex M B)) (B.alpha_ne_beta 0 0)
      exact he.symm ▸ hs
  }

end UnitBeltLeftCutting


section ComponentVertexSupportTransport

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (c : Component M)
variable [Fintype (ComponentEdge M c)]

omit [DecidableEq E] in
omit [Fintype (ComponentEdge M c)] in
theorem component_vertexSupport_image (d : Dart (ComponentEdge M c)) :
    Set.image (componentDartInclusion M c)
      (vertexSupport (componentMap M c) ((componentMap M c).vertexOf d)) =
    vertexSupport M (M.vertexOf (componentDartInclusion M c d)) := by
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    change (componentMap M c).vertexOf e = (componentMap M c).vertexOf d at he
    exact (component_vertexOf_eq_iff M c e d).mp he
  · intro hx
    change M.vertexOf x = M.vertexOf (componentDartInclusion M c d) at hx
    have hc := (M.vertexOf_eq_iff _ _).mp hx.symm
    obtain ⟨e, he, hex⟩ := orbitTransport_cycle_range
      (componentMap M c).rotation M.rotation (componentDartInclusion M c)
      (componentDartInclusion_rotation M c) d x hc
    refine ⟨e, ?_, hex⟩
    exact ((componentMap M c).vertexOf_eq_iff d e).mpr he |>.symm

end ComponentVertexSupportTransport


section SplitVertexSupportClassification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem split_sector_support_ne_ambient (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    tutteSectorSupport M a b h ≠ vertexSupport M (M.vertexOf a) := by
  intro he
  have ha : a ∈ vertexSupport M (M.vertexOf a) := rfl
  rw [← he] at ha
  exact properSector_start_not_mem M a b h hab ha

theorem split_unaffected_vertexSupport (a b d : Dart E)
    (ha : M.vertexOf d ≠ M.vertexOf a)
    (hb : M.vertexOf d ≠ M.vertexOf b) :
    vertexSupport (vertexSwitch M a b) ((vertexSwitch M a b).vertexOf d) =
      vertexSupport M (M.vertexOf d) := by
  ext x
  change (vertexSwitch M a b).vertexOf x = (vertexSwitch M a b).vertexOf d ↔
    M.vertexOf x = M.vertexOf d
  constructor
  · intro hx
    exact ((vertexSwitch_unaffected_vertex_iff M a b d x ha hb).mp hx.symm).symm
  · intro hx
    exact ((vertexSwitch_unaffected_vertex_iff M a b d x ha hb).mpr hx.symm).symm

theorem split_sector_vertexSupport_ne_ambient (a b d : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b)
    (hd : (vertexSwitch M a b).vertexOf d = (vertexSwitch M a b).vertexOf b) :
    vertexSupport (vertexSwitch M a b) ((vertexSwitch M a b).vertexOf d) ≠
      vertexSupport M (M.vertexOf d) := by
  have hv := (M.vertexOf_eq_iff _ _).mpr h
  have hdv := (split_vertex_refines_ambient M a b hv hd).trans hv.symm
  rw [hd, hdv, split_sector_vertexSupport M a b h hab]
  exact split_sector_support_ne_ambient M a b h hab

end SplitVertexSupportClassification


section UnitBeltLeftOuterSupport

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)
variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]

theorem unitBeltLeftCutting_vertexSupport
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))) :
    cuttingVertexSupport M (unitBeltLeftEdges M B) (unitBeltLeftCutting M B)
      ((unitBeltLeftCutting M B).map.vertexOf d) =
    vertexSupport (unitBeltSplitMap M B)
      ((unitBeltSplitMap M B).vertexOf
        (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d)) := by
  let : Fintype (ComponentEdge (unitBeltSplitMap M B) (unitBeltLeftComponent M B)) := inferInstanceAs (Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
  exact component_vertexSupport_image (unitBeltSplitMap M B)
    (unitBeltLeftComponent M B) d

theorem unitBeltLeftCutting_sectorSupport
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
    (hd : (unitBeltSplitMap M B).vertexOf
      (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) =
      (unitBeltSplitMap M B).vertexOf (B.beta 0)) :
    cuttingVertexSupport M (unitBeltLeftEdges M B) (unitBeltLeftCutting M B)
      ((unitBeltLeftCutting M B).map.vertexOf d) = beltLeftSupport M B 0 := by
  rw [unitBeltLeftCutting_vertexSupport M B d, hd]
  have he : beltReductionMap M B 0 = unitBeltSplitMap M B := by
    unfold beltReductionMap unitBeltSplitMap
    rw [unitBelt_next_zero]
  exact he ▸ beltReduction_detached_support M B 0

theorem unitBeltLeftCutting_sector_outer
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
    (hd : (unitBeltSplitMap M B).vertexOf
      (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) =
      (unitBeltSplitMap M B).vertexOf (B.beta 0)) :
    (unitBeltLeftCutting M B).map.vertexOf d ∈
      cuttingOuterVertices M (unitBeltLeftEdges M B) (unitBeltLeftCutting M B) := by
  change cuttingVertexSupport M (unitBeltLeftEdges M B) (unitBeltLeftCutting M B)
    ((unitBeltLeftCutting M B).map.vertexOf d) ≠
      vertexSupport M (cuttingVertexProjection M (unitBeltLeftEdges M B)
        (unitBeltLeftCutting M B) ((unitBeltLeftCutting M B).map.vertexOf d))
  rw [unitBeltLeftCutting_vertexSupport M B d, cuttingVertexProjection_vertexOf]
  exact split_sector_vertexSupport_ne_ambient M (B.alpha 0) (B.beta 0) _
    ((M.vertexOf_eq_iff _ _).mp (unitBelt_same_vertex M B))
    (B.alpha_ne_beta 0 0) hd

end UnitBeltLeftOuterSupport


section UnitBeltLeftInteriorSupport

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)
variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]

theorem unitBeltLeftCutting_unaffected_support
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
    (hd : M.vertexOf (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) ≠
      M.vertexOf (B.alpha 0)) :
    cuttingVertexSupport M (unitBeltLeftEdges M B) (unitBeltLeftCutting M B)
      ((unitBeltLeftCutting M B).map.vertexOf d) =
    vertexSupport M (cuttingVertexProjection M (unitBeltLeftEdges M B)
      (unitBeltLeftCutting M B) ((unitBeltLeftCutting M B).map.vertexOf d)) := by
  rw [unitBeltLeftCutting_vertexSupport M B d, cuttingVertexProjection_vertexOf]
  apply split_unaffected_vertexSupport M (B.alpha 0) (B.beta 0)
  · exact hd
  · intro he
    exact hd (he.trans (unitBelt_same_vertex M B).symm)

theorem unitBeltLeftCutting_unaffected_not_outer
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
    (hd : M.vertexOf (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) ≠
      M.vertexOf (B.alpha 0)) :
    (unitBeltLeftCutting M B).map.vertexOf d ∉
      cuttingOuterVertices M (unitBeltLeftEdges M B) (unitBeltLeftCutting M B) := by
  intro ho
  exact ho (unitBeltLeftCutting_unaffected_support M B d hd)

end UnitBeltLeftInteriorSupport


section UnitBeltLeftSectorLocalization

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_leftDart_not_rightVertex
    (hp : CombinatoriallyPlanar M) (d : Dart E)
    (hd : d.1 ∈ unitBeltLeftEdges M B) :
    (unitBeltSplitMap M B).vertexOf d ≠
      (unitBeltSplitMap M B).vertexOf (B.alpha 0) := by
  intro hv
  have hw := (unitBeltSplitMap M B).walk_of_vertexOf_eq hv
  have hc := (componentOf_eq_iff (unitBeltSplitMap M B) d (B.alpha 0)).mpr hw
  have hl := (unitBelt_mem_leftEdges_iff M B d).mp hd
  change componentOf (unitBeltSplitMap M B) d =
    componentOf (unitBeltSplitMap M B) (B.beta 0) at hl
  exact unitBelt_split_distinct_components M B hp (hc.symm.trans hl)

theorem unitBelt_leftDart_at_splitVertex
    (hp : CombinatoriallyPlanar M) (d : Dart E)
    (hd : d.1 ∈ unitBeltLeftEdges M B)
    (hv : M.vertexOf d = M.vertexOf (B.alpha 0)) :
    (unitBeltSplitMap M B).vertexOf d =
      (unitBeltSplitMap M B).vertexOf (B.beta 0) := by
  let a := B.alpha 0
  let b := B.beta 0
  have hab : a ≠ b := B.alpha_ne_beta 0 0
  have h : M.rotation.SameCycle a b :=
    (M.vertexOf_eq_iff _ _).mp (unitBelt_same_vertex M B)
  have hm : d ∈ tutteSectorSupport M a b h ∪ tutteSectorSupport M b a h.symm := by
    rw [tutteSectorSupport_opposite_union M a b h hab]
    exact hv
  rcases hm with hl | hr
  · have hs := (tutteSectorSupport_split_membership M a b d h hab hv).mp hl
    exact hs.symm
  · have hvb : M.vertexOf d = M.vertexOf b := hv.trans (unitBelt_same_vertex M B)
    have hs := (tutteSectorSupport_split_membership M b a d h.symm hab.symm hvb).mp hr
    rw [vertexSwitch_commute_arguments M b a] at hs
    exact False.elim (unitBelt_leftDart_not_rightVertex M B hp d hd hs.symm)

end UnitBeltLeftSectorLocalization


section UnitBeltOuterSupportExact

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)
variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]

theorem unitBeltLeftCutting_outerSupports (hp : CombinatoriallyPlanar M) :
    cuttingOuterVertexSupports M (unitBeltLeftEdges M B) (unitBeltLeftCutting M B) =
      {beltLeftSupport M B 0} := by
  ext S
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨d, rfl⟩ := (unitBeltLeftCutting M B).map.vertexOf_surjective v
    have hd : M.vertexOf (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) =
        M.vertexOf (B.alpha 0) := by
      by_contra hn
      exact unitBeltLeftCutting_unaffected_not_outer M B d hn hv
    have hl := unitBelt_leftDart_at_splitVertex M B hp
      (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d)
      (restrictedDartInclusion_mem (fun e => e ∈ unitBeltLeftEdges M B) d) hd
    exact Set.mem_singleton_iff.mpr (unitBeltLeftCutting_sectorSupport M B d hl)
  · intro hS
    have he := Set.mem_singleton_iff.mp hS
    subst S
    have hb : componentOf (unitBeltSplitMap M B) (B.beta 0) =
        unitBeltLeftComponent M B := rfl
    obtain ⟨d, hd⟩ := componentDartInclusion_surjective_fiber
      (unitBeltSplitMap M B) (unitBeltLeftComponent M B) (B.beta 0) hb
    let e : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)) := d
    have hi : restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) e =
        B.beta 0 := hd
    have hv : (unitBeltSplitMap M B).vertexOf
        (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) e) =
        (unitBeltSplitMap M B).vertexOf (B.beta 0) := congrArg (unitBeltSplitMap M B).vertexOf hi
    exact ⟨(unitBeltLeftCutting M B).map.vertexOf e,
      unitBeltLeftCutting_sector_outer M B e hv,
      unitBeltLeftCutting_sectorSupport M B e hv⟩

end UnitBeltOuterSupportExact


section UnitBeltLeftCuttingUniqueness

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)
variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]

theorem unitBeltLeftCutting_unique
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M)
    (C : Cutting M P)
    (hC : cuttingOuterVertexSupports M P C = {beltLeftSupport M B 0}) :
    P = unitBeltLeftEdges M B ∧
      cuttingRotationGraph M P C =
        cuttingRotationGraph M (unitBeltLeftEdges M B) (unitBeltLeftCutting M B) := by
  apply cutting_unique_of_outerSupports_eq M P C (unitBeltLeftEdges M B)
    (unitBeltLeftCutting M B) hm
  exact hC.trans (unitBeltLeftCutting_outerSupports M B hp).symm

end UnitBeltLeftCuttingUniqueness


section UnitBeltFaceCycles

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_leftFaceOrbitList :
    orbitList (unitBeltSplitMap M B).facePerm (M.rotation (B.alpha 0)) =
      beltLeftSegment M B 0 := by
  let a : Dart E := B.alpha 0
  let b : Dart E := B.beta 0
  have hs := split_sector_orbitList M.dual
    (dualAngleEquiv M (B.alpha 0)) (dualAngleEquiv M (B.beta 0))
    (belt_dual_angles_sameCycle M B 0) (belt_dual_angles_ne M B 0)
  change orbitList (vertexSwitch M.dual (Dart.reverse a)
    (Dart.reverse b)).rotation
    (M.facePerm (Dart.reverse a)) = beltLeftSegment M B 0 at hs
  rw [M.facePerm_reverse, ← vertexSwitch_dual M a b] at hs
  exact hs

theorem unitBelt_rightFaceOrbitList :
    orbitList (unitBeltSplitMap M B).facePerm (M.rotation (B.beta 0)) =
      beltRightSegment M B 0 := by
  let a : Dart E := B.alpha 0
  let b : Dart E := B.beta 0
  have hs := split_sector_orbitList M.dual
    (dualAngleEquiv M (B.beta 0)) (dualAngleEquiv M (B.alpha 0))
    (belt_dual_angles_sameCycle M B 0).symm (belt_dual_angles_ne M B 0).symm
  change orbitList (vertexSwitch M.dual (Dart.reverse b)
    (Dart.reverse a)).rotation
    (M.facePerm (Dart.reverse b)) = beltRightSegment M B 0 at hs
  rw [M.facePerm_reverse, vertexSwitch_commute_arguments M.dual (Dart.reverse b) (Dart.reverse a), ← vertexSwitch_dual M a b] at hs
  exact hs

end UnitBeltFaceCycles


section UnitBeltSwirlLocalization

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_leftSwirlList_eq :
    beltLeftSwirlList M B = beltLeftSegment M B 0 := by
  simp [beltLeftSwirlList, List.finRange_succ]

theorem unitBelt_rightSwirlList_eq :
    beltRightSwirlList M B = beltRightSegment M B 0 := by
  simp [beltRightSwirlList, List.finRange_succ]

theorem unitBelt_leftSwirlOrbitList :
    orbitList (unitBeltSplitMap M B).facePerm (M.rotation (B.alpha 0)) =
      beltLeftSwirlList M B := by
  exact (unitBelt_leftFaceOrbitList M B).trans (unitBelt_leftSwirlList_eq M B).symm

theorem unitBelt_rightSwirlOrbitList :
    orbitList (unitBeltSplitMap M B).facePerm (M.rotation (B.beta 0)) =
      beltRightSwirlList M B := by
  exact (unitBelt_rightFaceOrbitList M B).trans (unitBelt_rightSwirlList_eq M B).symm

theorem unitBelt_leftSwirl_retained (d : Dart E)
    (hd : d ∈ beltLeftSwirlSupport M B) :
    d.1 ∈ unitBeltLeftEdges M B := by
  change d ∈ beltLeftSwirlList M B at hd
  rw [← unitBelt_leftSwirlOrbitList M B] at hd
  have hs := (mem_orbitList_iff _ _ _).mp hd
  obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
  have hc : ∀ n : ℕ, componentOf (unitBeltSplitMap M B)
      (((unitBeltSplitMap M B).facePerm ^ n) (M.rotation (B.alpha 0))) =
      componentOf (unitBeltSplitMap M B) (M.rotation (B.alpha 0)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, componentOf_facePerm, ih]
  have he := hc n
  rw [hn] at he
  apply (unitBelt_mem_leftEdges_iff M B d).mpr
  change componentOf (unitBeltSplitMap M B) d = componentOf (unitBeltSplitMap M B) (B.beta 0)
  have hr := componentOf_rotation (unitBeltSplitMap M B) (B.beta 0)
  have hv : (unitBeltSplitMap M B).rotation (B.beta 0) = M.rotation (B.alpha 0) :=
    vertexSwitch_rotation_right M (B.alpha 0) (B.beta 0)
  exact he.trans ((congrArg (componentOf (unitBeltSplitMap M B)) hv).symm.trans hr)

end UnitBeltSwirlLocalization


section UnitBeltRightSwirlLocalization

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_rightSwirl_retained (d : Dart E)
    (hd : d ∈ beltRightSwirlSupport M B) :
    d.1 ∈ unitBeltRightEdges M B := by
  change d ∈ beltRightSwirlList M B at hd
  rw [← unitBelt_rightSwirlOrbitList M B] at hd
  have hs := (mem_orbitList_iff _ _ _).mp hd
  obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
  have hc : ∀ n : ℕ, componentOf (unitBeltSplitMap M B)
      (((unitBeltSplitMap M B).facePerm ^ n) (M.rotation (B.beta 0))) =
      componentOf (unitBeltSplitMap M B) (M.rotation (B.beta 0)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, componentOf_facePerm, ih]
  have he := hc n
  rw [hn] at he
  apply (unitBelt_mem_rightEdges_iff M B d).mpr
  change componentOf (unitBeltSplitMap M B) d = componentOf (unitBeltSplitMap M B) (B.alpha 0)
  have hr := componentOf_rotation (unitBeltSplitMap M B) (B.alpha 0)
  have hv : (unitBeltSplitMap M B).rotation (B.alpha 0) = M.rotation (B.beta 0) :=
    vertexSwitch_rotation_left M (B.alpha 0) (B.beta 0)
  exact he.trans ((congrArg (componentOf (unitBeltSplitMap M B)) hv).symm.trans hr)

theorem unitBelt_rightSwirl_excluded_left (hp : CombinatoriallyPlanar M)
    (d : Dart E) (hd : d ∈ beltRightSwirlSupport M B) :
    d.1 ∉ unitBeltLeftEdges M B := by
  intro hl
  exact (Set.disjoint_left.mp (unitBelt_edgeDomains_disjoint M B hp))
    hl (unitBelt_rightSwirl_retained M B d hd)

theorem unitBelt_leftSwirl_excluded_right (hp : CombinatoriallyPlanar M)
    (d : Dart E) (hd : d ∈ beltLeftSwirlSupport M B) :
    d.1 ∉ unitBeltRightEdges M B := by
  intro hr
  exact (Set.disjoint_left.mp (unitBelt_edgeDomains_disjoint M B hp))
    (unitBelt_leftSwirl_retained M B d hd) hr

end UnitBeltRightSwirlLocalization


section UnitBeltLeftCuttingFaceTransport

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)
variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]

theorem unitBeltLeftCutting_faceOrbitList
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))) :
    (orbitList (unitBeltLeftCutting M B).map.facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B)) =
    orbitList (unitBeltSplitMap M B).facePerm
      (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) := by
  let : Fintype (ComponentEdge (unitBeltSplitMap M B) (unitBeltLeftComponent M B)) := inferInstanceAs (Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
  let : DecidableEq (ComponentEdge (unitBeltSplitMap M B) (unitBeltLeftComponent M B)) := inferInstanceAs (DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
  exact component_faceOrbitList (unitBeltSplitMap M B) (unitBeltLeftComponent M B) d

theorem unitBeltLeftCutting_has_leftSwirlFace :
    ∃ d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)),
      (orbitList (unitBeltLeftCutting M B).map.facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B)) =
      beltLeftSwirlList M B := by
  let x : Dart E := M.rotation (B.alpha 0)
  have hx : x ∈ beltLeftSwirlSupport M B := by
    change x ∈ beltLeftSwirlList M B
    rw [← unitBelt_leftSwirlOrbitList M B]
    exact orbitList_root_mem (unitBeltSplitMap M B).facePerm x
  have hc := (unitBelt_mem_leftEdges_iff M B x).mp (unitBelt_leftSwirl_retained M B x hx)
  obtain ⟨d, hd⟩ := componentDartInclusion_surjective_fiber
    (unitBeltSplitMap M B) (unitBeltLeftComponent M B) x hc
  let e : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)) := d
  have hi : restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) e = x := hd
  refine ⟨e, ?_⟩
  rw [unitBeltLeftCutting_faceOrbitList M B e, hi]
  exact unitBelt_leftSwirlOrbitList M B

end UnitBeltLeftCuttingFaceTransport


section UnitBeltUnaffectedFaces

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_unaffected_faceOrbitList (d : Dart E)
    (hd : M.faceOf d ≠ B.face 0) :
    orbitList (unitBeltSplitMap M B).facePerm d = orbitList M.facePerm d := by
  let a : Dart E := B.alpha 0
  let b : Dart E := B.beta 0
  have ha : M.dual.vertexOf d ≠ M.dual.vertexOf (Dart.reverse a) := by
    intro he
    change M.faceOf d = angleFace M (B.alpha 0) at he
    exact hd (he.trans (B.alpha_face 0))
  have hb : M.dual.vertexOf d ≠ M.dual.vertexOf (Dart.reverse b) := by
    intro he
    change M.faceOf d = angleFace M (B.beta 0) at he
    exact hd (he.trans (B.beta_face 0))
  have hs := split_unaffected_orbitList M.dual (Dart.reverse a) (Dart.reverse b) d ha hb
  rw [← vertexSwitch_dual M a b] at hs
  exact hs

variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]

theorem unitBeltLeftCutting_unaffected_faceOrbitList
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)))
    (hd : M.faceOf (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) ≠ B.face 0) :
    (orbitList (unitBeltLeftCutting M B).map.facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B)) =
    orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) := by
  exact (unitBeltLeftCutting_faceOrbitList M B d).trans
    (unitBelt_unaffected_faceOrbitList M B _ hd)

end UnitBeltUnaffectedFaces


section UnitBeltLeftFaceClassification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_leftDart_on_beltFace (hp : CombinatoriallyPlanar M)
    (d : Dart E) (hd : d.1 ∈ unitBeltLeftEdges M B)
    (hf : M.faceOf d = B.face 0) :
    d ∈ beltLeftSwirlSupport M B := by
  let a : Dart E := dualAngleEquiv M (B.alpha 0)
  let b : Dart E := dualAngleEquiv M (B.beta 0)
  have h : M.dual.rotation.SameCycle a b := belt_dual_angles_sameCycle M B 0
  have hab : a ≠ b := belt_dual_angles_ne M B 0
  have hm : d ∈ tutteSectorSupport M.dual a b h ∪ tutteSectorSupport M.dual b a h.symm := by
    rw [tutteSectorSupport_opposite_union M.dual a b h hab]
    change M.faceOf d = angleFace M (B.alpha 0)
    exact hf.trans (B.alpha_face 0).symm
  rcases hm with hl | hr
  · change d ∈ beltLeftSwirlList M B
    rw [unitBelt_leftSwirlList_eq M B]
    exact hl
  · have hs : d ∈ beltRightSwirlSupport M B := by
      change d ∈ beltRightSwirlList M B
      rw [unitBelt_rightSwirlList_eq M B]
      exact hr
    exact False.elim (unitBelt_rightSwirl_excluded_left M B hp d hs hd)

variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]

theorem unitBeltLeftCutting_faceClassification (hp : CombinatoriallyPlanar M)
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))) :
    (∃ n : ℕ, (orbitList (unitBeltLeftCutting M B).map.facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B)) =
      (beltLeftSwirlList M B).rotate n) ∨
    (M.faceOf (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) ≠ B.face 0 ∧
      (orbitList (unitBeltLeftCutting M B).map.facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B)) =
      orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d)) := by
  let x := restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d
  by_cases hf : M.faceOf x = B.face 0
  · left
    have hm := unitBelt_leftDart_on_beltFace M B hp x
      (restrictedDartInclusion_mem (fun e => e ∈ unitBeltLeftEdges M B) d) hf
    change x ∈ beltLeftSwirlList M B at hm
    rw [← unitBelt_leftSwirlOrbitList M B] at hm
    have hs := (mem_orbitList_iff _ _ _).mp hm
    refine ⟨(cyclicIndex (unitBeltSplitMap M B).facePerm (M.rotation (B.alpha 0)) x hs).val, ?_⟩
    rw [unitBeltLeftCutting_faceOrbitList M B d]
    change orbitList (unitBeltSplitMap M B).facePerm x = _
    rw [← unitBelt_leftSwirlOrbitList M B]
    exact orbitList_rotate _ _ _ hs
  · exact Or.inr ⟨hf, unitBeltLeftCutting_unaffected_faceOrbitList M B d hf⟩

end UnitBeltLeftFaceClassification


section UnitBeltJordanTheorem

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)
variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]

theorem tutte84_order_one (hm : M.DartConnected) (hp : CombinatoriallyPlanar M) :
    cuttingOuterVertexSupports M (unitBeltLeftEdges M B) (unitBeltLeftCutting M B) =
      {beltLeftSupport M B 0} ∧
    (∃ d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)),
      (orbitList (unitBeltLeftCutting M B).map.facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B)) =
      beltLeftSwirlList M B) ∧
    (∀ d : Dart (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B)),
      (∃ n : ℕ, (orbitList (unitBeltLeftCutting M B).map.facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B)) =
        (beltLeftSwirlList M B).rotate n) ∨
      (M.faceOf (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d) ≠ B.face 0 ∧
        (orbitList (unitBeltLeftCutting M B).map.facePerm d).map
          (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B)) =
        orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ unitBeltLeftEdges M B) d))) ∧
    (∀ d : Dart E, d ∈ beltLeftSwirlSupport M B → d.1 ∈ unitBeltLeftEdges M B) ∧
    (∀ d : Dart E, d ∈ beltRightSwirlSupport M B → d.1 ∉ unitBeltLeftEdges M B) ∧
    Disjoint (unitBeltLeftEdges M B) (unitBeltRightEdges M B) ∧
    unitBeltLeftEdges M B ∪ unitBeltRightEdges M B = Set.univ := by
  exact ⟨unitBeltLeftCutting_outerSupports M B hp,
    unitBeltLeftCutting_has_leftSwirlFace M B,
    unitBeltLeftCutting_faceClassification M B hp,
    unitBelt_leftSwirl_retained M B,
    unitBelt_rightSwirl_excluded_left M B hp,
    unitBelt_edgeDomains_disjoint M B hp,
    unitBelt_edgeDomains_union M B hm hp⟩

end UnitBeltJordanTheorem


section BeltReconstructionWitnesses

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem belt_leftSector_first_mem (i : Fin k) :
    M.rotation (B.alpha (beltNext i)) ∈ beltLeftSupport M B i := by
  exact properSector_first_mem M (B.alpha (beltNext i)) (B.beta i)
    (belt_sector_sameCycle M B i) (belt_alpha_next_ne_beta M B i)

theorem belt_rightSector_first_mem (i : Fin k) :
    M.rotation (B.beta i) ∈ beltRightSupport M B i := by
  exact properSector_first_mem M (B.beta i) (B.alpha (beltNext i))
    (belt_sector_sameCycle M B i).symm (belt_alpha_next_ne_beta M B i).symm

theorem belt_leftSwirl_angleAfter_mem (i : Fin k) :
    M.rotation (B.alpha i) ∈ beltLeftSwirlSupport M B := by
  apply (mem_beltLeftSwirlSupport M B _).mpr
  refine ⟨i, ?_⟩
  have hm := properSector_first_mem M.dual (dualAngleEquiv M (B.alpha i))
    (dualAngleEquiv M (B.beta i)) (belt_dual_angles_sameCycle M B i)
    (belt_dual_angles_ne M B i)
  change M.facePerm (Dart.reverse (B.alpha i)) ∈ beltLeftSegment M B i at hm
  exact (M.facePerm_reverse (B.alpha i)) ▸ hm

theorem belt_rightSwirl_angleAfter_mem (i : Fin k) :
    M.rotation (B.beta i) ∈ beltRightSwirlSupport M B := by
  apply (mem_beltRightSwirlSupport M B _).mpr
  refine ⟨i, ?_⟩
  have hm := properSector_first_mem M.dual (dualAngleEquiv M (B.beta i))
    (dualAngleEquiv M (B.alpha i)) (belt_dual_angles_sameCycle M B i).symm
    (belt_dual_angles_ne M B i).symm
  change M.facePerm (Dart.reverse (B.beta i)) ∈ beltRightSegment M B i at hm
  exact (M.facePerm_reverse (B.beta i)) ▸ hm

end BeltReconstructionWitnesses


section ReducedBeltDetachedVertex

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedMap_detached_vertexSupport :
    vertexSupport (reducedMap M B) ((reducedMap M B).vertexOf (B.beta 0)) =
      beltLeftSupport M B 0 := by
  exact beltReduction_detached_support M B 0

theorem reducedBelt_detached_disjoint_leftSupport (hB : IsAdmissibleBelt M B)
    (i : Fin (n + 1)) :
    Disjoint
      (vertexSupport (reducedMap M B) ((reducedMap M B).vertexOf (B.beta 0)))
      (beltLeftSupport (reducedMap M B) (reducedBelt M B hB) i) := by
  rw [reducedMap_detached_vertexSupport M B, reducedBelt_leftSupport M B hB i]
  apply hB
  intro he
  exact reducedBetaIndex_ne_zero i he.symm

theorem reducedBelt_detached_ne_beltVertex (hB : IsAdmissibleBelt M B)
    (i : Fin (n + 1)) :
    (reducedMap M B).vertexOf (B.beta 0) ≠
      beltVertex (reducedMap M B) (reducedBelt M B hB) i := by
  intro he
  let N := reducedMap M B
  let D := reducedBelt M B hB
  let d : Dart E := N.rotation (D.alpha (beltNext i))
  have hd : d ∈ beltLeftSupport N D i := belt_leftSector_first_mem N D i
  have hv := beltLeftSupport_subset_vertex N D i hd
  have hx : d ∈ vertexSupport N (N.vertexOf (B.beta 0)) := by
    rw [he]
    exact hv
  exact (Set.disjoint_left.mp (reducedBelt_detached_disjoint_leftSupport M B hB i)) hx hd

end ReducedBeltDetachedVertex


section ReducedBeltSwirlWitnesses

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedBelt_leftWitness_mem (hB : IsAdmissibleBelt M B) :
    M.rotation (B.alpha (beltNext 0)) ∈
      beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) := by
  change M.rotation (B.alpha (beltNext 0)) ∈
    beltLeftSwirlList (reducedMap M B) (reducedBelt M B hB)
  rw [reducedBelt_leftSwirlList M B hB]
  exact belt_leftSwirl_angleAfter_mem M B (beltNext 0)

theorem reducedBelt_rightWitness_mem (hB : IsAdmissibleBelt M B) :
    M.rotation (B.beta 0) ∈
      beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) := by
  change M.rotation (B.beta 0) ∈
    beltRightSwirlList (reducedMap M B) (reducedBelt M B hB)
  rw [reducedBelt_rightSwirlList M B hB]
  exact belt_rightSwirl_angleAfter_mem M B 0

omit [Fintype E] in
theorem reducedMap_leftWitness_vertex :
    (reducedMap M B).vertexOf (M.rotation (B.alpha (beltNext 0))) =
      (reducedMap M B).vertexOf (B.beta 0) := by
  exact split_sector_root_vertex M (B.alpha (beltNext 0)) (B.beta 0)

omit [Fintype E] in
theorem reducedMap_rightWitness_vertex :
    (reducedMap M B).vertexOf (M.rotation (B.beta 0)) =
      (reducedMap M B).vertexOf (B.alpha (beltNext 0)) := by
  change (vertexSwitch M (B.alpha (beltNext 0)) (B.beta 0)).vertexOf
    (M.rotation (B.beta 0)) =
    (vertexSwitch M (B.alpha (beltNext 0)) (B.beta 0)).vertexOf (B.alpha (beltNext 0))
  rw [← vertexSwitch_rotation_left M (B.alpha (beltNext 0)) (B.beta 0)]
  exact (vertexSwitch M (B.alpha (beltNext 0)) (B.beta 0)).vertexOf_rotation _

end ReducedBeltSwirlWitnesses




section ReducedBeltDomainIncidences

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedMap_detached_mem_submapVertices (hB : IsAdmissibleBelt M B)
    (P : Set E)
    (hleft : ∀ d : Dart E,
      d ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∈ P) :
    (reducedMap M B).vertexOf (B.beta 0) ∈ (reducedMap M B).toNetwork.edgePartVertices P := by
  apply (mem_submapVertices_iff (reducedMap M B) P _).mpr
  exact ⟨M.rotation (B.alpha (beltNext 0)),
    hleft _ (reducedBelt_leftWitness_mem M B hB),
    reducedMap_leftWitness_vertex M B⟩

theorem reducedMap_residual_mem_complVertices (hB : IsAdmissibleBelt M B)
    (P : Set E)
    (hright : ∀ d : Dart E,
      d ∈ beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∉ P) :
    (reducedMap M B).vertexOf (B.alpha (beltNext 0)) ∈
      (reducedMap M B).toNetwork.edgePartVertices Pᶜ := by
  apply (mem_submapVertices_iff (reducedMap M B) Pᶜ _).mpr
  exact ⟨M.rotation (B.beta 0),
    hright _ (reducedBelt_rightWitness_mem M B hB),
    reducedMap_rightWitness_vertex M B⟩

theorem reducedMap_residual_not_interior (hB : IsAdmissibleBelt M B)
    (P : Set E)
    (hright : ∀ d : Dart E,
      d ∈ beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∉ P) :
    (reducedMap M B).vertexOf (B.alpha (beltNext 0)) ∉
      interiorVertices (reducedMap M B) P := by
  intro hi
  exact hi.2 (reducedMap_residual_mem_complVertices M B hB P hright)

end ReducedBeltDomainIncidences


section ReducedBeltDetachedInterior

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)

theorem reducedBelt_detached_full_cuttingSupport (hB : IsAdmissibleBelt M B)
    (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
      Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))
    (hleft : ∀ d : Dart E,
      d ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∈ P) :
    ∃ v : C.map.Vertex,
      cuttingVertexSupport (reducedMap M B) P C v = beltLeftSupport M B 0 := by
  let N := reducedMap M B
  let x : Dart E := M.rotation (B.alpha (beltNext 0))
  have hx : x.1 ∈ P := hleft x (reducedBelt_leftWitness_mem M B hB)
  let d : Dart (RestrictedEdge (fun e => e ∈ P)) := (⟨x.1, hx⟩, x.2)
  have hi : restrictedDartInclusion (fun e => e ∈ P) d = x := rfl
  let v := C.map.vertexOf d
  have hv : cuttingVertexProjection N P C v = N.vertexOf (B.beta 0) := by
    change cuttingVertexProjection N P C (C.map.vertexOf d) = _
    rw [cuttingVertexProjection_vertexOf, hi]
    exact reducedMap_leftWitness_vertex M B
  have hs : cuttingVertexSupport N P C v ⊆
      vertexSupport N (N.vertexOf (B.beta 0)) := by
    rw [← hv]
    exact cuttingVertexSupport_subset_ambient N P C v
  have hd : ∀ S ∈ cuttingOuterVertexSupports N P C,
      Disjoint (cuttingVertexSupport N P C v) S := by
    intro S hS
    change S ∈ cuttingOuterVertexSupports (reducedMap M B) P C at hS
    rw [houter] at hS
    obtain ⟨i, rfl⟩ := hS
    exact (reducedBelt_detached_disjoint_leftSupport M B hB i).mono_left hs
  refine ⟨v, ?_⟩
  rw [cutting_vertexSupport_eq_ambient_of_disjoint_outerSupports N P C v hd, hv]
  exact reducedMap_detached_vertexSupport M B

end ReducedBeltDetachedInterior


section ReducedBeltDetachedInteriorConsequences

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)

theorem reducedBelt_detached_all_edges_retained (hB : IsAdmissibleBelt M B)
    (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
      Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))
    (hleft : ∀ d : Dart E,
      d ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∈ P)
    (d : Dart E)
    (hd : d ∈ beltLeftSupport M B 0) : d.1 ∈ P := by
  obtain ⟨v, hv⟩ := reducedBelt_detached_full_cuttingSupport M B P C hB houter hleft
  rw [← hv] at hd
  change d ∈ Set.image (restrictedDartInclusion (fun e => e ∈ P))
    (vertexSupport C.map v) at hd
  obtain ⟨e, _, he⟩ := hd
  rw [← he]
  exact restrictedDartInclusion_mem (fun e => e ∈ P) e

theorem reducedBelt_detached_is_interior (hB : IsAdmissibleBelt M B)
    (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
      Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))
    (hleft : ∀ d : Dart E,
      d ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∈ P) :
    (reducedMap M B).vertexOf (B.beta 0) ∈ interiorVertices (reducedMap M B) P := by
  refine ⟨reducedMap_detached_mem_submapVertices M B hB P hleft, ?_⟩
  intro hc
  obtain ⟨d, hd, hv⟩ := (mem_submapVertices_iff (reducedMap M B) Pᶜ _).mp hc
  have hs : d ∈ vertexSupport (reducedMap M B) ((reducedMap M B).vertexOf (B.beta 0)) := hv
  rw [reducedMap_detached_vertexSupport M B] at hs
  exact hd (reducedBelt_detached_all_edges_retained M B P C hB houter hleft d hs)

end ReducedBeltDetachedInteriorConsequences











section InnerSplitTransport
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (a b : Dart E) (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (vertexSwitch M a b) P)

theorem cutting_inner_split_sectorCycle (hab : a ≠ b) (h : M.rotation.SameCycle a b)
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices (vertexSwitch M a b) P C) :
    IsTutteSectorCycle M ((orbitList C.map.rotation d).map
      (restrictedDartInclusion (fun e => e ∈ P))) := by
  obtain ⟨x,j,_,hj⟩ := cutting_inner_orbit_rotated (vertexSwitch M a b) P C d hd
  rw [hj]
  apply tutteSectorCycle_rotate_closed
  exact split_orbit_isTutteSectorCycle M a b ((vertexSwitch M a b).rotation x) h hab
end InnerSplitTransport








section CuttingOuterRecovery
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_outer_orbit_of_sector_support
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C)
    (a b : Dart E) (h : M.rotation.SameCycle a b) (hab : a ≠ b)
    (hs : cuttingVertexSupport M P C (C.map.vertexOf d) = tutteSectorSupport M a b h) :
    ∃ j : ℕ, (orbitList C.map.rotation d).map
      (restrictedDartInclusion (fun e => e ∈ P)) = (tutteSector M a b h).rotate j := by
  obtain ⟨c,e,g,j,hj⟩ := C.sectorCycles d
  have hc : cuttingVertexSupport M P C (C.map.vertexOf d) = tutteSectorSupport M c e g := by
    rw [cuttingVertexSupport_eq_orbit, hj, tutteSector_rotated_support_eq]
  have hce : c ≠ e := by
    intro he
    subst e
    rw [tutteSectorSupport_self] at hc
    have hm : restrictedDartInclusion (fun e => e ∈ P) d ∈ cuttingVertexSupport M P C (C.map.vertexOf d) := ⟨d,rfl,rfl⟩
    rw [hc] at hm
    change cuttingVertexSupport M P C (C.map.vertexOf d) ≠ vertexSupport M (cuttingVertexProjection M P C (C.map.vertexOf d)) at hd
    apply hd
    rw [cuttingVertexProjection_vertexOf, hc]
    change M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) = M.vertexOf c at hm
    rw [hm]
  refine ⟨j, ?_⟩
  rw [hj, properSector_eq_of_support_eq M c e a b g h hce hab (hc.symm.trans hs)]
end CuttingOuterRecovery


section ReducedOuterTransport
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)

theorem reducedBelt_outer_sectorCycle
    (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
      Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices (reducedMap M B) P C) :
    IsTutteSectorCycle M ((orbitList C.map.rotation d).map
      (restrictedDartInclusion (fun e => e ∈ P))) := by
  have hm := cutting_support_mem_outerSupports_of_outer (reducedMap M B) P C (C.map.vertexOf d) hd
  rw [houter] at hm
  obtain ⟨i,hi⟩ := hm
  let N := reducedMap M B
  let D := reducedBelt M B hB
  obtain ⟨j,hj⟩ := cutting_outer_orbit_of_sector_support N P C d hd
    (D.alpha (beltNext i)) (D.beta i) (belt_sector_sameCycle N D i)
    (belt_alpha_next_ne_beta N D i) hi.symm
  change _ = (beltLeftSector N D i).rotate j at hj
  rw [reducedBelt_leftSector M B hB i] at hj
  exact ⟨B.alpha (beltNext (reducedBetaIndex i)), B.beta (reducedBetaIndex i),
    belt_sector_sameCycle M B (reducedBetaIndex i), j, hj⟩
end ReducedOuterTransport


section ReducedCuttingReconstruction
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)

theorem reducedBelt_reconstructed_sectorCycles
    (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
      Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB))) :
    IsCuttingRotation M P C.map := by
  intro d
  by_cases hd : C.map.vertexOf d ∈ cuttingOuterVertices (reducedMap M B) P C
  · exact reducedBelt_outer_sectorCycle M B hB P C houter d hd
  · exact cutting_inner_split_sectorCycle M (B.alpha (beltNext 0)) (B.beta 0) P C
      (belt_alpha_next_ne_beta M B 0) (belt_sector_sameCycle M B 0) d hd

end ReducedCuttingReconstruction


section ReconstructedCutting
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)

noncomputable def reducedBelt_reconstructedCutting
    (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
      Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB))) : Cutting M P where
  map := C.map
  connected := C.connected
  sectorCycles := reducedBelt_reconstructed_sectorCycles M B hB P C houter

theorem reducedBelt_reconstructedCutting_map
    (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
      Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB))) :
    (reducedBelt_reconstructedCutting M B hB P C houter).map = C.map := rfl
end ReconstructedCutting


section ReconstructedSupportTransport
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)
variable (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
  Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))

theorem reducedBelt_reconstructedCutting_support (v : C.map.Vertex) :
    cuttingVertexSupport M P (reducedBelt_reconstructedCutting M B hB P C houter) v =
      cuttingVertexSupport (reducedMap M B) P C v := rfl

end ReconstructedSupportTransport


section ReconstructedFaceTransport
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)
variable (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
  Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))

theorem reducedBelt_reconstructedCutting_faceOrbit (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    orbitList (reducedBelt_reconstructedCutting M B hB P C houter).map.facePerm d =
      orbitList C.map.facePerm d := rfl

end ReconstructedFaceTransport


section ReconstructionBoundary
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedMap_vertexSupport_subset (d : Dart E) :
    vertexSupport (reducedMap M B) ((reducedMap M B).vertexOf d) ⊆
      vertexSupport M (M.vertexOf d) := by
  intro x hx
  exact split_vertex_refines_ambient M (B.alpha (beltNext 0)) (B.beta 0)
    (belt_alpha_next_vertex M B 0) hx

end ReconstructionBoundary


section ReconstructionOuter
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)
variable (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
  Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))

theorem reducedBelt_reconstructed_outer_of_outer
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices (reducedMap M B) P C) :
    C.map.vertexOf d ∈ cuttingOuterVertices M P (reducedBelt_reconstructedCutting M B hB P C houter) := by
  intro he
  change cuttingVertexSupport M P (reducedBelt_reconstructedCutting M B hB P C houter) (C.map.vertexOf d) = _ at he
  have hp := cuttingVertexProjection_vertexOf M P (reducedBelt_reconstructedCutting M B hB P C houter) d
  have he2 : cuttingVertexSupport (reducedMap M B) P C (C.map.vertexOf d) =
      vertexSupport M (M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d)) :=
    he.trans (congrArg (vertexSupport M) hp)
  apply hd
  rw [cuttingVertexProjection_vertexOf]
  apply Set.Subset.antisymm
  · have hh := cuttingVertexSupport_subset_ambient (reducedMap M B) P C (C.map.vertexOf d)
    rw [cuttingVertexProjection_vertexOf] at hh
    exact hh
  · rw [he2]
    exact reducedMap_vertexSupport_subset M B _

end ReconstructionOuter


section ReconstructionOldSupports
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)
variable (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
  Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))

theorem reducedBelt_reconstructed_old_outerSupports :
    cuttingOuterVertexSupports (reducedMap M B) P C ⊆
      cuttingOuterVertexSupports M P (reducedBelt_reconstructedCutting M B hB P C houter) := by
  rintro S ⟨v,hv,rfl⟩
  obtain ⟨d,rfl⟩ := C.map.vertexOf_surjective v
  exact ⟨C.map.vertexOf d, reducedBelt_reconstructed_outer_of_outer M B hB P C houter d hv, rfl⟩

theorem reducedBelt_reconstructed_retained_sector_outer (i : Fin (n + 1)) :
    beltLeftSupport M B (reducedBetaIndex i) ∈
      cuttingOuterVertexSupports M P (reducedBelt_reconstructedCutting M B hB P C houter) := by
  apply reducedBelt_reconstructed_old_outerSupports M B hB P C houter
  rw [houter]
  exact ⟨i,reducedBelt_leftSupport M B hB i⟩

end ReconstructionOldSupports


section ReconstructionDetached
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)
variable (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
  Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))

theorem reducedBelt_reconstructed_detached_outer
    (hleft : ∀ d : Dart E, d ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∈ P) :
    beltLeftSupport M B 0 ∈ cuttingOuterVertexSupports M P
      (reducedBelt_reconstructedCutting M B hB P C houter) := by
  obtain ⟨v,hv⟩ := reducedBelt_detached_full_cuttingSupport M B P C hB houter hleft
  obtain ⟨d,rfl⟩ := C.map.vertexOf_surjective v
  refine ⟨C.map.vertexOf d, ?_, hv⟩
  intro he
  change cuttingVertexSupport M P (reducedBelt_reconstructedCutting M B hB P C houter) (C.map.vertexOf d) = _ at he
  have hp := cuttingVertexProjection_vertexOf M P (reducedBelt_reconstructedCutting M B hB P C houter) d
  have he2 : beltLeftSupport M B 0 =
      vertexSupport M (M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d)) :=
    hv.symm.trans (he.trans (congrArg (vertexSupport M) hp))
  have hm : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSupport M B 0 := by
    rw [← hv]
    exact ⟨d,rfl,rfl⟩
  have hh := beltLeftSupport_subset_vertex M B 0 hm
  have ha := belt_alpha_next_vertex M B 0
  apply split_sector_support_ne_ambient M (B.alpha (beltNext 0)) (B.beta 0)
    (belt_sector_sameCycle M B 0) (belt_alpha_next_ne_beta M B 0)
  exact he2.trans (congrArg (vertexSupport M) (hh.trans ha.symm))

end ReconstructionDetached


section ReducedVertexCases
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedMap_splitVertex_cases (d : Dart E)
    (hd : M.vertexOf d = M.vertexOf (B.alpha (beltNext 0))) :
    (reducedMap M B).vertexOf d = (reducedMap M B).vertexOf (B.beta 0) ∨
    (reducedMap M B).vertexOf d = (reducedMap M B).vertexOf (B.alpha (beltNext 0)) := by
  have hu := belt_oppositeSectors_union M B 0
  have hm : d ∈ beltLeftSupport M B 0 ∪ beltRightSupport M B 0 := by
    rw [hu]
    exact hd.trans (belt_alpha_next_vertex M B 0)
  rcases hm with hl | hr
  · left
    exact ((tutteSectorSupport_split_membership M (B.alpha (beltNext 0)) (B.beta 0) d
      (belt_sector_sameCycle M B 0) (belt_alpha_next_ne_beta M B 0) hd).mp hl).symm
  · right
    have he := (tutteSectorSupport_split_membership M (B.beta 0) (B.alpha (beltNext 0)) d
      (belt_sector_sameCycle M B 0).symm (belt_alpha_next_ne_beta M B 0).symm
      (hd.trans (belt_alpha_next_vertex M B 0))).mp hr
    rw [vertexSwitch_commute_arguments M (B.beta 0) (B.alpha (beltNext 0))] at he
    exact he.symm
end ReducedVertexCases


section ReconstructedInnerBoundary
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)
variable (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
  Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))

theorem reducedBelt_reconstructed_inner_outer_support
    (hright : ∀ d : Dart E, d ∈ beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∉ P)
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hi : C.map.vertexOf d ∉ cuttingOuterVertices (reducedMap M B) P C)
    (ho : C.map.vertexOf d ∈ cuttingOuterVertices M P (reducedBelt_reconstructedCutting M B hB P C houter)) :
    cuttingVertexSupport (reducedMap M B) P C (C.map.vertexOf d) = beltLeftSupport M B 0 := by
  let x := restrictedDartInclusion (fun e => e ∈ P) d
  have hs := cutting_inner_support_eq (reducedMap M B) P C d hi
  change _ = vertexSupport (reducedMap M B) ((reducedMap M B).vertexOf x) at hs
  by_cases hv : M.vertexOf x = M.vertexOf (B.alpha (beltNext 0))
  · rcases reducedMap_splitVertex_cases M B x hv with hl | hr
    · rw [hs, hl, reducedMap_detached_vertexSupport M B]
    · exfalso
      let y := M.rotation (B.beta 0)
      have hy : y ∈ cuttingVertexSupport (reducedMap M B) P C (C.map.vertexOf d) := by
        rw [hs, hr]
        exact reducedMap_rightWitness_vertex M B
      obtain ⟨z, _, hz⟩ := hy
      have hp := restrictedDartInclusion_mem (fun e => e ∈ P) z
      exact hright y (reducedBelt_rightWitness_mem M B hB) (hz ▸ hp)
  · exfalso
    apply ho
    have hb : M.vertexOf x ≠ M.vertexOf (B.beta 0) := fun he => hv (he.trans (belt_alpha_next_vertex M B 0).symm)
    have he := split_unaffected_vertexSupport M (B.alpha (beltNext 0)) (B.beta 0) x hv hb
    have hp := cuttingVertexProjection_vertexOf M P (reducedBelt_reconstructedCutting M B hB P C houter) d
    exact hs.trans (he.trans (congrArg (vertexSupport M) hp.symm))
end ReconstructedInnerBoundary


section ReconstructedBoundaryEquality
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)
variable (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
  Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))

theorem reducedBelt_reconstructed_outerSupports_eq
    (hleft : ∀ d : Dart E, d ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∈ P)
    (hright : ∀ d : Dart E, d ∈ beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∉ P) :
    cuttingOuterVertexSupports M P (reducedBelt_reconstructedCutting M B hB P C houter) =
      Set.range (beltLeftSupport M B) := by
  ext S
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨d,rfl⟩ := C.map.vertexOf_surjective v
    by_cases hd : C.map.vertexOf d ∈ cuttingOuterVertices (reducedMap M B) P C
    · have hm := cutting_support_mem_outerSupports_of_outer (reducedMap M B) P C (C.map.vertexOf d) hd
      rw [houter] at hm
      obtain ⟨i,hi⟩ := hm
      exact ⟨reducedBetaIndex i,(reducedBelt_leftSupport M B hB i).symm.trans hi⟩
    · exact ⟨0,(reducedBelt_reconstructed_inner_outer_support M B hB P C houter hright d hd hv).symm⟩
  · rintro ⟨i,rfl⟩
    by_cases hi : i = 0
    · subst i
      exact reducedBelt_reconstructed_detached_outer M B hB P C houter hleft
    · have hp : 0 < i.val := by
        by_contra hn
        apply hi
        apply Fin.ext
        change i.val = 0
        omega
      let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      have hj : reducedBetaIndex j = i := by
        apply Fin.ext
        change i.val - 1 + 1 = i.val
        omega
      rw [← hj]
      exact reducedBelt_reconstructed_retained_sector_outer M B hB P C houter j
end ReconstructedBoundaryEquality


section ReducedFacialSupports
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)

theorem reducedBelt_leftSwirlSupport_eq :
    beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) = beltLeftSwirlSupport M B := by
  ext d
  change d ∈ beltLeftSwirlList (reducedMap M B) (reducedBelt M B hB) ↔ d ∈ beltLeftSwirlList M B
  rw [reducedBelt_leftSwirlList M B hB]

theorem reducedBelt_rightSwirlSupport_eq :
    beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) = beltRightSwirlSupport M B := by
  ext d
  change d ∈ beltRightSwirlList (reducedMap M B) (reducedBelt M B hB) ↔ d ∈ beltRightSwirlList M B
  rw [reducedBelt_rightSwirlList M B hB]
end ReducedFacialSupports


section ReconstructedFacialSwirls
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)
variable (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
  Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))

theorem reducedBelt_reconstructed_swirlFace
    (hface : ∃ d : Dart (RestrictedEdge (fun e => e ∈ P)),
      (orbitList C.map.facePerm d).map (restrictedDartInclusion (fun e => e ∈ P)) =
        beltLeftSwirlList (reducedMap M B) (reducedBelt M B hB)) :
    ∃ d : Dart (RestrictedEdge (fun e => e ∈ P)),
      (orbitList (reducedBelt_reconstructedCutting M B hB P C houter).map.facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ P)) = beltLeftSwirlList M B := by
  obtain ⟨d,hd⟩ := hface
  refine ⟨d, ?_⟩
  rw [reducedBelt_reconstructedCutting_faceOrbit M B hB P C houter d, hd,
    reducedBelt_leftSwirlList M B hB]

omit [Fintype (RestrictedEdge (fun e => e ∈ P))] [DecidableEq (RestrictedEdge (fun e => e ∈ P))] in
theorem reducedBelt_reconstructed_swirlDomains
    (hleft : ∀ d : Dart E, d ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∈ P)
    (hright : ∀ d : Dart E, d ∈ beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∉ P) :
    (∀ d : Dart E, d ∈ beltLeftSwirlSupport M B → d.1 ∈ P) ∧
    (∀ d : Dart E, d ∈ beltRightSwirlSupport M B → d.1 ∉ P) := by
  rw [reducedBelt_leftSwirlSupport_eq M B hB] at hleft
  rw [reducedBelt_rightSwirlSupport_eq M B hB] at hright
  exact ⟨hleft,hright⟩
end ReconstructedFacialSwirls


section ReducedOrdinaryFaces
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)

theorem reducedBelt_ordinaryFace_excludes_rightWitness (x : Dart E)
    (hright : ∀ d : Dart E, d ∈ beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∉ P)
    (hface : ∀ d : Dart E, d ∈ orbitList (reducedMap M B).facePerm x → d.1 ∈ P) :
    (reducedMap M B).faceOf x ≠ (reducedMap M B).faceOf (M.rotation (B.beta 0)) := by
  intro he
  have hm : M.rotation (B.beta 0) ∈ orbitList (reducedMap M B).facePerm x :=
    (mem_orbitList_iff _ _ _).mpr (((reducedMap M B).faceOf_eq_iff _ _).mp he)
  exact hright _ (reducedBelt_rightWitness_mem M B hB) (hface _ hm)
end ReducedOrdinaryFaces


section ReducedFaceOrbitTransport
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2))

theorem reducedMap_faceOrbit_of_unaffected (x : Dart E)
    (ha : M.faceOf x ≠ B.face (beltNext 0))
    (hb : M.faceOf x ≠ B.face 0) :
    orbitList (reducedMap M B).facePerm x = orbitList M.facePerm x := by
  change orbitList (beltReductionMap M B 0).dual.rotation x = orbitList M.dual.rotation x
  rw [beltReduction_dual_switch M B 0]
  apply split_unaffected_orbitList
  · intro he
    apply ha
    exact he.trans (B.alpha_face (beltNext 0))
  · intro he
    apply hb
    exact he.trans (B.beta_face 0)
end ReducedFaceOrbitTransport


section ReducedFaceAvoidance
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)

theorem reducedMap_ordinaryFace_unaffected (x : Dart E)
    (hright : ∀ d : Dart E, d ∈ beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∉ P)
    (hface : ∀ d : Dart E, d ∈ orbitList (reducedMap M B).facePerm x → d.1 ∈ P) :
    M.faceOf x ≠ B.face (beltNext 0) ∧ M.faceOf x ≠ B.face 0 := by
  let a : Dart E := B.alpha (beltNext 0)
  let b : Dart E := B.beta 0
  have ha : M.faceOf (Dart.reverse a) = B.face (beltNext 0) := B.alpha_face (beltNext 0)
  have hb : M.faceOf (Dart.reverse b) = B.face 0 := B.beta_face 0
  have hab : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b) :=
    beltReduction_distinct_faces M B (by omega) 0
  have hn := reducedBelt_ordinaryFace_excludes_rightWitness M B hB P x hright hface
  change (vertexSwitch M a b).faceOf x ≠ (vertexSwitch M a b).faceOf (M.rotation b) at hn
  have hrev : Dart.reverse (Dart.reverse a) = a := by
    rcases a with ⟨e, t⟩
    cases t <;> rfl
  have hstep : (vertexSwitch M a b).facePerm (Dart.reverse a) = M.rotation b :=
    calc
      (vertexSwitch M a b).facePerm (Dart.reverse a) =
          (vertexSwitch M a b).rotation (Dart.reverse (Dart.reverse a)) := rfl
      _ = (vertexSwitch M a b).rotation a := congrArg (fun d : Dart E => (vertexSwitch M a b).rotation d) hrev
      _ = M.rotation b := vertexSwitch_rotation_left M a b
  have hw : (vertexSwitch M a b).faceOf (M.rotation b) =
      (vertexSwitch M a b).faceOf (Dart.reverse a) :=
    (congrArg (fun d : Dart E => (vertexSwitch M a b).faceOf d) hstep).symm.trans
      ((vertexSwitch M a b).faceOf_facePerm (Dart.reverse a))
  have hnot : ¬ (M.faceOf x = B.face (beltNext 0) ∨ M.faceOf x = B.face 0) := by
    intro hx
    have hx2 : M.faceOf x = M.faceOf (Dart.reverse a) ∨ M.faceOf x = M.faceOf (Dart.reverse b) := by
      rw [ha, hb]
      exact hx
    exact hn ((switch_merged_face_contains M a b x hab hx2).trans hw.symm)
  exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
end ReducedFaceAvoidance


section ReconstructedFaceClassification
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)
variable (houter : cuttingOuterVertexSupports (reducedMap M B) P C =
  Set.range (beltLeftSupport (reducedMap M B) (reducedBelt M B hB)))

theorem reducedBelt_reconstructed_faceClassification
    (hright : ∀ d : Dart E, d ∈ beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∉ P)
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hc : (∃ j : ℕ, (orbitList C.map.facePerm d).map (restrictedDartInclusion (fun e => e ∈ P)) =
        (beltLeftSwirlList (reducedMap M B) (reducedBelt M B hB)).rotate j) ∨
      (orbitList C.map.facePerm d).map (restrictedDartInclusion (fun e => e ∈ P)) =
        orbitList (reducedMap M B).facePerm (restrictedDartInclusion (fun e => e ∈ P) d)) :
    (∃ j : ℕ, (orbitList (reducedBelt_reconstructedCutting M B hB P C houter).map.facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ P)) = (beltLeftSwirlList M B).rotate j) ∨
    ((∀ i : Fin (n + 2), M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i) ∧
      (orbitList (reducedBelt_reconstructedCutting M B hB P C houter).map.facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ P)) = orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d)) := by
  rw [reducedBelt_reconstructedCutting_faceOrbit M B hB P C houter d]
  rcases hc with ⟨j,hj⟩ | ho
  · left
    exact ⟨j, hj.trans (congrArg (fun L : List (Dart E) => L.rotate j) (reducedBelt_leftSwirlList M B hB))⟩
  · right
    let x := restrictedDartInclusion (fun e => e ∈ P) d
    have hret : ∀ z : Dart E, z ∈ orbitList (reducedMap M B).facePerm x → z.1 ∈ P := by
      intro z hz
      change z ∈ orbitList (reducedMap M B).facePerm (restrictedDartInclusion (fun e => e ∈ P) d) at hz
      rw [← ho] at hz
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
      exact restrictedDartInclusion_mem _ e
    have ha := reducedMap_ordinaryFace_unaffected M B hB P x hright hret
    have ht := reducedMap_faceOrbit_of_unaffected M B x ha.1 ha.2
    refine ⟨?_, ho.trans ht⟩
    intro i hi
    have hne := beltRightSegment_nonempty M B i
    obtain ⟨z,hz⟩ : ∃ z, z ∈ beltRightSegment M B i := by
      cases hL : beltRightSegment M B i with
      | nil => exact False.elim (hne hL)
      | cons z zs => exact ⟨z, by simp⟩
    have hz' : z ∈ beltRightSegmentSupport M B i := hz
    have hf : M.faceOf z = B.face i := beltRightSegment_subset_face M B i hz'
    have hm : z ∈ orbitList M.facePerm x := (mem_orbitList_iff _ _ _).mpr ((M.faceOf_eq_iff _ _).mp (hi.trans hf.symm))
    have hr : z ∈ beltRightSwirlSupport M B := (mem_beltRightSwirlSupport M B z).mpr ⟨i,hz'⟩
    have hr' : z ∈ beltRightSwirlSupport (reducedMap M B) (reducedBelt M B hB) := by
      rw [reducedBelt_rightSwirlSupport_eq M B hB]
      exact hr
    exact hright z hr' (hret z (by rw [ht]; exact hm))
end ReconstructedFaceClassification


section GeneralLeftCuttingSpec
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

def LeftBeltCuttingSpec : Prop :=
  cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B) ∧
  (∃ d : Dart (RestrictedEdge (fun e => e ∈ P)),
    (orbitList C.map.facePerm d).map (restrictedDartInclusion (fun e => e ∈ P)) = beltLeftSwirlList M B) ∧
  (∀ d : Dart (RestrictedEdge (fun e => e ∈ P)),
    (∃ j : ℕ, (orbitList C.map.facePerm d).map (restrictedDartInclusion (fun e => e ∈ P)) = (beltLeftSwirlList M B).rotate j) ∨
    ((∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i) ∧
      (orbitList C.map.facePerm d).map (restrictedDartInclusion (fun e => e ∈ P)) = orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d))) ∧
  (∀ d : Dart E, d ∈ beltLeftSwirlSupport M B → d.1 ∈ P) ∧
  (∀ d : Dart E, d ∈ beltRightSwirlSupport M B → d.1 ∉ P)
end GeneralLeftCuttingSpec


section GeneralLeftCuttingBase
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)
variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltLeftEdges M B))]

theorem unitBelt_leftCuttingSpec (hm : M.DartConnected) (hp : CombinatoriallyPlanar M) :
    LeftBeltCuttingSpec M B (unitBeltLeftEdges M B) (unitBeltLeftCutting M B) := by
  obtain ⟨ho,hf,hc,hl,hr,_,_⟩ := tutte84_order_one M B hm hp
  refine ⟨?_,hf,?_,hl,hr⟩
  · rw [ho]
    ext S
    constructor
    · intro hs
      exact ⟨0, (Set.mem_singleton_iff.mp hs).symm⟩
    · rintro ⟨i,hi⟩
      have he : i = 0 := Subsingleton.elim _ _
      subst i
      exact Set.mem_singleton_iff.mpr hi.symm
  · intro d
    rcases hc d with h | ⟨hn,he⟩
    · exact Or.inl h
    · exact Or.inr ⟨fun i => by have hi : i = 0 := Subsingleton.elim _ _; subst i; exact hn, he⟩
end GeneralLeftCuttingBase


section GeneralLeftCuttingStep
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)

theorem reducedBelt_leftCuttingSpec
    (hs : LeftBeltCuttingSpec (reducedMap M B) (reducedBelt M B hB) P C) :
    LeftBeltCuttingSpec M B P (reducedBelt_reconstructedCutting M B hB P C hs.1) := by
  obtain ⟨ho,hf,hc,hl,hr⟩ := hs
  have hd := reducedBelt_reconstructed_swirlDomains M B hB P hl hr
  refine ⟨reducedBelt_reconstructed_outerSupports_eq M B hB P C ho hl hr,
    reducedBelt_reconstructed_swirlFace M B hB P C ho hf, ?_, hd.1, hd.2⟩
  intro d
  apply reducedBelt_reconstructed_faceClassification M B hB P C ho hr d
  rcases hc d with h | h
  · exact Or.inl h
  · exact Or.inr h.2
end GeneralLeftCuttingStep


section GeneralJordanExistence
variable {E : Type u} [Fintype E] [DecidableEq E]

theorem tutte84_leftCutting_exists (n : ℕ) (M : RotationMap E)
    (B : Belt M (n + 1)) (hB : IsAdmissibleBelt M B)
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M) :
    ∃ (P : Set E) (fp : Fintype (RestrictedEdge (fun e => e ∈ P)))
      (dp : DecidableEq (RestrictedEdge (fun e => e ∈ P)))
      (C : @Cutting E _ _ M P fp dp),
      @LeftBeltCuttingSpec E _ _ M (n + 1) B P fp dp C := by
  induction n generalizing M with
  | zero =>
    classical
    let P := unitBeltLeftEdges M B
    let fp : Fintype (RestrictedEdge (fun e => e ∈ P)) := Fintype.ofFinite _
    let dp : DecidableEq (RestrictedEdge (fun e => e ∈ P)) := Classical.decEq _
    exact ⟨P, fp, dp, unitBeltLeftCutting M B, unitBelt_leftCuttingSpec M B hm hp⟩
  | succ n ih =>
    have hc := beltReduction_connected M B (by omega) 0 hm
    have hplan := beltReduction_planar M B 0 hp
    obtain ⟨P, fp, dp, C, hs⟩ := ih (reducedMap M B) (reducedBelt M B hB)
      (reducedBelt_admissible M B hB) hc hplan
    let := fp
    let := dp
    exact ⟨P, fp, dp, reducedBelt_reconstructedCutting M B hB P C hs.1,
      reducedBelt_leftCuttingSpec M B hB P C hs⟩
end GeneralJordanExistence


section GeneralJordanUniqueness
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P Q : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))] [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable [Fintype (RestrictedEdge (fun e => e ∈ Q))] [DecidableEq (RestrictedEdge (fun e => e ∈ Q))]
variable (C : Cutting M P) (D : Cutting M Q)

theorem tutte84_leftCutting_unique (hm : M.DartConnected)
    (hC : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (hD : cuttingOuterVertexSupports M Q D = Set.range (beltLeftSupport M B)) :
    P = Q ∧ cuttingRotationGraph M P C = cuttingRotationGraph M Q D :=
  cutting_unique_of_outerSupports_eq M P C Q D hm (hC.trans hD.symm)
end GeneralJordanUniqueness


section BeltComplementBoundary
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBelt_attachmentVertices_eq (hs : LeftBeltCuttingSpec M B P C) :
    M.toNetwork.edgePartBoundary P = Set.range (beltVertex M B) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hl, _⟩ := (attachmentVertices_support_iff M P v).mp hv
    obtain ⟨d, hd⟩ := hl
    change M.vertexOf d = v ∧ d.1 ∈ P at hd
    obtain ⟨T, hT, hdT⟩ := cuttingOuterSupport_cover_attachment M P C d hd.2 (hd.1.symm ▸ hv)
    rw [hs.1] at hT
    obtain ⟨i, hi⟩ := hT
    have hmem : d ∈ beltLeftSupport M B i := hi.symm ▸ hdT
    exact ⟨i, (beltLeftSupport_subset_vertex M B i hmem).symm.trans hd.1⟩
  · rintro ⟨i, rfl⟩
    apply (attachmentVertices_support_iff M P (beltVertex M B i)).mpr
    constructor
    · refine ⟨M.rotation (B.alpha (beltNext i)), ?_⟩
      change M.vertexOf (M.rotation (B.alpha (beltNext i))) = beltVertex M B i ∧ _
      exact ⟨(M.vertexOf_rotation _).trans (belt_alpha_next_vertex M B i),
        hs.2.2.2.1 _ (belt_leftSwirl_angleAfter_mem M B (beltNext i))⟩
    · refine ⟨M.rotation (B.beta i), ?_⟩
      change M.vertexOf (M.rotation (B.beta i)) = beltVertex M B i ∧ _
      exact ⟨M.vertexOf_rotation _, hs.2.2.2.2 _ (belt_rightSwirl_angleAfter_mem M B i)⟩

theorem rightBelt_attachmentVertices_eq (hs : LeftBeltCuttingSpec M B P C) :
    M.toNetwork.edgePartBoundary Pᶜ = Set.range (beltVertex M B) :=
  (M.toNetwork.edgePartBoundary_compl P).trans (leftBelt_attachmentVertices_eq M B P C hs)
end BeltComplementBoundary


section RestrictedConnectivityTransport
variable {E : Type u} [Fintype E] [DecidableEq E]
variable (M N : RotationMap E) (P : E → Prop)

omit [DecidableEq E] in
theorem walk_of_vertex_refinement
    (h : ∀ x y : Dart E, N.vertexOf x = N.vertexOf y → M.vertexOf x = M.vertexOf y)
    {x y : Dart E} (hw : N.Walk x y) : M.Walk x y := by
  apply Theorie.RelationalSurgery.walk_map_of_steps id _ hw
  intro a b hab
  rcases hab with hr | hr
  · apply M.walk_of_vertexOf_eq
    exact h _ _ ((N.vertexOf_rotation _).symm.trans (congrArg N.vertexOf hr.symm))
  · exact Relation.ReflTransGen.single (Or.inr hr)

omit [DecidableEq E] in
theorem restrictedMap_connected_of_vertex_refinement
    [Fintype (RestrictedEdge P)]
    (h : ∀ x y : Dart E, P x.1 → P y.1 → N.vertexOf x = N.vertexOf y → M.vertexOf x = M.vertexOf y)
    (hc : (restrictedMap N P).DartConnected) : (restrictedMap M P).DartConnected := by
  refine ⟨hc.1, ?_⟩
  intro a b
  apply walk_of_vertex_refinement (restrictedMap M P) (restrictedMap N P) _ (hc.2 a b)
  intro x y he
  apply ((restrictedMap M P).vertexOf_eq_iff x y).mpr
  apply (restrictedMap_sameCycle_iff M P x y).mpr
  apply (M.vertexOf_eq_iff _ _).mp
  apply h _ _ (restrictedDartInclusion_mem P x) (restrictedDartInclusion_mem P y)
  apply (N.vertexOf_eq_iff _ _).mpr
  exact (restrictedMap_sameCycle_iff N P x y).mp (((restrictedMap N P).vertexOf_eq_iff x y).mp he)
end RestrictedConnectivityTransport


section RightRestrictionBase
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_rightSplitRestriction_connected
    [Fintype (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B))] :
    (restrictedMap (unitBeltSplitMap M B) (fun e => e ∈ unitBeltRightEdges M B)).DartConnected := by
  obtain ⟨e, he⟩ := unitBelt_rightEdges_nonempty M B
  refine ⟨⟨⟨e, he⟩⟩, ?_⟩
  intro x y
  let P : E → Prop := fun e => e ∈ unitBeltRightEdges M B
  apply (restrictedMap_walk_iff_of_stable (unitBeltSplitMap M B) P
    (unitBelt_rightEdges_stable M B) x y).mpr
  apply (componentOf_eq_iff (unitBeltSplitMap M B) _ _).mp
  exact ((unitBelt_mem_rightEdges_iff M B _).mp (restrictedDartInclusion_mem P x)).trans
    ((unitBelt_mem_rightEdges_iff M B _).mp (restrictedDartInclusion_mem P y)).symm

theorem unitBelt_rightRestriction_connected
    [Fintype (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B))] :
    (restrictedMap M (fun e => e ∈ unitBeltRightEdges M B)).DartConnected := by
  apply restrictedMap_connected_of_vertex_refinement M (unitBeltSplitMap M B)
    (fun e => e ∈ unitBeltRightEdges M B) _ (unitBelt_rightSplitRestriction_connected M B)
  intro x y hx hy hxy
  exact split_vertex_refines_ambient M (B.alpha 0) (B.beta 0) (unitBelt_same_vertex M B) hxy
end RightRestrictionBase


section RightRestrictionStep
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∉ P))]

theorem reducedBelt_rightRestriction_connected
    (hc : (restrictedMap (reducedMap M B) (fun e => e ∉ P)).DartConnected) :
    (restrictedMap M (fun e => e ∉ P)).DartConnected := by
  apply restrictedMap_connected_of_vertex_refinement M (reducedMap M B) (fun e => e ∉ P) _ hc
  intro x y hx hy hxy
  exact split_vertex_refines_ambient M (B.alpha (beltNext 0)) (B.beta 0)
    (belt_alpha_next_vertex M B 0) hxy
end RightRestrictionStep






section SectorReturn
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_returnPredecessor (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    returnPredecessor M.rotation (fun d => d ∉ tutteSector M a b h)
      ⟨a, properSector_start_not_mem M a b h hab⟩ = b := by
  let Q : Dart E → Prop := fun d => d ∉ tutteSector M a b h
  let x : Subtype Q := ⟨a, properSector_start_not_mem M a b h hab⟩
  let k := (cyclicIndex M.rotation a b h).val
  have hk := cyclicIndex_pow M.rotation a b h
  have he : Q ((M.rotation ^ (k + 1)) x.val) := by
    change (M.rotation ^ (k + 1)) a ∉ tutteSector M a b h
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (M.rotation ((M.rotation ^ k) a)) ∉ tutteSector M a b h
    rw [show (M.rotation ^ k) a = b from hk]
    exact properSector_exit_outside M a b h hab
  have hm := firstReturnTime_min M.rotation Q x (k + 1) (by omega) he
  have ht := firstReturnTime_pos M.rotation Q x
  have hf := firstReturnTime_mem M.rotation Q x
  have htime : firstReturnTime M.rotation Q x = k + 1 := by
    by_contra hn
    exact hf (properSector_pow_mem M a b h hab _ ht (by omega))
  change returnPredecessor M.rotation Q x = b
  unfold returnPredecessor
  rw [htime, show k + 1 - 1 = k by omega]
  exact hk
end SectorReturn


section SectorInduced
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_inducedPerm_eq (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    inducedPerm (vertexSwitch M a b).rotation (fun d => d ∉ tutteSector M a b h) =
      inducedPerm M.rotation (fun d => d ∉ tutteSector M a b h) := by
  let Q : Dart E → Prop := fun d => d ∉ tutteSector M a b h
  let x : Subtype Q := ⟨a, properSector_start_not_mem M a b h hab⟩
  have he : returnPredecessor M.rotation Q x = b :=
    properSector_returnPredecessor M a b h hab
  have hi := swapReturn_inducedPerm_eq M.rotation Q x
  rw [he] at hi
  exact hi
end SectorInduced




section RightRestrictionInvariance
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (P : Set E)

theorem reducedBelt_rightRestriction_eq
    (hret : ∀ d : Dart E, d ∈ beltLeftSupport M B 0 → d.1 ∈ P) :
    restrictedMap (reducedMap M B) (fun e => e ∉ P) =
      restrictedMap M (fun e => e ∉ P) := by
  have he := properSector_inducedPerm_eq M (B.alpha (beltNext 0)) (B.beta 0)
    (belt_sector_sameCycle M B 0) (belt_alpha_next_ne_beta M B 0)
  have hi := inducedPerm_eq_of_superset _ _ (fun d : Dart E => d.1 ∉ P) _
    (fun d hd hs => hd (hret d hs)) he
  unfold restrictedMap
  rw [show inducedPerm (reducedMap M B).rotation (fun d : Dart E => d.1 ∉ P) =
    inducedPerm M.rotation (fun d : Dart E => d.1 ∉ P) from hi]
end RightRestrictionInvariance


section UnitRightRestrictionInvariance
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_rightRestriction_eq (hp : CombinatoriallyPlanar M) :
    restrictedMap (unitBeltSplitMap M B) (fun e => e ∈ unitBeltRightEdges M B) =
      restrictedMap M (fun e => e ∈ unitBeltRightEdges M B) := by
  let a := B.alpha 0
  let b := B.beta 0
  have h : M.rotation.SameCycle a b := (M.vertexOf_eq_iff _ _).mp (unitBelt_same_vertex M B)
  have hab : a ≠ b := B.alpha_ne_beta 0 0
  have he := properSector_inducedPerm_eq M a b h hab
  have hi := inducedPerm_eq_of_superset _ _
    (fun d : Dart E => d.1 ∈ unitBeltRightEdges M B) _ (by
      intro d hd hs
      have hv : M.vertexOf d = M.vertexOf a :=
        tutteSectorSupport_subset_vertex M a b h hs
      have hvs := (tutteSectorSupport_split_membership M a b d h hab hv).mp hs
      have hc : componentOf (unitBeltSplitMap M B) d = unitBeltLeftComponent M B := by
        change componentOf (vertexSwitch M a b) d = componentOf (vertexSwitch M a b) b
        exact (vertexComponent_vertexOf (vertexSwitch M a b) d).symm.trans
          ((congrArg (vertexComponent (vertexSwitch M a b)) hvs.symm).trans
            (vertexComponent_vertexOf (vertexSwitch M a b) b))
      have hl := (unitBelt_mem_leftEdges_iff M B d).mpr hc
      exact Set.disjoint_left.mp (unitBelt_edgeDomains_disjoint M B hp) hl hd) he
  unfold restrictedMap
  rw [show inducedPerm (unitBeltSplitMap M B).rotation (fun d : Dart E => d.1 ∈ unitBeltRightEdges M B) =
    inducedPerm M.rotation (fun d : Dart E => d.1 ∈ unitBeltRightEdges M B) from hi]
end UnitRightRestrictionInvariance


section UnitRightRestrictionFaceTransport
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)
variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B))]

theorem unitBelt_rightRestriction_faceOrbitList (hp : CombinatoriallyPlanar M)
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B))) :
    (orbitList (restrictedMap M (fun e => e ∈ unitBeltRightEdges M B)).facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B)) =
    orbitList (unitBeltSplitMap M B).facePerm
      (restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B) d) := by
  rw [← unitBelt_rightRestriction_eq M B hp]
  exact orbitTransport_list_eq
    (restrictedMap (unitBeltSplitMap M B) (fun e => e ∈ unitBeltRightEdges M B)).facePerm
    (unitBeltSplitMap M B).facePerm
    (restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B))
    (restrictedDartInclusion_injective _)
    (restrictedMap_facePerm_of_stable (unitBeltSplitMap M B)
      (fun e => e ∈ unitBeltRightEdges M B) (unitBelt_rightEdges_stable M B)) d

theorem unitBelt_rightRestriction_has_rightSwirlFace (hp : CombinatoriallyPlanar M) :
    ∃ d : Dart (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B)),
      (orbitList (restrictedMap M (fun e => e ∈ unitBeltRightEdges M B)).facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B)) =
      beltRightSwirlList M B := by
  let x : Dart E := M.rotation (B.beta 0)
  have hx : x.1 ∈ unitBeltRightEdges M B :=
    unitBelt_rightSwirl_retained M B x (belt_rightSwirl_angleAfter_mem M B 0)
  let d : Dart (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B)) :=
    (⟨x.1, hx⟩, x.2)
  have hd : restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B) d = x := rfl
  refine ⟨d, ?_⟩
  rw [unitBelt_rightRestriction_faceOrbitList M B hp d, hd]
  exact unitBelt_rightSwirlOrbitList M B

end UnitRightRestrictionFaceTransport


section UnitRightRestrictionFaceClassification
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_rightDart_on_beltFace (hp : CombinatoriallyPlanar M)
    (d : Dart E) (hd : d.1 ∈ unitBeltRightEdges M B)
    (hf : M.faceOf d = B.face 0) :
    d ∈ beltRightSwirlSupport M B := by
  have hm : d ∈ beltLeftSwirlSupport M B ∪ beltRightSwirlSupport M B := by
    rw [beltSwirlSupports_union M B]
    exact ⟨0, hf⟩
  rcases hm with hl | hr
  · exact False.elim (unitBelt_leftSwirl_excluded_right M B hp d hl hd)
  · exact hr

variable [Fintype (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B))]

theorem unitBelt_rightRestriction_faceClassification (hp : CombinatoriallyPlanar M)
    (d : Dart (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B))) :
    (∃ n : ℕ, (orbitList (restrictedMap M (fun e => e ∈ unitBeltRightEdges M B)).facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B)) =
      (beltRightSwirlList M B).rotate n) ∨
    (M.faceOf (restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B) d) ≠ B.face 0 ∧
      (orbitList (restrictedMap M (fun e => e ∈ unitBeltRightEdges M B)).facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B)) =
      orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B) d)) := by
  let x := restrictedDartInclusion (fun e => e ∈ unitBeltRightEdges M B) d
  by_cases hf : M.faceOf x = B.face 0
  · left
    have hm := unitBelt_rightDart_on_beltFace M B hp x
      (restrictedDartInclusion_mem (fun e => e ∈ unitBeltRightEdges M B) d) hf
    change x ∈ beltRightSwirlList M B at hm
    rw [← unitBelt_rightSwirlOrbitList M B] at hm
    have hs := (mem_orbitList_iff _ _ _).mp hm
    refine ⟨(cyclicIndex (unitBeltSplitMap M B).facePerm (M.rotation (B.beta 0)) x hs).val, ?_⟩
    rw [unitBelt_rightRestriction_faceOrbitList M B hp d]
    change orbitList (unitBeltSplitMap M B).facePerm x = _
    rw [← unitBelt_rightSwirlOrbitList M B]
    exact orbitList_rotate _ _ _ hs
  · exact Or.inr ⟨hf, (unitBelt_rightRestriction_faceOrbitList M B hp d).trans
      (unitBelt_unaffected_faceOrbitList M B x hf)⟩

end UnitRightRestrictionFaceClassification


section ReducedRightFaceAvoidance
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)

theorem reducedMap_rightOrdinaryFace_unaffected (x : Dart E)
    (hleft : ∀ d : Dart E, d ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) → d.1 ∈ P)
    (hface : ∀ d : Dart E, d ∈ orbitList (reducedMap M B).facePerm x → d.1 ∉ P) :
    M.faceOf x ≠ B.face (beltNext 0) ∧ M.faceOf x ≠ B.face 0 := by
  let a : Dart E := B.alpha (beltNext 0)
  let b : Dart E := B.beta 0
  have ha : M.faceOf (Dart.reverse a) = B.face (beltNext 0) := B.alpha_face (beltNext 0)
  have hb : M.faceOf (Dart.reverse b) = B.face 0 := B.beta_face 0
  have hab : M.faceOf (Dart.reverse a) ≠ M.faceOf (Dart.reverse b) :=
    beltReduction_distinct_faces M B (by omega) 0
  have hstep : (vertexSwitch M a b).facePerm (Dart.reverse b) = M.rotation a :=
    ((vertexSwitch M a b).facePerm_reverse b).trans (vertexSwitch_rotation_right M a b)
  have hw : (vertexSwitch M a b).faceOf (M.rotation a) =
      (vertexSwitch M a b).faceOf (Dart.reverse b) :=
    (congrArg (fun d : Dart E => (vertexSwitch M a b).faceOf d) hstep).symm.trans
      ((vertexSwitch M a b).faceOf_facePerm (Dart.reverse b))
  have hnot : ¬ (M.faceOf x = B.face (beltNext 0) ∨ M.faceOf x = B.face 0) := by
    intro hx
    have hx2 : M.faceOf x = M.faceOf (Dart.reverse a) ∨ M.faceOf x = M.faceOf (Dart.reverse b) := by
      rw [ha, hb]
      exact hx
    have hm := switch_merged_face_contains M a b x hab hx2
    have he : (reducedMap M B).faceOf x = (reducedMap M B).faceOf (M.rotation a) :=
      hm.trans ((switch_merges_distinct_faces M a b hab).trans hw.symm)
    have hmem : M.rotation a ∈ orbitList (reducedMap M B).facePerm x :=
      (mem_orbitList_iff _ _ _).mpr (((reducedMap M B).faceOf_eq_iff _ _).mp he)
    exact hface _ hmem (hleft _ (reducedBelt_leftWitness_mem M B hB))
  exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩

end ReducedRightFaceAvoidance


section ReducedRightFaceClassification
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∉ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∉ P))]

theorem reducedBelt_rightRestriction_faceClassification
    (hdet : ∀ z : Dart E, z ∈ beltLeftSupport M B 0 → z.1 ∈ P)
    (hleft : ∀ z : Dart E, z ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) → z.1 ∈ P)
    (d : Dart (RestrictedEdge (fun e => e ∉ P)))
    (hc : (∃ j : ℕ, (orbitList (restrictedMap (reducedMap M B) (fun e => e ∉ P)).facePerm d).map
        (restrictedDartInclusion (fun e => e ∉ P)) =
        (beltRightSwirlList (reducedMap M B) (reducedBelt M B hB)).rotate j) ∨
      (orbitList (restrictedMap (reducedMap M B) (fun e => e ∉ P)).facePerm d).map
        (restrictedDartInclusion (fun e => e ∉ P)) =
        orbitList (reducedMap M B).facePerm (restrictedDartInclusion (fun e => e ∉ P) d)) :
    (∃ j : ℕ, (orbitList (restrictedMap M (fun e => e ∉ P)).facePerm d).map
      (restrictedDartInclusion (fun e => e ∉ P)) = (beltRightSwirlList M B).rotate j) ∨
    ((∀ i : Fin (n + 2), M.faceOf (restrictedDartInclusion (fun e => e ∉ P) d) ≠ B.face i) ∧
      (orbitList (restrictedMap M (fun e => e ∉ P)).facePerm d).map
        (restrictedDartInclusion (fun e => e ∉ P)) =
        orbitList M.facePerm (restrictedDartInclusion (fun e => e ∉ P) d)) := by
  rw [← reducedBelt_rightRestriction_eq M B P hdet]
  rcases hc with ⟨j, hj⟩ | ho
  · left
    exact ⟨j, hj.trans (congrArg (fun L : List (Dart E) => L.rotate j)
      (reducedBelt_rightSwirlList M B hB))⟩
  · right
    let x := restrictedDartInclusion (fun e => e ∉ P) d
    have hret : ∀ z : Dart E, z ∈ orbitList (reducedMap M B).facePerm x → z.1 ∉ P := by
      intro z hz
      change z ∈ orbitList (reducedMap M B).facePerm (restrictedDartInclusion (fun e => e ∉ P) d) at hz
      rw [← ho] at hz
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
      exact restrictedDartInclusion_mem _ e
    have ha := reducedMap_rightOrdinaryFace_unaffected M B hB P x hleft hret
    have ht := reducedMap_faceOrbit_of_unaffected M B x ha.1 ha.2
    refine ⟨?_, ho.trans ht⟩
    intro i hi
    have hne := beltLeftSegment_nonempty M B i
    obtain ⟨z, hz⟩ : ∃ z, z ∈ beltLeftSegment M B i := by
      cases hL : beltLeftSegment M B i with
      | nil => exact False.elim (hne hL)
      | cons z zs => exact ⟨z, by simp⟩
    have hzS : z ∈ beltLeftSegmentSupport M B i := hz
    have hf : M.faceOf z = B.face i := beltLeftSegment_subset_face M B i hzS
    have hm : z ∈ orbitList M.facePerm x :=
      (mem_orbitList_iff _ _ _).mpr ((M.faceOf_eq_iff _ _).mp (hi.trans hf.symm))
    have hl : z ∈ beltLeftSwirlSupport M B :=
      (mem_beltLeftSwirlSupport M B z).mpr ⟨i, hzS⟩
    have hlR : z ∈ beltLeftSwirlSupport (reducedMap M B) (reducedBelt M B hB) := by
      change z ∈ beltLeftSwirlList (reducedMap M B) (reducedBelt M B hB)
      rw [reducedBelt_leftSwirlList M B hB]
      exact hl
    exact hret z (by rw [ht]; exact hm) (hleft z hlR)

end ReducedRightFaceClassification


section GeneralRightRestrictionFaceSpec
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (Q : Set E)

def RightBeltRestrictionFaceSpec : Prop := by
  classical
  let : Fintype (RestrictedEdge (fun e => e ∈ Q)) := Fintype.ofFinite _
  exact
    (∃ d : Dart (RestrictedEdge (fun e => e ∈ Q)),
      (orbitList (restrictedMap M (fun e => e ∈ Q)).facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ Q)) = beltRightSwirlList M B) ∧
    (∀ d : Dart (RestrictedEdge (fun e => e ∈ Q)),
      (∃ j : ℕ, (orbitList (restrictedMap M (fun e => e ∈ Q)).facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ Q)) = (beltRightSwirlList M B).rotate j) ∨
      ((∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ Q) d) ≠ B.face i) ∧
        (orbitList (restrictedMap M (fun e => e ∈ Q)).facePerm d).map
          (restrictedDartInclusion (fun e => e ∈ Q)) =
          orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ Q) d)))

end GeneralRightRestrictionFaceSpec

section GeneralRightRestrictionFaceBase
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (B : Belt M 1)

theorem unitBelt_rightRestrictionFaceSpec (hp : CombinatoriallyPlanar M) :
    RightBeltRestrictionFaceSpec M B (unitBeltRightEdges M B) := by
  classical
  let : Fintype (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B)) := Fintype.ofFinite _
  unfold RightBeltRestrictionFaceSpec
  refine ⟨unitBelt_rightRestriction_has_rightSwirlFace M B hp, ?_⟩
  intro d
  rcases unitBelt_rightRestriction_faceClassification M B hp d with h | ⟨hn, he⟩
  · exact Or.inl h
  · exact Or.inr ⟨fun i => by have hi : i = 0 := Subsingleton.elim _ _; subst i; exact hn, he⟩

theorem unitBelt_complementRestrictionFaceSpec (hm : M.DartConnected)
    (hp : CombinatoriallyPlanar M) :
    RightBeltRestrictionFaceSpec M B (unitBeltLeftEdges M B)ᶜ := by
  rw [← unitBelt_rightEdges_eq_compl M B hm hp]
  exact unitBelt_rightRestrictionFaceSpec M B hp

end GeneralRightRestrictionFaceBase


section GeneralRightRestrictionFaceStep
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 2)) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting (reducedMap M B) P)

theorem reducedBelt_rightRestrictionFaceSpec
    (hs : LeftBeltCuttingSpec (reducedMap M B) (reducedBelt M B hB) P C)
    (hr : RightBeltRestrictionFaceSpec (reducedMap M B) (reducedBelt M B hB) Pᶜ) :
    RightBeltRestrictionFaceSpec M B Pᶜ := by
  classical
  let : Fintype (RestrictedEdge (fun e => e ∉ P)) := Fintype.ofFinite _
  have hl := hs.2.2.2.1
  have hd : ∀ z : Dart E, z ∈ beltLeftSupport M B 0 → z.1 ∈ P :=
    reducedBelt_detached_all_edges_retained M B P C hB hs.1 hl
  have he : restrictedMap (reducedMap M B) (fun e => e ∈ Pᶜ) =
      restrictedMap M (fun e => e ∈ Pᶜ) :=
    reducedBelt_rightRestriction_eq M B P hd
  unfold RightBeltRestrictionFaceSpec at hr ⊢
  obtain ⟨hf, hc⟩ := hr
  constructor
  · obtain ⟨d, hdFace⟩ := hf
    refine ⟨d, ?_⟩
    rw [← he]
    exact hdFace.trans (reducedBelt_rightSwirlList M B hB)
  · intro d
    apply reducedBelt_rightRestriction_faceClassification M B hB P hd hl d
    rcases hc d with h | h
    · exact Or.inl h
    · exact Or.inr h.2

end GeneralRightRestrictionFaceStep


section GeneralRightRestrictionFaceExistence
variable {E : Type u} [Fintype E] [DecidableEq E]

theorem tutte86_rightRestrictionFaceSpec_exists (n : ℕ) (M : RotationMap E)
    (B : Belt M (n + 1)) (hB : IsAdmissibleBelt M B)
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M) :
    ∃ (P : Set E) (fp : Fintype (RestrictedEdge (fun e => e ∈ P)))
      (dp : DecidableEq (RestrictedEdge (fun e => e ∈ P)))
      (C : @Cutting E _ _ M P fp dp),
      @LeftBeltCuttingSpec E _ _ M (n + 1) B P fp dp C ∧
      (restrictedMap M (fun e => e ∉ P)).DartConnected ∧
      RightBeltRestrictionFaceSpec M B Pᶜ := by
  induction n generalizing M with
  | zero =>
    classical
    let P := unitBeltLeftEdges M B
    let fp : Fintype (RestrictedEdge (fun e => e ∈ P)) := Fintype.ofFinite _
    let dp : DecidableEq (RestrictedEdge (fun e => e ∈ P)) := Classical.decEq _
    refine ⟨P, fp, dp, unitBeltLeftCutting M B,
      unitBelt_leftCuttingSpec M B hm hp, ?_,
      unitBelt_complementRestrictionFaceSpec M B hm hp⟩
    have he := unitBelt_rightEdges_eq_compl M B hm hp
    let : Fintype (RestrictedEdge (fun e => e ∈ unitBeltRightEdges M B)) := Fintype.ofFinite _
    have hc := unitBelt_rightRestriction_connected M B
    rw [he] at hc
    exact hc
  | succ n ih =>
    classical
    have hc := beltReduction_connected M B (by omega) 0 hm
    have hplan := beltReduction_planar M B 0 hp
    obtain ⟨P, fp, dp, C, hs, hr, hf⟩ := ih (reducedMap M B) (reducedBelt M B hB)
      (reducedBelt_admissible M B hB) hc hplan
    let := fp
    let := dp
    let : Fintype (RestrictedEdge (fun e => e ∉ P)) := Fintype.ofFinite _
    exact ⟨P, fp, dp, reducedBelt_reconstructedCutting M B hB P C hs.1,
      reducedBelt_leftCuttingSpec M B hB P C hs,
      reducedBelt_rightRestriction_connected M B P hr,
      reducedBelt_rightRestrictionFaceSpec M B hB P C hs hf⟩

end GeneralRightRestrictionFaceExistence


section GeneralRightRestrictionFaceUniqueness
variable {E : Type u} [Fintype E] [DecidableEq E]

theorem tutte86_rightRestrictionFaceSpec (n : ℕ) (M : RotationMap E)
    (B : Belt M (n + 1)) (hB : IsAdmissibleBelt M B)
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M)
    (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
    [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
    (C : Cutting M P)
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    (restrictedMap M (fun e => e ∉ P)).DartConnected ∧
      RightBeltRestrictionFaceSpec M B Pᶜ := by
  obtain ⟨Q, fq, dq, D, hs, hc, hf⟩ :=
    tutte86_rightRestrictionFaceSpec_exists n M B hB hm hp
  let := fq
  let := dq
  have he := (tutte84_leftCutting_unique M B P Q C D hm houter hs.1).1
  rw [he]
  exact ⟨hc, hf⟩

end GeneralRightRestrictionFaceUniqueness


section GeneralRightRestrictionConclusion
variable {E : Type u} [Fintype E] [DecidableEq E]

theorem tutte86_rightComplement (n : ℕ) (M : RotationMap E)
    (B : Belt M (n + 1)) (hB : IsAdmissibleBelt M B)
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M)
    (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
    [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
    (C : Cutting M P) (hs : LeftBeltCuttingSpec M B P C) :
    (restrictedMap M (fun e => e ∉ P)).DartConnected ∧
    RightBeltRestrictionFaceSpec M B Pᶜ ∧
    M.toNetwork.edgePartBoundary P = Set.range (beltVertex M B) ∧
    M.toNetwork.edgePartBoundary Pᶜ = Set.range (beltVertex M B) ∧
    (∀ d : Dart E, d ∈ beltRightSwirlSupport M B → d.1 ∉ P) ∧
    (∀ d : Dart E, d ∈ beltLeftSwirlSupport M B → d.1 ∈ P) := by
  obtain ⟨hc, hf⟩ := tutte86_rightRestrictionFaceSpec n M B hB hm hp P C hs.1
  exact ⟨hc, hf, leftBelt_attachmentVertices_eq M B P C hs,
    rightBelt_attachmentVertices_eq M B P C hs, hs.2.2.2.2, hs.2.2.2.1⟩

end GeneralRightRestrictionConclusion

section GeneralRightRestriction
variable {E : Type u} [Fintype E] [DecidableEq E]

theorem tutte86_rightRestriction_exists (n : ℕ) (M : RotationMap E)
    (B : Belt M (n + 1)) (hB : IsAdmissibleBelt M B)
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M) :
    ∃ (P : Set E) (fp : Fintype (RestrictedEdge (fun e => e ∈ P)))
      (dp : DecidableEq (RestrictedEdge (fun e => e ∈ P)))
      (C : @Cutting E _ _ M P fp dp),
      @LeftBeltCuttingSpec E _ _ M (n + 1) B P fp dp C ∧
      (restrictedMap M (fun e => e ∉ P)).DartConnected := by
  obtain ⟨P, fp, dp, C, hs, hc, _⟩ :=
    tutte86_rightRestrictionFaceSpec_exists n M B hB hm hp
  exact ⟨P, fp, dp, C, hs, hc⟩
end GeneralRightRestriction
section GeneralRightRestrictionUniqueness
variable {E : Type u} [Fintype E] [DecidableEq E]

theorem tutte86_rightRestriction_connected (n : ℕ) (M : RotationMap E)
    (B : Belt M (n + 1)) (hB : IsAdmissibleBelt M B)
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M)
    (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
    [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
    (C : Cutting M P) (hs : LeftBeltCuttingSpec M B P C) :
    (restrictedMap M (fun e => e ∉ P)).DartConnected := by
  exact (tutte86_rightRestrictionFaceSpec n M B hB hm hp P C hs.1).1
end GeneralRightRestrictionUniqueness

end Theorie.Reseaux
