import Cartes.MapBeltDuality

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section LeftSweepRetention

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem beltLeftSweep_mem_iff_outerSupport
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart E) :
    d ∈ beltLeftSweepSupport M B ↔
      ∃ v : C.map.Vertex, v ∈ cuttingOuterVertices M P C ∧
        d ∈ cuttingVertexSupport M P C v := by
  rw [mem_beltLeftSweepSupport M B d]
  constructor
  · rintro ⟨i, hi⟩
    have hm : beltLeftSupport M B i ∈ cuttingOuterVertexSupports M P C := by
      rw [houter]
      exact ⟨i, rfl⟩
    obtain ⟨v, hv, he⟩ := hm
    exact ⟨v, hv, he.symm ▸ hi⟩
  · rintro ⟨v, hv, hd⟩
    have hm : cuttingVertexSupport M P C v ∈ cuttingOuterVertexSupports M P C :=
      ⟨v, hv, rfl⟩
    rw [houter] at hm
    obtain ⟨i, hi⟩ := hm
    exact ⟨i, hi.symm ▸ hd⟩

theorem beltLeftSweep_retained
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart E) (hd : d ∈ beltLeftSweepSupport M B) : d.1 ∈ P := by
  obtain ⟨v, _, hv⟩ := (beltLeftSweep_mem_iff_outerSupport M B P C houter d).mp hd
  exact cuttingVertexSupport_subset_retained M P C v hv

end LeftSweepRetention


section LeftSweepStability

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem beltLeftSweep_mem_iff_outerVertex
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSweepSupport M B ↔
      C.map.vertexOf d ∈ cuttingOuterVertices M P C := by
  rw [beltLeftSweep_mem_iff_outerSupport M B P C houter]
  constructor
  · rintro ⟨v, hv, e, he, hed⟩
    have hde := restrictedDartInclusion_injective (fun z => z ∈ P) hed
    subst e
    exact he.symm ▸ hv
  · intro hd
    exact ⟨C.map.vertexOf d, hd, d, rfl, rfl⟩

theorem cutting_rotation_preserves_sweep_membership
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    restrictedDartInclusion (fun e => e ∈ P) (C.map.rotation d) ∈
      beltLeftSweepSupport M B ↔
    restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSweepSupport M B := by
  rw [beltLeftSweep_mem_iff_outerVertex M B P C houter,
    beltLeftSweep_mem_iff_outerVertex M B P C houter,
    C.map.vertexOf_rotation]

theorem beltLeftSweep_preserves_support (hB : IsAdmissibleBelt M B)
    (d : Dart E) (hd : d ∈ beltLeftSweepSupport M B) :
    beltLeftSweep M B d ∈ beltLeftSweepSupport M B := by
  exact (beltLeftSweep_sameCycle_iff M B hB hd).mp ⟨1, by simp⟩

theorem beltLeftSweep_preserves_retained (hB : IsAdmissibleBelt M B)
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart E) (hd : d.1 ∈ P) :
    (beltLeftSweep M B d).1 ∈ P := by
  by_cases hs : d ∈ beltLeftSweepSupport M B
  · exact beltLeftSweep_retained M B P C houter _
      (beltLeftSweep_preserves_support M B hB d hs)
  · rw [beltLeftSweep_fixes_outside M B hB hs]
    exact hd

end LeftSweepStability


section RestrictedLeftSweep

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E)

noncomputable def restrictedLeftSweep (M : RotationMap E) {k : ℕ} (B : Belt M k) (_hB : IsAdmissibleBelt M B) (P : Set E) : Equiv.Perm (Dart (RestrictedEdge (fun e => e ∈ P))) :=
  (restrictedDartEquiv (fun e => e ∈ P)).symm.permCongr
    (inducedPerm (beltLeftSweep M B) (fun d : Dart E => d.1 ∈ P))

variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem restrictedLeftSweep_inclusion
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    restrictedDartInclusion (fun e => e ∈ P) (restrictedLeftSweep M B hB P d) =
      beltLeftSweep M B (restrictedDartInclusion (fun e => e ∈ P) d) := by
  have hd := beltLeftSweep_preserves_retained M B P C hB houter
    (restrictedDartInclusion (fun e => e ∈ P) d)
    (restrictedDartInclusion_mem (fun e => e ∈ P) d)
  unfold restrictedLeftSweep
  change (inducedPerm (beltLeftSweep M B) (fun x : Dart E => x.1 ∈ P)
    (restrictedDartEquiv (fun e => e ∈ P) d)).val = _
  exact inducedPerm_eq_apply (beltLeftSweep M B) (fun x : Dart E => x.1 ∈ P)
    (restrictedDartEquiv (fun e => e ∈ P) d) hd

theorem restrictedLeftSweep_fixes_inner
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    restrictedLeftSweep M B hB P d = d := by
  apply restrictedDartInclusion_injective (fun e => e ∈ P)
  rw [restrictedLeftSweep_inclusion M B hB P C houter]
  apply beltLeftSweep_fixes_outside M B hB
  intro hs
  exact hd ((beltLeftSweep_mem_iff_outerVertex M B P C houter d).mp hs)

end RestrictedLeftSweep


section CuttingInteriorRotation

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

noncomputable def cuttingInteriorRotation :
    Equiv.Perm (Dart (RestrictedEdge (fun e => e ∈ P))) :=
  neutralizeOn C.map.rotation (fun d => C.map.vertexOf d ∈ cuttingOuterVertices M P C)
    (fun d => by rw [C.map.vertexOf_rotation])

theorem cuttingInteriorRotation_fixes_outer
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) :
    cuttingInteriorRotation M P C d = d := by
  classical
  simp [cuttingInteriorRotation, neutralizeOn, hd]

theorem cuttingInteriorRotation_eq_inner
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    cuttingInteriorRotation M P C d = C.map.rotation d := by
  classical
  simp [cuttingInteriorRotation, neutralizeOn, hd]

theorem cuttingInteriorRotation_preserves_vertex
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    C.map.vertexOf (cuttingInteriorRotation M P C d) = C.map.vertexOf d := by
  classical
  by_cases hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C
  · rw [cuttingInteriorRotation_fixes_outer M P C d hd]
  · rw [cuttingInteriorRotation_eq_inner M P C d hd, C.map.vertexOf_rotation]

end CuttingInteriorRotation


section LeftBeltContractionConstruction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

noncomputable def leftBeltContraction : RotationMap (RestrictedEdge (fun e => e ∈ P)) where
  rotation := (cuttingInteriorRotation M P C).trans (restrictedLeftSweep M B hB P)

theorem leftBeltContraction_rotation_outer
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) :
    (leftBeltContraction M B hB P C).rotation d =
      restrictedLeftSweep M B hB P d := by
  change restrictedLeftSweep M B hB P (cuttingInteriorRotation M P C d) = _
  rw [cuttingInteriorRotation_fixes_outer M P C d hd]

theorem leftBeltContraction_rotation_inner
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    (leftBeltContraction M B hB P C).rotation d = C.map.rotation d := by
  change restrictedLeftSweep M B hB P (cuttingInteriorRotation M P C d) = _
  rw [cuttingInteriorRotation_eq_inner M P C d hd]
  apply restrictedLeftSweep_fixes_inner M B hB P C houter
  rw [C.map.vertexOf_rotation]
  exact hd

theorem leftBeltContraction_rotation_outer_inclusion
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) :
    restrictedDartInclusion (fun e => e ∈ P) ((leftBeltContraction M B hB P C).rotation d) =
      beltLeftSweep M B (restrictedDartInclusion (fun e => e ∈ P) d) := by
  rw [leftBeltContraction_rotation_outer M B hB P C d hd]
  exact restrictedLeftSweep_inclusion M B hB P C houter d

end LeftBeltContractionConstruction


section LeftContractionOrbitInvariants

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_rotation_preserves_outer
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    C.map.vertexOf ((leftBeltContraction M B hB P C).rotation d) ∈
      cuttingOuterVertices M P C ↔
    C.map.vertexOf d ∈ cuttingOuterVertices M P C := by
  by_cases hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C
  · constructor
    · intro _
      exact hd
    · intro _
      apply (beltLeftSweep_mem_iff_outerVertex M B P C houter _).mp
      rw [leftBeltContraction_rotation_outer_inclusion M B hB P C houter d hd]
      exact beltLeftSweep_preserves_support M B hB _
        ((beltLeftSweep_mem_iff_outerVertex M B P C houter d).mpr hd)
  · rw [leftBeltContraction_rotation_inner M B hB P C houter d hd,
      C.map.vertexOf_rotation]

theorem leftBeltContraction_pow_preserves_outer
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) (n : ℕ) :
    C.map.vertexOf (((leftBeltContraction M B hB P C).rotation ^ n) d) ∈
      cuttingOuterVertices M P C ↔
    C.map.vertexOf d ∈ cuttingOuterVertices M P C := by
  exact stableDomain_pow_iff (leftBeltContraction M B hB P C).rotation
    (fun x => C.map.vertexOf x ∈ cuttingOuterVertices M P C)
    (leftBeltContraction_rotation_preserves_outer M B hB P C houter) d n

theorem leftBeltContraction_inner_pow
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) (n : ℕ) :
    ((leftBeltContraction M B hB P C).rotation ^ n) d =
      (C.map.rotation ^ n) d := by
  exact stableDomain_pow_transport _ _ id
    (fun x => C.map.vertexOf x ∉ cuttingOuterVertices M P C)
    (fun x hx he => hx ((leftBeltContraction_rotation_preserves_outer M B hB P C houter x).mp he))
    (leftBeltContraction_rotation_inner M B hB P C houter) d hd n

end LeftContractionOrbitInvariants


section LeftContractionOuterTrajectories

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_outer_pow_inclusion
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) (n : ℕ) :
    restrictedDartInclusion (fun e => e ∈ P)
      (((leftBeltContraction M B hB P C).rotation ^ n) d) =
    ((beltLeftSweep M B) ^ n) (restrictedDartInclusion (fun e => e ∈ P) d) := by
  exact stableDomain_pow_transport _ _ _
    (fun x => C.map.vertexOf x ∈ cuttingOuterVertices M P C)
    (fun x hx => (leftBeltContraction_rotation_preserves_outer M B hB P C houter x).mpr hx)
    (leftBeltContraction_rotation_outer_inclusion M B hB P C houter) d hd n

end LeftContractionOuterTrajectories


section LeftContractionVertexClassification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_inner_sameCycle_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d e : Dart (RestrictedEdge (fun x => x ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    (leftBeltContraction M B hB P C).rotation.SameCycle d e ↔
      C.map.rotation.SameCycle d e := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, ← leftBeltContraction_inner_pow M B hB P C houter d hd n]
    exact hn
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, leftBeltContraction_inner_pow M B hB P C houter d hd n]
    exact hn

theorem leftBeltContraction_outer_sameCycle_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d e : Dart (RestrictedEdge (fun x => x ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) :
    (leftBeltContraction M B hB P C).rotation.SameCycle d e ↔
      C.map.vertexOf e ∈ cuttingOuterVertices M P C := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    exact (leftBeltContraction_pow_preserves_outer M B hB P C houter d n).mpr hd
  · intro he
    have hs := (beltLeftSweep_mem_iff_outerVertex M B P C houter d).mpr hd
    have ht := (beltLeftSweep_mem_iff_outerVertex M B P C houter e).mpr he
    have hc := (beltLeftSweep_sameCycle_iff M B hB hs).mpr ht
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    apply restrictedDartInclusion_injective (fun x => x ∈ P)
    rw [leftBeltContraction_outer_pow_inclusion M B hB P C houter d hd n]
    exact hn

theorem leftBeltContraction_inner_vertex_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d e : Dart (RestrictedEdge (fun x => x ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    (leftBeltContraction M B hB P C).vertexOf d =
      (leftBeltContraction M B hB P C).vertexOf e ↔
    C.map.vertexOf d = C.map.vertexOf e := by
  rw [(leftBeltContraction M B hB P C).vertexOf_eq_iff d e,
    C.map.vertexOf_eq_iff d e]
  exact leftBeltContraction_inner_sameCycle_iff M B hB P C houter d e hd

theorem leftBeltContraction_outer_vertex_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d e : Dart (RestrictedEdge (fun x => x ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) :
    (leftBeltContraction M B hB P C).vertexOf d =
      (leftBeltContraction M B hB P C).vertexOf e ↔
    C.map.vertexOf e ∈ cuttingOuterVertices M P C := by
  rw [(leftBeltContraction M B hB P C).vertexOf_eq_iff d e]
  exact leftBeltContraction_outer_sameCycle_iff M B hB P C houter d e hd

end LeftContractionVertexClassification


section LeftContractionOuterVertex

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_outerDart_exists
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    ∃ d : Dart (RestrictedEdge (fun e => e ∈ P)),
      C.map.vertexOf d ∈ cuttingOuterVertices M P C := by
  have hn := beltLeftSweepList_nonempty M B
  obtain ⟨a, ha⟩ : ∃ a : Dart E, a ∈ beltLeftSweepList M B := by
    cases hl : beltLeftSweepList M B with
    | nil => exact False.elim (hn hl)
    | cons a l => exact ⟨a, by simp⟩
  have hs : a ∈ beltLeftSweepSupport M B := ha
  have hp := beltLeftSweep_retained M B P C houter a hs
  let d : Dart (RestrictedEdge (fun e => e ∈ P)) := (⟨a.1, hp⟩, a.2)
  refine ⟨d, (beltLeftSweep_mem_iff_outerVertex M B P C houter d).mp ?_⟩
  exact hs

theorem leftBeltContraction_outerVertex_existsUnique
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    ∃! v : (leftBeltContraction M B hB P C).Vertex,
      ∀ d : Dart (RestrictedEdge (fun e => e ∈ P)),
        (leftBeltContraction M B hB P C).vertexOf d = v ↔
          C.map.vertexOf d ∈ cuttingOuterVertices M P C := by
  obtain ⟨a, ha⟩ := leftBeltContraction_outerDart_exists M B P C houter
  refine ⟨(leftBeltContraction M B hB P C).vertexOf a, ?_, ?_⟩
  · intro d
    rw [eq_comm]
    exact leftBeltContraction_outer_vertex_iff M B hB P C houter a d ha
  · intro v hv
    exact ((hv a).mpr ha).symm

theorem leftBeltContraction_outerVertexSupport
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (a : Dart (RestrictedEdge (fun e => e ∈ P)))
    (ha : C.map.vertexOf a ∈ cuttingOuterVertices M P C) :
    Set.image (restrictedDartInclusion (fun e => e ∈ P))
      (vertexSupport (leftBeltContraction M B hB P C)
        ((leftBeltContraction M B hB P C).vertexOf a)) =
      beltLeftSweepSupport M B := by
  ext x
  constructor
  · rintro ⟨d, hd, rfl⟩
    apply (beltLeftSweep_mem_iff_outerVertex M B P C houter d).mpr
    exact (leftBeltContraction_outer_vertex_iff M B hB P C houter a d ha).mp hd.symm
  · intro hx
    have hp := beltLeftSweep_retained M B P C houter x hx
    let d : Dart (RestrictedEdge (fun e => e ∈ P)) := (⟨x.1, hp⟩, x.2)
    have hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C :=
      (beltLeftSweep_mem_iff_outerVertex M B P C houter d).mp hx
    exact ⟨d, ((leftBeltContraction_outer_vertex_iff M B hB P C houter a d ha).mpr hd).symm, rfl⟩

end LeftContractionOuterVertex


section LeftContractionInteriorCycles

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_inner_vertexSupport
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    vertexSupport (leftBeltContraction M B hB P C)
      ((leftBeltContraction M B hB P C).vertexOf d) =
    vertexSupport C.map (C.map.vertexOf d) := by
  ext e
  change ((leftBeltContraction M B hB P C).vertexOf e =
    (leftBeltContraction M B hB P C).vertexOf d) ↔
    C.map.vertexOf e = C.map.vertexOf d
  simpa only [eq_comm] using
    (leftBeltContraction_inner_vertex_iff M B hB P C houter d e hd)

theorem leftBeltContraction_inner_orbitList
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    orbitList (leftBeltContraction M B hB P C).rotation d =
      orbitList C.map.rotation d := by
  apply list_eq_of_nodup_mem_getElem
  · exact orbitList_nodup _ _
  · exact orbitList_nodup _ _
  · intro e
    simp only [mem_orbitList_iff]
    exact leftBeltContraction_inner_sameCycle_iff M B hB P C houter d e hd
  · intro n hn hm
    rw [orbitList_getElem, orbitList_getElem]
    exact leftBeltContraction_inner_pow M B hB P C houter d hd n

theorem leftBeltContraction_inner_mappedOrbitList
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    (orbitList (leftBeltContraction M B hB P C).rotation d).map
      (restrictedDartInclusion (fun e => e ∈ P)) =
    (orbitList C.map.rotation d).map (restrictedDartInclusion (fun e => e ∈ P)) := by
  rw [leftBeltContraction_inner_orbitList M B hB P C houter d hd]

end LeftContractionInteriorCycles


section LeftContractionOuterCycle

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_outer_orbitList_mem_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) (x : Dart E) :
    x ∈ (orbitList (leftBeltContraction M B hB P C).rotation d).map
      (restrictedDartInclusion (fun e => e ∈ P)) ↔
    x ∈ orbitList (beltLeftSweep M B)
      (restrictedDartInclusion (fun e => e ∈ P) d) := by
  exact localOrbitTransport_list_mem_iff _ _ _ d
    (leftBeltContraction_outer_pow_inclusion M B hB P C houter d hd) x

theorem leftBeltContraction_outer_mappedOrbitList
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) :
    (orbitList (leftBeltContraction M B hB P C).rotation d).map
      (restrictedDartInclusion (fun e => e ∈ P)) =
    orbitList (beltLeftSweep M B) (restrictedDartInclusion (fun e => e ∈ P) d) := by
  exact localOrbitTransport_list_eq _ _ _
    (restrictedDartInclusion_injective (fun e => e ∈ P)) d
    (leftBeltContraction_outer_pow_inclusion M B hB P C houter d hd)

end LeftContractionOuterCycle



section LeftContractionSweepList

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_outer_sweepList_rotate
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) :
    ∃ n : ℕ, (orbitList (leftBeltContraction M B hB P C).rotation d).map
      (restrictedDartInclusion (fun e => e ∈ P)) = (beltLeftSweepList M B).rotate n := by
  rw [leftBeltContraction_outer_mappedOrbitList M B hB P C houter d hd]
  have hs := (beltLeftSweep_mem_iff_outerVertex M B P C houter d).mpr hd
  exact formPerm_orbitList_rotate_of_nodup (beltLeftSweepList M B)
    (beltLeftSweepList_nodup M B hB) _ hs

end LeftContractionSweepList


section LeftContractionVertexEquivalence

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

noncomputable def leftContractionVertexLabel
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    Option {v : C.map.Vertex // v ∉ cuttingOuterVertices M P C} :=
  Theorie.RelationalSurgery.collapseLabel (fun v => v ∈ cuttingOuterVertices M P C) (C.map.vertexOf d)

theorem leftContractionVertexLabel_surjective
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    Function.Surjective (leftContractionVertexLabel M P C) := by
  obtain ⟨d, hd⟩ := leftBeltContraction_outerDart_exists M B P C houter
  exact Function.Surjective.comp
    (Theorie.RelationalSurgery.collapseLabel_surjective
      (fun v => v ∈ cuttingOuterVertices M P C) ⟨C.map.vertexOf d, hd⟩)
    C.map.vertexOf_surjective

theorem leftContractionVertexLabel_eq_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d e : Dart (RestrictedEdge (fun x => x ∈ P))) :
    leftContractionVertexLabel M P C d = leftContractionVertexLabel M P C e ↔
      (leftBeltContraction M B hB P C).vertexOf d =
        (leftBeltContraction M B hB P C).vertexOf e := by
  classical
  unfold leftContractionVertexLabel
  rw [Theorie.RelationalSurgery.collapseLabel_eq_iff]
  by_cases hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C
  · rw [leftBeltContraction_outer_vertex_iff M B hB P C houter d e hd]
    constructor
    · rintro (he | he)
      · exact he ▸ hd
      · exact he.2
    · intro he
      exact Or.inr ⟨hd, he⟩
  · rw [leftBeltContraction_inner_vertex_iff M B hB P C houter d e hd]
    simp [hd]

theorem leftContractionVertexLabel_labels
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    PermutationOrbits.Labels (leftBeltContraction M B hB P C).rotation
      (leftContractionVertexLabel M P C) := by
  refine ⟨leftContractionVertexLabel_surjective M B P C houter, ?_⟩
  intro d e
  exact (leftContractionVertexLabel_eq_iff M B hB P C houter d e).trans
    ((leftBeltContraction M B hB P C).vertexOf_eq_iff d e)

noncomputable def leftBeltContraction_vertexEquiv
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    (leftBeltContraction M B hB P C).Vertex ≃
      Option {v : C.map.Vertex // v ∉ cuttingOuterVertices M P C} :=
  PermutationOrbits.labelEquiv _ _
    (leftContractionVertexLabel_labels M B hB P C houter)

end LeftContractionVertexEquivalence


section LeftContractionVertexCardinality

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_vertex_card_inner
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    Nat.card (leftBeltContraction M B hB P C).Vertex =
      Nat.card {v : C.map.Vertex // v ∉ cuttingOuterVertices M P C} + 1 := by
  classical
  let : Finite C.map.Vertex := C.map.finite_vertex
  let : Fintype C.map.Vertex := Fintype.ofFinite _
  have he := Nat.card_congr (leftBeltContraction_vertexEquiv M B hB P C houter)
  rw [he, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

theorem leftBeltContraction_vertex_card
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    Nat.card (leftBeltContraction M B hB P C).Vertex +
      Nat.card {v : C.map.Vertex // v ∈ cuttingOuterVertices M P C} =
      Nat.card C.map.Vertex + 1 := by
  classical
  let : Finite C.map.Vertex := C.map.finite_vertex
  let : Fintype C.map.Vertex := Fintype.ofFinite _
  have hc := Fintype.card_subtype_compl (fun v : C.map.Vertex => v ∈ cuttingOuterVertices M P C)
  have hle := Fintype.card_subtype_le (fun v : C.map.Vertex => v ∈ cuttingOuterVertices M P C)
  change Fintype.card {v : C.map.Vertex // v ∉ cuttingOuterVertices M P C} =
    Fintype.card C.map.Vertex - Fintype.card {v : C.map.Vertex // v ∈ cuttingOuterVertices M P C} at hc
  rw [leftBeltContraction_vertex_card_inner M B hB P C houter]
  simp only [Nat.card_eq_fintype_card]
  omega

end LeftContractionVertexCardinality


section LeftContractionFacePermutation

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_facePerm_inner
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf (Dart.reverse d) ∉ cuttingOuterVertices M P C) :
    (leftBeltContraction M B hB P C).facePerm d = C.map.facePerm d := by
  change (leftBeltContraction M B hB P C).rotation (Dart.reverse d) =
    C.map.rotation (Dart.reverse d)
  exact leftBeltContraction_rotation_inner M B hB P C houter (Dart.reverse d) hd

theorem leftBeltContraction_facePerm_outer_inclusion
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf (Dart.reverse d) ∈ cuttingOuterVertices M P C) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
    beltLeftSweep M B (Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d)) := by
  change restrictedDartInclusion (fun e => e ∈ P)
    ((leftBeltContraction M B hB P C).rotation (Dart.reverse d)) = _
  rw [leftBeltContraction_rotation_outer_inclusion M B hB P C houter (Dart.reverse d) hd]
  rfl

theorem leftBeltContraction_facePerm_of_reverse_not_mem_sweep
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ∉
      beltLeftSweepSupport M B) :
    (leftBeltContraction M B hB P C).facePerm d = C.map.facePerm d := by
  apply leftBeltContraction_facePerm_inner M B hB P C houter d
  intro hv
  apply hd
  exact (beltLeftSweep_mem_iff_outerVertex M B P C houter (Dart.reverse d)).mpr hv

theorem leftBeltContraction_facePerm_of_reverse_mem_sweep
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ∈
      beltLeftSweepSupport M B) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
    beltLeftSweep M B (Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d)) := by
  apply leftBeltContraction_facePerm_outer_inclusion M B hB P C houter d
  exact (beltLeftSweep_mem_iff_outerVertex M B P C houter (Dart.reverse d)).mp hd

end LeftContractionFacePermutation




















section LeftContractionFaceSweepAction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_facePerm_sweep_off_endpoints
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ∈
      beltLeftSweepSupport M B)
    (hne : ∀ i : Fin k,
      Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.beta i) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
      M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
  rw [leftBeltContraction_facePerm_of_reverse_mem_sweep M B hB P C houter d hd]
  rw [beltLeftSweep_agrees_rotation_off_endpoints M B hB _ hd hne]
  rfl

theorem leftBeltContraction_facePerm_sweep_endpoint
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) (i : Fin k)
    (hd : Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ∈
      beltLeftSweepSupport M B)
    (he : Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) = B.beta i) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
      M.rotation (B.alpha i) := by
  rw [leftBeltContraction_facePerm_of_reverse_mem_sweep M B hB P C houter d hd]
  rw [he]
  exact beltLeftSweep_endpoint M B hB i

end LeftContractionFaceSweepAction


section CuttingInteriorAmbientAction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

end CuttingInteriorAmbientAction

section LeftContractionInteriorFaceAction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_facePerm_ambient_of_reverse_not_mem_sweep
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ∉
      beltLeftSweepSupport M B) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
      M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
  have hi : C.map.vertexOf (Dart.reverse d) ∉ cuttingOuterVertices M P C := by
    intro hv
    apply hd
    exact (beltLeftSweep_mem_iff_outerVertex M B P C houter (Dart.reverse d)).mpr hv
  rw [leftBeltContraction_facePerm_of_reverse_not_mem_sweep M B hB P C houter d hd]
  exact cutting_inner_rotation_inclusion M P C (Dart.reverse d) hi

end LeftContractionInteriorFaceAction


section LeftContractionGlobalFaceAction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem beltLeftSweep_beta_mem (i : Fin k) :
    B.beta i ∈ beltLeftSweepSupport M B := by
  apply (mem_beltLeftSweepSupport M B (B.beta i)).mpr
  exact ⟨i, properSector_end_mem M (B.alpha (beltNext i)) (B.beta i)
    (belt_sector_sameCycle M B i) (belt_alpha_next_ne_beta M B i)⟩

theorem leftBeltContraction_facePerm_endpoint
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) (i : Fin k)
    (he : Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) = B.beta i) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
      M.rotation (B.alpha i) := by
  apply leftBeltContraction_facePerm_sweep_endpoint M B hB P C houter d i
  · rw [he]
    exact beltLeftSweep_beta_mem M B i
  · exact he

theorem leftBeltContraction_facePerm_off_endpoints
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hne : ∀ i : Fin k,
      Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.beta i) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
      M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
  by_cases hd : Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ∈
      beltLeftSweepSupport M B
  · exact leftBeltContraction_facePerm_sweep_off_endpoints M B hB P C houter d hd hne
  · exact leftBeltContraction_facePerm_ambient_of_reverse_not_mem_sweep M B hB P C houter d hd

theorem leftBeltContraction_facePerm_global_action
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    (∃ i : Fin k,
      Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) = B.beta i ∧
      restrictedDartInclusion (fun e => e ∈ P)
        ((leftBeltContraction M B hB P C).facePerm d) = M.rotation (B.alpha i)) ∨
    ((∀ i : Fin k,
      Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.beta i) ∧
      restrictedDartInclusion (fun e => e ∈ P)
        ((leftBeltContraction M B hB P C).facePerm d) =
        M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d)) := by
  classical
  by_cases he : ∃ i : Fin k,
      Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) = B.beta i
  · obtain ⟨i, hi⟩ := he
    exact Or.inl ⟨i, hi, leftBeltContraction_facePerm_endpoint M B hB P C houter d i hi⟩
  · have hn : ∀ i : Fin k,
        Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.beta i := by
      intro i hi
      exact he ⟨i, hi⟩
    exact Or.inr ⟨hn, leftBeltContraction_facePerm_off_endpoints M B hB P C houter d hn⟩

end LeftContractionGlobalFaceAction


section LeftFacialSegmentEndpoints

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltLeftSegment_length_pos (i : Fin k) :
    0 < (beltLeftSegment M B i).length := by
  exact List.length_pos_iff_ne_nil.mpr (beltLeftSegment_nonempty M B i)

theorem beltLeftSegment_first (i : Fin k) (hn : 0 < (beltLeftSegment M B i).length) :
    (beltLeftSegment M B i)[0] = M.rotation (B.alpha i) := by
  have he := properSector_first M.dual (dualAngleEquiv M (B.alpha i))
    (dualAngleEquiv M (B.beta i)) (belt_dual_angles_sameCycle M B i)
    (belt_dual_angles_ne M B i) hn
  exact he.trans (M.facePerm_reverse (B.alpha i))

theorem beltLeftSegment_last (i : Fin k) (n : ℕ)
    (hn : n + 1 = (beltLeftSegment M B i).length) :
    (beltLeftSegment M B i)[n]'(by omega) = Dart.reverse (B.beta i) := by
  exact properSector_last M.dual (dualAngleEquiv M (B.alpha i))
    (dualAngleEquiv M (B.beta i)) (belt_dual_angles_sameCycle M B i)
    (belt_dual_angles_ne M B i) n hn

theorem beltLeftSegment_closure_endpoint (i : Fin k) :
    (beltLeftSegment M B i).formPerm (Dart.reverse (B.beta i)) =
      M.rotation (B.alpha i) := by
  have hp := beltLeftSegment_length_pos M B i
  let n := (beltLeftSegment M B i).length - 1
  have hn : n + 1 = (beltLeftSegment M B i).length := by
    dsimp [n]
    omega
  have hs := formPerm_terminal_to_initial (beltLeftSegment M B i)
    (beltLeftSegment_nodup M B i) n hn
  exact beltLeftSegment_last M B i n hn ▸ beltLeftSegment_first M B i hp ▸ hs

end LeftFacialSegmentEndpoints

section LeftFacialSegmentRetention

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltSegment_retained
    (hs : LeftBeltCuttingSpec M B P C) (i : Fin k) (d : Dart E)
    (hd : d ∈ beltLeftSegmentSupport M B i) : d.1 ∈ P := by
  exact hs.2.2.2.1 d ((mem_beltLeftSwirlSupport M B d).mpr ⟨i, hd⟩)

end LeftFacialSegmentRetention


section LeftFacialSegmentInternalAction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltLeftSegment_internal_facePerm (i : Fin k) (n : ℕ)
    (hn : n + 1 < (beltLeftSegment M B i).length) :
    M.facePerm ((beltLeftSegment M B i)[n]) = (beltLeftSegment M B i)[n + 1] := by
  exact tutteSector_getElem_succ M.dual (dualAngleEquiv M (B.alpha i))
    (dualAngleEquiv M (B.beta i)) (belt_dual_angles_sameCycle M B i) n hn

theorem beltLeftSegment_closure_internal (i : Fin k) (n : ℕ)
    (hn : n + 1 < (beltLeftSegment M B i).length) :
    (beltLeftSegment M B i).formPerm ((beltLeftSegment M B i)[n]) =
      M.facePerm ((beltLeftSegment M B i)[n]) := by
  rw [List.formPerm_apply_lt_getElem _ (beltLeftSegment_nodup M B i) n hn]
  exact (beltLeftSegment_internal_facePerm M B i n hn).symm

theorem beltLeftSegment_reverse_beta_mem (i : Fin k) :
    Dart.reverse (B.beta i) ∈ beltLeftSegmentSupport M B i := by
  exact properSector_end_mem M.dual (dualAngleEquiv M (B.alpha i))
    (dualAngleEquiv M (B.beta i)) (belt_dual_angles_sameCycle M B i)
    (belt_dual_angles_ne M B i)

theorem beltLeftSegment_reverse_beta_index (i j : Fin k)
    (hd : Dart.reverse (B.beta j) ∈ beltLeftSegmentSupport M B i) : i = j := by
  have hi := beltLeftSegment_subset_face M B i hd
  have hj := beltLeftSegment_subset_face M B j (beltLeftSegment_reverse_beta_mem M B j)
  exact B.face_injective (hi.symm.trans hj)

end LeftFacialSegmentInternalAction


section LeftFacialSegmentContractedAction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem beltLeftSegment_closure_off_endpoint (i : Fin k) (x : Dart E)
    (hx : x ∈ beltLeftSegmentSupport M B i)
    (hne : x ≠ Dart.reverse (B.beta i)) :
    (beltLeftSegment M B i).formPerm x = M.facePerm x := by
  change x ∈ beltLeftSegment M B i at hx
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.mp hx
  have hi : n + 1 < (beltLeftSegment M B i).length := by
    by_contra h
    have hl : n + 1 = (beltLeftSegment M B i).length := by omega
    exact hne (he.symm.trans (beltLeftSegment_last M B i n hl))
  exact he ▸ beltLeftSegment_closure_internal M B i n hi

theorem leftBeltContraction_facePerm_on_segment
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (i : Fin k) (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
      (beltLeftSegment M B i).formPerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
  classical
  rcases leftBeltContraction_facePerm_global_action M B hB P C houter d with
    ⟨j, hj, ha⟩ | ⟨hn, ha⟩
  · have he : restrictedDartInclusion (fun e => e ∈ P) d = Dart.reverse (B.beta j) := by
      have hh := congrArg Dart.reverse hj
      simpa using hh
    have hm : Dart.reverse (B.beta j) ∈ beltLeftSegmentSupport M B i := he ▸ hd
    have hij := beltLeftSegment_reverse_beta_index M B i j hm
    subst j
    rw [ha, he, beltLeftSegment_closure_endpoint M B i]
  · have hne : restrictedDartInclusion (fun e => e ∈ P) d ≠ Dart.reverse (B.beta i) := by
      intro he
      apply hn i
      change restrictedDartInclusion (fun e => e ∈ P) d = Dart.reverse (angleBefore M (B.beta i)) at he
      change Dart.reverse (restrictedDartInclusion (fun e => e ∈ P) d) = angleBefore M (B.beta i)
      have hh := congrArg (Dart.reverse : Dart E → Dart E) he
      simpa using hh
    exact ha.trans (beltLeftSegment_closure_off_endpoint M B i _ hd hne).symm

end LeftFacialSegmentContractedAction


section LeftFacialSegmentPowerAction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem beltLeftSegment_closure_preserves (i : Fin k) (x : Dart E)
    (hx : x ∈ beltLeftSegmentSupport M B i) :
    (beltLeftSegment M B i).formPerm x ∈ beltLeftSegmentSupport M B i := by
  change x ∈ beltLeftSegment M B i at hx
  change (beltLeftSegment M B i).formPerm x ∈ beltLeftSegment M B i
  obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.mp hx
  rw [← he, List.formPerm_apply_getElem _ (beltLeftSegment_nodup M B i) n hn]
  exact List.getElem_mem _

theorem leftBeltContraction_facePerm_preserves_segment
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (i : Fin k) (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) ∈ beltLeftSegmentSupport M B i := by
  rw [leftBeltContraction_facePerm_on_segment M B hB P C houter i d hd]
  exact beltLeftSegment_closure_preserves M B i _ hd

theorem leftBeltContraction_facePerm_pow_preserves_segment
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (i : Fin k) (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i)
    (n : ℕ) :
    restrictedDartInclusion (fun e => e ∈ P)
      (((leftBeltContraction M B hB P C).facePerm ^ n) d) ∈ beltLeftSegmentSupport M B i := by
  exact stableDomain_pow_mem _
    (fun x => restrictedDartInclusion (fun e => e ∈ P) x ∈ beltLeftSegmentSupport M B i)
    (leftBeltContraction_facePerm_preserves_segment M B hB P C houter i) d hd n

theorem leftBeltContraction_facePerm_pow_on_segment
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (i : Fin k) (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i)
    (n : ℕ) :
    restrictedDartInclusion (fun e => e ∈ P)
      (((leftBeltContraction M B hB P C).facePerm ^ n) d) =
      ((beltLeftSegment M B i).formPerm ^ n) (restrictedDartInclusion (fun e => e ∈ P) d) := by
  exact stableDomain_pow_transport _ _ _
    (fun x => restrictedDartInclusion (fun e => e ∈ P) x ∈ beltLeftSegmentSupport M B i)
    (leftBeltContraction_facePerm_preserves_segment M B hB P C houter i)
    (leftBeltContraction_facePerm_on_segment M B hB P C houter i) d hd n

end LeftFacialSegmentPowerAction


section LeftFacialSegmentCycleIdentification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_segment_sameCycle_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (i : Fin k) (d e : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i) :
    (leftBeltContraction M B hB P C).facePerm.SameCycle d e ↔
      restrictedDartInclusion (fun e => e ∈ P) e ∈ beltLeftSegmentSupport M B i := by
  constructor
  · intro hc
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    have hm := leftBeltContraction_facePerm_pow_preserves_segment M B hB P C houter i d hd n
    rw [hn] at hm
    exact hm
  · intro he
    have hc := (formPerm_sameCycle_iff_mem_of_nodup (beltLeftSegment M B i)
      (beltLeftSegment_nodup M B i) hd).mpr he
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    apply restrictedDartInclusion_injective (fun e => e ∈ P)
    rw [leftBeltContraction_facePerm_pow_on_segment M B hB P C houter i d hd n, hn]

theorem leftBeltContraction_segment_face_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (i : Fin k) (d e : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i) :
    (leftBeltContraction M B hB P C).faceOf d =
      (leftBeltContraction M B hB P C).faceOf e ↔
      restrictedDartInclusion (fun e => e ∈ P) e ∈ beltLeftSegmentSupport M B i := by
  exact ((leftBeltContraction M B hB P C).faceOf_eq_iff d e).trans
    (leftBeltContraction_segment_sameCycle_iff M B hB P C houter i d e hd)

theorem leftBeltContraction_distinct_segment_faces
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (i j : Fin k) (hij : i ≠ j)
    (d e : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i)
    (he : restrictedDartInclusion (fun e => e ∈ P) e ∈ beltLeftSegmentSupport M B j) :
    (leftBeltContraction M B hB P C).faceOf d ≠
      (leftBeltContraction M B hB P C).faceOf e := by
  intro hf
  have hm := (leftBeltContraction_segment_face_iff M B hB P C houter i d e hd).mp hf
  exact Set.disjoint_left.mp (beltLeftSegments_pairwise_disjoint M B hij) hm he

end LeftFacialSegmentCycleIdentification


section LeftFacialSegmentOrbitIdentification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_segment_orbit_mem_iff
    (hs : LeftBeltCuttingSpec M B P C)
    (i : Fin k) (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i)
    (x : Dart E) :
    x ∈ (orbitList (leftBeltContraction M B hB P C).facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ P)) ↔ x ∈ beltLeftSegmentSupport M B i := by
  constructor
  · intro hx
    obtain ⟨e, he, hxe⟩ := List.mem_map.mp hx
    have hc := (mem_orbitList_iff _ _ _).mp he
    have hm := (leftBeltContraction_segment_sameCycle_iff M B hB P C hs.1 i d e hd).mp hc
    exact hxe ▸ hm
  · intro hx
    have hc := (formPerm_sameCycle_iff_mem_of_nodup (beltLeftSegment M B i)
      (beltLeftSegment_nodup M B i) hd).mpr hx
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    refine List.mem_map.mpr ⟨((leftBeltContraction M B hB P C).facePerm ^ n) d, ?_, ?_⟩
    · apply (mem_orbitList_iff _ _ _).mpr
      exact ⟨(n : ℤ), by rw [zpow_natCast]⟩
    · exact (leftBeltContraction_facePerm_pow_on_segment M B hB P C hs.1 i d hd n).trans hn

theorem leftBeltContraction_segment_mappedOrbitList
    (hs : LeftBeltCuttingSpec M B P C)
    (i : Fin k) (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i) :
    (orbitList (leftBeltContraction M B hB P C).facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ P)) =
      orbitList (beltLeftSegment M B i).formPerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
  exact localOrbitTransport_list_eq _ _ _
    (restrictedDartInclusion_injective (fun e => e ∈ P)) d
    (leftBeltContraction_facePerm_pow_on_segment M B hB P C hs.1 i d hd)

theorem leftBeltContraction_segment_orbitList_rotate
    (hs : LeftBeltCuttingSpec M B P C)
    (i : Fin k) (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i) :
    ∃ n : ℕ, (orbitList (leftBeltContraction M B hB P C).facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ P)) = (beltLeftSegment M B i).rotate n := by
  rw [leftBeltContraction_segment_mappedOrbitList M B hB P C hs i d hd]
  exact formPerm_orbitList_rotate_of_nodup (beltLeftSegment M B i)
    (beltLeftSegment_nodup M B i) _ hd

end LeftFacialSegmentOrbitIdentification


section LeftContractionInteriorFacePreservation

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_facePerm_off_beltFaces
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
      M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
  apply leftBeltContraction_facePerm_off_endpoints M B hB P C houter d
  intro i hi
  apply hd i
  have he : restrictedDartInclusion (fun e => e ∈ P) d = Dart.reverse (B.beta i) := by
    have hh := congrArg Dart.reverse hi
    simpa using hh
  have hm : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i :=
    he.symm ▸ beltLeftSegment_reverse_beta_mem M B i
  exact beltLeftSegment_subset_face M B i hm

theorem leftBeltContraction_facePerm_preserves_ambient_interiorFace
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i) :
    M.faceOf (restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d)) =
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) := by
  rw [leftBeltContraction_facePerm_off_beltFaces M B hB P C houter d hd]
  exact M.faceOf_facePerm _

theorem leftBeltContraction_facePerm_pow_preserves_ambient_interiorFace
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i)
    (n : ℕ) :
    M.faceOf (restrictedDartInclusion (fun e => e ∈ P)
      (((leftBeltContraction M B hB P C).facePerm ^ n) d)) =
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) := by
  apply stableDomain_pow_mem (leftBeltContraction M B hB P C).facePerm
    (fun x => M.faceOf (restrictedDartInclusion (fun e => e ∈ P) x) =
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d))
  · intro x hx
    exact (leftBeltContraction_facePerm_preserves_ambient_interiorFace M B hB P C houter x
      (fun i => by rw [hx]; exact hd i)).trans hx
  · rfl

theorem leftBeltContraction_facePerm_pow_off_beltFaces
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i)
    (n : ℕ) :
    restrictedDartInclusion (fun e => e ∈ P)
      (((leftBeltContraction M B hB P C).facePerm ^ n) d) =
      (M.facePerm ^ n) (restrictedDartInclusion (fun e => e ∈ P) d) := by
  exact stableDomain_pow_transport (leftBeltContraction M B hB P C).facePerm M.facePerm
    (restrictedDartInclusion (fun e => e ∈ P))
    (fun x => ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) x) ≠ B.face i)
    (fun x hx i => by
      rw [leftBeltContraction_facePerm_preserves_ambient_interiorFace M B hB P C houter x hx]
      exact hx i)
    (leftBeltContraction_facePerm_off_beltFaces M B hB P C houter) d hd n

end LeftContractionInteriorFacePreservation


section LeftContractionInteriorFaceOrbits

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_interiorFace_sameCycle_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d e : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i) :
    (leftBeltContraction M B hB P C).facePerm.SameCycle d e ↔
      M.facePerm.SameCycle (restrictedDartInclusion (fun e => e ∈ P) d)
        (restrictedDartInclusion (fun e => e ∈ P) e) := by
  exact localOrbitTransport_sameCycle_iff _ _ _
    (restrictedDartInclusion_injective (fun e => e ∈ P)) d e
    (leftBeltContraction_facePerm_pow_off_beltFaces M B hB P C houter d hd)

theorem leftBeltContraction_interiorFace_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d e : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i) :
    (leftBeltContraction M B hB P C).faceOf d =
      (leftBeltContraction M B hB P C).faceOf e ↔
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) =
        M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e) := by
  exact ((leftBeltContraction M B hB P C).faceOf_eq_iff d e).trans
    ((leftBeltContraction_interiorFace_sameCycle_iff M B hB P C houter d e hd).trans
      (M.faceOf_eq_iff _ _).symm)

theorem leftBeltContraction_interiorFace_orbit_mem_iff
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i)
    (x : Dart E) :
    x ∈ (orbitList (leftBeltContraction M B hB P C).facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ P)) ↔
      x ∈ orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
  exact localOrbitTransport_list_mem_iff _ _ _ d
    (leftBeltContraction_facePerm_pow_off_beltFaces M B hB P C houter d hd) x

theorem leftBeltContraction_interiorFace_mappedOrbitList
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i) :
    (orbitList (leftBeltContraction M B hB P C).facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ P)) =
      orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
  exact localOrbitTransport_list_eq _ _ _
    (restrictedDartInclusion_injective (fun e => e ∈ P)) d
    (leftBeltContraction_facePerm_pow_off_beltFaces M B hB P C houter d hd)

end LeftContractionInteriorFaceOrbits


section LeftContractionFaceClassification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltSegment_mem_iff_retained_face
    (hs : LeftBeltCuttingSpec M B P C)
    (i : Fin k) (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i ↔
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) = B.face i := by
  constructor
  · intro hd
    exact beltLeftSegment_subset_face M B i hd
  · intro hf
    have hm : restrictedDartInclusion (fun e => e ∈ P) d ∈
        beltLeftSegmentSupport M B i ∪ beltRightSegmentSupport M B i := by
      rw [belt_oppositeSegments_union M B i]
      exact hf
    rcases hm with hl | hr
    · exact hl
    · exfalso
      have hw := (mem_beltRightSwirlSupport M B _).mpr ⟨i, hr⟩
      exact hs.2.2.2.2 _ hw (restrictedDartInclusion_mem (fun e => e ∈ P) d)

theorem leftBeltContraction_dart_face_classification
    (hs : LeftBeltCuttingSpec M B P C)
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    (∃ i : Fin k, restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSegmentSupport M B i) ∨
      (∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i) := by
  classical
  by_cases h : ∃ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) = B.face i
  · obtain ⟨i, hi⟩ := h
    exact Or.inl ⟨i, (leftBeltSegment_mem_iff_retained_face M B P C hs i d).mpr hi⟩
  · exact Or.inr (fun i hi => h ⟨i, hi⟩)

def leftContractionSegmentDart
    (hs : LeftBeltCuttingSpec M B P C) (i : Fin k) :
    Dart (RestrictedEdge (fun e => e ∈ P)) :=
  let a := Dart.reverse (B.beta i)
  (⟨a.1, leftBeltSegment_retained M B P C hs i a (beltLeftSegment_reverse_beta_mem M B i)⟩, a.2)

theorem leftContractionSegmentDart_mem
    (hs : LeftBeltCuttingSpec M B P C) (i : Fin k) :
    restrictedDartInclusion (fun e => e ∈ P) (leftContractionSegmentDart M B P C hs i) ∈
      beltLeftSegmentSupport M B i := by
  exact beltLeftSegment_reverse_beta_mem M B i

noncomputable def leftContractionSegmentFace
    (hs : LeftBeltCuttingSpec M B P C) (i : Fin k) :
    (leftBeltContraction M B hB P C).Face :=
  (leftBeltContraction M B hB P C).faceOf (leftContractionSegmentDart M B P C hs i)

theorem leftContractionSegmentFace_injective
    (hs : LeftBeltCuttingSpec M B P C) :
    Function.Injective (leftContractionSegmentFace M B hB P C hs) := by
  intro i j hij
  by_contra hne
  exact leftBeltContraction_distinct_segment_faces M B hB P C hs.1 i j hne
    (leftContractionSegmentDart M B P C hs i) (leftContractionSegmentDart M B P C hs j)
    (leftContractionSegmentDart_mem M B P C hs i)
    (leftContractionSegmentDart_mem M B P C hs j) hij

theorem leftContractionSegmentFace_eq_iff
    (hs : LeftBeltCuttingSpec M B P C) (i : Fin k)
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    leftContractionSegmentFace M B hB P C hs i = (leftBeltContraction M B hB P C).faceOf d ↔
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) = B.face i := by
  exact (leftBeltContraction_segment_face_iff M B hB P C hs.1 i
    (leftContractionSegmentDart M B P C hs i) d
    (leftContractionSegmentDart_mem M B P C hs i)).trans
    (leftBeltSegment_mem_iff_retained_face M B P C hs i d)

end LeftContractionFaceClassification


section LeftContractionAmbientFaceEquivalence

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_face_eq_iff_ambient
    (hs : LeftBeltCuttingSpec M B P C)
    (d e : Dart (RestrictedEdge (fun e => e ∈ P))) :
    (leftBeltContraction M B hB P C).faceOf d =
      (leftBeltContraction M B hB P C).faceOf e ↔
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) =
        M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e) := by
  rcases leftBeltContraction_dart_face_classification M B P C hs d with ⟨i, hi⟩ | hi
  · have hf : M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) = B.face i := beltLeftSegment_subset_face M B i hi
    rw [hf]
    exact (leftBeltContraction_segment_face_iff M B hB P C hs.1 i d e hi).trans
      ((leftBeltSegment_mem_iff_retained_face M B P C hs i e).trans eq_comm)
  · exact leftBeltContraction_interiorFace_iff M B hB P C hs.1 d e hi

def leftContractionAmbientFaceLabel
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    Set.range (fun e : Dart (RestrictedEdge (fun e => e ∈ P)) =>
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e)) :=
  Set.rangeFactorization (fun e : Dart (RestrictedEdge (fun e => e ∈ P)) => M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e)) d

omit [Fintype E] [DecidableEq E] [Fintype (RestrictedEdge (fun e => e ∈ P))] [DecidableEq (RestrictedEdge (fun e => e ∈ P))] in
theorem leftContractionAmbientFaceLabel_surjective :
    Function.Surjective (leftContractionAmbientFaceLabel M P) := by
  exact Set.rangeFactorization_surjective

theorem leftContractionAmbientFaceLabel_labels
    (hs : LeftBeltCuttingSpec M B P C) :
    PermutationOrbits.Labels (leftBeltContraction M B hB P C).facePerm
      (leftContractionAmbientFaceLabel M P) := by
  refine ⟨leftContractionAmbientFaceLabel_surjective M P, ?_⟩
  intro d e
  rw [Subtype.ext_iff]
  exact (leftBeltContraction_face_eq_iff_ambient M B hB P C hs d e).symm.trans
    ((leftBeltContraction M B hB P C).faceOf_eq_iff d e)

noncomputable def leftBeltContraction_ambientFaceEquiv
    (hs : LeftBeltCuttingSpec M B P C) :
    (leftBeltContraction M B hB P C).Face ≃
      Set.range (fun e : Dart (RestrictedEdge (fun e => e ∈ P)) =>
        M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e)) :=
  PermutationOrbits.labelEquiv _ _
    (leftContractionAmbientFaceLabel_labels M B hB P C hs)

theorem leftBeltContraction_ambientFace_card
    (hs : LeftBeltCuttingSpec M B P C) :
    Nat.card (leftBeltContraction M B hB P C).Face =
      Nat.card (Set.range (fun e : Dart (RestrictedEdge (fun e => e ∈ P)) =>
        M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e))) :=
  Nat.card_congr (leftBeltContraction_ambientFaceEquiv M B hB P C hs)

end LeftContractionAmbientFaceEquivalence


section LeftCuttingFacialClassification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftCutting_face_orbit_on_swirl
    (hs : LeftBeltCuttingSpec M B P C)
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlSupport M B) :
    ∃ j : ℕ, (orbitList C.map.facePerm d).map
      (restrictedDartInclusion (fun e => e ∈ P)) = (beltLeftSwirlList M B).rotate j := by
  rcases hs.2.2.1 d with h | ⟨hn, _⟩
  · exact h
  · obtain ⟨i, hi⟩ := (mem_beltLeftSwirlSupport M B _).mp hd
    exact False.elim (hn i (beltLeftSegment_subset_face M B i hi))

theorem leftCutting_face_orbit_off_swirl
    (hs : LeftBeltCuttingSpec M B P C)
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∉ beltLeftSwirlSupport M B) :
    (orbitList C.map.facePerm d).map (restrictedDartInclusion (fun e => e ∈ P)) =
      orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
  rcases hs.2.2.1 d with ⟨j, hj⟩ | ⟨_, he⟩
  · exfalso
    apply hd
    have hm : restrictedDartInclusion (fun e => e ∈ P) d ∈
        (orbitList C.map.facePerm d).map (restrictedDartInclusion (fun e => e ∈ P)) := by
      exact List.mem_map.mpr ⟨d, (mem_orbitList_iff _ _ _).mpr (Equiv.Perm.SameCycle.refl _ _), rfl⟩
    rw [hj] at hm
    change restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlList M B
    simpa only [List.mem_rotate] using hm
  · exact he

theorem leftCutting_face_eq_iff_on_swirl
    (hs : LeftBeltCuttingSpec M B P C)
    (d e : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlSupport M B) :
    C.map.faceOf d = C.map.faceOf e ↔
      restrictedDartInclusion (fun e => e ∈ P) e ∈ beltLeftSwirlSupport M B := by
  obtain ⟨j, hj⟩ := leftCutting_face_orbit_on_swirl M B P C hs d hd
  rw [C.map.faceOf_eq_iff, ← mem_orbitList_iff]
  have hm : restrictedDartInclusion (fun e => e ∈ P) e ∈
      (orbitList C.map.facePerm d).map (restrictedDartInclusion (fun e => e ∈ P)) ↔
      e ∈ orbitList C.map.facePerm d := by
    constructor
    · intro he
      obtain ⟨a, ha, hae⟩ := List.mem_map.mp he
      have h := restrictedDartInclusion_injective (fun e => e ∈ P) hae
      exact h ▸ ha
    · intro he
      exact List.mem_map.mpr ⟨e, he, rfl⟩
  rw [← hm, hj]
  change restrictedDartInclusion (fun e => e ∈ P) e ∈ (beltLeftSwirlList M B).rotate j ↔
    restrictedDartInclusion (fun e => e ∈ P) e ∈ beltLeftSwirlList M B
  simp only [List.mem_rotate]

theorem leftCutting_face_eq_iff_off_swirl
    (hs : LeftBeltCuttingSpec M B P C)
    (d e : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : restrictedDartInclusion (fun e => e ∈ P) d ∉ beltLeftSwirlSupport M B) :
    C.map.faceOf d = C.map.faceOf e ↔
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) =
        M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e) := by
  have hl := leftCutting_face_orbit_off_swirl M B P C hs d hd
  rw [C.map.faceOf_eq_iff, M.faceOf_eq_iff, ← mem_orbitList_iff, ← mem_orbitList_iff, ← hl]
  constructor
  · intro he
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  · intro he
    obtain ⟨a, ha, hae⟩ := List.mem_map.mp he
    have h := restrictedDartInclusion_injective (fun e => e ∈ P) hae
    exact h ▸ ha

end LeftCuttingFacialClassification


section LeftCuttingBoundaryFace

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftCutting_mem_swirl_iff_beltFace
    (hs : LeftBeltCuttingSpec M B P C)
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlSupport M B ↔
      ∃ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) = B.face i := by
  rw [mem_beltLeftSwirlSupport]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (leftBeltSegment_mem_iff_retained_face M B P C hs i d).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (leftBeltSegment_mem_iff_retained_face M B P C hs i d).mpr hi⟩

theorem leftCutting_swirlDart_exists
    (hs : LeftBeltCuttingSpec M B P C) :
    ∃ d : Dart (RestrictedEdge (fun e => e ∈ P)),
      restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlSupport M B := by
  obtain ⟨d, hd⟩ := hs.2.1
  refine ⟨d, ?_⟩
  change restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlList M B
  rw [← hd]
  exact List.mem_map.mpr ⟨d, (mem_orbitList_iff _ _ _).mpr (Equiv.Perm.SameCycle.refl _ _), rfl⟩

theorem leftCutting_boundaryFace_existsUnique
    (hs : LeftBeltCuttingSpec M B P C) :
    ∃! v : C.map.Face, ∀ d : Dart (RestrictedEdge (fun e => e ∈ P)),
      v = C.map.faceOf d ↔
        restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlSupport M B := by
  obtain ⟨a, ha⟩ := leftCutting_swirlDart_exists M B P C hs
  refine ⟨C.map.faceOf a, (fun d => leftCutting_face_eq_iff_on_swirl M B P C hs a d ha), ?_⟩
  intro v hv
  exact (hv a).mpr ha

theorem leftCutting_face_eq_iff_swirl_or_ambient
    (hs : LeftBeltCuttingSpec M B P C)
    (d e : Dart (RestrictedEdge (fun e => e ∈ P))) :
    C.map.faceOf d = C.map.faceOf e ↔
      ((restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlSupport M B ∧
        restrictedDartInclusion (fun e => e ∈ P) e ∈ beltLeftSwirlSupport M B) ∨
       M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) =
        M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e)) := by
  classical
  by_cases hd : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlSupport M B
  · rw [leftCutting_face_eq_iff_on_swirl M B P C hs d e hd]
    constructor
    · intro he
      exact Or.inl ⟨hd, he⟩
    · rintro (⟨_, he⟩ | he)
      · exact he
      · obtain ⟨i, hi⟩ := (leftCutting_mem_swirl_iff_beltFace M B P C hs d).mp hd
        exact (leftCutting_mem_swirl_iff_beltFace M B P C hs e).mpr ⟨i, he.symm.trans hi⟩
  · rw [leftCutting_face_eq_iff_off_swirl M B P C hs d e hd]
    simp [hd]

end LeftCuttingBoundaryFace


section LeftCuttingFaceEquivalence

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

def leftRetainedInteriorFaces : Set M.Face :=
  {v | (∃ d : Dart (RestrictedEdge (fun e => e ∈ P)),
    M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) = v) ∧
    ∀ i : Fin k, v ≠ B.face i}

noncomputable def leftCuttingFaceLabel
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    Option (leftRetainedInteriorFaces M B P) :=
  Theorie.RelationalSurgery.collapseRangeLabel
    (fun x : Dart (RestrictedEdge (fun e => e ∈ P)) =>
      M.faceOf (restrictedDartInclusion (fun e => e ∈ P) x))
    (fun v => ∀ i : Fin k, v ≠ B.face i) d

theorem leftCuttingFaceLabel_surjective
    (hs : LeftBeltCuttingSpec M B P C) :
    Function.Surjective (leftCuttingFaceLabel M B P) := by
  apply Theorie.RelationalSurgery.collapseRangeLabel_surjective
  obtain ⟨d, hd⟩ := leftCutting_swirlDart_exists M B P C hs
  obtain ⟨i, hi⟩ := (leftCutting_mem_swirl_iff_beltFace M B P C hs d).mp hd
  exact ⟨d, fun h => h i hi⟩

theorem leftCuttingFaceLabel_eq_iff
    (hs : LeftBeltCuttingSpec M B P C)
    (d e : Dart (RestrictedEdge (fun e => e ∈ P))) :
    leftCuttingFaceLabel M B P d = leftCuttingFaceLabel M B P e ↔
      C.map.faceOf d = C.map.faceOf e := by
  classical
  have aux (a : Dart (RestrictedEdge (fun e => e ∈ P))) :
      (∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) a) ≠ B.face i) ↔
        restrictedDartInclusion (fun e => e ∈ P) a ∉ beltLeftSwirlSupport M B := by
    rw [leftCutting_mem_swirl_iff_beltFace M B P C hs a]
    simp only [not_exists]
  let f : Dart (RestrictedEdge (fun e => e ∈ P)) → M.Face := fun x => M.faceOf (restrictedDartInclusion (fun e => e ∈ P) x)
  let Q : M.Face → Prop := fun v => ∀ i : Fin k, v ≠ B.face i
  change Theorie.RelationalSurgery.collapseRangeLabel f Q d = Theorie.RelationalSurgery.collapseRangeLabel f Q e ↔ _
  rw [Theorie.RelationalSurgery.collapseRangeLabel_eq_iff]
  dsimp only [f, Q]
  by_cases hd : ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i
  · rw [leftCutting_face_eq_iff_off_swirl M B P C hs d e ((aux d).mp hd)]
    simp [hd]
  · have hds : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSwirlSupport M B := by
      by_contra hn
      exact hd ((aux d).mpr hn)
    rw [leftCutting_face_eq_iff_on_swirl M B P C hs d e hds]
    have hequiv : (¬ ∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e) ≠ B.face i) ↔ restrictedDartInclusion (fun e => e ∈ P) e ∈ beltLeftSwirlSupport M B := by
      rw [aux e, not_not]
    simp only [hd, not_false_eq_true, true_and]
    rw [← hequiv]
    constructor
    · rintro (h | h)
      · intro he
        apply hd
        rw [h]
        exact he
      · exact h
    · exact Or.inr

theorem leftCuttingFaceLabel_labels
    (hs : LeftBeltCuttingSpec M B P C) :
    PermutationOrbits.Labels C.map.facePerm (leftCuttingFaceLabel M B P) := by
  refine ⟨leftCuttingFaceLabel_surjective M B P C hs, ?_⟩
  intro d e
  exact (leftCuttingFaceLabel_eq_iff M B P C hs d e).trans (C.map.faceOf_eq_iff d e)

noncomputable def leftCutting_faceEquiv
    (hs : LeftBeltCuttingSpec M B P C) :
    C.map.Face ≃ Option (leftRetainedInteriorFaces M B P) :=
  PermutationOrbits.labelEquiv _ _ (leftCuttingFaceLabel_labels M B P C hs)

end LeftCuttingFaceEquivalence


section LeftContractionFaceCardinality

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

def leftRetainedFaceSumMap
    (hs : LeftBeltCuttingSpec M B P C) :
    Fin k ⊕ leftRetainedInteriorFaces M B P →
      Set.range (fun e : Dart (RestrictedEdge (fun e => e ∈ P)) =>
        M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e))
  := Theorie.RelationalSurgery.indexedComplementSumMap (Set.range (fun e : Dart (RestrictedEdge (fun e => e ∈ P)) => M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e))) B.face (fun i =>
    ⟨leftContractionSegmentDart M B P C hs i,
      (leftBeltSegment_mem_iff_retained_face M B P C hs i _).mp
        (leftContractionSegmentDart_mem M B P C hs i)⟩)

theorem leftRetainedFaceSumMap_injective
    (hs : LeftBeltCuttingSpec M B P C) :
    Function.Injective (leftRetainedFaceSumMap M B P C hs) := by
  unfold leftRetainedFaceSumMap
  exact Theorie.RelationalSurgery.indexedComplementSumMap_injective _ _ _ B.face_injective

theorem leftRetainedFaceSumMap_surjective
    (hs : LeftBeltCuttingSpec M B P C) :
    Function.Surjective (leftRetainedFaceSumMap M B P C hs) := by
  unfold leftRetainedFaceSumMap
  exact Theorie.RelationalSurgery.indexedComplementSumMap_surjective _ _ _

noncomputable def leftRetainedFaceSumEquiv
    (hs : LeftBeltCuttingSpec M B P C) :
    Fin k ⊕ leftRetainedInteriorFaces M B P ≃
      Set.range (fun e : Dart (RestrictedEdge (fun e => e ∈ P)) =>
        M.faceOf (restrictedDartInclusion (fun e => e ∈ P) e)) :=
  Equiv.ofBijective (leftRetainedFaceSumMap M B P C hs)
    ⟨leftRetainedFaceSumMap_injective M B P C hs,
      leftRetainedFaceSumMap_surjective M B P C hs⟩

noncomputable def leftBeltContraction_faceEquiv
    (hs : LeftBeltCuttingSpec M B P C) :
    (leftBeltContraction M B hB P C).Face ≃
      Fin k ⊕ leftRetainedInteriorFaces M B P :=
  (leftBeltContraction_ambientFaceEquiv M B hB P C hs).trans
    (leftRetainedFaceSumEquiv M B P C hs).symm

theorem leftBeltContraction_face_card
    (hs : LeftBeltCuttingSpec M B P C) :
    Nat.card (leftBeltContraction M B hB P C).Face + 1 =
      Nat.card C.map.Face + k := by
  classical
  let : Finite M.Face := M.dual.finite_vertex
  let : Fintype (leftRetainedInteriorFaces M B P) := Fintype.ofFinite _
  have hn := Nat.card_congr (leftBeltContraction_faceEquiv M B hB P C hs)
  have hc := Nat.card_congr (leftCutting_faceEquiv M B P C hs)
  rw [hn, hc]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
  omega

end LeftContractionFaceCardinality


section LeftContractionOuterVertexCardinality

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem beltLeftSupport_injective (hB : IsAdmissibleBelt M B) :
    Function.Injective (beltLeftSupport M B) := by
  apply Theorie.RelationalSurgery.disjointNonemptyFamily_injective
  · intro i
    exact ⟨_, belt_leftSector_first_mem M B i⟩
  · exact hB

theorem cuttingVertexSupport_injective :
    Function.Injective (cuttingVertexSupport M P C) := by
  apply Theorie.RelationalSurgery.disjointNonemptyFamily_injective
  · intro v
    obtain ⟨a, ha⟩ := C.map.vertexOf_surjective v
    exact ⟨restrictedDartInclusion (fun e => e ∈ P) a, a, ha, rfl⟩
  · intro v w hne
    exact cuttingVertexSupport_disjoint M P C hne

def beltLeftSupportRangeMap (i : Fin k) : Set.range (beltLeftSupport M B) :=
  Set.rangeFactorization (beltLeftSupport M B) i

theorem beltLeftSupportRangeMap_bijective (hB : IsAdmissibleBelt M B) :
    Function.Bijective (beltLeftSupportRangeMap M B) := by
  exact Set.rangeFactorization_bijective.mpr (beltLeftSupport_injective M B hB)

def cuttingOuterSupportRangeMap
    (v : {v : C.map.Vertex // v ∈ cuttingOuterVertices M P C}) :
    cuttingOuterVertexSupports M P C :=
  Theorie.RelationalSurgery.imageFactorization (cuttingVertexSupport M P C) (cuttingOuterVertices M P C) v

theorem cuttingOuterSupportRangeMap_bijective :
    Function.Bijective (cuttingOuterSupportRangeMap M P C) := by
  exact Theorie.RelationalSurgery.imageFactorization_bijective _ _ (cuttingVertexSupport_injective M P C)

noncomputable def leftCutting_outerVertexEquiv
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    {v : C.map.Vertex // v ∈ cuttingOuterVertices M P C} ≃ Fin k := by
  let e := Equiv.ofBijective (cuttingOuterSupportRangeMap M P C)
    (cuttingOuterSupportRangeMap_bijective M P C)
  let b := Equiv.ofBijective (beltLeftSupportRangeMap M B)
    (beltLeftSupportRangeMap_bijective M B hB)
  have he : cuttingOuterVertexSupports M P C ≃ Set.range (beltLeftSupport M B) := by
    rw [houter]
  exact e.trans (he.trans b.symm)

include hB in
theorem leftCutting_outerVertex_card
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    Nat.card {v : C.map.Vertex // v ∈ cuttingOuterVertices M P C} = k := by
  rw [Nat.card_congr (leftCutting_outerVertexEquiv M B hB P C houter)]
  simp

theorem leftBeltContraction_vertex_card_order
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    Nat.card (leftBeltContraction M B hB P C).Vertex + k =
      Nat.card C.map.Vertex + 1 := by
  have hc := leftBeltContraction_vertex_card M B hB P C houter
  rw [leftCutting_outerVertex_card M B hB P C houter] at hc
  exact hc

end LeftContractionOuterVertexCardinality


section LeftContractionConnectivity

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_vertex_eq_of_cutting_vertex_eq
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    (d e : Dart (RestrictedEdge (fun e => e ∈ P)))
    (he : C.map.vertexOf d = C.map.vertexOf e) :
    (leftBeltContraction M B hB P C).vertexOf d =
      (leftBeltContraction M B hB P C).vertexOf e := by
  classical
  by_cases hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C
  · apply (leftBeltContraction_outer_vertex_iff M B hB P C houter d e hd).mpr
    exact he ▸ hd
  · exact (leftBeltContraction_inner_vertex_iff M B hB P C houter d e hd).mpr he

theorem leftBeltContraction_walk_of_cutting_walk
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B))
    {d e : Dart (RestrictedEdge (fun e => e ∈ P))}
    (hw : C.map.Walk d e) :
    (leftBeltContraction M B hB P C).Walk d e := by
  exact walk_of_vertex_refinement (leftBeltContraction M B hB P C) C.map
    (leftBeltContraction_vertex_eq_of_cutting_vertex_eq M B hB P C houter) hw

theorem leftBeltContraction_connected
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    (leftBeltContraction M B hB P C).DartConnected := by
  refine ⟨C.connected.1, ?_⟩
  intro d e
  exact leftBeltContraction_walk_of_cutting_walk M B hB P C houter (C.connected.2 d e)

theorem leftBeltContraction_componentCount
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    componentCount (leftBeltContraction M B hB P C) = componentCount C.map := by
  rw [componentCount_eq_one_of_connected _
    (leftBeltContraction_connected M B hB P C houter),
    componentCount_eq_one_of_connected _ C.connected]

end LeftContractionConnectivity


section LeftContractionEulerGenus

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_euler
    (hs : LeftBeltCuttingSpec M B P C) :
    (leftBeltContraction M B hB P C).eulerCharacteristic =
      C.map.eulerCharacteristic := by
  have hv := leftBeltContraction_vertex_card_order M B hB P C hs.1
  have hf := leftBeltContraction_face_card M B hB P C hs
  unfold RotationMap.eulerCharacteristic
  omega

theorem leftBeltContraction_genus
    (hs : LeftBeltCuttingSpec M B P C) :
    combinatorialGenus (leftBeltContraction M B hB P C) =
      combinatorialGenus C.map := by
  apply (combinatorialGenus_eq_iff _ (combinatorialGenus C.map)).mpr
  rw [leftBeltContraction_euler M B hB P C hs,
    leftBeltContraction_componentCount M B hB P C hs.1]
  exact euler_eq_two_components_sub_genus C.map

theorem leftBeltContraction_planar_iff
    (hs : LeftBeltCuttingSpec M B P C) :
    CombinatoriallyPlanar (leftBeltContraction M B hB P C) ↔
      CombinatoriallyPlanar C.map := by
  unfold CombinatoriallyPlanar
  rw [leftBeltContraction_genus M B hB P C hs]

theorem leftBeltContraction_planar_of_cutting
    (hs : LeftBeltCuttingSpec M B P C)
    (hp : CombinatoriallyPlanar C.map) :
    CombinatoriallyPlanar (leftBeltContraction M B hB P C) :=
  (leftBeltContraction_planar_iff M B hB P C hs).mpr hp

end LeftContractionEulerGenus


section LeftContractionAmbientPlanarity

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_genus_le_ambient
    (hs : LeftBeltCuttingSpec M B P C) :
    combinatorialGenus (leftBeltContraction M B hB P C) ≤ combinatorialGenus M := by
  rw [leftBeltContraction_genus M B hB P C hs]
  exact cutting_genus_le M P C

theorem leftBeltContraction_euler_ge_ambient
    (hs : LeftBeltCuttingSpec M B P C)
    (hm : M.DartConnected) :
    M.eulerCharacteristic ≤
      (leftBeltContraction M B hB P C).eulerCharacteristic := by
  rw [leftBeltContraction_euler M B hB P C hs]
  exact cutting_euler_ge M P C hm

theorem leftBeltContraction_planar
    (hs : LeftBeltCuttingSpec M B P C)
    (hp : CombinatoriallyPlanar M) :
    CombinatoriallyPlanar (leftBeltContraction M B hB P C) :=
  leftBeltContraction_planar_of_cutting M B hB P C hs (cutting_planar M P C hp)

theorem leftBeltContraction_connected_planar
    (hs : LeftBeltCuttingSpec M B P C)
    (hp : CombinatoriallyPlanar M) :
    (leftBeltContraction M B hB P C).DartConnected ∧
      CombinatoriallyPlanar (leftBeltContraction M B hB P C) :=
  ⟨leftBeltContraction_connected M B hB P C hs.1,
    leftBeltContraction_planar M B hB P C hs hp⟩

theorem leftBeltContraction_euler_eq_two
    (hs : LeftBeltCuttingSpec M B P C)
    (hp : CombinatoriallyPlanar M) :
    (leftBeltContraction M B hB P C).eulerCharacteristic = 2 :=
  (combinatoriallyPlanar_connected_iff _
    (leftBeltContraction_connected M B hB P C hs.1)).mp
      (leftBeltContraction_planar M B hB P C hs hp)

end LeftContractionAmbientPlanarity


section LeftDualInducedEndpoint

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBelt_dual_induced_endpoint
    (hs : LeftBeltCuttingSpec M B P C) (i : Fin k)
    (x : Subtype (fun d : Dart E => d.1 ∈ P))
    (hx : x.val = dualAngleEquiv M (B.beta i)) :
    (inducedPerm M.dual.rotation (fun d : Dart E => d.1 ∈ P) x).val =
      M.rotation (B.alpha i) := by
  let a : Dart E := dualAngleEquiv M (B.beta i)
  let b : Dart E := dualAngleEquiv M (B.alpha i)
  let Q : Dart E → Prop := fun d => d.1 ∈ P
  have h : M.dual.rotation.SameCycle a b :=
    (belt_dual_angles_sameCycle M B i).symm
  have hab : a ≠ b := (belt_dual_angles_ne M B i).symm
  have hxa : x.val = a := hx
  let n := (cyclicIndex M.dual.rotation a b h).val
  have hn : (M.dual.rotation ^ n) a = b :=
    cyclicIndex_pow M.dual.rotation a b h
  have hstep : (M.dual.rotation ^ (n + 1)) x.val = M.rotation (B.alpha i) := by
    rw [hxa, pow_succ', Equiv.Perm.mul_apply, hn]
    exact M.facePerm_reverse (B.alpha i)
  have hmem : Q ((M.dual.rotation ^ (n + 1)) x.val) := by
    change ((M.dual.rotation ^ (n + 1)) x.val).1 ∈ P
    rw [hstep]
    exact hs.2.2.2.1 _ (belt_leftSwirl_angleAfter_mem M B i)
  have hmin := firstReturnTime_min M.dual.rotation Q x (n + 1) (by omega) hmem
  have hpos := firstReturnTime_pos M.dual.rotation Q x
  have ht : firstReturnTime M.dual.rotation Q x = n + 1 := by
    by_contra hne
    have hle : firstReturnTime M.dual.rotation Q x ≤ n := by omega
    have hz : (M.dual.rotation ^ firstReturnTime M.dual.rotation Q x) x.val ∈
        beltRightSegmentSupport M B i := by
      rw [hxa]
      exact properSector_pow_mem M.dual a b h hab _ hpos hle
    exact hs.2.2.2.2 _ ((mem_beltRightSwirlSupport M B _).mpr ⟨i, hz⟩)
      (firstReturnTime_mem M.dual.rotation Q x)
  change (inducedPerm M.dual.rotation Q x).val = _
  rw [inducedPerm_apply_val, ht]
  exact hstep

end LeftDualInducedEndpoint


section LeftContractionInducedFacePerm

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_facePerm_induced
    (hs : LeftBeltCuttingSpec M B P C)
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    restrictedDartInclusion (fun e => e ∈ P)
      ((leftBeltContraction M B hB P C).facePerm d) =
    (inducedPerm M.dual.rotation (fun z : Dart E => z.1 ∈ P)
      (restrictedDartEquiv (fun e => e ∈ P) d)).val := by
  let x : Subtype (fun z : Dart E => z.1 ∈ P) :=
    restrictedDartEquiv (fun e => e ∈ P) d
  rcases leftBeltContraction_facePerm_global_action M B hB P C hs.1 d with
    ⟨i, hi, he⟩ | ⟨_, he⟩
  · let b : Dart E := B.beta i
    have hb : Dart.reverse x.val = b := hi
    have hrev : ∀ z : Dart E, Dart.reverse (Dart.reverse z) = z := by
      rintro ⟨e, t⟩
      cases t <;> rfl
    have hx : x.val = dualAngleEquiv M (B.beta i) :=
      (hrev x.val).symm.trans (congrArg (fun z : Dart E => Dart.reverse z) hb)
    exact he.trans (leftBelt_dual_induced_endpoint M B P C hs i x hx).symm
  · have hret : (M.dual.rotation x.val).1 ∈ P := by
      change (M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d)).1 ∈ P
      rw [← he]
      exact restrictedDartInclusion_mem _ _
    exact he.trans (inducedPerm_eq_apply M.dual.rotation
      (fun z : Dart E => z.1 ∈ P) x hret).symm

end LeftContractionInducedFacePerm


section LeftContractionDualIdentification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBeltContraction_dual_eq_restrictedMap
    (hs : LeftBeltCuttingSpec M B P C) :
    (leftBeltContraction M B hB P C).dual =
      restrictedMap M.dual (fun e => e ∈ P) := by
  have he : (leftBeltContraction M B hB P C).facePerm =
      (restrictedMap M.dual (fun e => e ∈ P)).rotation := by
    apply Equiv.ext
    intro d
    apply restrictedDartInclusion_injective (fun e => e ∈ P)
    have ht := restrictedMap_rotation_transport M.dual (fun e => e ∈ P) d
    exact (leftBeltContraction_facePerm_induced M B hB P C hs d).trans
      (congrArg (fun z : Subtype (fun a : Dart E => a.1 ∈ P) => z.val) ht).symm
  change RotationMap.mk (leftBeltContraction M B hB P C).facePerm =
    RotationMap.mk (restrictedMap M.dual (fun e => e ∈ P)).rotation
  exact congrArg RotationMap.mk he

end LeftContractionDualIdentification




section Tutte87

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem tutte87_leftContraction (hs : LeftBeltCuttingSpec M B P C)
    (hp : CombinatoriallyPlanar M) :
    (leftBeltContraction M B hB P C).DartConnected ∧
    CombinatoriallyPlanar (leftBeltContraction M B hB P C) ∧
    (∀ i : Fin k, ∃ (d : Dart (RestrictedEdge (fun e => e ∈ P))) (j : ℕ),
      (orbitList (leftBeltContraction M B hB P C).facePerm d).map
        (restrictedDartInclusion (fun e => e ∈ P)) = (beltLeftSegment M B i).rotate j) ∧
    (∀ d : Dart (RestrictedEdge (fun e => e ∈ P)),
      (∃ (i : Fin k) (j : ℕ),
        (orbitList (leftBeltContraction M B hB P C).facePerm d).map
          (restrictedDartInclusion (fun e => e ∈ P)) = (beltLeftSegment M B i).rotate j) ∨
      ((∀ i : Fin k, M.faceOf (restrictedDartInclusion (fun e => e ∈ P) d) ≠ B.face i) ∧
        (orbitList (leftBeltContraction M B hB P C).facePerm d).map
          (restrictedDartInclusion (fun e => e ∈ P)) =
          orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d))) ∧
    (leftBeltContraction M B hB P C).dual = restrictedMap M.dual (fun e => e ∈ P) := by
  have hc := leftBeltContraction_connected_planar M B hB P C hs hp
  refine ⟨hc.1, hc.2, ?_, ?_, leftBeltContraction_dual_eq_restrictedMap M B hB P C hs⟩
  · intro i
    let d := leftContractionSegmentDart M B P C hs i
    obtain ⟨j, hj⟩ := leftBeltContraction_segment_orbitList_rotate M B hB P C hs i d
      (leftContractionSegmentDart_mem M B P C hs i)
    exact ⟨d, j, hj⟩
  · intro d
    rcases leftBeltContraction_dart_face_classification M B P C hs d with ⟨i, hi⟩ | hi
    · obtain ⟨j, hj⟩ := leftBeltContraction_segment_orbitList_rotate M B hB P C hs i d hi
      exact Or.inl ⟨i, j, hj⟩
    · exact Or.inr ⟨hi, leftBeltContraction_interiorFace_mappedOrbitList M B hB P C hs.1 d hi⟩

end Tutte87








section CircularBeltSimpleCutting

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem circularBelt_cutting_projection_injective
    (h : IsCircularBelt M B)
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    Function.Injective (cuttingVertexProjection M P C) := by
  classical
  have aux : ∀ v : C.map.Vertex, v ∈ cuttingOuterVertices M P C →
      ∃ i : Fin k, cuttingVertexSupport M P C v = beltLeftSupport M B i ∧
        cuttingVertexProjection M P C v = beltVertex M B i := by
    intro v hv
    have hm := cutting_support_mem_outerSupports_of_outer M P C v hv
    rw [houter] at hm
    obtain ⟨i, hi⟩ := hm
    obtain ⟨d, hd⟩ := C.map.vertexOf_surjective v
    have hdv : restrictedDartInclusion (fun e => e ∈ P) d ∈
        cuttingVertexSupport M P C v := ⟨d, hd, rfl⟩
    have hdi : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSupport M B i :=
      hi.symm ▸ hdv
    exact ⟨i, hi.symm, (cuttingVertexSupport_subset_ambient M P C v hdv).symm.trans
      (beltLeftSupport_subset_vertex M B i hdi)⟩
  intro v w hp
  by_cases hv : v ∈ cuttingOuterVertices M P C
  · have hw := cutting_outer_of_same_projection M P C hv hp
    obtain ⟨i, hvi, hpi⟩ := aux v hv
    obtain ⟨j, hwj, hpj⟩ := aux w hw
    have hij : i = j := h (hpi.symm.trans (hp.trans hpj))
    subst j
    exact cuttingVertexSupport_injective M P C (hvi.trans hwj.symm)
  · by_contra hne
    have hfull : cuttingVertexSupport M P C v =
        vertexSupport M (cuttingVertexProjection M P C v) := by
      by_contra hn
      exact hv hn
    obtain ⟨d, hd⟩ := C.map.vertexOf_surjective w
    have hdw : restrictedDartInclusion (fun e => e ∈ P) d ∈
        cuttingVertexSupport M P C w := ⟨d, hd, rfl⟩
    have hdv : restrictedDartInclusion (fun e => e ∈ P) d ∈
        cuttingVertexSupport M P C v := by
      rw [hfull, hp]
      exact cuttingVertexSupport_subset_ambient M P C w hdw
    exact Set.disjoint_left.mp (cuttingVertexSupport_disjoint M P C hne) hdv hdw

end CircularBeltSimpleCutting


section SimpleCuttingRestriction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

variable {k : ℕ} (B : Belt M k)

theorem circularBelt_cutting_eq_restrictedMap
    (h : IsCircularBelt M B)
    (houter : cuttingOuterVertexSupports M P C = Set.range (beltLeftSupport M B)) :
    C.map = restrictedMap M (fun e => e ∈ P) :=
  cutting_map_eq_restrictedMap_of_projection_injective M P C
    (circularBelt_cutting_projection_injective M B P C h houter)

end SimpleCuttingRestriction


section LeftBeltDualAttachment

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBelt_dual_attachmentVertices_eq
    (hs : LeftBeltCuttingSpec M B P C) :
    M.dual.toNetwork.edgePartBoundary P = Set.range B.face := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨⟨a, ha, hap⟩, ⟨b, hb, hbp⟩⟩ :=
      (attachmentVertices_support_iff M.dual P v).mp hv
    by_contra hn
    let d : Dart (RestrictedEdge (fun e => e ∈ P)) := (⟨a.1, hap⟩, a.2)
    have he : restrictedDartInclusion (fun e => e ∈ P) d = a := rfl
    have hoff : restrictedDartInclusion (fun e => e ∈ P) d ∉ beltLeftSwirlSupport M B := by
      intro hd
      obtain ⟨i, hi⟩ := (leftCutting_mem_swirl_iff_beltFace M B P C hs d).mp hd
      rw [he] at hi
      exact hn ⟨i, hi.symm.trans ha⟩
    have hm : b ∈ orbitList M.facePerm (restrictedDartInclusion (fun e => e ∈ P) d) := by
      apply (mem_orbitList_iff _ _ _).mpr
      apply (M.faceOf_eq_iff _ _).mp
      rw [he]
      exact ha.trans hb.symm
    rw [← leftCutting_face_orbit_off_swirl M B P C hs d hoff] at hm
    obtain ⟨e, _, heb⟩ := List.mem_map.mp hm
    exact hbp (heb ▸ restrictedDartInclusion_mem (fun e => e ∈ P) e)
  · rintro ⟨i, rfl⟩
    apply (attachmentVertices_support_iff M.dual P (B.face i)).mpr
    constructor
    · refine ⟨Dart.reverse (B.beta i), ?_, ?_⟩
      · exact beltLeftSegment_subset_face M B i (beltLeftSegment_reverse_beta_mem M B i)
      · exact leftBeltSegment_retained M B P C hs i _ (beltLeftSegment_reverse_beta_mem M B i)
    · obtain ⟨b, hb⟩ : ∃ b, b ∈ beltRightSegment M B i := by
        cases he : beltRightSegment M B i with
        | nil => exact False.elim (beltRightSegment_nonempty M B i he)
        | cons a l => exact ⟨a, by simp⟩
      have hr : b ∈ beltRightSegmentSupport M B i := hb
      refine ⟨b, ?_, ?_⟩
      · have hu : b ∈ beltLeftSegmentSupport M B i ∪ beltRightSegmentSupport M B i := Or.inr hr
        rw [belt_oppositeSegments_union M B i] at hu
        exact hu
      · exact hs.2.2.2.2 b ((mem_beltRightSwirlSupport M B b).mpr ⟨i, hr⟩)

end LeftBeltDualAttachment


section LeftBeltDualOuterSupports

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem leftBelt_dual_retainedVertexSupport_eq
    (hs : LeftBeltCuttingSpec M B P C) (i : Fin k) :
    retainedVertexSupport M.dual P (B.face i) = beltLeftSegmentSupport M B i := by
  ext a
  constructor
  · rintro ⟨ha, hp⟩
    let d : Dart (RestrictedEdge (fun e => e ∈ P)) := (⟨a.1, hp⟩, a.2)
    have he : restrictedDartInclusion (fun e => e ∈ P) d = a := rfl
    rw [← he]
    apply (leftBeltSegment_mem_iff_retained_face M B P C hs i d).mpr
    rw [he]
    exact ha
  · intro ha
    exact ⟨beltLeftSegment_subset_face M B i ha,
      leftBeltSegment_retained M B P C hs i a ha⟩

theorem leftBelt_dual_outerVertexSupports_eq
    (hs : LeftBeltCuttingSpec M B P C) :
    outerVertexSupports M.dual P = Set.range (beltLeftSegmentSupport M B) := by
  ext S
  constructor
  · rintro ⟨v, hv, he⟩
    rw [leftBelt_dual_attachmentVertices_eq M B P C hs] at hv
    obtain ⟨i, rfl⟩ := hv
    exact ⟨i, (leftBelt_dual_retainedVertexSupport_eq M B P C hs i).symm.trans he.symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨B.face i, ?_, (leftBelt_dual_retainedVertexSupport_eq M B P C hs i).symm⟩
    rw [leftBelt_dual_attachmentVertices_eq M B P C hs]
    exact ⟨i, rfl⟩

end LeftBeltDualOuterSupports




section CircularBeltDualEdgeIdentification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (h : IsCircularBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)
variable (Q : Set E) [Fintype (RestrictedEdge (fun e => e ∈ Q))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ Q))]
variable (D : Cutting M.dual Q)

theorem circularBeltDual_leftSupport_range :
    Set.range (beltLeftSupport M.dual (circularBeltDual M B h)) =
      Set.range (beltLeftSegmentSupport M B) := by
  apply Theorie.RelationalSurgery.range_reindex (r := fun i : Fin k => i.rev)
  · intro i
    exact ⟨i.rev, Fin.rev_rev i⟩
  · exact circularBeltDual_leftSupport M B h

theorem circularBeltDual_leftEdges_eq
    (hm : M.dual.DartConnected)
    (hs : LeftBeltCuttingSpec M B P C)
    (ht : LeftBeltCuttingSpec M.dual (circularBeltDual M B h) Q D) :
    P = Q := by
  have hi := circularBelt_cutting_projection_injective M.dual
    (circularBeltDual M B h) Q D (circularBeltDual_circular M B h) ht.1
  have hp : P.Nonempty := by
    obtain ⟨e⟩ := C.connected.1
    exact ⟨e.val, e.property⟩
  have hq : Q.Nonempty := by
    obtain ⟨e⟩ := D.connected.1
    exact ⟨e.val, e.property⟩
  apply submap_eq_of_outerVertexSupports_eq M.dual hm hp hq
  calc
    outerVertexSupports M.dual P =
        Set.range (beltLeftSegmentSupport M B) :=
      leftBelt_dual_outerVertexSupports_eq M B P C hs
    _ = Set.range (beltLeftSupport M.dual (circularBeltDual M B h)) :=
      (circularBeltDual_leftSupport_range M B h).symm
    _ = cuttingOuterVertexSupports M.dual Q D := ht.1.symm
    _ = outerVertexSupports M.dual Q :=
      simpleCutting_outerVertexSupports_eq M.dual Q D hi

end CircularBeltDualEdgeIdentification


section CircularBeltLeftDuality

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (h : IsCircularBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P) (D : Cutting M.dual P)

theorem circularBelt_leftContraction_dual_eq_cutting
    (hs : LeftBeltCuttingSpec M B P C)
    (ht : LeftBeltCuttingSpec M.dual (circularBeltDual M B h) P D) :
    (leftBeltContraction M B (circularBelt_admissible M B h) P C).dual = D.map := by
  calc
    (leftBeltContraction M B (circularBelt_admissible M B h) P C).dual =
        restrictedMap M.dual (fun e => e ∈ P) :=
      leftBeltContraction_dual_eq_restrictedMap M B
        (circularBelt_admissible M B h) P C hs
    _ = D.map :=
      (circularBelt_cutting_eq_restrictedMap M.dual P D (circularBeltDual M B h)
        (circularBeltDual_circular M B h) ht.1).symm

theorem circularBelt_leftContraction_eq_dualCutting_dual
    (hs : LeftBeltCuttingSpec M B P C)
    (ht : LeftBeltCuttingSpec M.dual (circularBeltDual M B h) P D) :
    leftBeltContraction M B (circularBelt_admissible M B h) P C = D.map.dual := by
  calc
    leftBeltContraction M B (circularBelt_admissible M B h) P C =
        (leftBeltContraction M B (circularBelt_admissible M B h) P C).dual.dual :=
      (RotationMap.dual_dual _).symm
    _ = D.map.dual := congrArg (fun N => N.dual)
      (circularBelt_leftContraction_dual_eq_cutting M B h P C D hs ht)

end CircularBeltLeftDuality






section CircularBeltComplementSupports

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (h : IsCircularBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

include h
theorem circularBelt_retainedVertexSupport_eq_left
    (hs : LeftBeltCuttingSpec M B P C) (i : Fin k) :
    retainedVertexSupport M P (beltVertex M B i) = beltLeftSupport M B i := by
  have hi := circularBelt_cutting_projection_injective M B P C h hs.1
  have hm : beltLeftSupport M B i ∈ cuttingOuterVertexSupports M P C := by
    rw [hs.1]
    exact ⟨i, rfl⟩
  obtain ⟨v, _, hv⟩ := hm
  obtain ⟨d, hd⟩ := C.map.vertexOf_surjective v
  have hmem : restrictedDartInclusion (fun e => e ∈ P) d ∈ beltLeftSupport M B i := by
    rw [← hv]
    exact ⟨d, hd, rfl⟩
  have hproj : cuttingVertexProjection M P C v = beltVertex M B i := by
    rw [← hd, cuttingVertexProjection_vertexOf]
    exact beltLeftSupport_subset_vertex M B i hmem
  rw [← hproj, ← simpleCutting_vertexSupport_eq_retained M P C hi v]
  exact hv

theorem circularBelt_retainedVertexSupport_eq_right
    (hs : LeftBeltCuttingSpec M B P C) (i : Fin k) :
    retainedVertexSupport M Pᶜ (beltVertex M B i) = beltRightSupport M B i := by
  have hl := circularBelt_retainedVertexSupport_eq_left M B h P C hs i
  ext a
  constructor
  · rintro ⟨ha, hp⟩
    have hu : a ∈ beltLeftSupport M B i ∪ beltRightSupport M B i := by
      rw [belt_oppositeSectors_union M B i]
      exact ha
    rcases hu with hm | hm
    · rw [← hl] at hm
      exact False.elim (hp hm.2)
    · exact hm
  · intro ha
    refine ⟨beltRightSupport_subset_vertex M B i ha, ?_⟩
    intro hp
    have hm : a ∈ retainedVertexSupport M P (beltVertex M B i) :=
      ⟨beltRightSupport_subset_vertex M B i ha, hp⟩
    rw [hl] at hm
    exact (Set.disjoint_left.mp (belt_oppositeSectors_disjoint M B i)) hm ha

theorem circularBelt_complement_outerVertexSupports_eq
    (hs : LeftBeltCuttingSpec M B P C) :
    outerVertexSupports M Pᶜ = Set.range (beltRightSupport M B) := by
  ext S
  constructor
  · rintro ⟨v, hv, he⟩
    rw [rightBelt_attachmentVertices_eq M B P C hs] at hv
    obtain ⟨i, rfl⟩ := hv
    exact ⟨i, (circularBelt_retainedVertexSupport_eq_right M B h P C hs i).symm.trans he.symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨beltVertex M B i, ?_, (circularBelt_retainedVertexSupport_eq_right M B h P C hs i).symm⟩
    rw [rightBelt_attachmentVertices_eq M B P C hs]
    exact ⟨i, rfl⟩

end CircularBeltComplementSupports


section CircularBeltInverseEdgeIdentification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k)

theorem beltInverse_leftSupport_range :
    Set.range (beltLeftSupport M (beltInverse M B)) =
      Set.range (beltRightSupport M B) := by
  apply Theorie.RelationalSurgery.range_reindex (r := fun i : Fin k => (beltNext i).rev)
  · intro i
    obtain ⟨j, hj⟩ := beltNext_bijective.2 i.rev
    exact ⟨j, by change (beltNext j).rev = i; rw [hj, Fin.rev_rev]⟩
  · exact beltInverse_leftSupport M B

variable (h : IsCircularBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)
variable (Q : Set E) [Fintype (RestrictedEdge (fun e => e ∈ Q))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ Q))]
variable (D : Cutting M Q)

include h in
theorem circularBelt_inverse_leftEdges_eq_compl
    (hm : M.DartConnected)
    (hs : LeftBeltCuttingSpec M B P C)
    (ht : LeftBeltCuttingSpec M (beltInverse M B) Q D) :
    Pᶜ = Q := by
  have hi := circularBelt_cutting_projection_injective M
    (beltInverse M B) Q D (beltInverse_circular M B h) ht.1
  have hp : (Pᶜ : Set E).Nonempty := by
    have hk : 0 < k := B.positive
    let i : Fin k := ⟨0, hk⟩
    have hv : beltVertex M B i ∈ M.toNetwork.edgePartBoundary Pᶜ := by
      rw [rightBelt_attachmentVertices_eq M B P C hs]
      exact ⟨i, rfl⟩
    obtain ⟨⟨a, _, ha⟩, _⟩ := (attachmentVertices_support_iff M Pᶜ _).mp hv
    exact ⟨a.1, ha⟩
  have hq : Q.Nonempty := by
    obtain ⟨e⟩ := D.connected.1
    exact ⟨e.val, e.property⟩
  apply submap_eq_of_outerVertexSupports_eq M hm hp hq
  calc
    outerVertexSupports M Pᶜ = Set.range (beltRightSupport M B) :=
      circularBelt_complement_outerVertexSupports_eq M B h P C hs
    _ = Set.range (beltLeftSupport M (beltInverse M B)) :=
      (beltInverse_leftSupport_range M B).symm
    _ = cuttingOuterVertexSupports M Q D := ht.1.symm
    _ = outerVertexSupports M Q :=
      simpleCutting_outerVertexSupports_eq M Q D hi

end CircularBeltInverseEdgeIdentification


section CircularBeltComplementaryCuttings

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (h : IsCircularBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)
variable (Q : Set E) [Fintype (RestrictedEdge (fun e => e ∈ Q))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ Q))]
variable (D : Cutting M Q)

include h in
theorem circularBelt_complementaryCuttings
    (hm : M.DartConnected)
    (hs : LeftBeltCuttingSpec M B P C)
    (ht : LeftBeltCuttingSpec M (beltInverse M B) Q D) :
    Pᶜ = Q ∧
    Function.Injective (cuttingVertexProjection M P C) ∧
    Function.Injective (cuttingVertexProjection M Q D) ∧
    C.map = restrictedMap M (fun e => e ∈ P) ∧
    D.map = restrictedMap M (fun e => e ∈ Q) ∧
    Disjoint P Q ∧ P ∪ Q = Set.univ := by
  have he := circularBelt_inverse_leftEdges_eq_compl M B h P C Q D hm hs ht
  refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact circularBelt_cutting_projection_injective M B P C h hs.1
  · exact circularBelt_cutting_projection_injective M (beltInverse M B)
      Q D (beltInverse_circular M B h) ht.1
  · exact circularBelt_cutting_eq_restrictedMap M P C B h hs.1
  · exact circularBelt_cutting_eq_restrictedMap M Q D (beltInverse M B)
      (beltInverse_circular M B h) ht.1
  · rw [← he]
    apply Set.disjoint_left.mpr
    intro e he hn
    exact hn he
  · rw [← he]
    exact Set.union_compl_self P

end CircularBeltComplementaryCuttings


section CircularBeltDualCuttingExistence

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 1)) (h : IsCircularBelt M B)
variable (P : Set E) [fp : Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [dp : DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem circularBelt_dualLeftCutting_exists
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M)
    (hs : LeftBeltCuttingSpec M B P C) :
    ∃ (D : Cutting M.dual P),
      LeftBeltCuttingSpec M.dual (circularBeltDual M B h) P D := by
  have hmd : M.dual.DartConnected := (M.dual_connected_iff).mpr hm
  have hpd : CombinatoriallyPlanar M.dual :=
    (combinatoriallyPlanar_dual_iff M).mpr hp
  obtain ⟨Q, fq, dq, D, ht⟩ := tutte84_leftCutting_exists n M.dual
    (circularBeltDual M B h)
    (circularBelt_admissible M.dual (circularBeltDual M B h)
      (circularBeltDual_circular M B h)) hmd hpd
  let := fq
  let := dq
  have he := circularBeltDual_leftEdges_eq M B h P C Q D hmd hs ht
  subst Q
  have hf : fq = fp := Subsingleton.elim _ _
  have hd : dq = dp := Subsingleton.elim _ _
  subst fq
  subst dq
  exact ⟨D, ht⟩

end CircularBeltDualCuttingExistence


section CircularBeltLeftDualityConclusion

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 1)) (h : IsCircularBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem tutte91_leftDuality
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M)
    (hs : LeftBeltCuttingSpec M B P C) :
    ∃ D : Cutting M.dual P,
      LeftBeltCuttingSpec M.dual (circularBeltDual M B h) P D ∧
      Function.Injective (cuttingVertexProjection M.dual P D) ∧
      D.map = restrictedMap M.dual (fun e => e ∈ P) ∧
      (leftBeltContraction M B (circularBelt_admissible M B h) P C).dual = D.map ∧
      leftBeltContraction M B (circularBelt_admissible M B h) P C = D.map.dual := by
  obtain ⟨D, ht⟩ := circularBelt_dualLeftCutting_exists M B h P C hm hp hs
  refine ⟨D, ht, ?_, ?_, ?_, ?_⟩
  · exact circularBelt_cutting_projection_injective M.dual
      (circularBeltDual M B h) P D (circularBeltDual_circular M B h) ht.1
  · exact circularBelt_cutting_eq_restrictedMap M.dual P D
      (circularBeltDual M B h) (circularBeltDual_circular M B h) ht.1
  · exact circularBelt_leftContraction_dual_eq_cutting M B h P C D hs ht
  · exact circularBelt_leftContraction_eq_dualCutting_dual M B h P C D hs ht

end CircularBeltLeftDualityConclusion


section CircularBeltRightCuttingExistence

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 1)) (h : IsCircularBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)
variable [fc : Fintype (RestrictedEdge (fun e => e ∈ Pᶜ))]
variable [dc : DecidableEq (RestrictedEdge (fun e => e ∈ Pᶜ))]

include h in
theorem circularBelt_rightCutting_exists
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M)
    (hs : LeftBeltCuttingSpec M B P C) :
    ∃ D : Cutting M Pᶜ,
      LeftBeltCuttingSpec M (beltInverse M B) Pᶜ D := by
  obtain ⟨Q, fq, dq, D, ht⟩ := tutte84_leftCutting_exists n M
    (beltInverse M B)
    (circularBelt_admissible M (beltInverse M B) (beltInverse_circular M B h)) hm hp
  let := fq
  let := dq
  have he := circularBelt_inverse_leftEdges_eq_compl M B h P C Q D hm hs ht
  subst Q
  have hf : fq = fc := Subsingleton.elim _ _
  have hd : dq = dc := Subsingleton.elim _ _
  subst fq
  subst dq
  exact ⟨D, ht⟩

end CircularBeltRightCuttingExistence




section BeltInverseDualSupportIdentification

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (h : IsCircularBelt M B)

theorem beltInverseDual_leftSupport_range :
    Set.range (beltLeftSupport M.dual
      (circularBeltDual M (beltInverse M B) (beltInverse_circular M B h))) =
    Set.range (beltLeftSupport M.dual (beltInverse M.dual (circularBeltDual M B h))) := by
  symm
  exact Theorie.RelationalSurgery.range_reindex (r := beltNext) beltNext_bijective.2
    (fun i => (beltInverseDual_leftSupport M B h i).symm)

variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M.dual P)
variable (Q : Set E) [Fintype (RestrictedEdge (fun e => e ∈ Q))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ Q))]
variable (D : Cutting M.dual Q)

theorem beltInverseDual_cuttingEdges_eq
    (hm : M.DartConnected)
    (hs : LeftBeltCuttingSpec M.dual
      (circularBeltDual M (beltInverse M B) (beltInverse_circular M B h)) P C)
    (ht : LeftBeltCuttingSpec M.dual
      (beltInverse M.dual (circularBeltDual M B h)) Q D) :
    P = Q := by
  have hi := circularBelt_cutting_projection_injective M.dual _ P C
    (circularBeltDual_circular M (beltInverse M B) (beltInverse_circular M B h)) hs.1
  have hj := circularBelt_cutting_projection_injective M.dual _ Q D
    (beltInverse_circular M.dual (circularBeltDual M B h)
      (circularBeltDual_circular M B h)) ht.1
  have hp : P.Nonempty := by
    obtain ⟨e⟩ := C.connected.1
    exact ⟨e.val, e.property⟩
  have hq : Q.Nonempty := by
    obtain ⟨e⟩ := D.connected.1
    exact ⟨e.val, e.property⟩
  apply submap_eq_of_outerVertexSupports_eq M.dual (M.dual_connected_iff.mpr hm) hp hq
  calc
    outerVertexSupports M.dual P = cuttingOuterVertexSupports M.dual P C :=
      (simpleCutting_outerVertexSupports_eq M.dual P C hi).symm
    _ = Set.range (beltLeftSupport M.dual
        (circularBeltDual M (beltInverse M B) (beltInverse_circular M B h))) := hs.1
    _ = Set.range (beltLeftSupport M.dual
        (beltInverse M.dual (circularBeltDual M B h))) :=
      beltInverseDual_leftSupport_range M B h
    _ = cuttingOuterVertexSupports M.dual Q D := ht.1.symm
    _ = outerVertexSupports M.dual Q :=
      simpleCutting_outerVertexSupports_eq M.dual Q D hj

end BeltInverseDualSupportIdentification


section CircularBeltRightDualityConclusion

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 1)) (h : IsCircularBelt M B)
variable (P : Set E) [fp : Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [dp : DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

noncomputable def rightBeltContraction :
    RotationMap (RestrictedEdge (fun e => e ∈ P)) :=
  leftBeltContraction M (beltInverse M B)
    (circularBelt_admissible M (beltInverse M B) (beltInverse_circular M B h)) P C

theorem tutte91_rightDuality
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M)
    (hs : LeftBeltCuttingSpec M (beltInverse M B) P C) :
    ∃ D : Cutting M.dual P,
      LeftBeltCuttingSpec M.dual (beltInverse M.dual (circularBeltDual M B h)) P D ∧
      Function.Injective (cuttingVertexProjection M.dual P D) ∧
      D.map = restrictedMap M.dual (fun e => e ∈ P) ∧
      (rightBeltContraction M B h P C).dual = D.map ∧
      rightBeltContraction M B h P C = D.map.dual := by
  have hmd : M.dual.DartConnected := M.dual_connected_iff.mpr hm
  have hpd : CombinatoriallyPlanar M.dual := (combinatoriallyPlanar_dual_iff M).mpr hp
  have hc := beltInverse_circular M.dual (circularBeltDual M B h)
    (circularBeltDual_circular M B h)
  obtain ⟨A, ha⟩ := circularBelt_dualLeftCutting_exists M (beltInverse M B)
    (beltInverse_circular M B h) P C hm hp hs
  obtain ⟨Q, fq, dq, D, ht⟩ := tutte84_leftCutting_exists n M.dual
    (beltInverse M.dual (circularBeltDual M B h))
    (circularBelt_admissible M.dual _ hc) hmd hpd
  let := fq
  let := dq
  have he := beltInverseDual_cuttingEdges_eq M B h P A Q D hm ha ht
  subst Q
  have hf : fq = fp :=
    Subsingleton.elim _ _
  have hd : dq = dp :=
    Subsingleton.elim _ _
  subst fq
  subst dq
  have hr := circularBelt_cutting_eq_restrictedMap M.dual P D
    (beltInverse M.dual (circularBeltDual M B h)) hc ht.1
  have heq : (rightBeltContraction M B h P C).dual = D.map := by
    unfold rightBeltContraction
    exact (leftBeltContraction_dual_eq_restrictedMap M (beltInverse M B)
      (circularBelt_admissible M _ (beltInverse_circular M B h)) P C hs).trans hr.symm
  refine ⟨D, ht, ?_, hr, heq, ?_⟩
  · exact circularBelt_cutting_projection_injective M.dual _ P D hc ht.1
  · calc
      rightBeltContraction M B h P C =
          (rightBeltContraction M B h P C).dual.dual := (RotationMap.dual_dual _).symm
      _ = D.map.dual := congrArg (fun N => N.dual) heq

end CircularBeltRightDualityConclusion


section Tutte91Conclusion

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 1)) (h : IsCircularBelt M B)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)
variable [Fintype (RestrictedEdge (fun e => e ∈ Pᶜ))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ Pᶜ))]

theorem tutte91_circularBeltDuality
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M)
    (hs : LeftBeltCuttingSpec M B P C) :
    ∃ (R : Cutting M Pᶜ) (Lstar : Cutting M.dual P) (Rstar : Cutting M.dual Pᶜ),
      LeftBeltCuttingSpec M (beltInverse M B) Pᶜ R ∧
      LeftBeltCuttingSpec M.dual (circularBeltDual M B h) P Lstar ∧
      LeftBeltCuttingSpec M.dual (beltInverse M.dual (circularBeltDual M B h)) Pᶜ Rstar ∧
      Function.Injective (cuttingVertexProjection M P C) ∧
      Function.Injective (cuttingVertexProjection M Pᶜ R) ∧
      Function.Injective (cuttingVertexProjection M.dual P Lstar) ∧
      Function.Injective (cuttingVertexProjection M.dual Pᶜ Rstar) ∧
      C.map = restrictedMap M (fun e => e ∈ P) ∧
      R.map = restrictedMap M (fun e => e ∈ Pᶜ) ∧
      Lstar.map = restrictedMap M.dual (fun e => e ∈ P) ∧
      Rstar.map = restrictedMap M.dual (fun e => e ∈ Pᶜ) ∧
      (leftBeltContraction M B (circularBelt_admissible M B h) P C).dual = Lstar.map ∧
      (rightBeltContraction M B h Pᶜ R).dual = Rstar.map ∧
      Disjoint P Pᶜ ∧ P ∪ Pᶜ = Set.univ := by
  obtain ⟨R, hr⟩ := circularBelt_rightCutting_exists M B h P C hm hp hs
  obtain ⟨Lstar, hl, hil, hml, hdl, _⟩ := tutte91_leftDuality M B h P C hm hp hs
  obtain ⟨Rstar, ht, hir, hmr, hdr, _⟩ := tutte91_rightDuality M B h Pᶜ R hm hp hr
  obtain ⟨_, hic, hiR, hmc, hmR, hd, hu⟩ :=
    circularBelt_complementaryCuttings M B h P C Pᶜ R hm hs hr
  exact ⟨R, Lstar, Rstar, hr, hl, ht, hic, hiR, hil, hir,
    hmc, hmR, hml, hmr, hdl, hdr, hd, hu⟩

end Tutte91Conclusion


section Tutte91GlobalExistence

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {n : ℕ} (B : Belt M (n + 1)) (h : IsCircularBelt M B)

theorem tutte91_circularBeltDuality_exists
    (hm : M.DartConnected) (hp : CombinatoriallyPlanar M) :
    ∃ (P : Set E)
      (fp : Fintype (RestrictedEdge (fun e => e ∈ P)))
      (dp : DecidableEq (RestrictedEdge (fun e => e ∈ P)))
      (fc : Fintype (RestrictedEdge (fun e => e ∈ Pᶜ)))
      (dc : DecidableEq (RestrictedEdge (fun e => e ∈ Pᶜ)))
      (C : @Cutting E _ _ M P fp dp)
      (R : @Cutting E _ _ M Pᶜ fc dc)
      (Lstar : @Cutting E _ _ M.dual P fp dp)
      (Rstar : @Cutting E _ _ M.dual Pᶜ fc dc),
      @LeftBeltCuttingSpec E _ _ M (n + 1) B P fp dp C ∧
      @LeftBeltCuttingSpec E _ _ M (n + 1) (beltInverse M B) Pᶜ fc dc R ∧
      @LeftBeltCuttingSpec E _ _ M.dual (n + 1) (circularBeltDual M B h) P fp dp Lstar ∧
      @LeftBeltCuttingSpec E _ _ M.dual (n + 1)
        (beltInverse M.dual (circularBeltDual M B h)) Pᶜ fc dc Rstar ∧
      (let := fp; let := dp; let := fc; let := dc;
        Function.Injective (cuttingVertexProjection M P C) ∧
        Function.Injective (cuttingVertexProjection M Pᶜ R) ∧
        Function.Injective (cuttingVertexProjection M.dual P Lstar) ∧
        Function.Injective (cuttingVertexProjection M.dual Pᶜ Rstar) ∧
        C.map = restrictedMap M (fun e => e ∈ P) ∧
        R.map = restrictedMap M (fun e => e ∈ Pᶜ) ∧
        Lstar.map = restrictedMap M.dual (fun e => e ∈ P) ∧
        Rstar.map = restrictedMap M.dual (fun e => e ∈ Pᶜ) ∧
        (leftBeltContraction M B (circularBelt_admissible M B h) P C).dual = Lstar.map ∧
        (rightBeltContraction M B h Pᶜ R).dual = Rstar.map ∧
        Disjoint P Pᶜ ∧ P ∪ Pᶜ = Set.univ) := by
  classical
  obtain ⟨P, fp, dp, C, hs⟩ := tutte84_leftCutting_exists n M B
    (circularBelt_admissible M B h) hm hp
  let := fp
  let := dp
  let fc : Fintype (RestrictedEdge (fun e => e ∈ Pᶜ)) := Fintype.ofFinite _
  let dc : DecidableEq (RestrictedEdge (fun e => e ∈ Pᶜ)) := Classical.decEq _
  obtain ⟨R, Lstar, Rstar, hr, hl, ht, hrest⟩ :=
    tutte91_circularBeltDuality M B h P C hm hp hs
  exact ⟨P, fp, dp, fc, dc, C, R, Lstar, Rstar, hs, hr, hl, ht, hrest⟩

end Tutte91GlobalExistence

end Theorie.Reseaux
