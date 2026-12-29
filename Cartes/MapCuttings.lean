import Cartes.MapSubmaps

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section TutteSectors

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

noncomputable def tutteSector (a b : Dart E)
    (h : M.rotation.SameCycle a b) : List (Dart E) :=
  if a = b then orbitList M.rotation (M.rotation a)
  else (sectorBetween M.rotation a b h).map M.rotation

theorem tutteSector_self (a : Dart E)
    (h : M.rotation.SameCycle a a) :
    tutteSector M a a h = orbitList M.rotation (M.rotation a) := by
  simp [tutteSector]

theorem tutteSector_of_ne (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    tutteSector M a b h = (sectorBetween M.rotation a b h).map M.rotation := by
  simp [tutteSector, hab]

theorem tutteSector_nonempty (a b : Dart E)
    (h : M.rotation.SameCycle a b) : tutteSector M a b h ≠ [] := by
  by_cases hab : a = b
  · subst b
    rw [tutteSector_self]
    intro he
    have hp := orbitList_length_pos M.rotation (M.rotation a)
    rw [he] at hp
    simp at hp
  · rw [tutteSector_of_ne M a b h hab]
    intro he
    exact sectorBetween_nonempty M.rotation a b h hab (List.map_eq_nil_iff.mp he)

def tutteSectorSupport (a b : Dart E)
    (h : M.rotation.SameCycle a b) : Set (Dart E) :=
  {d | d ∈ tutteSector M a b h}

theorem tutteSectorSupport_self (a : Dart E)
    (h : M.rotation.SameCycle a a) :
    tutteSectorSupport M a a h = vertexSupport M (M.vertexOf a) := by
  ext d
  change d ∈ tutteSector M a a h ↔ M.vertexOf d = M.vertexOf a
  rw [tutteSector_self, mem_orbitList_iff, RotationMap.vertexOf_eq_iff]
  constructor
  · intro hd
    exact hd.symm.trans ((M.vertexOf_eq_iff _ _).mp (M.vertexOf_rotation a))
  · intro hd
    exact ((M.vertexOf_eq_iff _ _).mp (M.vertexOf_rotation a)).trans hd.symm

end TutteSectors


section TutteSectorSplitting

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem tutteSectorSupport_subset_vertex (a b : Dart E)
    (h : M.rotation.SameCycle a b) :
    tutteSectorSupport M a b h ⊆ vertexSupport M (M.vertexOf a) := by
  by_cases hab : a = b
  · subst b
    rw [tutteSectorSupport_self]
  · intro d hd
    change d ∈ tutteSector M a b h at hd
    rw [tutteSector_of_ne M a b h hab, List.mem_map] at hd
    obtain ⟨x, hx, rfl⟩ := hd
    have hm : x ∈ orbitList M.rotation a := by
      rw [← sectorBetween_partition M.rotation a b h, List.mem_append]
      exact Or.inl hx
    change M.vertexOf (M.rotation x) = M.vertexOf a
    rw [RotationMap.vertexOf_rotation]
    exact (M.vertexOf_eq_iff _ _).mpr ((mem_orbitList_iff M.rotation a x).mp hm).symm

theorem tutteSectorSupport_opposite_disjoint (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    Disjoint (tutteSectorSupport M a b h) (tutteSectorSupport M b a h.symm) := by
  rw [Set.disjoint_left]
  intro d hd he
  change d ∈ tutteSector M a b h at hd
  change d ∈ tutteSector M b a h.symm at he
  rw [tutteSector_of_ne M a b h hab, List.mem_map] at hd
  rw [tutteSector_of_ne M b a h.symm hab.symm, List.mem_map] at he
  obtain ⟨x, hx, hxd⟩ := hd
  obtain ⟨y, hy, hyd⟩ := he
  have hxy : x = y := M.rotation.injective (hxd.trans hyd.symm)
  subst y
  exact oppositeSectors_disjoint M.rotation a b h hab hx hy

theorem tutteSectorSupport_opposite_union (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    tutteSectorSupport M a b h ∪ tutteSectorSupport M b a h.symm =
      vertexSupport M (M.vertexOf a) := by
  apply Set.Subset.antisymm
  · apply Set.union_subset
    · exact tutteSectorSupport_subset_vertex M a b h
    · rw [(M.vertexOf_eq_iff a b).mpr h]
      exact tutteSectorSupport_subset_vertex M b a h.symm
  · intro d hd
    let x := M.rotation.symm d
    have hx : M.rotation x = d := M.rotation.apply_symm_apply d
    have hv : M.vertexOf x = M.vertexOf a := by
      rw [← M.vertexOf_rotation x, hx]
      exact hd
    have hm := (mem_orbitList_iff M.rotation a x).mpr ((M.vertexOf_eq_iff _ _).mp hv.symm)
    rw [← oppositeSectors_partition M.rotation a b h hab, List.mem_append] at hm
    rcases hm with hm | hm
    · left
      change d ∈ tutteSector M a b h
      rw [tutteSector_of_ne M a b h hab, List.mem_map]
      exact ⟨x, hm, hx⟩
    · right
      change d ∈ tutteSector M b a h.symm
      rw [tutteSector_of_ne M b a h.symm hab.symm, List.mem_map]
      exact ⟨x, hm, hx⟩

theorem tutteSectorSupport_split_membership (a b d : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b)
    (hd : M.vertexOf d = M.vertexOf a) :
    d ∈ tutteSectorSupport M a b h ↔
      (vertexSwitch M a b).vertexOf b = (vertexSwitch M a b).vertexOf d := by
  let x := M.rotation.symm d
  have hx : M.rotation x = d := M.rotation.apply_symm_apply d
  have hv : M.vertexOf x = M.vertexOf a := by
    rw [← M.vertexOf_rotation x, hx]
    exact hd
  have hc : M.rotation.SameCycle a x := (M.vertexOf_eq_iff _ _).mp hv.symm
  have hs := (vertexSwitch_split_sector_vertices M a b x hab h hc).1
  rw [hx] at hs
  change d ∈ tutteSector M a b h ↔ _
  rw [tutteSector_of_ne M a b h hab, List.mem_map, hs]
  constructor
  · rintro ⟨y, hy, hyd⟩
    have he : y = x := M.rotation.injective (hyd.trans hx.symm)
    exact he ▸ hy
  · intro hm
    exact ⟨x, hm, hx⟩

end TutteSectorSplitting


section CuttingDefinition

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

def IsTutteSectorCycle (L : List (Dart E)) : Prop :=
  ∃ (a b : Dart E) (h : M.rotation.SameCycle a b) (k : ℕ),
    L = (tutteSector M a b h).rotate k

def IsProperTutteSectorCycle (L : List (Dart E)) : Prop :=
  ∃ (a b : Dart E) (h : M.rotation.SameCycle a b) (k : ℕ),
    a ≠ b ∧ L = (tutteSector M a b h).rotate k

theorem properTutteSectorCycle_is_sector (L : List (Dart E))
    (h : IsProperTutteSectorCycle M L) : IsTutteSectorCycle M L := by
  obtain ⟨a, b, hab, k, _, he⟩ := h
  exact ⟨a, b, hab, k, he⟩

theorem tutteSectorCycle_nonempty (L : List (Dart E))
    (h : IsTutteSectorCycle M L) : L ≠ [] := by
  obtain ⟨a, b, hab, k, rfl⟩ := h
  intro he
  have hl := congrArg List.length he
  rw [List.length_rotate, List.length_nil] at hl
  exact tutteSector_nonempty M a b hab (List.length_eq_zero_iff.mp hl)

def IsCuttingRotation (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
    [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
    (C : RotationMap (RestrictedEdge (fun e => e ∈ P))) : Prop :=
  ∀ d : Dart (RestrictedEdge (fun e => e ∈ P)),
    IsTutteSectorCycle M ((orbitList C.rotation d).map (restrictedDartInclusion (fun e => e ∈ P)))

structure Cutting (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
    [DecidableEq (RestrictedEdge (fun e => e ∈ P))] where
  map : RotationMap (RestrictedEdge (fun e => e ∈ P))
  connected : map.DartConnected
  sectorCycles : IsCuttingRotation M P map

end CuttingDefinition


section CuttingVertexProjection

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
  [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem tutteSectorCycle_same_vertex (L : List (Dart E))
    (h : IsTutteSectorCycle M L) {d e : Dart E}
    (hd : d ∈ L) (he : e ∈ L) : M.vertexOf d = M.vertexOf e := by
  obtain ⟨a, b, hab, k, rfl⟩ := h
  have hdS : d ∈ tutteSectorSupport M a b hab := by
    change d ∈ tutteSector M a b hab
    simpa only [List.mem_rotate] using hd
  have heS : e ∈ tutteSectorSupport M a b hab := by
    change e ∈ tutteSector M a b hab
    simpa only [List.mem_rotate] using he
  have hdv := tutteSectorSupport_subset_vertex M a b hab hdS
  have hev := tutteSectorSupport_subset_vertex M a b hab heS
  exact hdv.trans hev.symm

theorem cutting_vertex_refines {d e : Dart (RestrictedEdge (fun e => e ∈ P))}
    (h : C.map.vertexOf d = C.map.vertexOf e) :
    M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) =
      M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) e) := by
  apply tutteSectorCycle_same_vertex M _ (C.sectorCycles d)
  · exact List.mem_map.mpr ⟨d, orbitList_root_mem C.map.rotation d, rfl⟩
  · exact List.mem_map.mpr ⟨e, (mem_orbitList_iff C.map.rotation d e).mpr
      ((C.map.vertexOf_eq_iff d e).mp h), rfl⟩

def cuttingVertexProjection : C.map.Vertex → M.Vertex :=
  Quotient.lift (fun d => M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d)) (by
    intro d e h
    exact cutting_vertex_refines M P C ((C.map.vertexOf_eq_iff d e).mpr h))

@[simp] theorem cuttingVertexProjection_vertexOf
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    cuttingVertexProjection M P C (C.map.vertexOf d) =
      M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) := rfl

end CuttingVertexProjection


section CuttingInducedSubmap

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
  [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cuttingVertexProjection_range :
    Set.range (cuttingVertexProjection M P C) = M.toNetwork.edgePartVertices P := by
  ext v
  rw [mem_submapVertices_iff]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨d, rfl⟩ := C.map.vertexOf_surjective w
    exact ⟨restrictedDartInclusion (fun e => e ∈ P) d,
      restrictedDartInclusion_mem _ d, hw⟩
  · rintro ⟨d, hd, hv⟩
    let a := (restrictedDartEquiv (fun e => e ∈ P)).symm ⟨d, hd⟩
    have he : restrictedDartInclusion (fun e => e ∈ P) a = d := by
      exact congrArg (fun x : RestrictedDart (fun e => e ∈ P) => x.val)
        ((restrictedDartEquiv (fun e => e ∈ P)).apply_symm_apply ⟨d, hd⟩)
    refine ⟨C.map.vertexOf a, ?_⟩
    rw [cuttingVertexProjection_vertexOf, he, hv]

theorem cutting_vertex_refines_restriction
    {d e : Dart (RestrictedEdge (fun e => e ∈ P))}
    (h : C.map.vertexOf d = C.map.vertexOf e) :
    (restrictedMap M (fun e => e ∈ P)).vertexOf d =
      (restrictedMap M (fun e => e ∈ P)).vertexOf e := by
  apply ((restrictedMap M (fun e => e ∈ P)).vertexOf_eq_iff d e).mpr
  apply (restrictedMap_sameCycle_iff M (fun e => e ∈ P) d e).mpr
  exact (M.vertexOf_eq_iff _ _).mp (cutting_vertex_refines M P C h)

theorem cutting_move_to_restriction_walk
    {d e : Dart (RestrictedEdge (fun e => e ∈ P))}
    (h : C.map.Move d e) :
    (restrictedMap M (fun e => e ∈ P)).Walk d e := by
  rcases h with hr | hr
  · subst e
    apply (restrictedMap M (fun e => e ∈ P)).walk_of_vertexOf_eq
    exact cutting_vertex_refines_restriction M P C (C.map.vertexOf_rotation d).symm
  · subst e
    exact (restrictedMap M (fun e => e ∈ P)).walk_reverse d

theorem cutting_walk_to_restriction_walk
    {d e : Dart (RestrictedEdge (fun e => e ∈ P))}
    (h : C.map.Walk d e) :
    (restrictedMap M (fun e => e ∈ P)).Walk d e :=
  Theorie.RelationalSurgery.walk_map_of_steps id
    (fun _ _ hm => cutting_move_to_restriction_walk M P C hm) h

include C in theorem cutting_inducedSubmap_connected :
    (restrictedMap M (fun e => e ∈ P)).DartConnected := by
  refine ⟨C.connected.1, ?_⟩
  intro d e
  exact cutting_walk_to_restriction_walk M P C (C.connected.2 d e)

end CuttingInducedSubmap


section SectorClosure

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem tutteSector_nodup (a b : Dart E)
    (h : M.rotation.SameCycle a b) :
    (tutteSector M a b h).Nodup := by
  by_cases hab : a = b
  · subst b
    rw [tutteSector_self]
    exact orbitList_nodup M.rotation (M.rotation a)
  · rw [tutteSector_of_ne M a b h hab]
    apply List.Nodup.map M.rotation.injective
    unfold sectorBetween cyclicSector
    exact (orbitList_nodup M.rotation a).take

noncomputable def tutteSectorClosure (a b : Dart E)
    (h : M.rotation.SameCycle a b) : Equiv.Perm (Dart E) :=
  (tutteSector M a b h).formPerm

theorem tutteSectorClosure_rotate (a b : Dart E)
    (h : M.rotation.SameCycle a b) (k : ℕ) :
    ((tutteSector M a b h).rotate k).formPerm =
      tutteSectorClosure M a b h := by
  exact List.formPerm_rotate _ (tutteSector_nodup M a b h) k

theorem tutteSectorClosure_fixes_outside (a b d : Dart E)
    (h : M.rotation.SameCycle a b)
    (hd : d ∉ tutteSectorSupport M a b h) :
    tutteSectorClosure M a b h d = d := by
  exact List.formPerm_apply_of_notMem hd

theorem tutteSectorClosure_preserves (a b d : Dart E)
    (h : M.rotation.SameCycle a b)
    (hd : d ∈ tutteSectorSupport M a b h) :
    tutteSectorClosure M a b h d ∈ tutteSectorSupport M a b h := by
  exact List.formPerm_apply_mem_of_mem hd

theorem tutteSectorCycle_exists_closure (L : List (Dart E))
    (h : IsTutteSectorCycle M L) :
    ∃ (a b : Dart E) (hab : M.rotation.SameCycle a b),
      L.formPerm = tutteSectorClosure M a b hab := by
  obtain ⟨a, b, hab, k, rfl⟩ := h
  exact ⟨a, b, hab, tutteSectorClosure_rotate M a b hab k⟩

end SectorClosure
section CuttingSectorClosure

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
  [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

def cuttingVertexSupport (v : C.map.Vertex) : Set (Dart E) :=
  Set.image (restrictedDartInclusion (fun e => e ∈ P)) (vertexSupport C.map v)

theorem cuttingVertexSupport_eq_orbit (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    cuttingVertexSupport M P C (C.map.vertexOf d) =
      {x | x ∈ (orbitList C.map.rotation d).map (restrictedDartInclusion (fun e => e ∈ P))} := by
  apply Theorie.RelationalSurgery.image_fiber_eq_mapped_list
  intro y
  rw [mem_orbitList_iff]
  exact eq_comm.trans (C.map.vertexOf_eq_iff d y)

theorem cutting_sector_closure (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    ∃ (a b : Dart E) (h : M.rotation.SameCycle a b),
      cuttingVertexSupport M P C (C.map.vertexOf d) = tutteSectorSupport M a b h ∧
      restrictedDartInclusion (fun e => e ∈ P) (C.map.rotation d) =
        tutteSectorClosure M a b h (restrictedDartInclusion (fun e => e ∈ P) d) := by
  obtain ⟨a, b, hab, k, hk⟩ := C.sectorCycles d
  refine ⟨a, b, hab, ?_, ?_⟩
  · rw [cuttingVertexSupport_eq_orbit, hk]
    ext x
    change x ∈ (tutteSector M a b hab).rotate k ↔ x ∈ tutteSector M a b hab
    exact List.mem_rotate
  · have he := mappedOrbitList_formPerm_apply C.map.rotation
      (restrictedDartInclusion (fun e => e ∈ P))
      (restrictedDartInclusion_injective (fun e => e ∈ P)) d
    rw [hk, tutteSectorClosure_rotate M a b hab k] at he
    exact he.symm

end CuttingSectorClosure
section SectorSuccessors

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem tutteSector_getElem_succ (a b : Dart E)
    (h : M.rotation.SameCycle a b) (n : ℕ)
    (hn : n + 1 < (tutteSector M a b h).length) :
    M.rotation ((tutteSector M a b h)[n]) =
      (tutteSector M a b h)[n + 1] := by
  by_cases hab : a = b
  · subst b
    simp only [tutteSector_self] at hn ⊢
    rw [orbitList_getElem, orbitList_getElem, pow_succ', Equiv.Perm.mul_apply]
  · simp only [tutteSector, ite_eq_right hab, sectorBetween, cyclicSector,
      List.length_map, List.length_take] at hn
    simp only [tutteSector, ite_eq_right hab, sectorBetween, cyclicSector,
      List.getElem_map, List.getElem_take]
    rw [orbitList_getElem, orbitList_getElem, pow_succ', Equiv.Perm.mul_apply]

theorem tutteSectorClosure_agrees_internal (a b : Dart E)
    (h : M.rotation.SameCycle a b) (n : ℕ)
    (hn : n + 1 < (tutteSector M a b h).length) :
    tutteSectorClosure M a b h ((tutteSector M a b h)[n]) =
      M.rotation ((tutteSector M a b h)[n]) := by
  unfold tutteSectorClosure
  rw [List.formPerm_apply_lt_getElem _ (tutteSector_nodup M a b h) n hn]
  exact (tutteSector_getElem_succ M a b h n hn).symm

theorem tutteSectorClosure_unique_divergence (a b : Dart E)
    (h : M.rotation.SameCycle a b) {x y : Dart E}
    (hx : x ∈ tutteSector M a b h) (hy : y ∈ tutteSector M a b h)
    (hxd : M.rotation x ≠ tutteSectorClosure M a b h x)
    (hyd : M.rotation y ≠ tutteSectorClosure M a b h y) : x = y := by
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
  have hil : i + 1 = (tutteSector M a b h).length := by
    by_contra he
    have hh : i + 1 < (tutteSector M a b h).length := by omega
    apply hxd
    rw [← hix]
    exact (tutteSectorClosure_agrees_internal M a b h i hh).symm
  have hjl : j + 1 = (tutteSector M a b h).length := by
    by_contra he
    have hh : j + 1 < (tutteSector M a b h).length := by omega
    apply hyd
    rw [← hjy]
    exact (tutteSectorClosure_agrees_internal M a b h j hh).symm
  have hij : i = j := by omega
  subst j
  exact hix.symm.trans hjy

end SectorSuccessors
section CuttingClosureExtension

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_sector_closure_on_vertex
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    ∃ (a b : Dart E) (h : M.rotation.SameCycle a b),
      cuttingVertexSupport M P C (C.map.vertexOf d) = tutteSectorSupport M a b h ∧
      ∀ e : Dart (RestrictedEdge (fun e => e ∈ P)),
        C.map.vertexOf d = C.map.vertexOf e →
        restrictedDartInclusion (fun x => x ∈ P) (C.map.rotation e) =
          tutteSectorClosure M a b h (restrictedDartInclusion (fun x => x ∈ P) e) := by
  obtain ⟨a, b, hab, k, hk⟩ := C.sectorCycles d
  refine ⟨a, b, hab, ?_, ?_⟩
  · rw [cuttingVertexSupport_eq_orbit, hk]
    ext x
    change x ∈ (tutteSector M a b hab).rotate k ↔ x ∈ tutteSector M a b hab
    simp
  · intro e he
    have hc := (C.map.vertexOf_eq_iff d e).mp he
    have hp := mappedOrbitList_formPerm_apply_of_sameCycle C.map.rotation
      (restrictedDartInclusion (fun x => x ∈ P))
      (restrictedDartInclusion_injective (fun x => x ∈ P)) d e hc
    rw [hk, tutteSectorClosure_rotate M a b hab k] at hp
    exact hp.symm

end CuttingClosureExtension


section CuttingReconstruction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_agreement_implies_restricted_agreement
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (h : M.rotation (restrictedDartInclusion (fun e => e ∈ P) d) =
      restrictedDartInclusion (fun e => e ∈ P) (C.map.rotation d)) :
    (restrictedMap M (fun e => e ∈ P)).rotation d = C.map.rotation d := by
  have hm : (M.rotation (restrictedDartInclusion (fun e => e ∈ P) d)).1 ∈ P := by
    rw [h]
    exact restrictedDartInclusion_mem (fun e => e ∈ P) (C.map.rotation d)
  have ht := restrictedMap_rotation_transport M (fun e => e ∈ P) d
  have he := congrArg Subtype.val ht
  change restrictedDartInclusion (fun e => e ∈ P)
    ((restrictedMap M (fun e => e ∈ P)).rotation d) = _ at he
  apply restrictedDartInclusion_injective (fun e => e ∈ P)
  rw [he]
  exact (inducedPerm_eq_apply M.rotation (fun x => x.1 ∈ P)
    (restrictedDartEquiv (fun e => e ∈ P) d) hm).trans h

theorem cutting_uniqueOrbitExit :
    HasUniqueOrbitExit (restrictedMap M (fun e => e ∈ P)).rotation C.map.rotation := by
  intro d e hde hd he
  have hv := (C.map.vertexOf_eq_iff d e).mpr hde
  obtain ⟨a, b, hab, hs, hc⟩ := cutting_sector_closure_on_vertex M P C d
  have hmd : restrictedDartInclusion (fun x => x ∈ P) d ∈ tutteSector M a b hab := by
    have hm : restrictedDartInclusion (fun x => x ∈ P) d ∈
        cuttingVertexSupport M P C (C.map.vertexOf d) := ⟨d, rfl, rfl⟩
    rw [hs] at hm
    exact hm
  have hme : restrictedDartInclusion (fun x => x ∈ P) e ∈ tutteSector M a b hab := by
    have hm : restrictedDartInclusion (fun x => x ∈ P) e ∈
        cuttingVertexSupport M P C (C.map.vertexOf d) := ⟨e, hv.symm, rfl⟩
    rw [hs] at hm
    exact hm
  apply restrictedDartInclusion_injective (fun x => x ∈ P)
  apply tutteSectorClosure_unique_divergence M a b hab hmd hme
  · intro hh
    apply hd
    apply cutting_agreement_implies_restricted_agreement M P C d
    exact hh.trans (hc d rfl).symm
  · intro hh
    apply he
    apply cutting_agreement_implies_restricted_agreement M P C e
    exact hh.trans (hc e hv).symm

theorem cutting_vertexSplitSequence :
    VertexSplitSequence (restrictedMap M (fun e => e ∈ P)) C.map :=
  vertexSplitSequence_of_uniqueOrbitExit _ _ (cutting_uniqueOrbitExit M P C)

end CuttingReconstruction


section CuttingPlanarity

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_genus_le_induced :
    combinatorialGenus C.map ≤
      combinatorialGenus (restrictedMap M (fun e => e ∈ P)) :=
  (cutting_vertexSplitSequence M P C).genus_le

theorem cutting_genus_le :
    combinatorialGenus C.map ≤ combinatorialGenus M :=
  (cutting_genus_le_induced M P C).trans
    (combinatorialGenus_restricted_le M (fun e => e ∈ P))

theorem cutting_euler_ge_induced :
    (restrictedMap M (fun e => e ∈ P)).eulerCharacteristic ≤
      C.map.eulerCharacteristic :=
  (cutting_vertexSplitSequence M P C).euler_mono_of_connected
    (cutting_inducedSubmap_connected M P C) C.connected

theorem cutting_euler_ge (hm : M.DartConnected) :
    M.eulerCharacteristic ≤ C.map.eulerCharacteristic :=
  (connectedSubmap_euler_mono M (fun e => e ∈ P) hm
    (cutting_inducedSubmap_connected M P C)).trans
      (cutting_euler_ge_induced M P C)

theorem cutting_planar (hm : CombinatoriallyPlanar M) :
    CombinatoriallyPlanar C.map := by
  change combinatorialGenus M = 0 at hm
  change combinatorialGenus C.map = 0
  exact Nat.eq_zero_of_le_zero (hm ▸ cutting_genus_le M P C)

end CuttingPlanarity


section CuttingOuterVertices

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cuttingVertexSupport_subset_ambient (v : C.map.Vertex) :
    cuttingVertexSupport M P C v ⊆
      vertexSupport M (cuttingVertexProjection M P C v) := by
  rintro x ⟨d, hd, rfl⟩
  change M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) =
    cuttingVertexProjection M P C v
  rw [← hd, cuttingVertexProjection_vertexOf]

theorem cuttingVertexSupport_subset_retained (v : C.map.Vertex) :
    cuttingVertexSupport M P C v ⊆ {d : Dart E | d.1 ∈ P} := by
  rintro x ⟨d, _, rfl⟩
  exact restrictedDartInclusion_mem (fun e => e ∈ P) d

def cuttingOuterVertices : Set C.map.Vertex :=
  {v | cuttingVertexSupport M P C v ≠
    vertexSupport M (cuttingVertexProjection M P C v)}

def cuttingOuterVertexSupports : Set (Set (Dart E)) :=
  Set.image (cuttingVertexSupport M P C) (cuttingOuterVertices M P C)

theorem cuttingVertexSupport_disjoint {v w : C.map.Vertex} (h : v ≠ w) :
    Disjoint (cuttingVertexSupport M P C v) (cuttingVertexSupport M P C w) :=
  Theorie.RelationalSurgery.image_fibers_disjoint
    (restrictedDartInclusion (fun e => e ∈ P)) C.map.vertexOf
    (restrictedDartInclusion_injective (fun e => e ∈ P)) h

theorem cuttingVertex_outer_of_attachment (v : C.map.Vertex)
    (h : cuttingVertexProjection M P C v ∈ M.toNetwork.edgePartBoundary P) :
    v ∈ cuttingOuterVertices M P C := by
  obtain ⟨_, d, hd, hv⟩ := (mem_attachmentVertices_iff M P _).mp h
  intro he
  have hm : d ∈ cuttingVertexSupport M P C v := by
    rw [he]
    exact hv
  exact hd (cuttingVertexSupport_subset_retained M P C v hm)

end CuttingOuterVertices


section CuttingOuterRecovery

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

def recoveredOuterDarts (S : Set (Set (Dart E))) : Set (Dart E) :=
  {d | (∃ T ∈ S, d ∈ T) ∧
    ∃ x : Dart E, M.vertexOf x = M.vertexOf d ∧ ∀ T ∈ S, x ∉ T}

variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cuttingOuterSupport_mem_retained {T : Set (Dart E)}
    (hT : T ∈ cuttingOuterVertexSupports M P C) {d : Dart E}
    (hd : d ∈ T) : d.1 ∈ P := by
  obtain ⟨v, _, rfl⟩ := hT
  exact cuttingVertexSupport_subset_retained M P C v hd

theorem cuttingOuterSupport_cover_attachment
    (d : Dart E) (hd : d.1 ∈ P)
    (hv : M.vertexOf d ∈ M.toNetwork.edgePartBoundary P) :
    ∃ T ∈ cuttingOuterVertexSupports M P C, d ∈ T := by
  let e : Dart (RestrictedEdge (fun x => x ∈ P)) := (⟨d.1, hd⟩, d.2)
  have he : restrictedDartInclusion (fun x => x ∈ P) e = d := by
    cases d
    rfl
  have ha : cuttingVertexProjection M P C (C.map.vertexOf e) ∈
      M.toNetwork.edgePartBoundary P := by
    rw [cuttingVertexProjection_vertexOf, he]
    exact hv
  refine ⟨cuttingVertexSupport M P C (C.map.vertexOf e), ?_, ?_⟩
  · exact ⟨C.map.vertexOf e, cuttingVertex_outer_of_attachment M P C _ ha, rfl⟩
  · exact ⟨e, rfl, he⟩

theorem outerDarts_subset_recovered :
    outerDarts M P ⊆ recoveredOuterDarts M (cuttingOuterVertexSupports M P C) := by
  intro d hd
  change d.1 ∈ P ∧ M.vertexOf d ∈ M.toNetwork.edgePartBoundary P at hd
  obtain ⟨_, x, hx, hv⟩ := (mem_attachmentVertices_iff M P _).mp hd.2
  refine ⟨cuttingOuterSupport_cover_attachment M P C d hd.1 hd.2, x, hv, ?_⟩
  intro T hT hm
  exact hx (cuttingOuterSupport_mem_retained M P C hT hm)

end CuttingOuterRecovery


section CuttingOuterRecoveryExact

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_outer_of_same_projection {v w : C.map.Vertex}
    (hv : v ∈ cuttingOuterVertices M P C)
    (hp : cuttingVertexProjection M P C v = cuttingVertexProjection M P C w) :
    w ∈ cuttingOuterVertices M P C := by
  by_contra hw
  have he : cuttingVertexSupport M P C w =
      vertexSupport M (cuttingVertexProjection M P C w) := by
    by_contra hn
    exact hw hn
  obtain ⟨d, hd⟩ := C.map.vertexOf_surjective v
  have hm : restrictedDartInclusion (fun e => e ∈ P) d ∈
      cuttingVertexSupport M P C v := ⟨d, hd, rfl⟩
  have hn : restrictedDartInclusion (fun e => e ∈ P) d ∈
      cuttingVertexSupport M P C w := by
    rw [he, ← hp]
    exact cuttingVertexSupport_subset_ambient M P C v hm
  by_cases hvw : v = w
  · exact hw (hvw ▸ hv)
  · exact (Set.disjoint_left.mp (cuttingVertexSupport_disjoint M P C hvw)) hm hn

theorem recovered_subset_outerDarts :
    recoveredOuterDarts M (cuttingOuterVertexSupports M P C) ⊆ outerDarts M P := by
  intro d hd
  obtain ⟨⟨T, hT, hdT⟩, x, hxv, hx⟩ := hd
  have hdp := cuttingOuterSupport_mem_retained M P C hT hdT
  have hxp : x.1 ∉ P := by
    intro hxr
    obtain ⟨v, hv, hvs⟩ := hT
    have hdv : d ∈ cuttingVertexSupport M P C v := by
      rw [hvs]
      exact hdT
    let e : Dart (RestrictedEdge (fun z => z ∈ P)) := (⟨x.1, hxr⟩, x.2)
    have he : restrictedDartInclusion (fun z => z ∈ P) e = x := by
      cases x
      rfl
    have hp : cuttingVertexProjection M P C v =
        cuttingVertexProjection M P C (C.map.vertexOf e) := by
      rw [cuttingVertexProjection_vertexOf, he, hxv]
      exact (cuttingVertexSupport_subset_ambient M P C v hdv).symm
    have hw := cutting_outer_of_same_projection M P C hv hp
    apply hx (cuttingVertexSupport M P C (C.map.vertexOf e))
      ⟨C.map.vertexOf e, hw, rfl⟩
    exact ⟨e, rfl, he⟩
  change d.1 ∈ P ∧ M.vertexOf d ∈ M.toNetwork.edgePartBoundary P
  exact ⟨hdp, (mem_attachmentVertices_iff M P _).mpr
    ⟨⟨d, hdp, rfl⟩, ⟨x, hxp, hxv⟩⟩⟩

theorem recoveredOuterDarts_eq :
    recoveredOuterDarts M (cuttingOuterVertexSupports M P C) = outerDarts M P :=
  Set.Subset.antisymm (recovered_subset_outerDarts M P C)
    (outerDarts_subset_recovered M P C)

end CuttingOuterRecoveryExact


section CuttingEdgeUniqueness

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P Q : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable [Fintype (RestrictedEdge (fun e => e ∈ Q))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ Q))]
variable (C : Cutting M P) (D : Cutting M Q)

include C in theorem cutting_retained_nonempty : P.Nonempty := by
  obtain ⟨e⟩ := C.connected.1
  exact ⟨e.val, e.property⟩

theorem cutting_retained_eq_of_outerSupports_eq
    (hm : M.DartConnected)
    (h : cuttingOuterVertexSupports M P C = cuttingOuterVertexSupports M Q D) :
    P = Q := by
  apply submap_eq_of_outerDarts_eq M hm
    (cutting_retained_nonempty M P C) (cutting_retained_nonempty M Q D)
  rw [← recoveredOuterDarts_eq M P C, ← recoveredOuterDarts_eq M Q D, h]

end CuttingEdgeUniqueness


section CuttingVertexUniqueness

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C D : Cutting M P)

theorem cutting_support_eq_of_mem {v w : C.map.Vertex} {x : Dart E}
    (hv : x ∈ cuttingVertexSupport M P C v)
    (hw : x ∈ cuttingVertexSupport M P C w) :
    cuttingVertexSupport M P C v = cuttingVertexSupport M P C w := by
  have he := Theorie.RelationalSurgery.image_fiber_labels_eq_of_mem
    (restrictedDartInclusion (fun e => e ∈ P)) C.map.vertexOf
    (restrictedDartInclusion_injective (fun e => e ∈ P)) hv hw
  rw [he]

theorem cutting_outer_support_transfer
    (h : cuttingOuterVertexSupports M P C = cuttingOuterVertexSupports M P D)
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∈ cuttingOuterVertices M P C) :
    cuttingVertexSupport M P C (C.map.vertexOf d) =
      cuttingVertexSupport M P D (D.map.vertexOf d) := by
  have hm : cuttingVertexSupport M P C (C.map.vertexOf d) ∈
      cuttingOuterVertexSupports M P D := by
    rw [← h]
    exact ⟨C.map.vertexOf d, hd, rfl⟩
  obtain ⟨w, _, hw⟩ := hm
  rw [← hw]
  apply cutting_support_eq_of_mem M P D
    (x := restrictedDartInclusion (fun e => e ∈ P) d)
  · rw [hw]
    exact ⟨d, rfl, rfl⟩
  · exact ⟨d, rfl, rfl⟩

theorem cutting_all_supports_eq
    (h : cuttingOuterVertexSupports M P C = cuttingOuterVertexSupports M P D)
    (d : Dart (RestrictedEdge (fun e => e ∈ P))) :
    cuttingVertexSupport M P C (C.map.vertexOf d) =
      cuttingVertexSupport M P D (D.map.vertexOf d) := by
  by_cases hc : C.map.vertexOf d ∈ cuttingOuterVertices M P C
  · exact cutting_outer_support_transfer M P C D h d hc
  · by_cases hd : D.map.vertexOf d ∈ cuttingOuterVertices M P D
    · exact (cutting_outer_support_transfer M P D C h.symm d hd).symm
    · have hC : cuttingVertexSupport M P C (C.map.vertexOf d) =
          vertexSupport M (cuttingVertexProjection M P C (C.map.vertexOf d)) := by
        by_contra hn
        exact hc hn
      have hD : cuttingVertexSupport M P D (D.map.vertexOf d) =
          vertexSupport M (cuttingVertexProjection M P D (D.map.vertexOf d)) := by
        by_contra hn
        exact hd hn
      rw [hC, hD, cuttingVertexProjection_vertexOf, cuttingVertexProjection_vertexOf]

end CuttingVertexUniqueness
section CuttingRotationUniqueness

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C D : Cutting M P)

theorem cutting_sameCycle_iff_of_outerSupports_eq
    (h : cuttingOuterVertexSupports M P C = cuttingOuterVertexSupports M P D)
    (d e : Dart (RestrictedEdge (fun x => x ∈ P))) :
    C.map.rotation.SameCycle d e ↔ D.map.rotation.SameCycle d e := by
  rw [← C.map.vertexOf_eq_iff, ← D.map.vertexOf_eq_iff]
  have hs := cutting_all_supports_eq M P C D h d
  constructor
  · intro he
    have hm : restrictedDartInclusion (fun x => x ∈ P) e ∈
        cuttingVertexSupport M P C (C.map.vertexOf d) := ⟨e, he.symm, rfl⟩
    rw [hs] at hm
    obtain ⟨f, hf, hfe⟩ := hm
    have heq := restrictedDartInclusion_injective (fun x => x ∈ P) hfe
    subst f
    exact hf.symm
  · intro he
    have hm : restrictedDartInclusion (fun x => x ∈ P) e ∈
        cuttingVertexSupport M P D (D.map.vertexOf d) := ⟨e, he.symm, rfl⟩
    rw [← hs] at hm
    obtain ⟨f, hf, hfe⟩ := hm
    have heq := restrictedDartInclusion_injective (fun x => x ∈ P) hfe
    subst f
    exact hf.symm

theorem cutting_rotation_eq_of_outerSupports_eq
    (h : cuttingOuterVertexSupports M P C = cuttingOuterVertexSupports M P D) :
    C.map.rotation = D.map.rotation :=
  uniqueOrbitExit_perm_eq (restrictedMap M (fun e => e ∈ P)).rotation
    C.map.rotation D.map.rotation (cutting_uniqueOrbitExit M P C)
    (cutting_uniqueOrbitExit M P D)
    (cutting_sameCycle_iff_of_outerSupports_eq M P C D h)

theorem cutting_map_eq_of_outerSupports_eq
    (h : cuttingOuterVertexSupports M P C = cuttingOuterVertexSupports M P D) :
    C.map = D.map := by
  have he := cutting_rotation_eq_of_outerSupports_eq M P C D h
  generalize C.map = X at he ⊢
  generalize D.map = Y at he ⊢
  cases X
  cases Y
  congr

end CuttingRotationUniqueness


section CuttingUniqueness

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [fp : Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [dp : DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

def cuttingRotationGraph : Set (Dart E × Dart E) :=
  Theorie.RelationalSurgery.transportedFunctionGraph
    (restrictedDartInclusion (fun e => e ∈ P)) C.map.rotation
variable (Q : Set E) [fq : Fintype (RestrictedEdge (fun e => e ∈ Q))]
variable [dq : DecidableEq (RestrictedEdge (fun e => e ∈ Q))]
variable (D : Cutting M Q)

theorem cutting_unique_of_outerSupports_eq
    (hm : M.DartConnected)
    (h : cuttingOuterVertexSupports M P C = cuttingOuterVertexSupports M Q D) :
    P = Q ∧ cuttingRotationGraph M P C = cuttingRotationGraph M Q D := by
  have hp := cutting_retained_eq_of_outerSupports_eq M P Q C D hm h
  refine ⟨hp, ?_⟩
  subst Q
  have hf : fp = fq := Subsingleton.elim _ _
  have hd : dp = dq := Subsingleton.elim _ _
  subst fq
  subst dq
  have he := cutting_map_eq_of_outerSupports_eq M P C D h
  unfold cuttingRotationGraph
  rw [he]

end CuttingUniqueness

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits
universe u

section CuttingInteriorCriterion

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_support_mem_outerSupports_of_outer
    (v : C.map.Vertex) (hv : v ∈ cuttingOuterVertices M P C) :
    cuttingVertexSupport M P C v ∈ cuttingOuterVertexSupports M P C := by
  exact ⟨v, hv, rfl⟩

theorem cutting_vertexSupport_eq_ambient_of_not_outerSupport
    (v : C.map.Vertex)
    (hv : cuttingVertexSupport M P C v ∉ cuttingOuterVertexSupports M P C) :
    cuttingVertexSupport M P C v = vertexSupport M (cuttingVertexProjection M P C v) := by
  by_contra hn
  apply hv
  exact cutting_support_mem_outerSupports_of_outer M P C v hn

theorem cutting_vertexSupport_nonempty (v : C.map.Vertex) :
    (cuttingVertexSupport M P C v).Nonempty := by
  obtain ⟨d, hd⟩ := C.map.vertexOf_surjective v
  refine ⟨restrictedDartInclusion (fun e => e ∈ P) d, ?_⟩
  change restrictedDartInclusion (fun e => e ∈ P) d ∈
    Set.image (restrictedDartInclusion (fun e => e ∈ P)) (vertexSupport C.map v)
  exact ⟨d, hd, rfl⟩

theorem cutting_vertexSupport_eq_ambient_of_disjoint_outerSupports
    (v : C.map.Vertex)
    (hv : ∀ S ∈ cuttingOuterVertexSupports M P C,
      Disjoint (cuttingVertexSupport M P C v) S) :
    cuttingVertexSupport M P C v = vertexSupport M (cuttingVertexProjection M P C v) := by
  apply cutting_vertexSupport_eq_ambient_of_not_outerSupport M P C v
  intro hs
  obtain ⟨d, hd⟩ := cutting_vertexSupport_nonempty M P C v
  exact (Set.disjoint_left.mp (hv _ hs)) hd hd

end CuttingInteriorCriterion
section CuttingInnerOrbit

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_inner_support_eq (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    cuttingVertexSupport M P C (C.map.vertexOf d) =
      vertexSupport M (M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d)) := by
  have he : cuttingVertexSupport M P C (C.map.vertexOf d) =
      vertexSupport M (cuttingVertexProjection M P C (C.map.vertexOf d)) := by
    by_contra hn
    exact hd hn
  rw [cuttingVertexProjection_vertexOf] at he
  exact he

theorem cutting_inner_orbit_mem_iff
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) (x : Dart E) :
    x ∈ (orbitList C.map.rotation d).map (restrictedDartInclusion (fun e => e ∈ P)) ↔
      x ∈ orbitList M.rotation (restrictedDartInclusion (fun e => e ∈ P) d) := by
  have he := cutting_inner_support_eq M P C d hd
  rw [cuttingVertexSupport_eq_orbit M P C d] at he
  change {x | x ∈ (orbitList C.map.rotation d).map (restrictedDartInclusion (fun e => e ∈ P))} =
    vertexSupport M (M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d)) at he
  have hx := Set.ext_iff.mp he x
  change x ∈ (orbitList C.map.rotation d).map (restrictedDartInclusion (fun e => e ∈ P)) ↔
    M.vertexOf x = M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) at hx
  rw [mem_orbitList_iff]
  exact hx.trans ⟨fun h => (M.vertexOf_eq_iff _ _).mp h.symm,
    fun h => ((M.vertexOf_eq_iff _ _).mpr h).symm⟩

end CuttingInnerOrbit

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section SimpleCuttingRestriction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_map_eq_restrictedMap_of_projection_injective
    (hinj : Function.Injective (cuttingVertexProjection M P C)) :
    C.map = restrictedMap M (fun e => e ∈ P) := by
  let R := restrictedMap M (fun e => e ∈ P)
  have hu : HasUniqueOrbitExit R.rotation R.rotation := by
    intro a b hab ha hb
    exact False.elim (ha rfl)
  have hc : ∀ d e : Dart (RestrictedEdge (fun e => e ∈ P)),
      C.map.rotation.SameCycle d e ↔ R.rotation.SameCycle d e := by
    intro d e
    constructor
    · intro he
      exact (R.vertexOf_eq_iff d e).mp
        (cutting_vertex_refines_restriction M P C ((C.map.vertexOf_eq_iff d e).mpr he))
    · intro he
      apply (C.map.vertexOf_eq_iff d e).mp
      apply hinj
      change M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) =
        M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) e)
      exact (M.vertexOf_eq_iff _ _).mpr
        ((restrictedMap_sameCycle_iff M (fun e => e ∈ P) d e).mp he)
  have he := uniqueOrbitExit_perm_eq R.rotation C.map.rotation R.rotation
    (cutting_uniqueOrbitExit M P C) hu hc
  change C.map = R
  generalize C.map = X at he ⊢
  generalize R = Y at he ⊢
  cases X
  cases Y
  congr


end SimpleCuttingRestriction

section SimpleCuttingOuterSupports

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E) [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem simpleCutting_vertexSupport_eq_retained
    (hinj : Function.Injective (cuttingVertexProjection M P C)) (v : C.map.Vertex) :
    cuttingVertexSupport M P C v =
      retainedVertexSupport M P (cuttingVertexProjection M P C v) := by
  ext a
  constructor
  · intro ha
    exact ⟨cuttingVertexSupport_subset_ambient M P C v ha,
      cuttingVertexSupport_subset_retained M P C v ha⟩
  · rintro ⟨ha, hp⟩
    let d : Dart (RestrictedEdge (fun e => e ∈ P)) := (⟨a.1, hp⟩, a.2)
    have he : restrictedDartInclusion (fun e => e ∈ P) d = a := rfl
    refine ⟨d, ?_, he⟩
    apply hinj
    rw [cuttingVertexProjection_vertexOf, he]
    exact ha

theorem simpleCutting_outer_iff_attachment
    (hinj : Function.Injective (cuttingVertexProjection M P C)) (v : C.map.Vertex) :
    v ∈ cuttingOuterVertices M P C ↔
      cuttingVertexProjection M P C v ∈ M.toNetwork.edgePartBoundary P := by
  classical
  constructor
  · intro hv
    apply (attachmentVertices_support_iff M P _).mpr
    constructor
    · obtain ⟨d, hd⟩ := C.map.vertexOf_surjective v
      refine ⟨restrictedDartInclusion (fun e => e ∈ P) d, ?_, restrictedDartInclusion_mem _ d⟩
      rw [← hd, cuttingVertexProjection_vertexOf]
      rfl
    · by_contra hn
      apply hv
      rw [simpleCutting_vertexSupport_eq_retained M P C hinj v]
      ext a
      change (M.vertexOf a = cuttingVertexProjection M P C v ∧ a.1 ∈ P) ↔
        M.vertexOf a = cuttingVertexProjection M P C v
      constructor
      · exact And.left
      · intro ha
        refine ⟨ha, ?_⟩
        by_contra hp
        exact hn ⟨a, ha, hp⟩
  · exact cuttingVertex_outer_of_attachment M P C v

theorem simpleCutting_outerVertexSupports_eq
    (hinj : Function.Injective (cuttingVertexProjection M P C)) :
    cuttingOuterVertexSupports M P C = outerVertexSupports M P := by
  ext S
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨cuttingVertexProjection M P C v,
      (simpleCutting_outer_iff_attachment M P C hinj v).mp hv,
      simpleCutting_vertexSupport_eq_retained M P C hinj v⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨⟨a, ha, hp⟩, _⟩ := (attachmentVertices_support_iff M P v).mp hv
    let d : Dart (RestrictedEdge (fun e => e ∈ P)) := (⟨a.1, hp⟩, a.2)
    have he : restrictedDartInclusion (fun e => e ∈ P) d = a := rfl
    have hproj : cuttingVertexProjection M P C (C.map.vertexOf d) = v := by
      rw [cuttingVertexProjection_vertexOf, he]
      exact ha
    refine ⟨C.map.vertexOf d, ?_, ?_⟩
    · apply (simpleCutting_outer_iff_attachment M P C hinj _).mpr
      rw [hproj]
      exact hv
    · rw [simpleCutting_vertexSupport_eq_retained M P C hinj _, hproj]

end SimpleCuttingOuterSupports

end Theorie.Reseaux
