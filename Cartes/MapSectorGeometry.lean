import Cartes.MapCuttings
import Fondations.PermutationCyclicOrder


namespace Theorie.Reseaux
open PermutationOrbits
universe u

section SectorPaths

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_length (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    (tutteSector M a b h).length = (cyclicIndex M.rotation a b h).val := by
  rw [tutteSector_of_ne M a b h hab]
  unfold sectorBetween cyclicSector
  rw [List.length_map, List.length_take, min_eq_left (Nat.le_of_lt (cyclicIndex M.rotation a b h).isLt)]

theorem properSector_getElem_pow (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) (n : ℕ)
    (hn : n < (tutteSector M a b h).length) :
    (tutteSector M a b h)[n] = (M.rotation ^ (n + 1)) a := by
  have hi : n < (cyclicIndex M.rotation a b h).val := by
    rw [← properSector_length M a b h hab]
    exact hn
  have hl := Nat.lt_trans hi (cyclicIndex M.rotation a b h).isLt
  simp only [tutteSector, ite_eq_right hab, sectorBetween, cyclicSector,
    List.getElem_map, List.getElem_take]
  rw [orbitList_getElem M.rotation a n hl, pow_succ', Equiv.Perm.mul_apply]

theorem properSector_first (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b)
    (hn : 0 < (tutteSector M a b h).length) :
    (tutteSector M a b h)[0] = M.rotation a := by
  rw [properSector_getElem_pow M a b h hab 0 hn]
  simp

theorem properSector_last (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) (n : ℕ)
    (hn : n + 1 = (tutteSector M a b h).length) :
    (tutteSector M a b h)[n]'
(by omega) = b := by
  rw [properSector_getElem_pow M a b h hab n (by omega), hn,
    properSector_length M a b h hab]
  exact cyclicIndex_pow M.rotation a b h

theorem properSector_end_mem (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    b ∈ tutteSector M a b h := by
  have hp : 0 < (tutteSector M a b h).length := by
    rw [properSector_length M a b h hab]
    have hl := sectorBetween_length_pos M.rotation a b h hab
    unfold sectorBetween cyclicSector at hl
    rw [List.length_take] at hl
    omega
  have he := properSector_last M a b h hab
    ((tutteSector M a b h).length - 1) (by omega)
  have hm := List.getElem_mem (l := tutteSector M a b h) (n := (tutteSector M a b h).length - 1) (by omega)
  exact Eq.mp (congrArg (fun d : Dart E => d ∈ tutteSector M a b h) he) hm

end SectorPaths
section OrderedSectorPreservation

variable {E : Type u} [Fintype E] [DecidableEq E]
variable (M N : RotationMap E)

theorem properSector_sameCycle_of_agreement (a b : Dart E)
    (h : M.rotation.SameCycle a b)
    (ha : ∀ n < (cyclicIndex M.rotation a b h).val,
      N.rotation ((M.rotation ^ n) a) = M.rotation ((M.rotation ^ n) a)) :
    N.rotation.SameCycle a b := by
  let m := (cyclicIndex M.rotation a b h).val
  have hp := sectorPath_pow_agreement M.rotation N.rotation a m ha
  refine ⟨(m : ℤ), ?_⟩
  rw [zpow_natCast, hp m (Nat.le_refl m)]
  exact cyclicIndex_pow M.rotation a b h

theorem properSector_eq_of_agreement (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b)
    (ha : ∀ n < (cyclicIndex M.rotation a b h).val,
      N.rotation ((M.rotation ^ n) a) = M.rotation ((M.rotation ^ n) a)) :
    tutteSector N a b (properSector_sameCycle_of_agreement M N a b h ha) =
      tutteSector M a b h := by
  let ht := properSector_sameCycle_of_agreement M N a b h ha
  have hi := cyclicIndex_eq_of_path_agreement M.rotation N.rotation a b h ht ha
  have hl : (tutteSector N a b ht).length = (tutteSector M a b h).length := by
    rw [properSector_length N a b ht hab, properSector_length M a b h hab]
    exact hi
  apply List.ext_getElem hl
  intro n hn hm
  rw [properSector_getElem_pow N a b ht hab n hn,
    properSector_getElem_pow M a b h hab n hm]
  apply sectorPath_pow_agreement M.rotation N.rotation a _ ha
  rw [← properSector_length M a b h hab]
  omega

end OrderedSectorPreservation
section SectorInternalDarts

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_pow_mem (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) (n : ℕ)
    (hn : 0 < n) (hl : n ≤ (cyclicIndex M.rotation a b h).val) :
    (M.rotation ^ n) a ∈ tutteSector M a b h := by
  have hi : n - 1 < (tutteSector M a b h).length := by
    rw [properSector_length M a b h hab]
    omega
  have he := properSector_getElem_pow M a b h hab (n - 1) hi
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at he
  rw [← he]
  exact List.getElem_mem hi

theorem properSector_start_not_mem (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    a ∉ tutteSector M a b h := by
  intro ha
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem ha
  have hp := properSector_getElem_pow M a b h hab n hn
  have hl : n + 1 < (orbitList M.rotation a).length := by
    have hi := (cyclicIndex M.rotation a b h).isLt
    rw [properSector_length M a b h hab] at hn
    omega
  exact orbitList_pow_ne_root M.rotation a (n + 1) (by omega) hl
    (hp.symm.trans he)

theorem properSector_predecessor_cases (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) (n : ℕ)
    (hn : n < (cyclicIndex M.rotation a b h).val) :
    (M.rotation ^ n) a = a ∨
      ((M.rotation ^ n) a ∈ tutteSector M a b h ∧ (M.rotation ^ n) a ≠ b) := by
  by_cases hz : n = 0
  · left
    simp [hz]
  · right
    exact ⟨properSector_pow_mem M a b h hab n (by omega) (Nat.le_of_lt hn),
      orbitList_pow_ne_before_index M.rotation a b h n hn⟩

end SectorInternalDarts
section SectorFirstHit

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_length_of_first_hit (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) (m : ℕ)
    (hm : (M.rotation ^ m) a = b)
    (hfirst : ∀ n < m, (M.rotation ^ n) a ≠ b) :
    (tutteSector M a b h).length = m := by
  rw [properSector_length M a b h hab]
  exact cyclicIndex_eq_of_first_hit M.rotation a b h m hm hfirst

end SectorFirstHit

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits
universe u

section SectorEndpointCongruence

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem tutteSector_endpoint_congr (a b c d : Dart E)
    (h : M.rotation.SameCycle a b) (h2 : M.rotation.SameCycle c d)
    (ha : a = c) (hb : b = d) :
    tutteSector M a b h = tutteSector M c d h2 := by
  subst c
  subst d
  rfl

end SectorEndpointCongruence

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits
universe u

section SectorEndpointRecovery
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_index_pos (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hne : a ≠ b) :
    0 < (cyclicIndex M.rotation a b h).val := by
  exact cyclicIndex_pos_of_ne M.rotation a b h hne

theorem properSector_exit_unique (a b : Dart E) (h : M.rotation.SameCycle a b)
    (hab : a ≠ b) (x : Dart E) (hx : x ∈ tutteSector M a b h)
    (he : M.rotation x ∉ tutteSector M a b h) : x = b := by
  obtain ⟨n, hn, hnx⟩ := List.getElem_of_mem hx
  have hl : n + 1 = (tutteSector M a b h).length := by
    by_contra hh
    have ht : n + 1 < (tutteSector M a b h).length := by omega
    apply he
    rw [← hnx, tutteSector_getElem_succ M a b h n ht]
    exact List.getElem_mem ht
  exact hnx.symm.trans (properSector_last M a b h hab n hl)

theorem properSector_exit_outside (a b : Dart E) (h : M.rotation.SameCycle a b)
    (hab : a ≠ b) : M.rotation b ∉ tutteSector M a b h := by
  intro hx
  have hr := properSector_first M b a h.symm hab.symm
    (by rw [properSector_length M b a h.symm hab.symm]; exact properSector_index_pos M b a h.symm hab.symm)
  have hm : M.rotation b ∈ tutteSectorSupport M b a h.symm := by
    rw [← hr]
    exact List.getElem_mem _
  exact Set.disjoint_left.mp (tutteSectorSupport_opposite_disjoint M a b h hab) hx hm
end SectorEndpointRecovery


section SectorEntryRecovery
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_entry_unique (a b : Dart E) (h : M.rotation.SameCycle a b)
    (hab : a ≠ b) (x : Dart E) (hx : x ∉ tutteSector M a b h)
    (he : M.rotation x ∈ tutteSector M a b h) : x = a := by
  obtain ⟨n, hn, hnx⟩ := List.getElem_of_mem he
  cases n with
  | zero =>
    apply M.rotation.injective
    exact hnx.symm.trans (properSector_first M a b h hab hn)
  | succ n =>
    exfalso
    have ht : n + 1 < (tutteSector M a b h).length := hn
    have hh := tutteSector_getElem_succ M a b h n ht
    have heq : (tutteSector M a b h)[n] = x :=
      M.rotation.injective (hh.trans hnx)
    apply hx
    rw [← heq]
    exact List.getElem_mem _
end SectorEntryRecovery


section SectorSupportRecovery
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem properSector_eq_of_support_eq (a b c d : Dart E)
    (h : M.rotation.SameCycle a b) (g : M.rotation.SameCycle c d)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hs : tutteSectorSupport M a b h = tutteSectorSupport M c d g) :
    tutteSector M a b h = tutteSector M c d g := by
  have hb : b ∈ tutteSectorSupport M c d g := by
    rw [← hs]
    exact properSector_end_mem M a b h hab
  have he : M.rotation b ∉ tutteSectorSupport M c d g := by
    rw [← hs]
    exact properSector_exit_outside M a b h hab
  have hbd := properSector_exit_unique M c d g hcd b hb he
  have ha : a ∉ tutteSectorSupport M c d g := by
    rw [← hs]
    exact properSector_start_not_mem M a b h hab
  have hr : M.rotation a ∈ tutteSectorSupport M c d g := by
    rw [← hs]
    have hf := properSector_first M a b h hab
      (by rw [properSector_length M a b h hab]; exact properSector_index_pos M a b h hab)
    change M.rotation a ∈ tutteSector M a b h
    rw [← hf]
    exact List.getElem_mem _
  have hac := properSector_entry_unique M c d g hcd a ha hr
  subst c
  subst d
  rfl
end SectorSupportRecovery

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits
universe u

section FullSectorCharacterization

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem tutteSector_full_support_endpoints (a b : Dart E)
    (h : M.rotation.SameCycle a b)
    (hs : tutteSectorSupport M a b h = vertexSupport M (M.vertexOf a)) :
    a = b := by
  by_contra hab
  have ha : a ∈ tutteSectorSupport M a b h := by
    rw [hs]
    rfl
  exact properSector_start_not_mem M a b h hab ha

theorem tutteSector_full_support_orbitList (a b : Dart E)
    (h : M.rotation.SameCycle a b)
    (hs : tutteSectorSupport M a b h = vertexSupport M (M.vertexOf a)) :
    tutteSector M a b h = orbitList M.rotation (M.rotation a) := by
  have he := tutteSector_full_support_endpoints M a b h hs
  subst b
  simp [tutteSector]

theorem tutteSector_rotated_support_eq (a b : Dart E)
    (h : M.rotation.SameCycle a b) (j : ℕ) :
    {d : Dart E | d ∈ (tutteSector M a b h).rotate j} =
      tutteSectorSupport M a b h := by
  ext d
  change d ∈ (tutteSector M a b h).rotate j ↔ d ∈ tutteSector M a b h
  simp

end FullSectorCharacterization
section SectorRotateTransport
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem tutteSectorCycle_rotate_closed (L : List (Dart E))
    (h : IsTutteSectorCycle M L) (j : ℕ) : IsTutteSectorCycle M (L.rotate j) := by
  obtain ⟨a,b,hab,k,hk⟩ := h
  refine ⟨a,b,hab,k+j,?_⟩
  rw [hk, List.rotate_rotate]
end SectorRotateTransport

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits
universe u

variable {E : Type u} [Fintype E] [DecidableEq E]

theorem properSector_first_mem (M : RotationMap E) (a b : Dart E)
    (h : M.rotation.SameCycle a b) (hab : a ≠ b) :
    M.rotation a ∈ tutteSector M a b h := by
  have hn : 0 < (tutteSector M a b h).length := by
    rw [properSector_length M a b h hab]
    exact properSector_index_pos M a b h hab
  exact properSector_first M a b h hab hn ▸ List.getElem_mem hn

end Theorie.Reseaux

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section CuttingInnerOrbitOrdered
variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_inner_orbit_rotated (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    ∃ (a : Dart E) (j : ℕ),
      M.vertexOf a = M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) ∧
      (orbitList C.map.rotation d).map (restrictedDartInclusion (fun e => e ∈ P)) =
        (orbitList M.rotation (M.rotation a)).rotate j := by
  obtain ⟨a, b, h, j, hj⟩ := C.sectorCycles d
  have hs := cutting_inner_support_eq M P C d hd
  rw [cuttingVertexSupport_eq_orbit M P C d] at hs
  rw [hj, tutteSector_rotated_support_eq M a b h j] at hs
  have hb : b ∈ tutteSectorSupport M a b h := by
    by_cases hab : a = b
    · subst b
      rw [tutteSectorSupport_self]
      rfl
    · exact properSector_end_mem M a b h hab
  have hvb : M.vertexOf b = M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) := by
    rw [hs] at hb
    exact hb
  have hva : M.vertexOf a = M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) :=
    ((M.vertexOf_eq_iff a b).mpr h).trans hvb
  have hf : tutteSectorSupport M a b h = vertexSupport M (M.vertexOf a) := by
    rw [hs, hva]
  refine ⟨a, j, hva, ?_⟩
  rw [hj, tutteSector_full_support_orbitList M a b h hf]
end CuttingInnerOrbitOrdered

section CuttingInnerRotationInclusion

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (P : Set E)
variable [Fintype (RestrictedEdge (fun e => e ∈ P))]
variable [DecidableEq (RestrictedEdge (fun e => e ∈ P))]
variable (C : Cutting M P)

theorem cutting_inner_rotation_inclusion
    (d : Dart (RestrictedEdge (fun e => e ∈ P)))
    (hd : C.map.vertexOf d ∉ cuttingOuterVertices M P C) :
    restrictedDartInclusion (fun e => e ∈ P) (C.map.rotation d) =
      M.rotation (restrictedDartInclusion (fun e => e ∈ P) d) := by
  obtain ⟨a, j, ha, hj⟩ := cutting_inner_orbit_rotated M P C d hd
  have hp := mappedOrbitList_formPerm_apply C.map.rotation
    (restrictedDartInclusion (fun e => e ∈ P))
    (restrictedDartInclusion_injective (fun e => e ∈ P)) d
  rw [hj, List.formPerm_rotate _ (orbitList_nodup M.rotation (M.rotation a))] at hp
  have hv : M.vertexOf (M.rotation a) =
      M.vertexOf (restrictedDartInclusion (fun e => e ∈ P) d) := by
    rw [M.vertexOf_rotation]
    exact ha
  have hc := (M.vertexOf_eq_iff _ _).mp hv
  have he := orbitList_rotate M.rotation (M.rotation a)
    (restrictedDartInclusion (fun e => e ∈ P) d) hc
  have hf := congrArg List.formPerm he
  rw [List.formPerm_rotate _ (orbitList_nodup M.rotation (M.rotation a))] at hf
  rw [← hf] at hp
  have hm := mappedOrbitList_formPerm_apply M.rotation id
    (fun _ _ h => h) (restrictedDartInclusion (fun e => e ∈ P) d)
  simp only [List.map_id, id_eq] at hm
  exact hp.symm.trans hm


end CuttingInnerRotationInclusion

end Theorie.Reseaux
