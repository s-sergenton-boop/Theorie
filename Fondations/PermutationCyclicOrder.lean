import Fondations.PermutationOrbits
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Theorie.Reseaux.PermutationOrbits

universe u

section CyclicLists

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- Rooted orbit list, including singleton orbits omitted by Perm.toList. -/
def orbitList (s : Equiv.Perm A) (a : A) : List A :=
  if s a = a then [a] else s.toList a

theorem orbitList_nodup (s : Equiv.Perm A) (a : A) :
    (orbitList s a).Nodup := by
  unfold orbitList
  split
  · simp
  · exact Equiv.Perm.nodup_toList s a

theorem mem_orbitList_iff (s : Equiv.Perm A) (a b : A) :
    b ∈ orbitList s a ↔ s.SameCycle a b := by
  unfold orbitList
  split
  next h =>
    constructor
    · intro hb
      have he : b = a := by simpa using hb
      subst b
      exact Equiv.Perm.SameCycle.refl s a
    · intro hb
      have he := hb.eq_of_left h
      simp [he]
  next h =>
    rw [Equiv.Perm.mem_toList_iff]
    simp [Equiv.Perm.mem_supportFinset_iff, h]

theorem orbitList_root_mem (s : Equiv.Perm A) (a : A) :
    a ∈ orbitList s a :=
  (mem_orbitList_iff s a a).mpr (Equiv.Perm.SameCycle.refl s a)

theorem orbitList_length_pos (s : Equiv.Perm A) (a : A) :
    0 < (orbitList s a).length :=
  List.length_pos_of_mem (orbitList_root_mem s a)

theorem orbitList_getElem (s : Equiv.Perm A) (a : A) (n : ℕ)
    (hn : n < (orbitList s a).length) :
    (orbitList s a)[n] = (s ^ n) a := by
  by_cases h : s a = a
  · have hn0 : n = 0 := by
      simpa [orbitList, h] using hn
    subst n
    simp [orbitList, h]
  · simpa only [orbitList, ite_eq_right h] using
      Equiv.Perm.getElem_toList s a n (by simpa [orbitList, h] using hn)

/-- Half-open sector of the rooted orbit, ending just before index k. -/
def cyclicSector (s : Equiv.Perm A) (a : A) (k : ℕ) : List A :=
  (orbitList s a).take k

/-- Complementary sector, starting at index k. -/
def cyclicComplement (s : Equiv.Perm A) (a : A) (k : ℕ) : List A :=
  (orbitList s a).drop k

theorem cyclicSector_append_complement (s : Equiv.Perm A) (a : A) (k : ℕ) :
    cyclicSector s a k ++ cyclicComplement s a k = orbitList s a :=
  List.take_append_drop k (orbitList s a)

theorem cyclicSector_partition (s : Equiv.Perm A) (a b : A) (k : ℕ) :
    (b ∈ cyclicSector s a k ∨ b ∈ cyclicComplement s a k) ↔ s.SameCycle a b := by
  rw [← List.mem_append, cyclicSector_append_complement, mem_orbitList_iff]

theorem cyclicSector_disjoint (s : Equiv.Perm A) (a : A) (k : ℕ) :
    List.Disjoint (cyclicSector s a k) (cyclicComplement s a k) := by
  have h := orbitList_nodup s a
  rw [← cyclicSector_append_complement s a k, List.nodup_append] at h
  intro x hx hy
  exact h.2.2 x hx x hy rfl

theorem cyclicSector_length (s : Equiv.Perm A) (a : A) (k : ℕ)
    (hk : k ≤ (orbitList s a).length) :
    (cyclicSector s a k).length = k := by
  simp [cyclicSector, Nat.min_eq_left hk]

theorem cyclicComplement_length (s : Equiv.Perm A) (a : A) (k : ℕ) :
    (cyclicComplement s a k).length = (orbitList s a).length - k := by
  simp [cyclicComplement]

@[simp] theorem cyclicSector_zero (s : Equiv.Perm A) (a : A) :
    cyclicSector s a 0 = [] := by simp [cyclicSector]

@[simp] theorem cyclicComplement_zero (s : Equiv.Perm A) (a : A) :
    cyclicComplement s a 0 = orbitList s a := by simp [cyclicComplement]

theorem cyclicSector_full (s : Equiv.Perm A) (a : A) :
    cyclicSector s a (orbitList s a).length = orbitList s a := by
  simp [cyclicSector]

theorem cyclicComplement_full (s : Equiv.Perm A) (a : A) :
    cyclicComplement s a (orbitList s a).length = [] := by
  simp [cyclicComplement]

end CyclicLists

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Fintype A] [DecidableEq A]

theorem orbitList_existsUnique_index (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    ∃! i : Fin (orbitList s a).length, (orbitList s a).get i = b := by
  have hm := (mem_orbitList_iff s a b).mpr h
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  refine ⟨i, hi, ?_⟩
  intro j hj
  have hn := List.nodup_iff_injective_getElem.mp (orbitList_nodup s a)
  apply hn
  simpa only [List.get_eq_getElem] using hj.trans hi.symm

noncomputable def cyclicIndex (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) : Fin (orbitList s a).length :=
  Classical.choose (orbitList_existsUnique_index s a b h)

theorem cyclicIndex_spec (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    (orbitList s a).get (cyclicIndex s a b h) = b :=
  (Classical.choose_spec (orbitList_existsUnique_index s a b h)).1

theorem cyclicIndex_unique (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (i : Fin (orbitList s a).length)
    (hi : (orbitList s a).get i = b) : i = cyclicIndex s a b h :=
  (Classical.choose_spec (orbitList_existsUnique_index s a b h)).2 i hi

theorem cyclicIndex_pow (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) : (s ^ (cyclicIndex s a b h).val) a = b := by
  rw [← orbitList_getElem s a (cyclicIndex s a b h).val (cyclicIndex s a b h).isLt]
  exact cyclicIndex_spec s a b h

theorem cyclicIndex_self (s : Equiv.Perm A) (a : A)
    (h : s.SameCycle a a) : (cyclicIndex s a a h).val = 0 := by
  have he : (⟨0, orbitList_length_pos s a⟩ : Fin (orbitList s a).length) =
      cyclicIndex s a a h := by
    apply cyclicIndex_unique
    rw [List.get_eq_getElem, orbitList_getElem]
    simp
  exact (congrArg Fin.val he).symm

noncomputable def sectorBetween (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) : List A :=
  cyclicSector s a (cyclicIndex s a b h).val

noncomputable def sectorRemaining (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) : List A :=
  cyclicComplement s a (cyclicIndex s a b h).val

theorem sectorBetween_partition (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    sectorBetween s a b h ++ sectorRemaining s a b h = orbitList s a :=
  cyclicSector_append_complement s a _

theorem sectorBetween_disjoint (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    List.Disjoint (sectorBetween s a b h) (sectorRemaining s a b h) :=
  cyclicSector_disjoint s a _

theorem sectorBetween_self (s : Equiv.Perm A) (a : A)
    (h : s.SameCycle a a) : sectorBetween s a a h = [] := by
  simp [sectorBetween, cyclicIndex_self]

theorem sectorRemaining_self (s : Equiv.Perm A) (a : A)
    (h : s.SameCycle a a) : sectorRemaining s a a h = orbitList s a := by
  simp [sectorRemaining, cyclicIndex_self]

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Fintype A] [DecidableEq A]

theorem orbitList_rotate (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    orbitList s b = (orbitList s a).rotate (cyclicIndex s a b h).val := by
  by_cases ha : s a = a
  · have hab := h.eq_of_left ha
    subst b
    rw [cyclicIndex_self]
    simp
  · have hb : s b ≠ b := fun hb => ha (h.apply_eq_self_iff.mpr hb)
    have he := Equiv.Perm.toList_pow_apply_eq_rotate s a (cyclicIndex s a b h).val
    rw [cyclicIndex_pow s a b h] at he
    simpa [orbitList, ha, hb] using he

theorem orbitList_length_sameCycle (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    (orbitList s b).length = (orbitList s a).length := by
  rw [orbitList_rotate s a b h, List.length_rotate]

theorem sectorBetween_nonempty (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    sectorBetween s a b h ≠ [] := by
  intro he
  have hk := cyclicSector_length s a (cyclicIndex s a b h).val
    (cyclicIndex s a b h).isLt.le
  change (cyclicSector s a (cyclicIndex s a b h).val) = [] at he
  rw [he] at hk
  have hz : (cyclicIndex s a b h).val = 0 := hk.symm
  have hp := cyclicIndex_pow s a b h
  rw [hz] at hp
  exact hab (by simpa using hp)

theorem sectorRemaining_nonempty (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    sectorRemaining s a b h ≠ [] := by
  intro he
  have hk := cyclicComplement_length s a (cyclicIndex s a b h).val
  change cyclicComplement s a (cyclicIndex s a b h).val = [] at he
  rw [he] at hk
  have hi := (cyclicIndex s a b h).isLt
  simp only [List.length_nil] at hk
  omega

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Fintype A] [DecidableEq A]

theorem orbitList_sector_rotation (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    orbitList s b = sectorRemaining s a b h ++ sectorBetween s a b h := by
  rw [orbitList_rotate s a b h, List.rotate_eq_drop_append_take]
  · rfl
  · exact (cyclicIndex s a b h).isLt.le

theorem sectorBetween_length_pos (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    0 < (sectorBetween s a b h).length := by
  have hn := sectorBetween_nonempty s a b h hab
  cases he : sectorBetween s a b h with
  | nil => exact False.elim (hn he)
  | cons x xs => simp

theorem sectorBetween_head (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    (sectorBetween s a b h)[0]'(sectorBetween_length_pos s a b h hab) = a := by
  have he := sectorBetween_partition s a b h
  have hp := congrArg (fun l : List A => l[0]?) he
  have hs := sectorBetween_length_pos s a b h hab
  have ho := orbitList_length_pos s a
  rw [List.getElem?_append_left hs, List.getElem?_eq_getElem hs,
    List.getElem?_eq_getElem ho, orbitList_getElem] at hp
  simpa using hp

theorem cyclicIndex_reverse_val (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    (cyclicIndex s b a h.symm).val = (sectorRemaining s a b h).length := by
  have he := orbitList_sector_rotation s a b h
  have hs := sectorBetween_length_pos s a b h hab
  have hk : (sectorRemaining s a b h).length < (orbitList s b).length := by
    rw [he, List.length_append]
    omega
  let i : Fin (orbitList s b).length := ⟨(sectorRemaining s a b h).length, hk⟩
  have hi : (orbitList s b).get i = a := by
    change (orbitList s b)[(sectorRemaining s a b h).length] = a
    have hp := congrArg (fun l : List A => l[(sectorRemaining s a b h).length]?) he
    rw [List.getElem?_eq_getElem hk] at hp
    have ht : (sectorRemaining s a b h).length < (sectorRemaining s a b h ++ sectorBetween s a b h).length := by
      simp only [List.length_append]
      omega
    rw [List.getElem?_eq_getElem ht, List.getElem_append_right (Nat.le_refl _)] at hp
    have hh := sectorBetween_head s a b h hab
    simpa [hh] using hp
  exact (congrArg Fin.val (cyclicIndex_unique s b a h.symm i hi)).symm

theorem sectorRemaining_eq_reverseSector (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    sectorRemaining s a b h = sectorBetween s b a h.symm := by
  unfold sectorBetween cyclicSector
  rw [cyclicIndex_reverse_val s a b h hab, orbitList_sector_rotation s a b h]
  simp

theorem oppositeSectors_partition (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    sectorBetween s a b h ++ sectorBetween s b a h.symm = orbitList s a := by
  rw [← sectorRemaining_eq_reverseSector s a b h hab, sectorBetween_partition]

theorem oppositeSectors_disjoint (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    List.Disjoint (sectorBetween s a b h) (sectorBetween s b a h.symm) := by
  rw [← sectorRemaining_eq_reverseSector s a b h hab]
  exact sectorBetween_disjoint s a b h

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

variable {A : Type u} [Fintype A] [DecidableEq A]

theorem orbitList_pow_ne_before_index (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (k : ℕ)
    (hk : k < (cyclicIndex s a b h).val) :
    (s ^ k) a ≠ b := by
  have hl : k < (orbitList s a).length :=
    Nat.lt_trans hk (cyclicIndex s a b h).isLt
  intro he
  have hi : (orbitList s a).get ⟨k, hl⟩ = b := by
    change (orbitList s a)[k] = b
    rw [orbitList_getElem s a k hl]
    exact he
  have hu := cyclicIndex_unique s a b h ⟨k, hl⟩ hi
  have hv := congrArg Fin.val hu
  change k = (cyclicIndex s a b h).val at hv
  omega

theorem orbitList_pow_ne_root (s : Equiv.Perm A) (a : A)
    (k : ℕ) (hk : 0 < k) (hl : k < (orbitList s a).length) :
    (s ^ k) a ≠ a := by
  intro he
  have hi : (orbitList s a).get ⟨k, hl⟩ = a := by
    change (orbitList s a)[k] = a
    rw [orbitList_getElem s a k hl]
    exact he
  have hu := cyclicIndex_unique s a a (Equiv.Perm.SameCycle.refl s a)
    ⟨k, hl⟩ hi
  have hv := congrArg Fin.val hu
  change k = (cyclicIndex s a a (Equiv.Perm.SameCycle.refl s a)).val at hv
  rw [cyclicIndex_self] at hv
  omega


end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section OrbitClosureTransport

variable {A B : Type u} [Fintype A] [DecidableEq A] [DecidableEq B]

theorem mappedOrbitList_formPerm_apply (s : Equiv.Perm A)
    (f : A → B) (hf : Function.Injective f) (a : A) :
    ((orbitList s a).map f).formPerm (f a) = f (s a) := by
  by_cases ha : s a = a
  · simp [orbitList, ha]
  · have hl : 1 < (orbitList s a).length := by
      have hm : s a ∈ orbitList s a :=
        (mem_orbitList_iff s a (s a)).mpr ⟨1, by simp⟩
      have hr := orbitList_root_mem s a
      cases he : orbitList s a with
      | nil => simp [he] at hr
      | cons x xs =>
        cases xs with
        | nil =>
          simp [he] at hr hm
          exact False.elim (ha (hm.trans hr.symm))
        | cons y ys => simp
    have hm : 1 < ((orbitList s a).map f).length := by simpa using hl
    have hn : ((orbitList s a).map f).Nodup :=
      (orbitList_nodup s a).map hf
    have h0 : ((orbitList s a).map f)[0] = f a := by
      rw [List.getElem_map, orbitList_getElem]
      simp
    have h1 : ((orbitList s a).map f)[1] = f (s a) := by
      rw [List.getElem_map, orbitList_getElem]
      simp
    have he := List.formPerm_apply_getElem_zero _ hn hm
    rw [h0, h1] at he
    exact he

end OrbitClosureTransport
section OrbitClosureTransportExtension

variable {A B : Type u} [Fintype A] [DecidableEq A] [DecidableEq B]

theorem mappedOrbitList_formPerm_apply_of_sameCycle
    (s : Equiv.Perm A) (f : A → B) (hf : Function.Injective f)
    (a d : A) (h : s.SameCycle a d) :
    ((orbitList s a).map f).formPerm (f d) = f (s d) := by
  have he := orbitList_rotate s a d h
  have hm := congrArg (List.map f) he
  rw [List.map_rotate] at hm
  have hn : ((orbitList s a).map f).Nodup :=
    (orbitList_nodup s a).map hf
  have hp := congrArg List.formPerm hm
  rw [List.formPerm_rotate _ hn] at hp
  rw [← hp]
  exact mappedOrbitList_formPerm_apply s f hf d

end OrbitClosureTransportExtension

section OrbitClosureMembership
variable {A : Type u} [Fintype A] [DecidableEq A]
theorem orbitList_formPerm_apply_of_mem (s : Equiv.Perm A)
    (a d : A) (h : d ∈ orbitList s a) :
    (orbitList s a).formPerm d = s d := by
  simpa only [List.map_id, id_eq] using
    (mappedOrbitList_formPerm_apply_of_sameCycle s id Function.injective_id a d
      ((mem_orbitList_iff s a d).mp h))
end OrbitClosureMembership

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section BoundaryListAuxiliary

variable {I : Type v} {A : Type u}

theorem nodup_flatMap_of_disjoint_supports (l : List I) (f : I → List A)
    (hl : l.Nodup) (hf : ∀ i, (f i).Nodup)
    (hd : ∀ i j, i ≠ j → Disjoint {x | x ∈ f i} {x | x ∈ f j}) :
    (l.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => hf i, hl.imp ?_⟩
  intro i j hij x hxi hxj
  exact (Set.disjoint_left.mp (hd i j hij)) hxi hxj

theorem flatMap_nonempty_of_member (l : List I) (f : I → List A)
    (i : I) (hi : i ∈ l) (hf : f i ≠ []) :
    l.flatMap f ≠ [] := by
  cases he : f i with
  | nil => exact False.elim (hf he)
  | cons x xs =>
    have hx : x ∈ f i := by rw [he]; simp
    have hm := List.mem_flatMap_of_mem hi hx
    intro hn
    rw [hn] at hm
    exact List.not_mem_nil hm

end BoundaryListAuxiliary
section BoundaryOrbitAuxiliary

variable {A : Type u} [Finite A] [DecidableEq A]

theorem formPerm_sameCycle_iff_mem_of_nodup (l : List A) (hl : l.Nodup)
    {a b : A} (ha : a ∈ l) :
    l.formPerm.SameCycle a b ↔ b ∈ l := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hm : ∀ m : ℕ, (l.formPerm ^ m) a ∈ l := by
      intro m
      induction m with
      | zero => simpa using ha
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact List.formPerm_apply_mem_of_mem ih
    rw [← hn]
    exact hm n
  · intro hb
    obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hb
    have hh : 0 < l.length := Nat.zero_lt_of_lt hi
    have hroot : ∀ (m : ℕ) (hm : m < l.length),
        l.formPerm.SameCycle l[0] l[m] := by
      intro m hm
      refine ⟨(m : ℤ), ?_⟩
      rw [zpow_natCast]
      simpa only [Nat.zero_add, Nat.mod_eq_of_lt hm] using
        List.formPerm_pow_apply_getElem l hl m 0 hh
    rw [← hai, ← hbj]
    exact (hroot i hi).symm.trans (hroot j hj)

end BoundaryOrbitAuxiliary

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
theorem mem_flatMap_of_exhaustive_indices {I A : Type*}
    (l : List I) (f : I → List A) (hl : ∀ i, i ∈ l) (a : A) :
    a ∈ l.flatMap f ↔ ∃ i, a ∈ f i := by
  simp only [List.mem_flatMap, hl, true_and]
end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

section FirstHitIndex

variable {A : Type u} [Fintype A] [DecidableEq A]

theorem cyclicIndex_eq_of_first_hit (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (m : ℕ)
    (hm : (s ^ m) a = b)
    (hfirst : ∀ n < m, (s ^ n) a ≠ b) :
    (cyclicIndex s a b h).val = m := by
  apply Nat.le_antisymm
  · by_contra hn
    have hl : m < (cyclicIndex s a b h).val := by omega
    exact orbitList_pow_ne_before_index s a b h m hl hm
  · by_contra hn
    have hl : (cyclicIndex s a b h).val < m := by omega
    exact hfirst _ hl (cyclicIndex_pow s a b h)

end FirstHitIndex

section SectorPreservation

variable {A : Type u} [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
theorem sectorPath_pow_agreement (s t : Equiv.Perm A) (a : A) (m : ℕ)
    (h : ∀ n < m, t ((s ^ n) a) = s ((s ^ n) a)) :
    ∀ n ≤ m, (t ^ n) a = (s ^ n) a := by
  intro n
  induction n with
  | zero => intro hn; rfl
  | succ n ih =>
    intro hn
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ih (by omega)]
    exact h n (by omega)

theorem cyclicIndex_eq_of_path_agreement (s t : Equiv.Perm A) (a b : A)
    (hs : s.SameCycle a b) (ht : t.SameCycle a b)
    (h : ∀ n < (cyclicIndex s a b hs).val,
      t ((s ^ n) a) = s ((s ^ n) a)) :
    (cyclicIndex t a b ht).val = (cyclicIndex s a b hs).val := by
  have hp := sectorPath_pow_agreement s t a (cyclicIndex s a b hs).val h
  apply cyclicIndex_eq_of_first_hit
  · rw [hp _ (Nat.le_refl _), cyclicIndex_pow s a b hs]
  · intro n hn
    rw [hp n (Nat.le_of_lt hn)]
    exact orbitList_pow_ne_before_index s a b hs n hn

end SectorPreservation

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

section InjectiveOrbitTransport

variable {A D : Type u} [Fintype A] [Fintype D]
variable (s : Equiv.Perm A) (t : Equiv.Perm D) (f : A → D)

omit [Fintype A] [Fintype D] in
theorem orbitTransport_pow (hf : ∀ a, f (s a) = t (f a))
    (a : A) (n : ℕ) :
    f ((s ^ n) a) = (t ^ n) (f a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf, ih]

theorem orbitTransport_sameCycle_iff (hi : Function.Injective f)
    (hf : ∀ a, f (s a) = t (f a)) (a b : A) :
    s.SameCycle a b ↔ t.SameCycle (f a) (f b) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, ← orbitTransport_pow s t f hf a n, hn]
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    apply hi
    rw [orbitTransport_pow s t f hf a n, hn]

omit [Fintype A] in
theorem orbitTransport_cycle_range
    (hf : ∀ a, f (s a) = t (f a)) (a : A) (d : D)
    (hd : t.SameCycle (f a) d) :
    ∃ b : A, s.SameCycle a b ∧ f b = d := by
  obtain ⟨n, hn⟩ := hd.exists_nat_pow_eq
  refine ⟨(s ^ n) a, ⟨(n : ℤ), ?_⟩, ?_⟩
  · rw [zpow_natCast]
  · exact (orbitTransport_pow s t f hf a n).trans hn

end InjectiveOrbitTransport
section OrbitListTransport

variable {A D : Type u} [Fintype A] [Fintype D]
variable [DecidableEq A] [DecidableEq D]
variable (s : Equiv.Perm A) (t : Equiv.Perm D) (f : A → D)

theorem orbitTransport_list_mem_iff (hi : Function.Injective f)
    (hf : ∀ a, f (s a) = t (f a)) (a : A) (d : D) :
    d ∈ (orbitList s a).map f ↔ d ∈ orbitList t (f a) := by
  constructor
  · intro hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
    exact (mem_orbitList_iff t _ _).mpr
      ((orbitTransport_sameCycle_iff s t f hi hf a b).mp
        ((mem_orbitList_iff s _ _).mp hb))
  · intro hd
    obtain ⟨b, hb, he⟩ := orbitTransport_cycle_range s t f hf a d
      ((mem_orbitList_iff t _ _).mp hd)
    exact List.mem_map.mpr ⟨b, (mem_orbitList_iff s _ _).mpr hb, he⟩

theorem list_eq_of_nodup_mem_getElem {A : Type u} (L K : List A)
    (hL : L.Nodup) (hK : K.Nodup)
    (hm : ∀ a, a ∈ L ↔ a ∈ K)
    (he : ∀ (n : ℕ) (hn : n < L.length) (hk : n < K.length), L[n] = K[n]) :
    L = K := by
  classical
  have hs : L.toFinset = K.toFinset := by
    ext a
    simp only [List.mem_toFinset]
    exact hm a
  have hl := congrArg Finset.card hs
  rw [List.toFinset_card_of_nodup hL, List.toFinset_card_of_nodup hK] at hl
  exact List.ext_getElem hl he


theorem orbitTransport_list_eq (hi : Function.Injective f)
    (hf : ∀ a, f (s a) = t (f a)) (a : A) :
    (orbitList s a).map f = orbitList t (f a) := by
  apply list_eq_of_nodup_mem_getElem
  · exact (orbitList_nodup s a).map hi
  · exact orbitList_nodup t (f a)
  · exact orbitTransport_list_mem_iff s t f hi hf a
  · intro n hn hm
    rw [List.getElem_map, orbitList_getElem, orbitList_getElem]
    exact orbitTransport_pow s t f hf a n

end OrbitListTransport

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

section CyclicIndexPositivity
variable {A : Type u} [Fintype A] [DecidableEq A]

theorem cyclicIndex_pos_of_ne (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hne : a ≠ b) :
    0 < (cyclicIndex s a b h).val := by
  by_contra hn
  have hz : (cyclicIndex s a b h).val = 0 := by omega
  have he := cyclicIndex_pow s a b h
  rw [hz, pow_zero] at he
  exact hne he

end CyclicIndexPositivity

section FlatMapReduction

variable {A : Type u}

theorem finRange_flatMap_merge_first {n : ℕ}
    (f : Fin (n + 2) → List A) (g : Fin (n + 1) → List A)
    (hzero : g 0 = f 0 ++ f 1)
    (hsucc : ∀ i : Fin n, g i.succ = f i.succ.succ) :
    (List.finRange (n + 1)).flatMap g =
      (List.finRange (n + 2)).flatMap f := by
  have hf : (List.finRange (n + 2)).flatMap f =
      f 0 ++ (f 1 ++ (List.finRange n).flatMap (fun i => f i.succ.succ)) := by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rw [List.finRange_succ, List.flatMap_cons]
    rw [List.flatMap_map]
    rfl
  have hg : (List.finRange (n + 1)).flatMap g =
      g 0 ++ (List.finRange n).flatMap (fun i => g i.succ) := by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
  have ht : (List.finRange n).flatMap (fun i => g i.succ) =
      (List.finRange n).flatMap (fun i => f i.succ.succ) := by
    apply List.flatMap_congr
    intro i _
    exact hsucc i
  rw [hg, hf, hzero, ht, List.append_assoc]

end FlatMapReduction

section ReverseFlatMapTail

variable {A : Type u}

theorem finRange_reverse_flatMap_remove_first {n : ℕ}
    (f : Fin (n + 1) → List A) :
    (List.finRange (n + 1)).reverse.flatMap f =
      (List.finRange n).reverse.flatMap (fun i => f i.succ) ++ f 0 := by
  rw [List.finRange_succ, List.reverse_cons, List.flatMap_append,
    ← List.map_reverse, List.flatMap_map]
  simp

end ReverseFlatMapTail

section ReverseFlatMapReduction

variable {A : Type u}

theorem finRange_reverse_flatMap_merge_first {n : ℕ}
    (f : Fin (n + 2) → List A) (g : Fin (n + 1) → List A)
    (hzero : g 0 = f 1 ++ f 0)
    (hsucc : ∀ i : Fin n, g i.succ = f i.succ.succ) :
    (List.finRange (n + 1)).reverse.flatMap g =
      (List.finRange (n + 2)).reverse.flatMap f := by
  have hf : (List.finRange (n + 2)).reverse.flatMap f =
      ((List.finRange n).reverse.flatMap (fun i => f i.succ.succ) ++ f 1) ++ f 0 := by
    rw [List.finRange_succ, List.reverse_cons, List.flatMap_append, ← List.map_reverse, List.flatMap_map]
    rw [List.finRange_succ, List.reverse_cons, List.flatMap_append, ← List.map_reverse, List.flatMap_map]
    simp
  have hg : (List.finRange (n + 1)).reverse.flatMap g =
      (List.finRange n).reverse.flatMap (fun i => g i.succ) ++ g 0 := by
    rw [List.finRange_succ, List.reverse_cons, List.flatMap_append, ← List.map_reverse, List.flatMap_map]
    simp
  have ht : (List.finRange n).reverse.flatMap (fun i => g i.succ) =
      (List.finRange n).reverse.flatMap (fun i => f i.succ.succ) := by
    apply List.flatMap_congr
    intro i _
    exact hsucc i
  rw [hg, hf, hzero, ht, List.append_assoc]

end ReverseFlatMapReduction

section TwoElementExhaustion

variable {A : Type u}

theorem eq_one_of_two_of_card (a b : A) (hab : a ≠ b)
    (hc : Nat.card A = 2) (x : A) : x = a ∨ x = b := by
  obtain ⟨y, hy, hu⟩ := (Nat.card_eq_two_iff' a).mp hc
  by_cases hx : x = a
  · exact Or.inl hx
  · exact Or.inr ((hu x hx).trans (hu b hab.symm).symm)

end TwoElementExhaustion

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

section FormPermOrbitListIdentification

variable {A : Type u} [Fintype A] [DecidableEq A]

theorem formPerm_orbitList_eq_of_nodup (l : List A) (hl : l.Nodup)
    (hn : 0 < l.length) :
    orbitList l.formPerm l[0] = l := by
  apply list_eq_of_nodup_mem_getElem
  · exact orbitList_nodup _ _
  · exact hl
  · intro x
    rw [mem_orbitList_iff]
    exact formPerm_sameCycle_iff_mem_of_nodup l hl (List.getElem_mem hn)
  · intro n hleft hright
    rw [orbitList_getElem]
    simpa only [Nat.zero_add, Nat.mod_eq_of_lt hright] using
      List.formPerm_pow_apply_getElem l hl n 0 hn

theorem formPerm_orbitList_rotate_of_nodup (l : List A) (hl : l.Nodup)
    (a : A) (ha : a ∈ l) :
    ∃ n : ℕ, orbitList l.formPerm a = l.rotate n := by
  have hn : 0 < l.length := List.length_pos_of_mem ha
  have hroot : l[0] ∈ l := List.getElem_mem hn
  have hc := (formPerm_sameCycle_iff_mem_of_nodup l hl hroot).mpr ha
  refine ⟨(cyclicIndex _ _ _ hc).val, ?_⟩
  rw [orbitList_rotate _ _ _ hc]
  exact congrArg (fun L : List A => L.rotate (cyclicIndex _ _ _ hc).val)
    (formPerm_orbitList_eq_of_nodup l hl hn)

end FormPermOrbitListIdentification

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

section FormPermContiguousBlock
universe w

variable {A : Type u} [DecidableEq A]

theorem formPerm_contiguousBlock_apply (p l q : List A)
    (h : (p ++ l ++ q).Nodup) (n : ℕ) (hn : n + 1 < l.length) :
    (p ++ l ++ q).formPerm l[n] = l[n + 1] := by
  have hi : p.length + n + 1 < (p ++ l ++ q).length := by
    simp only [List.length_append]
    omega
  have h₀ : (p ++ l ++ q)[p.length + n] = l[n] := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
    simp
  have h₁ : (p ++ l ++ q)[p.length + n + 1] = l[n + 1] := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega
  have hs := List.formPerm_apply_lt_getElem (p ++ l ++ q) h (p.length + n) hi
  rw [h₀, h₁] at hs
  exact hs

omit [DecidableEq A] in
theorem flatMap_member_contiguousBlock {I : Type w}
    (s : List I) (f : I → List A) (i : I) (hi : i ∈ s) :
    ∃ p q : List A, s.flatMap f = p ++ f i ++ q := by
  induction s with
  | nil => simp at hi
  | cons j js ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst j
      exact ⟨[], js.flatMap f, by simp⟩
    · obtain ⟨p, q, hp⟩ := ih h
      refine ⟨f j ++ p, q, ?_⟩
      rw [List.flatMap_cons, hp]
      simp only [List.append_assoc]

theorem formPerm_flatMap_internal_apply {I : Type w}
    (s : List I) (f : I → List A) (i : I) (hi : i ∈ s)
    (h : (s.flatMap f).Nodup) (n : ℕ) (hn : n + 1 < (f i).length) :
    (s.flatMap f).formPerm (f i)[n] = (f i)[n + 1] := by
  obtain ⟨p, q, hp⟩ := flatMap_member_contiguousBlock s f i hi
  rw [hp] at h ⊢
  exact formPerm_contiguousBlock_apply p (f i) q h n hn

end FormPermContiguousBlock
section FormPermBlockJunction

variable {A : Type u} [DecidableEq A]

theorem formPerm_adjacentBlocks_apply (p l r q : List A)
    (h : (p ++ (l ++ r) ++ q).Nodup)
    (n : ℕ) (hn : n + 1 = l.length) (hr : 0 < r.length) :
    (p ++ (l ++ r) ++ q).formPerm (l[n]'(by omega)) = r[0] := by
  have hi : n + 1 < (l ++ r).length := by
    simp only [List.length_append]
    omega
  have hs := formPerm_contiguousBlock_apply p (l ++ r) q h n hi
  rw [List.getElem_append_left (by omega)] at hs
  rw [List.getElem_append_right (by omega)] at hs
  have hz : n + 1 - l.length = 0 := by omega
  simpa only [hz] using hs

end FormPermBlockJunction
section FormPermCircularJunction

variable {A : Type u} [DecidableEq A]

theorem formPerm_terminal_to_initial (l : List A) (h : l.Nodup)
    (n : ℕ) (hn : n + 1 = l.length) :
    l.formPerm (l[n]'(by omega)) = l[0]'(by omega) := by
  have hs := List.formPerm_apply_getElem l h n (by omega)
  have hz : (n + 1) % l.length = 0 := by
    rw [hn, Nat.mod_self]
  simpa only [hz] using hs

theorem formPerm_circularBlocks_apply (r p l : List A)
    (h : (r ++ p ++ l).Nodup)
    (n : ℕ) (hn : n + 1 = l.length) (hr : 0 < r.length) :
    (r ++ p ++ l).formPerm (l[n]'(by omega)) = r[0] := by
  have hi : (r.length + p.length + n) + 1 = (r ++ p ++ l).length := by
    simp only [List.length_append]
    omega
  have hs := formPerm_terminal_to_initial (r ++ p ++ l) h
    (r.length + p.length + n) hi
  rw [List.getElem_append_right (by simp only [List.length_append]; omega)] at hs
  have hz : r.length + p.length + n - (r ++ p).length = n := by
    simp only [List.length_append]
    omega
  simp only [hz] at hs
  rw [List.getElem_append_left (by simp only [List.length_append]; omega)] at hs
  rw [List.getElem_append_left hr] at hs
  exact hs

end FormPermCircularJunction

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

theorem localOrbitTransport_sameCycle_iff {A B : Type*} [Finite A] [Finite B]
    (s : Equiv.Perm A) (t : Equiv.Perm B) (f : A → B)
    (hi : Function.Injective f) (a b : A)
    (hp : ∀ n : ℕ, f ((s ^ n) a) = (t ^ n) (f a)) :
    s.SameCycle a b ↔ t.SameCycle (f a) (f b) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, ← hp n, hn]
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    apply hi
    rw [hp n, hn]

theorem localOrbitTransport_list_mem_iff {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (s : Equiv.Perm A) (t : Equiv.Perm B)
    (f : A → B) (a : A)
    (hp : ∀ n : ℕ, f ((s ^ n) a) = (t ^ n) (f a)) (x : B) :
    x ∈ (orbitList s a).map f ↔ x ∈ orbitList t (f a) := by
  constructor
  · intro hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    obtain ⟨n, hn⟩ := ((mem_orbitList_iff _ _ _).mp hb).exists_nat_pow_eq
    apply (mem_orbitList_iff _ _ _).mpr
    exact ⟨(n : ℤ), by rw [zpow_natCast, ← hp n, hn]⟩
  · intro hx
    obtain ⟨n, hn⟩ := ((mem_orbitList_iff _ _ _).mp hx).exists_nat_pow_eq
    refine List.mem_map.mpr ⟨(s ^ n) a, ?_, (hp n).trans hn⟩
    exact (mem_orbitList_iff _ _ _).mpr ⟨(n : ℤ), by rw [zpow_natCast]⟩

theorem localOrbitTransport_list_eq {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (s : Equiv.Perm A) (t : Equiv.Perm B)
    (f : A → B) (hi : Function.Injective f) (a : A)
    (hp : ∀ n : ℕ, f ((s ^ n) a) = (t ^ n) (f a)) :
    (orbitList s a).map f = orbitList t (f a) := by
  apply list_eq_of_nodup_mem_getElem
  · exact (orbitList_nodup s a).map hi
  · exact orbitList_nodup t (f a)
  · exact localOrbitTransport_list_mem_iff s t f a hp
  · intro n hn hk
    rw [List.getElem_map, orbitList_getElem, orbitList_getElem]
    exact hp n

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

theorem reverseFinRange_getElem_val (k n : ℕ)
    (hn : n < (List.finRange k).reverse.length) :
    ((List.finRange k).reverse[n]).val = k - 1 - n := by
  rw [List.getElem_reverse hn, List.getElem_finRange]
  simp

theorem list_adjacent_decomposition {A : Type u} (l : List A)
    (n : ℕ) (hn : n + 1 < l.length) :
    ∃ p q : List A, l = p ++ [l[n], l[n + 1]] ++ q := by
  refine ⟨l.take n, l.drop (n + 2), ?_⟩
  have h₀ : n < l.length := by omega
  have hd := List.drop_eq_getElem_cons h₀
  rw [List.drop_eq_getElem_cons hn] at hd
  calc
    l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
    _ = l.take n ++ [l[n], l[n + 1]] ++ l.drop (n + 2) := by
      rw [hd]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem reverseFinRange_extreme_decomposition (n : ℕ) :
    ∃ p : List (Fin (n + 2)),
      (List.finRange (n + 2)).reverse = [Fin.last (n + 1)] ++ p ++ [0] := by
  have h₀ : (List.finRange (n + 2)).reverse =
      ((List.finRange (n + 1)).map Fin.succ).reverse ++ [0] := by
    rw [List.finRange_succ, List.reverse_cons]
  have h₁ : (List.finRange (n + 1)).reverse =
      Fin.last n :: ((List.finRange n).map Fin.castSucc).reverse := by
    rw [List.finRange_succ_last, List.reverse_append]
    simp
  refine ⟨(((List.finRange n).map Fin.castSucc).reverse).map Fin.succ, ?_⟩
  rw [h₀, ← List.map_reverse, h₁, List.map_cons]
  have he : (Fin.last n).succ = Fin.last (n + 1) := by
    apply Fin.ext
    rfl
  rw [he]
  rfl

theorem reverseFinRange_extreme_flatMap {A : Type u} (n : ℕ)
    (f : Fin (n + 2) → List A) :
    ∃ p : List A,
      (List.finRange (n + 2)).reverse.flatMap f =
        f (Fin.last (n + 1)) ++ p ++ f 0 := by
  obtain ⟨p, hp⟩ := reverseFinRange_extreme_decomposition n
  refine ⟨p.flatMap f, ?_⟩
  rw [hp]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]


end Theorie.Reseaux.PermutationOrbits
