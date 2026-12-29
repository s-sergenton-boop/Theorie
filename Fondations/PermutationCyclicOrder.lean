import Fondations.PermutationOrbits
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Ordre cyclique et transport des orbites

`orbitList s a` représente l’orbite finie de a dans le sens de s, sans
répétition et en conservant les points fixes. Le changement d’origine
est décrit par `orbitList_rotate`.

## Secteurs et premier passage

`cyclicIndex` mesure le déplacement orienté jusqu’à une destination de
la même orbite. `sectorBetween` représente le secteur semi-ouvert et
`sectorRemaining` son complément dans la liste enracinée. Lorsque les
extrémités coïncident, le premier est vide et le second est l’orbite entière.

`cyclicIndex_eq_of_first_hit` et `cyclicIndex_eq_of_path_agreement`
permettent de raisonner sur une portion de trajet sans comparer toutes
les valeurs de deux permutations.

## Transport

Les résultats `orbitTransport` utilisent un entrelacement global. Le
transport des puissances entières et des orbites vaut aussi sur les
types infinis. Les résultats `localOrbitTransport` demandent seulement
la compatibilité des itérés naturels depuis une origine donnée.
Pour les listes, distinguer la conservation du support et celle de l’ordre.

## Reconstruction et concaténation

Les résultats sur `List.formPerm` décrivent le parcours interne des
blocs, leurs raccordements et la fermeture circulaire. Ils servent
notamment aux constructions et transformations de cartes combinatoires.
-/

namespace Theorie.Reseaux.PermutationOrbits

universe u

section CyclicLists

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- Énumération de l’orbite à partir de son origine, dans le sens de la permutation. Les points fixes donnent des listes singletons. -/
def orbitList (s : Equiv.Perm A) (a : A) : List A :=
  if s a = a then [a] else s.toList a

/-- Chaque élément de l’orbite apparaît une seule fois dans son énumération. -/
theorem orbitList_nodup (s : Equiv.Perm A) (a : A) :
    (orbitList s a).Nodup := by
  unfold orbitList
  split
  · simp
  · exact Equiv.Perm.nodup_toList s a

/-- Caractérise le support de la liste par la relation intrinsèque SameCycle. -/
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

/-- Le terme de rang n est le n-ième itéré de la permutation appliquée à l’origine. -/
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

/-- Préfixe de longueur k de l’orbite enracinée, tronqué à la longueur disponible. -/
def cyclicSector (s : Equiv.Perm A) (a : A) (k : ℕ) : List A :=
  (orbitList s a).take k

/-- Partie de l’orbite restant après suppression des k premiers éléments. -/
def cyclicComplement (s : Equiv.Perm A) (a : A) (k : ℕ) : List A :=
  (orbitList s a).drop k

/-- La concaténation du secteur et de son complément restitue l’ordre cyclique enraciné. -/
theorem cyclicSector_append_complement (s : Equiv.Perm A) (a : A) (k : ℕ) :
    cyclicSector s a k ++ cyclicComplement s a k = orbitList s a :=
  List.take_append_drop k (orbitList s a)

/-- Caractérise l’appartenance à l’orbite par appartenance à l’une des deux parties de la découpe. -/
theorem cyclicSector_partition (s : Equiv.Perm A) (a b : A) (k : ℕ) :
    (b ∈ cyclicSector s a k ∨ b ∈ cyclicComplement s a k) ↔ s.SameCycle a b := by
  rw [← List.mem_append, cyclicSector_append_complement, mem_orbitList_iff]

/-- Les deux listes issues de la découpe ne partagent aucun élément. -/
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

/-- Chaque élément de l’orbite possède une position unique dans la liste enracinée. -/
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

/-- Position de b dans l’orbite enracinée en a. Elle mesure le déplacement orienté de a vers b et vaut zéro lorsque les extrémités coïncident. -/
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

/-- La puissance donnée par l’indice cyclique envoie l’origine sur la destination. -/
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

/-- Secteur orienté semi-ouvert de a vers b, incluant a et excluant b lorsque les extrémités sont distinctes. Il est vide pour a = b. -/
noncomputable def sectorBetween (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) : List A :=
  cyclicSector s a (cyclicIndex s a b h).val

/-- Complément ordonné du secteur de a vers b dans la liste enracinée en a. Il contient b. -/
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

/-- Changer l’origine dans une même orbite revient à effectuer une rotation de sa liste. -/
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

/-- Deux éléments distincts d’une même orbite sont séparés par un déplacement orienté strictement positif. -/
theorem cyclicIndex_pos_of_ne (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hne : a ≠ b) :
    0 < (cyclicIndex s a b h).val := by
  by_contra hn
  have hz : (cyclicIndex s a b h).val = 0 := by omega
  have he := cyclicIndex_pow s a b h
  rw [hz, pow_zero] at he
  exact hne he


/-- La longueur du secteur entre deux éléments distincts est strictement positive. -/
theorem sectorBetween_length_pos (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    0 < (sectorBetween s a b h).length := by
  unfold sectorBetween
  rw [cyclicSector_length s a _ (cyclicIndex s a b h).isLt.le]
  exact cyclicIndex_pos_of_ne s a b h hab

theorem sectorBetween_nonempty (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    sectorBetween s a b h ≠ [] := by
  exact List.ne_nil_of_length_pos (sectorBetween_length_pos s a b h hab)

/-- La partie restante contient toujours au moins la destination de la découpe. -/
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

/-- Exprime le changement d’origine en échangeant les deux blocs de la découpe. -/
theorem orbitList_sector_rotation (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    orbitList s b = sectorRemaining s a b h ++ sectorBetween s a b h := by
  rw [orbitList_rotate s a b h, List.rotate_eq_drop_append_take]
  · rfl
  · exact (cyclicIndex s a b h).isLt.le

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

/-- Pour deux extrémités distinctes, les déplacements orientés opposés se complètent en un tour entier. -/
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

/-- Pour des extrémités distinctes, le complément ordonné est le secteur parcouru depuis la seconde extrémité vers la première. -/
theorem sectorRemaining_eq_reverseSector (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) (hab : a ≠ b) :
    sectorRemaining s a b h = sectorBetween s b a h.symm := by
  unfold sectorBetween cyclicSector
  rw [cyclicIndex_reverse_val s a b h hab, orbitList_sector_rotation s a b h]
  simp

/-- Les deux secteurs opposés de deux extrémités distinctes couvrent leur orbite. -/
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

/-- La destination ne peut être atteinte avant son indice cyclique. -/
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

/-- Exclut un retour strictement positif à l’origine avant un tour complet. -/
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
/-- Sur le support de l’orbite, la permutation construite à partir de sa liste reproduit la permutation initiale. -/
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

/-- Préserve l’absence de répétitions lors de la concaténation de listes dont les supports sont disjoints. -/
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

/-- Identifie l’indice cyclique à un temps d’atteinte lorsque tous les instants antérieurs sont exclus. -/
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
/-- Deux permutations qui coïncident le long du trajet considéré produisent les mêmes itérés jusqu’à son extrémité. -/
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

/-- La compatibilité le long du trajet suffit à préserver l’indice de première atteinte. -/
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

section OrbitTransport

variable {A D : Type*}
variable (s : Equiv.Perm A) (t : Equiv.Perm D) (f : A → D)

/-- Une application entrelaçant deux permutations transporte tous leurs itérés naturels. -/
theorem orbitTransport_pow (hf : ∀ a, f (s a) = t (f a))
    (a : A) (n : ℕ) :
    f ((s ^ n) a) = (t ^ n) (f a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf, ih]

/-- L’entrelacement se prolonge aux puissances entières, sans hypothèse de finitude ni d’injectivité. -/
theorem orbitTransport_zpow (hf : ∀ a, f (s a) = t (f a)) (a : A) (n : ℤ) :
    f ((s ^ n) a) = (t ^ n) (f a) := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using orbitTransport_pow s t f hf a k
  | negSucc k =>
    have hk : Int.negSucc k = -((↑(k + 1 : ℕ)) : ℤ) := by simp [Int.negSucc_eq]
    rw [hk, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    apply (t ^ (k + 1 : ℕ)).injective
    rw [← orbitTransport_pow s t f hf]
    simp

/-- Une application injective entrelaçant deux permutations préserve et reflète la relation d’orbite, même sur des domaines infinis. -/
theorem orbitTransport_sameCycle_iff (hi : Function.Injective f)
    (hf : ∀ a, f (s a) = t (f a)) (a b : A) :
    s.SameCycle a b ↔ t.SameCycle (f a) (f b) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← orbitTransport_zpow s t f hf a n, hn]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hi ((orbitTransport_zpow s t f hf a n).trans hn)⟩

/-- Tout élément de l’orbite image possède un antécédent dans l’orbite initiale. Aucune surjectivité globale n’est requise. -/
theorem orbitTransport_cycle_range
    (hf : ∀ a, f (s a) = t (f a)) (a : A) (d : D)
    (hd : t.SameCycle (f a) d) :
    ∃ b : A, s.SameCycle a b ∧ f b = d := by
  obtain ⟨n, hn⟩ := hd
  exact ⟨(s ^ n) a, ⟨n, rfl⟩, (orbitTransport_zpow s t f hf a n).trans hn⟩

end OrbitTransport

/-- Critère d’égalité pour deux listes sans répétitions ayant même support et mêmes termes aux indices communs. -/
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


/-- Sur des types finis, la compatibilité des itérés depuis une seule origine suffit à comparer son orbite par une application injective. -/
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

/-- Le transport local des itérés préserve le support de la liste image, même si plusieurs éléments ont la même image. -/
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

/-- Sous injectivité, la compatibilité locale des itérés préserve la liste ordonnée de l’orbite. -/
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

section OrbitListTransport

variable {A D : Type*} [Fintype A] [Fintype D]
variable [DecidableEq A] [DecidableEq D]
variable (s : Equiv.Perm A) (t : Equiv.Perm D) (f : A → D)

/-- L’image du support de l’orbite est exactement le support de l’orbite image. L’application peut identifier plusieurs éléments. -/
theorem orbitTransport_list_mem_iff
    (hf : ∀ a, f (s a) = t (f a)) (a : A) (d : D) :
    d ∈ (orbitList s a).map f ↔ d ∈ orbitList t (f a) :=
  localOrbitTransport_list_mem_iff s t f a (orbitTransport_pow s t f hf a) d

/-- Un entrelacement injectif transporte la liste enracinée en préservant son ordre et sa longueur. -/
theorem orbitTransport_list_eq (hi : Function.Injective f)
    (hf : ∀ a, f (s a) = t (f a)) (a : A) :
    (orbitList s a).map f = orbitList t (f a) :=
  localOrbitTransport_list_eq s t f hi a (orbitTransport_pow s t f hf a)

end OrbitListTransport

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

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

/-- Reconstruit une liste sans répétitions à partir de la permutation cyclique qu’elle définit et de son origine. -/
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

/-- Calcule la permutation associée à une liste à l’intérieur d’un bloc contigu. -/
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

/-- Décrit le passage de la fin d’un bloc au début du bloc adjacent. -/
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

/-- Décrit la fermeture cyclique de la liste par le passage du dernier élément au premier. -/
theorem formPerm_terminal_to_initial (l : List A) (h : l.Nodup)
    (n : ℕ) (hn : n + 1 = l.length) :
    l.formPerm (l[n]'(by omega)) = l[0]'(by omega) := by
  have hs := List.formPerm_apply_getElem l h n (by omega)
  have hz : (n + 1) % l.length = 0 := by
    rw [hn, Nat.mod_self]
  simpa only [hz] using hs

/-- Traite le raccordement des blocs à travers la coupure de la représentation linéaire. -/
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

theorem reverseFinRange_extreme_flatMap {A : Type u} (n : ℕ)
    (f : Fin (n + 2) → List A) :
    ∃ p : List A,
      (List.finRange (n + 2)).reverse.flatMap f =
        f (Fin.last (n + 1)) ++ p ++ f 0 := by
  have reverseFinRange_extreme_decomposition (n : ℕ) :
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
  obtain ⟨p, hp⟩ := reverseFinRange_extreme_decomposition n
  refine ⟨p.flatMap f, ?_⟩
  rw [hp]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]


end Theorie.Reseaux.PermutationOrbits
