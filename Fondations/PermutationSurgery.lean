import Fondations.PermutationRestriction

/-!
# Chirurgie des permutations par échange de successeurs

## Fusion et séparation

`swapSuccessors s a b` échange les images de a et b. Pour deux points
distincts d’une permutation finie, des orbites initialement distinctes
fusionnent et une orbite initialement commune se sépare.

`swapSuccessors_sameCycle_iff_not` caractérise cette alternative.
`swapMerge_union_iff` décrit la réunion des orbites fusionnées et
`swapSuccessors_split_sector_partition` identifie les secteurs issus
d’une séparation. Les orbites non affectées sont conservées par
`unaffectedOrbitEquiv`.

## Dénombrement et restrictions

`orbitCount` inclut les points fixes. Les résultats `orbitCount_swap_merge`
et `orbitCount_swap_split` donnent la variation exacte du nombre d’orbites.
`swapReturn_inducedPerm_eq` fournit un échange préservant la permutation
induite par premier retour. `cyclicIndex_merge_add` calcule la longueur
orientée d’un trajet obtenu par fusion.

## Raffinements et correction

`IsOrderedRefinement` décrit un ordre hérité par premier retour.
`HasUniqueOrbitExit` impose au plus un désaccord par orbite de la
permutation raffinée. Sur un domaine fini, cette seule condition implique
le raffinement ordonné par `uniqueOrbitExit_orderedRefinement`.
`successorDefect` mesure les désaccords et `uniqueOrbitExit_perm_eq`
fournit un critère d’unicité à partition en orbites fixée.

## Relations auxiliaires

Dans `Theorie.RelationalSurgery`, les résultats sur les chemins augmentés,
les transports et les quotients permettent de suivre les composantes
lors des transformations de cartes combinatoires.
-/
namespace Theorie.Reseaux.PermutationOrbits

universe u

section SwapSuccessors

variable {A : Type u} [DecidableEq A]

/-- Échange les successeurs de a et b par composition à droite avec leur transposition. Tous les autres successeurs restent inchangés. -/
def swapSuccessors (s : Equiv.Perm A) (a b : A) : Equiv.Perm A :=
  s * Equiv.swap a b

@[simp] theorem swapSuccessors_left (s : Equiv.Perm A) (a b : A) :
    swapSuccessors s a b a = s b := by
  simp [swapSuccessors, Equiv.Perm.mul_apply]

@[simp] theorem swapSuccessors_right (s : Equiv.Perm A) (a b : A) :
    swapSuccessors s a b b = s a := by
  simp [swapSuccessors, Equiv.Perm.mul_apply]

theorem swapSuccessors_other (s : Equiv.Perm A) (a b x : A)
    (ha : x ≠ a) (hb : x ≠ b) :
    swapSuccessors s a b x = s x := by
  rw [swapSuccessors, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Un second échange aux mêmes points restitue la permutation initiale. -/
theorem swapSuccessors_involutive (s : Equiv.Perm A) (a b : A) :
    swapSuccessors (swapSuccessors s a b) a b = s := by
  ext x
  by_cases ha : x = a
  · subst x; simp
  · by_cases hb : x = b
    · subst x; simp
    · rw [swapSuccessors_other _ _ _ _ ha hb, swapSuccessors_other _ _ _ _ ha hb]

/-- Un prédicat invariant par la permutation reste invariant après échange lorsque les deux points échangés ont même statut. -/
theorem swapSuccessors_preserves (s : Equiv.Perm A) (a b : A)
    (P : A → Prop) (hs : ∀ x, P (s x) ↔ P x)
    (hab : P a ↔ P b) (x : A) :
    P (swapSuccessors s a b x) ↔ P x := by
  by_cases ha : x = a
  · subst x; rw [swapSuccessors_left, hs]; exact hab.symm
  · by_cases hb : x = b
    · subst x; rw [swapSuccessors_right, hs]; exact hab
    · rw [swapSuccessors_other s a b x ha hb, hs]

/-- Les itérés restent inchangés tant que la trajectoire évite les deux points de modification avant le temps considéré. -/
theorem swapSuccessors_pow_eq_of_avoids (s : Equiv.Perm A) (a b x : A)
    (n : ℕ)
    (h : ∀ k < n, (s ^ k) x ≠ a ∧ (s ^ k) x ≠ b) :
    ((swapSuccessors s a b) ^ n) x = (s ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (fun k hk => h k (by omega))
    have hn := h n (Nat.lt_succ_self n)
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he]
    exact swapSuccessors_other s a b ((s ^ n) x) hn.1 hn.2

/-- Une orbite initiale évitant les deux points échangés reste contenue dans une même orbite après modification. -/
theorem swapSuccessors_sameCycle_of_avoids [Finite A] (s : Equiv.Perm A) (a b x y : A) (ha : ¬ s.SameCycle x a) (hb : ¬ s.SameCycle x b) (h : s.SameCycle x y) : (swapSuccessors s a b).SameCycle x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hp := swapSuccessors_pow_eq_of_avoids s a b x n (fun k _ => ⟨fun he => ha ⟨(k : ℤ), by rw [zpow_natCast, he]⟩, fun he => hb ⟨(k : ℤ), by rw [zpow_natCast, he]⟩⟩)
  exact ⟨(n : ℤ), by rw [zpow_natCast, hp, hn]⟩

end SwapSuccessors

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section SwapUnaffected

variable {A : Type u} [DecidableEq A]

/-- Le point appartient à une orbite distincte de celles des deux points dont les successeurs sont échangés. -/
def avoidsSwap (s : Equiv.Perm A) (a b x : A) : Prop :=
  ¬ s.SameCycle x a ∧ ¬ s.SameCycle x b

/-- Sur un domaine fini, la réunion des orbites affectées et son complément sont préservés comme ensembles par la chirurgie. -/
theorem avoidsSwap_iff [Finite A] (s : Equiv.Perm A) (a b x : A) :
    avoidsSwap (swapSuccessors s a b) a b x ↔ avoidsSwap s a b x := by
  have forward (p : Equiv.Perm A) (hx : avoidsSwap p a b x) :
      avoidsSwap (swapSuccessors p a b) a b x := by
    have hs : ∀ y, avoidsSwap p a b (p y) ↔ avoidsSwap p a b y := by
      intro y
      unfold avoidsSwap
      rw [Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_left]
    have hab : avoidsSwap p a b a ↔ avoidsSwap p a b b := by
      constructor
      · intro h; exact False.elim (h.1 (Equiv.Perm.SameCycle.refl p a))
      · intro h; exact False.elim (h.2 (Equiv.Perm.SameCycle.refl p b))
    have hp := stableDomain_pow_iff (swapSuccessors p a b) (avoidsSwap p a b)
      (swapSuccessors_preserves p a b _ hs hab) x
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      have he := (hp n).mpr hx
      rw [hn] at he
      exact he.1 (Equiv.Perm.SameCycle.refl p a)
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      have he := (hp n).mpr hx
      rw [hn] at he
      exact he.2 (Equiv.Perm.SameCycle.refl p b)
  constructor
  · intro h
    have he := forward (swapSuccessors s a b) h
    rwa [swapSuccessors_involutive] at he
  · exact forward s

variable [Finite A]

/-- Sur une orbite non affectée, la relation d’orbite est exactement conservée. -/
theorem swapSuccessors_unaffected_sameCycle_iff (s : Equiv.Perm A) (a b x y : A)
    (hx : avoidsSwap s a b x) :
    (swapSuccessors s a b).SameCycle x y ↔ s.SameCycle x y := by
  constructor
  · intro h
    have ht := (avoidsSwap_iff s a b x).mpr hx
    have he := swapSuccessors_sameCycle_of_avoids (swapSuccessors s a b) a b x y ht.1 ht.2 h
    rwa [swapSuccessors_involutive] at he
  · exact swapSuccessors_sameCycle_of_avoids s a b x y hx.1 hx.2

end SwapUnaffected

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Finite A] [DecidableEq A]

/-- Prédicat définissant les deux points de chirurgie, éventuellement confondus. -/
def swapPair (a b : A) (x : A) : Prop := x = a ∨ x = b

def swapPairLeft (a b : A) : Subtype (swapPair a b) :=
  ⟨a, Or.inl rfl⟩

def swapPairRight (a b : A) : Subtype (swapPair a b) :=
  ⟨b, Or.inr rfl⟩

/-- Compare les trajectoires dont les premiers pas coïncident après échange, à tous les instants positifs jusqu’au retour de référence inclus. -/
theorem swapSuccessors_pow_eq_until_return (s : Equiv.Perm A) (a b : A)
    (x : Subtype (swapPair a b)) (y : A)
    (hy : swapSuccessors s a b y = s x.val)
    (n : ℕ) (hn : 0 < n) (hbound : n ≤ firstReturnTime s (swapPair a b) x) :
    ((swapSuccessors s a b) ^ n) y = (s ^ n) x.val := by
  have he : ∀ k < n - 1, (s ^ k) (s x.val) ≠ a ∧ (s ^ k) (s x.val) ≠ b := by
    intro k hk
    have hm := firstReturnTime_noIntermediate s (swapPair a b) x (k + 1)
      (by omega) (by omega)
    rw [pow_succ, Equiv.Perm.mul_apply] at hm
    exact ⟨fun ha => hm (Or.inl ha), fun hb => hm (Or.inr hb)⟩
  have hp := swapSuccessors_pow_eq_of_avoids s a b (s x.val) (n - 1) he
  have hadd : n - 1 + 1 = n := by omega
  calc
    ((swapSuccessors s a b) ^ n) y =
        ((swapSuccessors s a b) ^ (n - 1 + 1)) y := by rw [hadd]
    _ = ((swapSuccessors s a b) ^ (n - 1)) (s x.val) := by
      rw [pow_succ, Equiv.Perm.mul_apply, hy]
    _ = (s ^ (n - 1)) (s x.val) := hp
    _ = (s ^ n) x.val := by rw [← Equiv.Perm.mul_apply, ← pow_succ, hadd]

/-- Identifie le point atteint après échange au temps du premier retour de la trajectoire initiale. -/
theorem swapSuccessors_firstReturn_path (s : Equiv.Perm A) (a b : A)
    (x : Subtype (swapPair a b)) (y : A)
    (hy : swapSuccessors s a b y = s x.val) :
    ((swapSuccessors s a b) ^ firstReturnTime s (swapPair a b) x) y =
      (firstReturn s (swapPair a b) x).val := by
  rw [firstReturn_val]
  exact swapSuccessors_pow_eq_until_return s a b x y hy _
    (firstReturnTime_pos s (swapPair a b) x) le_rfl

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Finite A] [DecidableEq A]

/-- Échanger les successeurs de points appartenant à deux orbites distinctes réunit ces points dans une même orbite. -/
theorem swapSuccessors_merge_sameCycle (s : Equiv.Perm A) (a b : A)
    (h : ¬ s.SameCycle a b) :
    (swapSuccessors s a b).SameCycle a b := by
  have swapPair_firstReturn_right_of_distinctOrbits
      (s : Equiv.Perm A) (a b : A) (h : ¬ s.SameCycle a b) :
      (firstReturn s (swapPair a b) (swapPairRight a b)).val = b := by
    let x := firstReturn s (swapPair a b) (swapPairRight a b)
    have hx : s.SameCycle b x.val :=
      firstReturn_sameCycle s (swapPair a b) (swapPairRight a b)
    rcases x.property with ha | hb
    · exact False.elim (h ((ha ▸ hx).symm))
    · exact hb
  have hp := swapSuccessors_firstReturn_path s a b (swapPairRight a b) a
    (swapSuccessors_left s a b)
  rw [swapPair_firstReturn_right_of_distinctOrbits s a b h] at hp
  refine ⟨(firstReturnTime s (swapPair a b) (swapPairRight a b) : ℤ), ?_⟩
  rw [zpow_natCast]
  exact hp

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Finite A]

variable [DecidableEq A]

/-- La correspondance des premiers pas après échange préserve le temps de retour à la paire de chirurgie. -/
theorem swapSuccessors_firstReturnTime_eq (s : Equiv.Perm A) (a b : A)
    (x y : Subtype (swapPair a b))
    (hy : swapSuccessors s a b y.val = s x.val) :
    firstReturnTime (swapSuccessors s a b) (swapPair a b) y =
      firstReturnTime s (swapPair a b) x := by
  apply firstReturnTime_eq_of_path_eq
  exact swapSuccessors_pow_eq_until_return s a b x y.val hy


end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Finite A] [DecidableEq A]

/-- Échanger les successeurs de deux points distincts d’une même orbite les sépare en deux orbites. -/
theorem swapSuccessors_split_not_sameCycle (s : Equiv.Perm A) (a b : A)
    (hab : a ≠ b) (h : s.SameCycle a b) :
    ¬ (swapSuccessors s a b).SameCycle a b := by
  have swapPair_firstReturn_right_of_sameOrbit
      (s : Equiv.Perm A) (a b : A) (hab : a ≠ b)
      (h : s.SameCycle a b) :
      (firstReturn s (swapPair a b) (swapPairRight a b)).val = a := by
    let P := swapPair a b
    let x := swapPairRight a b
    let y := swapPairLeft a b
    have hc : (inducedPerm s P).SameCycle x y :=
      (inducedPerm_sameCycle_iff s P x y).mpr h.symm
    rcases (firstReturn s P x).property with ha | hb
    · exact ha
    · have hf : inducedPerm s P x = x := Subtype.ext hb
      have he : x = y := hc.eq_of_left hf
      exact False.elim (hab (congrArg Subtype.val he.symm))
  let t := swapSuccessors s a b
  let P := swapPair a b
  let x := swapPairRight a b
  let y := swapPairLeft a b
  have ht := swapSuccessors_firstReturnTime_eq s a b x y
    (swapSuccessors_left s a b)
  have hp := swapSuccessors_firstReturn_path s a b x y.val
    (swapSuccessors_left s a b)
  have hr := swapPair_firstReturn_right_of_sameOrbit s a b hab h
  have hf : inducedPerm t P y = y := by
    apply Subtype.ext
    rw [inducedPerm_apply_val]
    change (t ^ firstReturnTime t P y) y.val = y.val
    rw [ht, hp]
    exact hr
  intro hc
  have hi : (inducedPerm t P).SameCycle y x :=
    (inducedPerm_sameCycle_iff t P y x).mpr hc
  have he : y = x := hi.eq_of_left hf
  exact hab (congrArg Subtype.val he)

/-- Critère de fusion ou de séparation : pour deux points distincts, l’échange inverse leur appartenance à une même orbite. -/
theorem swapSuccessors_sameCycle_iff_not (s : Equiv.Perm A) (a b : A)
    (hab : a ≠ b) :
    (swapSuccessors s a b).SameCycle a b ↔ ¬ s.SameCycle a b := by
  constructor
  · intro ht hs
    exact swapSuccessors_split_not_sameCycle s a b hab hs ht
  · exact swapSuccessors_merge_sameCycle s a b

theorem swapSuccessors_not_sameCycle_iff (s : Equiv.Perm A) (a b : A)
    (hab : a ≠ b) :
    ¬ (swapSuccessors s a b).SameCycle a b ↔ s.SameCycle a b := by
  classical
  rw [swapSuccessors_sameCycle_iff_not s a b hab, not_not]

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u}

/-- Orbites autres que celles des deux points de chirurgie. Les deux classes exclues peuvent coïncider. -/
def UnaffectedOrbit (s : Equiv.Perm A) (a b : A) :=
  {q : PermutationOrbits.Classes s //
    q ≠ PermutationOrbits.classOf s a ∧ q ≠ PermutationOrbits.classOf s b}

theorem unaffectedOrbit_classOf_iff (s : Equiv.Perm A) (a b x : A) :
    (PermutationOrbits.classOf s x ≠ PermutationOrbits.classOf s a ∧
      PermutationOrbits.classOf s x ≠ PermutationOrbits.classOf s b) ↔
      avoidsSwap s a b x := by
  unfold avoidsSwap
  simp only [ne_eq, PermutationOrbits.classOf_eq_iff]

/-- Étiquette un point non affecté par son orbite initiale. -/
def unaffectedOrbitLabel (s : Equiv.Perm A) (a b : A)
    (x : Subtype (avoidsSwap s a b)) : UnaffectedOrbit s a b :=
  ⟨PermutationOrbits.classOf s x.val,
    (unaffectedOrbit_classOf_iff s a b x.val).mpr x.property⟩

theorem unaffectedOrbitLabel_surjective (s : Equiv.Perm A) (a b : A) :
    Function.Surjective (unaffectedOrbitLabel s a b) := by
  intro q
  obtain ⟨x, hx⟩ := PermutationOrbits.classOf_surjective s q.val
  have he := q.property
  rw [← hx] at he
  exact ⟨⟨x, (unaffectedOrbit_classOf_iff s a b x).mp he⟩, Subtype.ext hx⟩

variable [Finite A] [DecidableEq A]

/-- Étiquette les mêmes points par leurs orbites après échange. -/
def unaffectedOrbitLabelAfter (s : Equiv.Perm A) (a b : A)
    (x : Subtype (avoidsSwap s a b)) :
    UnaffectedOrbit (swapSuccessors s a b) a b :=
  ⟨PermutationOrbits.classOf (swapSuccessors s a b) x.val,
    (unaffectedOrbit_classOf_iff (swapSuccessors s a b) a b x.val).mpr
      ((avoidsSwap_iff s a b x.val).mpr x.property)⟩

theorem unaffectedOrbitLabelAfter_surjective (s : Equiv.Perm A) (a b : A) :
    Function.Surjective (unaffectedOrbitLabelAfter s a b) := by
  intro q
  obtain ⟨x, hx⟩ := PermutationOrbits.classOf_surjective (swapSuccessors s a b) q.val
  have he := q.property
  rw [← hx] at he
  have ht := (unaffectedOrbit_classOf_iff (swapSuccessors s a b) a b x).mp he
  exact ⟨⟨x, (avoidsSwap_iff s a b x).mp ht⟩, Subtype.ext hx⟩

omit [DecidableEq A] in
theorem unaffectedOrbitLabel_labels (s : Equiv.Perm A) (a b : A) :
    PermutationOrbits.Labels (inducedPerm s (avoidsSwap s a b))
      (unaffectedOrbitLabel s a b) := by
  refine ⟨unaffectedOrbitLabel_surjective s a b, ?_⟩
  intro x y
  rw [inducedPerm_sameCycle_iff]
  constructor
  · intro h
    exact (PermutationOrbits.classOf_eq_iff s x.val y.val).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((PermutationOrbits.classOf_eq_iff s x.val y.val).mpr h)

theorem unaffectedOrbitLabelAfter_labels (s : Equiv.Perm A) (a b : A) :
    PermutationOrbits.Labels (inducedPerm s (avoidsSwap s a b))
      (unaffectedOrbitLabelAfter s a b) := by
  refine ⟨unaffectedOrbitLabelAfter_surjective s a b, ?_⟩
  intro x y
  rw [inducedPerm_sameCycle_iff, ← swapSuccessors_unaffected_sameCycle_iff s a b x.val y.val x.property]
  constructor
  · intro h
    exact (PermutationOrbits.classOf_eq_iff (swapSuccessors s a b) x.val y.val).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((PermutationOrbits.classOf_eq_iff (swapSuccessors s a b) x.val y.val).mpr h)

/-- Bijection entre les classes non affectées avant et après échange, obtenue en comparant leurs étiquetages. -/
noncomputable def unaffectedOrbitEquiv (s : Equiv.Perm A) (a b : A) :
    UnaffectedOrbit s a b ≃ UnaffectedOrbit (swapSuccessors s a b) a b := by
  apply Theorie.RelationalSurgery.labelTransport (unaffectedOrbitLabel s a b)
    (unaffectedOrbitLabelAfter s a b)
    (unaffectedOrbitLabel_surjective s a b)
    (unaffectedOrbitLabelAfter_surjective s a b)
  intro x y
  exact ((unaffectedOrbitLabel_labels s a b).2 x y).trans
    (((unaffectedOrbitLabelAfter_labels s a b).2 x y).symm)

/-- Le nombre de classes non affectées est conservé par l’échange. -/
theorem card_unaffectedOrbit_eq (s : Equiv.Perm A) (a b : A) :
    Nat.card (UnaffectedOrbit s a b) =
      Nat.card (UnaffectedOrbit (swapSuccessors s a b) a b) :=
  Nat.card_congr (unaffectedOrbitEquiv s a b)

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section RemoveTwo

variable {A : Type u} [Finite A]

/-- Formule additive de cardinalité après exclusion d’un élément d’un type fini. -/
theorem natCard_remove_one (a : A) : Nat.card {x : A // x ≠ a} + 1 = Nat.card A := by
  classical
  have h := Set.ncard_compl_add_ncard ({a} : Set A)
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at h
  change Nat.card {x : A // x ≠ a} + 1 = Nat.card A at h
  exact h

/-- Identifie l’exclusion simultanée de deux éléments distincts à deux exclusions successives. -/
def removeTwoEquiv (a b : A) (hab : a ≠ b) : {x : A // x ≠ a ∧ x ≠ b} ≃ {x : {z : A // z ≠ a} // x ≠ (⟨b, Ne.symm hab⟩ : {z : A // z ≠ a})} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : A => x ≠ a) (fun x : A => x ≠ b)).symm.trans (Equiv.subtypeEquivRight (fun x => by simp only [ne_eq, Subtype.ext_iff]))


/-- L’exclusion de deux éléments distincts diminue le cardinal de deux unités. -/
theorem natCard_remove_two_distinct (a b : A) (hab : a ≠ b) :
    Nat.card {x : A // x ≠ a ∧ x ≠ b} + 2 = Nat.card A := by
  have h₁ := natCard_remove_one a
  have h₂ := natCard_remove_one (⟨b, Ne.symm hab⟩ : {x : A // x ≠ a})
  have h₃ := Nat.card_congr (removeTwoEquiv a b hab)
  omega

/-- Lorsque les deux éléments exclus coïncident, une seule unité est perdue. -/
theorem natCard_remove_two_equal (a b : A) (hab : a = b) :
    Nat.card {x : A // x ≠ a ∧ x ≠ b} + 1 = Nat.card A := by
  subst b
  simpa only [and_self] using natCard_remove_one a

end RemoveTwo

section OrbitCount

variable {A : Type u} [Finite A]

/-- Nombre d’orbites de la permutation, points fixes compris, défini par Nat.card sur le quotient des orbites. -/
noncomputable def orbitCount (s : Equiv.Perm A) : ℕ :=
  Nat.card (PermutationOrbits.Classes s)

/-- Décompose le nombre d’orbites en classes non affectées et une classe commune aux deux points. -/
theorem orbitCount_of_sameCycle (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    Nat.card (UnaffectedOrbit s a b) + 1 = orbitCount s := by
  let := PermutationOrbits.finite_classes s
  exact natCard_remove_two_equal _ _ ((PermutationOrbits.classOf_eq_iff s a b).mpr h)

/-- Décompose le nombre d’orbites en classes non affectées et deux classes distinctes. -/
theorem orbitCount_of_distinctCycles (s : Equiv.Perm A) (a b : A)
    (h : ¬ s.SameCycle a b) :
    Nat.card (UnaffectedOrbit s a b) + 2 = orbitCount s := by
  let := PermutationOrbits.finite_classes s
  exact natCard_remove_two_distinct _ _ (fun he => h ((PermutationOrbits.classOf_eq_iff s a b).mp he))

variable [DecidableEq A]

/-- La fusion de deux orbites par échange de successeurs diminue leur nombre total d’une unité. -/
theorem orbitCount_swap_merge (s : Equiv.Perm A) (a b : A)
    (h : ¬ s.SameCycle a b) :
    orbitCount (swapSuccessors s a b) + 1 = orbitCount s := by
  have h₁ := orbitCount_of_distinctCycles s a b h
  have h₂ := orbitCount_of_sameCycle (swapSuccessors s a b) a b
    (swapSuccessors_merge_sameCycle s a b h)
  have h₃ := card_unaffectedOrbit_eq s a b
  omega

/-- La séparation d’une orbite par échange de successeurs augmente leur nombre total d’une unité. -/
theorem orbitCount_swap_split (s : Equiv.Perm A) (a b : A)
    (hab : a ≠ b) (h : s.SameCycle a b) :
    orbitCount (swapSuccessors s a b) = orbitCount s + 1 := by
  have h₁ := orbitCount_of_sameCycle s a b h
  have h₂ := orbitCount_of_distinctCycles (swapSuccessors s a b) a b
    (swapSuccessors_split_not_sameCycle s a b hab h)
  have h₃ := card_unaffectedOrbit_eq s a b
  omega

end OrbitCount

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

variable {A : Type u} [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem swapSuccessors_comm (s : Equiv.Perm A) (a b : A) :
    swapSuccessors s a b = swapSuccessors s b a := by
  unfold swapSuccessors
  rw [Equiv.swap_comm]

/-- Identifie les deux orbites issues d’une séparation à partir des secteurs orientés de l’orbite initiale, en tenant compte du décalage par le successeur. -/
theorem swapSuccessors_split_sector_partition (s : Equiv.Perm A)
    (a b x : A) (hab : a ≠ b) (h : s.SameCycle a b)
    (hx : s.SameCycle a x) :
    ((swapSuccessors s a b).SameCycle b (s x) ↔ x ∈ sectorBetween s a b h) ∧
    ((swapSuccessors s a b).SameCycle a (s x) ↔ x ∈ sectorBetween s b a h.symm) := by
  have swapSuccessors_sector_path (s : Equiv.Perm A) (a b : A)
      (h : s.SameCycle a b) (k : ℕ)
      (hk : k < (cyclicIndex s a b h).val) :
      ((swapSuccessors s a b) ^ k) (s a) = (s ^ k) (s a) := by
    apply swapSuccessors_pow_eq_of_avoids
    intro j hj
    have hjb : j + 1 < (cyclicIndex s a b h).val := by omega
    have hjl : j + 1 < (orbitList s a).length :=
      Nat.lt_trans hjb (cyclicIndex s a b h).isLt
    have ha := orbitList_pow_ne_root s a (j + 1) (by omega) hjl
    have hb := orbitList_pow_ne_before_index s a b h (j + 1) hjb
    rw [pow_succ, Equiv.Perm.mul_apply] at ha hb
    exact ⟨ha, hb⟩
  have swapSuccessors_sector_member (s : Equiv.Perm A) (a b x : A)
      (h : s.SameCycle a b) (hx : x ∈ sectorBetween s a b h) :
      (swapSuccessors s a b).SameCycle b (s x) := by
    unfold sectorBetween cyclicSector at hx
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hx
    have hi : k < (cyclicIndex s a b h).val := by
      rw [List.length_take] at hk
      omega
    have hl : k < (orbitList s a).length :=
      Nat.lt_trans hi (cyclicIndex s a b h).isLt
    rw [List.getElem_take, orbitList_getElem s a k hl] at he
    have hp := swapSuccessors_sector_path s a b h k hi
    refine ⟨((k + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, swapSuccessors_right, hp]
    rw [← he, ← Equiv.Perm.mul_apply, ← pow_succ, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hs : ¬ (swapSuccessors s a b).SameCycle a b :=
    swapSuccessors_split_not_sameCycle s a b hab h
  have hp : x ∈ sectorBetween s a b h ∨ x ∈ sectorBetween s b a h.symm := by
    have hm := (mem_orbitList_iff s a x).mpr hx
    rw [← oppositeSectors_partition s a b h hab, List.mem_append] at hm
    exact hm
  have hf : x ∈ sectorBetween s a b h →
      (swapSuccessors s a b).SameCycle b (s x) :=
    swapSuccessors_sector_member s a b x h
  have hg : x ∈ sectorBetween s b a h.symm →
      (swapSuccessors s a b).SameCycle a (s x) := by
    intro hm
    rw [swapSuccessors_comm s a b]
    exact swapSuccessors_sector_member s b a x h.symm hm
  refine ⟨⟨?_, hf⟩, ⟨?_, hg⟩⟩
  · intro hc
    rcases hp with hm | hm
    · exact hm
    · exact False.elim (hs ((hg hm).trans hc.symm))
  · intro hc
    rcases hp with hm | hm
    · exact False.elim (hs (hc.trans (hf hm).symm))
    · exact hm


end Theorie.Reseaux.PermutationOrbits

namespace Theorie.RelationalSurgery

variable {A : Type*} (r : A → A → Prop)

/-- Ajoute à une relation deux déplacements opposés reliant les points a et b. -/
def AugmentedMove (a b x y : A) : Prop :=
  r x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

/-- Clôture réflexive et transitive de la relation augmentée par une liaison bidirectionnelle. -/
def AugmentedWalk (a b : A) : A → A → Prop :=
  Relation.ReflTransGen (AugmentedMove r a b)

theorem augmentedWalk_of_walk (a b : A) {x y : A}
    (h : Relation.ReflTransGen r x y) : AugmentedWalk r a b x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact ih.tail (Or.inl hm)

/-- Lorsque les chemins initiaux sont réversibles, tout chemin augmenté se réduit à un chemin initial ou à un passage par la nouvelle liaison dans un sens ou dans l’autre. -/
theorem augmentedWalk_iff
    (hs : ∀ {x y : A}, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x)
    (a b x y : A) :
    AugmentedWalk r a b x y ↔
      Relation.ReflTransGen r x y ∨
        (Relation.ReflTransGen r x a ∧ Relation.ReflTransGen r b y) ∨
        (Relation.ReflTransGen r x b ∧ Relation.ReflTransGen r a y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail z y _ hm ih =>
      rcases hm with hm | hm | hm
      · rcases ih with hw | ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (hw.tail hm)
        · exact Or.inr (Or.inl ⟨ha, hb.tail hm⟩)
        · exact Or.inr (Or.inr ⟨hb, ha.tail hm⟩)
      · obtain ⟨hz, hy⟩ := hm
        subst z
        subst y
        rcases ih with hw | ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inr (Or.inl ⟨hw, Relation.ReflTransGen.refl⟩)
        · exact Or.inl (ha.trans (hs hb))
        · exact Or.inl hb
      · obtain ⟨hz, hy⟩ := hm
        subst z
        subst y
        rcases ih with hw | ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inr (Or.inr ⟨hw, Relation.ReflTransGen.refl⟩)
        · exact Or.inl ha
        · exact Or.inl (hb.trans (hs ha))
  · intro h
    rcases h with hw | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact augmentedWalk_of_walk r a b hw
    · have he : AugmentedWalk r a b a b :=
        Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact (augmentedWalk_of_walk r a b ha).trans
        (he.trans (augmentedWalk_of_walk r a b hb))
    · have he : AugmentedWalk r a b b a :=
        Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
      exact (augmentedWalk_of_walk r a b hb).trans
        (he.trans (augmentedWalk_of_walk r a b ha))

/-- Une liaison entre des points déjà reliés ne modifie pas la relation de chemin sous les hypothèses de réversibilité. -/
theorem augmentedWalk_eq_walk_of_walk
    (hs : ∀ {x y : A}, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x)
    (a b : A) (hab : Relation.ReflTransGen r a b) (x y : A) :
    AugmentedWalk r a b x y ↔ Relation.ReflTransGen r x y := by
  rw [augmentedWalk_iff r hs]
  constructor
  · rintro (hw | ⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact hw
    · exact ha.trans (hab.trans hb)
    · exact hb.trans ((hs hab).trans ha)
  · exact Or.inl

end Theorie.RelationalSurgery

namespace Theorie.Reseaux.PermutationOrbits

universe u

section ReturnAvoidance

variable {A : Type u} [Finite A] [DecidableEq A]

/-- L’échange entre un point retenu et son prédécesseur de retour laisse intactes les trajectoires des autres points retenus jusqu’à leur retour. -/
theorem swapReturn_pow_eq (s : Equiv.Perm A) (P : A → Prop)
    (x z : Subtype P) (hz : z ≠ x) (n : ℕ)
    (hn : n ≤ firstReturnTime s P z) :
    ((swapSuccessors s x.val (returnPredecessor s P x)) ^ n) z.val =
      (s ^ n) z.val := by
  apply swapSuccessors_pow_eq_of_avoids
  intro k hk
  have ht : k < firstReturnTime s P z := by omega
  exact ⟨firstReturn_path_avoids_other_retained s P x z hz k ht,
    firstReturn_path_avoids_other_predecessor s P x z hz k ht⟩

end ReturnAvoidance

section InducedInvariance

variable {A : Type u} [Finite A] [DecidableEq A]

/-- Échanger les successeurs d’un point retenu et de son prédécesseur de retour préserve la permutation induite sur le sous-ensemble retenu. -/
theorem swapReturn_inducedPerm_eq (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) :
    inducedPerm (swapSuccessors s x.val (returnPredecessor s P x)) P =
      inducedPerm s P := by
  apply Equiv.ext
  intro z
  simp only [inducedPerm_apply]
  by_cases hz : z = x
  · subst z
    let t := swapSuccessors s x.val (returnPredecessor s P x)
    have he : t x.val = (firstReturn s P x).val := by
      dsimp [t]
      rw [swapSuccessors_left, returnPredecessor_apply]
      exact firstReturn_val s P x
    have hp : P (t x.val) := he.symm ▸ (firstReturn s P x).property
    apply Subtype.ext
    exact (firstReturn_eq_apply t P x hp).trans he
  · apply firstReturn_eq_of_path_eq
    intro n _ hn
    exact swapReturn_pow_eq s P x z hz n hn

end InducedInvariance

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.RelationalSurgery

variable {A : Type*} {r : A → A → Prop}

/-- Concatène les chemins reliant chaque élément à son successeur pour atteindre tout itéré naturel. -/
theorem walk_perm_pow (s : Equiv.Perm A)
    (h : ∀ a : A, Relation.ReflTransGen r a (s a)) (a : A) (n : ℕ) :
    Relation.ReflTransGen r a ((s ^ n) a) := by
  induction n with
  | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using (Relation.ReflTransGen.refl : Relation.ReflTransGen r a a)
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (h _)

/-- Sur un domaine fini, des chemins vers les successeurs suffisent à relier tout couple d’une même orbite. -/
theorem walk_of_perm_sameCycle [Finite A] (s : Equiv.Perm A)
    (h : ∀ a : A, Relation.ReflTransGen r a (s a)) {a b : A}
    (hab : s.SameCycle a b) : Relation.ReflTransGen r a b := by
  obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
  rw [← hn]
  exact walk_perm_pow s h a n

/-- Munit une relation d’équivalence de la structure de sétoïde utilisée pour former son quotient. -/
def relationSetoid (r : A → A → Prop) (h : Equivalence r) : Setoid A :=
  ⟨r, h⟩

/-- Lorsque deux étiquettes sont les seules identifiées par une surjection, supprimer l’une des deux fournit un système bijectif de représentants. -/
noncomputable def removeMergedLabelEquiv {Q R : Type*} (f : Q → R)
    (hf : Function.Surjective f) (a b : Q) (hab : a ≠ b)
    (h : ∀ x y, f x = f y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    {q : Q // q ≠ b} ≃ R := by
  apply Equiv.ofBijective (fun q => f q.val)
  constructor
  · intro x y he
    apply Subtype.ext
    rcases (h x.val y.val).mp he with he | he | he
    · exact he
    · exact False.elim (y.property he.2)
    · exact False.elim (x.property he.1)
  · intro z
    obtain ⟨x, hx⟩ := hf z
    by_cases he : x = b
    · exact ⟨⟨a, hab⟩, ((h a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans (he ▸ hx)⟩
    · exact ⟨⟨x, he⟩, hx⟩

end Theorie.RelationalSurgery

namespace Theorie.Reseaux.PermutationOrbits

universe u

section ContractionOrbitMerge

variable {A : Type u} [Finite A] [DecidableEq A]
variable (s : Equiv.Perm A) (a b : A)

/-- L’orbite issue du premier point après échange reste contenue dans la réunion des deux orbites initiales. -/
theorem swapMerge_sameCycle_subset_union (x : A)
    (h : (swapSuccessors s a b).SameCycle a x) :
    s.SameCycle a x ∨ s.SameCycle b x := by
  let U : A → Prop := fun y => s.SameCycle a y ∨ s.SameCycle b y
  have hs : ∀ y, U (s y) ↔ U y := by
    intro y
    simp only [U, Equiv.Perm.sameCycle_apply_right]
  have hab : U a ↔ U b :=
    ⟨fun _ => Or.inr (Equiv.Perm.SameCycle.refl s b),
     fun _ => Or.inl (Equiv.Perm.SameCycle.refl s a)⟩
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hp := stableDomain_pow_iff (swapSuccessors s a b) U
    (swapSuccessors_preserves s a b U hs hab) a n
  rw [hn] at hp
  exact hp.mpr (Or.inl (Equiv.Perm.SameCycle.refl s a))

/-- Lors d’une fusion, les éléments de la première orbite rejoignent celle du second point. -/
theorem swapMerge_original_orbit_included (x : A)
    (h : s.SameCycle a x) (hab : ¬ s.SameCycle a b) :
    (swapSuccessors s a b).SameCycle b x := by
  classical
  have hex : ∃ n : ℕ, (s ^ n) a = x := h.exists_nat_pow_eq
  let n := Nat.find hex
  have hn : (s ^ n) a = x := Nat.find_spec hex
  by_cases hz : n = 0
  · have he : a = x := by simpa [hz] using hn
    rw [← he]
    exact (swapSuccessors_merge_sameCycle s a b hab).symm
  · have hp : n - 1 + 1 = n := by omega
    have he : ∀ k < n - 1, (s ^ k) (s a) ≠ a ∧ (s ^ k) (s a) ≠ b := by
      intro k hk
      constructor
      · intro hr
        have hret : (s ^ (k + 1)) a = a := by
          rw [pow_succ, Equiv.Perm.mul_apply]
          exact hr
        have hadd : n - (k + 1) + (k + 1) = n := by omega
        have hshort : (s ^ (n - (k + 1))) a = x := by
          calc
            (s ^ (n - (k + 1))) a =
                (s ^ (n - (k + 1))) ((s ^ (k + 1)) a) := by rw [hret]
            _ = (s ^ n) a := by rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]
            _ = x := hn
        have hmin : n ≤ n - (k + 1) := Nat.find_min' hex hshort
        omega
      · intro hr
        apply hab
        refine ⟨((k + 1 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply]
        exact hr
    have hw := swapSuccessors_pow_eq_of_avoids s a b (s a) (n - 1) he
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, ← hp, pow_succ, Equiv.Perm.mul_apply, swapSuccessors_right, hw,
      ← Equiv.Perm.mul_apply, ← pow_succ, hp]
    exact hn

end ContractionOrbitMerge
section MergeCharacterization

variable {A : Type u} [Finite A] [DecidableEq A]
variable (s : Equiv.Perm A) (a b : A)

/-- Caractérise exactement l’orbite fusionnée comme réunion des deux orbites initialement distinctes. -/
theorem swapMerge_union_iff (hab : ¬ s.SameCycle a b) (x : A) :
    (swapSuccessors s a b).SameCycle a x ↔
      s.SameCycle a x ∨ s.SameCycle b x := by
  constructor
  · exact swapMerge_sameCycle_subset_union s a b x
  · intro h
    rcases h with ha | hb
    · exact (swapSuccessors_merge_sameCycle s a b hab).trans
        (swapMerge_original_orbit_included s a b x ha hab)
    · have hba : ¬ s.SameCycle b a := fun h => hab h.symm
      have hx := swapMerge_original_orbit_included s b a x hb hba
      rw [swapSuccessors_comm s b a] at hx
      exact hx

end MergeCharacterization

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux

open PermutationOrbits

universe u v

variable {A : Type u} {B : Type v} [Finite A] [Finite B]

/-- Le nombre d’orbites est additif pour la somme disjointe de permutations finies. -/
theorem orbitCount_sumPerm (s : Equiv.Perm A) (t : Equiv.Perm B) :
    orbitCount (Equiv.Perm.sumCongr s t) = orbitCount s + orbitCount t :=
  card_classes_sumPerm s t

section ElementaryBoolOrbits

/-- Transposition des deux valeurs booléennes, utilisée comme permutation élémentaire à une orbite. -/
def boolFlip : Equiv.Perm Bool := Equiv.swap false true

@[simp] theorem boolFlip_apply (b : Bool) : boolFlip b = !b := by
  cases b <;> decide

/-- La permutation identité des booléens possède deux orbites singletons. -/
theorem orbitCount_boolIdentity : orbitCount (1 : Equiv.Perm Bool) = 2 := by
  have hl : PermutationOrbits.Labels (1 : Equiv.Perm Bool) (id : Bool → Bool) := by
    refine ⟨fun b => ⟨b, rfl⟩, ?_⟩
    intro a b
    constructor
    · intro h; change a = b at h; subst b; exact ⟨0, by simp⟩
    · rintro ⟨n, hn⟩
      simpa using hn
  unfold orbitCount
  rw [Nat.card_congr (PermutationOrbits.labelEquiv _ _ hl)]
  rw [Nat.card_eq_fintype_card]
  decide

theorem boolFlip_sameCycle (a b : Bool) : boolFlip.SameCycle a b := by
  cases a <;> cases b
  · exact ⟨0, by simp⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by simp⟩

/-- La transposition des booléens possède une unique orbite. -/
theorem orbitCount_boolFlip : orbitCount boolFlip = 1 := by
  have hl : PermutationOrbits.Labels boolFlip (fun _ : Bool => ()) := by
    refine ⟨fun b => ⟨false, by cases b; rfl⟩, ?_⟩
    intro a b
    exact ⟨fun _ => boolFlip_sameCycle a b, fun _ => rfl⟩
  unfold orbitCount
  rw [Nat.card_congr (PermutationOrbits.labelEquiv _ _ hl)]
  simp

end ElementaryBoolOrbits

end Theorie.Reseaux

namespace Theorie.RelationalSurgery

/-- Transporte les chemins par une application envoyant chaque pas sur un chemin de la relation cible. -/
theorem walk_map_of_steps {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (hf : ∀ x y, r x y → Relation.ReflTransGen s (f x) (f y))
    {x y : A} (h : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen s (f x) (f y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih => exact Relation.ReflTransGen.trans ih (hf _ _ hyz)

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery

theorem walk_map_of_generators {A B : Type*} {s : B → B → Prop}
    (f : A → B) (p q : A → A)
    (hp : ∀ x, Relation.ReflTransGen s (f x) (f (p x)))
    (hq : ∀ x, Relation.ReflTransGen s (f x) (f (q x)))
    {x y : A}
    (h : Relation.ReflTransGen (fun a b => b = p a ∨ b = q a) x y) :
    Relation.ReflTransGen s (f x) (f y) := by
  apply walk_map_of_steps f _ h
  intro a b hab
  rcases hab with hab | hab
  · subst b
    exact hp a
  · subst b
    exact hq a

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
/-- Propage un prédicat le long d’un chemin à partir de sa stabilité élémentaire. -/
theorem predicate_of_walk {A : Type*} {r : A → A → Prop} (P : A → Prop)
    (hstep : ∀ ⦃x y⦄, r x y → P x → P y) {a b : A}
    (h : Relation.ReflTransGen r a b) (ha : P a) : P b := by
  induction h with
  | refl => exact ha
  | tail _ hm ih => exact hstep hm ih
end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
theorem agreement_of_local_invariance {A : Type*} (P Q : A → Prop) {a b : A}
    (hp : P a ↔ P b) (hq : Q a ↔ Q b) (h : P a ↔ Q a) : P b ↔ Q b :=
  hp.symm.trans (h.trans hq)
end Theorie.RelationalSurgery

namespace Theorie.Reseaux.PermutationOrbits

universe u

section UniqueExitRefinement

variable {A : Type u} [Finite A]

/-- Dans chaque orbite de t, il existe au plus un point où les successeurs donnés par s et t diffèrent. Aucune existence de désaccord n’est imposée. -/
def HasUniqueOrbitExit (s t : Equiv.Perm A) : Prop :=
  ∀ a b : A, t.SameCycle a b → s a ≠ t a → s b ≠ t b → a = b


omit [Finite A] in theorem uniqueOrbitExit_agrees_except (s t : Equiv.Perm A)
    (h : HasUniqueOrbitExit s t) {a b : A}
    (hab : t.SameCycle a b) (ha : s a ≠ t a) (hne : a ≠ b) :
    s b = t b := by
  by_contra hb
  exact hne (h a b hab ha hb)

omit [Finite A] in theorem uniqueOrbitExit_boundary_predecessor (s t : Equiv.Perm A)
    (h : HasUniqueOrbitExit s t) (a : A) (ha : s a ≠ t a) :
    ¬ t.SameCycle a (s.symm (t a)) := by
  intro hc
  let b := s.symm (t a)
  have hb : s b = t a := s.apply_symm_apply (t a)
  have hne : a ≠ b := by
    intro he
    exact ha ((congrArg (fun x => s x) he).trans hb)
  have he := uniqueOrbitExit_agrees_except s t h hc ha hne
  exact hne (t.injective (he.symm.trans hb)).symm

end UniqueExitRefinement

section OrderedRefinement

variable {A : Type u} [Finite A]

/-- La permutation t suit, sur chacune de ses orbites, l’ordre induit par les premiers retours de s. -/
def IsOrderedRefinement (s t : Equiv.Perm A) : Prop :=
  ∀ a : A,
    (firstReturn s (fun x => t.SameCycle a x)
      ⟨a, Equiv.Perm.SameCycle.refl t a⟩).val = t a

theorem orderedRefinement_refl (s : Equiv.Perm A) :
    IsOrderedRefinement s s := by
  intro a
  apply firstReturn_eq_apply
  exact ⟨1, by simp⟩

theorem orderedRefinement_successor_sameCycle (s t : Equiv.Perm A)
    (h : IsOrderedRefinement s t) (a : A) :
    s.SameCycle a (t a) := by
  have he := h a
  have hs := firstReturn_sameCycle s (fun x => t.SameCycle a x)
    ⟨a, Equiv.Perm.SameCycle.refl t a⟩
  rw [he] at hs
  exact hs

/-- Les orbites du raffinement ordonné sont contenues dans les orbites de la permutation initiale. -/
theorem orderedRefinement_sameCycle (s t : Equiv.Perm A)
    (h : IsOrderedRefinement s t) {a b : A}
    (hab : t.SameCycle a b) : s.SameCycle a b := by
  obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
  rw [← hn]
  clear hn hab
  induction n with
  | zero => simpa using Equiv.Perm.SameCycle.refl s a
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (orderedRefinement_successor_sameCycle s t h ((t ^ n) a))

theorem orderedRefinement_agrees_inside (s t : Equiv.Perm A)
    (h : IsOrderedRefinement s t) (a : A)
    (ha : t.SameCycle a (s a)) : t a = s a := by
  rw [← h a]
  exact firstReturn_eq_apply s (fun x => t.SameCycle a x)
    ⟨a, Equiv.Perm.SameCycle.refl t a⟩ ha

/-- Sur un domaine fini, au plus un désaccord par orbite de t suffit pour que t suive exactement les premiers retours de s sur chacune de ses orbites. -/
theorem uniqueOrbitExit_orderedRefinement (s t : Equiv.Perm A)
    (h : HasUniqueOrbitExit s t) : IsOrderedRefinement s t := by
  intro a
  let P : A → Prop := fun x => t.SameCycle a x
  let x : Subtype P := ⟨a, Equiv.Perm.SameCycle.refl t a⟩
  let y := firstReturn s P x
  change y.val = t a
  by_cases ha : s a = t a
  · have hm : P (s a) := by
      change t.SameCycle a (s a)
      rw [ha]
      exact ⟨1, by simp⟩
    exact (firstReturn_eq_apply s P x hm).trans ha
  · by_contra hn
    let b := t.symm y.val
    have hb : t b = y.val := t.apply_symm_apply y.val
    have hab : a ≠ b := by
      intro he
      exact hn (hb.symm.trans (congrArg (fun z => t z) he.symm))
    have hc : t.SameCycle a b := by
      have hy : t.SameCycle a y.val := y.property
      exact hy.symm_apply_right
    have hs : s b = t b := by
      by_contra hd
      exact hab (h a b hc ha hd)
    let z : Subtype P := ⟨b, hc⟩
    have hz : P (s b) := by
      rw [hs, hb]
      exact y.property
    have he : firstReturn s P z = firstReturn s P x := by
      apply Subtype.ext
      exact (firstReturn_eq_apply s P z hz).trans (hs.trans hb)
    have heq : z = x := firstReturn_injective s P he
    exact hab (congrArg Subtype.val heq.symm)

end OrderedRefinement




section SuccessorCorrection

variable {A : Type u} [Finite A] [DecidableEq A]

omit [Finite A] in theorem successorCorrection_agrees (s t : Equiv.Perm A)
    (a : A) :
    swapSuccessors s a (s.symm (t a)) a = t a := by
  rw [swapSuccessors_left, Equiv.apply_symm_apply]

omit [Finite A] in theorem successorCorrection_no_new (s t : Equiv.Perm A)
    (a x : A)
    (hx : swapSuccessors s a (s.symm (t a)) x ≠ t x) :
    s x ≠ t x := by
  by_cases hxa : x = a
  · subst x
    exact False.elim (hx (successorCorrection_agrees s t a))
  · by_cases hxb : x = s.symm (t a)
    · subst x
      intro he
      exact hxa (t.injective (he.symm.trans (s.apply_symm_apply (t a))))
    · rw [swapSuccessors_other s a (s.symm (t a)) x hxa hxb] at hx
      exact hx

end SuccessorCorrection




section UniqueExitCorrection

variable {A : Type u} [Finite A]

/-- Détermine les deux points de correction et leurs relations d’orbite respectives dans les deux permutations. -/
theorem uniqueOrbitExit_correction_pair (s t : Equiv.Perm A)
    (h : HasUniqueOrbitExit s t) (a : A) (ha : s a ≠ t a) :
    a ≠ s.symm (t a) ∧ s.SameCycle a (s.symm (t a)) ∧
      ¬ t.SameCycle a (s.symm (t a)) := by
  have hn := uniqueOrbitExit_boundary_predecessor s t h a ha
  refine ⟨?_, ?_, hn⟩
  · intro he
    apply hn
    rw [← he]
  · have hc := orderedRefinement_successor_sameCycle s t
      (uniqueOrbitExit_orderedRefinement s t h) a
    have hb : s.SameCycle (s.symm (t a)) (t a) := by
      refine ⟨1, ?_⟩
      simp
    exact hc.trans hb.symm

end UniqueExitCorrection


section CorrectionMeasure

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- Nombre de points du domaine fini où les deux permutations ont des successeurs différents. -/
def successorDefect (s t : Equiv.Perm A) : ℕ :=
  (Finset.univ.filter (fun x => s x ≠ t x)).card

/-- Une correction au moyen du prédécesseur approprié diminue strictement le nombre de désaccords. Cette mesure permet une induction sur le défaut. -/
theorem successorDefect_correction_lt (s t : Equiv.Perm A)
    (a : A) (ha : s a ≠ t a) :
    successorDefect (swapSuccessors s a (s.symm (t a))) t <
      successorDefect s t := by
  unfold successorDefect
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact successorCorrection_no_new s t a x hx
  · intro he
    have hm : a ∈ Finset.univ.filter (fun x => s x ≠ t x) := by
      simp [ha]
    rw [← he] at hm
    have hn := (Finset.mem_filter.mp hm).2
    exact hn (successorCorrection_agrees s t a)

omit [Fintype A] in theorem uniqueOrbitExit_correction_preserved (s t : Equiv.Perm A)
    (h : HasUniqueOrbitExit s t) (a : A) :
    HasUniqueOrbitExit (swapSuccessors s a (s.symm (t a))) t := by
  intro x y hxy hx hy
  exact h x y hxy (successorCorrection_no_new s t a x hx)
    (successorCorrection_no_new s t a y hy)

end CorrectionMeasure


section SectorRotationUniqueness

variable {A : Type u}

/-- Deux permutations ayant les mêmes orbites et satisfaisant la condition de sortie unique relativement à une même permutation de référence sont égales. -/
theorem uniqueOrbitExit_perm_eq (s t u : Equiv.Perm A)
    (ht : HasUniqueOrbitExit s t) (hu : HasUniqueOrbitExit s u)
    (hc : ∀ a b : A, t.SameCycle a b ↔ u.SameCycle a b) :
    t = u := by
  ext a
  by_contra hne
  have aux : ∀ (p q : Equiv.Perm A),
      HasUniqueOrbitExit s p → HasUniqueOrbitExit s q →
      (∀ x y : A, p.SameCycle x y ↔ q.SameCycle x y) →
      p a ≠ q a → s a ≠ p a := by
    intro p q hp hq horb hn he
    have hqa : s a ≠ q a := he.trans_ne hn
    let b := q.symm (p a)
    have hb : q b = p a := q.apply_symm_apply (p a)
    have hab : a ≠ b := by
      intro hh
      exact hn (hb.symm.trans (congrArg (fun x => q x) hh).symm)
    have hpa : p.SameCycle a (p a) := ⟨1, by simp⟩
    have hqb : q.SameCycle b (p a) := ⟨1, by simpa only [zpow_one] using hb⟩
    have habq := ((horb a (p a)).mp hpa).trans hqb.symm
    have hsb : s b = q b := by
      by_contra hbd
      exact hab (hq a b habq hqa hbd)
    exact hab (s.injective (he.trans (hsb.trans hb).symm))
  have htne := aux t u ht hu hc hne
  have hune := aux u t hu ht (fun x y => (hc x y).symm) (Ne.symm hne)
  let b := u.symm (t a)
  have hb : u b = t a := u.apply_symm_apply (t a)
  have hab : a ≠ b := by
    intro he
    exact hne (hb.symm.trans (congrArg (fun x => u x) he).symm)
  have hta : t.SameCycle a (t a) := ⟨1, by simp⟩
  have hub : u.SameCycle b (t a) := ⟨1, by simpa only [zpow_one] using hb⟩
  have habu := ((hc a (t a)).mp hta).trans hub.symm
  have habt := (hc a b).mpr habu
  have hst : s b = t b := by
    by_contra he
    exact hab (ht a b habt htne he)
  have hsu : s b = u b := by
    by_contra he
    exact hab (hu a b habu hune he)
  exact hab (t.injective (hb.symm.trans (hsu.symm.trans hst)))

end SectorRotationUniqueness

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

section MergePaths

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- Avant le point de raccordement, la trajectoire fusionnée suit la première orbite initiale. -/
theorem merge_path_before_switch (s : Equiv.Perm A) (a b c : A)
    (hab : s.SameCycle a b) (hbc : ¬ s.SameCycle b c)
    (m : ℕ) (hm : m ≤ (cyclicIndex s a b hab).val) :
    ((swapSuccessors s b c) ^ m) a = (s ^ m) a := by
  apply swapSuccessors_pow_eq_of_avoids
  intro j hj
  refine ⟨orbitList_pow_ne_before_index s a b hab j (by omega), ?_⟩
  intro he
  apply hbc
  have hc : s.SameCycle a c := by
    refine ⟨(j : ℤ), ?_⟩
    rw [zpow_natCast]
    exact he
  exact hab.symm.trans hc

end MergePaths
section MergedPathComposition

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- Décrit le parcours de la seconde orbite après traversée du point de raccordement. -/
theorem merge_path_composed (s : Equiv.Perm A) (a b c d : A)
    (hab : s.SameCycle a b) (hbc : ¬ s.SameCycle b c)
    (hcd : s.SameCycle c d) (m : ℕ)
    (hm : m < (cyclicIndex s c d hcd).val) :
    ((swapSuccessors s b c) ^ ((cyclicIndex s a b hab).val + (m + 1))) a =
      (s ^ (m + 1)) c := by
  have hp := merge_path_before_switch s a b c hab hbc
    (cyclicIndex s a b hab).val (by omega)
  rw [cyclicIndex_pow s a b hab] at hp
  rw [Nat.add_comm (cyclicIndex s a b hab).val (m + 1), pow_add,
    Equiv.Perm.mul_apply, hp]
  have hp : ∀ j < m, (s ^ j) (s c) ≠ b ∧ (s ^ j) (s c) ≠ c := by
    intro j hj
    rw [← Equiv.Perm.mul_apply, ← pow_succ]
    constructor
    · intro he
      apply hbc
      apply Equiv.Perm.SameCycle.symm
      refine ⟨((j + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast]
      exact he
    · apply orbitList_pow_ne_root
      · omega
      · have hi := (cyclicIndex s c d hcd).isLt
        omega
  rw [pow_succ, Equiv.Perm.mul_apply, swapSuccessors_left]
  rw [swapSuccessors_pow_eq_of_avoids s b c (s c) m hp]
  rw [← Equiv.Perm.mul_apply, ← pow_succ]


/-- Identifie la destination du trajet composé au temps égal à la somme des deux déplacements orientés. -/
theorem merge_path_endpoint (s : Equiv.Perm A) (a b c d : A)
    (hab : s.SameCycle a b) (hbc : ¬ s.SameCycle b c)
    (hcd : s.SameCycle c d) (hq : 0 < (cyclicIndex s c d hcd).val) :
    ((swapSuccessors s b c) ^ ((cyclicIndex s a b hab).val +
      (cyclicIndex s c d hcd).val)) a = d := by
  let q := (cyclicIndex s c d hcd).val
  have hp := merge_path_composed s a b c d hab hbc hcd (q - 1)
    (show q - 1 < q by omega)
  have he : q - 1 + 1 = q := by omega
  rw [he, cyclicIndex_pow s c d hcd] at hp
  exact hp

end MergedPathComposition
section MergedSectorLength

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- Établit que les extrémités du trajet composé appartiennent à la même orbite après fusion. -/
theorem merge_path_sameCycle (s : Equiv.Perm A) (a b c d : A)
    (hab : s.SameCycle a b) (hbc : ¬ s.SameCycle b c)
    (hcd : s.SameCycle c d) (hq : 0 < (cyclicIndex s c d hcd).val) :
    (swapSuccessors s b c).SameCycle a d := by
  refine ⟨((cyclicIndex s a b hab).val + (cyclicIndex s c d hcd).val : ℕ), ?_⟩
  rw [zpow_natCast]
  exact merge_path_endpoint s a b c d hab hbc hcd hq

/-- Sous les hypothèses de fusion et de positivité du second déplacement, l’indice cyclique du trajet composé est la somme des deux indices initiaux. -/
theorem cyclicIndex_merge_add (s : Equiv.Perm A) (a b c d : A)
    (hab : s.SameCycle a b) (hbc : ¬ s.SameCycle b c)
    (hcd : s.SameCycle c d) (hq : 0 < (cyclicIndex s c d hcd).val) :
    (cyclicIndex (swapSuccessors s b c) a d
      (merge_path_sameCycle s a b c d hab hbc hcd hq)).val =
    (cyclicIndex s a b hab).val + (cyclicIndex s c d hcd).val := by
  have merge_path_no_early_endpoint (s : Equiv.Perm A) (a b c d : A)
      (hab : s.SameCycle a b) (hbc : ¬ s.SameCycle b c)
      (hcd : s.SameCycle c d) (m : ℕ)
      (hm : m < (cyclicIndex s a b hab).val + (cyclicIndex s c d hcd).val) :
      ((swapSuccessors s b c) ^ m) a ≠ d := by
    let p := (cyclicIndex s a b hab).val
    let q := (cyclicIndex s c d hcd).val
    change m < p + q at hm
    by_cases hl : m ≤ p
    · rw [merge_path_before_switch s a b c hab hbc m hl]
      intro he
      have hd : s.SameCycle a d := by
        refine ⟨(m : ℤ), ?_⟩
        rw [zpow_natCast]
        exact he
      exact hbc (hab.symm.trans (hd.trans hcd.symm))
    · have hj : m - p - 1 < q := by omega
      have he : p + (m - p - 1 + 1) = m := by omega
      have hp := merge_path_composed s a b c d hab hbc hcd (m - p - 1) hj
      change ((swapSuccessors s b c) ^ (p + (m - p - 1 + 1))) a = _ at hp
      rw [he] at hp
      rw [hp]
      exact orbitList_pow_ne_before_index s c d hcd _ (by change m - p - 1 + 1 < q; omega)
  apply cyclicIndex_eq_of_first_hit
  · exact merge_path_endpoint s a b c d hab hbc hcd hq
  · exact merge_path_no_early_endpoint s a b c d hab hbc hcd

end MergedSectorLength

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

/-- Remplace la permutation par l’identité sur un domaine invariant Q et conserve son action sur le complément. -/
noncomputable def neutralizeOn {A : Type u} (s : Equiv.Perm A) (Q : A → Prop)
    (hQ : ∀ a, Q (s a) ↔ Q a) : Equiv.Perm A := by
  classical
  have hs (a : A) : Q (s.symm a) ↔ Q a := by
    simpa only [Equiv.apply_symm_apply] using (hQ (s.symm a)).symm
  refine {
    toFun := fun a => if Q a then a else s a
    invFun := fun a => if Q a then a else s.symm a
    left_inv := ?_
    right_inv := ?_ }
  · intro a
    by_cases ha : Q a <;> simp [ha, hQ]
  · intro a
    by_cases ha : Q a <;> simp [ha, hs]

theorem neutralizeOn_of_mem {A : Type u} (s : Equiv.Perm A) (Q : A → Prop)
    (hQ : ∀ a, Q (s a) ↔ Q a) (a : A) (ha : Q a) :
    neutralizeOn s Q hQ a = a := by
  classical
  simp [neutralizeOn, ha]

theorem neutralizeOn_of_not_mem {A : Type u} (s : Equiv.Perm A) (Q : A → Prop)
    (hQ : ∀ a, Q (s a) ↔ Q a) (a : A) (ha : ¬ Q a) :
    neutralizeOn s Q hQ a = s a := by
  classical
  simp [neutralizeOn, ha]

end Theorie.Reseaux.PermutationOrbits
