import Fondations.PermutationCyclicOrder

/-!
# Restriction d’une permutation par premier retour

## Construction

Pour une permutation `s` d’un type fini et un prédicat `P`, la permutation
`inducedPerm s P` parcourt chaque orbite dans son ordre initial en sautant
les éléments qui ne satisfont pas `P`. Le sous-ensemble retenu peut être
vide et aucune hypothèse de stabilité par `s` n’est nécessaire.

`firstReturnTime` impose un temps strictement positif. Une orbite dont
un seul élément est retenu donne donc un point fixe de la permutation
induite. `firstReturnTime_eq_iff` permet de vérifier un retour proposé.

## Orbites conservées

`inducedPerm_sameCycle_iff` caractérise la relation d’orbite sur les
éléments retenus. `inducedOrbitEquiv` identifie les orbites induites aux
orbites initiales qui rencontrent le sous-ensemble. Les autres disparaissent.

## Comparaison et modifications locales

`firstReturnTime_eq_of_mem_iff` compare les temps de retour à partir des
seuls tests d’appartenance. Pour comparer les points de retour eux-mêmes,
utiliser `firstReturn_eq_of_path_eq` lorsque les trajectoires coïncident.

`returnPredecessor` et les résultats d’évitement isolent les portions de
trajectoire utiles aux échanges de successeurs. `inducedPerm_eq_of_superset`
permet de propager une égalité de permutations induites à un sous-ensemble
plus petit.
-/
namespace Theorie.Reseaux.PermutationOrbits

universe u

section FirstReturn

variable {A : Type u} [Finite A]
variable (s : Equiv.Perm A) (P : A → Prop)

/-- Sur un domaine fini, tout élément retenu revient dans le sous-ensemble après un nombre strictement positif d’itérations, au plus tard lors du retour à son point de départ. -/
theorem firstReturn_exists (a : Subtype P) :
    ∃ n : ℕ, 0 < n ∧ P ((s ^ n) a.val) := by
  obtain ⟨n, hn, _, he⟩ : ∃ n : ℕ, 0 < n ∧ n ≤ orderOf s ∧
      (s ^ n) a.val = a.val :=
    (Equiv.Perm.SameCycle.refl s a.val).exists_pow_eq''
  refine ⟨n, hn, ?_⟩
  rw [he]
  exact a.property

/-- Plus petit temps strictement positif auquel la trajectoire issue de a rencontre de nouveau le sous-ensemble défini par P. -/
noncomputable def firstReturnTime (a : Subtype P) : ℕ := by
  classical
  exact Nat.find (firstReturn_exists s P a)

theorem firstReturnTime_pos (a : Subtype P) :
    0 < firstReturnTime s P a := by
  classical
  exact (Nat.find_spec (firstReturn_exists s P a)).1

theorem firstReturnTime_mem (a : Subtype P) :
    P ((s ^ firstReturnTime s P a) a.val) := by
  classical
  exact (Nat.find_spec (firstReturn_exists s P a)).2

/-- Tout temps strictement positif aboutissant dans le sous-ensemble retenu majore le temps de premier retour. -/
theorem firstReturnTime_min (a : Subtype P) (n : ℕ)
    (hn : 0 < n) (hm : P ((s ^ n) a.val)) :
    firstReturnTime s P a ≤ n := by
  classical
  exact Nat.find_min' (firstReturn_exists s P a) ⟨hn, hm⟩

/-- Aucun point intermédiaire strictement compris entre le départ et le premier retour ne satisfait P. -/
theorem firstReturnTime_noIntermediate (a : Subtype P) (n : ℕ)
    (hn : 0 < n) (hlt : n < firstReturnTime s P a) :
    ¬ P ((s ^ n) a.val) := by
  intro hm
  exact (Nat.not_lt_of_ge (firstReturnTime_min s P a n hn hm)) hlt

/-- Critère complet de premier retour : temps positif, arrivée dans le sous-ensemble et absence de visite intermédiaire. Permet de certifier un temps calculé explicitement. -/
theorem firstReturnTime_eq_iff (a : Subtype P) (n : ℕ) :
    firstReturnTime s P a = n ↔
      0 < n ∧ P ((s ^ n) a.val) ∧
      ∀ j : ℕ, 0 < j → j < n → ¬ P ((s ^ j) a.val) := by
  constructor
  · rintro rfl
    exact ⟨firstReturnTime_pos s P a, firstReturnTime_mem s P a,
      firstReturnTime_noIntermediate s P a⟩
  · rintro ⟨hn, hm, ha⟩
    apply le_antisymm (firstReturnTime_min s P a n hn hm)
    exact Nat.le_of_not_gt fun h => ha _ (firstReturnTime_pos s P a) h
      (firstReturnTime_mem s P a)

/-- Premier élément retenu rencontré après le départ, en suivant le sens de la permutation. Il peut coïncider avec le point de départ. -/
noncomputable def firstReturn (a : Subtype P) : Subtype P :=
  ⟨(s ^ firstReturnTime s P a) a.val, firstReturnTime_mem s P a⟩

@[simp] theorem firstReturn_val (a : Subtype P) :
    (firstReturn s P a).val = (s ^ firstReturnTime s P a) a.val := rfl

/-- Le premier retour reste dans l’orbite initiale. -/
theorem firstReturn_sameCycle (a : Subtype P) :
    s.SameCycle a.val (firstReturn s P a).val := by
  refine ⟨(firstReturnTime s P a : ℤ), ?_⟩
  rw [zpow_natCast, firstReturn_val]

/-- Lorsque le successeur immédiat est retenu, aucune étape supplémentaire n’est nécessaire. -/
theorem firstReturnTime_eq_one (a : Subtype P) (h : P (s a.val)) :
    firstReturnTime s P a = 1 := by
  have hm := firstReturnTime_min s P a 1 (by decide) (by simpa using h)
  have hp := firstReturnTime_pos s P a
  omega

theorem firstReturn_eq_apply (a : Subtype P) (h : P (s a.val)) :
    (firstReturn s P a).val = s a.val := by
  rw [firstReturn_val, firstReturnTime_eq_one s P a h, pow_one]

end FirstReturn

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section InducedPermutation

variable {A : Type u} [Finite A]
variable (s : Equiv.Perm A) (P : A → Prop)

/-- Deux points retenus distincts ne peuvent avoir le même premier retour : sur chaque orbite, chacun possède un successeur retenu distinct. -/
theorem firstReturn_injective : Function.Injective (firstReturn s P) := by
  have not_lt (a b : Subtype P) (h : firstReturn s P a = firstReturn s P b) :
      ¬ firstReturnTime s P a < firstReturnTime s P b := by
    intro hlt
    let m := firstReturnTime s P a
    let n := firstReturnTime s P b
    have hm : 0 < m := firstReturnTime_pos s P a
    have hmn : m < n := hlt
    have he : (s ^ m) a.val = (s ^ n) b.val :=
      congrArg Subtype.val h
    have hadd : n = m + (n - m) := by omega
    have heq : a.val = (s ^ (n - m)) b.val := by
      apply (s ^ m).injective
      calc
        (s ^ m) a.val = (s ^ n) b.val := he
        _ = (s ^ (m + (n - m))) b.val := by rw [← hadd]
        _ = (s ^ m) ((s ^ (n - m)) b.val) := by rw [pow_add, Equiv.Perm.mul_apply]
    have hpos : 0 < n - m := by omega
    have hbound : n - m < n := by omega
    apply firstReturnTime_noIntermediate s P b (n - m) hpos hbound
    rw [← heq]
    exact a.property
  intro a b h
  have ht := le_antisymm (Nat.le_of_not_gt (not_lt b a h.symm))
    (Nat.le_of_not_gt (not_lt a b h))
  have he := congrArg Subtype.val h
  simp only [firstReturn_val] at he
  rw [← ht] at he
  exact Subtype.ext ((s ^ firstReturnTime s P a).injective he)

/-- La finitude transforme l’injectivité du premier retour en bijectivité sur le sous-ensemble retenu. -/
theorem firstReturn_bijective : Function.Bijective (firstReturn s P) :=
  ⟨firstReturn_injective s P, Finite.surjective_of_injective (firstReturn_injective s P)⟩

/-- Permutation obtenue en parcourant chaque orbite et en sautant les éléments non retenus. Aucune stabilité préalable du sous-ensemble n’est exigée. -/
noncomputable def inducedPerm : Equiv.Perm (Subtype P) :=
  Equiv.ofBijective (firstReturn s P) (firstReturn_bijective s P)

@[simp] theorem inducedPerm_apply (a : Subtype P) :
    inducedPerm s P a = firstReturn s P a := rfl

/-- Exprime le successeur induit comme un itéré de la permutation initiale au temps de premier retour. -/
theorem inducedPerm_apply_val (a : Subtype P) :
    (inducedPerm s P a).val = (s ^ firstReturnTime s P a) a.val := rfl

/-- La permutation induite conserve tout successeur immédiat appartenant au sous-ensemble retenu. -/
theorem inducedPerm_eq_apply (a : Subtype P) (h : P (s a.val)) :
    (inducedPerm s P a).val = s a.val :=
  firstReturn_eq_apply s P a h

end InducedPermutation

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section InducedOrbits

variable {A : Type u} [Finite A]
variable (s : Equiv.Perm A) (P : A → Prop)

/-- La restriction par premier retour préserve et reflète la relation d’orbite entre les éléments retenus. -/
theorem inducedPerm_sameCycle_iff (a b : Subtype P) :
    (inducedPerm s P).SameCycle a b ↔ s.SameCycle a.val b.val := by
  have inducedPerm_pow_sameCycle (s : Equiv.Perm A) (P : A → Prop) (a : Subtype P) (n : ℕ) :
      s.SameCycle a.val (((inducedPerm s P) ^ n) a).val := by
    induction n with
    | zero => simp [Equiv.Perm.SameCycle.refl]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, inducedPerm_apply]
      exact ih.trans (firstReturn_sameCycle s P (((inducedPerm s P) ^ n) a))
  have inducedPerm_sameCycle_forward (s : Equiv.Perm A) (P : A → Prop) (a b : Subtype P)
      (h : (inducedPerm s P).SameCycle a b) : s.SameCycle a.val b.val := by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    simpa only [hn] using inducedPerm_pow_sameCycle s P a n
  have inducedPerm_sameCycle_of_pow (s : Equiv.Perm A) (P : A → Prop) (n : ℕ) (a b : Subtype P)
      (h : (s ^ n) a.val = b.val) : (inducedPerm s P).SameCycle a b := by
    induction n using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      by_cases hz : n = 0
      · subst n
        have he : a = b := Subtype.ext (by simpa using h)
        subst b
        exact Equiv.Perm.SameCycle.refl _ _
      · have hn : 0 < n := Nat.pos_of_ne_zero hz
        have hm : P ((s ^ n) a.val) := by rw [h]; exact b.property
        let k := firstReturnTime s P a
        have hk : 0 < k := firstReturnTime_pos s P a
        have hkn : k ≤ n := firstReturnTime_min s P a n hn hm
        have hlt : n - k < n := by omega
        have hadd : n - k + k = n := Nat.sub_add_cancel hkn
        have he : (s ^ (n - k)) (firstReturn s P a).val = b.val := by
          rw [firstReturn_val]
          change (s ^ (n - k)) ((s ^ k) a.val) = b.val
          rw [← Equiv.Perm.mul_apply, ← pow_add, hadd]
          exact h
        have hr := ih (n - k) hlt (firstReturn s P a) he
        have hs : (inducedPerm s P).SameCycle a (firstReturn s P a) := by
          refine ⟨1, ?_⟩
          rw [zpow_one, inducedPerm_apply]
        exact hs.trans hr
  constructor
  · exact inducedPerm_sameCycle_forward s P a b
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact inducedPerm_sameCycle_of_pow s P n a b hn

end InducedOrbits

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section InducedClasses

variable {A : Type u} [Finite A]
variable (s : Equiv.Perm A) (P : A → Prop)

/-- Sous-type des orbites initiales rencontrant le sous-ensemble retenu. Les orbites entièrement supprimées en sont exclues. -/
def RetainedOrbit := Theorie.RelationalSurgery.RetainedLabel (classOf s) P

/-- Associe à un élément retenu son orbite initiale, munie du témoin de son intersection avec le sous-ensemble. -/
def retainedOrbitLabel (a : Subtype P) : RetainedOrbit s P :=
  Theorie.RelationalSurgery.retainedLabel (classOf s) P a

omit [Finite A] in
theorem retainedOrbitLabel_surjective :
    Function.Surjective (retainedOrbitLabel s P) := by
  intro q
  obtain ⟨a, ha, he⟩ := q.property
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

/-- Deux points retenus ont la même étiquette exactement lorsqu’ils appartiennent à la même orbite induite. -/
theorem retainedOrbitLabel_eq_iff (a b : Subtype P) :
    retainedOrbitLabel s P a = retainedOrbitLabel s P b ↔
      (inducedPerm s P).SameCycle a b := by
  rw [inducedPerm_sameCycle_iff]
  constructor
  · intro h
    exact (PermutationOrbits.classOf_eq_iff s a.val b.val).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((PermutationOrbits.classOf_eq_iff s a.val b.val).mpr h)

/-- Les orbites initiales conservées fournissent un étiquetage exact des orbites de la permutation induite. -/
theorem retainedOrbit_labels :
    PermutationOrbits.Labels (inducedPerm s P) (retainedOrbitLabel s P) :=
  ⟨retainedOrbitLabel_surjective s P, retainedOrbitLabel_eq_iff s P⟩

/-- Bijection canonique entre les orbites induites et les orbites initiales rencontrant le sous-ensemble retenu. -/
noncomputable def inducedOrbitEquiv :
    PermutationOrbits.Classes (inducedPerm s P) ≃ RetainedOrbit s P :=
  PermutationOrbits.labelEquiv (inducedPerm s P) (retainedOrbitLabel s P)
    (retainedOrbit_labels s P)

@[simp] theorem inducedOrbitEquiv_classOf (a : Subtype P) :
    inducedOrbitEquiv s P (PermutationOrbits.classOf (inducedPerm s P) a) =
      retainedOrbitLabel s P a :=
  PermutationOrbits.labelEquiv_classOf _ _ _ a

/-- Le nombre d’orbites après restriction est le nombre d’orbites initiales possédant au moins un élément retenu. -/
theorem card_inducedOrbits :
    Nat.card (PermutationOrbits.Classes (inducedPerm s P)) =
      Nat.card (RetainedOrbit s P) :=
  Nat.card_congr (inducedOrbitEquiv s P)

end InducedClasses

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section ReturnCrossing

variable {A : Type u} [Finite A]

/-- Une sortie immédiate du sous-ensemble impose un retour après au moins deux étapes. -/
theorem firstReturnTime_gt_one_of_exit (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) (hx : ¬ P (s x.val)) :
    1 < firstReturnTime s P x := by
  have hp := firstReturnTime_pos s P x
  by_contra hn
  have he : firstReturnTime s P x = 1 := by omega
  have hm := firstReturnTime_mem s P x
  rw [he, pow_one] at hm
  exact hx hm

/-- Dernier point de la trajectoire avant le premier retour. Si le retour est immédiat, ce point est le point de départ. -/
noncomputable def returnPredecessor (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) : A :=
  (s ^ (firstReturnTime s P x - 1)) x.val

theorem returnPredecessor_sameCycle (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) :
    s.SameCycle x.val (returnPredecessor s P x) := by
  unfold returnPredecessor
  exact ⟨((firstReturnTime s P x - 1 : ℕ) : ℤ), by simp⟩

/-- Le successeur du prédécesseur de retour est exactement le premier point retenu rencontré après le départ. -/
theorem returnPredecessor_apply (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) :
    s (returnPredecessor s P x) = (firstReturn s P x).val := by
  have hp := firstReturnTime_pos s P x
  have he : firstReturnTime s P x - 1 + 1 = firstReturnTime s P x := by omega
  rw [firstReturn_val]
  unfold returnPredecessor
  calc
    s ((s ^ (firstReturnTime s P x - 1)) x.val) =
        (s ^ (firstReturnTime s P x - 1 + 1)) x.val := by
          rw [pow_succ', Equiv.Perm.mul_apply]
    _ = (s ^ firstReturnTime s P x) x.val := by rw [he]

/-- Après une sortie immédiate, le prédécesseur du premier retour appartient au complément du sous-ensemble. -/
theorem returnPredecessor_not_mem_of_exit (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) (hx : ¬ P (s x.val)) :
    ¬ P (returnPredecessor s P x) := by
  have hp := firstReturnTime_gt_one_of_exit s P x hx
  intro hm
  have he := firstReturnTime_min s P x (firstReturnTime s P x - 1)
    (by omega) hm
  omega

/-- Construit le franchissement rentrant associé à une sortie, avec appartenance à la même orbite et distinction des points concernés. -/
theorem returnPredecessor_crossing (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) (hx : ¬ P (s x.val)) :
    s.SameCycle x.val (returnPredecessor s P x) ∧
      x.val ≠ returnPredecessor s P x ∧
      ¬ P (returnPredecessor s P x) ∧
      P (s (returnPredecessor s P x)) := by
  have hn := returnPredecessor_not_mem_of_exit s P x hx
  refine ⟨returnPredecessor_sameCycle s P x, ?_, hn, ?_⟩
  · intro he
    exact hn (he ▸ x.property)
  · rw [returnPredecessor_apply]
    exact (firstReturn s P x).property

end ReturnCrossing

section ReturnAvoidance

variable {A : Type u} [Finite A]

/-- Avant son premier retour, une trajectoire issue d’un point retenu évite tous les autres points retenus. -/
theorem firstReturn_path_avoids_other_retained (s : Equiv.Perm A) (P : A → Prop)
    (x z : Subtype P) (hz : z ≠ x) (k : ℕ)
    (hk : k < firstReturnTime s P z) :
    (s ^ k) z.val ≠ x.val := by
  intro he
  by_cases hk0 : k = 0
  · subst k
    apply hz
    apply Subtype.ext
    simpa using he
  · have hm : P ((s ^ k) z.val) := he.symm ▸ x.property
    have ht := firstReturnTime_min s P z k (by omega) hm
    omega

/-- Avant son premier retour, une trajectoire évite le prédécesseur de retour associé à tout autre point retenu. -/
theorem firstReturn_path_avoids_other_predecessor (s : Equiv.Perm A) (P : A → Prop)
    (x z : Subtype P) (hz : z ≠ x) (k : ℕ)
    (hk : k < firstReturnTime s P z) :
    (s ^ k) z.val ≠ returnPredecessor s P x := by
  intro he
  have hn : (s ^ (k + 1)) z.val = (firstReturn s P x).val := by
    rw [pow_succ', Equiv.Perm.mul_apply, he, returnPredecessor_apply]
  have hm : P ((s ^ (k + 1)) z.val) := hn.symm ▸ (firstReturn s P x).property
  have ht := firstReturnTime_min s P z (k + 1) (by omega) hm
  have heq : k + 1 = firstReturnTime s P z := by omega
  rw [heq] at hn
  have hf : firstReturn s P z = firstReturn s P x := by
    apply Subtype.ext
    rw [firstReturn_val]
    exact hn
  exact hz (firstReturn_injective s P hf)


end ReturnAvoidance

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section ReturnComparison

variable {A : Type u} [Finite A]

/-- Deux systèmes finis, éventuellement sur des domaines différents, ont le même temps de premier retour lorsque les tests d’appartenance coïncident à chaque instant positif jusqu’au retour de référence inclus. -/
theorem firstReturnTime_eq_of_mem_iff {B : Type*} [Finite B]
    (s : Equiv.Perm A) (t : Equiv.Perm B) (P : A → Prop) (Q : B → Prop)
    (a : Subtype P) (b : Subtype Q)
    (h : ∀ n : ℕ, 0 < n → n ≤ firstReturnTime s P a →
      (Q ((t ^ n) b.val) ↔ P ((s ^ n) a.val))) :
    firstReturnTime t Q b = firstReturnTime s P a := by
  apply (firstReturnTime_eq_iff t Q b _).mpr
  refine ⟨firstReturnTime_pos s P a, ?_, ?_⟩
  · exact (h _ (firstReturnTime_pos s P a) le_rfl).mpr (firstReturnTime_mem s P a)
  · intro j hj hjn hm
    exact firstReturnTime_noIntermediate s P a j hj hjn ((h j hj hjn.le).mp hm)

/-- L’égalité des positions successives jusqu’au premier retour de référence suffit à préserver le temps de retour, même avec des points de départ différents. -/
theorem firstReturnTime_eq_of_path_eq (s t : Equiv.Perm A) (P : A → Prop)
    (a b : Subtype P)
    (h : ∀ n : ℕ, 0 < n → n ≤ firstReturnTime s P b →
      (t ^ n) a.val = (s ^ n) b.val) :
    firstReturnTime t P a = firstReturnTime s P b := by
  apply firstReturnTime_eq_of_mem_iff s t P P b a
  intro n hn hle
  rw [h n hn hle]

/-- L’accord des trajectoires aux temps strictement positifs jusqu’au retour de référence préserve le point de premier retour. -/
theorem firstReturn_eq_of_path_eq (s t : Equiv.Perm A) (P : A → Prop)
    (a b : Subtype P)
    (h : ∀ n : ℕ, 0 < n → n ≤ firstReturnTime s P b →
      (t ^ n) a.val = (s ^ n) b.val) :
    firstReturn t P a = firstReturn s P b := by
  apply Subtype.ext
  simp only [firstReturn_val]
  rw [firstReturnTime_eq_of_path_eq s t P a b h]
  exact h _ (firstReturnTime_pos s P b) (le_refl _)

end ReturnComparison

section AllOrbitsRetained

variable {A : Type u}

/-- Lorsque chaque orbite initiale rencontre le sous-ensemble retenu, aucune classe n’est perdue. Cette équivalence ne requiert pas la finitude. -/
noncomputable def retainedOrbitEquivOfAll (s : Equiv.Perm A) (P : A → Prop)
    (h : ∀ a : A, ∃ b : A, P b ∧ s.SameCycle a b) :
    RetainedOrbit s P ≃ PermutationOrbits.Classes s := by
  apply Theorie.RelationalSurgery.retainedLabelEquivOfAll (classOf s) P
  intro q
  obtain ⟨a, rfl⟩ := classOf_surjective s q
  obtain ⟨b, hb, hab⟩ := h a
  exact ⟨b, hb, (classOf_eq_iff s b a).mpr hab.symm⟩

end AllOrbitsRetained

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

section NestedInduced
variable {A : Type u} [Finite A]

/-- Pour P inclus dans Q, deux permutations induisant la même permutation sur Q induisent aussi la même permutation sur P. Principe de compatibilité des restrictions emboîtées. -/
theorem inducedPerm_eq_of_superset (s t : Equiv.Perm A) (P Q : A → Prop)
    (hpq : ∀ x, P x → Q x) (he : inducedPerm s Q = inducedPerm t Q) :
    inducedPerm s P = inducedPerm t P := by
  have path : ∀ n : ℕ, ∀ x : Subtype Q, 0 < n → P ((s ^ n) x.val) →
      (∀ j : ℕ, 0 < j → j < n → ¬ P ((s ^ j) x.val)) →
      ∃ m : ℕ, 0 < m ∧ (t ^ m) x.val = (s ^ n) x.val ∧
        ∀ j : ℕ, 0 < j → j < m → ¬ P ((t ^ j) x.val) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn hend hav
      let k := firstReturnTime s Q x
      let l := firstReturnTime t Q x
      have hk : 0 < k := firstReturnTime_pos s Q x
      have hl : 0 < l := firstReturnTime_pos t Q x
      have hkn : k ≤ n := firstReturnTime_min s Q x n hn (hpq _ hend)
      have hstep : (t ^ l) x.val = (s ^ k) x.val := by
        have hh := congrArg (fun p : Equiv.Perm (Subtype Q) => (p x).val) he.symm
        exact hh
      have havoid : ∀ j : ℕ, 0 < j → j < l → ¬ P ((t ^ j) x.val) := by
        intro j hj hjl hp
        exact firstReturnTime_noIntermediate t Q x j hj hjl (hpq _ hp)
      by_cases hkn' : k = n
      · exact ⟨l, hl, hstep.trans (by rw [hkn']), havoid⟩
      · let y := firstReturn s Q x
        have hy : y.val = (s ^ k) x.val := rfl
        have htail : (s ^ (n - k)) y.val = (s ^ n) x.val := by
          rw [hy, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkn]
        obtain ⟨m, hm, hme, hma⟩ := ih (n - k) (by omega) y (by omega)
          (htail.symm ▸ hend) (by
            intro j hj hjn hp
            apply hav (j + k) (by omega) (by omega)
            rw [pow_add, Equiv.Perm.mul_apply, ← hy]
            exact hp)
        refine ⟨m + l, by omega, ?_, ?_⟩
        · rw [pow_add, Equiv.Perm.mul_apply, hstep, ← hy, hme, htail]
        · intro j hj hjml hp
          by_cases hjl : j < l
          · exact havoid j hj hjl hp
          · by_cases hje : j = l
            · rw [hje, hstep] at hp
              exact hav k hk (by omega) hp
            · have hjadd : j - l + l = j := by omega
              apply hma (j - l) (by omega) (by omega)
              rw [← hjadd, pow_add, Equiv.Perm.mul_apply, hstep, ← hy] at hp
              exact hp
  apply Equiv.ext
  intro z
  apply Subtype.ext
  let x : Subtype Q := ⟨z.val, hpq _ z.property⟩
  let n := firstReturnTime s P z
  obtain ⟨m, hm, hme, hma⟩ := path n x (firstReturnTime_pos s P z)
    (firstReturnTime_mem s P z) (firstReturnTime_noIntermediate s P z)
  have hmem : P ((t ^ m) z.val) := by
    change P ((t ^ m) x.val)
    rw [hme]
    exact firstReturnTime_mem s P z
  have htime : firstReturnTime t P z = m :=
    (firstReturnTime_eq_iff t P z m).mpr ⟨hm, hmem, hma⟩
  rw [inducedPerm_apply_val, inducedPerm_apply_val, htime]
  exact hme.symm
end NestedInduced

end Theorie.Reseaux.PermutationOrbits
