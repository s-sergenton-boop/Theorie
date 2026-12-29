import Fondations.PermutationCyclicOrder

namespace Theorie.Reseaux.PermutationOrbits

universe u

section FirstReturn

variable {A : Type u} [Finite A]
variable (s : Equiv.Perm A) (P : A → Prop)

theorem firstReturn_exists (a : Subtype P) :
    ∃ n : ℕ, 0 < n ∧ P ((s ^ n) a.val) := by
  obtain ⟨n, hn, _, he⟩ : ∃ n : ℕ, 0 < n ∧ n ≤ orderOf s ∧
      (s ^ n) a.val = a.val :=
    (Equiv.Perm.SameCycle.refl s a.val).exists_pow_eq''
  refine ⟨n, hn, ?_⟩
  rw [he]
  exact a.property

/-- Least strictly positive return time to the retained subset. -/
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

theorem firstReturnTime_min (a : Subtype P) (n : ℕ)
    (hn : 0 < n) (hm : P ((s ^ n) a.val)) :
    firstReturnTime s P a ≤ n := by
  classical
  exact Nat.find_min' (firstReturn_exists s P a) ⟨hn, hm⟩

theorem firstReturnTime_noIntermediate (a : Subtype P) (n : ℕ)
    (hn : 0 < n) (hlt : n < firstReturnTime s P a) :
    ¬ P ((s ^ n) a.val) := by
  intro hm
  exact (Nat.not_lt_of_ge (firstReturnTime_min s P a n hn hm)) hlt

noncomputable def firstReturn (a : Subtype P) : Subtype P :=
  ⟨(s ^ firstReturnTime s P a) a.val, firstReturnTime_mem s P a⟩

@[simp] theorem firstReturn_val (a : Subtype P) :
    (firstReturn s P a).val = (s ^ firstReturnTime s P a) a.val := rfl

theorem firstReturn_sameCycle (a : Subtype P) :
    s.SameCycle a.val (firstReturn s P a).val := by
  refine ⟨(firstReturnTime s P a : ℤ), ?_⟩
  rw [zpow_natCast, firstReturn_val]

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

theorem firstReturnTime_not_lt_of_eq (a b : Subtype P)
    (h : firstReturn s P a = firstReturn s P b) :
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

theorem firstReturnTime_eq_of_eq (a b : Subtype P)
    (h : firstReturn s P a = firstReturn s P b) :
    firstReturnTime s P a = firstReturnTime s P b := by
  have h₁ := firstReturnTime_not_lt_of_eq s P a b h
  have h₂ := firstReturnTime_not_lt_of_eq s P b a h.symm
  omega

theorem firstReturn_injective : Function.Injective (firstReturn s P) := by
  intro a b h
  have ht := firstReturnTime_eq_of_eq s P a b h
  have he := congrArg Subtype.val h
  simp only [firstReturn_val] at he
  rw [← ht] at he
  exact Subtype.ext ((s ^ firstReturnTime s P a).injective he)

theorem firstReturn_bijective : Function.Bijective (firstReturn s P) := by
  classical
  let : Fintype (Subtype P) := Fintype.ofFinite _
  exact ⟨firstReturn_injective s P, Finite.surjective_of_injective (firstReturn_injective s P)⟩

/-- Permutation induced by retaining an arbitrary subset of a finite permutation. -/
noncomputable def inducedPerm : Equiv.Perm (Subtype P) :=
  Equiv.ofBijective (firstReturn s P) (firstReturn_bijective s P)

@[simp] theorem inducedPerm_apply (a : Subtype P) :
    inducedPerm s P a = firstReturn s P a := rfl

theorem inducedPerm_apply_val (a : Subtype P) :
    (inducedPerm s P a).val = (s ^ firstReturnTime s P a) a.val := rfl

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

theorem inducedPerm_pow_sameCycle (a : Subtype P) (n : ℕ) :
    s.SameCycle a.val (((inducedPerm s P) ^ n) a).val := by
  induction n with
  | zero => simp [Equiv.Perm.SameCycle.refl]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, inducedPerm_apply]
    exact ih.trans (firstReturn_sameCycle s P (((inducedPerm s P) ^ n) a))

theorem inducedPerm_sameCycle_forward (a b : Subtype P)
    (h : (inducedPerm s P).SameCycle a b) : s.SameCycle a.val b.val := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  simpa only [hn] using inducedPerm_pow_sameCycle s P a n

theorem inducedPerm_sameCycle_of_pow (n : ℕ) (a b : Subtype P)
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

theorem inducedPerm_sameCycle_iff (a b : Subtype P) :
    (inducedPerm s P).SameCycle a b ↔ s.SameCycle a.val b.val := by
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

/-- Original orbit classes meeting the retained subset. -/
def RetainedOrbit := {q : PermutationOrbits.Classes s //
  ∃ a : A, P a ∧ PermutationOrbits.classOf s a = q}

def retainedOrbitLabel (a : Subtype P) : RetainedOrbit s P :=
  ⟨PermutationOrbits.classOf s a.val, ⟨a.val, a.property, rfl⟩⟩

omit [Finite A] in
theorem retainedOrbitLabel_surjective :
    Function.Surjective (retainedOrbitLabel s P) := by
  intro q
  obtain ⟨a, ha, he⟩ := q.property
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

theorem retainedOrbitLabel_eq_iff (a b : Subtype P) :
    retainedOrbitLabel s P a = retainedOrbitLabel s P b ↔
      (inducedPerm s P).SameCycle a b := by
  rw [inducedPerm_sameCycle_iff]
  constructor
  · intro h
    exact (PermutationOrbits.classOf_eq_iff s a.val b.val).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((PermutationOrbits.classOf_eq_iff s a.val b.val).mpr h)

theorem retainedOrbit_labels :
    PermutationOrbits.Labels (inducedPerm s P) (retainedOrbitLabel s P) :=
  ⟨retainedOrbitLabel_surjective s P, retainedOrbitLabel_eq_iff s P⟩

noncomputable def inducedOrbitEquiv :
    PermutationOrbits.Classes (inducedPerm s P) ≃ RetainedOrbit s P :=
  PermutationOrbits.labelEquiv (inducedPerm s P) (retainedOrbitLabel s P)
    (retainedOrbit_labels s P)

@[simp] theorem inducedOrbitEquiv_classOf (a : Subtype P) :
    inducedOrbitEquiv s P (PermutationOrbits.classOf (inducedPerm s P) a) =
      retainedOrbitLabel s P a :=
  PermutationOrbits.labelEquiv_classOf _ _ _ a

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

theorem firstReturnTime_gt_one_of_exit (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) (hx : ¬ P (s x.val)) :
    1 < firstReturnTime s P x := by
  have hp := firstReturnTime_pos s P x
  by_contra hn
  have he : firstReturnTime s P x = 1 := by omega
  have hm := firstReturnTime_mem s P x
  rw [he, pow_one] at hm
  exact hx hm

noncomputable def returnPredecessor (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) : A :=
  (s ^ (firstReturnTime s P x - 1)) x.val

theorem returnPredecessor_sameCycle (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) :
    s.SameCycle x.val (returnPredecessor s P x) := by
  unfold returnPredecessor
  exact ⟨((firstReturnTime s P x - 1 : ℕ) : ℤ), by simp⟩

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

theorem returnPredecessor_not_mem_of_exit (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) (hx : ¬ P (s x.val)) :
    ¬ P (returnPredecessor s P x) := by
  have hp := firstReturnTime_gt_one_of_exit s P x hx
  intro hm
  have he := firstReturnTime_min s P x (firstReturnTime s P x - 1)
    (by omega) hm
  omega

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

theorem firstReturnTime_eq_of_path_eq (s t : Equiv.Perm A) (P : A → Prop)
    (a b : Subtype P)
    (h : ∀ n : ℕ, 0 < n → n ≤ firstReturnTime s P b →
      (t ^ n) a.val = (s ^ n) b.val) :
    firstReturnTime t P a = firstReturnTime s P b := by
  have hm : P ((t ^ firstReturnTime s P b) a.val) := by
    rw [h _ (firstReturnTime_pos s P b) (le_refl _)]
    exact firstReturnTime_mem s P b
  have hle := firstReturnTime_min t P a _ (firstReturnTime_pos s P b) hm
  have hn := firstReturnTime_mem t P a
  rw [h _ (firstReturnTime_pos t P a) hle] at hn
  exact le_antisymm hle (firstReturnTime_min s P b _ (firstReturnTime_pos t P a) hn)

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

noncomputable def retainedOrbitEquivOfAll (s : Equiv.Perm A) (P : A → Prop)
    (h : ∀ a : A, ∃ b : A, P b ∧ s.SameCycle a b) :
    RetainedOrbit s P ≃ PermutationOrbits.Classes s := by
  apply Equiv.ofBijective Subtype.val
  constructor
  · exact Subtype.val_injective
  · intro q
    obtain ⟨a, rfl⟩ := PermutationOrbits.classOf_surjective s q
    obtain ⟨b, hb, hab⟩ := h a
    exact ⟨⟨PermutationOrbits.classOf s a,
      ⟨b, hb, (PermutationOrbits.classOf_eq_iff s b a).mpr hab.symm⟩⟩, rfl⟩

end AllOrbitsRetained

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

section NestedInduced
variable {A : Type u} [Finite A]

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
  have ht := firstReturnTime_pos t P z
  have hmem : P ((t ^ m) z.val) := by
    change P ((t ^ m) x.val)
    rw [hme]
    exact firstReturnTime_mem s P z
  have hmin := firstReturnTime_min t P z m hm hmem
  have htime : firstReturnTime t P z = m := by
    by_contra hn
    exact hma _ ht (by omega) (firstReturnTime_mem t P z)
  rw [inducedPerm_apply_val, inducedPerm_apply_val, htime]
  exact hme.symm
end NestedInduced

end Theorie.Reseaux.PermutationOrbits
