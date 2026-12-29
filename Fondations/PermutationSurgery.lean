import Fondations.PermutationRestriction

namespace Theorie.Reseaux.PermutationOrbits

universe u

section SwapSuccessors

variable {A : Type u} [DecidableEq A]

/-- Exchange the successors of two elements by right multiplication. -/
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

theorem swapSuccessors_involutive (s : Equiv.Perm A) (a b : A) :
    swapSuccessors (swapSuccessors s a b) a b = s := by
  ext x
  by_cases ha : x = a
  · subst x; simp
  · by_cases hb : x = b
    · subst x; simp
    · rw [swapSuccessors_other _ _ _ _ ha hb, swapSuccessors_other _ _ _ _ ha hb]

theorem swapSuccessors_preserves (s : Equiv.Perm A) (a b : A)
    (P : A → Prop) (hs : ∀ x, P (s x) ↔ P x)
    (hab : P a ↔ P b) (x : A) :
    P (swapSuccessors s a b x) ↔ P x := by
  by_cases ha : x = a
  · subst x; rw [swapSuccessors_left, hs]; exact hab.symm
  · by_cases hb : x = b
    · subst x; rw [swapSuccessors_right, hs]; exact hab
    · rw [swapSuccessors_other s a b x ha hb, hs]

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

def avoidsSwap (s : Equiv.Perm A) (a b x : A) : Prop :=
  ¬ s.SameCycle x a ∧ ¬ s.SameCycle x b

omit [DecidableEq A] in
theorem avoidsSwap_apply_iff (s : Equiv.Perm A) (a b x : A) :
    avoidsSwap s a b (s x) ↔ avoidsSwap s a b x := by
  unfold avoidsSwap
  rw [Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_left]

theorem avoidsSwap_swap_apply_iff (s : Equiv.Perm A) (a b x : A) :
    avoidsSwap s a b (swapSuccessors s a b x) ↔ avoidsSwap s a b x := by
  apply swapSuccessors_preserves
  · exact avoidsSwap_apply_iff s a b
  · constructor
    · intro h; exact False.elim (h.1 (Equiv.Perm.SameCycle.refl s a))
    · intro h; exact False.elim (h.2 (Equiv.Perm.SameCycle.refl s b))

theorem avoidsSwap_swap_pow_iff (s : Equiv.Perm A) (a b x : A) (n : ℕ) :
    avoidsSwap s a b (((swapSuccessors s a b) ^ n) x) ↔ avoidsSwap s a b x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, avoidsSwap_swap_apply_iff, ih]

variable [Finite A]

theorem avoidsSwap_after (s : Equiv.Perm A) (a b x : A)
    (hx : avoidsSwap s a b x) :
    avoidsSwap (swapSuccessors s a b) a b x := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have he := (avoidsSwap_swap_pow_iff s a b x n).mpr hx
    rw [hn] at he
    exact he.1 (Equiv.Perm.SameCycle.refl s a)
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have he := (avoidsSwap_swap_pow_iff s a b x n).mpr hx
    rw [hn] at he
    exact he.2 (Equiv.Perm.SameCycle.refl s b)

theorem avoidsSwap_iff (s : Equiv.Perm A) (a b x : A) :
    avoidsSwap (swapSuccessors s a b) a b x ↔ avoidsSwap s a b x := by
  constructor
  · intro h
    have he := avoidsSwap_after (swapSuccessors s a b) a b x h
    rwa [swapSuccessors_involutive] at he
  · exact avoidsSwap_after s a b x

theorem swapSuccessors_unaffected_sameCycle_iff (s : Equiv.Perm A) (a b x y : A)
    (hx : avoidsSwap s a b x) :
    (swapSuccessors s a b).SameCycle x y ↔ s.SameCycle x y := by
  constructor
  · intro h
    have ht := avoidsSwap_after s a b x hx
    have he := swapSuccessors_sameCycle_of_avoids (swapSuccessors s a b) a b x y ht.1 ht.2 h
    rwa [swapSuccessors_involutive] at he
  · exact swapSuccessors_sameCycle_of_avoids s a b x y hx.1 hx.2

end SwapUnaffected

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Finite A] [DecidableEq A]

def swapPair (a b : A) (x : A) : Prop := x = a ∨ x = b

def swapPairLeft (a b : A) : Subtype (swapPair a b) :=
  ⟨a, Or.inl rfl⟩

def swapPairRight (a b : A) : Subtype (swapPair a b) :=
  ⟨b, Or.inr rfl⟩

theorem swapSuccessors_firstReturn_path (s : Equiv.Perm A) (a b : A)
    (x : Subtype (swapPair a b)) (y : A)
    (hy : swapSuccessors s a b y = s x.val) :
    ((swapSuccessors s a b) ^ firstReturnTime s (swapPair a b) x) y =
      (firstReturn s (swapPair a b) x).val := by
  let n := firstReturnTime s (swapPair a b) x
  have hn : 0 < n := firstReturnTime_pos s (swapPair a b) x
  have he : ∀ k < n - 1, (s ^ k) (s x.val) ≠ a ∧ (s ^ k) (s x.val) ≠ b := by
    intro k hk
    have hm := firstReturnTime_noIntermediate s (swapPair a b) x (k + 1)
      (by omega) (by omega)
    rw [pow_succ, Equiv.Perm.mul_apply] at hm
    exact ⟨fun ha => hm (Or.inl ha), fun hb => hm (Or.inr hb)⟩
  have hp := swapSuccessors_pow_eq_of_avoids s a b (s x.val) (n - 1) he
  have hadd : n - 1 + 1 = n := by omega
  change ((swapSuccessors s a b) ^ n) y = (s ^ n) x.val
  calc
    ((swapSuccessors s a b) ^ n) y =
        ((swapSuccessors s a b) ^ (n - 1 + 1)) y := by rw [hadd]
    _ = ((swapSuccessors s a b) ^ (n - 1)) (s x.val) := by
      rw [pow_succ, Equiv.Perm.mul_apply, hy]
    _ = (s ^ (n - 1)) (s x.val) := hp
    _ = (s ^ n) x.val := by rw [← Equiv.Perm.mul_apply, ← pow_succ, hadd]

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Finite A] [DecidableEq A]

omit [DecidableEq A] in
theorem swapPair_firstReturn_right_of_distinctOrbits
    (s : Equiv.Perm A) (a b : A) (h : ¬ s.SameCycle a b) :
    (firstReturn s (swapPair a b) (swapPairRight a b)).val = b := by
  let x := firstReturn s (swapPair a b) (swapPairRight a b)
  have hx : s.SameCycle b x.val :=
    firstReturn_sameCycle s (swapPair a b) (swapPairRight a b)
  rcases x.property with ha | hb
  · exact False.elim (h ((ha ▸ hx).symm))
  · exact hb

theorem swapSuccessors_merge_sameCycle (s : Equiv.Perm A) (a b : A)
    (h : ¬ s.SameCycle a b) :
    (swapSuccessors s a b).SameCycle a b := by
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

theorem swapPair_firstReturn_right_of_sameOrbit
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

variable [DecidableEq A]

theorem swapSuccessors_firstReturnTime_eq (s : Equiv.Perm A) (a b : A)
    (x y : Subtype (swapPair a b))
    (hy : swapSuccessors s a b y.val = s x.val) :
    firstReturnTime (swapSuccessors s a b) (swapPair a b) y =
      firstReturnTime s (swapPair a b) x := by
  let t := swapSuccessors s a b
  let P := swapPair a b
  let n := firstReturnTime s P x
  have hn : 0 < n := firstReturnTime_pos s P x
  have hp := swapSuccessors_firstReturn_path s a b x y.val hy
  have hm : P ((t ^ n) y.val) := by
    rw [hp]
    exact (firstReturn s P x).property
  apply Nat.le_antisymm (firstReturnTime_min t P y n hn hm)
  by_contra! hlt
  let m := firstReturnTime t P y
  have hmp : 0 < m := firstReturnTime_pos t P y
  have he : ∀ k < m - 1, (s ^ k) (s x.val) ≠ a ∧ (s ^ k) (s x.val) ≠ b := by
    intro k hk
    have hh := firstReturnTime_noIntermediate s P x (k + 1) (by omega) (by omega)
    rw [pow_succ, Equiv.Perm.mul_apply] at hh
    exact ⟨fun ha => hh (Or.inl ha), fun hb => hh (Or.inr hb)⟩
  have hpath := swapSuccessors_pow_eq_of_avoids s a b (s x.val) (m - 1) he
  have hadd : m - 1 + 1 = m := by omega
  have hpow : (t ^ m) y.val = (s ^ m) x.val := by
    calc
      (t ^ m) y.val = (t ^ (m - 1 + 1)) y.val := by rw [hadd]
      _ = (t ^ (m - 1)) (s x.val) := by rw [pow_succ, Equiv.Perm.mul_apply, hy]
      _ = (s ^ (m - 1)) (s x.val) := hpath
      _ = (s ^ m) x.val := by rw [← Equiv.Perm.mul_apply, ← pow_succ, hadd]
  have hr := firstReturnTime_mem t P y
  change P ((t ^ m) y.val) at hr
  rw [hpow] at hr
  exact firstReturnTime_noIntermediate s P x m hmp hlt hr

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u
variable {A : Type u} [Finite A] [DecidableEq A]

theorem swapSuccessors_split_not_sameCycle (s : Equiv.Perm A) (a b : A)
    (hab : a ≠ b) (h : s.SameCycle a b) :
    ¬ (swapSuccessors s a b).SameCycle a b := by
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

def UnaffectedOrbit (s : Equiv.Perm A) (a b : A) :=
  {q : PermutationOrbits.Classes s //
    q ≠ PermutationOrbits.classOf s a ∧ q ≠ PermutationOrbits.classOf s b}

theorem unaffectedOrbit_classOf_iff (s : Equiv.Perm A) (a b x : A) :
    (PermutationOrbits.classOf s x ≠ PermutationOrbits.classOf s a ∧
      PermutationOrbits.classOf s x ≠ PermutationOrbits.classOf s b) ↔
      avoidsSwap s a b x := by
  unfold avoidsSwap
  simp only [ne_eq, PermutationOrbits.classOf_eq_iff]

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

def unaffectedOrbitLabelAfter (s : Equiv.Perm A) (a b : A)
    (x : Subtype (avoidsSwap s a b)) :
    UnaffectedOrbit (swapSuccessors s a b) a b :=
  ⟨PermutationOrbits.classOf (swapSuccessors s a b) x.val,
    (unaffectedOrbit_classOf_iff (swapSuccessors s a b) a b x.val).mpr
      (avoidsSwap_after s a b x.val x.property)⟩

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

noncomputable def unaffectedOrbitEquiv (s : Equiv.Perm A) (a b : A) :
    UnaffectedOrbit s a b ≃ UnaffectedOrbit (swapSuccessors s a b) a b := by
  apply Theorie.RelationalSurgery.labelTransport (unaffectedOrbitLabel s a b)
    (unaffectedOrbitLabelAfter s a b)
    (unaffectedOrbitLabel_surjective s a b)
    (unaffectedOrbitLabelAfter_surjective s a b)
  intro x y
  exact ((unaffectedOrbitLabel_labels s a b).2 x y).trans
    (((unaffectedOrbitLabelAfter_labels s a b).2 x y).symm)

theorem card_unaffectedOrbit_eq (s : Equiv.Perm A) (a b : A) :
    Nat.card (UnaffectedOrbit s a b) =
      Nat.card (UnaffectedOrbit (swapSuccessors s a b) a b) :=
  Nat.card_congr (unaffectedOrbitEquiv s a b)

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits

universe u

section RemoveTwo

variable {A : Type u} [Finite A]

theorem natCard_remove_one (a : A) : Nat.card {x : A // x ≠ a} + 1 = Nat.card A := by
  classical
  have h := Set.ncard_compl_add_ncard ({a} : Set A)
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at h
  change Nat.card {x : A // x ≠ a} + 1 = Nat.card A at h
  exact h

def removeTwoEquiv (a b : A) (hab : a ≠ b) : {x : A // x ≠ a ∧ x ≠ b} ≃ {x : {z : A // z ≠ a} // x ≠ (⟨b, Ne.symm hab⟩ : {z : A // z ≠ a})} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : A => x ≠ a) (fun x : A => x ≠ b)).symm.trans (Equiv.subtypeEquivRight (fun x => by simp only [ne_eq, Subtype.ext_iff]))


theorem natCard_remove_two_distinct (a b : A) (hab : a ≠ b) :
    Nat.card {x : A // x ≠ a ∧ x ≠ b} + 2 = Nat.card A := by
  have h₁ := natCard_remove_one a
  have h₂ := natCard_remove_one (⟨b, Ne.symm hab⟩ : {x : A // x ≠ a})
  have h₃ := Nat.card_congr (removeTwoEquiv a b hab)
  omega

theorem natCard_remove_two_equal (a b : A) (hab : a = b) :
    Nat.card {x : A // x ≠ a ∧ x ≠ b} + 1 = Nat.card A := by
  subst b
  let e : {x : A // x ≠ a ∧ x ≠ a} ≃ {x : A // x ≠ a} :=
    { toFun := fun x => ⟨x.val, x.property.1⟩
      invFun := fun x => ⟨x.val, x.property, x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  rw [Nat.card_congr e]
  exact natCard_remove_one a

end RemoveTwo

section OrbitCount

variable {A : Type u} [Finite A]

noncomputable def orbitCount (s : Equiv.Perm A) : ℕ :=
  Nat.card (PermutationOrbits.Classes s)

theorem orbitCount_of_sameCycle (s : Equiv.Perm A) (a b : A)
    (h : s.SameCycle a b) :
    Nat.card (UnaffectedOrbit s a b) + 1 = orbitCount s := by
  let := PermutationOrbits.finite_classes s
  exact natCard_remove_two_equal _ _ ((PermutationOrbits.classOf_eq_iff s a b).mpr h)

theorem orbitCount_of_distinctCycles (s : Equiv.Perm A) (a b : A)
    (h : ¬ s.SameCycle a b) :
    Nat.card (UnaffectedOrbit s a b) + 2 = orbitCount s := by
  let := PermutationOrbits.finite_classes s
  exact natCard_remove_two_distinct _ _ (fun he => h ((PermutationOrbits.classOf_eq_iff s a b).mp he))

variable [DecidableEq A]

theorem orbitCount_swap_merge (s : Equiv.Perm A) (a b : A)
    (h : ¬ s.SameCycle a b) :
    orbitCount (swapSuccessors s a b) + 1 = orbitCount s := by
  have h₁ := orbitCount_of_distinctCycles s a b h
  have h₂ := orbitCount_of_sameCycle (swapSuccessors s a b) a b
    (swapSuccessors_merge_sameCycle s a b h)
  have h₃ := card_unaffectedOrbit_eq s a b
  omega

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

theorem swapSuccessors_sector_path (s : Equiv.Perm A) (a b : A)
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

theorem swapSuccessors_sector_member (s : Equiv.Perm A) (a b x : A)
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

omit [Fintype A] in
theorem swapSuccessors_comm (s : Equiv.Perm A) (a b : A) :
    swapSuccessors s a b = swapSuccessors s b a := by
  unfold swapSuccessors
  rw [Equiv.swap_comm]

theorem swapSuccessors_split_sector_partition (s : Equiv.Perm A)
    (a b x : A) (hab : a ≠ b) (h : s.SameCycle a b)
    (hx : s.SameCycle a x) :
    ((swapSuccessors s a b).SameCycle b (s x) ↔ x ∈ sectorBetween s a b h) ∧
    ((swapSuccessors s a b).SameCycle a (s x) ↔ x ∈ sectorBetween s b a h.symm) := by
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

def AugmentedMove (a b x y : A) : Prop :=
  r x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def AugmentedWalk (a b : A) : A → A → Prop :=
  Relation.ReflTransGen (AugmentedMove r a b)

theorem augmentedWalk_of_walk (a b : A) {x y : A}
    (h : Relation.ReflTransGen r x y) : AugmentedWalk r a b x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact ih.tail (Or.inl hm)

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

theorem swapReturn_time_eq_other (s : Equiv.Perm A) (P : A → Prop)
    (x z : Subtype P) (hz : z ≠ x) :
    firstReturnTime (swapSuccessors s x.val (returnPredecessor s P x)) P z =
      firstReturnTime s P z := by
  apply firstReturnTime_eq_of_path_eq
  intro n _ hn
  exact swapReturn_pow_eq s P x z hz n hn

theorem swapReturn_firstReturn_eq_other (s : Equiv.Perm A) (P : A → Prop)
    (x z : Subtype P) (hz : z ≠ x) :
    firstReturn (swapSuccessors s x.val (returnPredecessor s P x)) P z =
      firstReturn s P z := by
  apply Subtype.ext
  simp only [firstReturn_val]
  rw [swapReturn_time_eq_other s P x z hz]
  exact swapReturn_pow_eq s P x z hz _ (le_refl _)

theorem swapReturn_firstReturn_eq_root (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) :
    firstReturn (swapSuccessors s x.val (returnPredecessor s P x)) P x =
      firstReturn s P x := by
  let t := swapSuccessors s x.val (returnPredecessor s P x)
  have he : t x.val = (firstReturn s P x).val := by
    dsimp [t]
    rw [swapSuccessors_left, returnPredecessor_apply]
    exact firstReturn_val s P x
  have hp : P (t x.val) := he.symm ▸ (firstReturn s P x).property
  have ht := firstReturnTime_eq_one t P x hp
  apply Subtype.ext
  change (t ^ firstReturnTime t P x) x.val = (firstReturn s P x).val
  rw [ht, pow_one]
  exact he

theorem swapReturn_inducedPerm_eq (s : Equiv.Perm A) (P : A → Prop)
    (x : Subtype P) :
    inducedPerm (swapSuccessors s x.val (returnPredecessor s P x)) P =
      inducedPerm s P := by
  apply Equiv.ext
  intro z
  simp only [inducedPerm_apply]
  by_cases hz : z = x
  · subst z
    exact swapReturn_firstReturn_eq_root s P x
  · exact swapReturn_firstReturn_eq_other s P x z hz

end InducedInvariance

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.RelationalSurgery

variable {A : Type*} {r : A → A → Prop}

theorem walk_perm_pow (s : Equiv.Perm A)
    (h : ∀ a : A, Relation.ReflTransGen r a (s a)) (a : A) (n : ℕ) :
    Relation.ReflTransGen r a ((s ^ n) a) := by
  induction n with
  | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using (Relation.ReflTransGen.refl : Relation.ReflTransGen r a a)
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (h _)

theorem walk_of_perm_sameCycle [Finite A] (s : Equiv.Perm A)
    (h : ∀ a : A, Relation.ReflTransGen r a (s a)) {a b : A}
    (hab : s.SameCycle a b) : Relation.ReflTransGen r a b := by
  obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
  rw [← hn]
  exact walk_perm_pow s h a n

def relationSetoid (r : A → A → Prop) (h : Equivalence r) : Setoid A :=
  ⟨r, h⟩

def RetainedLabel {Q : Type*} (f : A → Q) (P : A → Prop) :=
  {q : Q // ∃ a : A, P a ∧ f a = q}

def retainedLabel {Q : Type*} (f : A → Q) (P : A → Prop)
    (a : Subtype P) : RetainedLabel f P :=
  ⟨f a.val, ⟨a.val, a.property, rfl⟩⟩

noncomputable def retainedLabelEquivOfAll {Q : Type*} (f : A → Q)
    (P : A → Prop) (h : ∀ q : Q, ∃ a : A, P a ∧ f a = q) :
    RetainedLabel f P ≃ Q :=
  Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun q => ⟨⟨q, h q⟩, rfl⟩⟩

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

omit [Finite A] in theorem swapMerge_union_apply_iff (x : A) :
    (s.SameCycle a (swapSuccessors s a b x) ∨ s.SameCycle b (swapSuccessors s a b x)) ↔
      (s.SameCycle a x ∨ s.SameCycle b x) := by
  by_cases ha : x = a
  · subst x
    rw [swapSuccessors_left]
    simp only [Equiv.Perm.sameCycle_apply_right]
    exact ⟨fun _ => Or.inl (Equiv.Perm.SameCycle.refl _ _),
      fun _ => Or.inr (Equiv.Perm.SameCycle.refl _ _)⟩
  · by_cases hb : x = b
    · subst x
      rw [swapSuccessors_right]
      simp only [Equiv.Perm.sameCycle_apply_right]
      exact ⟨fun _ => Or.inr (Equiv.Perm.SameCycle.refl _ _),
        fun _ => Or.inl (Equiv.Perm.SameCycle.refl _ _)⟩
    · rw [swapSuccessors_other s a b x ha hb]
      simp only [Equiv.Perm.sameCycle_apply_right]

omit [Finite A] in theorem swapMerge_union_pow_iff (x : A) (n : ℕ) :
    (s.SameCycle a ((swapSuccessors s a b ^ n) x) ∨
      s.SameCycle b ((swapSuccessors s a b ^ n) x)) ↔
      (s.SameCycle a x ∨ s.SameCycle b x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, swapMerge_union_apply_iff]
    exact ih

theorem swapMerge_sameCycle_subset_union (x : A)
    (h : (swapSuccessors s a b).SameCycle a x) :
    s.SameCycle a x ∨ s.SameCycle b x := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  exact (swapMerge_union_pow_iff s a b a n).mpr
    (Or.inl (Equiv.Perm.SameCycle.refl _ _))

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

theorem orbitCount_sumPerm (s : Equiv.Perm A) (t : Equiv.Perm B) :
    orbitCount (Equiv.Perm.sumCongr s t) = orbitCount s + orbitCount t :=
  card_classes_sumPerm s t

section ElementaryBoolOrbits

def boolFlip : Equiv.Perm Bool := Equiv.swap false true

@[simp] theorem boolFlip_apply (b : Bool) : boolFlip b = !b := by
  cases b <;> decide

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

omit [Finite A] in theorem uniqueOrbitExit_path (s t : Equiv.Perm A)
    (h : HasUniqueOrbitExit s t) (a : A) (ha : s a ≠ t a)
    (n : ℕ) (hn : ∀ j < n, (t ^ j) (t a) ≠ a) :
    (s ^ n) (t a) = (t ^ n) (t a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun j hj => hn j (by omega))
    rw [pow_succ', Equiv.Perm.mul_apply, he, pow_succ', Equiv.Perm.mul_apply]
    apply uniqueOrbitExit_agrees_except s t h (a := a)
    · refine ⟨((n + 1 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply]
    · exact ha
    · exact Ne.symm (hn n (by omega))

end UniqueExitRefinement

section OrderedRefinement

variable {A : Type u} [Finite A]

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

end OrderedRefinement


section SectorRefinement

variable {A : Type u} [Finite A]

def IsSectorRefinement (s t : Equiv.Perm A) : Prop :=
  IsOrderedRefinement s t ∧
    ∀ a b : A, t.SameCycle a b → s a ≠ t a → s b ≠ t b → a = b

theorem sectorRefinement_refl (s : Equiv.Perm A) :
    IsSectorRefinement s s := by
  refine ⟨orderedRefinement_refl s, ?_⟩
  intro a b _ ha _
  exact False.elim (ha rfl)

theorem sectorRefinement_sameCycle (s t : Equiv.Perm A)
    (h : IsSectorRefinement s t) {a b : A}
    (hab : t.SameCycle a b) : s.SameCycle a b :=
  orderedRefinement_sameCycle s t h.1 hab

theorem sectorRefinement_exit (s t : Equiv.Perm A)
    (h : IsSectorRefinement s t) (a : A) (ha : s a ≠ t a) :
    ¬ t.SameCycle a (s a) := by
  intro hc
  exact ha (orderedRefinement_agrees_inside s t h.1 a hc).symm


theorem sectorRefinement_uniqueOrbitExit (s t : Equiv.Perm A)
    (h : IsSectorRefinement s t) : HasUniqueOrbitExit s t := h.2

end SectorRefinement


section SectorRefinementCorrection

variable {A : Type u} [Finite A] [DecidableEq A]

omit [Finite A] [DecidableEq A] in theorem sectorRefinement_correction_other_ne (s t : Equiv.Perm A)
    (a : A) (ha : s a ≠ t a) :
    s (s.symm (t a)) ≠ t (s.symm (t a)) := by
  intro he
  have hb : t a = t (s.symm (t a)) :=
    (s.apply_symm_apply (t a)).symm.trans he
  have hab := t.injective hb
  exact ha ((congrArg (fun x => s x) hab).trans (s.apply_symm_apply (t a)))

omit [Finite A] in theorem sectorRefinement_correction_agrees (s t : Equiv.Perm A)
    (a : A) :
    swapSuccessors s a (s.symm (t a)) a = t a := by
  rw [swapSuccessors_left, Equiv.apply_symm_apply]

omit [Finite A] in theorem sectorRefinement_correction_no_new (s t : Equiv.Perm A)
    (a : A) (ha : s a ≠ t a) (x : A)
    (hx : swapSuccessors s a (s.symm (t a)) x ≠ t x) :
    s x ≠ t x := by
  by_cases hxa : x = a
  · subst x
    exact ha
  · by_cases hxb : x = s.symm (t a)
    · subst x
      exact sectorRefinement_correction_other_ne s t a ha
    · rw [swapSuccessors_other s a (s.symm (t a)) x hxa hxb] at hx
      exact hx

end SectorRefinementCorrection




section UniqueExitCorrection

variable {A : Type u} [Finite A]

theorem uniqueOrbitExit_successor_sameCycle (s t : Equiv.Perm A)
    (h : HasUniqueOrbitExit s t) (a : A) :
    s.SameCycle a (t a) := by
  by_cases ha : s a = t a
  · exact ⟨1, by simpa using ha⟩
  · have hc : t.SameCycle (t a) a := (show t.SameCycle a (t a) from
      ⟨1, by simp⟩).symm
    have hex : ∃ n : ℕ, (t ^ n) (t a) = a := hc.exists_nat_pow_eq
    classical
    let n := Nat.find hex
    have hn : (t ^ n) (t a) = a := Nat.find_spec hex
    have hmin : ∀ j < n, (t ^ j) (t a) ≠ a := by
      intro j hj he
      exact (Nat.not_le_of_lt hj) (Nat.find_min' hex he)
    have hp := uniqueOrbitExit_path s t h a ha n hmin
    have he : (s ^ n) (t a) = a := hp.trans hn
    exact (show s.SameCycle (t a) a from
      ⟨(n : ℤ), by simpa only [zpow_natCast] using he⟩).symm

theorem uniqueOrbitExit_correction_pair (s t : Equiv.Perm A)
    (h : HasUniqueOrbitExit s t) (a : A) (ha : s a ≠ t a) :
    a ≠ s.symm (t a) ∧ s.SameCycle a (s.symm (t a)) ∧
      ¬ t.SameCycle a (s.symm (t a)) := by
  have hn := uniqueOrbitExit_boundary_predecessor s t h a ha
  refine ⟨?_, ?_, hn⟩
  · intro he
    apply hn
    rw [← he]
  · have hc := uniqueOrbitExit_successor_sameCycle s t h a
    have hb : s.SameCycle (s.symm (t a)) (t a) := by
      refine ⟨1, ?_⟩
      simp
    exact hc.trans hb.symm

end UniqueExitCorrection


section CorrectionMeasure

variable {A : Type u} [Fintype A] [DecidableEq A]

def successorDefect (s t : Equiv.Perm A) : ℕ :=
  (Finset.univ.filter (fun x => s x ≠ t x)).card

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
    exact sectorRefinement_correction_no_new s t a ha x hx
  · intro he
    have hm : a ∈ Finset.univ.filter (fun x => s x ≠ t x) := by
      simp [ha]
    rw [← he] at hm
    have hn := (Finset.mem_filter.mp hm).2
    exact hn (sectorRefinement_correction_agrees s t a)

omit [Fintype A] in theorem uniqueOrbitExit_correction_preserved (s t : Equiv.Perm A)
    (h : HasUniqueOrbitExit s t) (a : A) (ha : s a ≠ t a) :
    HasUniqueOrbitExit (swapSuccessors s a (s.symm (t a))) t := by
  intro x y hxy hx hy
  exact h x y hxy (sectorRefinement_correction_no_new s t a ha x hx)
    (sectorRefinement_correction_no_new s t a ha y hy)

end CorrectionMeasure


section SectorRotationUniqueness

variable {A : Type u}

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

theorem merge_path_after_switch (s : Equiv.Perm A) (b c d : A)
    (hbc : ¬ s.SameCycle b c) (hcd : s.SameCycle c d)
    (m : ℕ) (hm : m < (cyclicIndex s c d hcd).val) :
    ((swapSuccessors s b c) ^ (m + 1)) b = (s ^ (m + 1)) c := by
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

end MergePaths
section MergedPathComposition

variable {A : Type u} [Fintype A] [DecidableEq A]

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
  exact merge_path_after_switch s b c d hbc hcd m hm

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

theorem merge_path_no_early_endpoint (s : Equiv.Perm A) (a b c d : A)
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

end MergedPathComposition
section MergedSectorLength

variable {A : Type u} [Fintype A] [DecidableEq A]

theorem merge_path_sameCycle (s : Equiv.Perm A) (a b c d : A)
    (hab : s.SameCycle a b) (hbc : ¬ s.SameCycle b c)
    (hcd : s.SameCycle c d) (hq : 0 < (cyclicIndex s c d hcd).val) :
    (swapSuccessors s b c).SameCycle a d := by
  refine ⟨((cyclicIndex s a b hab).val + (cyclicIndex s c d hcd).val : ℕ), ?_⟩
  rw [zpow_natCast]
  exact merge_path_endpoint s a b c d hab hbc hcd hq

theorem cyclicIndex_merge_add (s : Equiv.Perm A) (a b c d : A)
    (hab : s.SameCycle a b) (hbc : ¬ s.SameCycle b c)
    (hcd : s.SameCycle c d) (hq : 0 < (cyclicIndex s c d hcd).val) :
    (cyclicIndex (swapSuccessors s b c) a d
      (merge_path_sameCycle s a b c d hab hbc hcd hq)).val =
    (cyclicIndex s a b hab).val + (cyclicIndex s c d hcd).val := by
  apply cyclicIndex_eq_of_first_hit
  · exact merge_path_endpoint s a b c d hab hbc hcd hq
  · exact merge_path_no_early_endpoint s a b c d hab hbc hcd

end MergedSectorLength

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits
universe u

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
