import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Permutation orbits, including singleton cycles of fixed points. -/

namespace Theorie.Reseaux

namespace PermutationOrbits
variable {A B : Type*} (s : Equiv.Perm A)

def Classes := Quotient (Equiv.Perm.SameCycle.setoid s)

def classOf (a : A) : Classes s := Quotient.mk _ a

theorem classOf_eq_iff (a b : A) : classOf s a = classOf s b ↔ s.SameCycle a b := by
  change (Quotient.mk (Equiv.Perm.SameCycle.setoid s) a =
    Quotient.mk (Equiv.Perm.SameCycle.setoid s) b) ↔ s.SameCycle a b
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact @Quotient.sound A (Equiv.Perm.SameCycle.setoid s) a b h

theorem classOf_surjective : Function.Surjective (classOf s) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨a,rfl⟩

@[simp] theorem classOf_apply (a : A) : classOf s (s a) = classOf s a := by
  apply (classOf_eq_iff s _ _).mpr
  exact (Equiv.Perm.SameCycle.refl s a).apply_left

@[simp] theorem classOf_symm_apply (a : A) : classOf s (s.symm a) = classOf s a := by
  apply (classOf_eq_iff s _ _).mpr
  exact (Equiv.Perm.SameCycle.refl s a).symm_apply_left

theorem finite_classes [Finite A] : Finite (Classes s) :=
  Finite.of_surjective (classOf s) (classOf_surjective s)

theorem card_classes_le [Finite A] : Nat.card (Classes s) ≤ Nat.card A :=
  Nat.card_le_card_of_surjective (classOf s) (classOf_surjective s)

/-- A surjective labelling with exactly the orbit equivalence as its fibres. -/
def Labels (f : A → B) : Prop := Function.Surjective f ∧
  ∀ a b, f a = f b ↔ s.SameCycle a b

theorem labels_classOf : Labels s (classOf s) :=
  ⟨classOf_surjective s,classOf_eq_iff s⟩

theorem Labels.invariant {f : A → B} (h : Labels s f) (a : A) : f (s a) = f a :=
  (h.2 _ _).mpr ((Equiv.Perm.SameCycle.refl s a).apply_left)

/-- A labelling is a relabelling of the quotient, not an arbitrary merging. -/
noncomputable def labelEquiv (f : A → B) (h : Labels s f) : Classes s ≃ B := by
  let g : Classes s → B := Quotient.lift f (fun a b hab => (h.2 a b).mpr hab)
  apply Equiv.ofBijective g
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    exact (classOf_eq_iff s a b).mpr ((h.2 a b).mp hab)
  · intro b
    obtain ⟨a,ha⟩ := h.1 b
    exact ⟨classOf s a,ha⟩

@[simp] theorem labelEquiv_classOf (f : A → B) (h : Labels s f) (a : A) :
    labelEquiv s f h (classOf s a) = f a := rfl

theorem Labels.card_eq {f : A → B} (h : Labels s f) : Nat.card (Classes s) = Nat.card B :=
  Nat.card_congr (labelEquiv s f h)

end PermutationOrbits
end Theorie.Reseaux

#print axioms Theorie.Reseaux.PermutationOrbits.Classes
#print axioms Theorie.Reseaux.PermutationOrbits.classOf
#print axioms Theorie.Reseaux.PermutationOrbits.classOf_eq_iff
#print axioms Theorie.Reseaux.PermutationOrbits.classOf_surjective
#print axioms Theorie.Reseaux.PermutationOrbits.classOf_apply
#print axioms Theorie.Reseaux.PermutationOrbits.classOf_symm_apply
#print axioms Theorie.Reseaux.PermutationOrbits.finite_classes
#print axioms Theorie.Reseaux.PermutationOrbits.card_classes_le
#print axioms Theorie.Reseaux.PermutationOrbits.Labels
#print axioms Theorie.Reseaux.PermutationOrbits.labels_classOf
#print axioms Theorie.Reseaux.PermutationOrbits.Labels.invariant
#print axioms Theorie.Reseaux.PermutationOrbits.labelEquiv
#print axioms Theorie.Reseaux.PermutationOrbits.labelEquiv_classOf
#print axioms Theorie.Reseaux.PermutationOrbits.Labels.card_eq
namespace Theorie.Reseaux.PermutationOrbits

universe u v

variable {A : Type u} {B : Type v}

theorem permCongr_sameCycle_iff (e : A ≃ B) (s : Equiv.Perm A) (a b : A) :
    (e.permCongr s).SameCycle (e a) (e b) ↔ s.SameCycle a b := by
  have hz (n : ℤ) : e.permCongr (s ^ n) = (e.permCongr s) ^ n :=
    map_zpow (Equiv.permCongrHom e) s n
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, e.injective ?_⟩
    rw [← show e.permCongr (s ^ n) (e a) = e ((s ^ n) a) by simp [Equiv.permCongr_def], hz]
    exact hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← hz]
    simp only [Equiv.permCongr_def, Equiv.trans_apply, Equiv.symm_apply_apply, hn]

noncomputable def transportClasses (e : A ≃ B) (s : Equiv.Perm A) :
    PermutationOrbits.Classes s ≃ PermutationOrbits.Classes (e.permCongr s) := by
  apply PermutationOrbits.labelEquiv s (fun a => PermutationOrbits.classOf (e.permCongr s) (e a))
  constructor
  · intro q
    obtain ⟨b, hb⟩ := PermutationOrbits.classOf_surjective (e.permCongr s) q
    obtain ⟨a, ha⟩ := e.surjective b
    exact ⟨a, by simpa only [ha] using hb⟩
  · intro a b
    rw [PermutationOrbits.classOf_eq_iff, permCongr_sameCycle_iff]

theorem transportClasses_card (e : A ≃ B) (s : Equiv.Perm A) :
    Nat.card (PermutationOrbits.Classes s) =
      Nat.card (PermutationOrbits.Classes (e.permCongr s)) :=
  Nat.card_congr (transportClasses e s)

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.Reseaux.PermutationOrbits


universe u v


variable {A : Type u} {C : Type v}

def orbitFiberLabel (s : Equiv.Perm A) (f : A → C)
    (h : ∀ a b, s.SameCycle a b → f a = f b) :
    PermutationOrbits.Classes s → C :=
  Quotient.lift f h

@[simp] theorem orbitFiberLabel_classOf (s : Equiv.Perm A) (f : A → C)
    (h : ∀ a b, s.SameCycle a b → f a = f b) (a : A) :
    orbitFiberLabel s f h (PermutationOrbits.classOf s a) = f a := rfl

noncomputable def fiberOrbitEquiv (s : Equiv.Perm A) (f : A → C)
    (h : ∀ a b, s.SameCycle a b → f a = f b)
    (hs : ∀ a, f (s a) = f a) (c : C) :
    PermutationOrbits.Classes (s.subtypePerm (p := fun a => f a = c) (fun a => by rw [hs a])) ≃
      {q : PermutationOrbits.Classes s // orbitFiberLabel s f h q = c} := by
  apply PermutationOrbits.labelEquiv _ (fun a => ⟨PermutationOrbits.classOf s a.val, a.property⟩)
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨a, ha⟩ := PermutationOrbits.classOf_surjective s q
    have hc : f a = c := by
      rw [← ha] at hq
      exact hq
    refine ⟨⟨a, hc⟩, ?_⟩
    exact Subtype.ext ha
  · intro a b
    rw [Subtype.ext_iff, PermutationOrbits.classOf_eq_iff, Equiv.Perm.sameCycle_subtypePerm]


end Theorie.Reseaux.PermutationOrbits

namespace Theorie.RelationalSurgery

universe u v w

variable {A : Type u} {B : Type v} {C : Type w}

/-- Surjective labellings with identical fibres have equivalent codomains. -/
noncomputable def labelTransport (f : A → B) (g : A → C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : B ≃ C := by
  let rep : B → A := fun b => Classical.choose (hf b)
  have hr (b : B) : f (rep b) = b := Classical.choose_spec (hf b)
  apply Equiv.ofBijective (fun b => g (rep b))
  constructor
  · intro b c he
    have hh := (h (rep b) (rep c)).mpr he
    rwa [hr, hr] at hh
  · intro c
    obtain ⟨a, ha⟩ := hg c
    refine ⟨f a, ?_⟩
    exact ((h (rep (f a)) a).mp (hr (f a))).trans ha

theorem labelTransport_apply (f : A → B) (g : A → C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) (a : A) :
    labelTransport f g hf hg h (f a) = g a := by
  change g (Classical.choose (hf (f a))) = g a
  exact (h _ _).mp (Classical.choose_spec (hf (f a)))

theorem labelTransport_card (f : A → B) (g : A → C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    Nat.card B = Nat.card C :=
  Nat.card_congr (labelTransport f g hf hg h)

end Theorie.RelationalSurgery

namespace Theorie.Reseaux.PermutationOrbits

universe u

section MixedOrbits

variable {A : Type u} [Finite A]

theorem exists_cycle_exit (s : Equiv.Perm A) (P : A → Prop)
    (a b : A) (hc : s.SameCycle a b) (ha : P a) (hb : ¬ P b) :
    ∃ x : A, s.SameCycle a x ∧ P x ∧ ¬ P (s x) := by
  classical
  by_contra hn
  have hs : ∀ x : A, s.SameCycle a x → P x → P (s x) := by
    intro x hx hp
    by_contra hnp
    exact hn ⟨x, hx, hp, hnp⟩
  have hp : ∀ n : ℕ, P ((s ^ n) a) := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      apply hs _ _ ih
      exact ⟨(n : ℤ), by simp⟩
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  exact hb (hn ▸ hp n)

theorem exists_opposite_cycle_crossings (s : Equiv.Perm A) (P : A → Prop)
    (a b : A) (hc : s.SameCycle a b) (ha : P a) (hb : ¬ P b) :
    ∃ x y : A, s.SameCycle x y ∧ P x ∧ ¬ P (s x) ∧
      ¬ P y ∧ P (s y) := by
  classical
  obtain ⟨x, hx, hpx, hnx⟩ := exists_cycle_exit s P a b hc ha hb
  obtain ⟨y, hy, hny, hpy⟩ := exists_cycle_exit s (fun z => ¬ P z)
    b a hc.symm hb (fun h => h ha)
  exact ⟨x, y, hx.symm.trans (hc.trans hy), hpx, hnx, hny, not_not.mp hpy⟩

end MixedOrbits

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.RelationalSurgery

variable {A Q : Type*}

def LostLabel (f : A → Q) (P : A → Prop) :=
  {q : Q // ∀ a : A, f a = q → ¬ P a}

def EntirelyExcluded (r : A → A → Prop) (P : A → Prop) (a : A) : Prop :=
  ∀ b : A, r a b → ¬ P b

theorem lostLabel_classOf_iff (f : A → Q) (P : A → Prop)
    (r : A → A → Prop) (h : ∀ a b, f a = f b ↔ r a b) (a : A) :
    (∀ b : A, f b = f a → ¬ P b) ↔ EntirelyExcluded r P a := by
  constructor
  · intro he b hb
    exact he b ((h a b).mpr hb).symm
  · intro he b hb
    exact he b ((h a b).mp hb.symm)

noncomputable def lostLabelRep (f : A → Q) (P : A → Prop)
    (hf : Function.Surjective f) (q : LostLabel f P) : A :=
  Classical.choose (hf q.val)

theorem lostLabelRep_spec (f : A → Q) (P : A → Prop)
    (hf : Function.Surjective f) (q : LostLabel f P) :
    f (lostLabelRep f P hf q) = q.val :=
  Classical.choose_spec (hf q.val)

theorem lostLabelRep_excluded (f : A → Q) (P : A → Prop)
    (hf : Function.Surjective f) (r : A → A → Prop)
    (h : ∀ a b, f a = f b ↔ r a b) (q : LostLabel f P) :
    EntirelyExcluded r P (lostLabelRep f P hf q) := by
  apply (lostLabel_classOf_iff f P r h _).mp
  intro b hb
  exact q.property b (hb.trans (lostLabelRep_spec f P hf q))

noncomputable def retainedLostLabelEquiv (f : A → Q) (P : A → Prop) :
    {q : Q // ∃ a : A, P a ∧ f a = q} ⊕ LostLabel f P ≃ Q := by
  classical
  apply Equiv.ofBijective (Sum.elim Subtype.val Subtype.val)
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext h)
      | inr y =>
        obtain ⟨a, ha, he⟩ := x.property
        exact False.elim (y.property a (he.trans h) ha)
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨a, ha, he⟩ := y.property
        exact False.elim (x.property a (he.trans h.symm) ha)
      | inr y => exact congrArg Sum.inr (Subtype.ext h)
  · intro q
    by_cases h : ∃ a : A, P a ∧ f a = q
    · exact ⟨Sum.inl ⟨q, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨q, fun a ha hp => h ⟨a, hp, ha⟩⟩, rfl⟩

theorem retainedLostLabel_card [Finite Q] (f : A → Q) (P : A → Prop) :
    Nat.card {q : Q // ∃ a : A, P a ∧ f a = q} +
      Nat.card (LostLabel f P) = Nat.card Q := by
  let : Finite (LostLabel f P) := by unfold LostLabel; infer_instance
  have h := Nat.card_congr (retainedLostLabelEquiv f P)
  rw [Nat.card_sum] at h
  exact h

end Theorie.RelationalSurgery

namespace Theorie.Reseaux.PermutationOrbits

variable {A : Type*}

theorem pow_eq_of_entirelyExcluded (s t : Equiv.Perm A) (P : A → Prop)
    (h : ∀ a : A, ¬ P a → t a = s a) (a : A)
    (ha : Theorie.RelationalSurgery.EntirelyExcluded s.SameCycle P a) (n : ℕ) :
    (t ^ n) a = (s ^ n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc : s.SameCycle a ((s ^ n) a) := ⟨(n : ℤ), by simp⟩
    simp only [pow_succ', Equiv.Perm.mul_apply]
    rw [ih, h _ (ha _ hc)]

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.RelationalSurgery

variable {A Q R : Type*}

noncomputable def lostLabelTransportForward (f : A → Q) (g : A → R)
    (P : A → Prop) (hf : Function.Surjective f)
    (h : ∀ a : A, EntirelyExcluded (fun x y => f x = f y) P a →
      ∀ b : A, f a = f b ↔ g a = g b)
    (q : LostLabel f P) : LostLabel g P := by
  let a := lostLabelRep f P hf q
  have ha : EntirelyExcluded (fun x y => f x = f y) P a :=
    lostLabelRep_excluded f P hf _ (fun _ _ => Iff.rfl) q
  refine ⟨g a, ?_⟩
  intro b hb
  exact ha b ((h a ha b).mpr hb.symm)

noncomputable def lostLabelTransport (f : A → Q) (g : A → R)
    (P : A → Prop) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h₁ : ∀ a : A, EntirelyExcluded (fun x y => f x = f y) P a →
      ∀ b : A, f a = f b ↔ g a = g b)
    (h₂ : ∀ a : A, EntirelyExcluded (fun x y => g x = g y) P a →
      ∀ b : A, g a = g b ↔ f a = f b) :
    LostLabel f P ≃ LostLabel g P := by
  apply Equiv.ofBijective (lostLabelTransportForward f g P hf h₁)
  constructor
  · intro x y he
    let a := lostLabelRep f P hf x
    let b := lostLabelRep f P hf y
    have ha : EntirelyExcluded (fun x y => f x = f y) P a :=
      lostLabelRep_excluded f P hf _ (fun _ _ => Iff.rfl) x
    have hg : g a = g b := congrArg Subtype.val he
    apply Subtype.ext
    exact (lostLabelRep_spec f P hf x).symm.trans
      (((h₁ a ha b).mpr hg).trans (lostLabelRep_spec f P hf y))
  · intro q
    let a := lostLabelRep g P hg q
    have ha : EntirelyExcluded (fun x y => g x = g y) P a :=
      lostLabelRep_excluded g P hg _ (fun _ _ => Iff.rfl) q
    let x := lostLabelTransportForward g f P hg h₂ q
    let b := lostLabelRep f P hf x
    have hb : EntirelyExcluded (fun x y => f x = f y) P b :=
      lostLabelRep_excluded f P hf _ (fun _ _ => Iff.rfl) x
    have he : f b = f a := lostLabelRep_spec f P hf x
    refine ⟨x, Subtype.ext ?_⟩
    exact ((h₁ b hb a).mp he).trans (lostLabelRep_spec g P hg q)

end Theorie.RelationalSurgery

namespace Theorie.Reseaux.PermutationOrbits

universe u v

section SumPermutationOrbits

variable {A : Type u} {B : Type v} [Finite A] [Finite B]
variable (s : Equiv.Perm A) (t : Equiv.Perm B)

omit [Finite A] [Finite B] in theorem sumPerm_pow_inl (a : A) (n : ℕ) :
    (Equiv.Perm.sumCongr s t ^ n) (Sum.inl a) = Sum.inl ((s ^ n) a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' , pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    rfl

omit [Finite A] [Finite B] in theorem sumPerm_pow_inr (b : B) (n : ℕ) :
    (Equiv.Perm.sumCongr s t ^ n) (Sum.inr b) = Sum.inr ((t ^ n) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    rfl

theorem sumPerm_sameCycle_inl (a b : A) :
    (Equiv.Perm.sumCongr s t).SameCycle (Sum.inl a) (Sum.inl b) ↔ s.SameCycle a b := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [sumPerm_pow_inl] at hn
    exact ⟨(n : ℤ), by rw [zpow_natCast]; exact Sum.inl.inj hn⟩
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨(n : ℤ), by rw [zpow_natCast, sumPerm_pow_inl, hn]⟩

theorem sumPerm_sameCycle_inr (a b : B) :
    (Equiv.Perm.sumCongr s t).SameCycle (Sum.inr a) (Sum.inr b) ↔ t.SameCycle a b := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [sumPerm_pow_inr] at hn
    exact ⟨(n : ℤ), by rw [zpow_natCast]; exact Sum.inr.inj hn⟩
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨(n : ℤ), by rw [zpow_natCast, sumPerm_pow_inr, hn]⟩

theorem sumPerm_not_sameCycle (a : A) (b : B) :
    ¬ (Equiv.Perm.sumCongr s t).SameCycle (Sum.inl a) (Sum.inr b) := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [sumPerm_pow_inl] at hn
  cases hn

def sumPermOrbitLabel : A ⊕ B → PermutationOrbits.Classes s ⊕ PermutationOrbits.Classes t
  | Sum.inl a => Sum.inl (PermutationOrbits.classOf s a)
  | Sum.inr b => Sum.inr (PermutationOrbits.classOf t b)

omit [Finite A] [Finite B] in theorem sumPermOrbitLabel_surjective :
    Function.Surjective (sumPermOrbitLabel s t) := by
  intro q
  cases q with
  | inl q =>
    obtain ⟨a, ha⟩ := PermutationOrbits.classOf_surjective s q
    exact ⟨Sum.inl a, congrArg Sum.inl ha⟩
  | inr q =>
    obtain ⟨b, hb⟩ := PermutationOrbits.classOf_surjective t q
    exact ⟨Sum.inr b, congrArg Sum.inr hb⟩

theorem sumPermOrbitLabel_labels :
    PermutationOrbits.Labels (Equiv.Perm.sumCongr s t) (sumPermOrbitLabel s t) := by
  refine ⟨sumPermOrbitLabel_surjective s t, ?_⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simp only [sumPermOrbitLabel, Sum.inl.injEq, PermutationOrbits.classOf_eq_iff, sumPerm_sameCycle_inl]
    | inr b =>
      simp [sumPermOrbitLabel, sumPerm_not_sameCycle]
  | inr a =>
    cases b with
    | inl b =>
      constructor
      · intro h; cases h
      · intro h; exact False.elim (sumPerm_not_sameCycle s t b a h.symm)
    | inr b =>
      simp only [sumPermOrbitLabel, Sum.inr.injEq, PermutationOrbits.classOf_eq_iff, sumPerm_sameCycle_inr]

noncomputable def sumPermOrbitEquiv :
    PermutationOrbits.Classes (Equiv.Perm.sumCongr s t) ≃
      PermutationOrbits.Classes s ⊕ PermutationOrbits.Classes t :=
  PermutationOrbits.labelEquiv _ _ (sumPermOrbitLabel_labels s t)

end SumPermutationOrbits
section ExtensionOrbitCounts

variable {A : Type u} {B : Type v} [Finite A] [Finite B]

theorem card_classes_sumPerm (s : Equiv.Perm A) (t : Equiv.Perm B) :
    Nat.card (Classes (Equiv.Perm.sumCongr s t)) = Nat.card (Classes s) + Nat.card (Classes t) := by
  let : Finite (PermutationOrbits.Classes s) := PermutationOrbits.finite_classes s
  let : Finite (PermutationOrbits.Classes t) := PermutationOrbits.finite_classes t
  rw [Nat.card_congr (sumPermOrbitEquiv s t), Nat.card_sum]

end ExtensionOrbitCounts

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.RelationalSurgery

universe u v w z

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}

def sumLabel (f : A → C) (g : B → D) : A ⊕ B → C ⊕ D
  | Sum.inl a => Sum.inl (f a)
  | Sum.inr b => Sum.inr (g b)

theorem sumLabel_surjective (f : A → C) (g : B → D)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (sumLabel f g) := by
  intro q
  cases q with
  | inl c =>
    obtain ⟨a, rfl⟩ := hf c
    exact ⟨Sum.inl a, rfl⟩
  | inr d =>
    obtain ⟨b, rfl⟩ := hg d
    exact ⟨Sum.inr b, rfl⟩

theorem sumLabel_eq_iff (f : A → C) (g : B → D) (x y : A ⊕ B) :
    sumLabel f g x = sumLabel f g y ↔
      match x, y with
      | Sum.inl a, Sum.inl b => f a = f b
      | Sum.inr a, Sum.inr b => g a = g b
      | _, _ => False := by
  cases x <;> cases y <;> simp [sumLabel]

def quotientLabel (s : Setoid A) (f : A → C)
    (h : ∀ a b, s.r a b → f a = f b) : Quotient s → C :=
  Quotient.lift f h

theorem quotientLabel_bijective (s : Setoid A) (f : A → C)
    (h : ∀ a b, s.r a b → f a = f b)
    (he : ∀ a b, f a = f b ↔ s.r a b)
    (hf : Function.Surjective f) :
    Function.Bijective (quotientLabel s f h) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    exact Quotient.sound ((he a b).mp hab)
  · intro c
    obtain ⟨a, rfl⟩ := hf c
    exact ⟨Quotient.mk s a, rfl⟩

end Theorie.RelationalSurgery

namespace Theorie.Reseaux.PermutationOrbits

universe u v

theorem permCongr_apply_image {A : Type u} {B : Type v}
    (e : A ≃ B) (s : Equiv.Perm A) (a : A) :
    (e.permCongr s) (e a) = e (s a) := by
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.RelationalSurgery
section RestrictedFunctions
variable {A B : Type*}
def restrictToPreimage (f : A → B) (S : Set B) : ↥(f ⁻¹'
 S) → ↥S := fun x => ⟨f x.val, x.property⟩
theorem restrictToPreimage_injective (f : A → B) (S : Set B) (hf : Function.Injective f) : Function.Injective (restrictToPreimage f S) := by
  intro a b h
  apply Subtype.ext
  apply hf
  exact congrArg Subtype.val h
theorem restrictToPreimage_surjective (f : A → B) (S : Set B) (hS : S ⊆ Set.range f) : Function.Surjective (restrictToPreimage f S) := by
  intro b
  obtain ⟨a, ha⟩ := hS b.property
  have hs : f a ∈ S := ha.symm ▸ b.property
  exact ⟨⟨a, hs⟩, Subtype.ext ha⟩
noncomputable def restrictToPreimageEquiv (f : A → B) (S : Set B) (hf : Function.Injective f) (hS : S ⊆ Set.range f) : ↥(f ⁻¹'
 S) ≃ ↥S :=
  Equiv.ofBijective (restrictToPreimage f S) ⟨restrictToPreimage_injective f S hf, restrictToPreimage_surjective f S hS⟩
end RestrictedFunctions
end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
theorem image_fiber_eq_of_commuting {A B C D : Type*}
    (i : A → B) (j : C → D) (f : A → C) (g : B → D)
    (hj : Function.Injective j) (hc : ∀ a, g (i a) = j (f a)) (c : C) :
    Set.image i {a | f a = c} = {b | g b = j c ∧ b ∈ Set.range i} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(hc a).trans (congrArg j ha), ⟨a, rfl⟩⟩
  · rintro ⟨hb, a, rfl⟩
    exact ⟨a, hj ((hc a).symm.trans hb), rfl⟩
end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
theorem image_fibers_disjoint {A B C : Type*} (i : A → B) (f : A → C)
    (hi : Function.Injective i) {v w : C} (h : v ≠ w) :
    Disjoint (i '' {a | f a = v}) (i '' {a | f a = w}) := by
  apply Set.disjoint_image_of_injective hi
  exact Set.disjoint_left.mpr (fun _ hv hw => h (hv.symm.trans hw))

theorem image_fiber_labels_eq_of_mem {A B C : Type*} (i : A → B) (f : A → C)
    (hi : Function.Injective i) {v w : C} {x : B}
    (hv : x ∈ i '' {a | f a = v}) (hw : x ∈ i '' {a | f a = w}) : v = w := by
  by_contra h
  exact (Set.disjoint_left.mp (image_fibers_disjoint i f hi h)) hv hw

def transportedFunctionGraph {A B : Type*} (i : A → B) (f : A → A) : Set (B × B) :=
  Set.range (fun a => (i a, i (f a)))

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
theorem image_fiber_eq_mapped_list {A B C : Type*}
    (i : A → B) (f : A → C) (c : C) (L : List A)
    (h : ∀ a, f a = c ↔ a ∈ L) :
    Set.image i {a | f a = c} = {b | b ∈ L.map i} := by
  ext b
  change (∃ a, f a = c ∧ i a = b) ↔ b ∈ L.map i
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨a, (h a).mp ha, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a, (h a).mpr ha, he⟩

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
theorem disjoint_of_injective_fiber_labels {A I C : Type*}
    (f : A → C) (g : I → C) (S : I → Set A)
    (hg : Function.Injective g)
    (hS : ∀ i, S i ⊆ {a | f a = g i})
    {i j : I} (h : i ≠ j) : Disjoint (S i) (S j) := by
  apply Set.disjoint_left.mpr
  intro a hi hj
  exact h (hg ((hS i hi).symm.trans (hS j hj)))

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery

noncomputable def collapseLabel {A : Type*} (Q : A → Prop) : A → Option {a : A // ¬ Q a} := by
  classical
  exact fun a => if h : Q a then none else some ⟨a, h⟩

theorem collapseLabel_surjective {A : Type*} (Q : A → Prop) (hQ : ∃ a, Q a) :
    Function.Surjective (collapseLabel Q) := by
  classical
  intro v
  cases v with
  | none =>
    obtain ⟨a, ha⟩ := hQ
    exact ⟨a, by simp [collapseLabel, ha]⟩
  | some a =>
    exact ⟨a.val, by simp [collapseLabel, a.property]⟩

theorem collapseLabel_eq_iff {A : Type*} (Q : A → Prop) (a b : A) :
    collapseLabel Q a = collapseLabel Q b ↔ a = b ∨ (Q a ∧ Q b) := by
  classical
  by_cases ha : Q a <;> by_cases hb : Q b
  · simp [collapseLabel, ha, hb]
  · have hne : a ≠ b := fun h => hb (h ▸ ha)
    simp [collapseLabel, ha, hb, hne]
  · have hne : a ≠ b := fun h => ha (h.symm ▸ hb)
    simp [collapseLabel, ha, hb, hne]
  · simp [collapseLabel, ha, hb, Subtype.ext_iff]

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery

theorem range_reindex {I J A : Type*} {f : I → A} {g : J → A} {r : I → J}
    (hr : Function.Surjective r) (h : ∀ i, f i = g (r i)) : Set.range f = Set.range g := by
  have he : f = g ∘ r := funext h
  rw [he, Set.range_comp, Set.range_eq_univ.mpr hr, Set.image_univ]

end Theorie.RelationalSurgery

namespace Theorie.Reseaux.PermutationOrbits

theorem stableDomain_pow_iff {A : Type*} (s : Equiv.Perm A) (Q : A → Prop)
    (hs : ∀ a, Q (s a) ↔ Q a) (a : A) (n : ℕ) :
    Q ((s ^ n) a) ↔ Q a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hs, ih]

theorem stableDomain_pow_mem {A : Type*} (s : Equiv.Perm A) (Q : A → Prop)
    (hs : ∀ a, Q a → Q (s a)) (a : A) (ha : Q a) (n : ℕ) :
    Q ((s ^ n) a) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hs _ ih

theorem stableDomain_pow_transport {A B : Type*} (s : Equiv.Perm A) (t : Equiv.Perm B)
    (f : A → B) (Q : A → Prop) (hs : ∀ a, Q a → Q (s a))
    (hf : ∀ a, Q a → f (s a) = t (f a)) (a : A) (ha : Q a) (n : ℕ) :
    f ((s ^ n) a) = (t ^ n) (f a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rw [hf _ (stableDomain_pow_mem s Q hs a ha n), ih]

end Theorie.Reseaux.PermutationOrbits

namespace Theorie.RelationalSurgery

def indexedComplementSumMap {I A : Type*} (S : Set A) (f : I → A)
    (hf : ∀ i, f i ∈ S) : I ⊕ {a : A // a ∈ S ∧ ∀ i, a ≠ f i} → S
  | Sum.inl i => ⟨f i, hf i⟩
  | Sum.inr a => ⟨a.val, a.property.1⟩

theorem indexedComplementSumMap_injective {I A : Type*} (S : Set A) (f : I → A)
    (hf : ∀ i, f i ∈ S) (hi : Function.Injective f) :
    Function.Injective (indexedComplementSumMap S f hf) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (hi (congrArg Subtype.val h))
    | inr v => exact False.elim (v.property.2 i (congrArg Subtype.val h).symm)
  | inr v =>
    cases b with
    | inl i => exact False.elim (v.property.2 i (congrArg Subtype.val h))
    | inr w => exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : S => x.val) h))

theorem indexedComplementSumMap_surjective {I A : Type*} (S : Set A) (f : I → A)
    (hf : ∀ i, f i ∈ S) : Function.Surjective (indexedComplementSumMap S f hf) := by
  classical
  rintro ⟨v, hv⟩
  by_cases h : ∃ i, v = f i
  · obtain ⟨i, hi⟩ := h
    exact ⟨Sum.inl i, Subtype.ext hi.symm⟩
  · exact ⟨Sum.inr ⟨v, hv, fun i hi => h ⟨i, hi⟩⟩, rfl⟩

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery

theorem disjointNonemptyFamily_injective {I A : Type*} (S : I → Set A)
    (hn : ∀ i, (S i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    Function.Injective S := by
  intro i j h
  by_contra hne
  obtain ⟨a, ha⟩ := hn i
  exact Set.disjoint_left.mp (hd i j hne) ha (h ▸ ha)

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery

def imageFactorization {A B : Type*} (f : A → B) (S : Set A) : S → ↥(Set.image f S) := fun a => ⟨f a.val, a.val, a.property, rfl⟩

theorem imageFactorization_bijective {A B : Type*} (f : A → B) (S : Set A)
    (hf : Function.Injective f) : Function.Bijective (imageFactorization f S) := by
  constructor
  · intro a b h
    exact Subtype.ext (hf (congrArg (fun x : ↥(Set.image f S) => x.val) h))
  · rintro ⟨b, a, ha, hab⟩
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery

def eraseUnivEquiv {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    {x : A // x ≠ a} ≃ ↥(Finset.univ.erase a : Finset A) where
  toFun x := ⟨x.val, by simp [x.property]⟩
  invFun x := ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
noncomputable def collapseRangeLabel {D A : Type*} (f : D → A) (Q : A → Prop) : D → Option {a : A // a ∈ Set.range f ∧ Q a} := by
  classical
  exact fun d => if h : Q (f d) then some ⟨f d, ⟨⟨d, rfl⟩, h⟩⟩ else none
theorem collapseRangeLabel_surjective {D A : Type*} (f : D → A) (Q : A → Prop) (hQ : ∃ d, ¬ Q (f d)) : Function.Surjective (collapseRangeLabel f Q) := by
  classical
  intro v
  cases v with
  | none =>
    obtain ⟨d, hd⟩ := hQ
    exact ⟨d, by simp [collapseRangeLabel, hd]⟩
  | some v =>
    obtain ⟨d, hd⟩ := v.property.1
    have h : Q (f d) := hd.symm ▸ v.property.2
    refine ⟨d, ?_⟩
    simp only [collapseRangeLabel, dite_eq_left h]
    exact congrArg some (Subtype.ext hd)
theorem collapseRangeLabel_eq_iff {D A : Type*} (f : D → A) (Q : A → Prop) (d e : D) : collapseRangeLabel f Q d = collapseRangeLabel f Q e ↔ f d = f e ∨ (¬ Q (f d) ∧ ¬ Q (f e)) := by
  classical
  by_cases hd : Q (f d) <;> by_cases he : Q (f e)
  · simp [collapseRangeLabel, hd, he, Subtype.ext_iff]
  · have hn : f d ≠ f e := fun h => he (h ▸ hd)
    simp [collapseRangeLabel, hd, he, hn]
  · have hn : f d ≠ f e := fun h => hd (h.symm ▸ he)
    simp [collapseRangeLabel, hd, he, hn]
  · simp [collapseRangeLabel, hd, he]
end Theorie.RelationalSurgery
