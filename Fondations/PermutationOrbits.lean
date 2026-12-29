import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Orbites de permutations et transformations des étiquetages

## Orbites et étiquetages

Dans `Theorie.Reseaux.PermutationOrbits`, `Classes` est le quotient par
`Equiv.Perm.SameCycle`. Les points fixes comptent comme orbites singletons.
La relation d’orbite utilise les puissances entières. La finitude intervient
notamment dans les dénombrements et les arguments de franchissement.

`Labels` caractérise les applications surjectives dont les fibres sont les
orbites. `labelEquiv` identifie alors le quotient aux étiquettes choisies.
`transportClasses` traite les changements de coordonnées et `fiberOrbitEquiv`
les restrictions à une fibre stable.

## Sommes et transformations

`sumPermOrbitEquiv` décompose les orbites d’une somme disjointe sans
hypothèse de finitude. `card_classes_sumPerm` en donne la version numérique
pour les domaines finis.

Dans `Theorie.RelationalSurgery`, les résultats généraux sur les quotients,
les fibres et les étiquettes sont indépendants du choix d’une permutation.
`labelTransport` compare des partitions identiques. `lostLabelTransport`
permet de comparer seulement les classes perdues lors d’une restriction.
`collapseLabel` et `collapseRangeLabel` décrivent deux conventions de contraction.

Ce module fournit les constructions utilisées par les développements sur
l’ordre cyclique, le premier retour, la chirurgie des permutations et les
opérations sur les cartes combinatoires.
-/

namespace Theorie.RelationalSurgery

universe u v w z

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}

/-- Caractérise les fibres de la somme de deux applications. Les deux composantes restent disjointes. -/
theorem sumMap_eq_iff (f : A → C) (g : B → D) (x y : A ⊕ B) :
    Sum.map f g x = Sum.map f g y ↔
      match x, y with
      | Sum.inl a, Sum.inl b => f a = f b
      | Sum.inr a, Sum.inr b => g a = g b
      | _, _ => False := by
  cases x <;> cases y <;> simp

/-- Application induite sur un quotient par un étiquetage constant sur chaque classe. -/
def quotientLabel (s : Setoid A) (f : A → C)
    (h : ∀ a b, s.r a b → f a = f b) : Quotient s → C :=
  Quotient.lift f h

/-- Un étiquetage surjectif dont les fibres sont exactement les classes du sétoïde identifie le quotient à son ensemble de valeurs. -/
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

namespace Theorie.Reseaux

namespace PermutationOrbits
variable {A B : Type*} (s : Equiv.Perm A)

/-- Espace des orbites de la permutation, défini par la relation SameCycle. Chaque point fixe donne une orbite singleton. -/
def Classes := Quotient (Equiv.Perm.SameCycle.setoid s)

/-- Projection canonique associant à un élément son orbite. -/
def classOf (a : A) : Classes s := Quotient.mk _ a

/-- Deux éléments représentent la même classe exactement lorsque l’un est un itéré entier de l’autre. -/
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

/-- Le nombre d’orbites ne dépasse pas le nombre d’éléments du domaine fini. -/
theorem card_classes_le [Finite A] : Nat.card (Classes s) ≤ Nat.card A :=
  Nat.card_le_card_of_surjective (classOf s) (classOf_surjective s)

/-- Étiquetage surjectif dont les fibres sont exactement les orbites. La surjectivité exclut les étiquettes inutilisées. -/
def Labels (f : A → B) : Prop := Function.Surjective f ∧
  ∀ a b, f a = f b ↔ s.SameCycle a b

theorem labels_classOf : Labels s (classOf s) :=
  ⟨classOf_surjective s,classOf_eq_iff s⟩

/-- Un étiquetage des orbites est invariant par la permutation. -/
theorem Labels.invariant {f : A → B} (h : Labels s f) (a : A) : f (s a) = f a :=
  (h.2 _ _).mpr ((Equiv.Perm.SameCycle.refl s a).apply_left)

/-- Équivalence canonique entre les orbites et les étiquettes. Sur un représentant, elle calcule directement son étiquette. -/
noncomputable def labelEquiv (f : A → B) (h : Labels s f) : Classes s ≃ B := by
  exact Equiv.ofBijective _
    (Theorie.RelationalSurgery.quotientLabel_bijective
      (Equiv.Perm.SameCycle.setoid s) f
      (fun a b hab => (h.2 a b).mpr hab) h.2 h.1)

@[simp] theorem labelEquiv_classOf (f : A → B) (h : Labels s f) (a : A) :
    labelEquiv s f h (classOf s a) = f a := rfl

/-- Permet de dénombrer les orbites à partir de tout étiquetage exact. -/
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

/-- Le transport d’une permutation par une équivalence préserve et reflète la relation d’orbite. -/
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

/-- Équivalence des espaces d’orbites induite par un changement de coordonnées du domaine. -/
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

/-- Étiquette d’une orbite obtenue en faisant descendre une fonction constante sur les orbites. -/
def orbitFiberLabel (s : Equiv.Perm A) (f : A → C)
    (h : ∀ a b, s.SameCycle a b → f a = f b) :
    PermutationOrbits.Classes s → C :=
  Quotient.lift f h

@[simp] theorem orbitFiberLabel_classOf (s : Equiv.Perm A) (f : A → C)
    (h : ∀ a b, s.SameCycle a b → f a = f b) (a : A) :
    orbitFiberLabel s f h (PermutationOrbits.classOf s a) = f a := rfl

/-- Identifie les orbites de la permutation restreinte à une fibre avec les classes globales portant l’étiquette correspondante. -/
noncomputable def fiberOrbitEquiv (s : Equiv.Perm A) (f : A → C)
    (h : ∀ a b, s.SameCycle a b → f a = f b)
    (c : C) :
    PermutationOrbits.Classes (s.subtypePerm (p := fun a => f a = c)
      (fun a => by rw [h (s a) a ((Equiv.Perm.SameCycle.refl s a).apply_left)])) ≃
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

/-- Deux étiquetages surjectifs définissant la même partition induisent une équivalence entre leurs ensembles d’étiquettes. -/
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

/-- Le transport envoie les deux étiquettes d’un même représentant l’une sur l’autre. -/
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

/-- Dans une orbite finie rencontrant un prédicat et son complément, repère une transition quittant le prédicat. -/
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

/-- Une orbite finie mixte présente des franchissements de la frontière du prédicat dans les deux sens. -/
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

section RetainedLabels

/-- Étiquettes possédant au moins un représentant dans le sous-ensemble retenu. Elles complètent les étiquettes perdues définies par LostLabel. -/
def RetainedLabel {Q : Type*} (f : A → Q) (P : A → Prop) :=
  {q : Q // ∃ a : A, P a ∧ f a = q}

/-- Étiquetage induit sur les éléments retenus, à valeurs dans les seules étiquettes effectivement représentées. -/
def retainedLabel {Q : Type*} (f : A → Q) (P : A → Prop)
    (a : Subtype P) : RetainedLabel f P :=
  ⟨f a.val, ⟨a.val, a.property, rfl⟩⟩

/-- Si chaque étiquette possède un représentant retenu, le passage aux étiquettes conservées préserve tout le codomaine. -/
noncomputable def retainedLabelEquivOfAll {Q : Type*} (f : A → Q)
    (P : A → Prop) (h : ∀ q : Q, ∃ a : A, P a ∧ f a = q) :
    RetainedLabel f P ≃ Q :=
  Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun q => ⟨⟨q, h q⟩, rfl⟩⟩

end RetainedLabels

/-- Étiquettes dont aucun représentant ne satisfait le prédicat de conservation. Une étiquette sans représentant est également perdue. -/
def LostLabel (f : A → Q) (P : A → Prop) :=
  {q : Q // ∀ a : A, f a = q → ¬ P a}

/-- Tous les éléments reliés au point considéré sont exclus par le prédicat de conservation. -/
def EntirelyExcluded (r : A → A → Prop) (P : A → Prop) (a : A) : Prop :=
  ∀ b : A, r a b → ¬ P b

/-- Reconnaît la perte d’une étiquette à partir de l’exclusion de toute la classe de son représentant. -/
theorem lostLabel_classOf_iff (f : A → Q) (P : A → Prop)
    (r : A → A → Prop) (h : ∀ a b, f a = f b ↔ r a b) (a : A) :
    (∀ b : A, f b = f a → ¬ P b) ↔ EntirelyExcluded r P a := by
  constructor
  · intro he b hb
    exact he b ((h a b).mpr hb).symm
  · intro he b hb
    exact he b ((h a b).mp hb.symm)

/-- Choix d’un représentant d’une étiquette perdue, sous hypothèse de surjectivité de l’étiquetage. -/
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

/-- Décompose les étiquettes en une somme disjointe des étiquettes conservées et perdues. -/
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

/-- Bilan de cardinalité de la partition entre étiquettes conservées et perdues. -/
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

/-- Compare les itérés de deux permutations sur une orbite entièrement exclue du domaine de modification. -/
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

/-- Transporte une étiquette perdue lorsque les deux étiquetages ont les mêmes fibres sur les classes entièrement exclues. -/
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

/-- Équivalence des étiquettes perdues obtenue par correspondance locale des fibres. Les partitions peuvent différer sur les classes conservées. -/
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

variable {A : Type u} {B : Type v}
variable (s : Equiv.Perm A) (t : Equiv.Perm B)

/-- Les puissances entières de la somme disjointe agissent composante par composante, y compris pour les exposants négatifs. -/
theorem sumPerm_zpow_inl (a : A) (n : ℤ) :
    (Equiv.Perm.sumCongr s t ^ n) (Sum.inl a) = Sum.inl ((s ^ n) a) := by
  have hz := map_zpow (Equiv.Perm.sumCongrHom A B) (s, t) n
  change ((Equiv.Perm.sumCongrHom A B) (s, t) ^ n) (Sum.inl a) = _
  rw [← hz]
  rfl

theorem sumPerm_zpow_inr (b : B) (n : ℤ) :
    (Equiv.Perm.sumCongr s t ^ n) (Sum.inr b) = Sum.inr ((t ^ n) b) := by
  have hz := map_zpow (Equiv.Perm.sumCongrHom A B) (s, t) n
  change ((Equiv.Perm.sumCongrHom A B) (s, t) ^ n) (Sum.inr b) = _
  rw [← hz]
  rfl

/-- La somme disjointe préserve et reflète les orbites de sa composante gauche, sans hypothèse de finitude. -/
theorem sumPerm_sameCycle_inl (a b : A) :
    (Equiv.Perm.sumCongr s t).SameCycle (Sum.inl a) (Sum.inl b) ↔ s.SameCycle a b := by
  constructor
  · rintro ⟨n, hn⟩
    rw [sumPerm_zpow_inl] at hn
    exact ⟨n, Sum.inl.inj hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [sumPerm_zpow_inl, hn]⟩

theorem sumPerm_sameCycle_inr (a b : B) :
    (Equiv.Perm.sumCongr s t).SameCycle (Sum.inr a) (Sum.inr b) ↔ t.SameCycle a b := by
  constructor
  · rintro ⟨n, hn⟩
    rw [sumPerm_zpow_inr] at hn
    exact ⟨n, Sum.inr.inj hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [sumPerm_zpow_inr, hn]⟩

/-- Aucune orbite de la somme disjointe ne rencontre simultanément les deux composantes. -/
theorem sumPerm_not_sameCycle (a : A) (b : B) :
    ¬ (Equiv.Perm.sumCongr s t).SameCycle (Sum.inl a) (Sum.inr b) := by
  rintro ⟨n, hn⟩
  rw [sumPerm_zpow_inl] at hn
  cases hn

/-- Étiquetage canonique des orbites de la somme disjointe par la somme des deux espaces d’orbites. -/
def sumPermOrbitLabel : A ⊕ B → PermutationOrbits.Classes s ⊕ PermutationOrbits.Classes t :=
  Sum.map (classOf s) (classOf t)

/-- Les étiquettes des deux composantes distinguent exactement les orbites de la permutation somme. -/
theorem sumPermOrbitLabel_labels :
    PermutationOrbits.Labels (Equiv.Perm.sumCongr s t) (sumPermOrbitLabel s t) := by
  refine ⟨(classOf_surjective s).sumMap (classOf_surjective t), ?_⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simp only [sumPermOrbitLabel, Sum.map_inl, Sum.inl.injEq, PermutationOrbits.classOf_eq_iff, sumPerm_sameCycle_inl]
    | inr b =>
      simp [sumPermOrbitLabel, sumPerm_not_sameCycle]
  | inr a =>
    cases b with
    | inl b =>
      constructor
      · intro h; cases h
      · intro h; exact False.elim (sumPerm_not_sameCycle s t b a h.symm)
    | inr b =>
      simp only [sumPermOrbitLabel, Sum.map_inr, Sum.inr.injEq, PermutationOrbits.classOf_eq_iff, sumPerm_sameCycle_inr]

/-- L’espace des orbites d’une somme disjointe est équivalent à la somme disjointe des espaces d’orbites, même sur des types infinis. -/
noncomputable def sumPermOrbitEquiv :
    PermutationOrbits.Classes (Equiv.Perm.sumCongr s t) ≃
      PermutationOrbits.Classes s ⊕ PermutationOrbits.Classes t :=
  PermutationOrbits.labelEquiv _ _ (sumPermOrbitLabel_labels s t)

end SumPermutationOrbits
section ExtensionOrbitCounts

variable {A : Type u} {B : Type v} [Finite A] [Finite B]

/-- Additivité du nombre d’orbites pour la somme disjointe de deux permutations de domaines finis. -/
theorem card_classes_sumPerm (s : Equiv.Perm A) (t : Equiv.Perm B) :
    Nat.card (Classes (Equiv.Perm.sumCongr s t)) = Nat.card (Classes s) + Nat.card (Classes t) := by
  let : Finite (PermutationOrbits.Classes s) := PermutationOrbits.finite_classes s
  let : Finite (PermutationOrbits.Classes t) := PermutationOrbits.finite_classes t
  rw [Nat.card_congr (sumPermOrbitEquiv s t), Nat.card_sum]

end ExtensionOrbitCounts

end Theorie.Reseaux.PermutationOrbits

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
/-- La restriction à la préimage de S est surjective sur S dès que chaque élément de S possède un antécédent. La surjectivité globale est inutile. -/
theorem restrictToPreimage_surjective (f : A → B) (S : Set B) (hS : S ⊆ Set.range f) : Function.Surjective (S.restrictPreimage f) := by
  intro b
  obtain ⟨a, ha⟩ := hS b.property
  have hs : f a ∈ S := ha.symm ▸ b.property
  exact ⟨⟨a, hs⟩, Subtype.ext ha⟩
/-- Une application injective induit une équivalence entre tout sous-ensemble de son image et sa préimage. -/
noncomputable def restrictToPreimageEquiv (f : A → B) (S : Set B) (hf : Function.Injective f) (hS : S ⊆ Set.range f) : ↥(f ⁻¹'
 S) ≃ ↥S :=
  Equiv.ofBijective (S.restrictPreimage f) ⟨Set.restrictPreimage_injective S hf, restrictToPreimage_surjective f S hS⟩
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

/-- Graphe d’une application après transport simultané des arguments et des valeurs par une même application. -/
def transportedFunctionGraph {A B : Type*} (i : A → B) (f : A → A) : Set (B × B) :=
  Set.range (fun a => (i a, i (f a)))

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
/-- Calcule l’image d’une fibre donnée par une liste de représentants au moyen de la liste de leurs images. -/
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

/-- Contracte tous les éléments satisfaisant Q en une valeur commune none et conserve individuellement les autres. -/
noncomputable def collapseLabel {A : Type*} (Q : A → Prop) : A → Option {a : A // ¬ Q a} := by
  classical
  exact fun a => if h : Q a then none else some ⟨a, h⟩

/-- La valeur contractée possède un antécédent dès que la partie à contracter est non vide. -/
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

/-- Deux éléments ont la même image après contraction exactement lorsqu’ils coïncident ou sont tous deux contractés. -/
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

/-- Un réindexage surjectif compatible préserve l’ensemble des valeurs prises. -/
theorem range_reindex {I J A : Type*} {f : I → A} {g : J → A} {r : I → J}
    (hr : Function.Surjective r) (h : ∀ i, f i = g (r i)) : Set.range f = Set.range g := by
  have he : f = g ∘ r := funext h
  rw [he, Set.range_comp, Set.range_eq_univ.mpr hr, Set.image_univ]

end Theorie.RelationalSurgery

namespace Theorie.Reseaux.PermutationOrbits

/-- La stabilité du domaine permet de comparer l’appartenance avant et après itération. -/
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

/-- Transporte les itérés entre deux permutations lorsque la compatibilité est assurée sur le domaine stable considéré. -/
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

/-- Réunit une famille indexée et les éléments du complément dans une même application définie sur une somme disjointe. -/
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

/-- Une famille de parties non vides deux à deux disjointes détermine injectivement ses indices. -/
theorem disjointNonemptyFamily_injective {I A : Type*} (S : I → Set A)
    (hn : ∀ i, (S i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    Function.Injective S := by
  intro i j h
  by_contra hne
  obtain ⟨a, ha⟩ := hn i
  exact Set.disjoint_left.mp (hd i j hne) ha (h ▸ ha)

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery

/-- Factorisation canonique de la restriction de f à S par son image effective. -/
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

/-- Identifie les éléments de l’univers fini privé d’un point avec le sous-type des éléments distincts de ce point. -/
def eraseUnivEquiv {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    {x : A // x ≠ a} ≃ ↥(Finset.univ.erase a : Finset A) where
  toFun x := ⟨x.val, by simp [x.property]⟩
  invFun x := ⟨x.val, (Finset.mem_erase.mp x.property).1⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

end Theorie.RelationalSurgery

namespace Theorie.RelationalSurgery
/-- Conserve les valeurs effectivement atteintes satisfaisant Q et contracte toutes les autres en none. La convention de Q est inverse de celle de collapseLabel. -/
noncomputable def collapseRangeLabel {D A : Type*} (f : D → A) (Q : A → Prop) : D → Option {a : A // a ∈ Set.range f ∧ Q a} := by
  classical
  exact fun d => if h : Q (f d) then some ⟨f d, ⟨⟨d, rfl⟩, h⟩⟩ else none
/-- La présence d’une valeur atteinte ne satisfaisant pas Q assure la surjectivité sur les étiquettes après contraction. -/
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
/-- Caractérise les fibres après contraction par égalité des valeurs initiales ou exclusion commune. -/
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
