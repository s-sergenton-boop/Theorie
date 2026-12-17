import Graphes.IncidenceDuality
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Darts of an indexed network and permutation orbits
The two darts of an edge remain distinct even for a loop. The quotient
uses SameCycle, including singleton cycles of fixed points. -/
namespace Theorie.Reseaux

abbrev Dart (E : Type*) := E × Bool

namespace Dart
variable {E : Type*}

def reverse : Equiv.Perm (Dart E) where
  toFun := fun d => (d.1, !d.2)
  invFun := fun d => (d.1, !d.2)
  left_inv := by rintro ⟨e,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨e,b⟩; cases b <;> rfl

@[simp] theorem reverse_false (e : E) : reverse (e,false) = (e,true) := rfl
@[simp] theorem reverse_true (e : E) : reverse (e,true) = (e,false) := rfl
@[simp] theorem reverse_reverse (d : Dart E) : reverse (reverse d) = d := reverse.left_inv d
@[simp] theorem reverse_fst (d : Dart E) : (reverse d).1 = d.1 := rfl

theorem reverse_ne (d : Dart E) : reverse d ≠ d := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [reverse]

theorem reverse_symm : (reverse : Equiv.Perm (Dart E)).symm = reverse := by
  apply Equiv.ext
  intro d
  rfl

end Dart

namespace Network
variable {V E : Type*} (G : Network V E)

def dartOrigin (d : Dart E) : V := if d.2 then G.head d.1 else G.tail d.1

def dartTarget (d : Dart E) : V := G.dartOrigin (Dart.reverse d)

@[simp] theorem dartOrigin_false (e : E) : G.dartOrigin (e,false) = G.tail e := rfl
@[simp] theorem dartOrigin_true (e : E) : G.dartOrigin (e,true) = G.head e := rfl
@[simp] theorem dartTarget_false (e : E) : G.dartTarget (e,false) = G.head e := rfl
@[simp] theorem dartTarget_true (e : E) : G.dartTarget (e,true) = G.tail e := rfl
@[simp] theorem dartOrigin_reverse (d : Dart E) : G.dartOrigin (Dart.reverse d) = G.dartTarget d := rfl
@[simp] theorem dartTarget_reverse (d : Dart E) : G.dartTarget (Dart.reverse d) = G.dartOrigin d := by
  simp [dartTarget]

theorem dartOrigin_surjective_iff : Function.Surjective G.dartOrigin ↔
    ∀ v, ∃ e, G.tail e = v ∨ G.head e = v := by
  constructor
  · intro h v
    obtain ⟨⟨e,b⟩,he⟩ := h v
    cases b
    · exact ⟨e,Or.inl he⟩
    · exact ⟨e,Or.inr he⟩
  · intro h v
    obtain ⟨e,he | he⟩ := h v
    · exact ⟨(e,false),he⟩
    · exact ⟨(e,true),he⟩

theorem dartOrigin_adj (d : Dart E) : G.Adj (G.dartOrigin d) (G.dartTarget d) := by
  rcases d with ⟨e,b⟩
  cases b
  · exact Or.inl ⟨e,rfl,rfl⟩
  · exact Or.inr ⟨e,rfl,rfl⟩

end Network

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

#print axioms Theorie.Reseaux.Dart
#print axioms Theorie.Reseaux.Dart.reverse
#print axioms Theorie.Reseaux.Dart.reverse_false
#print axioms Theorie.Reseaux.Dart.reverse_true
#print axioms Theorie.Reseaux.Dart.reverse_reverse
#print axioms Theorie.Reseaux.Dart.reverse_fst
#print axioms Theorie.Reseaux.Dart.reverse_ne
#print axioms Theorie.Reseaux.Dart.reverse_symm
#print axioms Theorie.Reseaux.Network.dartOrigin
#print axioms Theorie.Reseaux.Network.dartTarget
#print axioms Theorie.Reseaux.Network.dartOrigin_false
#print axioms Theorie.Reseaux.Network.dartOrigin_true
#print axioms Theorie.Reseaux.Network.dartTarget_false
#print axioms Theorie.Reseaux.Network.dartTarget_true
#print axioms Theorie.Reseaux.Network.dartOrigin_reverse
#print axioms Theorie.Reseaux.Network.dartTarget_reverse
#print axioms Theorie.Reseaux.Network.dartOrigin_surjective_iff
#print axioms Theorie.Reseaux.Network.dartOrigin_adj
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
