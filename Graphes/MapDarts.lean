import Fondations.PermutationOrbits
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
