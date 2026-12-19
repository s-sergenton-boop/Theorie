import Fondations.RootPairSigns
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Canonical grounded minor coordinates -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {E R : Type*}
/-- The complement of two distinct vertices in Fin (n + 2) has cardinality n. -/
theorem groundedRootPair_complement_card {n : ℕ}
    (g : Fin (n + 2)) (a : Fin (n + 1)) :
    ({g, g.succAbove a} : Finset (Fin (n + 2)))ᶜ.card = n := by
  rw [rootComplement_card_fin,
    rootPair_card g (g.succAbove a) (Fin.succAbove_ne g a)]
  omega

/-- Successive deletion of two indices avoids both deleted vertices. -/
theorem succAbove_comp_mem_rootPair_complement {n : ℕ}
    (g : Fin (n + 2)) (a : Fin (n + 1)) (t : Fin n) :
    g.succAbove (a.succAbove t) ∈
      ({g, g.succAbove a} : Finset (Fin (n + 2)))ᶜ := by
  have hg := Fin.succAbove_ne g (a.succAbove t)
  have ha : g.succAbove (a.succAbove t) ≠ g.succAbove a := by
    intro he
    exact Fin.succAbove_ne a t ((Fin.strictMono_succAbove g).injective he)
  simp [hg, ha]

/-- Successive deletion preserves the induced vertex order. -/
theorem strictMono_succAbove_comp {n : ℕ}
    (g : Fin (n + 2)) (a : Fin (n + 1)) :
    StrictMono (fun t : Fin n => g.succAbove (a.succAbove t)) :=
  (Fin.strictMono_succAbove g).comp (Fin.strictMono_succAbove a)

#print axioms groundedRootPair_complement_card
#print axioms succAbove_comp_mem_rootPair_complement
#print axioms strictMono_succAbove_comp


/-- The ordered complement of a root pair is the composition of two index deletions. -/
theorem rootPair_complement_orderEmb {n : ℕ}
    (g : Fin (n + 2)) (a : Fin (n + 1)) (t : Fin n) :
    ({g, g.succAbove a} : Finset (Fin (n + 2)))ᶜ.orderEmbOfFin
      (groundedRootPair_complement_card g a) t =
      g.succAbove (a.succAbove t) := by
  have he := Finset.orderEmbOfFin_unique
    (groundedRootPair_complement_card g a)
    (f := fun t : Fin n => g.succAbove (a.succAbove t))
    (succAbove_comp_mem_rootPair_complement g a)
    (strictMono_succAbove_comp g a)
  exact (congrFun he t).symm

/-- E1. Successive row and column deletions equal the corresponding ordered double deletion. -/
theorem submatrix_grounded_eq_orderedDeletedMinor_pair
    {K : Type*} {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (g : Fin (n + 2)) (a b : Fin (n + 1)) :
    ((M.submatrix g.succAbove g.succAbove).submatrix a.succAbove b.succAbove) =
      orderedDeletedMinor M {g, g.succAbove a} {g, g.succAbove b}
        (groundedRootPair_complement_card g a)
        (groundedRootPair_complement_card g b) := by
  ext i j
  rw [orderedDeletedMinor_apply, rootPair_complement_orderEmb g a i,
    rootPair_complement_orderEmb g b j]
  rfl

#print axioms rootPair_complement_orderEmb
#print axioms submatrix_grounded_eq_orderedDeletedMinor_pair


/-- The canonical grounded matrix equals the ordered principal deleted minor. -/
theorem submatrix_grounded_eq_orderedDeletedMinor_singleton
    {K : Type*} {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (g : Fin (n + 1)) (h : ({g} : Finset (Fin (n + 1)))ᶜ.card = n) :
    M.submatrix g.succAbove g.succAbove =
      orderedDeletedMinor M {g} {g} h h := by
  ext a b
  rw [orderedDeletedMinor_apply, Finset.orderEmbOfFin_compl_singleton_apply, Finset.orderEmbOfFin_compl_singleton_apply]
  rfl

#print axioms submatrix_grounded_eq_orderedDeletedMinor_singleton
end Theorie.Reseaux
