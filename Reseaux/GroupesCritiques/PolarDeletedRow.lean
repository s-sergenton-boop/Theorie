import Reseaux.GroupesCritiques.CriticalPolarQuotient
import Reseaux.GroupesCritiques.DeletedRowCokernel

/-! # The polar quotient has a rectangular Laplacian presentation -/

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V]
theorem groundedSource_eq_single (a b : V) (h : a ≠ b) :
    groundedSource a b =
      Pi.single (⟨a,by simpa using h⟩ : {v : V // v ∉ ({b} : Finset V)}) 1 := by
  funext v
  let p : {v : V // v ∉ ({b} : Finset V)} := ⟨a,by simpa using h⟩
  change groundedSource a b v = (Pi.single p (1 : ℤ) : {v : V // v ∉ ({b} : Finset V)} → ℤ) v
  by_cases hv : v = p
  · subst v
    simp [groundedSource,p]
  · have hval : v.val ≠ a := fun he => hv (Subtype.ext he)
    simp [groundedSource,hv,hval]

variable [Fintype V] [Fintype E]

/-- Deleting the source row from the grounded Laplacian presents the quotient.
Both poles are removed from the rows, but only the ground from the columns. -/
noncomputable def Network.polarQuotientDeletedRowEquiv (G : Network V E)
    (a b : V) (h : a ≠ b) :
    G.PolarQuotient a b ≃ₗ[ℤ]
      IntegerDeletedRowCokernel (G.reducedLaplacian {b} ℤ) ⟨a,by simpa using h⟩ := by
  change IntegerPolarQuotient (G.reducedLaplacian {b} ℤ) (groundedSource a b) ≃ₗ[ℤ] _
  rw [groundedSource_eq_single a b h]
  exact integerPolarQuotientDeletedRowEquiv _ _

#print axioms groundedSource_eq_single
#print axioms Network.polarQuotientDeletedRowEquiv

end Theorie.Reseaux
