import Reseaux.GroupesCritiques.CurrentReductionCritical

/-! # Uniqueness of a primitive normalization of full-current magnitudes. -/

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- Any primitive normalization of the full-current magnitudes has
exactly their intrinsic content as its scaling factor. -/
theorem Network.currentReduction_eq_of_primitive_normalization (G : Network V E)
    (a b : V) (m : ℕ) (f : E → ℕ)
    (hf : ∀ e, (G.fullCurrent a b e).natAbs = m * f e)
    (hprim : Finset.univ.gcd f = 1) :
    G.currentReduction a b = m := by
  unfold Network.currentReduction
  simp_rw [hf]
  rw [Finset.gcd_mul_left, hprim, mul_one]
  simp

#print axioms Network.currentReduction_eq_of_primitive_normalization

end Theorie.Reseaux
