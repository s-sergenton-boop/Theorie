import Reseaux.GroupesCritiques.CriticalPolarQuotient

/-! # Polar completion with the reverse orientation of the new edge -/

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem Network.reducedLaplacian_addReversePolarEdge_mulVec (G : Network V E) (a b : V)
    (z : {v : V // v ∉ ({b} : Finset V)} → ℤ) :
    (G.addPolarEdge b a).reducedLaplacian {b} ℤ *ᵥ z =
      G.reducedLaplacian {b} ℤ *ᵥ z +
        (zeroExtend {b} z a) • groundedSource a b := by
  funext v
  change ((G.addPolarEdge b a).reducedLaplacian {b} ℤ *ᵥ z) v =
    (G.reducedLaplacian {b} ℤ *ᵥ z) v +
      zeroExtend {b} z a * groundedSource a b v
  rw [Network.reducedLaplacian_mulVec, Network.reducedLaplacian_mulVec,
    G.laplacian_addPolarEdge_mulVec]
  have hb : v.val ≠ b := by simpa using v.property
  have hz : zeroExtend {b} z b = 0 := zeroExtend_boundary _ _ (by simp)
  have hs : (if a = v.val then (1 : ℤ) else 0) = groundedSource a b v := by
    unfold groundedSource
    by_cases h : a = v.val
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  simp only [hz, ite_eq_right hb.symm, zero_sub, hs, neg_mul_neg]

noncomputable def Network.polarQuotientReverseCompletionEquiv (G : Network V E) (a b : V) :
    G.PolarQuotient a b ≃ₗ[ℤ] (G.addPolarEdge b a).PolarQuotient a b :=
  integerPolarQuotientEquivOfUpdate _ _ _ (fun z =>
    ⟨zeroExtend {b} z a, G.reducedLaplacian_addReversePolarEdge_mulVec a b z⟩)

#print axioms Network.reducedLaplacian_addReversePolarEdge_mulVec
#print axioms Network.polarQuotientReverseCompletionEquiv

end Theorie.Reseaux
