import Reseaux.ForestPolynomialCoefficients

/-! # Forest polynomial invariance — IX.J.2 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- A retained edge of a rooted spanning forest cannot be a loop. -/
theorem Network.rootedSpanningForests_notMem_of_loop
    (G : Network V E) (B : Finset V) (A : Finset E)
    (hA : A ∈ G.rootedSpanningForests B) (e : E)
    (he : G.tail e = G.head e) : e ∉ A := by
  classical
  intro hm
  have hf := (G.mem_rootedSpanningForests B A).mp hA
  have hb := hf.2.2 (⟨e, hm⟩ : ↥A)
  apply hb
  have hh : (G.restrictEdges A).tail (⟨e, hm⟩ : ↥A) =
      (G.restrictEdges A).head (⟨e, hm⟩ : ↥A) := he
  rw [hh]
  exact Relation.ReflTransGen.refl

/-- D6. Every supported monomial has exponent zero at a loop. -/
theorem Network.rootedForestPolynomial_support_loop
    (G : Network V E) (B : Finset V) (d : E →₀ ℕ)
    (hd : d ∈ (G.rootedForestPolynomial B).support)
    (e : E) (he : G.tail e = G.head e) : d e = 0 := by
  obtain ⟨A, hA, rfl⟩ := (G.mem_rootedForestPolynomial_support B d).mp hd
  rw [edgeSetExponent_apply, if_neg (G.rootedSpanningForests_notMem_of_loop B A hA e he)]

/-- D6. The rooted forest polynomial is independent of every loop variable. -/
theorem Network.rootedForestPolynomial_degreeOf_loop
    (G : Network V E) (B : Finset V) (e : E)
    (he : G.tail e = G.head e) :
    MvPolynomial.degreeOf e (G.rootedForestPolynomial B) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  rw [G.rootedForestPolynomial_support_loop B d hd e he]

theorem Network.spanningTreePolynomial_degreeOf_loop
    (G : Network V E) (b : V) (e : E)
    (he : G.tail e = G.head e) :
    MvPolynomial.degreeOf e (G.spanningTreePolynomial b) = 0 := by
  rw [G.spanningTreePolynomial_eq_rootedForestPolynomial]
  exact G.rootedForestPolynomial_degreeOf_loop {b} e he

theorem Network.rootedForestPolynomial_coeff_eq_zero_of_loop
    (G : Network V E) (B : Finset V) (d : E →₀ ℕ)
    (e : E) (he : G.tail e = G.head e) (hd : d e ≠ 0) :
    MvPolynomial.coeff d (G.rootedForestPolynomial B) = 0 := by
  by_contra hn
  exact hd (G.rootedForestPolynomial_support_loop B d
    (MvPolynomial.mem_support_iff.mpr hn) e he)

section Reorientation

variable [Fintype V] [DecidableEq V]

/-- D6. Reorientation preserves the rooted forest polynomial. -/
theorem Network.rootedForestPolynomial_reorient
    (G : Network V E) (B : Finset V) (m : E → Bool) :
    (G.reorient m).rootedForestPolynomial B =
      G.rootedForestPolynomial B := by
  rw [(G.reorient m).rootedForestPolynomial_eq_det,
    G.rootedForestPolynomial_eq_det,
    G.weightedReducedLaplacian_reorient]

/-- D6. Reorientation preserves the spanning tree polynomial. -/
theorem Network.spanningTreePolynomial_reorient
    (G : Network V E) (b : V) (m : E → Bool) :
    (G.reorient m).spanningTreePolynomial b =
      G.spanningTreePolynomial b := by
  rw [(G.reorient m).spanningTreePolynomial_eq_rootedForestPolynomial,
    G.spanningTreePolynomial_eq_rootedForestPolynomial,
    G.rootedForestPolynomial_reorient]

end Reorientation

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.rootedSpanningForests_notMem_of_loop
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_support_loop
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_degreeOf_loop
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_degreeOf_loop
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_coeff_eq_zero_of_loop
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_reorient
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_reorient
