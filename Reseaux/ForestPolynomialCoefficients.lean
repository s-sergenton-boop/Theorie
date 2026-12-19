import Fondations.EdgeSetMonomials
import Reseaux.ForestPolynomials

/-! # Forest polynomial coefficients and degrees — IX.J.2 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype E] [DecidableEq E]


/-- D4. Explicit monomial expansion. -/
theorem Network.rootedForestPolynomial_eq_sum_monomial
    (G : Network V E) (B : Finset V) :
    G.rootedForestPolynomial B =
      ∑ A ∈ G.rootedSpanningForests B,
        MvPolynomial.monomial (edgeSetExponent A) 1 := by
  classical
  unfold Network.rootedForestPolynomial
    Network.weightedRootedForestSum
  apply Finset.sum_congr rfl
  intro A _
  exact prod_X_eq_edgeSetMonomial A

/-- D4. Exact coefficient at an edge-set exponent. -/
theorem Network.rootedForestPolynomial_coeff_edgeSet
    (G : Network V E) (B : Finset V) (A : Finset E) :
    MvPolynomial.coeff (edgeSetExponent A)
      (G.rootedForestPolynomial B) =
        if A ∈ G.rootedSpanningForests B then 1 else 0 := by
  classical
  rw [G.rootedForestPolynomial_eq_sum_monomial,
    MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial,
    edgeSetExponent_injective.eq_iff]
  simp

/-- D4. Coefficients outside the forest exponent family vanish. -/
theorem Network.rootedForestPolynomial_coeff_eq_zero
    (G : Network V E) (B : Finset V) (d : E →₀ ℕ)
    (h : ∀ A ∈ G.rootedSpanningForests B,
      edgeSetExponent A ≠ d) :
    MvPolynomial.coeff d (G.rootedForestPolynomial B) = 0 := by
  classical
  rw [G.rootedForestPolynomial_eq_sum_monomial,
    MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro A hA
  rw [MvPolynomial.coeff_monomial, if_neg (h A hA)]

/-- D4. Exact characterization of polynomial support. -/
theorem Network.mem_rootedForestPolynomial_support
    (G : Network V E) (B : Finset V) (d : E →₀ ℕ) :
    d ∈ (G.rootedForestPolynomial B).support ↔
      ∃ A ∈ G.rootedSpanningForests B,
        edgeSetExponent A = d := by
  classical
  rw [MvPolynomial.mem_support_iff]
  constructor
  · intro hd
    by_contra hn
    apply hd
    apply G.rootedForestPolynomial_coeff_eq_zero B d
    intro A hA he
    exact hn ⟨A, hA, he⟩
  · rintro ⟨A, hA, rfl⟩
    rw [G.rootedForestPolynomial_coeff_edgeSet, if_pos hA]
    norm_num

/-- D4. Every coefficient is zero or one. -/
theorem Network.rootedForestPolynomial_coeff_zero_or_one
    (G : Network V E) (B : Finset V) (d : E →₀ ℕ) :
    MvPolynomial.coeff d (G.rootedForestPolynomial B) = 0 ∨
      MvPolynomial.coeff d (G.rootedForestPolynomial B) = 1 := by
  classical
  by_cases h : ∃ A ∈ G.rootedSpanningForests B,
      edgeSetExponent A = d
  · obtain ⟨A, hA, rfl⟩ := h
    right
    rw [G.rootedForestPolynomial_coeff_edgeSet, if_pos hA]
  · left
    apply G.rootedForestPolynomial_coeff_eq_zero B d
    intro A hA he
    exact h ⟨A, hA, he⟩

theorem Network.spanningTreePolynomial_coeff_edgeSet
    (G : Network V E) (b : V) (A : Finset E) :
    MvPolynomial.coeff (edgeSetExponent A)
      (G.spanningTreePolynomial b) =
        if A ∈ G.spanningTrees b then 1 else 0 := by
  rw [G.spanningTreePolynomial_eq_rootedForestPolynomial]
  exact G.rootedForestPolynomial_coeff_edgeSet {b} A

theorem Network.mem_spanningTreePolynomial_support
    (G : Network V E) (b : V) (d : E →₀ ℕ) :
    d ∈ (G.spanningTreePolynomial b).support ↔
      ∃ A ∈ G.spanningTrees b, edgeSetExponent A = d := by
  rw [G.spanningTreePolynomial_eq_rootedForestPolynomial]
  exact G.mem_rootedForestPolynomial_support {b} d

theorem Network.rootedForestPolynomial_support_le_one
    (G : Network V E) (B : Finset V) (d : E →₀ ℕ)
    (hd : d ∈ (G.rootedForestPolynomial B).support) (e : E) :
    d e ≤ 1 := by
  obtain ⟨A, _, rfl⟩ := (G.mem_rootedForestPolynomial_support B d).mp hd
  exact edgeSetExponent_le_one A e

theorem Network.rootedForestPolynomial_coeff_eq_zero_of_one_lt
    (G : Network V E) (B : Finset V) (d : E →₀ ℕ)
    (e : E) (he : 1 < d e) :
    MvPolynomial.coeff d (G.rootedForestPolynomial B) = 0 := by
  by_contra hn
  have hd := MvPolynomial.mem_support_iff.mpr hn
  exact (not_lt_of_ge (G.rootedForestPolynomial_support_le_one B d hd e)) he

theorem Network.spanningTreePolynomial_coeff_eq_zero_of_one_lt
    (G : Network V E) (b : V) (d : E →₀ ℕ)
    (e : E) (he : 1 < d e) :
    MvPolynomial.coeff d (G.spanningTreePolynomial b) = 0 := by
  rw [G.spanningTreePolynomial_eq_rootedForestPolynomial]
  exact G.rootedForestPolynomial_coeff_eq_zero_of_one_lt {b} d e he

/-- D5. Multiaffinity of the rooted forest polynomial. -/
theorem Network.rootedForestPolynomial_degreeOf_le_one
    (G : Network V E) (B : Finset V) (e : E) :
    MvPolynomial.degreeOf e (G.rootedForestPolynomial B) ≤ 1 := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  exact G.rootedForestPolynomial_support_le_one B d hd e

theorem Network.spanningTreePolynomial_degreeOf_le_one
    (G : Network V E) (b : V) (e : E) :
    MvPolynomial.degreeOf e (G.spanningTreePolynomial b) ≤ 1 := by
  rw [G.spanningTreePolynomial_eq_rootedForestPolynomial]
  exact G.rootedForestPolynomial_degreeOf_le_one {b} e

section Homogeneity

variable [Fintype V] [DecidableEq V]

/-- D5. Every supported forest monomial has the prescribed total degree. -/
theorem Network.rootedForestPolynomial_support_degree
    (G : Network V E) (B : Finset V) (d : E →₀ ℕ)
    (hd : d ∈ (G.rootedForestPolynomial B).support) :
    (∑ e ∈ d.support, d e) = Fintype.card {v : V // v ∉ B} := by
  classical
  obtain ⟨A, hA, rfl⟩ := (G.mem_rootedForestPolynomial_support B d).mp hd
  rw [edgeSetExponent_sum]
  have hf := (G.mem_rootedSpanningForests B A).mp hA
  have hc := ((G.restrictEdges A).isRootedForest_iff_reachesBoundary_card B).mp hf
  simpa using hc.2

theorem Network.spanningTreePolynomial_support_degree
    (G : Network V E) (b : V) (d : E →₀ ℕ)
    (hd : d ∈ (G.spanningTreePolynomial b).support) :
    (∑ e ∈ d.support, d e) = Fintype.card {v : V // v ∉ ({b} : Finset V)} := by
  rw [G.spanningTreePolynomial_eq_rootedForestPolynomial] at hd
  exact G.rootedForestPolynomial_support_degree {b} d hd

end Homogeneity

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_eq_sum_monomial
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_coeff_edgeSet
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_coeff_eq_zero
#print axioms Theorie.Reseaux.Network.mem_rootedForestPolynomial_support
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_coeff_zero_or_one
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_coeff_edgeSet
#print axioms Theorie.Reseaux.Network.mem_spanningTreePolynomial_support
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_support_le_one
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_coeff_eq_zero_of_one_lt
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_coeff_eq_zero_of_one_lt
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_degreeOf_le_one
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_degreeOf_le_one
#print axioms Theorie.Reseaux.Network.rootedForestPolynomial_support_degree
#print axioms Theorie.Reseaux.Network.spanningTreePolynomial_support_degree
