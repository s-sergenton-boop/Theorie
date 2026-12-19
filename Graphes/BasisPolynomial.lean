import Fondations.EdgeSetMonomials
import Reseaux.ForestPolynomials
import Graphes.TutteMinors
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Graphic basis polynomial — IX.J.2 -/

open scoped BigOperators

namespace Theorie.Reseaux

variable {V E : Type*}

/-- E1. The generating polynomial of the historical graphic bases. -/
noncomputable def Network.basisPolynomial (G : Network V E)
    (A : Finset E) : MvPolynomial E ℤ :=
  ∑ T ∈ G.edgeBases A, edgeSetWeight MvPolynomial.X T

section Forests

variable [Fintype V] [DecidableEq E]

/-- E2. The bases are the forests spanning every component of the restriction. -/
theorem Network.mem_edgeBases_iff_spanningForest
    (G : Network V E) (A T : Finset E) :
    T ∈ G.edgeBases A ↔ T ⊆ A ∧ G.IsEdgeForest T ∧
      ∀ a b : V, (G.restrictEdges A).Reaches a b →
        (G.restrictEdges T).Reaches a b := by
  rw [G.mem_edgeBases, G.isEdgeBasis_iff_spanningForest]

/-- E2. Equivalent maximality characterization. -/
theorem Network.mem_edgeBases_iff_maximalForest
    (G : Network V E) (A T : Finset E) :
    T ∈ G.edgeBases A ↔ T ⊆ A ∧ G.IsEdgeForest T ∧
      ∀ e ∈ A, e ∉ T → ¬ G.IsEdgeForest (insert e T) := by
  rw [G.mem_edgeBases, G.isEdgeBasis_iff_maximal]
  simp only [G.isEdgeIndependent_iff_forest]

variable [Fintype E] [DecidableEq V]

/-- E3. On a connected network the basis polynomial is the tree polynomial. -/
theorem Network.basisPolynomial_univ_eq_spanningTreePolynomial
    (G : Network V E) (b : V) (hG : ∀ v, G.Reaches v b) :
    G.basisPolynomial Finset.univ = G.spanningTreePolynomial b := by
  unfold Network.basisPolynomial Network.spanningTreePolynomial
    Network.weightedSpanningTreeSum
  rw [G.edgeBases_univ_eq_spanningTrees b hG]

end Forests

section Coefficients

variable [DecidableEq E]

omit [DecidableEq E] in
/-- E4. Monomial expansion with characteristic exponent vectors. -/
theorem Network.basisPolynomial_eq_sum_monomial
    (G : Network V E) (A : Finset E) :
    G.basisPolynomial A =
      ∑ T ∈ G.edgeBases A, MvPolynomial.monomial (edgeSetExponent T) 1 := by
  classical
  unfold Network.basisPolynomial
  apply Finset.sum_congr rfl
  intro T _
  exact prod_X_eq_edgeSetMonomial T

theorem Network.basisPolynomial_coeff_edgeSet
    (G : Network V E) (A T : Finset E) :
    MvPolynomial.coeff (edgeSetExponent T) (G.basisPolynomial A) =
      if T ∈ G.edgeBases A then 1 else 0 := by
  classical
  rw [G.basisPolynomial_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, edgeSetExponent_injective.eq_iff]
  simp

theorem Network.basisPolynomial_coeff_eq_zero
    (G : Network V E) (A : Finset E) (d : E →₀ ℕ)
    (h : ∀ T ∈ G.edgeBases A, edgeSetExponent T ≠ d) :
    MvPolynomial.coeff d (G.basisPolynomial A) = 0 := by
  classical
  rw [G.basisPolynomial_eq_sum_monomial, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro T hT
  rw [MvPolynomial.coeff_monomial, if_neg (h T hT)]

theorem Network.mem_basisPolynomial_support
    (G : Network V E) (A : Finset E) (d : E →₀ ℕ) :
    d ∈ (G.basisPolynomial A).support ↔
      ∃ T ∈ G.edgeBases A, edgeSetExponent T = d := by
  classical
  rw [MvPolynomial.mem_support_iff]
  constructor
  · intro hd
    by_contra hn
    apply hd
    apply G.basisPolynomial_coeff_eq_zero A d
    intro T hT he
    exact hn ⟨T, hT, he⟩
  · rintro ⟨T, hT, rfl⟩
    rw [G.basisPolynomial_coeff_edgeSet, if_pos hT]
    norm_num

theorem Network.basisPolynomial_coeff_zero_or_one
    (G : Network V E) (A : Finset E) (d : E →₀ ℕ) :
    MvPolynomial.coeff d (G.basisPolynomial A) = 0 ∨
      MvPolynomial.coeff d (G.basisPolynomial A) = 1 := by
  classical
  by_cases h : ∃ T ∈ G.edgeBases A, edgeSetExponent T = d
  · obtain ⟨T, hT, rfl⟩ := h
    right
    rw [G.basisPolynomial_coeff_edgeSet, if_pos hT]
  · left
    apply G.basisPolynomial_coeff_eq_zero A d
    intro T hT he
    exact h ⟨T, hT, he⟩

theorem Network.basisPolynomial_support_le_one
    (G : Network V E) (A : Finset E) (d : E →₀ ℕ)
    (hd : d ∈ (G.basisPolynomial A).support) (e : E) :
    d e ≤ 1 := by
  obtain ⟨T, _, rfl⟩ := (G.mem_basisPolynomial_support A d).mp hd
  exact edgeSetExponent_le_one T e

/-- E4. Multiaffinity in every indexed edge variable. -/
theorem Network.basisPolynomial_degreeOf_le_one
    (G : Network V E) (A : Finset E) (e : E) :
    MvPolynomial.degreeOf e (G.basisPolynomial A) ≤ 1 := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  exact G.basisPolynomial_support_le_one A d hd e

/-- E4. Every supported monomial has degree equal to the graphic rank. -/
theorem Network.basisPolynomial_support_degree
    (G : Network V E) (A : Finset E) (d : E →₀ ℕ)
    (hd : d ∈ (G.basisPolynomial A).support) :
    (∑ e ∈ d.support, d e) = G.edgeRank A := by
  obtain ⟨T, hT, rfl⟩ := (G.mem_basisPolynomial_support A d).mp hd
  rw [edgeSetExponent_sum]
  exact ((G.mem_edgeBases T A).mp hT).card_eq_rank

end Coefficients

section Evaluation

variable {R : Type*} [CommRing R]

theorem Network.basisPolynomial_eval₂
    (G : Network V E) (A : Finset E) (c : E → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) c (G.basisPolynomial A) =
      ∑ T ∈ G.edgeBases A, edgeSetWeight c T := by
  change MvPolynomial.eval₂Hom (Int.castRingHom R) c
    (G.basisPolynomial A) = _
  simp [Network.basisPolynomial, map_sum, edgeSetWeight_map]

/-- E5. Evaluation at one counts the graphic bases. -/
theorem Network.basisPolynomial_eval₂_one
    (G : Network V E) (A : Finset E) :
    MvPolynomial.eval₂ (Int.castRingHom R) (fun _ => 1)
      (G.basisPolynomial A) = ((G.edgeBases A).card : R) := by
  rw [G.basisPolynomial_eval₂]
  simp

variable [Fintype V] [DecidableEq E]

omit [DecidableEq E] in
/-- E5. Identification with the historical Tutte evaluation. -/
theorem Network.basisPolynomial_eval₂_one_eq_tutteValue
    (G : Network V E) (A : Finset E) :
    MvPolynomial.eval₂ (Int.castRingHom R) (fun _ => 1)
      (G.basisPolynomial A) = G.tutteValue A (1 : R) 1 := by
  rw [G.basisPolynomial_eval₂_one, G.tutteValue_one_one]

/-- E5. Tutte evaluation on the actual restricted network. -/
theorem Network.basisPolynomial_eval₂_one_eq_restrictEdges_tutteValue
    (G : Network V E) (A : Finset E) :
    MvPolynomial.eval₂ (Int.castRingHom R) (fun _ => 1)
      (G.basisPolynomial A) =
        (G.restrictEdges A).tutteValue Finset.univ (1 : R) 1 := by
  rw [G.tutteValue_restrictEdges_univ]
  exact G.basisPolynomial_eval₂_one_eq_tutteValue A

end Evaluation

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.basisPolynomial
#print axioms Theorie.Reseaux.Network.mem_edgeBases_iff_spanningForest
#print axioms Theorie.Reseaux.Network.mem_edgeBases_iff_maximalForest
#print axioms Theorie.Reseaux.Network.basisPolynomial_univ_eq_spanningTreePolynomial
#print axioms Theorie.Reseaux.Network.basisPolynomial_eq_sum_monomial
#print axioms Theorie.Reseaux.Network.basisPolynomial_coeff_edgeSet
#print axioms Theorie.Reseaux.Network.basisPolynomial_coeff_eq_zero
#print axioms Theorie.Reseaux.Network.mem_basisPolynomial_support
#print axioms Theorie.Reseaux.Network.basisPolynomial_coeff_zero_or_one
#print axioms Theorie.Reseaux.Network.basisPolynomial_support_le_one
#print axioms Theorie.Reseaux.Network.basisPolynomial_degreeOf_le_one
#print axioms Theorie.Reseaux.Network.basisPolynomial_support_degree
#print axioms Theorie.Reseaux.Network.basisPolynomial_eval₂
#print axioms Theorie.Reseaux.Network.basisPolynomial_eval₂_one
#print axioms Theorie.Reseaux.Network.basisPolynomial_eval₂_one_eq_tutteValue
#print axioms Theorie.Reseaux.Network.basisPolynomial_eval₂_one_eq_restrictEdges_tutteValue
