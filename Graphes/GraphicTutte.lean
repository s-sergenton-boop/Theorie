import Graphes.GraphicTreeBases
import Mathlib.Algebra.MvPolynomial.Basic

/-! # The rank generating polynomial and the Tutte polynomial on indexed edges -/

open scoped BigOperators

namespace Theorie.Reseaux

variable {V E R : Type*}

/-- Rank generating sum with unshifted variables (corank, nullity). -/
noncomputable def Network.rankGenerating [CommSemiring R] (G : Network V E)
    (S : Finset E) (x y : R) : R := by
  classical
  exact ∑ A ∈ S.powerset, x ^ (G.edgeRank S - G.edgeRank A) *
    y ^ (A.card - G.edgeRank A)

/-- Evaluate Tutte's rank-subset formula in a commutative ring. -/
noncomputable def Network.tutteValue [CommRing R] (G : Network V E)
    (S : Finset E) (x y : R) : R :=
  G.rankGenerating S (x - 1) (y - 1)

/-- The genuine integral two-variable polynomial, not just its evaluations. -/
noncomputable def Network.tuttePolynomial (G : Network V E) (S : Finset E) :
    MvPolynomial (Fin 2) ℤ :=
  G.tutteValue S (MvPolynomial.X 0) (MvPolynomial.X 1)

@[simp] theorem Network.rankGenerating_empty [CommSemiring R] (G : Network V E)
    (x y : R) : G.rankGenerating ∅ x y = 1 := by
  classical
  simp [Network.rankGenerating]

@[simp] theorem Network.tutteValue_empty [CommRing R] (G : Network V E)
    (x y : R) : G.tutteValue ∅ x y = 1 := by
  unfold Network.tutteValue
  exact G.rankGenerating_empty _ _

@[simp] theorem Network.tuttePolynomial_empty (G : Network V E) :
    G.tuttePolynomial ∅ = 1 := by
  unfold Network.tuttePolynomial
  exact G.tutteValue_empty _ _

theorem Network.rankGenerating_congr [CommSemiring R] {W : Type*}
    (G : Network V E) (H : Network W E) (S : Finset E)
    (h : ∀ A ⊆ S, G.edgeRank A = H.edgeRank A) (x y : R) :
    G.rankGenerating S x y = H.rankGenerating S x y := by
  classical
  unfold Network.rankGenerating
  apply Finset.sum_congr rfl
  intro A hA
  rw [h S (fun _ hz => hz),h A (Finset.mem_powerset.mp hA)]

theorem Network.rankGenerating_one_one [CommSemiring R] (G : Network V E)
    (S : Finset E) : G.rankGenerating S (1 : R) 1 = (2 : R) ^ S.card := by
  classical
  simp [Network.rankGenerating,Finset.card_powerset,Nat.cast_pow]

variable [Fintype V]

theorem Network.rankGenerating_zero_zero [CommSemiring R] (G : Network V E)
    (S : Finset E) : G.rankGenerating S (0 : R) 0 = (G.edgeBases S).card := by
  classical
  unfold Network.rankGenerating
  calc
    _ = ∑ A ∈ S.powerset, if G.IsEdgeBasis A S then (1 : R) else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      have hs := Finset.mem_powerset.mp hA
      have hm := G.edgeRank_mono hs
      have hc := G.edgeRank_le_card A
      by_cases h : G.IsEdgeBasis A S
      · have h1 : G.edgeRank S - G.edgeRank A = 0 := by
          have hr := h.2.2
          omega
        have h2 : A.card - G.edgeRank A = 0 := by
          have hi : G.edgeRank A = A.card := h.2.1
          omega
        rw [ite_eq_left h,h1,h2]
        simp
      · rw [ite_eq_right h]
        by_cases hr : G.edgeRank S = G.edgeRank A
        · have hn : A.card - G.edgeRank A ≠ 0 := by
            intro hz
            apply h
            exact ⟨hs,by unfold Network.IsEdgeIndependent; omega,hr.symm⟩
          rw [zero_pow hn,mul_zero]
        · have hn : G.edgeRank S - G.edgeRank A ≠ 0 := by omega
          rw [zero_pow hn,zero_mul]
    _ = ∑ _A ∈ S.powerset.filter (fun A => G.IsEdgeBasis A S), (1 : R) := by
      rw [Finset.sum_filter]
    _ = _ := by simp [Network.edgeBases]

theorem Network.tutteValue_one_one [CommRing R] (G : Network V E)
    (S : Finset E) : G.tutteValue S (1 : R) 1 = (G.edgeBases S).card := by
  unfold Network.tutteValue
  rw [sub_self]
  exact G.rankGenerating_zero_zero S

omit [Fintype V] in
theorem Network.tutteValue_two_two [CommRing R] (G : Network V E)
    (S : Finset E) : G.tutteValue S (2 : R) 2 = 2 ^ S.card := by
  unfold Network.tutteValue
  have h : (2 : R) - 1 = 1 := by ring
  rw [h]
  exact G.rankGenerating_one_one S

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem Network.tutteValue_one_one_tree_count [CommRing R] (G : Network V E)
    (a : V) (hr : ∀ v, G.Reaches v a) :
    G.tutteValue Finset.univ (1 : R) 1 = (G.spanningTrees a).card := by
  rw [G.tutteValue_one_one,G.edgeBases_univ_eq_spanningTrees a hr]

#print axioms Network.rankGenerating
#print axioms Network.tutteValue
#print axioms Network.tuttePolynomial
#print axioms Network.rankGenerating_empty
#print axioms Network.tutteValue_empty
#print axioms Network.tuttePolynomial_empty
#print axioms Network.rankGenerating_congr
#print axioms Network.rankGenerating_one_one
#print axioms Network.rankGenerating_zero_zero
#print axioms Network.tutteValue_one_one
#print axioms Network.tutteValue_two_two
#print axioms Network.tutteValue_one_one_tree_count

end Theorie.Reseaux
