import Graphes.GraphicRankDuality
import Graphes.GraphicTutte

/-! # Tutte duality for incidence-dual networks with common edge indices -/

open scoped BigOperators

namespace Theorie.Reseaux

variable {V U E R : Type*} [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
  {G : Network V E} {D : Network U E}

theorem Network.IsIncidenceDual.rankGenerating_swap [CommSemiring R]
    (h : G.IsIncidenceDual D) (x y : R) :
    D.rankGenerating Finset.univ x y = G.rankGenerating Finset.univ y x := by
  classical
  unfold Network.rankGenerating
  refine Finset.sum_bij (fun A _ => Aᶜ) ?_ ?_ ?_ ?_
  · intro A _
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro A _ B _ he
    simpa only [compl_compl] using congrArg (fun S : Finset E => Sᶜ) he
  · intro B _
    exact ⟨Bᶜ,Finset.mem_powerset.mpr (Finset.subset_univ _),compl_compl B⟩
  · intro A _
    rw [h.dual_nullity_eq_corank A,h.dual_corank_eq_nullity A,mul_comm]

theorem Network.IsIncidenceDual.tutteValue_swap [CommRing R]
    (h : G.IsIncidenceDual D) (x y : R) :
    D.tutteValue Finset.univ x y = G.tutteValue Finset.univ y x :=
  h.rankGenerating_swap _ _

/-- Substitution by the transposed pair of indeterminates. -/
theorem Network.IsIncidenceDual.tuttePolynomial_eq_swapped
    (h : G.IsIncidenceDual D) :
    D.tuttePolynomial Finset.univ =
      G.tutteValue Finset.univ (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ)
        (MvPolynomial.X (0 : Fin 2)) :=
  h.tutteValue_swap _ _

theorem Network.IsIncidenceDual.tutteValue_diagonal [CommRing R]
    (h : G.IsIncidenceDual D) (x : R) :
    D.tutteValue Finset.univ x x = G.tutteValue Finset.univ x x :=
  h.tutteValue_swap _ _

#print axioms Network.IsIncidenceDual.rankGenerating_swap
#print axioms Network.IsIncidenceDual.tutteValue_swap
#print axioms Network.IsIncidenceDual.tuttePolynomial_eq_swapped
#print axioms Network.IsIncidenceDual.tutteValue_diagonal

end Theorie.Reseaux
