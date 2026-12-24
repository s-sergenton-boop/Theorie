import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Reseaux.Cuts
import Graphes.SimpleSupport

/-! # From singleton cuts to sums over neighbors in the simple support -/

open scoped Classical Matrix BigOperators
namespace Theorie.Reseaux
variable {V E : Type*} (G : Network V E) [Fintype E]
    (hl : ∀ e, G.tail e ≠ G.head e)

include hl in
theorem Network.mem_singleton_cut_iff (x : V) (e : E) :
    e ∈ G.cutEdges {x} ↔ G.tail e = x ∨ G.head e = x := by
  rw [G.mem_cutEdges]
  simp only [Set.mem_singleton_iff]
  have h := hl e
  grind

variable [Fintype V]

/-- Transfer a sum by indexing each incident edge by its opposite endpoint. -/
theorem Network.sum_singleton_cut_eq_sum_neighbors
    (hi : Function.Injective G.edgePair) (x : V)
    {A : Type*} [AddCommMonoid A] (f : E → A) (g : V → A)
    (ht : ∀ e, G.tail e = x → f e = g (G.head e))
    (hh : ∀ e, G.head e = x → f e = g (G.tail e)) :
    (∑ e ∈ G.cutEdges {x}, f e) = ∑ y ∈ (G.simpleSupport hl).neighborFinset x, g y := by
  let other (e : E) := if G.tail e = x then G.head e else G.tail e
  have hp (e : E) (he : e ∈ G.cutEdges {x}) : G.edgePair e = s(x, other e) := by
    rcases (G.mem_singleton_cut_iff hl x e).mp he with h | h
    · simp [Network.edgePair, other, h]
    · have hne : G.tail e ≠ x := fun ht => hl e (ht.trans h.symm)
      unfold Network.edgePair other
      rw [ite_eq_right hne, h]
      exact Sym2.eq_swap
  refine Finset.sum_bij (fun e _ => other e) ?_ ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_neighborFinset]
    change G.Adj x (other e)
    rcases (G.mem_singleton_cut_iff hl x e).mp he with h | h
    · exact Or.inl ⟨e, h, by simp [other, h]⟩
    · have hne : G.tail e ≠ x := fun ht => hl e (ht.trans h.symm)
      exact Or.inr ⟨e, by simp [other, hne], h⟩
  · intro e he d hd hed
    change other e = other d at hed
    apply hi
    rw [hp e he, hp d hd, hed]
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    change G.Adj x y at hy
    rcases hy with ⟨e, h, h'⟩ | ⟨e, h', h⟩
    · exact ⟨e, (G.mem_singleton_cut_iff hl x e).mpr (Or.inl h), by simp [other, h, h']⟩
    · have hne : G.tail e ≠ x := fun ht => hl e (ht.trans h.symm)
      refine ⟨e, (G.mem_singleton_cut_iff hl x e).mpr (Or.inr h), ?_⟩
      unfold other
      rw [ite_eq_right hne, h']
  · intro e he
    by_cases h : G.tail e = x
    · simpa only [other, ite_eq_left h] using ht e h
    · have h' := ((G.mem_singleton_cut_iff hl x e).mp he).resolve_left h
      simpa only [other, ite_eq_right h] using hh e h'

theorem Network.card_singleton_cut_eq_degree (hi : Function.Injective G.edgePair) (x : V) :
    (G.cutEdges {x}).card = (G.simpleSupport hl).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [Finset.card_eq_sum_ones (G.cutEdges {x}),
    Finset.card_eq_sum_ones ((G.simpleSupport hl).neighborFinset x)]
  exact G.sum_singleton_cut_eq_sum_neighbors hl hi x (fun _ => (1 : ℕ)) (fun _ => 1)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The signed flux of the singleton cut counts each neighboring vertex once. -/
theorem Network.divergence_eq_sum_neighbors (hi : Function.Injective G.edgePair)
    (u : V → ℝ) (x : V) :
    G.divergence u x = ∑ y ∈ (G.simpleSupport hl).neighborFinset x, (u x - u y) := by
  calc
    _ = ∑ e ∈ G.cutEdges {x}, G.cutSign {x} e * G.current u e := by
      rw [G.cut_flux_eq_sum_divergence, G.incidence_current_divergence]
      simp
    _ = _ := by
      refine G.sum_singleton_cut_eq_sum_neighbors hl hi x
        (fun e => G.cutSign {x} e * G.current u e) (fun y => u x - u y) ?_ ?_
      · intro e he
        have hne : G.head e ≠ x := fun h => hl e (he.trans h.symm)
        simp [Network.cutSign, Network.current, he, hne]
      · intro e he
        have hne : G.tail e ≠ x := fun h => hl e (h.trans he.symm)
        simp [Network.cutSign, Network.current, he, hne]

/-- The project and Mathlib Laplacians have the same action on potentials. -/
theorem Network.laplacian_mulVec_eq_support (hi : Function.Injective G.edgePair)
    (u : V → ℝ) :
    G.laplacian ℝ *ᵥ u = (G.simpleSupport hl).lapMatrix ℝ *ᵥ u := by
  rw [G.laplacian_mulVec_divergence]
  funext x
  simp only [G.divergence_eq_sum_neighbors hl hi, SimpleGraph.lapMatrix_mulVec_apply,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, SimpleGraph.degree]

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.mem_singleton_cut_iff
#print axioms Theorie.Reseaux.Network.sum_singleton_cut_eq_sum_neighbors
#print axioms Theorie.Reseaux.Network.card_singleton_cut_eq_degree
#print axioms Theorie.Reseaux.Network.divergence_eq_sum_neighbors
#print axioms Theorie.Reseaux.Network.laplacian_mulVec_eq_support
