import Reseaux.Energy

/-! # Vertex maps preserving both endpoints of each indexed edge -/
namespace Theorie.Reseaux.Network
open scoped Classical
variable {V U E : Type*} (G : Network V E) (K : Network U E) (p : V → U)
    (ht : ∀ e, p (G.tail e) = K.tail e) (hh : ∀ e, p (G.head e) = K.head e)

include ht hh

theorem current_pullback (u : U → ℝ) (e : E) :
    G.current (u ∘ p) e = K.current u e := by
  simp only [Network.current, Function.comp_apply, ht, hh]

theorem energy_pullback [Fintype E] (u : U → ℝ) :
    G.energy (u ∘ p) = K.energy u := by
  unfold Network.energy
  simp only [current_pullback G K p ht hh u]

/-- Test the divergence against an arbitrary function on the target. -/
theorem sum_mul_divergence_pullback [Fintype V] [Fintype U] [Fintype E]
    (u w : U → ℝ) :
    (∑ y : U, w y * K.divergence u y) =
      ∑ x : V, (w ∘ p) x * G.divergence (u ∘ p) x := by
  rw [K.sum_mul_divergence, G.sum_mul_divergence]
  simp only [current_pullback G K p ht hh]

/-- The indicator of a single vertex selects its fibre. -/
theorem divergence_eq_sum_fiber [DecidableEq U] [Fintype V] [Fintype U] [Fintype E]
    (u : U → ℝ) (y : U) :
    K.divergence u y =
      ∑ x : V, if p x = y then G.divergence (u ∘ p) x else 0 := by
  let w : U → ℝ := fun z => if z = y then 1 else 0
  simpa [w, Function.comp_apply, ite_mul] using
    sum_mul_divergence_pullback G K p ht hh u w

end Theorie.Reseaux.Network

#print axioms Theorie.Reseaux.Network.current_pullback
#print axioms Theorie.Reseaux.Network.energy_pullback
#print axioms Theorie.Reseaux.Network.sum_mul_divergence_pullback
#print axioms Theorie.Reseaux.Network.divergence_eq_sum_fiber
