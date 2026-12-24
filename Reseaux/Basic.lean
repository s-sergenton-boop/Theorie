import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Theorie.Reseaux

/-- An edge-indexed directed network. Parallel edges and loops are allowed. -/
structure Network (V E : Type*) where
  tail : E → V
  head : E → V

/-- Current on an edge of unit resistance. -/
def Network.current {V E : Type*} (G : Network V E) (u : V → ℝ) (e : E) : ℝ :=
  u (G.tail e) - u (G.head e)

/-- Net outgoing current at a vertex of a network with finitely many edges. -/
noncomputable def Network.divergence {V E : Type*} [Fintype E]
    (G : Network V E) (u : V → ℝ) (v : V) : ℝ := by
  classical
  exact (∑ e : E, if G.tail e = v then G.current u e else 0) -
    ∑ e : E, if G.head e = v then G.current u e else 0

/-- Adding a constant to the potential does not change the current. -/
theorem Network.current_add_const {V E : Type*} (G : Network V E)
    (u : V → ℝ) (c : ℝ) (e : E) :
    G.current (fun v => u v + c) e = G.current u e := by
  unfold Network.current
  ring

#print axioms Network.current
#print axioms Network.divergence
#print axioms Network.current_add_const

end Theorie.Reseaux
