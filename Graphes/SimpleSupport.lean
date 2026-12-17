import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Reseaux.Dirichlet

/-! # Simple support of a loopless indexed network

The graph forgets direction and multiplicity. Identification of edge indices
with graph edges requires injectivity of the unordered endpoint map.
-/

namespace Theorie.Reseaux
variable {V E : Type*} (G : Network V E)

/-- The unordered endpoints of an indexed edge. -/
def Network.edgePair (e : E) : Sym2 V := s(G.tail e, G.head e)

/-- Equal unordered endpoints imply equal absolute unit currents. -/
theorem Network.abs_current_eq_of_edgePair_eq (u : V → ℝ) {e f : E}
    (h : G.edgePair e = G.edgePair f) : |G.current u e| = |G.current u f| := by
  unfold Network.edgePair at h
  unfold Network.current
  rcases Sym2.eq_iff.mp h with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [ht, hh]
  · rw [ht, hh, abs_sub_comm]

theorem Network.edgePair_injective_of_abs_current {u : V → ℝ}
    (h : Function.Injective (fun e => |G.current u e|)) :
    Function.Injective G.edgePair := by
  intro e f hef
  exact h (G.abs_current_eq_of_edgePair_eq u hef)

theorem Network.loopless_of_current_ne_zero {u : V → ℝ}
    (h : ∀ e, G.current u e ≠ 0) (e : E) : G.tail e ≠ G.head e := by
  intro he
  exact h e (by simp [Network.current, he])

/-- Undirected simple graph with the same adjacency as the loopless network. -/
def Network.simpleSupport (hl : ∀ e, G.tail e ≠ G.head e) : SimpleGraph V where
  Adj := G.Adj
  symm := ⟨by
    intro x y h
    exact Or.elim h Or.inr Or.inl⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩ <;> exact hl e (ht.trans hh.symm)⟩

variable (hl : ∀ e, G.tail e ≠ G.head e)

theorem Network.simpleSupport_reachable (x y : V) :
    (G.simpleSupport hl).Reachable x y ↔ G.Reaches x y := by
  exact SimpleGraph.reachable_iff_reflTransGen ..

/-- All indices give graph edges, with no restriction on parallel edges. -/
def Network.supportEdge (e : E) : (G.simpleSupport hl).edgeSet :=
  ⟨G.edgePair e, show G.Adj (G.tail e) (G.head e) from Or.inl ⟨e, rfl, rfl⟩⟩

theorem Network.supportEdge_surjective : Function.Surjective (G.supportEdge hl) := by
  rintro ⟨p, hp⟩
  obtain ⟨x, y, rfl⟩ : ∃ x y : V, p = s(x, y) :=
    Sym2.ind (f := fun q => ∃ x y : V, q = s(x, y)) (fun x y => ⟨x, y, rfl⟩) p
  change G.Adj x y at hp
  rcases hp with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
  · refine ⟨e, Subtype.ext ?_⟩
    change s(G.tail e, G.head e) = s(x, y)
    rw [ht, hh]
  · refine ⟨e, Subtype.ext ?_⟩
    change s(G.tail e, G.head e) = s(x, y)
    rw [ht, hh]
    exact Sym2.eq_swap

/-- Each graph edge has exactly one index when endpoint pairs are distinct. -/
noncomputable def Network.supportEdgeEquiv (hi : Function.Injective G.edgePair) :
    E ≃ (G.simpleSupport hl).edgeSet :=
  Equiv.ofBijective (G.supportEdge hl)
    ⟨fun _ _ h => hi (congrArg Subtype.val h), G.supportEdge_surjective hl⟩

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.edgePair
#print axioms Theorie.Reseaux.Network.abs_current_eq_of_edgePair_eq
#print axioms Theorie.Reseaux.Network.edgePair_injective_of_abs_current
#print axioms Theorie.Reseaux.Network.loopless_of_current_ne_zero
#print axioms Theorie.Reseaux.Network.simpleSupport
#print axioms Theorie.Reseaux.Network.simpleSupport_reachable
#print axioms Theorie.Reseaux.Network.supportEdge
#print axioms Theorie.Reseaux.Network.supportEdge_surjective
#print axioms Theorie.Reseaux.Network.supportEdgeEquiv
