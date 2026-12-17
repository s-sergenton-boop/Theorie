import Reseaux.NeighborSums
import Reseaux.DirichletPrinciple

/-! # Symmetries of a unit network with two poles

An automorphism of the simple support need not respect the reference
orientations. We compare absolute currents. No connectivity is required.
-/

open scoped Classical BigOperators

namespace Theorie.Reseaux
variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)

/-- Agreement on boundary data forces agreement of harmonic edge currents. -/
theorem Network.current_eq_of_harmonic_boundary (B : Set V) (u v : V → ℝ)
    (hb : ∀ x ∈ B, v x = u x)
    (hu : ∀ x : V, x ∉ B → G.divergence u x = 0)
    (hv : ∀ x : V, x ∉ B → G.divergence v x = 0) :
    ∀ e, G.current v e = G.current u e := by
  apply (G.energy_eq_iff_current_eq_of_harmonic B u v hb hu).mp
  exact le_antisymm (G.energy_le_of_harmonic B v u (fun x hx => (hb x hx).symm) hv)
    (G.energy_le_of_harmonic B u v hb hu)

variable (hl : ∀ e, G.tail e ≠ G.head e)
    (σ : G.simpleSupport hl ≃g G.simpleSupport hl)

/-- Reindex the sum over neighbors by a support automorphism. -/
theorem Network.divergence_comp_supportIso (hi : Function.Injective G.edgePair)
    (u : V → ℝ) (x : V) :
    G.divergence (fun y => u (σ y)) x = G.divergence u (σ x) := by
  rw [G.divergence_eq_sum_neighbors hl hi, G.divergence_eq_sum_neighbors hl hi]
  refine Finset.sum_bij (fun y _ => σ y) ?_ ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact (SimpleGraph.Iso.map_adj_iff σ).mpr hy
  · intro y _ z _ he
    exact σ.toEquiv.injective he
  · intro z hz
    have hs : Function.Surjective (fun y => σ y) := σ.toEquiv.surjective
    obtain ⟨y, hy⟩ := hs z
    refine ⟨y, ?_, hy⟩
    rw [SimpleGraph.mem_neighborFinset] at hz ⊢
    rw [← hy] at hz
    exact (SimpleGraph.Iso.map_adj_iff σ).mp hz
  · intro y _
    rfl

/-- Fixing the poles preserves signed drops. Swapping them reverses all
signed drops when the potential is read along the mapped endpoints. -/
theorem Network.current_comp_supportIso (hi : Function.Injective G.edgePair)
    (a b : V) (u : V → ℝ)
    (hu : ∀ x : V, x ∉ ({a, b} : Set V) → G.divergence u x = 0)
    (hp : (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a)) :
    (σ a = a ∧ ∀ e, G.current (fun y => u (σ y)) e = G.current u e) ∨
    (σ a = b ∧ ∀ e, G.current (fun y => u (σ y)) e = -G.current u e) := by
  let v : V → ℝ := fun y => u (σ y)
  have hv : ∀ x : V, x ∉ ({a, b} : Set V) → G.divergence v x = 0 := by
    intro x hx
    rw [show G.divergence v x = G.divergence u (σ x) from
      G.divergence_comp_supportIso hl σ hi u x]
    apply hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    have hinj : Function.Injective (fun y => σ y) := σ.toEquiv.injective
    rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rintro (h | h)
      · exact hx (Or.inl (hinj (h.trans ha.symm)))
      · exact hx (Or.inr (hinj (h.trans hb.symm)))
    · rintro (h | h)
      · exact hx (Or.inr (hinj (h.trans hb.symm)))
      · exact hx (Or.inl (hinj (h.trans ha.symm)))
  rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine Or.inl ⟨ha, G.current_eq_of_harmonic_boundary {a, b} u v ?_ hu hv⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact congrArg u ha
    · exact congrArg u hb
  · let c := u a + u b
    have hw : ∀ x : V, x ∉ ({a, b} : Set V) →
        G.divergence (fun y => c - v y) x = 0 := by
      intro x hx
      rw [G.divergence_sub (fun _ => c) v x, hv x hx]
      simp [Network.divergence, Network.current]
    have hB : ∀ x ∈ ({a, b} : Set V), c - v x = u x := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · rw [hx]
        change u a + u b - u (σ a) = u a
        rw [ha]
        ring
      · rw [hx]
        change u a + u b - u (σ b) = u b
        rw [hb]
        ring
    refine Or.inr ⟨ha, ?_⟩
    intro e
    have he := G.current_eq_of_harmonic_boundary {a, b} u (fun y => c - v y) hB hu hw e
    change (c - v (G.tail e)) - (c - v (G.head e)) = G.current u e at he
    change v (G.tail e) - v (G.head e) = -G.current u e
    linarith

/-- With distinct absolute currents, each unordered edge is fixed. -/
theorem Network.edgePair_fixed_of_supportIso (a b : V) (u : V → ℝ)
    (hu : ∀ x : V, x ∉ ({a, b} : Set V) → G.divergence u x = 0)
    (hinj : Function.Injective (fun e => |G.current u e|))
    (hp : (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a)) (e : E) :
    s(σ (G.tail e), σ (G.head e)) = G.edgePair e := by
  have hi := G.edgePair_injective_of_abs_current hinj
  have hab : |u (σ (G.tail e)) - u (σ (G.head e))| = |G.current u e| := by
    change |G.current (fun y => u (σ y)) e| = _
    rcases G.current_comp_supportIso hl σ hi a b u hu hp with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h e]
    · rw [h e, abs_neg]
  have hadj : (G.simpleSupport hl).Adj (G.tail e) (G.head e) := Or.inl ⟨e, rfl, rfl⟩
  have hm := (SimpleGraph.Iso.map_adj_iff σ).mpr hadj
  change G.Adj (σ (G.tail e)) (σ (G.head e)) at hm
  rcases hm with ⟨f, ht, hh⟩ | ⟨f, ht, hh⟩
  · have hf : f = e := hinj (by
      change |u (G.tail f) - u (G.head f)| = |G.current u e|
      rw [ht, hh]
      exact hab)
    rw [← ht, ← hh]
    exact congrArg G.edgePair hf
  · have hf : f = e := hinj (by
      change |u (G.tail f) - u (G.head f)| = |G.current u e|
      rw [ht, hh, abs_sub_comm]
      exact hab)
    rw [← ht, ← hh]
    exact Sym2.eq_swap.trans (congrArg G.edgePair hf)

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.current_eq_of_harmonic_boundary
#print axioms Theorie.Reseaux.Network.divergence_comp_supportIso
#print axioms Theorie.Reseaux.Network.current_comp_supportIso
#print axioms Theorie.Reseaux.Network.edgePair_fixed_of_supportIso
