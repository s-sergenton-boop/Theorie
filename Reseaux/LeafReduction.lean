import Reseaux.SupportSymmetry
import Reseaux.RestrictedNetworks

/-! # Removing the unique incident edge of a boundary vertex

Restriction keeps all vertices. The old pole becomes isolated. No connectivity
assumption is needed for the electrical conclusions.
-/

open scoped Classical BigOperators

namespace Theorie.Reseaux

variable {V E : Type*} (G : Network V E)

/-- Restriction to an arbitrary family of edges preserves absolute distinctness. -/
theorem Network.abs_current_injective_restrictEdges (S : Finset E) (u : V → ℝ)
    (hi : Function.Injective (fun e => |G.current u e|)) :
    Function.Injective (fun e => |(G.restrictEdges S).current u e|) := by
  intro e f h
  apply Subtype.ext
  exact hi h

variable [Fintype E]

/-- At a vertex whose incident edges are retained, the divergence is unchanged. -/
theorem Network.divergence_restrictEdges_of_incident (S : Finset E) (u : V → ℝ) (v : V)
    (h : ∀ i, G.tail i = v ∨ G.head i = v → i ∈ S) :
    (G.restrictEdges S).divergence u v = G.divergence u v := by
  let f : E → ℝ := fun i => if G.tail i = v then G.current u i else 0
  let g : E → ℝ := fun i => if G.head i = v then G.current u i else 0
  change (∑ i : ↥S, f i.val) - (∑ i : ↥S, g i.val) =
    (∑ i : E, f i) - (∑ i : E, g i)
  rw [Finset.sum_coe_sort S f, Finset.sum_coe_sort S g]
  congr 1
  · apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have ht : G.tail i ≠ v := fun htv => hi (h i (Or.inl htv))
    simp [f, ht]
  · apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hh : G.head i ≠ v := fun hhv => hi (h i (Or.inr hhv))
    simp [g, hh]

/-- Removing the only edge of the singleton cut leaves zero divergence
at the old pole, even if loops are present. -/
theorem Network.divergence_erase_singleton_cut (a : V) (e : E)
    (hc : G.cutEdges {a} = {e}) (u : V → ℝ) :
    (G.restrictEdges (Finset.univ.erase e)).divergence u a = 0 := by
  unfold Network.divergence
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i _
  have hn : i.val ∉ G.cutEdges {a} := by
    rw [hc, Finset.mem_singleton]
    exact (Finset.mem_erase.mp i.property).1
  simp only [G.mem_cutEdges, not_not, Set.mem_singleton_iff] at hn
  change (if G.tail i.val = a then G.current u i.val else 0) =
    (if G.head i.val = a then G.current u i.val else 0)
  by_cases ht : G.tail i.val = a
  · rw [ite_eq_left ht, ite_eq_left (hn.mp ht)]
  · rw [ite_eq_right ht, ite_eq_right (mt hn.mpr ht)]

/-- Move a pole to its unique neighbor. Harmonicity holds away from the new
pair, including at the former pole if it is now an interior vertex. -/
theorem Network.harmonic_erase_pole_edge (a b x : V) (u : V → ℝ) (e : E)
    (hc : G.cutEdges {a} = {e}) (he : G.edgePair e = s(a, x))
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0) :
    ∀ v : V, v ∉ ({x, b} : Set V) →
      (G.restrictEdges (Finset.univ.erase e)).divergence u v = 0 := by
  intro v hv
  by_cases ha : v = a
  · rw [ha]
    exact G.divergence_erase_singleton_cut a e hc u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  have hx : v ≠ x := fun h => hv (Or.inl h)
  have hb : v ≠ b := fun h => hv (Or.inr h)
  have hkeep : ∀ i, G.tail i = v ∨ G.head i = v → i ∈ Finset.univ.erase e := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    subst i
    unfold Network.edgePair at he
    rcases Sym2.eq_iff.mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
      rw [ht, hh] at hi <;> grind
  rw [G.divergence_restrictEdges_of_incident _ u v hkeep]
  exact hu v (by simp [ha, hb])

variable [Fintype V]

/-- A nonzero edge current rules out equal boundary values at the two poles. -/
theorem Network.pole_values_ne_of_current_ne_zero (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (e : E) (hne : G.current u e ≠ 0) : u a ≠ u b := by
  intro hab
  have hb : ∀ v ∈ ({a, b} : Set V), u a = u v := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h
    · rw [h]
    · rw [h]
      exact hab
  have hz : ∀ v : V, v ∉ ({a, b} : Set V) →
      G.divergence (fun _ => u a) v = 0 := by
    intro v _
    simp [Network.divergence, Network.current]
  have h := G.current_eq_of_harmonic_boundary {a, b} u (fun _ => u a) hb hu hz e
  apply hne
  rw [← h]
  exact sub_self _

/-- After removing a leaf edge from a network of order at least two with
nonzero currents, the new poles have distinct potentials. -/
theorem Network.pole_values_ne_after_erase (a b x : V) (u : V → ℝ) (e : E)
    (hc : G.cutEdges {a} = {e}) (he : G.edgePair e = s(a, x))
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0) (hm : 1 < Fintype.card E) :
    u x ≠ u b := by
  have hpos : 0 < (Finset.univ.erase e).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact (G.restrictEdges (Finset.univ.erase e)).pole_values_ne_of_current_ne_zero
    x b u (G.harmonic_erase_pole_edge a b x u e hc he hu) ⟨i, hi⟩ (hnz i)

/-- Electrical leaf reduction. The edge count decreases by one. The new
network lives on the same vertex type, possibly with isolated vertices. -/
theorem Network.exists_restriction_of_pole_degree_one
    (hl : ∀ i, G.tail i ≠ G.head i) (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hm : 1 < Fintype.card E) (hd : (G.simpleSupport hl).degree a = 1) :
    ∃ (x : V) (S : Finset E), x ≠ b ∧ u x ≠ u b ∧ S.card + 1 = Fintype.card E ∧
      (∀ v : V, v ∉ ({x, b} : Set V) → (G.restrictEdges S).divergence u v = 0) ∧
      (∀ i, (G.restrictEdges S).current u i ≠ 0) ∧
      Function.Injective (fun i => |(G.restrictEdges S).current u i|) := by
  have hc := (G.card_singleton_cut_eq_degree hl
    (G.edgePair_injective_of_abs_current hi) a).trans hd
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
  have hmem : e ∈ G.cutEdges {a} := by simp [he]
  have hx : ∃ x : V, G.edgePair e = s(a, x) := by
    rcases (G.mem_singleton_cut_iff hl a e).mp hmem with ht | hh
    · refine ⟨G.head e, ?_⟩
      unfold Network.edgePair
      rw [ht]
    · refine ⟨G.tail e, ?_⟩
      unfold Network.edgePair
      rw [hh]
      exact Sym2.eq_swap
  obtain ⟨x, hpair⟩ := hx
  have hne := G.pole_values_ne_after_erase a b x u e he hpair hu hnz hm
  refine ⟨x, Finset.univ.erase e, fun h => hne (congrArg u h), hne, ?_,
    G.harmonic_erase_pole_edge a b x u e he hpair hu, fun i => hnz i.val,
    G.abs_current_injective_restrictEdges _ u hi⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
  omega

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.abs_current_injective_restrictEdges
#print axioms Theorie.Reseaux.Network.divergence_restrictEdges_of_incident
#print axioms Theorie.Reseaux.Network.divergence_erase_singleton_cut
#print axioms Theorie.Reseaux.Network.harmonic_erase_pole_edge
#print axioms Theorie.Reseaux.Network.pole_values_ne_of_current_ne_zero
#print axioms Theorie.Reseaux.Network.pole_values_ne_after_erase
#print axioms Theorie.Reseaux.Network.exists_restriction_of_pole_degree_one
