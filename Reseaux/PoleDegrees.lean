import Reseaux.LeafReduction

/-! # Interior vertices and pole degrees without global connectivity

The support of a simple graph consists of its non-isolated vertices.
Restricting the edge set may introduce isolated vertices.
-/

open scoped Classical
namespace Theorie.Reseaux
universe w
variable {V : Type*} {E : Type w} (G : Network V E)
    (hl : ∀ i, G.tail i ≠ G.head i)
    [Fintype E]

/-- At least two distinct unordered edges force a non-isolated vertex
outside any prescribed pair. -/
theorem Network.exists_interior_mem_support (hi : Function.Injective G.edgePair)
    (a b : V) (hm : 1 < Fintype.card E) :
    ∃ v ∈ (G.simpleSupport hl).support, v ∉ ({a, b} : Set V) := by
  by_contra h
  have hs : ∀ v ∈ (G.simpleSupport hl).support, v = a ∨ v = b := by
    intro v hv
    by_contra hn
    exact h ⟨v, hv, by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hn⟩
  have hp (i : E) : G.edgePair i = s(a, b) := by
    have hadj : (G.simpleSupport hl).Adj (G.tail i) (G.head i) := Or.inl ⟨i, rfl, rfl⟩
    have ht := hs (G.tail i) hadj.mem_support_left
    have hh := hs (G.head i) hadj.mem_support_right
    unfold Network.edgePair
    apply Sym2.eq_iff.mpr
    have hne := hl i
    grind
  have hc : (Finset.univ : Finset E).card ≤ 1 :=
    Finset.card_le_one.mpr (fun i _ j _ => hi ((hp i).trans (hp j).symm))
  rw [Finset.card_univ] at hc
  exact (not_le_of_gt hm) hc

variable [Fintype V]

/-- Kirchhoff's law gives a degree bound only at active interior vertices. -/
theorem Network.three_le_degree_of_mem_support (u : V → ℝ)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (v : V) (hv : v ∈ (G.simpleSupport hl).support) (hd : G.divergence u v = 0) :
    3 ≤ (G.simpleSupport hl).degree v := by
  have hc := G.card_singleton_cut_eq_degree hl (G.edgePair_injective_of_abs_current hi) v
  have hp : 0 < (G.simpleSupport hl).degree v :=
    (SimpleGraph.degree_pos_iff_mem_support _ _).mpr hv
  rw [← hc] at hp ⊢
  refine G.three_le_card_cutEdges_of_flow (j := G.current u) ?_
    (Finset.card_pos.mp hp) (fun i _ => hnz i) hi.injOn
  rw [G.incidence_current_divergence]
  intro x hx
  have he : x = v := hx
  rw [he]
  exact hd

/-- Two edges are impossible, even in the presence of isolated vertices. -/
theorem Network.three_le_card_of_one_lt (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hm : 1 < Fintype.card E) : 3 ≤ Fintype.card E := by
  have hloop := G.loopless_of_current_ne_zero hnz
  have hinj := G.edgePair_injective_of_abs_current hi
  obtain ⟨v, hv, hne⟩ := G.exists_interior_mem_support hloop hinj a b hm
  have hd := G.three_le_degree_of_mem_support hloop u hnz hi v hv (hu v hne)
  rw [← G.card_singleton_cut_eq_degree hloop hinj v] at hd
  exact hd.trans (Finset.card_le_univ _)

/-- If there is a nonzero current then the first pole has nonzero divergence. -/
theorem Network.pole_divergence_ne_zero (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (i : E) (hne : G.current u i ≠ 0) : G.divergence u a ≠ 0 := by
  intro hz
  have hsingle : ∀ v : V, v ∉ ({b, b} : Set V) → G.divergence u v = 0 := by
    intro v hv
    by_cases h : v = a
    · rw [h]
      exact hz
    · apply hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
      exact fun he => hv (Or.inr (he.resolve_left h))
  exact G.pole_values_ne_of_current_ne_zero b b u hsingle i hne rfl

/-- Either the first pole has degree at least two or a strictly smaller
nontrivial restriction exists with the same current constraints. -/
theorem Network.two_le_pole_degree_or_restrict (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hm : 1 < Fintype.card E) :
    2 ≤ (G.simpleSupport hl).degree a ∨
    ∃ (x : V) (S : Finset E), x ≠ b ∧ 1 < S.card ∧ S.card + 1 = Fintype.card E ∧
      (∀ v : V, v ∉ ({x, b} : Set V) → (G.restrictEdges S).divergence u v = 0) ∧
      (∀ i, (G.restrictEdges S).current u i ≠ 0) ∧
      Function.Injective (fun i => |(G.restrictEdges S).current u i|) := by
  have h3 := G.three_le_card_of_one_lt a b u hu hnz hi hm
  have hp : 0 < (G.simpleSupport hl).degree a := by
    obtain ⟨i, _⟩ := Finset.card_pos.mp
      (show 0 < (Finset.univ : Finset E).card by rw [Finset.card_univ]; omega)
    have hd := G.pole_divergence_ne_zero a b u hu i (hnz i)
    by_contra h
    have hz : (G.simpleSupport hl).degree a = 0 := by omega
    have hempty : (G.simpleSupport hl).neighborFinset a = ∅ :=
      Finset.card_eq_zero.mp hz
    apply hd
    rw [G.divergence_eq_sum_neighbors hl (G.edgePair_injective_of_abs_current hi),
      hempty, Finset.sum_empty]
  by_cases h : 2 ≤ (G.simpleSupport hl).degree a
  · exact Or.inl h
  have hd : (G.simpleSupport hl).degree a = 1 := by omega
  obtain ⟨x, S, hx, _, hc, hh, hn, hin⟩ :=
    G.exists_restriction_of_pole_degree_one hl a b u hu hnz hi hm hd
  exact Or.inr ⟨x, S, hx, by omega, hc, hh, hn, hin⟩

/-- For lower bounds we may minimize the number of edges at fixed potential
and vertex type. Both poles then have degree at least two. This statement
does not assert that the minimizer is an induced subgraph of the input. -/
theorem Network.exists_network_with_pole_degrees_ge_two (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hm : 1 < Fintype.card E) :
    ∃ (I : Type w) (_inst : Fintype I) (K : Network V I) (x y : V)
      (hloop : ∀ i, K.tail i ≠ K.head i),
      x ≠ y ∧ 1 < Fintype.card I ∧ Fintype.card I ≤ Fintype.card E ∧
      (∀ v : V, v ∉ ({x, y} : Set V) → K.divergence u v = 0) ∧
      (∀ i, K.current u i ≠ 0) ∧ Function.Injective (fun i => |K.current u i|) ∧
      2 ≤ (K.simpleSupport hloop).degree x ∧ 2 ≤ (K.simpleSupport hloop).degree y := by
  let P (n : ℕ) : Prop :=
    ∃ (I : Type w) (_inst : Fintype I) (K : Network V I) (x y : V),
      Fintype.card I = n ∧ 1 < n ∧
      (∀ v : V, v ∉ ({x, y} : Set V) → K.divergence u v = 0) ∧
      (∀ i, K.current u i ≠ 0) ∧ Function.Injective (fun i => |K.current u i|)
  have hstart : P (Fintype.card E) := ⟨E, inferInstance, G, a, b, rfl, hm, hu, hnz, hi⟩
  have hex : ∃ n, P n := ⟨_, hstart⟩
  have hle := Nat.find_min' hex hstart
  obtain ⟨I, inst, K, x, y, hc, hgt, hv, hn, hin⟩ := Nat.find_spec hex
  have hsize : 1 < Fintype.card I := by rw [hc]; exact hgt
  have hloop := K.loopless_of_current_ne_zero hn
  have hdeg (p q : V)
      (hh : ∀ v : V, v ∉ ({p, q} : Set V) → K.divergence u v = 0) :
      2 ≤ (K.simpleSupport hloop).degree p := by
    rcases K.two_le_pole_degree_or_restrict hloop p q u hh hn hin hsize with
      hd | ⟨z, S, _, hs, hcard, hhar, hnz', hi'⟩
    · exact hd
    · have hsmall : P S.card :=
        ⟨↥S, inferInstance, K.restrictEdges S, z, q, Fintype.card_coe S, hs, hhar, hnz', hi'⟩
      have hmin := Nat.find_min' hex hsmall
      omega
  have hyx : ∀ v : V, v ∉ ({y, x} : Set V) → K.divergence u v = 0 := by
    intro v h
    apply hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact fun h' => h (Or.symm h')
  obtain ⟨i, _⟩ := Finset.card_pos.mp
    (show 0 < (Finset.univ : Finset I).card by rw [Finset.card_univ]; omega)
  have hxy := K.pole_values_ne_of_current_ne_zero x y u hv i (hn i)
  exact ⟨I, inst, K, x, y, hloop, fun h => hxy (congrArg u h), hsize,
    hc.le.trans hle, hv, hn, hin, hdeg x y hv, hdeg y x hyx⟩

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.exists_interior_mem_support
#print axioms Theorie.Reseaux.Network.three_le_degree_of_mem_support
#print axioms Theorie.Reseaux.Network.three_le_card_of_one_lt
#print axioms Theorie.Reseaux.Network.pole_divergence_ne_zero
#print axioms Theorie.Reseaux.Network.two_le_pole_degree_or_restrict
#print axioms Theorie.Reseaux.Network.exists_network_with_pole_degrees_ge_two
