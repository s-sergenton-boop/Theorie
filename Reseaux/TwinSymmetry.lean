import Reseaux.InteriorCount

/-! # Transpositions of twins and the two-interior-vertex case -/

open scoped Classical

namespace Theorie.Reseaux
variable {V : Type*}

/-- Adjacency outside a pair determines whether exchanging the two vertices
preserves the graph. The pair itself may or may not be an edge. -/
theorem swap_adj_of_twins (H : SimpleGraph V) (x y : V)
    (ht : ∀ z, z ≠ x → z ≠ y → (H.Adj x z ↔ H.Adj y z)) (v w : V) :
    H.Adj (Equiv.swap x y v) (Equiv.swap x y w) ↔ H.Adj v w := by
  by_cases hvx : v = x
  · subst v
    rw [Equiv.swap_apply_left]
    by_cases hwx : w = x
    · subst w
      rw [Equiv.swap_apply_left]
      exact iff_of_false (H.loopless.irrefl y) (H.loopless.irrefl x)
    by_cases hwy : w = y
    · subst w
      rw [Equiv.swap_apply_right]
      exact H.adj_comm y x
    rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]
    exact (ht w hwx hwy).symm
  by_cases hvy : v = y
  · subst v
    rw [Equiv.swap_apply_right]
    by_cases hwx : w = x
    · subst w
      rw [Equiv.swap_apply_left]
      exact H.adj_comm x y
    by_cases hwy : w = y
    · subst w
      rw [Equiv.swap_apply_right]
      exact iff_of_false (H.loopless.irrefl x) (H.loopless.irrefl y)
    rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]
    exact ht w hwx hwy
  rw [Equiv.swap_apply_of_ne_of_ne hvx hvy]
  by_cases hwx : w = x
  · subst w
    rw [Equiv.swap_apply_left, H.adj_comm v y, H.adj_comm v x]
    exact (ht v hvx hvy).symm
  by_cases hwy : w = y
  · subst w
    rw [Equiv.swap_apply_right, H.adj_comm v x, H.adj_comm v y]
    exact ht v hvx hvy
  rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]

/-- The transposition fixes every vertex outside the given pair. -/
noncomputable def twinSwap (H : SimpleGraph V) (x y : V)
    (ht : ∀ z, z ≠ x → z ≠ y → (H.Adj x z ↔ H.Adj y z)) : H ≃g H where
  toEquiv := Equiv.swap x y
  map_rel_iff' := by
    intro v w
    exact swap_adj_of_twins H x y ht v w

variable [Fintype V]

/-- If the only active interior vertices are x and y, degree at least
three forces x to be adjacent to both poles and to y. -/
theorem neighbors_of_two_interior (H : SimpleGraph V) (a b x y : V)
    (hs : activeInterior H a b = {x, y}) (hd : 3 ≤ H.degree x) :
    H.neighborFinset x = {a, b, y} := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    have hadj := (H.mem_neighborFinset x z).mp hz
    by_cases ha : z = a
    · simp [ha]
    by_cases hb : z = b
    · simp [hb]
    have hm := (mem_activeInterior H a b z).mpr
      ⟨hadj.mem_support_right, by simp [ha, hb]⟩
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at hm
    have hy := hm.resolve_left hadj.ne.symm
    simp [hy]
  · rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_three.trans hd

universe w
variable {E : Type w} [Fintype E] (G : Network V E)
    (hl : ∀ i, G.tail i ≠ G.head i)

/-- Edge rigidity expressed on adjacent vertices rather than indexed edges. -/
theorem Network.adj_pair_fixed (σ : G.simpleSupport hl ≃g G.simpleSupport hl)
    (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hp : (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a))
    (x z : V) (hxz : (G.simpleSupport hl).Adj x z) :
    s(σ x, σ z) = s(x, z) := by
  have hf := G.edgePair_fixed_of_supportIso hl σ a b u hu hi hp
  change G.Adj x z at hxz
  rcases hxz with ⟨i, ht, hh⟩ | ⟨i, ht, hh⟩
  · rw [← ht, ← hh]
    exact hf i
  · rw [← ht, ← hh]
    exact Sym2.eq_swap.trans ((hf i).trans Sym2.eq_swap)

/-- Two interior twins with a neighbor outside the pair must coincide. -/
theorem Network.eq_of_interior_twins (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (x y : V) (hx : x ∉ ({a, b} : Set V)) (hy : y ∉ ({a, b} : Set V))
    (ht : ∀ z, z ≠ x → z ≠ y →
      ((G.simpleSupport hl).Adj x z ↔ (G.simpleSupport hl).Adj y z))
    (z : V) (hzy : z ≠ y) (hxz : (G.simpleSupport hl).Adj x z) : x = y := by
  let σ := twinSwap (G.simpleSupport hl) x y ht
  have hfix (v : V) (hvx : v ≠ x) (hvy : v ≠ y) : σ v = v :=
    Equiv.swap_apply_of_ne_of_ne hvx hvy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  have ha := hfix a (fun h => hx (Or.inl h.symm)) (fun h => hy (Or.inl h.symm))
  have hb := hfix b (fun h => hx (Or.inr h.symm)) (fun h => hy (Or.inr h.symm))
  have he := G.adj_pair_fixed hl σ a b u hu hi (Or.inl ⟨ha, hb⟩) x z hxz
  have hswap : σ x = y := Equiv.swap_apply_left x y
  rw [hswap, hfix z hxz.ne.symm hzy] at he
  rcases Sym2.eq_iff.mp he with h | h
  · exact h.1.symm
  · exact (hzy h.1.symm).elim

/-- Only two non-isolated interior vertices would give a forbidden swap. -/
theorem Network.card_activeInterior_ne_two (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|)) :
    (activeInterior (G.simpleSupport hl) a b).card ≠ 2 := by
  let H := G.simpleSupport hl
  intro hc
  change (activeInterior H a b).card = 2 at hc
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hc
  have hx := (mem_activeInterior H a b x).mp (by rw [hs]; simp)
  have hy := (mem_activeInterior H a b y).mp (by rw [hs]; simp)
  have dx := G.three_le_degree_of_mem_support hl u hnz hi x hx.1 (hu x hx.2)
  have dy := G.three_le_degree_of_mem_support hl u hnz hi y hy.1 (hu y hy.2)
  have nx := neighbors_of_two_interior H a b x y hs dx
  have hrev : activeInterior H a b = {y, x} := by
    rw [hs]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_comm
  have ny := neighbors_of_two_interior H a b y x hrev dy
  have ht (z : V) (hzx : z ≠ x) (hzy : z ≠ y) : H.Adj x z ↔ H.Adj y z := by
    rw [← H.mem_neighborFinset x z, ← H.mem_neighborFinset y z, nx, ny]
    simp [hzx, hzy]
  have hax : H.Adj x a := by
    rw [← H.mem_neighborFinset, nx]
    simp
  have hay : a ≠ y := fun h => hy.2 (by simp [h])
  exact hxy (G.eq_of_interior_twins hl a b u hu hi x y hx.2 hy.2 ht a hay hax)

/-- The reduced network has at least three interior vertices and seven edges. -/
theorem Network.seven_le_card_of_one_lt (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hm : 1 < Fintype.card E) : 7 ≤ Fintype.card E := by
  obtain ⟨I, inst, K, x, y, hloop, hxy, hsize, hle, hv, hn, hin, hx, hy⟩ :=
    G.exists_network_with_pole_degrees_ge_two a b u hu hnz hi hm
  obtain ⟨hlow, hbound, _⟩ :=
    K.activeInterior_bounds hloop x y u hxy hv hn hin hsize hx hy
  have hne := K.card_activeInterior_ne_two hloop x y u hv hn hin
  omega

end Theorie.Reseaux

#print axioms Theorie.Reseaux.swap_adj_of_twins
#print axioms Theorie.Reseaux.twinSwap
#print axioms Theorie.Reseaux.neighbors_of_two_interior
#print axioms Theorie.Reseaux.Network.adj_pair_fixed
#print axioms Theorie.Reseaux.Network.eq_of_interior_twins
#print axioms Theorie.Reseaux.Network.card_activeInterior_ne_two
#print axioms Theorie.Reseaux.Network.seven_le_card_of_one_lt
