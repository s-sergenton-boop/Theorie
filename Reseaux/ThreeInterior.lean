import Reseaux.TwinSymmetry

/-! # Necessary adjacencies with three active interior vertices -/

open scoped Classical

namespace Theorie.Reseaux
variable {V : Type*} [Fintype V]

/-- Classify an incident vertex, allowing arbitrary isolated vertices. -/
theorem support_cases_three (H : SimpleGraph V) (a b x y z : V)
    (hs : activeInterior H a b = {x, y, z}) (v : V) (hv : v ∈ H.support) :
    v = a ∨ v = b ∨ v = x ∨ v = y ∨ v = z := by
  by_cases ha : v = a
  · exact Or.inl ha
  by_cases hb : v = b
  · exact Or.inr (Or.inl hb)
  have hm := (mem_activeInterior H a b v).mpr ⟨hv, by simp [ha, hb]⟩
  rw [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
  exact Or.inr (Or.inr hm)

/-- Three candidates suffice to determine the entire neighborhood. -/
theorem neighbors_of_three_candidates (H : SimpleGraph V) (x p q r : V)
    (hd : 3 ≤ H.degree x)
    (hc : ∀ v, H.Adj x v → v = p ∨ v = q ∨ v = r) :
    H.neighborFinset x = {p, q, r} := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact hc v ((H.mem_neighborFinset x v).mp hv)
  · rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_three.trans hd

/-- Each interior vertex of degree at least three meets a pole. -/
theorem adj_pole_of_three_interior (H : SimpleGraph V) (a b x y z : V)
    (hs : activeInterior H a b = {x, y, z}) (hd : 3 ≤ H.degree x) :
    H.Adj x a ∨ H.Adj x b := by
  by_cases ha : H.Adj x a
  · exact Or.inl ha
  right
  have hn : H.neighborFinset x = {b, y, z} := by
    apply neighbors_of_three_candidates H x b y z hd
    intro v hv
    have hc := support_cases_three H a b x y z hs v hv.mem_support_right
    have hva : v ≠ a := fun e => ha (e ▸ hv)
    rcases hc.resolve_left hva with hb | ht
    · exact Or.inl hb
    exact Or.inr (ht.resolve_left hv.ne.symm)
  rw [← H.mem_neighborFinset, hn]
  simp

universe w
variable {E : Type w} [Fintype E] (G : Network V E)
    (hl : ∀ i, G.tail i ≠ G.head i)

theorem Network.degree_of_activeInterior (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (x : V) (hx : x ∈ activeInterior (G.simpleSupport hl) a b) :
    3 ≤ (G.simpleSupport hl).degree x := by
  have h := (mem_activeInterior (G.simpleSupport hl) a b x).mp hx
  exact G.three_le_degree_of_mem_support hl u hnz hi x h.1 (hu x h.2)

/-- A missing interior edge would give two nonadjacent twins. -/
theorem Network.adj_of_three_interior (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (x y z : V) (hs : activeInterior (G.simpleSupport hl) a b = {x, y, z})
    (hxy : x ≠ y) : (G.simpleSupport hl).Adj x y := by
  let H := G.simpleSupport hl
  change activeInterior H a b = {x, y, z} at hs
  have mx : x ∈ activeInterior H a b := by rw [hs]; simp
  have my : y ∈ activeInterior H a b := by rw [hs]; simp
  have hx := (mem_activeInterior H a b x).mp mx
  have hy := (mem_activeInterior H a b y).mp my
  have hd := G.degree_of_activeInterior hl a b u hu hnz hi
  change H.Adj x y
  by_contra hn
  have nx : H.neighborFinset x = {a, b, z} := by
    apply neighbors_of_three_candidates H x a b z (hd x mx)
    intro v hv
    have hc := support_cases_three H a b x y z hs v hv.mem_support_right
    have hny : v ≠ y := fun e => hn (e ▸ hv)
    rcases hc with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr ((h.resolve_left hv.ne.symm).resolve_left hny))
  have ny : H.neighborFinset y = {a, b, z} := by
    apply neighbors_of_three_candidates H y a b z (hd y my)
    intro v hv
    have hc := support_cases_three H a b x y z hs v hv.mem_support_right
    have hnx : v ≠ x := fun e => hn ((H.adj_comm y x).mp (e ▸ hv))
    rcases hc with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr ((h.resolve_left hnx).resolve_left hv.ne.symm))
  have ht (v : V) (_ : v ≠ x) (_ : v ≠ y) : H.Adj x v ↔ H.Adj y v := by
    rw [← H.mem_neighborFinset x v, ← H.mem_neighborFinset y v, nx, ny]
  have hax : H.Adj x a := by
    rw [← H.mem_neighborFinset, nx]
    simp
  have hay : a ≠ y := fun h => hy.2 (by simp [h])
  exact hxy (G.eq_of_interior_twins hl a b u hu hi x y hx.2 hy.2 ht a hay hax)

/-- The three vertices of the interior triangle have pairwise distinct
incidences with the poles. -/
theorem Network.distinct_pole_adjacencies (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (x y z : V) (hs : activeInterior (G.simpleSupport hl) a b = {x, y, z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    let H := G.simpleSupport hl
    ¬ ((H.Adj x a ↔ H.Adj y a) ∧ (H.Adj x b ↔ H.Adj y b)) := by
  let H := G.simpleSupport hl
  change activeInterior H a b = {x, y, z} at hs
  change ¬ ((H.Adj x a ↔ H.Adj y a) ∧ (H.Adj x b ↔ H.Adj y b))
  rintro ⟨ha, hb⟩
  have hx := (mem_activeInterior H a b x).mp (by rw [hs]; simp)
  have hy := (mem_activeInterior H a b y).mp (by rw [hs]; simp)
  have edge := G.adj_of_three_interior hl a b u hu hnz hi
  have ex : H.Adj x z := by
    refine edge x z y ?_ hxz
    rw [hs]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have ey : H.Adj y z := by
    refine edge y z x ?_ hyz
    rw [hs]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have ht (v : V) (hvx : v ≠ x) (hvy : v ≠ y) : H.Adj x v ↔ H.Adj y v := by
    by_cases hv : v ∈ H.support
    · rcases support_cases_three H a b x y z hs v hv with h | h | h | h | h
      · subst v
        exact ha
      · subst v
        exact hb
      · exact (hvx h).elim
      · exact (hvy h).elim
      · subst v
        exact iff_of_true ex ey
    exact iff_of_false (fun h => hv h.mem_support_right) (fun h => hv h.mem_support_right)
  exact hxy (G.eq_of_interior_twins hl a b u hu hi x y hx.2 hy.2 ht z hyz.symm ex)

end Theorie.Reseaux

#print axioms Theorie.Reseaux.support_cases_three
#print axioms Theorie.Reseaux.neighbors_of_three_candidates
#print axioms Theorie.Reseaux.adj_pole_of_three_interior
#print axioms Theorie.Reseaux.Network.degree_of_activeInterior
#print axioms Theorie.Reseaux.Network.adj_of_three_interior
#print axioms Theorie.Reseaux.Network.distinct_pole_adjacencies
