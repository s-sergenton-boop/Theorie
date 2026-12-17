import Reseaux.TwinSymmetry

/-! # Simultaneous transposition of two disjoint vertex pairs -/

open scoped Classical

namespace Theorie.Reseaux
variable {V : Type*}

theorem doubleSwap_row (H : SimpleGraph V) (e : V ≃ V) (a b x y : V)
    (ea : e a = b) (eb : e b = a) (ex : e x = y) (ey : e y = x)
    (hax : H.Adj a x ↔ H.Adj b y) (hay : H.Adj a y ↔ H.Adj b x)
    (hout : ∀ z, z ≠ a → z ≠ b → z ≠ x → z ≠ y →
      e z = z ∧ (H.Adj a z ↔ H.Adj b z)) (w : V) :
    H.Adj (e a) (e w) ↔ H.Adj a w := by
  rw [ea]
  by_cases wa : w = a
  · subst w
    rw [ea]
    exact iff_of_false (H.loopless.irrefl b) (H.loopless.irrefl a)
  by_cases wb : w = b
  · subst w
    rw [eb]
    exact H.adj_comm b a
  by_cases wx : w = x
  · subst w
    rw [ex]
    exact hax.symm
  by_cases wy : w = y
  · subst w
    rw [ey]
    exact hay.symm
  obtain ⟨ew, hw⟩ := hout w wa wb wx wy
  rw [ew]
  exact hw.symm

/-- Two disjoint pairs can be exchanged simultaneously if the cross
adjacencies match and each pair agrees on every outside vertex.
Neither of the two internal adjacencies is constrained. -/
theorem exists_doubleSwap_iso (H : SimpleGraph V) (a b x y : V)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hax : H.Adj a x ↔ H.Adj b y) (hay : H.Adj a y ↔ H.Adj b x)
    (hout : ∀ z, z ≠ a → z ≠ b → z ≠ x → z ≠ y →
      (H.Adj a z ↔ H.Adj b z) ∧ (H.Adj x z ↔ H.Adj y z)) :
    ∃ σ : H ≃g H, σ a = b ∧ σ b = a ∧ σ x = y ∧ σ y = x ∧
      ∀ z, z ≠ a → z ≠ b → z ≠ x → z ≠ y → σ z = z := by
  let e := (Equiv.swap a b).trans (Equiv.swap x y)
  have ea : e a = b := by
    change Equiv.swap x y (Equiv.swap a b a) = b
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxb.symm hyb.symm]
  have eb : e b = a := by
    change Equiv.swap x y (Equiv.swap a b b) = a
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa.symm hya.symm]
  have ex : e x = y := by
    change Equiv.swap x y (Equiv.swap a b x) = y
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_left]
  have ey : e y = x := by
    change Equiv.swap x y (Equiv.swap a b y) = x
    rw [Equiv.swap_apply_of_ne_of_ne hya hyb, Equiv.swap_apply_right]
  have fixedOutside (z : V) (za : z ≠ a) (zb : z ≠ b) (zx : z ≠ x) (zy : z ≠ y) :
      e z = z := by
    change Equiv.swap x y (Equiv.swap a b z) = z
    rw [Equiv.swap_apply_of_ne_of_ne za zb, Equiv.swap_apply_of_ne_of_ne zx zy]
  have hxa' : H.Adj x a ↔ H.Adj y b :=
    (H.adj_comm x a).trans (hax.trans (H.adj_comm b y))
  have hxb' : H.Adj x b ↔ H.Adj y a :=
    (H.adj_comm x b).trans (hay.symm.trans (H.adj_comm a y))
  have ra := doubleSwap_row H e a b x y ea eb ex ey hax hay
    (fun z i j k l => ⟨fixedOutside z i j k l, (hout z i j k l).1⟩)
  have rb := doubleSwap_row H e b a x y eb ea ex ey hay.symm hax.symm
    (fun z j i k l => ⟨fixedOutside z i j k l, (hout z i j k l).1.symm⟩)
  have rx := doubleSwap_row H e x y a b ex ey ea eb hxa' hxb'
    (fun z k l i j => ⟨fixedOutside z i j k l, (hout z i j k l).2⟩)
  have ry := doubleSwap_row H e y x a b ey ex ea eb hxb'.symm hxa'.symm
    (fun z l k i j => ⟨fixedOutside z i j k l, (hout z i j k l).2.symm⟩)
  have preserve (v w : V) : H.Adj (e v) (e w) ↔ H.Adj v w := by
    by_cases va : v = a
    · subst v
      exact ra w
    by_cases vb : v = b
    · subst v
      exact rb w
    by_cases vx : v = x
    · subst v
      exact rx w
    by_cases vy : v = y
    · subst v
      exact ry w
    rw [H.adj_comm (e v) (e w), H.adj_comm v w]
    by_cases wa : w = a
    · subst w
      exact ra v
    by_cases wb : w = b
    · subst w
      exact rb v
    by_cases wx : w = x
    · subst w
      exact rx v
    by_cases wy : w = y
    · subst w
      exact ry v
    rw [fixedOutside v va vb vx vy, fixedOutside w wa wb wx wy]
  let σ : H ≃g H := {
    toEquiv := e
    map_rel_iff' := by
      intro v w
      exact preserve v w }
  exact ⟨σ, ea, eb, ex, ey, fixedOutside⟩

universe w
variable {E : Type w} [Fintype V] [Fintype E] (G : Network V E)
    (hl : ∀ i, G.tail i ≠ G.head i)

/-- Exchanging the poles and an interior pair cannot carry one
pole-interior edge to a different one under edge rigidity. -/
theorem Network.no_pole_doubleSwap (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hab : a ≠ b) (x y : V)
    (hx : x ∉ ({a, b} : Set V)) (hy : y ∉ ({a, b} : Set V))
    (hax : (G.simpleSupport hl).Adj a x) (hby : (G.simpleSupport hl).Adj b y)
    (hc : (G.simpleSupport hl).Adj a y ↔ (G.simpleSupport hl).Adj b x)
    (hout : ∀ z, z ≠ a → z ≠ b → z ≠ x → z ≠ y →
      ((G.simpleSupport hl).Adj a z ↔ (G.simpleSupport hl).Adj b z) ∧
      ((G.simpleSupport hl).Adj x z ↔ (G.simpleSupport hl).Adj y z)) : False := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  obtain ⟨σ, ea, eb, ex, _, _⟩ := exists_doubleSwap_iso (G.simpleSupport hl) a b x y
    (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
    (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h)) (iff_of_true hax hby) hc hout
  have he := G.adj_pair_fixed hl σ a b u hu hi (Or.inr ⟨ea, eb⟩) a x hax
  rw [ea, ex] at he
  rcases Sym2.eq_iff.mp he with h | h
  · exact hab h.1.symm
  · exact hx (Or.inr h.1.symm)

end Theorie.Reseaux

#print axioms Theorie.Reseaux.doubleSwap_row
#print axioms Theorie.Reseaux.exists_doubleSwap_iso
#print axioms Theorie.Reseaux.Network.no_pole_doubleSwap
