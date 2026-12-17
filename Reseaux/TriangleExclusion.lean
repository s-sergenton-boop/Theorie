import Reseaux.ThreeInterior
import Reseaux.DoubleSwap

/-! # Three active interior vertices are impossible -/

open scoped Classical

namespace Theorie.Reseaux
variable {V : Type*}

/-- Three distinct nonempty incidence patterns on two poles can be
ordered as first only, second only, both. -/
theorem order_three_patterns (P Q : V → Prop) (x y z : V)
    (hx : P x ∨ Q x) (hy : P y ∨ Q y) (hz : P z ∨ Q z)
    (hxy : ¬ ((P x ↔ P y) ∧ (Q x ↔ Q y)))
    (hxz : ¬ ((P x ↔ P z) ∧ (Q x ↔ Q z)))
    (hyz : ¬ ((P y ↔ P z) ∧ (Q y ↔ Q z))) :
    ∃ p q r : V, ({x, y, z} : Finset V) = {p, q, r} ∧
      (P p ∧ ¬ Q p) ∧ (¬ P q ∧ Q q) ∧ (P r ∧ Q r) := by
  have cases3 (v : V) (h : P v ∨ Q v) :
      (P v ∧ ¬ Q v) ∨ (¬ P v ∧ Q v) ∨ (P v ∧ Q v) := by
    by_cases hP : P v
    · by_cases hQ : Q v
      · exact Or.inr (Or.inr ⟨hP, hQ⟩)
      exact Or.inl ⟨hP, hQ⟩
    exact Or.inr (Or.inl ⟨hP, h.resolve_left hP⟩)
  rcases cases3 x hx with X | X | X <;>
    rcases cases3 y hy with Y | Y | Y <;>
    rcases cases3 z hz with Z | Z | Z
  · exact (hxy ⟨iff_of_true X.1 Y.1, iff_of_false X.2 Y.2⟩).elim
  · exact (hxy ⟨iff_of_true X.1 Y.1, iff_of_false X.2 Y.2⟩).elim
  · exact (hxy ⟨iff_of_true X.1 Y.1, iff_of_false X.2 Y.2⟩).elim
  · exact (hxz ⟨iff_of_true X.1 Z.1, iff_of_false X.2 Z.2⟩).elim
  · exact (hyz ⟨iff_of_false Y.1 Z.1, iff_of_true Y.2 Z.2⟩).elim
  · exact ⟨x, y, z, rfl, X, Y, Z⟩
  · exact (hxz ⟨iff_of_true X.1 Z.1, iff_of_false X.2 Z.2⟩).elim
  · refine ⟨x, z, y, ?_, X, Z, Y⟩
    clear hx hy hz hxy hxz hyz X Y Z
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact (hyz ⟨iff_of_true Y.1 Z.1, iff_of_true Y.2 Z.2⟩).elim
  · exact (hyz ⟨iff_of_true Y.1 Z.1, iff_of_false Y.2 Z.2⟩).elim
  · exact (hxz ⟨iff_of_false X.1 Z.1, iff_of_true X.2 Z.2⟩).elim
  · refine ⟨y, x, z, ?_, Y, X, Z⟩
    clear hx hy hz hxy hxz hyz X Y Z
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact (hxy ⟨iff_of_false X.1 Y.1, iff_of_true X.2 Y.2⟩).elim
  · exact (hxy ⟨iff_of_false X.1 Y.1, iff_of_true X.2 Y.2⟩).elim
  · exact (hxy ⟨iff_of_false X.1 Y.1, iff_of_true X.2 Y.2⟩).elim
  · refine ⟨z, x, y, ?_, Z, X, Y⟩
    clear hx hy hz hxy hxz hyz X Y Z
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact (hxz ⟨iff_of_false X.1 Z.1, iff_of_true X.2 Z.2⟩).elim
  · exact (hyz ⟨iff_of_true Y.1 Z.1, iff_of_true Y.2 Z.2⟩).elim
  · exact (hyz ⟨iff_of_true Y.1 Z.1, iff_of_false Y.2 Z.2⟩).elim
  · refine ⟨y, z, x, ?_, Y, Z, X⟩
    clear hx hy hz hxy hxz hyz X Y Z
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact (hxz ⟨iff_of_true X.1 Z.1, iff_of_true X.2 Z.2⟩).elim
  · refine ⟨z, y, x, ?_, Z, Y, X⟩
    clear hx hy hz hxy hxz hyz X Y Z
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact (hyz ⟨iff_of_false Y.1 Z.1, iff_of_true Y.2 Z.2⟩).elim
  · exact (hxz ⟨iff_of_true X.1 Z.1, iff_of_true X.2 Z.2⟩).elim
  · exact (hxy ⟨iff_of_true X.1 Y.1, iff_of_true X.2 Y.2⟩).elim
  · exact (hxy ⟨iff_of_true X.1 Y.1, iff_of_true X.2 Y.2⟩).elim
  · exact (hxy ⟨iff_of_true X.1 Y.1, iff_of_true X.2 Y.2⟩).elim

universe w
variable {E : Type w} [Fintype V] [Fintype E] (G : Network V E)
    (hl : ∀ i, G.tail i ≠ G.head i)

/-- The only remaining triangle pattern permits a forbidden double swap. -/
theorem Network.card_activeInterior_ne_three (a b : V) (u : V → ℝ)
    (hab : a ≠ b)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|)) :
    (activeInterior (G.simpleSupport hl) a b).card ≠ 3 := by
  let H := G.simpleSupport hl
  intro hc
  change (activeInterior H a b).card = 3 at hc
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp hc
  have perm (i j k : V) (he : ({x, y, z} : Finset V) = {i, j, k}) :
      activeInterior H a b = {i, j, k} := hs.trans he
  have sxz := perm x z y (by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto)
  have syz := perm y z x (by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto)
  have szx := perm z x y (by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto)
  have touches (i j k : V) (s : activeInterior H a b = {i, j, k}) :
      H.Adj i a ∨ H.Adj i b :=
    adj_pole_of_three_interior H a b i j k s
      (G.degree_of_activeInterior hl a b u hu hnz hi i (by
        change i ∈ activeInterior H a b
        rw [s]
        simp))
  have distinct := G.distinct_pole_adjacencies hl a b u hu hnz hi
  obtain ⟨p, q, r, he, hp, hq, hr⟩ :=
    order_three_patterns (fun v => H.Adj v a) (fun v => H.Adj v b) x y z
      (touches x y z hs) (touches y z x syz) (touches z x y szx)
      (distinct x y z hs hxy hxz hyz) (distinct x z y sxz hxz hxy hyz.symm)
      (distinct y z x syz hyz hxy.symm hxz.symm)
  have sp := perm p q r he
  have mp := (mem_activeInterior H a b p).mp (by rw [sp]; simp)
  have mq := (mem_activeInterior H a b q).mp (by rw [sp]; simp)
  have hpr : p ≠ r := fun e => hp.2 (e.symm ▸ hr.2)
  have hqr : q ≠ r := fun e => hq.1 (e.symm ▸ hr.1)
  have edge := G.adj_of_three_interior hl a b u hu hnz hi
  have ep : H.Adj p r := by
    refine edge p r q ?_ hpr
    change activeInterior H a b = {p, r, q}
    rw [sp]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have eqr : H.Adj q r := by
    refine edge q r p ?_ hqr
    change activeInterior H a b = {q, r, p}
    rw [sp]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine G.no_pole_doubleSwap hl a b u hu hi hab p q mp.2 mq.2
    ((H.adj_comm p a).mp hp.1) ((H.adj_comm q b).mp hq.2)
    (iff_of_false (fun h => hq.1 ((H.adj_comm a q).mp h))
      (fun h => hp.2 ((H.adj_comm b p).mp h))) ?_
  intro v va vb vp vq
  by_cases hv : v ∈ H.support
  · have casesV := support_cases_three H a b p q r sp v hv
    have vr := (((casesV.resolve_left va).resolve_left vb).resolve_left vp).resolve_left vq
    subst v
    exact ⟨iff_of_true ((H.adj_comm r a).mp hr.1) ((H.adj_comm r b).mp hr.2),
      iff_of_true ep eqr⟩
  have noneAdj (i : V) : ¬ H.Adj i v := fun h => hv h.mem_support_right
  exact ⟨iff_of_false (noneAdj a) (noneAdj b), iff_of_false (noneAdj p) (noneAdj q)⟩

/-- The reduced network has at least four interior vertices and eight edges. -/
theorem Network.eight_le_card_of_one_lt (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hm : 1 < Fintype.card E) : 8 ≤ Fintype.card E := by
  obtain ⟨I, inst, K, x, y, hloop, hxy, hsize, hle, hv, hn, hin, hx, hy⟩ :=
    G.exists_network_with_pole_degrees_ge_two a b u hu hnz hi hm
  obtain ⟨hlow, hbound, _⟩ :=
    K.activeInterior_bounds hloop x y u hxy hv hn hin hsize hx hy
  have hne := K.card_activeInterior_ne_two hloop x y u hv hn hin
  have hne3 := K.card_activeInterior_ne_three hloop x y u hxy hv hn hin
  omega

end Theorie.Reseaux

#print axioms Theorie.Reseaux.order_three_patterns
#print axioms Theorie.Reseaux.Network.card_activeInterior_ne_three
#print axioms Theorie.Reseaux.Network.eight_le_card_of_one_lt
