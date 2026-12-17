import Reseaux.FourPoleIncidence

/-! # The nine-edge bound for unit networks -/
open scoped Classical
namespace Theorie.Reseaux
variable {V : Type*}

theorem pair_four_bits (A B C D : Prop)
    (h : (if A then 1 else 0 : ℕ) + (if B then 1 else 0) +
      (if C then 1 else 0) + (if D then 1 else 0) = 2) :
    ((A ↔ B) ∧ (C ↔ D)) ∨ ((A ↔ C) ∧ (B ↔ D)) ∨ ((A ↔ D) ∧ (B ↔ C)) := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> by_cases hd : D <;>
    simp [ha, hb, hc, hd] at h ⊢

theorem same_other_pole {A B C D : Prop}
    (h : (A ∧ ¬ B) ∨ (¬ A ∧ B)) (k : (C ∧ ¬ D) ∨ (¬ C ∧ D)) (e : A ↔ C) :
    B ↔ D := by
  tauto

variable [Fintype V]

theorem outside_four (H : SimpleGraph V) (a b x y z w : V)
    (hs : activeInterior H a b = {x, y, z, w}) (v : V) (hv : v ∈ H.support)
    (va : v ≠ a) (vb : v ≠ b) : v = x ∨ v = y ∨ v = z ∨ v = w := by
  have hm := (mem_activeInterior H a b v).mpr ⟨hv, by simp [va, vb]⟩
  rw [hs] at hm
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

universe uE
variable {E : Type uE} [Fintype E] (G : Network V E)
    (hl : ∀ i, G.tail i ≠ G.head i) (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hi : Function.Injective (fun i => |G.current u i|))

include hu hi

/-- Swap two pairs of interior vertices, keeping both poles fixed. -/
theorem Network.no_interior_doubleSwap (p q r s : V)
    (hs : activeInterior (G.simpleSupport hl) a b = {p, q, r, s})
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (hsp : s ≠ p) (hsq : s ≠ q)
    (hp : (G.simpleSupport hl).Adj a p ∨ (G.simpleSupport hl).Adj b p)
    (pa : (G.simpleSupport hl).Adj a p ↔ (G.simpleSupport hl).Adj a q)
    (pb : (G.simpleSupport hl).Adj b p ↔ (G.simpleSupport hl).Adj b q)
    (ra : (G.simpleSupport hl).Adj a r ↔ (G.simpleSupport hl).Adj a s)
    (rb : (G.simpleSupport hl).Adj b r ↔ (G.simpleSupport hl).Adj b s)
    (pr : (G.simpleSupport hl).Adj p r ↔ (G.simpleSupport hl).Adj q s)
    (ps : (G.simpleSupport hl).Adj p s ↔ (G.simpleSupport hl).Adj q r) : False := by
  let H := G.simpleSupport hl
  change activeInterior H a b = {p, q, r, s} at hs
  have out (v : V) (vp : v ≠ p) (vq : v ≠ q) (vr : v ≠ r) (vs : v ≠ s) :
      (H.Adj p v ↔ H.Adj q v) ∧ (H.Adj r v ↔ H.Adj s v) := by
    rw [H.adj_comm p v, H.adj_comm q v, H.adj_comm r v, H.adj_comm s v]
    by_cases va : v = a
    · subst v
      exact ⟨pa, ra⟩
    by_cases vb : v = b
    · subst v
      exact ⟨pb, rb⟩
    have hn (t : V) : ¬ H.Adj v t := by
      intro h
      have hv := outside_four H a b p q r s hs v h.mem_support_left va vb
      exact vs (((hv.resolve_left vp).resolve_left vq).resolve_left vr)
    exact ⟨iff_of_false (hn p) (hn q), iff_of_false (hn r) (hn s)⟩
  obtain ⟨σ, ep, _, _, _, fixed⟩ :=
    exists_doubleSwap_iso H p q r s hrp hrq hsp hsq pr ps out
  have off (v : V) (hv : v ∈ ({a,b} : Set V)) : σ v = v ∧ v ≠ q := by
    have hn : v ∉ activeInterior H a b := fun h => ((mem_activeInterior H a b v).mp h).2 hv
    rw [hs] at hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ⟨fixed v hn.1 hn.2.1 hn.2.2.1 hn.2.2.2, hn.2.1⟩
  have ea := off a (by simp)
  have eb := off b (by simp)
  have bad (v : V) (ev : σ v = v ∧ v ≠ q) (hv : H.Adj v p) : False := by
    have he := G.adj_pair_fixed hl σ a b u hu hi (Or.inl ⟨ea.1, eb.1⟩) v p hv
    rw [ev.1, ep] at he
    rcases Sym2.eq_iff.mp he with h | h
    · exact hpq h.2.symm
    · exact ev.2 h.2.symm
  exact hp.elim (bad a ea) (bad b eb)

theorem Network.no_small_reduced (hab : a ≠ b)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hm : 1 < Fintype.card E) (hm8 : Fintype.card E ≤ 8)
    (ha : 2 ≤ (G.simpleSupport hl).degree a) (hb : 2 ≤ (G.simpleSupport hl).degree b) :
    False := by
  let H := G.simpleSupport hl
  obtain ⟨_, hc, da, db, nab, hd⟩ :=
    G.small_reduced_structure hl a b u hab hu hnz hi hm hm8 ha hb
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hs, shapes⟩ :=
    four_interior_shapes H a b hab da db nab hd hc
  rcases shapes with ⟨nxy, exz, exw, eyz, eyw, nzw⟩ | ⟨nxy, nxz, exw, eyz, eyw, ezw⟩
  · obtain ⟨px, py, pz, pw⟩ := cycle_pole_incidences H a b hab da db nab hd
      x y z w hs hxy hxz hxw hyz hyw hzw nxy exz exw eyz eyw nzw
    have ax : H.Adj a x ∨ H.Adj b x := px.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have ra := (four_pole_counts H a b hab da db nab hd x y z w hs
      hxy hxz hxw hyz hyw hzw).1
    simp only [SimpleGraph.adjMatrix_apply] at ra
    have bad := G.no_interior_doubleSwap hl a b u hu hi
    rcases pair_four_bits (H.Adj a x) (H.Adj a y) (H.Adj a z) (H.Adj a w) ra with
      ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · exact bad x y z w hs hxy hxz.symm hyz.symm hxw.symm hyw.symm ax
        p (same_other_pole px py p) q (same_other_pole pz pw q)
        (iff_of_true exz eyw) (iff_of_true exw eyz)
    · refine bad x z y w ?_ hxz hxy.symm hyz hxw.symm hzw.symm ax
        p (same_other_pole px pz p) q (same_other_pole py pw q)
        (iff_of_false nxy nzw) (iff_of_true exw ((H.adj_comm y z).mp eyz))
      change activeInterior H a b = {x,z,y,w}
      rw [hs, Finset.insert_comm y z]
    · refine bad x w y z ?_ hxw hxy.symm hyw hxz.symm hzw ax
        p (same_other_pole px pw p) q (same_other_pole py pz q)
        (iff_of_false nxy (fun e => nzw ((H.adj_comm w z).mp e)))
        (iff_of_true exz ((H.adj_comm y w).mp eyw))
      change activeInterior H a b = {x,w,y,z}
      rw [hs, Finset.pair_comm z w, Finset.insert_comm y w]
  · obtain ⟨px, pw, poles⟩ := pendant_pole_incidences H a b hab da db nab hd
      x y z w hs hxy hxz hxw hyz hyw hzw nxy nxz exw eyz eyw ezw
    have my := (mem_activeInterior H a b y).mp (by rw [hs]; simp)
    have mz := (mem_activeInterior H a b z).mp (by rw [hs]; simp)
    have out (v : V) (va : v ≠ a) (vb : v ≠ b) (vy : v ≠ y) (vz : v ≠ z) :
        (H.Adj a v ↔ H.Adj b v) ∧ (H.Adj y v ↔ H.Adj z v) := by
      by_cases hv : v ∈ H.support
      · rcases outside_four H a b x y z w hs v hv va vb with e | e | e | e
        · subst v
          exact ⟨iff_of_true px.1 px.2, iff_of_false
            (fun h => nxy ((H.adj_comm y x).mp h)) (fun h => nxz ((H.adj_comm z x).mp h))⟩
        · exact (vy e).elim
        · exact (vz e).elim
        · subst v
          exact ⟨iff_of_false pw.1 pw.2, iff_of_true eyw ezw⟩
      have no (i : V) : ¬ H.Adj i v := fun h => hv h.mem_support_right
      exact ⟨iff_of_false (no a) (no b), iff_of_false (no y) (no z)⟩
    rcases poles with ⟨ay, by', az, bz⟩ | ⟨ay, by', az, bz⟩
    · exact G.no_pole_doubleSwap hl a b u hu hi hab y z my.2 mz.2 ay bz
        (iff_of_false az by') out
    · exact G.no_pole_doubleSwap hl a b u hu hi hab z y mz.2 my.2 az by'
        (iff_of_false ay bz) (fun v i j k l =>
          ⟨(out v i j l k).1, (out v i j l k).2.symm⟩)

/-- No connectedness, planarity or orientation assumption is required. -/
theorem Network.nine_le_card_of_one_lt (hnz : ∀ i, G.current u i ≠ 0)
    (hm : 1 < Fintype.card E) : 9 ≤ Fintype.card E := by
  obtain ⟨I, inst, K, x, y, hloop, hxy, hsize, hle, hv, hn, hin, hx, hy⟩ :=
    G.exists_network_with_pole_degrees_ge_two a b u hu hnz hi hm
  by_contra h
  exact K.no_small_reduced hloop x y u hv hin hxy hn hsize (by omega) hx hy

end Theorie.Reseaux

#print axioms Theorie.Reseaux.pair_four_bits
#print axioms Theorie.Reseaux.same_other_pole
#print axioms Theorie.Reseaux.outside_four
#print axioms Theorie.Reseaux.Network.no_interior_doubleSwap
#print axioms Theorie.Reseaux.Network.no_small_reduced
#print axioms Theorie.Reseaux.Network.nine_le_card_of_one_lt
