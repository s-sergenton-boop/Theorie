import Reseaux.PoleDegrees
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Counting non-isolated vertices away from two poles -/

open scoped Classical BigOperators

namespace Theorie.Reseaux
variable {V : Type*} [Fintype V]

/-- The non-isolated vertices other than the two designated poles. -/
noncomputable def activeInterior (H : SimpleGraph V) (a b : V) : Finset V :=
  (H.support.toFinset.erase a).erase b

theorem mem_activeInterior (H : SimpleGraph V) (a b v : V) :
    v ∈ activeInterior H a b ↔ v ∈ H.support ∧ v ∉ ({a, b} : Set V) := by
  simp only [activeInterior, Finset.mem_erase, Set.mem_toFinset, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- A vertex of degree at least three has a neighbor other than the two
poles. If the vertex itself is interior this gives two interior vertices. -/
theorem two_le_card_activeInterior (H : SimpleGraph V) (a b v : V)
    (hv : v ∈ activeInterior H a b) (hd : 3 ≤ H.degree v) :
    2 ≤ (activeInterior H a b).card := by
  let S := activeInterior H a b
  have hsub : H.neighborFinset v ⊆ insert a (insert b (S.erase v)) := by
    intro w hw
    have hadj := (H.mem_neighborFinset v w).mp hw
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_erase]
    by_cases ha : w = a
    · exact Or.inl ha
    by_cases hb : w = b
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr ⟨hadj.ne.symm,
      (mem_activeInterior H a b w).mpr ⟨hadj.mem_support_right, by simp [ha, hb]⟩⟩)
  have hc := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
  have h1 := Finset.card_insert_le a (insert b (S.erase v))
  have h2 := Finset.card_insert_le b (S.erase v)
  have he : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  change 2 ≤ S.card
  omega

/-- Split the degree sum on the support into the two poles and the interior. -/
theorem sum_degrees_activeInterior (H : SimpleGraph V) (a b : V)
    (hab : a ≠ b) (ha : 0 < H.degree a) (hb : 0 < H.degree b) :
    H.degree a + (H.degree b + ∑ v ∈ activeInterior H a b, H.degree v) =
      2 * H.edgeFinset.card := by
  have hma : a ∈ H.support.toFinset :=
    Set.mem_toFinset.mpr ((H.degree_pos_iff_mem_support a).mp ha)
  have hmb : b ∈ H.support.toFinset.erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Set.mem_toFinset.mpr ((H.degree_pos_iff_mem_support b).mp hb)⟩
  unfold activeInterior
  rw [Finset.add_sum_erase _ (fun v : V => H.degree v) hmb,
    Finset.add_sum_erase _ (fun v : V => H.degree v) hma]
  exact H.sum_degrees_support_eq_twice_card_edges

/-- A lower bound for a degree sum on any finite subset. -/
theorem three_mul_card_le_degree_sum (H : SimpleGraph V) (S : Finset V)
    (hd : ∀ v ∈ S, 3 ≤ H.degree v) :
    3 * S.card ≤ ∑ v ∈ S, H.degree v := by
  calc
    _ = ∑ _v ∈ S, (3 : ℕ) := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum hd

universe w
variable {E : Type w} [Fintype E] (G : Network V E)
    (hl : ∀ i, G.tail i ≠ G.head i)

/-- The handshaking identity for the indexed network, excluding isolated
vertices and accounting for the two poles separately. -/
theorem Network.pole_degree_sum (hi : Function.Injective G.edgePair)
    (a b : V) (hab : a ≠ b) (ha : 0 < (G.simpleSupport hl).degree a)
    (hb : 0 < (G.simpleSupport hl).degree b) :
    (G.simpleSupport hl).degree a + ((G.simpleSupport hl).degree b +
      ∑ v ∈ activeInterior (G.simpleSupport hl) a b, (G.simpleSupport hl).degree v) =
      2 * Fintype.card E := by
  rw [sum_degrees_activeInterior _ a b hab ha hb, SimpleGraph.edgeFinset_card,
    Fintype.card_congr (G.supportEdgeEquiv hl hi).symm]

/-- The sharp degree count and the equality case for a reduced network. -/
theorem Network.activeInterior_bounds (a b : V) (u : V → ℝ) (hab : a ≠ b)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hm : 1 < Fintype.card E) (ha : 2 ≤ (G.simpleSupport hl).degree a)
    (hb : 2 ≤ (G.simpleSupport hl).degree b) :
    let H := G.simpleSupport hl
    let S := activeInterior H a b
    2 ≤ S.card ∧ 3 * S.card + 4 ≤ 2 * Fintype.card E ∧
      (Fintype.card E ≤ 8 → S.card ≤ 4 ∧
        (S.card = 4 → Fintype.card E = 8 ∧ H.degree a = 2 ∧ H.degree b = 2 ∧
          ∀ v ∈ S, H.degree v = 3)) := by
  let H := G.simpleSupport hl
  let S := activeInterior H a b
  have hinj := G.edgePair_injective_of_abs_current hi
  have hd : ∀ v ∈ S, 3 ≤ H.degree v := by
    intro v hv
    obtain ⟨hs, hp⟩ := (mem_activeInterior H a b v).mp hv
    exact G.three_le_degree_of_mem_support hl u hnz hi v hs (hu v hp)
  obtain ⟨v, hvs, hvp⟩ := G.exists_interior_mem_support hl hinj a b hm
  have hv : v ∈ S := (mem_activeInterior H a b v).mpr ⟨hvs, hvp⟩
  have hsum := G.pole_degree_sum hl hinj a b hab (by omega) (by omega)
  change H.degree a + (H.degree b + ∑ x ∈ S, H.degree x) = 2 * Fintype.card E at hsum
  change 2 ≤ H.degree a at ha
  change 2 ≤ H.degree b at hb
  have hlow := three_mul_card_le_degree_sum H S hd
  have hbound : 3 * S.card + 4 ≤ 2 * Fintype.card E := by omega
  have hcase (h8 : Fintype.card E ≤ 8) (h4 : S.card = 4) :
      Fintype.card E = 8 ∧ H.degree a = 2 ∧ H.degree b = 2 ∧
        ∀ x ∈ S, H.degree x = 3 := by
    have he : Fintype.card E = 8 := by omega
    have hea : H.degree a = 2 := by omega
    have heb : H.degree b = 2 := by omega
    refine ⟨he, hea, heb, ?_⟩
    intro x hx
    have hx3 := hd x hx
    have hr := three_mul_card_le_degree_sum H (S.erase x)
      (fun y hy => hd y (Finset.mem_erase.mp hy).2)
    have hec := Finset.card_erase_of_mem (show x ∈ S from hx)
    have hsplit := Finset.add_sum_erase S (fun v : V => H.degree v) hx
    omega
  have hk : Fintype.card E ≤ 8 → S.card ≤ 4 := by omega
  exact ⟨two_le_card_activeInterior H a b v hv (hd v hv), hbound,
    fun h8 => ⟨hk h8, hcase h8⟩⟩

/-- The order bound applies to the original network, even with leaf poles. -/
theorem Network.five_le_card_of_one_lt (a b : V) (u : V → ℝ)
    (hu : ∀ v : V, v ∉ ({a, b} : Set V) → G.divergence u v = 0)
    (hnz : ∀ i, G.current u i ≠ 0)
    (hi : Function.Injective (fun i => |G.current u i|))
    (hm : 1 < Fintype.card E) : 5 ≤ Fintype.card E := by
  obtain ⟨I, inst, K, x, y, hloop, hxy, hsize, hle, hv, hn, hin, hx, hy⟩ :=
    G.exists_network_with_pole_degrees_ge_two a b u hu hnz hi hm
  obtain ⟨hlow, hbound, _⟩ :=
    K.activeInterior_bounds hloop x y u hxy hv hn hin hsize hx hy
  omega

end Theorie.Reseaux

#print axioms Theorie.Reseaux.activeInterior
#print axioms Theorie.Reseaux.mem_activeInterior
#print axioms Theorie.Reseaux.two_le_card_activeInterior
#print axioms Theorie.Reseaux.sum_degrees_activeInterior
#print axioms Theorie.Reseaux.three_mul_card_le_degree_sum
#print axioms Theorie.Reseaux.Network.pole_degree_sum
#print axioms Theorie.Reseaux.Network.activeInterior_bounds
#print axioms Theorie.Reseaux.Network.five_le_card_of_one_lt
