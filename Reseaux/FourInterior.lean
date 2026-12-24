import Reseaux.PoleCut
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! # Counting the edges between four active interior vertices -/

open scoped Classical BigOperators

namespace Theorie.Reseaux
variable {V : Type*} (H : SimpleGraph V)

theorem nat_adj_comm (v w : V) :
    H.adjMatrix ℕ v w = H.adjMatrix ℕ w v := by
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : H.Adj v w
  · rw [ite_eq_left h, ite_eq_left ((H.adj_comm v w).mp h)]
  rw [ite_eq_right h, ite_eq_right (fun hw => h ((H.adj_comm w v).mp hw))]

theorem nat_adj_self (v : V) : H.adjMatrix ℕ v v = 0 := by
  rw [SimpleGraph.adjMatrix_apply, ite_eq_right (H.loopless.irrefl v)]

variable [Fintype V]

/-- Row sum on the support. Isolated vertices need not be enumerated. -/
theorem degree_eq_sum_adj_support (v : V) :
    H.degree v = ∑ w ∈ H.support.toFinset, H.adjMatrix ℕ v w := by
  have he : H.support.toFinset.filter (fun w => H.Adj v w) = H.neighborFinset v := by
    ext w
    rw [Finset.mem_filter, Set.mem_toFinset, H.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.mem_support_right, h⟩⟩
  simp only [SimpleGraph.adjMatrix_apply]
  rw [← Finset.sum_filter, he, Finset.sum_const, smul_eq_mul, mul_one,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Separate the two pole entries from the other entries of any row. -/
theorem degree_eq_poles_add_interior (a b : V) (hab : a ≠ b)
    (ha : 0 < H.degree a) (hb : 0 < H.degree b) (v : V) :
    H.degree v = H.adjMatrix ℕ v a + (H.adjMatrix ℕ v b +
      ∑ w ∈ activeInterior H a b, H.adjMatrix ℕ v w) := by
  have ma : a ∈ H.support.toFinset :=
    Set.mem_toFinset.mpr ((H.degree_pos_iff_mem_support a).mp ha)
  have mb : b ∈ H.support.toFinset.erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Set.mem_toFinset.mpr ((H.degree_pos_iff_mem_support b).mp hb)⟩
  unfold activeInterior
  rw [Finset.add_sum_erase _ (H.adjMatrix ℕ v) mb,
    Finset.add_sum_erase _ (H.adjMatrix ℕ v) ma]
  exact degree_eq_sum_adj_support H v

/-- All six row equations use the same ordering of the vertices. -/
theorem degree_eq_four_interior (a b : V) (hab : a ≠ b)
    (ha : 0 < H.degree a) (hb : 0 < H.degree b) (x y z w : V)
    (hs : activeInterior H a b = {x, y, z, w})
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (v : V) :
    H.degree v = H.adjMatrix ℕ v a + (H.adjMatrix ℕ v b +
      (H.adjMatrix ℕ v x + (H.adjMatrix ℕ v y +
        (H.adjMatrix ℕ v z + H.adjMatrix ℕ v w)))) := by
  have mx : x ∉ ({y, z, w} : Finset V) := by simp [hxy, hxz, hxw]
  have my : y ∉ ({z, w} : Finset V) := by simp [hyz, hyw]
  have mz : z ∉ ({w} : Finset V) := by simp [hzw]
  rw [degree_eq_poles_add_interior H a b hab ha hb v, hs, Finset.sum_insert mx,
    Finset.sum_insert my, Finset.sum_insert mz, Finset.sum_singleton]

/-- Of the six possible interior edges, exactly four occur. -/
theorem four_interior_edge_sum (a b : V) (hab : a ≠ b)
    (ha : H.degree a = 2) (hb : H.degree b = 2) (hn : ¬ H.Adj a b)
    (hd : ∀ v ∈ activeInterior H a b, H.degree v = 3) (x y z w : V)
    (hs : activeInterior H a b = {x, y, z, w})
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    H.adjMatrix ℕ x y + H.adjMatrix ℕ x z + H.adjMatrix ℕ x w +
    H.adjMatrix ℕ y z + H.adjMatrix ℕ y w + H.adjMatrix ℕ z w = 4 := by
  have row := degree_eq_four_interior H a b hab (by omega) (by omega)
    x y z w hs hxy hxz hxw hyz hyw hzw
  have ab : H.adjMatrix ℕ a b = 0 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_right hn]
  have ra := (row a).symm.trans ha
  have rb := (row b).symm.trans hb
  have rx := (row x).symm.trans (hd x (by rw [hs]; simp))
  have ry := (row y).symm.trans (hd y (by rw [hs]; simp))
  have rz := (row z).symm.trans (hd z (by rw [hs]; simp))
  have rw' := (row w).symm.trans (hd w (by rw [hs]; simp))
  rw [nat_adj_self H a, ab] at ra
  rw [nat_adj_self H b, nat_adj_comm H b a, ab] at rb
  rw [nat_adj_self H x, nat_adj_comm H x a, nat_adj_comm H x b] at rx
  rw [nat_adj_self H y, nat_adj_comm H y a, nat_adj_comm H y b,
    nat_adj_comm H y x] at ry
  rw [nat_adj_self H z, nat_adj_comm H z a, nat_adj_comm H z b,
    nat_adj_comm H z x, nat_adj_comm H z y] at rz
  rw [nat_adj_self H w, nat_adj_comm H w a, nat_adj_comm H w b,
    nat_adj_comm H w x, nat_adj_comm H w y, nat_adj_comm H w z] at rw'
  omega

/-- Enumerate the active interior vertices without choosing a canonical order. -/
theorem exists_four_interior_edge_sum (a b : V) (hab : a ≠ b)
    (ha : H.degree a = 2) (hb : H.degree b = 2) (hn : ¬ H.Adj a b)
    (hd : ∀ v ∈ activeInterior H a b, H.degree v = 3)
    (hc : (activeInterior H a b).card = 4) :
    ∃ x y z w : V, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      activeInterior H a b = {x, y, z, w} ∧
      H.adjMatrix ℕ x y + H.adjMatrix ℕ x z + H.adjMatrix ℕ x w +
      H.adjMatrix ℕ y z + H.adjMatrix ℕ y w + H.adjMatrix ℕ z w = 4 := by
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hs⟩ := Finset.card_eq_four.mp hc
  exact ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hs,
    four_interior_edge_sum H a b hab ha hb hn hd x y z w hs hxy hxz hxw hyz hyw hzw⟩

end Theorie.Reseaux

#print axioms Theorie.Reseaux.nat_adj_comm
#print axioms Theorie.Reseaux.nat_adj_self
#print axioms Theorie.Reseaux.degree_eq_sum_adj_support
#print axioms Theorie.Reseaux.degree_eq_poles_add_interior
#print axioms Theorie.Reseaux.degree_eq_four_interior
#print axioms Theorie.Reseaux.four_interior_edge_sum
#print axioms Theorie.Reseaux.exists_four_interior_edge_sum
