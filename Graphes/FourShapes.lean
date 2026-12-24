import Reseaux.FourInterior

/-! # Four interior vertices with four edges: cycle or triangle with a leaf -/

open scoped Classical

namespace Theorie.Reseaux
variable {V : Type*} (H : SimpleGraph V)

/-- Relabel the four vertices so that the first two are not adjacent. -/
theorem exists_first_nonedge (S : Finset V) (x y z w : V)
    (hs : S = {x, y, z, w})
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hc : H.adjMatrix ℕ x y + H.adjMatrix ℕ x z + H.adjMatrix ℕ x w +
      H.adjMatrix ℕ y z + H.adjMatrix ℕ y w + H.adjMatrix ℕ z w = 4) :
    ∃ i j k l : V, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      S = {i, j, k, l} ∧ ¬ H.Adj i j := by
  by_cases nxy : ¬ H.Adj x y
  · exact ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw,
      hs, nxy⟩
  by_cases nxz : ¬ H.Adj x z
  · refine ⟨x, z, y, w, hxz, hxy, hxw, hyz.symm, hzw, hyw,
      ?_, nxz⟩
    rw [hs]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases nxw : ¬ H.Adj x w
  · refine ⟨x, w, y, z, hxw, hxy, hxz, hyw.symm, hzw.symm, hyz,
      ?_, nxw⟩
    rw [hs]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases nyz : ¬ H.Adj y z
  · refine ⟨y, z, x, w, hyz, hxy.symm, hyw, hxz.symm, hzw, hxw,
      ?_, nyz⟩
    rw [hs]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases nyw : ¬ H.Adj y w
  · refine ⟨y, w, x, z, hyw, hxy.symm, hyz, hxw.symm, hzw.symm, hxz,
      ?_, nyw⟩
    rw [hs]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases nzw : ¬ H.Adj z w
  · refine ⟨z, w, x, y, hzw, hxz.symm, hyz.symm, hxw.symm, hyw.symm, hxy,
      ?_, nzw⟩
    rw [hs]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [SimpleGraph.adjMatrix_apply] at hc
  rw [ite_eq_left (not_not.mp nxy), ite_eq_left (not_not.mp nxz), ite_eq_left (not_not.mp nxw),
    ite_eq_left (not_not.mp nyz), ite_eq_left (not_not.mp nyw), ite_eq_left (not_not.mp nzw)] at hc
  omega

/-- Among five potential edges with four present, specify the missing one. -/
theorem one_missing_of_five (A B C D E : Prop)
    (h : (if A then 1 else 0 : ℕ) + (if B then 1 else 0) +
      (if C then 1 else 0) + (if D then 1 else 0) + (if E then 1 else 0) = 4) :
    (¬ A ∧ B ∧ C ∧ D ∧ E) ∨ (A ∧ ¬ B ∧ C ∧ D ∧ E) ∨
    (A ∧ B ∧ ¬ C ∧ D ∧ E) ∨ (A ∧ B ∧ C ∧ ¬ D ∧ E) ∨
    (A ∧ B ∧ C ∧ D ∧ ¬ E) := by
  have bound (P : Prop) : (if P then 1 else 0 : ℕ) ≤ 1 := by
    split <;> omega
  have bit_one (P : Prop) (hp : (if P then 1 else 0 : ℕ) = 1) : P := by
    by_contra hn
    rw [ite_eq_right hn] at hp
    omega
  have ba := bound A
  have bb := bound B
  have bc := bound C
  have bd := bound D
  have be := bound E
  by_cases hA : ¬ A
  · rw [ite_eq_right hA] at h
    exact Or.inl ⟨hA, bit_one B (by omega), bit_one C (by omega), bit_one D (by omega), bit_one E (by omega)⟩
  by_cases hB : ¬ B
  · rw [ite_eq_right hB] at h
    exact Or.inr (Or.inl ⟨not_not.mp hA, hB, bit_one C (by omega), bit_one D (by omega), bit_one E (by omega)⟩)
  by_cases hC : ¬ C
  · rw [ite_eq_right hC] at h
    exact Or.inr (Or.inr (Or.inl ⟨not_not.mp hA, not_not.mp hB, hC,
      bit_one D (by omega), bit_one E (by omega)⟩))
  by_cases hD : ¬ D
  · rw [ite_eq_right hD] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨not_not.mp hA, not_not.mp hB,
      not_not.mp hC, hD, bit_one E (by omega)⟩)))
  by_cases hE : ¬ E
  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨not_not.mp hA, not_not.mp hB,
      not_not.mp hC, not_not.mp hD, hE⟩))))
  rw [ite_eq_left (not_not.mp hA), ite_eq_left (not_not.mp hB), ite_eq_left (not_not.mp hC),
    ite_eq_left (not_not.mp hD), ite_eq_left (not_not.mp hE)] at h
  omega

/-- In the first alternative the opposite pairs are xy and zw.
In the second, x is the leaf and w is its only interior neighbor. -/
theorem four_interior_shapes [Fintype V] (a b : V) (hab : a ≠ b)
    (ha : H.degree a = 2) (hb : H.degree b = 2) (hn : ¬ H.Adj a b)
    (hd : ∀ v ∈ activeInterior H a b, H.degree v = 3)
    (hc : (activeInterior H a b).card = 4) :
    ∃ x y z w : V, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      activeInterior H a b = {x, y, z, w} ∧
      ((¬ H.Adj x y ∧ H.Adj x z ∧ H.Adj x w ∧ H.Adj y z ∧ H.Adj y w ∧ ¬ H.Adj z w) ∨
       (¬ H.Adj x y ∧ ¬ H.Adj x z ∧ H.Adj x w ∧ H.Adj y z ∧ H.Adj y w ∧ H.Adj z w)) := by
  obtain ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, ht, hsum⟩ :=
    exists_four_interior_edge_sum H a b hab ha hb hn hd hc
  obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hs, nxy⟩ :=
    exists_first_nonedge H _ i j k l ht hij hik hil hjk hjl hkl hsum
  have h := four_interior_edge_sum H a b hab ha hb hn hd x y z w hs
    hxy hxz hxw hyz hyw hzw
  simp only [SimpleGraph.adjMatrix_apply, ite_eq_right nxy, zero_add] at h
  rcases one_missing_of_five (H.Adj x z) (H.Adj x w) (H.Adj y z) (H.Adj y w)
      (H.Adj z w) h with
    ⟨nxz, exw, eyz, eyw, ezw⟩ | ⟨exz, nxw, eyz, eyw, ezw⟩ |
    ⟨exz, exw, nyz, eyw, ezw⟩ | ⟨exz, exw, eyz, nyw, ezw⟩ |
    ⟨exz, exw, eyz, eyw, nzw⟩
  · exact ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hs,
      Or.inr ⟨nxy, nxz, exw, eyz, eyw, ezw⟩⟩
  · refine ⟨x, y, w, z, hxy, hxw, hxz, hyw, hyz, hzw.symm, ?_,
      Or.inr ⟨nxy, nxw, exz, eyw, eyz, ((H.adj_comm z w).mp ezw)⟩⟩
    rw [hs]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine ⟨y, x, z, w, hxy.symm, hyz, hyw, hxz, hxw, hzw, ?_,
      Or.inr ⟨(fun e => nxy ((H.adj_comm y x).mp e)), nyz, eyw, exz, exw, ezw⟩⟩
    rw [hs]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine ⟨y, x, w, z, hxy.symm, hyw, hyz, hxw, hxz, hzw.symm, ?_,
      Or.inr ⟨(fun e => nxy ((H.adj_comm y x).mp e)), nyw, eyz, exw, exz, ((H.adj_comm z w).mp ezw)⟩⟩
    rw [hs]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hs,
      Or.inl ⟨nxy, exz, exw, eyz, eyw, nzw⟩⟩

end Theorie.Reseaux

#print axioms Theorie.Reseaux.exists_first_nonedge
#print axioms Theorie.Reseaux.one_missing_of_five
#print axioms Theorie.Reseaux.four_interior_shapes
