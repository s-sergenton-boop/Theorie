import Graphes.FourShapes

/-! # Pole incidences of the two possible interior graphs -/

open scoped Classical

namespace Theorie.Reseaux
variable {V : Type*} (H : SimpleGraph V)

/-- Read two complementary entries of the adjacency matrix. -/
theorem adj_alternative_of_sum_one (a x b y : V)
    (h : H.adjMatrix ℕ a x + H.adjMatrix ℕ b y = 1) :
    (H.Adj a x ∧ ¬ H.Adj b y) ∨ (¬ H.Adj a x ∧ H.Adj b y) := by
  simp only [SimpleGraph.adjMatrix_apply] at h
  by_cases hx : H.Adj a x
  · left
    refine ⟨hx, fun hy => ?_⟩
    rw [ite_eq_left hx, ite_eq_left hy] at h
    omega
  right
  refine ⟨hx, ?_⟩
  by_contra hy
  rw [ite_eq_right hx, ite_eq_right hy] at h
  omega

theorem adj_both_of_sum_two (a b x : V)
    (h : H.adjMatrix ℕ a x + H.adjMatrix ℕ b x = 2) :
    H.Adj a x ∧ H.Adj b x := by
  simp only [SimpleGraph.adjMatrix_apply] at h
  constructor
  · by_contra ha
    rw [ite_eq_right ha] at h
    split at h <;> omega
  · by_contra hb
    rw [ite_eq_right hb] at h
    split at h <;> omega

theorem adj_neither_of_sum_zero (a b x : V)
    (h : H.adjMatrix ℕ a x + H.adjMatrix ℕ b x = 0) :
    ¬ H.Adj a x ∧ ¬ H.Adj b x := by
  simp only [SimpleGraph.adjMatrix_apply] at h
  constructor
  · intro ha
    rw [ite_eq_left ha] at h
    omega
  · intro hb
    rw [ite_eq_left hb] at h
    omega

variable [Fintype V] (a b : V) (hab : a ≠ b)
    (ha : H.degree a = 2) (hb : H.degree b = 2) (hn : ¬ H.Adj a b)
    (hd : ∀ v ∈ activeInterior H a b, H.degree v = 3) (x y z w : V)
    (hs : activeInterior H a b = {x, y, z, w})
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)

include hab ha hb hn hd hs hxy hxz hxw hyz hyw hzw

/-- Count the neighbors of the first pole and separate the pole terms
in the four interior rows. All pole entries have the pole as row index. -/
theorem four_pole_counts :
    let M := H.adjMatrix ℕ
    M a x + M a y + M a z + M a w = 2 ∧
    M a x + M b x + (M x y + M x z + M x w) = 3 ∧
    M a y + M b y + (M x y + M y z + M y w) = 3 ∧
    M a z + M b z + (M x z + M y z + M z w) = 3 ∧
    M a w + M b w + (M x w + M y w + M z w) = 3 := by
  have row := degree_eq_four_interior H a b hab (by omega) (by omega)
    x y z w hs hxy hxz hxw hyz hyw hzw
  have ab : H.adjMatrix ℕ a b = 0 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_right hn]
  have ra := (row a).symm.trans ha
  have rx := (row x).symm.trans (hd x (by rw [hs]; simp))
  have ry := (row y).symm.trans (hd y (by rw [hs]; simp))
  have rz := (row z).symm.trans (hd z (by rw [hs]; simp))
  have rw' := (row w).symm.trans (hd w (by rw [hs]; simp))
  rw [nat_adj_self H a, ab] at ra
  rw [nat_adj_self H x, nat_adj_comm H x a, nat_adj_comm H x b] at rx
  rw [nat_adj_self H y, nat_adj_comm H y a, nat_adj_comm H y b,
    nat_adj_comm H y x] at ry
  rw [nat_adj_self H z, nat_adj_comm H z a, nat_adj_comm H z b,
    nat_adj_comm H z x, nat_adj_comm H z y] at rz
  rw [nat_adj_self H w, nat_adj_comm H w a, nat_adj_comm H w b,
    nat_adj_comm H w x, nat_adj_comm H w y, nat_adj_comm H w z] at rw'
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- In the cycle each interior vertex meets exactly one pole. -/
theorem cycle_pole_incidences
    (nxy : ¬ H.Adj x y) (exz : H.Adj x z) (exw : H.Adj x w)
    (eyz : H.Adj y z) (eyw : H.Adj y w) (nzw : ¬ H.Adj z w) :
    ((H.Adj a x ∧ ¬ H.Adj b x) ∨ (¬ H.Adj a x ∧ H.Adj b x)) ∧
    ((H.Adj a y ∧ ¬ H.Adj b y) ∨ (¬ H.Adj a y ∧ H.Adj b y)) ∧
    ((H.Adj a z ∧ ¬ H.Adj b z) ∨ (¬ H.Adj a z ∧ H.Adj b z)) ∧
    ((H.Adj a w ∧ ¬ H.Adj b w) ∨ (¬ H.Adj a w ∧ H.Adj b w)) := by
  obtain ⟨_, rx, ry, rz, rw'⟩ :=
    four_pole_counts H a b hab ha hb hn hd x y z w hs hxy hxz hxw hyz hyw hzw
  have mxy : H.adjMatrix ℕ x y = 0 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_right nxy]
  have mxz : H.adjMatrix ℕ x z = 1 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left exz]
  have mxw : H.adjMatrix ℕ x w = 1 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left exw]
  have myz : H.adjMatrix ℕ y z = 1 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left eyz]
  have myw : H.adjMatrix ℕ y w = 1 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left eyw]
  have mzw : H.adjMatrix ℕ z w = 0 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_right nzw]
  simp only [mxy, mxz, mxw, myz, myw, mzw] at rx ry rz rw'
  refine ⟨adj_alternative_of_sum_one H a x b x ?_, adj_alternative_of_sum_one H a y b y ?_,
    adj_alternative_of_sum_one H a z b z ?_, adj_alternative_of_sum_one H a w b w ?_⟩
  all_goals omega

/-- The leaf x meets both poles, its interior neighbor w meets neither,
and the remaining two vertices meet opposite poles. -/
theorem pendant_pole_incidences
    (nxy : ¬ H.Adj x y) (nxz : ¬ H.Adj x z) (exw : H.Adj x w)
    (eyz : H.Adj y z) (eyw : H.Adj y w) (ezw : H.Adj z w) :
    (H.Adj a x ∧ H.Adj b x) ∧ (¬ H.Adj a w ∧ ¬ H.Adj b w) ∧
      ((H.Adj a y ∧ ¬ H.Adj b y ∧ ¬ H.Adj a z ∧ H.Adj b z) ∨
       (¬ H.Adj a y ∧ H.Adj b y ∧ H.Adj a z ∧ ¬ H.Adj b z)) := by
  obtain ⟨ra, rx, ry, rz, rw'⟩ :=
    four_pole_counts H a b hab ha hb hn hd x y z w hs hxy hxz hxw hyz hyw hzw
  have mxy : H.adjMatrix ℕ x y = 0 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_right nxy]
  have mxz : H.adjMatrix ℕ x z = 0 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_right nxz]
  have mxw : H.adjMatrix ℕ x w = 1 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left exw]
  have myz : H.adjMatrix ℕ y z = 1 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left eyz]
  have myw : H.adjMatrix ℕ y w = 1 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left eyw]
  have mzw : H.adjMatrix ℕ z w = 1 := by
    rw [SimpleGraph.adjMatrix_apply, ite_eq_left ezw]
  simp only [mxy, mxz, mxw, myz, myw, mzw] at rx ry rz rw'
  have px := adj_both_of_sum_two H a b x (by omega)
  have pw := adj_neither_of_sum_zero H a b w (by omega)
  have py := adj_alternative_of_sum_one H a y b y (by omega)
  have pz := adj_alternative_of_sum_one H a z b z (by omega)
  have ax : H.adjMatrix ℕ a x = 1 := by rw [SimpleGraph.adjMatrix_apply, ite_eq_left px.1]
  have aw : H.adjMatrix ℕ a w = 0 := by rw [SimpleGraph.adjMatrix_apply, ite_eq_right pw.1]
  have pyz := adj_alternative_of_sum_one H a y a z (by omega)
  refine ⟨px, pw, ?_⟩
  rcases pyz with ⟨ay, az⟩ | ⟨ay, az⟩
  · exact Or.inl ⟨ay, (py.resolve_right (fun h => h.1 ay)).2, az,
      (pz.resolve_left (fun h => az h.1)).2⟩
  · exact Or.inr ⟨ay, (py.resolve_left (fun h => ay h.1)).2, az,
      (pz.resolve_right (fun h => h.1 az)).2⟩

end Theorie.Reseaux

#print axioms Theorie.Reseaux.adj_alternative_of_sum_one
#print axioms Theorie.Reseaux.adj_both_of_sum_two
#print axioms Theorie.Reseaux.adj_neither_of_sum_zero
#print axioms Theorie.Reseaux.four_pole_counts
#print axioms Theorie.Reseaux.cycle_pole_incidences
#print axioms Theorie.Reseaux.pendant_pole_incidences
