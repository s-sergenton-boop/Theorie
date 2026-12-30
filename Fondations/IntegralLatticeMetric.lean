import Fondations.IntegralConformalDecomposition

namespace Theorie

open scoped BigOperators Matrix

section QuadraticNorm

variable {E : Type*} [Fintype E]

/-- The integral quadratic norm is the sum of the squares of the coordinates. -/
def quadraticNorm (x : E → ℤ) : ℤ :=
  ∑ e, x e * x e

/-- An integral lattice is even when every lattice vector has even quadratic norm. -/
def IsEvenLattice (L : Submodule ℤ (E → ℤ)) : Prop :=
  ∀ x ∈ L, Even (quadraticNorm x)

/-- An integral lattice is even exactly when every quadratic norm is twice an integer. -/
theorem E1_evenLattice_iff (L : Submodule ℤ (E → ℤ)) :
    IsEvenLattice L ↔ ∀ x ∈ L, ∃ n : ℤ, quadraticNorm x = 2 * n := by
  constructor
  · intro h x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by omega⟩
  · intro h x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by omega⟩

/-- The quadratic norm of a sum expands into the individual norms and twice the coordinate pairing. -/
theorem quadraticNorm_add (x y : E → ℤ) :
    quadraticNorm (x + y) = quadraticNorm x + quadraticNorm y + 2 * ∑ e, x e * y e := by
  change dotProduct (x + y) (x + y) = dotProduct x x + dotProduct y y + 2 * dotProduct x y
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]
  ring

end QuadraticNorm
section ElementaryNorms

variable {E : Type*} [Fintype E]

/-- The quadratic norm of a unit coefficient vector equals the cardinality of its support. -/
theorem quadraticNorm_unitCoefficients (x : E → ℤ)
    (hx : UnitCoefficients x) : quadraticNorm x = (integralSupport x).card := by
  classical
  have h : ∀ e : E, x e * x e = if x e ≠ 0 then (1 : ℤ) else 0 := by
    intro e
    rcases hx e with he | he | he <;> simp [he]
  unfold quadraticNorm integralSupport
  simp only [h]
  rw [← Finset.sum_filter]
  simp

/-- The sum of two integral vectors of even quadratic norm again has even quadratic norm. -/
theorem quadraticNorm_even_add (x y : E → ℤ)
    (hx : Even (quadraticNorm x)) (hy : Even (quadraticNorm y)) :
    Even (quadraticNorm (x + y)) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b + ∑ e, x e * y e, ?_⟩
  rw [quadraticNorm_add, ha, hb]
  ring

/-- A finite list of vectors of even quadratic norm has a sum of even quadratic norm. -/
theorem quadraticNorm_even_list_sum (xs : List (E → ℤ))
    (hx : ∀ x ∈ xs, Even (quadraticNorm x)) :
    Even (quadraticNorm xs.sum) := by
  induction xs with
  | nil =>
    simp [quadraticNorm]
  | cons x xs ih =>
    rw [List.sum_cons]
    apply quadraticNorm_even_add
    · exact hx x (List.mem_cons_self)
    · apply ih
      intro y hy
      exact hx y (List.mem_cons_of_mem _ hy)

end ElementaryNorms
section CoordinateParity

variable {E : Type*} [Fintype E]

/-- The parity of the quadratic norm agrees with the parity of the sum of the coordinates. -/
theorem quadraticNorm_even_iff_sum_even (x : E → ℤ) :
    Even (quadraticNorm x) ↔ Even (∑ e, x e) := by
  have quadraticNorm_sub_sum_even :
      Even (quadraticNorm x - ∑ e, x e) := by
    unfold quadraticNorm
    rw [← Finset.sum_sub_distrib]
    have h : ∀ s : Finset E, Even (∑ e ∈ s, (x e * x e - x e)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert e s he ih =>
        rw [Finset.sum_insert he]
        apply Even.add _ ih
        have hp := Int.even_mul_pred_self (x e)
        rwa [mul_sub, mul_one] at hp
    exact h Finset.univ
  obtain ⟨k, hk⟩ := quadraticNorm_sub_sum_even
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a - k, by omega⟩
  · rintro ⟨a, ha⟩
    exact ⟨a + k, by omega⟩

end CoordinateParity
section QuadraticMinimum

variable {E : Type*} [Fintype E]

/-- The quadratic minimum is an attained least quadratic norm among nonzero lattice vectors. -/
def IsQuadraticMinimum (L : Submodule ℤ (E → ℤ)) (m : ℤ) : Prop :=
  (∃ x ∈ L, x ≠ 0 ∧ quadraticNorm x = m) ∧
    ∀ x ∈ L, x ≠ 0 → m ≤ quadraticNorm x

/-- Every nonzero integral lattice admits a strictly positive quadratic minimum. -/
theorem E4_exists_positive_quadraticMinimum
    (L : Submodule ℤ (E → ℤ)) (hL : ∃ x ∈ L, x ≠ 0) :
    ∃ m : ℤ, 0 < m ∧ IsQuadraticMinimum L m := by
  have quadraticNorm_nonneg (z : E → ℤ) : 0 ≤ quadraticNorm z := by
    unfold quadraticNorm
    exact Finset.sum_nonneg fun e _ => mul_self_nonneg (z e)
  classical
  let P : ℕ → Prop := fun n => ∃ x ∈ L, x ≠ 0 ∧ quadraticNorm x = (n : ℤ)
  have hex : ∃ n, P n := by
    obtain ⟨x, hx, hn⟩ := hL
    exact ⟨(quadraticNorm x).toNat, x, hx, hn,
      (Int.toNat_of_nonneg (quadraticNorm_nonneg x)).symm⟩
  obtain ⟨x, hx, hn, heq⟩ := Nat.find_spec hex
  refine ⟨(Nat.find hex : ℤ), ?_, ⟨⟨x, hx, hn, heq⟩, ?_⟩⟩
  · rw [← heq]
    have hp := integralEmbedding_inner_self_pos x hn
    rw [integralEmbedding_inner] at hp
    exact_mod_cast hp
  · intro y hy hyn
    have hp : P (quadraticNorm y).toNat :=
      ⟨y, hy, hyn, (Int.toNat_of_nonneg (quadraticNorm_nonneg y)).symm⟩
    have hle := Nat.find_min' hex hp
    have hc : (Nat.find hex : ℤ) ≤ ((quadraticNorm y).toNat : ℤ) := by
      exact_mod_cast hle
    rwa [Int.toNat_of_nonneg (quadraticNorm_nonneg y)] at hc

/-- The quadratic minimum of an integral lattice is unique whenever it exists. -/
theorem E4_quadraticMinimum_unique (L : Submodule ℤ (E → ℤ))
    {m n : ℤ} (hm : IsQuadraticMinimum L m) (hn : IsQuadraticMinimum L n) :
    m = n := by
  obtain ⟨x, hx, hxn, hxm⟩ := hm.1
  obtain ⟨y, hy, hyn, hynorm⟩ := hn.1
  apply le_antisymm
  · rw [← hynorm]
    exact hm.2 y hy hyn
  · rw [← hxm]
    exact hn.2 x hx hxn

/-- The zero lattice has no quadratic minimum over nonzero vectors. -/
theorem E4_no_quadraticMinimum_bot (m : ℤ) :
    ¬ IsQuadraticMinimum (⊥ : Submodule ℤ (E → ℤ)) m := by
  rintro ⟨⟨x, hx, hn, _⟩, _⟩
  exact hn ((Submodule.mem_bot ℤ).mp hx)

end QuadraticMinimum
section ConformalNormBounds

variable {E : Type*} [Fintype E]

/-- The quadratic norm is monotone under coordinatewise domination of absolute values. No sign compatibility is required. -/
theorem quadraticNorm_le_of_natAbs_le (x y : E → ℤ)
    (h : ∀ e, (y e).natAbs ≤ (x e).natAbs) :
    quadraticNorm y ≤ quadraticNorm x := by
  unfold quadraticNorm
  apply Finset.sum_le_sum
  intro e _
  have he := h e
  by_cases hx : 0 ≤ x e
  · have ha : 0 ≤ x e - y e := by omega
    have hb : 0 ≤ x e + y e := by omega
    nlinarith [mul_nonneg ha hb]
  · have ha : 0 ≤ -x e - y e := by omega
    have hb : 0 ≤ -x e + y e := by omega
    nlinarith [mul_nonneg ha hb]

end ConformalNormBounds
section EvenGeneration

variable {E : Type*} [Fintype E]

/-- Integral scalar multiplication scales the quadratic norm by the square of the scalar. -/
theorem quadraticNorm_smul (k : ℤ) (x : E → ℤ) :
    quadraticNorm (k • x) = (k * k) * quadraticNorm x := by
  change dotProduct (k • x) (k • x) = (k * k) * dotProduct x x
  rw [smul_dotProduct, dotProduct_smul]
  simp [mul_assoc]

/-- Integral scalar multiplication preserves evenness of the quadratic norm. -/
theorem quadraticNorm_even_smul (k : ℤ) (x : E → ℤ)
    (hx : Even (quadraticNorm x)) : Even (quadraticNorm (k • x)) := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨k * k * a, ?_⟩
  rw [quadraticNorm_smul, ha]
  ring

/-- A finite sum of vectors of even quadratic norm has even quadratic norm. -/
theorem quadraticNorm_even_finset_sum {I : Type*} (s : Finset I)
    (f : I → E → ℤ) (hf : ∀ i ∈ s, Even (quadraticNorm (f i))) :
    Even (quadraticNorm (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadraticNorm]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply quadraticNorm_even_add
    · exact hf i (Finset.mem_insert_self i s)
    · apply ih
      intro j hj
      exact hf j (Finset.mem_insert_of_mem hj)

end EvenGeneration


section IntegralVoronoiArithmetic

/-- An integral coordinate has nonnegative quadratic gap relative to any unit reference coordinate. -/
theorem unit_coordinate_gap_nonneg (a b : ℤ)
    (ha : a = -1 ∨ a = 0 ∨ a = 1) :
    0 ≤ b * (b - a) := by
  rcases ha with rfl | rfl | rfl
  · by_cases hb : 0 ≤ b
    · exact mul_nonneg hb (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · rw [sub_zero]
    exact mul_self_nonneg b
  · by_cases hb : 0 < b
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- The coordinate gap is nonnegative exactly on the segment joining zero to the reference coordinate. -/
theorem coordinate_gap_nonneg_iff (a b : ℤ) :
    0 ≤ a * (b - a) ↔ min 0 b ≤ a ∧ a ≤ max 0 b := by
  constructor
  · intro h
    rcases mul_nonneg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hba : a ≤ b := by omega
      exact ⟨(min_le_left 0 b).trans ha, hba.trans (le_max_right 0 b)⟩
    · have hba : b ≤ a := by omega
      exact ⟨(min_le_right 0 b).trans hba, ha.trans (le_max_left 0 b)⟩
  · rintro ⟨hl, hu⟩
    by_cases hb : 0 ≤ b
    · rw [min_eq_left hb] at hl
      rw [max_eq_right hb] at hu
      exact mul_nonneg hl (by omega)
    · have hb : b ≤ 0 := by omega
      rw [min_eq_right hb] at hl
      rw [max_eq_left hb] at hu
      exact mul_nonneg_of_nonpos_of_nonpos hu (by omega)

variable {E : Type*} [Fintype E]

open scoped BigOperators

/-- The total quadratic gap relative to a unit coefficient reference vector is nonnegative. -/
theorem unit_integral_gap_nonneg (v w : E → ℤ)
    (hv : Theorie.UnitCoefficients v) :
    0 ≤ ∑ e, w e * (w e - v e) := by
  exact Finset.sum_nonneg fun e _ => unit_coordinate_gap_nonneg (v e) (w e) (hv e)

/-- Sign compatibility and coordinatewise absolute domination imply nonnegativity of the total gap. -/
theorem conformal_integral_gap_nonneg (v w : E → ℤ)
    (hd : ∀ e, (w e).natAbs ≤ (v e).natAbs) (hc : Theorie.Conformal w v) :
    0 ≤ ∑ e, w e * (v e - w e) := by
  apply Finset.sum_nonneg
  intro e _
  apply (coordinate_gap_nonneg_iff (w e) (v e)).mpr
  have he := hd e
  have hs := hc e
  by_cases hv : 0 ≤ v e
  · rw [min_eq_left hv, max_eq_right hv]
    omega
  · have hv : v e ≤ 0 := by omega
    rw [min_eq_right hv, max_eq_left hv]
    omega

end IntegralVoronoiArithmetic

end Theorie
