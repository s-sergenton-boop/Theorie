import Reseaux.EffectiveResistance
import Reseaux.DirichletPrinciple

/-! # Maximum principle by truncation of the Dirichlet energy
The boundary need not be a pair of vertices. Boundary accessibility is
needed only to rule out arbitrary constants on floating components. -/
open scoped BigOperators
namespace Theorie.Reseaux

/-- Truncation below a fixed level is monotone and does not increase ordered differences. -/
theorem lowerTruncation_diff_bounds (a b L : ℝ) (h : a ≤ b) :
    0 ≤ max L b - max L a ∧ max L b - max L a ≤ b - a := by
  by_cases ha : L ≤ a
  · rw [max_eq_right ha, max_eq_right (ha.trans h)]
    exact ⟨sub_nonneg.mpr h, le_rfl⟩
  · have ha' : a ≤ L := le_of_not_ge ha
    by_cases hb : L ≤ b
    · rw [max_eq_left ha', max_eq_right hb]
      constructor <;> linarith
    · rw [max_eq_left ha', max_eq_left (le_of_not_ge hb)]
      constructor <;> linarith

/-- Truncation above a fixed level has the same contraction property. -/
theorem upperTruncation_diff_bounds (a b U : ℝ) (h : a ≤ b) :
    0 ≤ min U b - min U a ∧ min U b - min U a ≤ b - a := by
  by_cases hb : b ≤ U
  · rw [min_eq_right hb, min_eq_right (h.trans hb)]
    exact ⟨sub_nonneg.mpr h, le_rfl⟩
  · have hb' : U ≤ b := le_of_not_ge hb
    by_cases ha : a ≤ U
    · rw [min_eq_left hb', min_eq_right ha]
      constructor <;> linarith
    · rw [min_eq_left hb', min_eq_left (le_of_not_ge ha)]
      constructor <;> linarith

/-- Truncation to an interval is a contraction for the squared difference. -/
theorem intervalTruncation_sq_le (a b L U : ℝ) :
    (max L (min U a) - max L (min U b)) ^ 2 ≤ (a - b) ^ 2 := by
  have haux (x y : ℝ) (hxy : x ≤ y) :
      (max L (min U y) - max L (min U x)) ^ 2 ≤ (y - x) ^ 2 := by
    obtain ⟨h0, h1⟩ := upperTruncation_diff_bounds x y U hxy
    obtain ⟨h2, h3⟩ := lowerTruncation_diff_bounds (min U x) (min U y) L (sub_nonneg.mp h0)
    have h4 : max L (min U y) - max L (min U x) ≤ y - x := h3.trans h1
    have h5 : 0 ≤ y - x := sub_nonneg.mpr hxy
    nlinarith only [mul_nonneg (sub_nonneg.mpr h4) (add_nonneg h5 h2)]
  rcases le_total a b with h | h
  · have hh := haux a b h
    nlinarith only [hh]
  · exact haux b a h

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
/-- Energy cannot increase under truncation of the potential. -/
theorem Network.energy_intervalTruncation_le (G : Network V E) (p : V → ℝ) (L U : ℝ) :
    G.energy (fun v => max L (min U (p v))) ≤ G.energy p := by
  unfold Network.energy
  apply Finset.sum_le_sum
  intro e _
  exact intervalTruncation_sq_le (p (G.tail e)) (p (G.head e)) L U

/-- General weak maximum and minimum principle for accessible boundary. -/
theorem Network.dirichlet_interval_bounds (G : Network V E) (B : Set V)
    (p : V → ℝ) (L U : ℝ)
    (hB : ∀ a ∈ B, L ≤ p a ∧ p a ≤ U)
    (hp : ∀ a : V, a ∉ B → G.divergence p a = 0)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b) (v : V) :
    L ≤ p v ∧ p v ≤ U := by
  let q : V → ℝ := fun a => max L (min U (p a))
  have hqB : ∀ a ∈ B, q a = p a := by
    intro a ha
    obtain ⟨hL, hU⟩ := hB a ha
    change max L (min U (p a)) = p a
    rw [min_eq_right hU, max_eq_right hL]
  have hE : G.energy q = G.energy p := le_antisymm
    (G.energy_intervalTruncation_le p L U) (G.energy_le_of_harmonic B p q hqB hp)
  have he := G.eq_of_energy_eq_of_harmonic B p q hqB hp hreach hE
  have hv := congrFun he v
  change max L (min U (p v)) = p v at hv
  obtain ⟨b, hb, _⟩ := hreach v
  have hLU := (hB b hb).1.trans (hB b hb).2
  constructor
  · rw [← hv]
    exact le_max_left _ _
  · rw [← hv]
    exact max_le hLU (min_le_left _ _)

/-- Unit potentials lie in the closed interval [0,1]. -/
theorem Network.unitPotential_bounds (G : Network V E) (t b : V) (p : V → ℝ)
    (hp : G.IsUnitPotential t b p)
    (hreach : ∀ a : V, G.Reaches a t ∨ G.Reaches a b) (v : V) : 0 ≤ p v ∧ p v ≤ 1 := by
  apply G.dirichlet_interval_bounds ({t,b} : Set V) p 0 1
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · rw [hp.1]; norm_num
    · rw [hp.2.1]; norm_num
  · intro a ha
    apply hp.2.2 a
    · intro h; exact ha (by simp [h])
    · intro h; exact ha (by simp [h])
  · intro a
    rcases hreach a with h | h
    · exact ⟨t, by simp, h⟩
    · exact ⟨b, by simp, h⟩

/-- Every edge current of a normalized potential has absolute value at most one. -/
theorem Network.unitPotential_abs_current_le_one (G : Network V E) (t b : V) (p : V → ℝ)
    (hp : G.IsUnitPotential t b p)
    (hreach : ∀ a : V, G.Reaches a t ∨ G.Reaches a b) (e : E) : |G.current p e| ≤ 1 := by
  obtain ⟨h1, h2⟩ := G.unitPotential_bounds t b p hp hreach (G.tail e)
  obtain ⟨h3, h4⟩ := G.unitPotential_bounds t b p hp hreach (G.head e)
  rw [abs_le, Network.current]
  constructor <;> linarith

#print axioms lowerTruncation_diff_bounds
#print axioms upperTruncation_diff_bounds
#print axioms intervalTruncation_sq_le
#print axioms Network.energy_intervalTruncation_le
#print axioms Network.dirichlet_interval_bounds
#print axioms Network.unitPotential_bounds
#print axioms Network.unitPotential_abs_current_le_one
end Theorie.Reseaux
