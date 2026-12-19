import Reseaux.WeightedDirichlet
import Reseaux.PotentialBounds

/-! # Weighted Dirichlet principle and potential bounds — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- D1. Orthogonal decomposition of weighted potential energy. -/
theorem Network.weightedEnergy_eq_add_of_harmonic
    [Fintype V] [Fintype E] (G : Network V E)
    (S : Set V) (c : E → ℝ) (p q : V → ℝ)
    (hS : ∀ a ∈ S, q a = p a)
    (hp : ∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ p) a = 0) :
    G.weightedEnergy c q = G.weightedEnergy c p + G.weightedEnergy c (q - p) := by
  classical
  have hcross : (∑ e : E, c e * G.current (q - p) e * G.current p e) = 0 := by
    rw [← G.weightedLaplacian_green c (q - p) p]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a ∈ S
    · simp [Pi.sub_apply, hS a ha]
    · rw [hp a ha, mul_zero]
  calc
    G.weightedEnergy c q = ∑ e : E, (c e * (G.current p e)^2 +
        c e * (G.current (q - p) e)^2 +
        2 * (c e * G.current (q - p) e * G.current p e)) := by
      unfold Network.weightedEnergy
      apply Finset.sum_congr rfl
      intro e _
      simp only [Network.current, Pi.sub_apply]
      ring
    _ = G.weightedEnergy c p + G.weightedEnergy c (q - p) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
      rfl

/-- D2. Harmonic potentials minimize weighted energy at fixed boundary values. -/
theorem Network.weightedEnergy_le_of_harmonic
    [Fintype V] [Fintype E] (G : Network V E)
    (S : Set V) (c : E → ℝ) (p q : V → ℝ)
    (hc : ∀ e : E, 0 ≤ c e)
    (hS : ∀ a ∈ S, q a = p a)
    (hp : ∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ p) a = 0) :
    G.weightedEnergy c p ≤ G.weightedEnergy c q := by
  rw [G.weightedEnergy_eq_add_of_harmonic S c p q hS hp]
  exact le_add_of_nonneg_right (G.weightedEnergy_nonneg c (q - p) hc)

/-- D3. Equality of energies characterizes equality of edge differences. -/
theorem Network.weightedEnergy_eq_iff_current_eq_of_harmonic
    [Fintype V] [Fintype E] (G : Network V E)
    (S : Set V) (c : E → ℝ) (p q : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hS : ∀ a ∈ S, q a = p a)
    (hp : ∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ p) a = 0) :
    G.weightedEnergy c q = G.weightedEnergy c p ↔ G.current q = G.current p := by
  rw [G.weightedEnergy_eq_add_of_harmonic S c p q hS hp]
  constructor
  · intro h
    have hz : G.weightedEnergy c (q - p) = 0 := by linarith
    have hg := (G.weightedEnergy_eq_zero_iff c (q - p) hc).mp hz
    funext e
    have he := hg e
    change G.current (fun a => q a - p a) e = 0 at he
    rw [G.current_sub] at he
    exact sub_eq_zero.mp he
  · intro h
    have hz : G.weightedEnergy c (q - p) = 0 := by
      apply (G.weightedEnergy_eq_zero_iff c (q - p) hc).mpr
      intro e
      change G.current (fun a => q a - p a) e = 0
      rw [G.current_sub, congrFun h e, sub_self]
    rw [hz, add_zero]

/-- D3. Boundary accessibility gives uniqueness of the minimizing potential. -/
theorem Network.eq_of_weightedEnergy_eq_of_harmonic
    [Fintype V] [Fintype E] (G : Network V E)
    (S : Set V) (c : E → ℝ) (p q : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hS : ∀ a ∈ S, q a = p a)
    (hp : ∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ p) a = 0)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b)
    (hE : G.weightedEnergy c q = G.weightedEnergy c p) : q = p := by
  have hg := (G.weightedEnergy_eq_iff_current_eq_of_harmonic S c p q hc hS hp).mp hE
  have hz : ∀ e : E, G.current (q - p) e = 0 := by
    intro e
    change G.current (fun a => q a - p a) e = 0
    rw [G.current_sub, congrFun hg e, sub_self]
  funext a
  obtain ⟨b, hb, hr⟩ := hreach a
  have he := G.potential_eq_of_reaches (q - p) hz hr
  change q a - p a = q b - p b at he
  linarith [hS b hb]

/-- D4. Interval truncation does not increase weighted potential energy. -/
theorem Network.weightedEnergy_intervalTruncation_le
    [Fintype E] (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (L U : ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    G.weightedEnergy c (fun v => max L (min U (p v))) ≤ G.weightedEnergy c p := by
  unfold Network.weightedEnergy
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_left
    (intervalTruncation_sq_le (p (G.tail e)) (p (G.head e)) L U) (hc e)

/-- D4. Weighted maximum and minimum principle for accessible boundary. -/
theorem Network.weightedDirichlet_interval_bounds
    [Fintype V] [Fintype E] (G : Network V E)
    (S : Set V) (c : E → ℝ) (p : V → ℝ) (L U : ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hS : ∀ a ∈ S, L ≤ p a ∧ p a ≤ U)
    (hp : ∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ p) a = 0)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b)
    (v : V) : L ≤ p v ∧ p v ≤ U := by
  let q : V → ℝ := fun a => max L (min U (p a))
  have hqS : ∀ a ∈ S, q a = p a := by
    intro a ha
    obtain ⟨hL, hU⟩ := hS a ha
    change max L (min U (p a)) = p a
    rw [min_eq_right hU, max_eq_right hL]
  have hE : G.weightedEnergy c q = G.weightedEnergy c p := le_antisymm
    (G.weightedEnergy_intervalTruncation_le c p L U (fun e => (hc e).le))
    (G.weightedEnergy_le_of_harmonic S c p q (fun e => (hc e).le) hqS hp)
  have he := G.eq_of_weightedEnergy_eq_of_harmonic S c p q hc hqS hp hreach hE
  have hv := congrFun he v
  change max L (min U (p v)) = p v at hv
  obtain ⟨b, hb, _⟩ := hreach v
  have hLU := (hS b hb).1.trans (hS b hb).2
  constructor
  · rw [← hv]
    exact le_max_left _ _
  · rw [← hv]
    exact max_le hLU (min_le_left _ _)

/-- D5. A weighted unit-voltage potential takes values in the unit interval. -/
theorem Network.weightedUnitPotential_bounds
    [Fintype V] [Fintype E] (G : Network V E)
    (c : E → ℝ) (a b : V) (p : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (ha : p a = 1) (hb : p b = 0)
    (hp : ∀ v : V, v ≠ a → v ≠ b → (G.weightedLaplacian c *ᵥ p) v = 0)
    (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (v : V) : 0 ≤ p v ∧ p v ≤ 1 := by
  apply G.weightedDirichlet_interval_bounds ({a,b} : Set V) c p 0 1 hc
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · rw [ha]; norm_num
    · rw [hb]; norm_num
  · intro w hw
    apply hp w
    · intro h; exact hw (by simp [h])
    · intro h; exact hw (by simp [h])
  · intro w
    rcases hreach w with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩

/-- D5. Edge differences of a weighted unit-voltage potential are bounded by one. -/
theorem Network.weightedUnitPotential_abs_gradient_le_one
    [Fintype V] [Fintype E] (G : Network V E)
    (c : E → ℝ) (a b : V) (p : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (ha : p a = 1) (hb : p b = 0)
    (hp : ∀ v : V, v ≠ a → v ≠ b → (G.weightedLaplacian c *ᵥ p) v = 0)
    (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (e : E) : |G.current p e| ≤ 1 := by
  obtain ⟨h1, h2⟩ := G.weightedUnitPotential_bounds c a b p hc ha hb hp hreach (G.tail e)
  obtain ⟨h3, h4⟩ := G.weightedUnitPotential_bounds c a b p hc ha hb hp hreach (G.head e)
  rw [abs_le, Network.current]
  constructor <;> linarith

/-- D5. Physical current is bounded by the conductance of its edge. -/
theorem Network.weightedUnitPotential_abs_current_le
    [Fintype V] [Fintype E] (G : Network V E)
    (c : E → ℝ) (a b : V) (p : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (ha : p a = 1) (hb : p b = 0)
    (hp : ∀ v : V, v ≠ a → v ≠ b → (G.weightedLaplacian c *ᵥ p) v = 0)
    (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (e : E) : |G.weightedCurrent c p e| ≤ c e := by
  have hg := G.weightedUnitPotential_abs_gradient_le_one c a b p hc ha hb hp hreach e
  change |c e * G.current p e| ≤ c e
  rw [abs_mul, abs_of_pos (hc e)]
  calc
    c e * |G.current p e| ≤ c e * 1 := mul_le_mul_of_nonneg_left hg (hc e).le
    _ = c e := mul_one _

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedEnergy_eq_add_of_harmonic
#print axioms Theorie.Reseaux.Network.weightedEnergy_le_of_harmonic
#print axioms Theorie.Reseaux.Network.weightedEnergy_eq_iff_current_eq_of_harmonic
#print axioms Theorie.Reseaux.Network.eq_of_weightedEnergy_eq_of_harmonic
#print axioms Theorie.Reseaux.Network.weightedEnergy_intervalTruncation_le
#print axioms Theorie.Reseaux.Network.weightedDirichlet_interval_bounds
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_bounds
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_abs_gradient_le_one
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_abs_current_le
