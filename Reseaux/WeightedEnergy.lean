import Reseaux.WeightedCurrent
import Mathlib.Analysis.Matrix.PosDef

/-! # Weighted potential and flow energies — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Weighted energy of a vertex potential. -/
noncomputable def Network.weightedEnergy
    [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K]
    (c : E → K) (p : V → K) : K :=
  ∑ e : E, c e * (p (G.tail e) - p (G.head e)) ^ 2

/-- Weighted energy of an arbitrary edge flow. Inversion is totalized.
    The resistive physical interpretation and strict energy conclusions require
    strictly positive conductances; zero conductance is not an open circuit here. -/
noncomputable def weightedFlowEnergy
    [Fintype E]
    {K : Type*} [Field K]
    (c f : E → K) : K :=
  ∑ e : E, (c e)⁻¹ * (f e) ^ 2

/-- The weighted Laplacian quadratic form equals potential energy. -/
theorem Network.weightedLaplacian_quadratic_eq_energy
    [Fintype V] [Fintype E]
    (G : Network V E)
    {K : Type*} [CommRing K]
    (c : E → K) (p : V → K) :
    (∑ v : V, p v * (G.weightedLaplacian c *ᵥ p) v) =
      G.weightedEnergy c p := by
  classical
  rw [← G.incidence_weightedCurrent c p]
  unfold Network.weightedEnergy
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  calc
    (∑ v : V, p v * (G.incidence K v e * G.weightedCurrent c p e)) =
        (∑ v : V, G.incidence K v e * p v) * G.weightedCurrent c p e := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ((G.incidence K)ᵀ *ᵥ p) e * G.weightedCurrent c p e := rfl
    _ = c e * (p (G.tail e) - p (G.head e)) ^ 2 := by
      rw [G.transpose_incidence_mulVec]
      unfold Network.weightedCurrent
      ring

/-- Potential energy equals the energy of its weighted electric current. -/
theorem Network.weightedEnergy_eq_flowEnergy
    [Fintype E] (G : Network V E)
    {K : Type*} [Field K]
    (c : E → K) (p : V → K)
    (hc : ∀ e : E, c e ≠ 0) :
    G.weightedEnergy c p =
      weightedFlowEnergy c (G.weightedCurrent c p) := by
  unfold Network.weightedEnergy weightedFlowEnergy
  apply Finset.sum_congr rfl
  intro e _
  unfold Network.weightedCurrent
  field_simp [hc e]

/-- Weighted potential energy is nonnegative for nonnegative conductances. -/
theorem Network.weightedEnergy_nonneg
    [Fintype E] (G : Network V E)
    (c : E → ℝ) (p : V → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 ≤ G.weightedEnergy c p := by
  unfold Network.weightedEnergy
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (sq_nonneg _))

/-- The weighted Laplacian is positive semidefinite. -/
theorem Network.weightedLaplacian_posSemidef
    [Fintype V] [Fintype E]
    (G : Network V E)
    (c : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    (G.weightedLaplacian c).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change (G.weightedLaplacian c)ᴴ = G.weightedLaplacian c
    ext i j
    change star (G.weightedLaplacian c j i) = G.weightedLaplacian c i j
    rw [star_trivial]
    exact congrFun (congrFun (G.weightedLaplacian_transpose c) i) j
  · intro p
    simpa [dotProduct, G.weightedLaplacian_quadratic_eq_energy] using G.weightedEnergy_nonneg c p hc

/-- For positive conductances, zero energy means zero edge differences. -/
theorem Network.weightedEnergy_eq_zero_iff
    [Fintype E] (G : Network V E)
    (c : E → ℝ) (p : V → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    G.weightedEnergy c p = 0 ↔
      ∀ e : E, G.current p e = 0 := by
  classical
  constructor
  · intro h e
    have hb : c e * (G.current p e) ^ 2 ≤ G.weightedEnergy c p := by
      unfold Network.weightedEnergy
      exact Finset.single_le_sum (fun i _ => mul_nonneg (hc i).le (sq_nonneg _)) (Finset.mem_univ e)
    rw [h] at hb
    by_contra hn
    have hp : 0 < (G.current p e) ^ 2 := by positivity
    exact (not_lt_of_ge hb) (mul_pos (hc e) hp)
  · intro h
    unfold Network.weightedEnergy
    apply Finset.sum_eq_zero
    intro e _
    change c e * (G.current p e) ^ 2 = 0
    simp [h e]

/-- The kernel of the weighted Laplacian consists of zero-gradient potentials. -/
theorem Network.weightedLaplacian_mulVec_eq_zero_iff_current
    [Fintype V] [Fintype E]
    (G : Network V E)
    (c : E → ℝ) (p : V → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    G.weightedLaplacian c *ᵥ p = 0 ↔
      ∀ e : E, G.current p e = 0 := by
  constructor
  · intro h
    apply (G.weightedEnergy_eq_zero_iff c p hc).mp
    rw [← G.weightedLaplacian_quadratic_eq_energy c p, h]
    simp
  · intro h
    have hz : G.weightedCurrent c p = 0 := by
      funext e
      change c e * G.current p e = 0
      rw [h e, mul_zero]
    rw [← G.incidence_weightedCurrent c p, hz, Matrix.mulVec_zero]

/-- The kernel consists exactly of potentials constant on each connected component. -/
theorem Network.weightedLaplacian_mulVec_eq_zero_iff_reaches
    [Fintype V] [Fintype E]
    (G : Network V E)
    (c : E → ℝ) (p : V → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    G.weightedLaplacian c *ᵥ p = 0 ↔
      ∀ a b : V, G.Reaches a b → p a = p b := by
  rw [G.weightedLaplacian_mulVec_eq_zero_iff_current c p hc]
  constructor
  · intro h a b hab
    exact G.potential_eq_of_reaches p h hab
  · intro h e
    have hr : G.Reaches (G.tail e) (G.head e) :=
      Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
    unfold Network.current
    exact sub_eq_zero.mpr (h _ _ hr)

/-- E3. Weighted flow energy is nonnegative for nonnegative conductances. -/
theorem weightedFlowEnergy_nonneg
    [Fintype E] (c f : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 ≤ weightedFlowEnergy c f := by
  unfold weightedFlowEnergy
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (inv_nonneg.mpr (hc e)) (sq_nonneg _))

/-- E4. With positive conductances, zero flow energy means zero flow. -/
theorem weightedFlowEnergy_eq_zero_iff
    [Fintype E] (c f : E → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    weightedFlowEnergy c f = 0 ↔ f = 0 := by
  classical
  constructor
  · intro h
    funext e
    change f e = 0
    have hb : (c e)⁻¹ * (f e)^2 ≤ weightedFlowEnergy c f := by
      unfold weightedFlowEnergy
      exact Finset.single_le_sum
        (fun i _ => mul_nonneg (inv_pos.mpr (hc i)).le (sq_nonneg _))
        (Finset.mem_univ e)
    rw [h] at hb
    by_contra hn
    have hp : 0 < (f e)^2 := by positivity
    exact (not_lt_of_ge hb) (mul_pos (inv_pos.mpr (hc e)) hp)
  · intro h
    rw [h]
    unfold weightedFlowEnergy
    simp

section PotentialEnergyProperties

variable [Fintype E]

/-- Reversing all potential differences preserves weighted energy. -/
theorem Network.weightedEnergy_const_sub (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (k : ℝ) :
    G.weightedEnergy c (fun v => k - p v) = G.weightedEnergy c p := by
  unfold Network.weightedEnergy
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- F11. Potential energy is monotone in the edge conductances. -/
theorem Network.weightedEnergy_mono (G : Network V E)
    (c d : E → ℝ) (p : V → ℝ) (hcd : ∀ e : E, c e ≤ d e) :
    G.weightedEnergy c p ≤ G.weightedEnergy d p := by
  unfold Network.weightedEnergy
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_right (hcd e) (sq_nonneg _)

end PotentialEnergyProperties

/-- H1. Unit conductances recover ordinary potential energy. -/
theorem Network.weightedEnergy_one
    [Fintype E] (G : Network V E) (p : V → ℝ) :
    G.weightedEnergy (fun _ : E => 1) p = G.energy p := by
  simp [Network.weightedEnergy, Network.energy, Network.current]

/-- H1. Unit conductances recover ordinary flow energy. -/
theorem weightedFlowEnergy_one
    [Fintype E] (j : E → ℝ) :
    weightedFlowEnergy (fun _ : E => 1) j = flowEnergy j := by
  simp [weightedFlowEnergy, flowEnergy]

/-- H2. Weighted potential energy is orientation independent. -/
theorem Network.weightedEnergy_reorient
    [Fintype E] (G : Network V E) (c : E → ℝ) (m : E → Bool) (p : V → ℝ) :
    (G.reorient m).weightedEnergy c p = G.weightedEnergy c p := by
  unfold Network.weightedEnergy
  apply Finset.sum_congr rfl
  intro e _
  cases hm : m e
  · simp [Network.reorient, hm]
  · simp [Network.reorient, hm]
    ring_nf
    simp

/-- H2. Reversing flow signs preserves weighted flow energy. -/
theorem weightedFlowEnergy_reorient
    [Fintype E] (c j : E → ℝ) (m : E → Bool) :
    weightedFlowEnergy c (fun e => if m e then -j e else j e) =
      weightedFlowEnergy c j := by
  unfold weightedFlowEnergy
  apply Finset.sum_congr rfl
  intro e _
  cases hm : m e <;> simp [hm]

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedEnergy
#print axioms Theorie.Reseaux.weightedFlowEnergy
#print axioms Theorie.Reseaux.Network.weightedLaplacian_quadratic_eq_energy
#print axioms Theorie.Reseaux.Network.weightedEnergy_eq_flowEnergy
#print axioms Theorie.Reseaux.Network.weightedEnergy_nonneg
#print axioms Theorie.Reseaux.Network.weightedLaplacian_posSemidef
#print axioms Theorie.Reseaux.Network.weightedEnergy_eq_zero_iff
#print axioms Theorie.Reseaux.Network.weightedLaplacian_mulVec_eq_zero_iff_current
#print axioms Theorie.Reseaux.Network.weightedLaplacian_mulVec_eq_zero_iff_reaches
#print axioms Theorie.Reseaux.weightedFlowEnergy_nonneg
#print axioms Theorie.Reseaux.weightedFlowEnergy_eq_zero_iff
#print axioms Theorie.Reseaux.Network.weightedEnergy_const_sub
#print axioms Theorie.Reseaux.Network.weightedEnergy_mono
#print axioms Theorie.Reseaux.Network.weightedEnergy_one
#print axioms Theorie.Reseaux.weightedFlowEnergy_one
#print axioms Theorie.Reseaux.Network.weightedEnergy_reorient
#print axioms Theorie.Reseaux.weightedFlowEnergy_reorient
