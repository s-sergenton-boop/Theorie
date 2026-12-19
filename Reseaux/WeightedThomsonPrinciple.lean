import Reseaux.WeightedEnergy

/-! # Weighted Thomson principle — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- E1. Resistive orthogonality for flows of the same divergence. -/
theorem Network.weightedCurrent_orthogonal_of_same_divergence
    [Fintype V] [Fintype E] (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (f : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hf : G.incidence ℝ *ᵥ f = G.incidence ℝ *ᵥ G.weightedCurrent c p) :
    (∑ e : E, (c e)⁻¹ * G.weightedCurrent c p e *
      (f e - G.weightedCurrent c p e)) = 0 := by
  have hk : G.incidence ℝ *ᵥ (f - G.weightedCurrent c p) = 0 := by
    rw [Matrix.mulVec_sub, hf, sub_self]
  exact G.weightedCurrent_orthogonal_of_flow_divergence_zero
    c p (f - G.weightedCurrent c p) hc hk

/-- E2. Orthogonal decomposition of weighted flow energy. -/
theorem Network.weightedFlowEnergy_eq_add_of_same_divergence
    [Fintype V] [Fintype E] (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (f : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hf : G.incidence ℝ *ᵥ f = G.incidence ℝ *ᵥ G.weightedCurrent c p) :
    weightedFlowEnergy c f = weightedFlowEnergy c (G.weightedCurrent c p) +
      weightedFlowEnergy c (f - G.weightedCurrent c p) := by
  have hcross := G.weightedCurrent_orthogonal_of_same_divergence c p f hc hf
  calc
    weightedFlowEnergy c f = ∑ e : E,
        ((c e)⁻¹ * (G.weightedCurrent c p e)^2 +
        (c e)⁻¹ * (f e - G.weightedCurrent c p e)^2 +
        2 * ((c e)⁻¹ * G.weightedCurrent c p e *
          (f e - G.weightedCurrent c p e))) := by
      unfold weightedFlowEnergy
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = weightedFlowEnergy c (G.weightedCurrent c p) +
        weightedFlowEnergy c (f - G.weightedCurrent c p) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
      rfl

/-- E3. Electrical current minimizes flow energy at fixed divergence. -/
theorem Network.weightedFlowEnergy_le_of_same_divergence
    [Fintype V] [Fintype E] (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (f : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hf : G.incidence ℝ *ᵥ f = G.incidence ℝ *ᵥ G.weightedCurrent c p) :
    weightedFlowEnergy c (G.weightedCurrent c p) ≤ weightedFlowEnergy c f := by
  rw [G.weightedFlowEnergy_eq_add_of_same_divergence c p f hc hf]
  exact le_add_of_nonneg_right
    (weightedFlowEnergy_nonneg c (f - G.weightedCurrent c p) (fun e => (hc e).le))

/-- E4. Equality in the weighted Thomson principle characterizes the current. -/
theorem Network.weightedFlowEnergy_eq_iff_of_same_divergence
    [Fintype V] [Fintype E] (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (f : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hf : G.incidence ℝ *ᵥ f = G.incidence ℝ *ᵥ G.weightedCurrent c p) :
    weightedFlowEnergy c f = weightedFlowEnergy c (G.weightedCurrent c p) ↔
      f = G.weightedCurrent c p := by
  constructor
  · intro h
    have hd := G.weightedFlowEnergy_eq_add_of_same_divergence c p f hc hf
    have hz : weightedFlowEnergy c (f - G.weightedCurrent c p) = 0 := by linarith
    exact sub_eq_zero.mp ((weightedFlowEnergy_eq_zero_iff c _ hc).mp hz)
  · intro h
    rw [h]

/-- E5. At fixed divergence, the electrical current is characterized by
    resistive orthogonality to every divergence-free flow. -/
theorem Network.weightedCurrent_eq_iff_orthogonal_of_same_divergence
    [Fintype V] [Fintype E] (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (f : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hf : G.incidence ℝ *ᵥ f = G.incidence ℝ *ᵥ G.weightedCurrent c p) :
    f = G.weightedCurrent c p ↔
      ∀ k : E → ℝ, G.incidence ℝ *ᵥ k = 0 →
        (∑ e : E, (c e)⁻¹ * f e * k e) = 0 := by
  constructor
  · intro h k hk
    rw [h]
    exact G.weightedCurrent_orthogonal_of_flow_divergence_zero c p k hc hk
  · intro h
    let k : E → ℝ := f - G.weightedCurrent c p
    have hk : G.incidence ℝ *ᵥ k = 0 := by
      dsimp only [k]
      rw [Matrix.mulVec_sub, hf, sub_self]
    have hfk := h k hk
    have hik := G.weightedCurrent_orthogonal_of_flow_divergence_zero c p k hc hk
    have hz : weightedFlowEnergy c k = 0 := by
      calc
        weightedFlowEnergy c k = (∑ e : E, (c e)⁻¹ * f e * k e) -
            (∑ e : E, (c e)⁻¹ * G.weightedCurrent c p e * k e) := by
          unfold weightedFlowEnergy
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro e _
          simp only [k, Pi.sub_apply]
          ring
        _ = 0 := by rw [hfk, hik, sub_self]
    have hk0 := (weightedFlowEnergy_eq_zero_iff c k hc).mp hz
    change f - G.weightedCurrent c p = 0 at hk0
    exact sub_eq_zero.mp hk0

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedCurrent_orthogonal_of_same_divergence
#print axioms Theorie.Reseaux.Network.weightedFlowEnergy_eq_add_of_same_divergence
#print axioms Theorie.Reseaux.Network.weightedFlowEnergy_le_of_same_divergence
#print axioms Theorie.Reseaux.Network.weightedFlowEnergy_eq_iff_of_same_divergence
#print axioms Theorie.Reseaux.Network.weightedCurrent_eq_iff_orthogonal_of_same_divergence
