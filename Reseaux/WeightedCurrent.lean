import Reseaux.WeightedLaplacian
import Reseaux.ThomsonPrinciple

/-! # Weighted current, Kirchhoff and Green identities — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- B1. Weighted edge current over a commutative coefficient ring. -/
def Network.weightedCurrent
    (G : Network V E)
    {K : Type*} [CommRing K]
    (c : E → K) (p : V → K) (e : E) : K :=
  c e * (p (G.tail e) - p (G.head e))

/-- B1. Matrix representation of the weighted current. -/
theorem Network.weightedCurrent_eq_mulVec
    [Fintype V] [Fintype E] [DecidableEq E]
    (G : Network V E)
    {K : Type*} [CommRing K]
    (c : E → K) (p : V → K) :
    G.weightedCurrent c p =
      Matrix.diagonal c *ᵥ ((G.incidence K)ᵀ *ᵥ p) := by
  funext e
  unfold Network.weightedCurrent
  rw [← G.transpose_incidence_mulVec p e]
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- B1. Ohm law for a positive real conductance. -/
theorem Network.weightedCurrent_ohm
    (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (e : E)
    (hc : 0 < c e) :
    (c e)⁻¹ * G.weightedCurrent c p e =
      G.current p e := by
  rw [Network.weightedCurrent, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul]
  rfl

/-- B2. Divergence of the weighted current equals the weighted Laplacian. -/
theorem Network.incidence_weightedCurrent
    [Fintype V] [Fintype E]
    (G : Network V E)
    {K : Type*} [CommRing K]
    (c : E → K) (p : V → K) :
    G.incidence K *ᵥ G.weightedCurrent c p =
      G.weightedLaplacian c *ᵥ p := by
  classical
  rw [G.weightedCurrent_eq_mulVec, Network.weightedLaplacian,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- B2. Equivalence of the current and potential formulations of prescribed injection. -/
theorem Network.weightedCurrent_divergence_eq_iff
    [Fintype V] [Fintype E]
    (G : Network V E)
    {K : Type*} [CommRing K]
    (c : E → K) (p j : V → K) :
    G.incidence K *ᵥ G.weightedCurrent c p = j ↔
      G.weightedLaplacian c *ᵥ p = j := by
  rw [G.incidence_weightedCurrent]

/-- B3. Global conservation for every edge flow. -/
theorem Network.sum_incidence_mulVec
    [Fintype V] [Fintype E]
    (G : Network V E)
    {K : Type*} [CommRing K] (f : E → K) :
    (∑ v : V, (G.incidence K *ᵥ f) v) = 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, G.incidence_column_sum, zero_mul, Finset.sum_const_zero]

/-- B4a. Oriented voltage drops telescope along a closed walk. -/
theorem Network.sum_oriented_voltage_closed
    (G : Network V E)
    {K : Type*} [CommRing K]
    (p : V → K) (n : ℕ)
    (v : Fin (n + 1) → V)
    (e : Fin n → E) (m : Fin n → Bool)
    (ht : ∀ i,
      v i.castSucc =
        if m i then G.head (e i) else G.tail (e i))
    (hh : ∀ i,
      v i.succ =
        if m i then G.tail (e i) else G.head (e i))
    (hc : v 0 = v (Fin.last n)) :
    (∑ i : Fin n,
      if m i then
        -(p (G.tail (e i)) - p (G.head (e i)))
      else
        p (G.tail (e i)) - p (G.head (e i))) = 0 := by
  have hstep (i : Fin n) :
      (if m i then -(p (G.tail (e i)) - p (G.head (e i)))
        else p (G.tail (e i)) - p (G.head (e i))) =
      p (v i.castSucc) - p (v i.succ) := by
    rw [ht i, hh i]
    cases m i <;> simp
  simp only [hstep]
  have htel (N : ℕ) (w : Fin (N + 1) → K) :
      (∑ i : Fin N, (w i.castSucc - w i.succ)) =
        w 0 - w (Fin.last N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      rw [← show (∑ i : Fin N, ((fun j : Fin (N + 1) => w j.castSucc) i.castSucc -
          (fun j : Fin (N + 1) => w j.castSucc) i.succ)) =
          (∑ i : Fin N, (w i.castSucc.castSucc - w i.castSucc.succ)) from rfl]
      rw [ih (fun j : Fin (N + 1) => w j.castSucc)]
      simp
  rw [htel n (fun i => p (v i)), hc, sub_self]

/-- B4b. Kirchhoff voltage law in resistive form. -/
theorem Network.sum_oriented_resistive_voltage_closed
    (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (n : ℕ)
    (v : Fin (n + 1) → V)
    (e : Fin n → E) (m : Fin n → Bool)
    (ht : ∀ i,
      v i.castSucc =
        if m i then G.head (e i) else G.tail (e i))
    (hh : ∀ i,
      v i.succ =
        if m i then G.tail (e i) else G.head (e i))
    (hc : v 0 = v (Fin.last n))
    (hpos : ∀ a : E, 0 < c a) :
    (∑ i : Fin n,
      if m i then
        -((c (e i))⁻¹ * G.weightedCurrent c p (e i))
      else
        (c (e i))⁻¹ * G.weightedCurrent c p (e i)) = 0 := by
  simp only [G.weightedCurrent_ohm c p _ (hpos _), Network.current]
  exact G.sum_oriented_voltage_closed p n v e m ht hh hc

/-- B4c. Resistive orthogonality to every divergence-free flow. -/
theorem Network.weightedCurrent_orthogonal_of_flow_divergence_zero
    [Fintype V] [Fintype E]
    (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (k : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hk : G.incidence ℝ *ᵥ k = 0) :
    (∑ e : E,
      (c e)⁻¹ * G.weightedCurrent c p e * k e) = 0 := by
  simp only [G.weightedCurrent_ohm c p _ (hc _)]
  exact G.current_orthogonal_of_flow_divergence_zero p k hk

/-- B5a. Green identity in resistive current form. -/
theorem Network.weightedCurrent_green
    [Fintype V] [Fintype E]
    (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (f : E → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    (∑ v : V, p v * (G.incidence ℝ *ᵥ f) v) =
      ∑ e : E,
        (c e)⁻¹ * G.weightedCurrent c p e * f e := by
  simp only [G.weightedCurrent_ohm c p _ (hc _)]
  exact (G.sum_current_mul_flow p f).symm

/-- B5b. Bilinear Green identity for arbitrary real weights. -/
theorem Network.weightedLaplacian_green
    [Fintype V] [Fintype E]
    (G : Network V E)
    (c : E → ℝ) (p q : V → ℝ) :
    (∑ v : V, p v * (G.weightedLaplacian c *ᵥ q) v) =
      ∑ e : E, c e * G.current p e * G.current q e := by
  rw [← G.incidence_weightedCurrent, ← G.sum_current_mul_flow]
  apply Finset.sum_congr rfl
  intro e _
  unfold Network.weightedCurrent Network.current
  ring

/-- The total weighted Laplacian injection is zero. -/
theorem Network.sum_weightedLaplacian_mulVec
    [Fintype V] [Fintype E]
    (G : Network V E)
    {K : Type*} [CommRing K]
    (c : E → K) (p : V → K) :
    (∑ v : V, (G.weightedLaplacian c *ᵥ p) v) = 0 := by
  rw [← G.incidence_weightedCurrent c p]
  exact G.sum_incidence_mulVec (G.weightedCurrent c p)

/-- E5. Every loop carries zero weighted electrical current. -/
theorem Network.weightedCurrent_loop
    (G : Network V E) (c : E → ℝ) (p : V → ℝ) (e : E)
    (he : G.tail e = G.head e) :
    G.weightedCurrent c p e = 0 := by
  simp [Network.weightedCurrent, he]

/-- H1. Unit conductances recover the ordinary oriented current. -/
theorem Network.weightedCurrent_one
    (G : Network V E) (p : V → ℝ) :
    G.weightedCurrent (fun _ : E => 1) p = G.current p := by
  funext e
  simp [Network.weightedCurrent, Network.current]

/-- H2. Weighted currents transform with the orientation sign. -/
theorem Network.weightedCurrent_reorient
    (G : Network V E) (c : E → ℝ) (m : E → Bool) (p : V → ℝ) (e : E) :
    (G.reorient m).weightedCurrent c p e =
      if m e then -G.weightedCurrent c p e else G.weightedCurrent c p e := by
  cases hm : m e <;> simp [Network.weightedCurrent, Network.reorient, hm, mul_sub]

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedCurrent
#print axioms Theorie.Reseaux.Network.weightedCurrent_eq_mulVec
#print axioms Theorie.Reseaux.Network.weightedCurrent_ohm
#print axioms Theorie.Reseaux.Network.incidence_weightedCurrent
#print axioms Theorie.Reseaux.Network.weightedCurrent_divergence_eq_iff
#print axioms Theorie.Reseaux.Network.sum_incidence_mulVec
#print axioms Theorie.Reseaux.Network.sum_oriented_voltage_closed
#print axioms Theorie.Reseaux.Network.sum_oriented_resistive_voltage_closed
#print axioms Theorie.Reseaux.Network.weightedCurrent_orthogonal_of_flow_divergence_zero
#print axioms Theorie.Reseaux.Network.weightedCurrent_green
#print axioms Theorie.Reseaux.Network.weightedLaplacian_green
#print axioms Theorie.Reseaux.Network.sum_weightedLaplacian_mulVec
#print axioms Theorie.Reseaux.Network.weightedCurrent_loop
#print axioms Theorie.Reseaux.Network.weightedCurrent_one
#print axioms Theorie.Reseaux.Network.weightedCurrent_reorient
