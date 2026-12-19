import Reseaux.WeightedDirichletPrinciple
import Reseaux.WeightedThomsonPrinciple
import Reseaux.EffectiveResistanceProperties

/-! # Weighted effective conductance, resistance and unit current — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

section TwoPoles

variable [Fintype V] [Fintype E]

/-- F1. Weighted unit-voltage potential. -/
def Network.IsWeightedUnitPotential (G : Network V E)
    (c : E → ℝ) (a b : V) (u : V → ℝ) : Prop :=
  u a = 1 ∧ u b = 0 ∧
    ∀ v : V, v ≠ a → v ≠ b → (G.weightedLaplacian c *ᵥ u) v = 0

/-- F1. Canonical weighted unit-voltage potential from the reduced inverse. -/
noncomputable def Network.weightedUnitPotential (G : Network V E)
    (c : E → ℝ) (a b : V)
    (_hc : ∀ e : E, 0 < c e) (_hne : a ≠ b)
    (_hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) : V → ℝ := by
  classical
  exact G.weightedDirichletPotential {a, b} c
    (fun v => if v = a then 1 else 0) (fun _ => 0)

/-- F1. The canonical potential satisfies the unit-voltage equations. -/
theorem Network.weightedUnitPotential_spec (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.IsWeightedUnitPotential c a b (G.weightedUnitPotential c a b hc hne hr) := by
  classical
  have hreach : ∀ v : V, ∃ w : V, w ∈ ({a, b} : Finset V) ∧ G.Reaches v w := by
    intro v
    rcases hr v with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
  have hs := G.weightedDirichletPotential_spec {a, b} c
    (fun v => if v = a then 1 else 0) (fun _ => 0) hc hreach
  unfold Network.weightedUnitPotential Network.IsWeightedUnitPotential
  refine ⟨?_, ?_, ?_⟩
  · simpa using hs.1 a (by simp)
  · simpa [Ne.symm hne] using hs.1 b (by simp)
  · intro v hva hvb
    exact hs.2 v (by simp [hva, hvb])

/-- F1. Uniqueness under accessibility of the two-pole boundary. -/
theorem Network.weightedUnitPotential_unique (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (p q : V → ℝ) (hp : G.IsWeightedUnitPotential c a b p)
    (hq : G.IsWeightedUnitPotential c a b q) : p = q := by
  apply G.weightedDirichlet_unique ({a, b} : Set V) c p q hc
  · intro v
    rcases hr v with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hp.1.trans hq.1.symm
    · exact hp.2.1.trans hq.2.1.symm
  · intro v hv
    have hva : v ≠ a := fun h => hv (by simp [h])
    have hvb : v ≠ b := fun h => hv (by simp [h])
    rw [hp.2.2 v hva hvb, hq.2.2 v hva hvb]

/-- F1. Existence and uniqueness of the weighted unit-voltage potential. -/
theorem Network.existsUnique_weightedUnitPotential (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    ∃! p : V → ℝ, G.IsWeightedUnitPotential c a b p := by
  refine ⟨G.weightedUnitPotential c a b hc hne hr,
    G.weightedUnitPotential_spec c a b hc hne hr, ?_⟩
  intro p hp
  exact G.weightedUnitPotential_unique c a b hc hr p _ hp
    (G.weightedUnitPotential_spec c a b hc hne hr)

/-- F2. Effective conductance is the injection at the voltage-one pole. -/
noncomputable def Network.weightedEffectiveConductance (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) : ℝ :=
  (G.weightedLaplacian c *ᵥ G.weightedUnitPotential c a b hc hne hr) a

/-- F2. Conductance can be computed from any weighted unit-voltage solution. -/
theorem Network.weightedEffectiveConductance_eq_of_unitPotential (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (p : V → ℝ) (hp : G.IsWeightedUnitPotential c a b p) :
    G.weightedEffectiveConductance c a b hc hne hr = (G.weightedLaplacian c *ᵥ p) a := by
  unfold Network.weightedEffectiveConductance
  rw [G.weightedUnitPotential_unique c a b hc hr _ p
    (G.weightedUnitPotential_spec c a b hc hne hr) hp]

/-- F2. The injection at the voltage-zero pole is the opposite conductance. -/
theorem Network.weightedUnitPotential_sink (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    (G.weightedLaplacian c *ᵥ G.weightedUnitPotential c a b hc hne hr) b =
      -G.weightedEffectiveConductance c a b hc hne hr := by
  classical
  let u := G.weightedUnitPotential c a b hc hne hr
  let j := G.weightedLaplacian c *ᵥ u
  have hu := G.weightedUnitPotential_spec c a b hc hne hr
  have hsum : (∑ v : V, j v) = j a + j b := by
    calc
      _ = ∑ v : V, ((if v = a then j a else 0) + (if v = b then j b else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hva : v = a
        · subst v
          simp [hne]
        · by_cases hvb : v = b
          · subst v
            simp [hva]
          · have hz : j v = 0 := hu.2.2 v hva hvb
            simp [hva, hvb, hz]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hz : (∑ v : V, j v) = 0 := G.sum_weightedLaplacian_mulVec c u
  rw [hsum] at hz
  change j b = -j a
  linarith

/-- F3. Effective conductance equals the energy of the canonical potential. -/
theorem Network.weightedEffectiveConductance_eq_energy (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.weightedEffectiveConductance c a b hc hne hr =
      G.weightedEnergy c (G.weightedUnitPotential c a b hc hne hr) := by
  classical
  let u := G.weightedUnitPotential c a b hc hne hr
  have hu : G.IsWeightedUnitPotential c a b u := G.weightedUnitPotential_spec c a b hc hne hr
  change (G.weightedLaplacian c *ᵥ u) a = G.weightedEnergy c u
  rw [← G.weightedLaplacian_quadratic_eq_energy c u, Finset.sum_eq_single a]
  · rw [hu.1, one_mul]
  · intro v _ hva
    by_cases hvb : v = b
    · subst v
      rw [hu.2.1, zero_mul]
    · rw [hu.2.2 v hva hvb, mul_zero]
  · simp

/-- F4. Effective conductance is the minimum unit-voltage energy. -/
theorem Network.weightedEffectiveConductance_le_energy (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (p : V → ℝ) (ha : p a = 1) (hb : p b = 0) :
    G.weightedEffectiveConductance c a b hc hne hr ≤ G.weightedEnergy c p := by
  rw [G.weightedEffectiveConductance_eq_energy]
  let u := G.weightedUnitPotential c a b hc hne hr
  have hu : G.IsWeightedUnitPotential c a b u := G.weightedUnitPotential_spec c a b hc hne hr
  apply G.weightedEnergy_le_of_harmonic ({a, b} : Set V) c u p (fun e => (hc e).le)
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ha.trans hu.1.symm
    · exact hb.trans hu.2.1.symm
  · intro v hv
    exact hu.2.2 v (fun h => hv (by simp [h])) (fun h => hv (by simp [h]))

/-- F4. Equality in the unit-voltage minimum characterizes the canonical potential. -/
theorem Network.weightedEffectiveConductance_eq_energy_iff (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (p : V → ℝ) (ha : p a = 1) (hb : p b = 0) :
    G.weightedEnergy c p = G.weightedEffectiveConductance c a b hc hne hr ↔
      p = G.weightedUnitPotential c a b hc hne hr := by
  rw [G.weightedEffectiveConductance_eq_energy]
  let u := G.weightedUnitPotential c a b hc hne hr
  have hu : G.IsWeightedUnitPotential c a b u := G.weightedUnitPotential_spec c a b hc hne hr
  constructor
  · intro hE
    apply G.eq_of_weightedEnergy_eq_of_harmonic ({a, b} : Set V) c u p hc
    · intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact ha.trans hu.1.symm
      · exact hb.trans hu.2.1.symm
    · intro v hv
      exact hu.2.2 v (fun h => hv (by simp [h])) (fun h => hv (by simp [h]))
    · intro v
      rcases hr v with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨b, by simp, h⟩
    · exact hE
  · intro h
    rw [h]

/-- F5. Effective conductance is nonnegative. -/
theorem Network.weightedEffectiveConductance_nonneg (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    0 ≤ G.weightedEffectiveConductance c a b hc hne hr := by
  rw [G.weightedEffectiveConductance_eq_energy]
  exact G.weightedEnergy_nonneg c _ (fun e => (hc e).le)

/-- F5. Connected poles have strictly positive effective conductance. -/
theorem Network.weightedEffectiveConductance_pos (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    0 < G.weightedEffectiveConductance c a b hc hne hr := by
  rw [G.weightedEffectiveConductance_eq_energy]
  let u := G.weightedUnitPotential c a b hc hne hr
  change 0 < G.weightedEnergy c u
  by_contra hn
  have hz : G.weightedEnergy c u = 0 := le_antisymm (le_of_not_gt hn)
    (G.weightedEnergy_nonneg c u (fun e => (hc e).le))
  have he := G.potential_eq_of_reaches u ((G.weightedEnergy_eq_zero_iff c u hc).mp hz) hab
  have hu : G.IsWeightedUnitPotential c a b u := G.weightedUnitPotential_spec c a b hc hne hr
  rw [hu.1, hu.2.1] at he
  norm_num at he

/-- F5. Zero effective conductance is equivalent to disconnection of the poles. -/
theorem Network.weightedEffectiveConductance_eq_zero_iff (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.weightedEffectiveConductance c a b hc hne hr = 0 ↔ ¬ G.Reaches a b := by
  classical
  constructor
  · intro hz hab
    have hp := G.weightedEffectiveConductance_pos c a b hc hne hr hab
    linarith
  · intro hn
    let w : V → ℝ := fun v => if G.Reaches v b then 0 else 1
    have hwa : w a = 1 := by simp [w, hn]
    have hbb : G.Reaches b b := Relation.ReflTransGen.refl
    have hwb : w b = 0 := by simp [w, hbb]
    have hz : ∀ e : E, G.current w e = 0 := by
      intro e
      have hs : G.Step (G.tail e) (G.head e) := ⟨e, rfl, rfl⟩
      have he : G.Reaches (G.tail e) b ↔ G.Reaches (G.head e) b := by
        constructor
        · intro ht
          exact Relation.ReflTransGen.head (show G.Adj (G.head e) (G.tail e) from Or.inr hs) ht
        · intro hh
          exact Relation.ReflTransGen.head (show G.Adj (G.tail e) (G.head e) from Or.inl hs) hh
      simp [Network.current, w, he]
    have hE := (G.weightedEnergy_eq_zero_iff c w hc).mpr hz
    have hle := G.weightedEffectiveConductance_le_energy c a b hc hne hr w hwa hwb
    rw [hE] at hle
    exact le_antisymm hle (G.weightedEffectiveConductance_nonneg c a b hc hne hr)

/-- F7. Real weighted effective resistance for connected distinct poles. -/
noncomputable def Network.weightedEffectiveResistance (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (_hab : G.Reaches a b) : ℝ :=
  (G.weightedEffectiveConductance c a b hc hne hr)⁻¹

/-- F8. Potential normalized to unit injection. -/
noncomputable def Network.weightedUnitCurrentPotential (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (_hab : G.Reaches a b) : V → ℝ :=
  fun v => G.weightedUnitPotential c a b hc hne hr v /
    G.weightedEffectiveConductance c a b hc hne hr

/-- F8. Electrical flow associated with unit injection. -/
noncomputable def Network.weightedUnitFlow (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) : E → ℝ :=
  G.weightedCurrent c (G.weightedUnitCurrentPotential c a b hc hne hr hab)

section ConnectedPoles

variable (G : Network V E) (c : E → ℝ) (a b : V)
variable (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
variable (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
variable (hab : G.Reaches a b)

local notation "U₀" => G.weightedUnitPotential c a b hc hne hr
local notation "C₀" => G.weightedEffectiveConductance c a b hc hne hr
local notation "R₀" => G.weightedEffectiveResistance c a b hc hne hr hab
local notation "P₁" => G.weightedUnitCurrentPotential c a b hc hne hr hab
local notation "I₁" => G.weightedUnitFlow c a b hc hne hr hab

/-- F7. Weighted effective resistance is strictly positive. -/
theorem Network.weightedEffectiveResistance_pos : 0 < R₀ :=
  inv_pos.mpr (G.weightedEffectiveConductance_pos c a b hc hne hr hab)

/-- F8. The normalized potential has resistance as its voltage drop. -/
theorem Network.weightedUnitCurrentPotential_boundary :
    P₁ a = R₀ ∧ P₁ b = 0 := by
  have hu := G.weightedUnitPotential_spec c a b hc hne hr
  unfold Network.weightedUnitCurrentPotential Network.weightedEffectiveResistance
  constructor
  · rw [hu.1, one_div]
  · rw [hu.2.1, zero_div]

/-- F8. Normalization divides the electrical current by conductance. -/
theorem Network.weightedUnitFlow_eq_div :
    I₁ = fun e => G.weightedCurrent c U₀ e / C₀ := by
  funext e
  unfold Network.weightedUnitFlow Network.weightedUnitCurrentPotential
  unfold Network.weightedCurrent
  ring

/-- F8. The normalized potential produces the prescribed unit injection. -/
theorem Network.weightedUnitCurrentPotential_laplacian :
    G.weightedLaplacian c *ᵥ P₁ = (by
      classical
      exact fun v => (if v = a then 1 else 0) - (if v = b then 1 else 0)) := by
  classical
  have hu := G.weightedUnitPotential_spec c a b hc hne hr
  have hC : C₀ ≠ 0 := ne_of_gt (G.weightedEffectiveConductance_pos c a b hc hne hr hab)
  funext v
  unfold Network.weightedUnitCurrentPotential
  rw [G.weightedLaplacian_mulVec_div]
  by_cases hva : v = a
  · subst v
    change C₀ / C₀ = (if a = a then 1 else 0) - (if a = b then 1 else 0)
    simp [hne, hC]
  · by_cases hvb : v = b
    · subst v
      rw [G.weightedUnitPotential_sink c a b hc hne hr]
      simp [Ne.symm hne, hC]
    · rw [hu.2.2 v hva hvb]
      simp [hva, hvb]

/-- F8. The electrical flow has divergence delta_a minus delta_b. -/
theorem Network.weightedUnitFlow_divergence :
    G.incidence ℝ *ᵥ I₁ = (by
      classical
      exact fun v => (if v = a then 1 else 0) - (if v = b then 1 else 0)) := by
  unfold Network.weightedUnitFlow
  rw [G.incidence_weightedCurrent]
  exact G.weightedUnitCurrentPotential_laplacian c a b hc hne hr hab

/-- F8. The normalized electrical flow is a unit flow. -/
theorem Network.weightedUnitFlow_spec : G.IsUnitFlow a b I₁ := by
  classical
  unfold Network.IsUnitFlow
  rw [G.weightedUnitFlow_divergence c a b hc hne hr hab]
  refine ⟨?_, ?_, ?_⟩
  · simp [hne]
  · simp [Ne.symm hne]
  · intro v hva hvb
    simp [hva, hvb]

/-- F9. Resistance equals the energy of the normalized electrical flow. -/
theorem Network.weightedEffectiveResistance_eq_flowEnergy :
    R₀ = weightedFlowEnergy c I₁ := by
  classical
  have hb := G.weightedUnitCurrentPotential_boundary c a b hc hne hr hab
  calc
    R₀ = P₁ a - P₁ b := by rw [hb.1, hb.2, sub_zero]
    _ = ∑ v : V, P₁ v * (G.weightedLaplacian c *ᵥ P₁) v := by
      rw [G.weightedUnitCurrentPotential_laplacian c a b hc hne hr hab]
      simp [mul_sub, Finset.sum_sub_distrib]
    _ = G.weightedEnergy c P₁ := G.weightedLaplacian_quadratic_eq_energy c P₁
    _ = weightedFlowEnergy c I₁ :=
      G.weightedEnergy_eq_flowEnergy c P₁ (fun e => ne_of_gt (hc e))

/-- F9. Thomson principle for weighted unit flows. -/
theorem Network.weightedEffectiveResistance_le_flowEnergy
    (f : E → ℝ) (hf : G.IsUnitFlow a b f) :
    R₀ ≤ weightedFlowEnergy c f := by
  rw [G.weightedEffectiveResistance_eq_flowEnergy c a b hc hne hr hab]
  have hs := G.unitFlow_divergence_eq a b f I₁ hf
    (G.weightedUnitFlow_spec c a b hc hne hr hab)
  exact G.weightedFlowEnergy_le_of_same_divergence c P₁ f hc hs

/-- F9. Equality in Thomson principle characterizes the electrical flow. -/
theorem Network.weightedEffectiveResistance_eq_flowEnergy_iff
    (f : E → ℝ) (hf : G.IsUnitFlow a b f) :
    weightedFlowEnergy c f = R₀ ↔ f = I₁ := by
  rw [G.weightedEffectiveResistance_eq_flowEnergy c a b hc hne hr hab]
  have hs := G.unitFlow_divergence_eq a b f I₁ hf
    (G.weightedUnitFlow_spec c a b hc hne hr hab)
  exact G.weightedFlowEnergy_eq_iff_of_same_divergence c P₁ f hc hs

end ConnectedPoles

end TwoPoles

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.IsWeightedUnitPotential
#print axioms Theorie.Reseaux.Network.weightedUnitPotential
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_spec
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_unique
#print axioms Theorie.Reseaux.Network.existsUnique_weightedUnitPotential
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_eq_of_unitPotential
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_sink
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_eq_energy
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_le_energy
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_eq_energy_iff
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_nonneg
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_pos
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_eq_zero_iff
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance
#print axioms Theorie.Reseaux.Network.weightedUnitCurrentPotential
#print axioms Theorie.Reseaux.Network.weightedUnitFlow
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_pos
#print axioms Theorie.Reseaux.Network.weightedUnitCurrentPotential_boundary
#print axioms Theorie.Reseaux.Network.weightedUnitFlow_eq_div
#print axioms Theorie.Reseaux.Network.weightedUnitCurrentPotential_laplacian
#print axioms Theorie.Reseaux.Network.weightedUnitFlow_divergence
#print axioms Theorie.Reseaux.Network.weightedUnitFlow_spec
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_eq_flowEnergy
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_le_flowEnergy
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_eq_flowEnergy_iff
