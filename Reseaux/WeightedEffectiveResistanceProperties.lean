import Reseaux.WeightedEffectiveResistance

/-! # Symmetry, homogeneity and Rayleigh monotonicity — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

section Properties

variable [Fintype V] [Fintype E]

/-- F6. Effective conductance is symmetric in the two poles. -/
theorem Network.weightedEffectiveConductance_symm (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.weightedEffectiveConductance c a b hc hne hr =
      G.weightedEffectiveConductance c b a hc hne.symm (fun v => (hr v).symm) := by
  let u := G.weightedUnitPotential c a b hc hne hr
  let w := G.weightedUnitPotential c b a hc hne.symm (fun v => (hr v).symm)
  have hu : G.IsWeightedUnitPotential c a b u := G.weightedUnitPotential_spec c a b hc hne hr
  have hw : G.IsWeightedUnitPotential c b a w := G.weightedUnitPotential_spec c b a hc hne.symm (fun v => (hr v).symm)
  have h1 : (1 : ℝ) - w a = 1 := by rw [hw.2.1, sub_zero]
  have h2 : (1 : ℝ) - w b = 0 := by rw [hw.1, sub_self]
  have h3 : (1 : ℝ) - u b = 1 := by rw [hu.2.1, sub_zero]
  have h4 : (1 : ℝ) - u a = 0 := by rw [hu.1, sub_self]
  apply le_antisymm
  · calc
      _ ≤ G.weightedEnergy c (fun v => 1 - w v) :=
        G.weightedEffectiveConductance_le_energy c a b hc hne hr _ h1 h2
      _ = G.weightedEnergy c w := G.weightedEnergy_const_sub c w 1
      _ = _ := (G.weightedEffectiveConductance_eq_energy c b a hc hne.symm (fun v => (hr v).symm)).symm
  · calc
      _ ≤ G.weightedEnergy c (fun v => 1 - u v) :=
        G.weightedEffectiveConductance_le_energy c b a hc hne.symm (fun v => (hr v).symm) _ h3 h4
      _ = G.weightedEnergy c u := G.weightedEnergy_const_sub c u 1
      _ = _ := (G.weightedEffectiveConductance_eq_energy c a b hc hne hr).symm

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

/-- F7. Weighted effective resistance is symmetric. -/
theorem Network.weightedEffectiveResistance_symm (hba : G.Reaches b a) :
    R₀ = G.weightedEffectiveResistance c b a hc hne.symm
      (fun v => (hr v).symm) hba := by
  unfold Network.weightedEffectiveResistance
  rw [G.weightedEffectiveConductance_symm c a b hc hne hr]

end ConnectedPoles

section Homogeneity

variable (G : Network V E) (c : E → ℝ) (a b : V)
variable (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
variable (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
variable (k : ℝ) (hk : 0 < k)

local notation "hcₖ" => (fun e : E => mul_pos hk (hc e))

/-- F10. Positive uniform scaling preserves the unit-voltage potential. -/
theorem Network.weightedUnitPotential_smul :
    G.weightedUnitPotential (k • c) a b hcₖ hne hr =
      G.weightedUnitPotential c a b hc hne hr := by
  apply G.weightedUnitPotential_unique (k • c) a b hcₖ hr
  · exact G.weightedUnitPotential_spec (k • c) a b hcₖ hne hr
  · have hu := G.weightedUnitPotential_spec c a b hc hne hr
    refine ⟨hu.1, hu.2.1, ?_⟩
    intro v hva hvb
    rw [G.weightedLaplacian_smul_mulVec_apply, hu.2.2 v hva hvb, mul_zero]

/-- F10. Effective conductance is homogeneous of degree one. -/
theorem Network.weightedEffectiveConductance_smul :
    G.weightedEffectiveConductance (k • c) a b hcₖ hne hr =
      k * G.weightedEffectiveConductance c a b hc hne hr := by
  unfold Network.weightedEffectiveConductance
  rw [G.weightedUnitPotential_smul c a b hc hne hr k hk]
  exact G.weightedLaplacian_smul_mulVec_apply c _ k a

/-- F10. Effective resistance is homogeneous of degree minus one. -/
theorem Network.weightedEffectiveResistance_smul (hab : G.Reaches a b) :
    G.weightedEffectiveResistance (k • c) a b hcₖ hne hr hab =
      k⁻¹ * G.weightedEffectiveResistance c a b hc hne hr hab := by
  unfold Network.weightedEffectiveResistance
  rw [G.weightedEffectiveConductance_smul c a b hc hne hr k hk]
  have hC := G.weightedEffectiveConductance_pos c a b hc hne hr hab
  field_simp [ne_of_gt hk, ne_of_gt hC]

end Homogeneity

/-- F11. Rayleigh monotonicity of weighted effective conductance. -/
theorem Network.weightedEffectiveConductance_mono (G : Network V E)
    (c d : E → ℝ) (a b : V)
    (hc : ∀ e : E, 0 < c e) (hd : ∀ e : E, 0 < d e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hcd : ∀ e : E, c e ≤ d e) :
    G.weightedEffectiveConductance c a b hc hne hr ≤
      G.weightedEffectiveConductance d a b hd hne hr := by
  let w := G.weightedUnitPotential d a b hd hne hr
  have hw : G.IsWeightedUnitPotential d a b w := G.weightedUnitPotential_spec d a b hd hne hr
  calc
    _ ≤ G.weightedEnergy c w :=
      G.weightedEffectiveConductance_le_energy c a b hc hne hr w hw.1 hw.2.1
    _ ≤ G.weightedEnergy d w := G.weightedEnergy_mono c d w hcd
    _ = _ := (G.weightedEffectiveConductance_eq_energy d a b hd hne hr).symm

/-- F11. Rayleigh antitonicity of weighted effective resistance. -/
theorem Network.weightedEffectiveResistance_antitone (G : Network V E)
    (c d : E → ℝ) (a b : V)
    (hc : ∀ e : E, 0 < c e) (hd : ∀ e : E, 0 < d e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) (hcd : ∀ e : E, c e ≤ d e) :
    G.weightedEffectiveResistance d a b hd hne hr hab ≤
      G.weightedEffectiveResistance c a b hc hne hr hab := by
  unfold Network.weightedEffectiveResistance
  exact inv_le_inv₀
    (G.weightedEffectiveConductance_pos d a b hd hne hr hab)
    (G.weightedEffectiveConductance_pos c a b hc hne hr hab) |>.mpr
      (G.weightedEffectiveConductance_mono c d a b hc hd hne hr hcd)

end Properties

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_symm
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_symm
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_smul
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_smul
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_smul
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_mono
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_antitone
