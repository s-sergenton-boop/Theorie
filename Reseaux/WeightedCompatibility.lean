import Reseaux.WeightedTransferCoefficients

/-! # Compatibility of weighted networks with unit networks — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

section WeightedUnitCompatibility

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- H1. Unit weights recover the existing grounded general potential. -/
theorem Network.weightedGroundedGeneralPotential_one
    (G : Network V E) (g : V) (s : V → ℝ) :
    G.weightedGroundedGeneralPotential (fun _ : E => 1) g s =
      G.groundedGeneralPotential g s := by
  unfold Network.weightedGroundedGeneralPotential Network.groundedGeneralPotential
  rw [G.weightedReducedLaplacian_one]

/-- H1. Unit weights recover the existing grounded bilinear form. -/
theorem Network.weightedGroundedTransferForm_one
    (G : Network V E) (g : V) :
    G.weightedGroundedTransferForm (fun _ : E => 1) g =
      G.groundedTransferForm ℝ g := by
  unfold Network.weightedGroundedTransferForm Network.groundedTransferForm
  rw [G.weightedReducedLaplacian_one]

/-- H1. Unit source transfer agrees directly with the IX.I convention. -/
theorem Network.weightedSourceTransfer_one
    (G : Network V E) (g : V) (s t : V → ℝ) :
    G.weightedSourceTransfer (fun _ : E => 1) g s t =
      G.sourceTransfer g s t := by
  unfold Network.weightedSourceTransfer Network.sourceTransfer
  rw [G.weightedGroundedTransferForm_one]

/-- G7/H1. Unit potential transfer recovers the existing pair coefficient. -/
theorem Network.weightedPotentialTransfer_one
    (G : Network V E) (g : V) (e f : E) :
    G.weightedPotentialTransfer (fun _ : E => 1) g e f =
      G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail f) (G.head f) := by
  unfold Network.weightedPotentialTransfer
  rw [G.weightedSourceTransfer_one]
  exact G.sourceTransfer_pair g (G.tail e) (G.head e) (G.tail f) (G.head f)

/-- G7/H1. Unit physical current transfer recovers the same coefficient. -/
theorem Network.weightedCurrentTransfer_one
    (G : Network V E) (g : V) (e f : E) :
    G.weightedCurrentTransfer (fun _ : E => 1) g e f =
      G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail f) (G.head f) := by
  unfold Network.weightedCurrentTransfer
  rw [one_mul, G.weightedPotentialTransfer_one]

end WeightedUnitCompatibility

section WeightedElectricalUnitCompatibility

variable [Fintype V] [Fintype E]
variable (G : Network V E) (a b : V)
variable (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)

local notation "c₁" => (fun _ : E => (1 : ℝ))
local notation "hc₁" => (fun _ : E => (zero_lt_one : (0 : ℝ) < 1))

/-- H1. Unit conductances recover the ordinary unit-voltage potential. -/
theorem Network.weightedUnitPotential_one :
    G.weightedUnitPotential c₁ a b hc₁ hne hr = G.unitPotential a b hne hr := by
  apply G.weightedUnitPotential_unique c₁ a b hc₁ hr
  · exact G.weightedUnitPotential_spec c₁ a b hc₁ hne hr
  · have hu := G.unitPotential_spec a b hne hr
    refine ⟨hu.1, hu.2.1, ?_⟩
    intro v hva hvb
    rw [← G.incidence_weightedCurrent, G.weightedCurrent_one, G.incidence_current_divergence]
    exact hu.2.2 v hva hvb

/-- H1. Unit conductances recover ordinary effective conductance. -/
theorem Network.weightedEffectiveConductance_one :
    G.weightedEffectiveConductance c₁ a b hc₁ hne hr =
      G.effectiveConductance a b hne hr := by
  rw [G.weightedEffectiveConductance_eq_energy, G.weightedEnergy_one,
    G.weightedUnitPotential_one, G.effectiveConductance_eq_energy]

variable (hab : G.Reaches a b)

/-- H1. Unit conductances recover ordinary effective resistance. -/
theorem Network.weightedEffectiveResistance_one :
    G.weightedEffectiveResistance c₁ a b hc₁ hne hr hab =
      G.effectiveResistance a b hne hr hab := by
  unfold Network.weightedEffectiveResistance Network.effectiveResistance
  rw [G.weightedEffectiveConductance_one]

/-- H1. Unit conductances recover the ordinary normalized injection potential. -/
theorem Network.weightedUnitCurrentPotential_one :
    G.weightedUnitCurrentPotential c₁ a b hc₁ hne hr hab =
      fun v => G.unitPotential a b hne hr v / G.effectiveConductance a b hne hr := by
  unfold Network.weightedUnitCurrentPotential
  rw [G.weightedUnitPotential_one, G.weightedEffectiveConductance_one]

/-- H1. Unit conductances recover the ordinary electrical unit flow. -/
theorem Network.weightedUnitFlow_one :
    G.weightedUnitFlow c₁ a b hc₁ hne hr hab = G.unitFlow a b hne hr hab := by
  unfold Network.weightedUnitFlow Network.unitFlow
  rw [G.weightedCurrent_one, G.weightedUnitCurrentPotential_one]

end WeightedElectricalUnitCompatibility

/-- H1. Unit weights recover the historical unit-voltage equations. -/
theorem Network.isWeightedUnitPotential_one_iff
    [Fintype V] [Fintype E]
    (G : Network V E) (a b : V) (p : V → ℝ) :
    G.IsWeightedUnitPotential (fun _ : E => 1) a b p ↔ G.IsUnitPotential a b p := by
  unfold Network.IsWeightedUnitPotential Network.IsUnitPotential
  rw [← G.incidence_weightedCurrent, G.weightedCurrent_one, G.incidence_current_divergence]

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedGroundedGeneralPotential_one
#print axioms Theorie.Reseaux.Network.weightedGroundedTransferForm_one
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_one
#print axioms Theorie.Reseaux.Network.weightedPotentialTransfer_one
#print axioms Theorie.Reseaux.Network.weightedCurrentTransfer_one
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_one
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_one
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_one
#print axioms Theorie.Reseaux.Network.weightedUnitCurrentPotential_one
#print axioms Theorie.Reseaux.Network.weightedUnitFlow_one
#print axioms Theorie.Reseaux.Network.isWeightedUnitPotential_one_iff
