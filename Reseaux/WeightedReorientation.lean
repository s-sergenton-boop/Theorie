import Reseaux.WeightedTransferCoefficients
import Reseaux.SourceReorientation

/-! # Reorientation invariance of weighted networks — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

section WeightedTransferReorientation

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- H2. The grounded general potential is orientation independent. -/
theorem Network.weightedGroundedGeneralPotential_reorient
    (G : Network V E) (c : E → ℝ) (m : E → Bool) (g : V) (s : V → ℝ) :
    (G.reorient m).weightedGroundedGeneralPotential c g s =
      G.weightedGroundedGeneralPotential c g s := by
  unfold Network.weightedGroundedGeneralPotential
  rw [G.weightedReducedLaplacian_reorient]

/-- H2. The grounded bilinear form is orientation independent. -/
theorem Network.weightedGroundedTransferForm_reorient
    (G : Network V E) (c : E → ℝ) (m : E → Bool) (g : V) :
    (G.reorient m).weightedGroundedTransferForm c g =
      G.weightedGroundedTransferForm c g := by
  unfold Network.weightedGroundedTransferForm
  rw [G.weightedReducedLaplacian_reorient]

/-- H2. Transfer between fixed vertex injections is orientation independent. -/
theorem Network.weightedSourceTransfer_reorient
    (G : Network V E) (c : E → ℝ) (m : E → Bool) (g : V) (s t : V → ℝ) :
    (G.reorient m).weightedSourceTransfer c g s t =
      G.weightedSourceTransfer c g s t := by
  unfold Network.weightedSourceTransfer
  rw [G.weightedGroundedTransferForm_reorient]

end WeightedTransferReorientation

section WeightedElectricalReorientation

variable [Fintype V] [Fintype E]
variable (G : Network V E) (c : E → ℝ) (m : E → Bool) (a b : V)
variable (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
variable (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)

local notation "hrm" => (fun v => Or.elim (hr v) (fun h => Or.inl (Network.reorient_reaches_forward G m h)) (fun h => Or.inr (Network.reorient_reaches_forward G m h)))

/-- H2. The unit-voltage potential is orientation independent. -/
theorem Network.weightedUnitPotential_reorient :
    (G.reorient m).weightedUnitPotential c a b hc hne hrm =
      G.weightedUnitPotential c a b hc hne hr := by
  classical
  unfold Network.weightedUnitPotential
  rw [G.weightedDirichletPotential_reorient]

/-- H2. Effective conductance is orientation independent. -/
theorem Network.weightedEffectiveConductance_reorient :
    (G.reorient m).weightedEffectiveConductance c a b hc hne hrm =
      G.weightedEffectiveConductance c a b hc hne hr := by
  unfold Network.weightedEffectiveConductance
  rw [G.weightedLaplacian_reorient, G.weightedUnitPotential_reorient]

variable (hab : G.Reaches a b)

/-- H2. Effective resistance is orientation independent. -/
theorem Network.weightedEffectiveResistance_reorient :
    (G.reorient m).weightedEffectiveResistance c a b hc hne hrm (G.reorient_reaches_forward m hab) =
      G.weightedEffectiveResistance c a b hc hne hr hab := by
  unfold Network.weightedEffectiveResistance
  rw [G.weightedEffectiveConductance_reorient]

/-- H2. The unit-injection potential is orientation independent. -/
theorem Network.weightedUnitCurrentPotential_reorient :
    (G.reorient m).weightedUnitCurrentPotential c a b hc hne hrm (G.reorient_reaches_forward m hab) =
      G.weightedUnitCurrentPotential c a b hc hne hr hab := by
  unfold Network.weightedUnitCurrentPotential
  rw [G.weightedUnitPotential_reorient, G.weightedEffectiveConductance_reorient]

/-- H2. The unit electrical flow transforms with the orientation sign. -/
theorem Network.weightedUnitFlow_reorient (e : E) :
    (G.reorient m).weightedUnitFlow c a b hc hne hrm (G.reorient_reaches_forward m hab) e =
      if m e then -G.weightedUnitFlow c a b hc hne hr hab e
      else G.weightedUnitFlow c a b hc hne hr hab e := by
  unfold Network.weightedUnitFlow
  rw [G.weightedUnitCurrentPotential_reorient, G.weightedCurrent_reorient]

end WeightedElectricalReorientation

section WeightedCoefficientReorientation

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- H2. Potential transfer transforms with both orientation signs. -/
theorem Network.weightedPotentialTransfer_reorient
    (G : Network V E) (c : E → ℝ) (m : E → Bool) (g : V) (e f : E) :
    (G.reorient m).weightedPotentialTransfer c g e f =
      (if m e then (-1 : ℝ) else 1) * (if m f then (-1 : ℝ) else 1) *
        G.weightedPotentialTransfer c g e f := by
  unfold Network.weightedPotentialTransfer
  rw [G.weightedSourceTransfer_reorient, G.pairSource_reorient,
    G.pairSource_reorient, G.weightedSourceTransfer_smul_left,
    G.weightedSourceTransfer_smul_right]
  ring

/-- H2. Physical current transfer transforms with both orientation signs. -/
theorem Network.weightedCurrentTransfer_reorient
    (G : Network V E) (c : E → ℝ) (m : E → Bool) (g : V) (e f : E) :
    (G.reorient m).weightedCurrentTransfer c g e f =
      (if m e then (-1 : ℝ) else 1) * (if m f then (-1 : ℝ) else 1) *
        G.weightedCurrentTransfer c g e f := by
  unfold Network.weightedCurrentTransfer
  rw [G.weightedPotentialTransfer_reorient]
  ring

end WeightedCoefficientReorientation

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedGroundedGeneralPotential_reorient
#print axioms Theorie.Reseaux.Network.weightedGroundedTransferForm_reorient
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_reorient
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_reorient
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_reorient
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_reorient
#print axioms Theorie.Reseaux.Network.weightedUnitCurrentPotential_reorient
#print axioms Theorie.Reseaux.Network.weightedUnitFlow_reorient
#print axioms Theorie.Reseaux.Network.weightedPotentialTransfer_reorient
#print axioms Theorie.Reseaux.Network.weightedCurrentTransfer_reorient
