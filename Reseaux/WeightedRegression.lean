import Reseaux.WeightedCompatibility
import Reseaux.ElementarySeries

/-! # Exact elementary weighted-network regressions — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

namespace Elementary

section WeightedSeriesExample

local notation "Gs" => (seriesNetwork (Fin 1) (Fin 1))
local notation "cs" => (fun e : Fin 1 ⊕ Fin 1 => match e with | .inl _ => (2 : ℝ) | .inr _ => 3)

/-- H4.1. Both conductances of the weighted series example are positive. -/
theorem weightedSeries_positive : ∀ e : Fin 1 ⊕ Fin 1, 0 < cs e := by
  intro e
  cases e <;> norm_num

/-- H4.1. The weighted series voltage satisfies the exact Kirchhoff equation. -/
theorem weightedSeries_voltage_spec :
    Network.IsWeightedUnitPotential Gs cs 0 2 (seriesVoltage (2 / 5)) := by
  classical
  refine ⟨rfl, rfl, ?_⟩
  intro v h0 h2
  fin_cases v
  · exact (h0 rfl).elim
  · rw [← Network.incidence_weightedCurrent Gs]
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Network.incidence, Network.weightedCurrent, seriesNetwork, seriesVoltage]
    norm_num [(show (2 : Fin 3) ≠ 1 from by decide), (show (2 : Fin 3) ≠ 0 from by decide)]
  · exact (h2 rfl).elim

/-- H4.1. The canonical weighted voltage has middle value two fifths. -/
theorem weightedSeries_unitPotential :
    Network.weightedUnitPotential Gs cs 0 2 weightedSeries_positive (by decide)
      (series_access (Or.inl ⟨0⟩)) = seriesVoltage (2 / 5) := by
  apply Network.weightedUnitPotential_unique Gs cs 0 2 weightedSeries_positive
    (series_access (Or.inl ⟨0⟩))
  · exact Network.weightedUnitPotential_spec Gs cs 0 2 weightedSeries_positive
      (by decide) (series_access (Or.inl ⟨0⟩))
  · exact weightedSeries_voltage_spec

/-- H4.1. Exact effective conductance of the weighted series network. -/
theorem weightedSeries_conductance :
    Network.weightedEffectiveConductance Gs cs 0 2 weightedSeries_positive
      (by decide) (series_access (Or.inl ⟨0⟩)) = (6 : ℝ) / 5 := by
  rw [Network.weightedEffectiveConductance_eq_energy, weightedSeries_unitPotential]
  norm_num [Network.weightedEnergy, Fintype.sum_sum_type, seriesNetwork,
    seriesVoltage, (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide)]

/-- H4.1. Exact effective resistance of the weighted series network. -/
theorem weightedSeries_resistance :
    Network.weightedEffectiveResistance Gs cs 0 2 weightedSeries_positive
      (by decide) (series_access (Or.inl ⟨0⟩))
      (series_reaches ⟨0⟩ ⟨0⟩) = (5 : ℝ) / 6 := by
  unfold Network.weightedEffectiveResistance
  rw [weightedSeries_conductance]
  norm_num

/-- H4.1. Both oriented currents equal six fifths under unit voltage. -/
theorem weightedSeries_voltage_currents (e : Fin 1 ⊕ Fin 1) :
    Network.weightedCurrent Gs cs
      (Network.weightedUnitPotential Gs cs 0 2 weightedSeries_positive
        (by decide) (series_access (Or.inl ⟨0⟩))) e = (6 : ℝ) / 5 := by
  rw [weightedSeries_unitPotential]
  cases e <;> norm_num [Network.weightedCurrent, seriesNetwork, seriesVoltage,
    (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide)]

/-- H4.1. Both oriented currents equal one under unit injection. -/
theorem weightedSeries_unitFlow (e : Fin 1 ⊕ Fin 1) :
    Network.weightedUnitFlow Gs cs 0 2 weightedSeries_positive
      (by decide) (series_access (Or.inl ⟨0⟩))
      (series_reaches ⟨0⟩ ⟨0⟩) e = 1 := by
  unfold Network.weightedUnitFlow Network.weightedUnitCurrentPotential
  rw [weightedSeries_unitPotential, weightedSeries_conductance]
  cases e <;> norm_num [Network.weightedCurrent, seriesNetwork, seriesVoltage,
    (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide)]

end WeightedSeriesExample

end Elementary

namespace Elementary

section WeightedMixedExample

local notation "cm" => (![2, 3, 7] : Fin 3 → ℝ)

/-- H4.2. All three conductances, including the loop, are positive. -/
theorem weightedMixed_positive : ∀ e : Fin 3, 0 < cm e := by
  intro e
  fin_cases e <;> norm_num

/-- H4.2. Both vertices are boundary vertices. -/
theorem weightedMixed_voltage_spec :
    mixedNetwork.IsWeightedUnitPotential cm true false twoPoleVoltage := by
  refine ⟨rfl, rfl, ?_⟩
  intro v ht hf
  cases v
  · exact (hf rfl).elim
  · exact (ht rfl).elim

/-- H4.2. The canonical weighted voltage equals the prescribed boundary voltage. -/
theorem weightedMixed_unitPotential :
    mixedNetwork.weightedUnitPotential cm true false weightedMixed_positive
      (by decide) (twoPole_access mixedNetwork) = twoPoleVoltage := by
  apply mixedNetwork.weightedUnitPotential_unique cm true false weightedMixed_positive
    (twoPole_access mixedNetwork)
  · exact mixedNetwork.weightedUnitPotential_spec cm true false weightedMixed_positive
      (by decide) (twoPole_access mixedNetwork)
  · exact weightedMixed_voltage_spec

/-- H4.2. The two parallel conductances add and the loop contributes zero. -/
theorem weightedMixed_conductance :
    mixedNetwork.weightedEffectiveConductance cm true false weightedMixed_positive
      (by decide) (twoPole_access mixedNetwork) = 5 := by
  rw [Network.weightedEffectiveConductance_eq_energy, weightedMixed_unitPotential]
  norm_num [Network.weightedEnergy, Fin.sum_univ_succ, mixedNetwork, twoPoleVoltage,
    (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide)]

/-- H4.2. The two poles of the mixed network are connected. -/
theorem weightedMixed_reaches : mixedNetwork.Reaches true false := by
  rw [twoPole_reaches_iff, mixed_crossingEdges]
  decide

/-- H4.2. Exact effective resistance of the weighted mixed network. -/
theorem weightedMixed_resistance :
    mixedNetwork.weightedEffectiveResistance cm true false weightedMixed_positive
      (by decide) (twoPole_access mixedNetwork) weightedMixed_reaches = (1 : ℝ) / 5 := by
  unfold Network.weightedEffectiveResistance
  rw [weightedMixed_conductance]
  norm_num

/-- H4.2. Exact oriented currents under unit voltage, including the loop. -/
theorem weightedMixed_voltage_currents (e : Fin 3) :
    mixedNetwork.weightedCurrent cm
      (mixedNetwork.weightedUnitPotential cm true false weightedMixed_positive
        (by decide) (twoPole_access mixedNetwork)) e =
      (![2, -3, 0] : Fin 3 → ℝ) e := by
  rw [weightedMixed_unitPotential]
  fin_cases e <;> norm_num [Network.weightedCurrent, mixedNetwork, twoPoleVoltage,
    (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide)]

/-- H4.2. Exact oriented currents under unit injection, including the loop. -/
theorem weightedMixed_unitFlow (e : Fin 3) :
    mixedNetwork.weightedUnitFlow cm true false weightedMixed_positive
      (by decide) (twoPole_access mixedNetwork) weightedMixed_reaches e =
      (![2 / 5, -3 / 5, 0] : Fin 3 → ℝ) e := by
  unfold Network.weightedUnitFlow Network.weightedUnitCurrentPotential
  rw [weightedMixed_unitPotential, weightedMixed_conductance]
  fin_cases e <;> norm_num [Network.weightedCurrent, mixedNetwork, twoPoleVoltage,
    (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide)]

/-- H4.6. Unequal conductances distinguish voltage reciprocity from current transfer. -/
theorem weightedMixed_transfer_convention :
    mixedNetwork.weightedPotentialTransfer cm false 0 1 = -(1 : ℝ) / 5 ∧
    mixedNetwork.weightedPotentialTransfer cm false 1 0 = -(1 : ℝ) / 5 ∧
    mixedNetwork.weightedCurrentTransfer cm false 0 1 = -(3 : ℝ) / 5 ∧
    mixedNetwork.weightedCurrentTransfer cm false 1 0 = -(2 : ℝ) / 5 := by
  classical
  have hb : ∀ v : Bool, mixedNetwork.Reaches v false := by
    intro v
    cases v
    · exact Relation.ReflTransGen.refl
    · exact weightedMixed_reaches
  let p := mixedNetwork.weightedUnitCurrentPotential cm true false weightedMixed_positive
    (by decide) (twoPole_access mixedNetwork) weightedMixed_reaches
  have hp0 : p false = 0 :=
    (mixedNetwork.weightedUnitCurrentPotential_boundary cm true false weightedMixed_positive
      (by decide) (twoPole_access mixedNetwork) weightedMixed_reaches).2
  have hL : mixedNetwork.weightedLaplacian cm *ᵥ p = pairSource ℝ true false := by
    funext v
    have hv := congrFun
      (mixedNetwork.weightedUnitCurrentPotential_laplacian cm true false weightedMixed_positive
        (by decide) (twoPole_access mixedNetwork) weightedMixed_reaches) v
    unfold pairSource
    cases v <;> simpa [p] using hv
  have hp := mixedNetwork.weightedGroundedGeneralPotential_unique cm false
    (pairSource ℝ true false) p weightedMixed_positive hb hp0 hL
  have hs : pairSource ℝ (mixedNetwork.tail 0) (mixedNetwork.head 0) =
      pairSource ℝ true false := by rfl
  have h01 : mixedNetwork.weightedPotentialTransfer cm false 0 1 = -(1 : ℝ) / 5 := by
    rw [Network.weightedPotentialTransfer_eq_current, hs, ← hp]
    change mixedNetwork.current (fun v =>
      mixedNetwork.weightedUnitPotential cm true false weightedMixed_positive
        (by decide) (twoPole_access mixedNetwork) v /
      mixedNetwork.weightedEffectiveConductance cm true false weightedMixed_positive
        (by decide) (twoPole_access mixedNetwork)) 1 = _
    rw [weightedMixed_unitPotential, weightedMixed_conductance]
    norm_num [Network.current, mixedNetwork, twoPoleVoltage,
      (show (1 : Fin 3) ≠ 0 from by decide)]
  have h10 : mixedNetwork.weightedPotentialTransfer cm false 1 0 = -(1 : ℝ) / 5 := by
    rw [mixedNetwork.weightedPotentialTransfer_symm cm false 1 0, h01]
  refine ⟨h01, h10, ?_, ?_⟩
  · rw [Network.weightedCurrentTransfer, h01]
    norm_num
  · rw [Network.weightedCurrentTransfer, h10]
    norm_num

end WeightedMixedExample

end Elementary

namespace Elementary

section WeightedDisconnectedExample

local notation "Gd" => (parallelNetwork (Fin 0))
local notation "cd" => (fun _ : Fin 0 => (2 : ℝ))

/-- H4.3. Positivity is vacuous on the empty edge type. -/
theorem weightedDisconnected_positive : ∀ e : Fin 0, 0 < cd e := by
  intro e
  exact Fin.elim0 e

/-- H4.3. The two boundary vertices are not connected. -/
theorem weightedDisconnected_not_reaches : ¬ Network.Reaches Gd true false := by
  rw [parallel_reaches_iff]
  norm_num

/-- H4.3. Effective conductance is zero despite boundary accessibility. -/
theorem weightedDisconnected_conductance :
    Network.weightedEffectiveConductance Gd cd true false weightedDisconnected_positive
      (by decide) (twoPole_access Gd) = 0 := by
  rw [Network.weightedEffectiveConductance_eq_energy]
  simp [Network.weightedEnergy]

/-- H4.3. No unit flow exists between the disconnected poles. -/
theorem weightedDisconnected_no_unitFlow :
    ¬ ∃ j : Fin 0 → ℝ, Network.IsUnitFlow Gd true false j := by
  rintro ⟨j, hj⟩
  have h := hj.1
  simp [Matrix.mulVec, dotProduct] at h

end WeightedDisconnectedExample

end Elementary

namespace Elementary

section WeightedSingularExample

local notation "Gi" => (seriesNetwork (Fin 0) (Fin 0))
local notation "ci" => (fun _ : Fin 0 ⊕ Fin 0 => (2 : ℝ))
local notation "Si" => ({0, 2} : Finset (Fin 3))

/-- H4.4. The interior vertex cannot reach any boundary vertex. -/
theorem weightedSingular_not_reaches_boundary :
    ∀ b : Fin 3, b ∈ Si → ¬ Network.Reaches Gi 1 b := by
  intro b hb h
  have heq : (1 : Fin 3) = b := by
    induction h with
    | refl => rfl
    | tail _ hs _ =>
      rcases hs with hs | hs
      · obtain ⟨e, _, _⟩ := hs
        exact (Sum.elim Fin.elim0 Fin.elim0 e)
      · obtain ⟨e, _, _⟩ := hs
        exact (Sum.elim Fin.elim0 Fin.elim0 e)
  subst b
  exact (by decide : (1 : Fin 3) ∉ Si) hb

/-- H4.4. The reduced weighted Laplacian is singular. -/
theorem weightedSingular_det_zero :
    (Network.weightedReducedLaplacian Gi Si ci).det = 0 := by
  exact Network.weightedReducedLaplacian_det_eq_zero_of_not_reaches
    Gi Si ci 1 weightedSingular_not_reaches_boundary

/-- H4.4. The singular reduced Laplacian is not a unit. -/
theorem weightedSingular_not_isUnit :
    ¬ IsUnit (Network.weightedReducedLaplacian Gi Si ci) := by
  intro h
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [weightedSingular_det_zero] at hd
  exact not_isUnit_zero hd

end WeightedSingularExample

end Elementary

namespace Elementary

section WeightedUnitRegression

local notation "Gu" => (seriesNetwork (Fin 1) (Fin 1))
local notation "cu" => (fun _ : Fin 1 ⊕ Fin 1 => (1 : ℝ))

/-- H4.5. The unit-weight series voltage agrees with the historical value. -/
theorem weightedUnitSeries_potential :
    Network.weightedUnitPotential Gu cu 0 2 (fun _ => by norm_num)
      (by decide) (series_access (Or.inl ⟨0⟩)) = seriesVoltage (1 / 2) := by
  rw [Network.weightedUnitPotential_one, series_unitPotential (Or.inl ⟨0⟩ : Nonempty (Fin 1) ∨ Nonempty (Fin 1))]
  norm_num

/-- H4.5. The unit-weight series conductance recovers the historical value. -/
theorem weightedUnitSeries_conductance :
    Network.weightedEffectiveConductance Gu cu 0 2 (fun _ => by norm_num)
      (by decide) (series_access (Or.inl ⟨0⟩)) = (1 : ℝ) / 2 := by
  rw [Network.weightedEffectiveConductance_one, series_conductance (Or.inl ⟨0⟩ : Nonempty (Fin 1) ∨ Nonempty (Fin 1))]
  norm_num

/-- H4.5. The unit-weight series resistance recovers the historical value. -/
theorem weightedUnitSeries_resistance :
    Network.weightedEffectiveResistance Gu cu 0 2 (fun _ => by norm_num)
      (by decide) (series_access (Or.inl ⟨0⟩))
      (series_reaches ⟨0⟩ ⟨0⟩) = 2 := by
  rw [Network.weightedEffectiveResistance_one, series_resistance (⟨0⟩ : Nonempty (Fin 1)) (⟨0⟩ : Nonempty (Fin 1))]
  norm_num

/-- H4.5. The unit-weight series currents recover the historical values. -/
theorem weightedUnitSeries_voltage_currents (e : Fin 1 ⊕ Fin 1) :
    Network.weightedCurrent Gu cu
      (Network.weightedUnitPotential Gu cu 0 2 (fun _ => by norm_num)
        (by decide) (series_access (Or.inl ⟨0⟩))) e = (1 : ℝ) / 2 := by
  rw [Network.weightedCurrent_one, weightedUnitSeries_potential]
  cases e <;> norm_num [Network.current, seriesNetwork, seriesVoltage,
    (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide)]

end WeightedUnitRegression

end Elementary

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Elementary.weightedSeries_positive
#print axioms Theorie.Reseaux.Elementary.weightedSeries_voltage_spec
#print axioms Theorie.Reseaux.Elementary.weightedSeries_unitPotential
#print axioms Theorie.Reseaux.Elementary.weightedSeries_conductance
#print axioms Theorie.Reseaux.Elementary.weightedSeries_resistance
#print axioms Theorie.Reseaux.Elementary.weightedSeries_voltage_currents
#print axioms Theorie.Reseaux.Elementary.weightedSeries_unitFlow
#print axioms Theorie.Reseaux.Elementary.weightedMixed_positive
#print axioms Theorie.Reseaux.Elementary.weightedMixed_voltage_spec
#print axioms Theorie.Reseaux.Elementary.weightedMixed_unitPotential
#print axioms Theorie.Reseaux.Elementary.weightedMixed_conductance
#print axioms Theorie.Reseaux.Elementary.weightedMixed_reaches
#print axioms Theorie.Reseaux.Elementary.weightedMixed_resistance
#print axioms Theorie.Reseaux.Elementary.weightedMixed_voltage_currents
#print axioms Theorie.Reseaux.Elementary.weightedMixed_unitFlow
#print axioms Theorie.Reseaux.Elementary.weightedMixed_transfer_convention
#print axioms Theorie.Reseaux.Elementary.weightedDisconnected_positive
#print axioms Theorie.Reseaux.Elementary.weightedDisconnected_not_reaches
#print axioms Theorie.Reseaux.Elementary.weightedDisconnected_conductance
#print axioms Theorie.Reseaux.Elementary.weightedDisconnected_no_unitFlow
#print axioms Theorie.Reseaux.Elementary.weightedSingular_not_reaches_boundary
#print axioms Theorie.Reseaux.Elementary.weightedSingular_det_zero
#print axioms Theorie.Reseaux.Elementary.weightedSingular_not_isUnit
#print axioms Theorie.Reseaux.Elementary.weightedUnitSeries_potential
#print axioms Theorie.Reseaux.Elementary.weightedUnitSeries_conductance
#print axioms Theorie.Reseaux.Elementary.weightedUnitSeries_resistance
#print axioms Theorie.Reseaux.Elementary.weightedUnitSeries_voltage_currents
