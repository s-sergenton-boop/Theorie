import Exemples.Rectangle32x33.Example32x33Networks
import Certification.IntegerCertificates
import Reseaux.EdgeReorientation

/-! # Exact electrical and matrix data, independent of the level equivalences -/
open Theorie.Reseaux
open scoped BigOperators Matrix
namespace Theorie.Pavages.Example32x33

def hVoltage : Fin 6 → ℤ := fun v => (hHeight v : ℤ)

def hFlux : Fin 6 → ℤ := ![-32, 0, 0, 0, 0, 32]

def hIncidence : Matrix (Fin 6) (Fin 9) ℤ :=
  Matrix.of ![![-1, -1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, -1, -1, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, -1, -1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, -1, -1, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, -1],
    ![0, 0, 0, 0, 1, 0, 0, 1, 1]]

def hLaplacian : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![2, -1, -1, 0, 0, 0],
    ![-1, 3, -1, -1, 0, 0],
    ![-1, -1, 4, 0, -1, -1],
    ![0, -1, 0, 3, -1, -1],
    ![0, 0, -1, -1, 3, -1],
    ![0, 0, -1, -1, -1, 3]]

theorem hIntCurrent : ∀ i : Fin 9, hNetwork.intCurrent hVoltage i =
    ((example32x33Data i).side : ℤ) := by decide

theorem hCurrent (i : Fin 9) : hNetwork.current (fun v => (hVoltage v : ℝ)) i =
    ((example32x33Data i).side : ℝ) := by
  simp only [Network.intCurrent_cast, hIntCurrent, Int.cast_natCast]

theorem hCurrent_pos (i : Fin 9) : 0 < hNetwork.current (fun v => (hVoltage v : ℝ)) i := by
  rw [hCurrent]
  exact_mod_cast data_side_pos i

theorem hCurrent_injective : Function.Injective (hNetwork.current (fun v => (hVoltage v : ℝ))) := by
  intro i j h
  rw [hCurrent, hCurrent] at h
  exact data_side_injective (by exact_mod_cast h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem hIntIncidence : ∀ v e, hNetwork.intIncidence v e = hIncidence v e := by
  intro v e
  fin_cases v <;> fin_cases e <;> rfl

theorem hIncidence_eq : hNetwork.incidence ℤ = hIncidence := by
  rw [← hNetwork.intIncidence_eq]
  ext v e
  exact hIntIncidence v e

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem hIntLaplacian : ∀ v w, hNetwork.intLaplacian v w = hLaplacian v w := by
  intro v w
  fin_cases v <;> fin_cases w <;> rfl

theorem hLaplacian_eq : hNetwork.laplacian ℤ = hLaplacian := by
  rw [← hNetwork.intLaplacian_eq]
  ext v w
  exact hIntLaplacian v w

theorem hIntDivergence : ∀ v, hNetwork.intDivergence hVoltage v = hFlux v := by decide

theorem hDivergence (v : Fin 6) : hNetwork.divergence (fun w => (hVoltage w : ℝ)) v =
    (hFlux v : ℝ) := by
  rw [hNetwork.intDivergence_cast, hIntDivergence]

theorem hIntEnergy : hNetwork.intEnergy hVoltage = 1056 := by decide

theorem hEnergy : hNetwork.energy (fun v => (hVoltage v : ℝ)) = 1056 := by
  norm_num [hNetwork.intEnergy_cast, hIntEnergy]

theorem hInteriorFlux : ∀ v : Fin 6, v ≠ 5 → v ≠ 0 → hFlux v = 0 := by decide

theorem hReachesBottom (v : Fin 6) : hNetwork.Reaches v 0 := by
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · change hNetwork.Reaches 1 0
    have h0 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨1, rfl, rfl⟩)
    exact h0
  · change hNetwork.Reaches 2 0
    have h0 : hNetwork.Reaches 2 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact h0
  · change hNetwork.Reaches 3 0
    have h0 : hNetwork.Reaches 3 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨3, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨1, rfl, rfl⟩)
    exact (h0).trans h1
  · change hNetwork.Reaches 4 0
    have h0 : hNetwork.Reaches 4 2 :=
      Relation.ReflTransGen.single (Or.inl ⟨5, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 2 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact (h0).trans h1
  · change hNetwork.Reaches 5 0
    have h0 : hNetwork.Reaches 5 2 :=
      Relation.ReflTransGen.single (Or.inl ⟨4, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 2 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact (h0).trans h1

theorem hAccess (v : Fin 6) : hNetwork.Reaches v 5 ∨ hNetwork.Reaches v 0 :=
  Or.inr (hReachesBottom v)

theorem hConnected : hNetwork.connectivityGraph.Connected := by
  refine { nonempty := ⟨0⟩, preconnected := ?_ }
  intro x y
  exact (hNetwork.connectivityGraph_reachable x y).mpr
    ((hReachesBottom x).trans (hNetwork.reaches_reverse_path (hReachesBottom y)))

/-- Geometric potential divided by the pole voltage. -/
noncomputable def hUnitVoltage (v : Fin 6) : ℝ := (hVoltage v : ℝ) / 33

theorem hUnitVoltage_spec : hNetwork.IsUnitPotential 5 0 hUnitVoltage := by
  refine ⟨by norm_num [hUnitVoltage, hVoltage, hHeight_top],
    by norm_num [hUnitVoltage, hVoltage, hHeight_bottom], ?_⟩
  intro v h5 h0
  unfold hUnitVoltage
  norm_num [Network.divergence_div, hDivergence, hInteriorFlux v h5 h0]

theorem hUnitPotential : hNetwork.unitPotential 5 0 (by decide) hAccess = hUnitVoltage :=
  hNetwork.unitPotential_unique 5 0 hAccess _ _
    (hNetwork.unitPotential_spec 5 0 (by decide) hAccess) hUnitVoltage_spec

theorem hConductance : hNetwork.effectiveConductance 5 0 (by decide) hAccess = (32 : ℝ) / 33 := by
  rw [hNetwork.effectiveConductance_eq_of_unitPotential 5 0 (by decide) hAccess _ hUnitVoltage_spec]
  unfold hUnitVoltage
  have hflux : hFlux 5 = 32 := rfl
  norm_num [Network.divergence_div, hDivergence, hflux]

theorem hResistance : hNetwork.effectiveResistance 5 0 (by decide) hAccess
    (hReachesBottom 5) = (33 : ℝ) / 32 := by
  unfold Network.effectiveResistance
  norm_num [hConductance]

theorem hReorientedEnergy (m : Fin 9 → Bool) :
    (hNetwork.reorient m).energy (fun v => (hVoltage v : ℝ)) = 1056 := by
  rw [Network.reorient_energy, hEnergy]

def vVoltage : Fin 6 → ℤ := fun v => (vHeight v : ℤ)

def vFlux : Fin 6 → ℤ := ![-33, 0, 0, 0, 0, 33]

def vIncidence : Matrix (Fin 6) (Fin 9) ℤ :=
  Matrix.of ![![-1, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, -1, 0, 0, -1],
    ![1, -1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 1, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, -1, 1],
    ![0, 1, 0, 1, 0, 0, 0, 1, 0]]

def vLaplacian : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![![2, -1, -1, 0, 0, 0],
    ![-1, 3, 0, -1, -1, 0],
    ![-1, 0, 3, -1, 0, -1],
    ![0, -1, -1, 4, -1, -1],
    ![0, -1, 0, -1, 3, -1],
    ![0, 0, -1, -1, -1, 3]]

theorem vIntCurrent : ∀ i : Fin 9, vNetwork.intCurrent vVoltage i =
    ((example32x33Data i).side : ℤ) := by decide

theorem vCurrent (i : Fin 9) : vNetwork.current (fun v => (vVoltage v : ℝ)) i =
    ((example32x33Data i).side : ℝ) := by
  simp only [Network.intCurrent_cast, vIntCurrent, Int.cast_natCast]

theorem vCurrent_pos (i : Fin 9) : 0 < vNetwork.current (fun v => (vVoltage v : ℝ)) i := by
  rw [vCurrent]
  exact_mod_cast data_side_pos i

theorem vCurrent_injective : Function.Injective (vNetwork.current (fun v => (vVoltage v : ℝ))) := by
  intro i j h
  rw [vCurrent, vCurrent] at h
  exact data_side_injective (by exact_mod_cast h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem vIntIncidence : ∀ v e, vNetwork.intIncidence v e = vIncidence v e := by
  intro v e
  fin_cases v <;> fin_cases e <;> rfl

theorem vIncidence_eq : vNetwork.incidence ℤ = vIncidence := by
  rw [← vNetwork.intIncidence_eq]
  ext v e
  exact vIntIncidence v e

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem vIntLaplacian : ∀ v w, vNetwork.intLaplacian v w = vLaplacian v w := by
  intro v w
  fin_cases v <;> fin_cases w <;> rfl

theorem vLaplacian_eq : vNetwork.laplacian ℤ = vLaplacian := by
  rw [← vNetwork.intLaplacian_eq]
  ext v w
  exact vIntLaplacian v w

theorem vIntDivergence : ∀ v, vNetwork.intDivergence vVoltage v = vFlux v := by decide

theorem vDivergence (v : Fin 6) : vNetwork.divergence (fun w => (vVoltage w : ℝ)) v =
    (vFlux v : ℝ) := by
  rw [vNetwork.intDivergence_cast, vIntDivergence]

theorem vIntEnergy : vNetwork.intEnergy vVoltage = 1056 := by decide

theorem vEnergy : vNetwork.energy (fun v => (vVoltage v : ℝ)) = 1056 := by
  norm_num [vNetwork.intEnergy_cast, vIntEnergy]

theorem vInteriorFlux : ∀ v : Fin 6, v ≠ 5 → v ≠ 0 → vFlux v = 0 := by decide

theorem vReachesBottom (v : Fin 6) : vNetwork.Reaches v 0 := by
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · change vNetwork.Reaches 1 0
    have h0 : vNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨4, rfl, rfl⟩)
    exact h0
  · change vNetwork.Reaches 2 0
    have h0 : vNetwork.Reaches 2 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact h0
  · change vNetwork.Reaches 3 0
    have h0 : vNetwork.Reaches 3 2 :=
      Relation.ReflTransGen.single (Or.inl ⟨2, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 2 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact (h0).trans h1
  · change vNetwork.Reaches 4 0
    have h0 : vNetwork.Reaches 4 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨8, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨4, rfl, rfl⟩)
    exact (h0).trans h1
  · change vNetwork.Reaches 5 0
    have h0 : vNetwork.Reaches 5 2 :=
      Relation.ReflTransGen.single (Or.inl ⟨1, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 2 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact (h0).trans h1

theorem vAccess (v : Fin 6) : vNetwork.Reaches v 5 ∨ vNetwork.Reaches v 0 :=
  Or.inr (vReachesBottom v)

theorem vConnected : vNetwork.connectivityGraph.Connected := by
  refine { nonempty := ⟨0⟩, preconnected := ?_ }
  intro x y
  exact (vNetwork.connectivityGraph_reachable x y).mpr
    ((vReachesBottom x).trans (vNetwork.reaches_reverse_path (vReachesBottom y)))

/-- Geometric potential divided by the pole voltage. -/
noncomputable def vUnitVoltage (v : Fin 6) : ℝ := (vVoltage v : ℝ) / 32

theorem vUnitVoltage_spec : vNetwork.IsUnitPotential 5 0 vUnitVoltage := by
  refine ⟨by norm_num [vUnitVoltage, vVoltage, vHeight_top],
    by norm_num [vUnitVoltage, vVoltage, vHeight_bottom], ?_⟩
  intro v h5 h0
  unfold vUnitVoltage
  norm_num [Network.divergence_div, vDivergence, vInteriorFlux v h5 h0]

theorem vUnitPotential : vNetwork.unitPotential 5 0 (by decide) vAccess = vUnitVoltage :=
  vNetwork.unitPotential_unique 5 0 vAccess _ _
    (vNetwork.unitPotential_spec 5 0 (by decide) vAccess) vUnitVoltage_spec

theorem vConductance : vNetwork.effectiveConductance 5 0 (by decide) vAccess = (33 : ℝ) / 32 := by
  rw [vNetwork.effectiveConductance_eq_of_unitPotential 5 0 (by decide) vAccess _ vUnitVoltage_spec]
  unfold vUnitVoltage
  have hflux : vFlux 5 = 33 := rfl
  norm_num [Network.divergence_div, vDivergence, hflux]

theorem vResistance : vNetwork.effectiveResistance 5 0 (by decide) vAccess
    (vReachesBottom 5) = (32 : ℝ) / 33 := by
  unfold Network.effectiveResistance
  norm_num [vConductance]

theorem vReorientedEnergy (m : Fin 9 → Bool) :
    (vNetwork.reorient m).energy (fun v => (vVoltage v : ℝ)) = 1056 := by
  rw [Network.reorient_energy, vEnergy]

#print axioms Theorie.Pavages.Example32x33.hVoltage
#print axioms Theorie.Pavages.Example32x33.hFlux
#print axioms Theorie.Pavages.Example32x33.hIncidence
#print axioms Theorie.Pavages.Example32x33.hLaplacian
#print axioms Theorie.Pavages.Example32x33.hIntCurrent
#print axioms Theorie.Pavages.Example32x33.hCurrent
#print axioms Theorie.Pavages.Example32x33.hCurrent_pos
#print axioms Theorie.Pavages.Example32x33.hCurrent_injective
#print axioms Theorie.Pavages.Example32x33.hIntIncidence
#print axioms Theorie.Pavages.Example32x33.hIncidence_eq
#print axioms Theorie.Pavages.Example32x33.hIntLaplacian
#print axioms Theorie.Pavages.Example32x33.hLaplacian_eq
#print axioms Theorie.Pavages.Example32x33.hIntDivergence
#print axioms Theorie.Pavages.Example32x33.hDivergence
#print axioms Theorie.Pavages.Example32x33.hIntEnergy
#print axioms Theorie.Pavages.Example32x33.hEnergy
#print axioms Theorie.Pavages.Example32x33.hInteriorFlux
#print axioms Theorie.Pavages.Example32x33.hReachesBottom
#print axioms Theorie.Pavages.Example32x33.hAccess
#print axioms Theorie.Pavages.Example32x33.hConnected
#print axioms Theorie.Pavages.Example32x33.hUnitVoltage
#print axioms Theorie.Pavages.Example32x33.hUnitVoltage_spec
#print axioms Theorie.Pavages.Example32x33.hUnitPotential
#print axioms Theorie.Pavages.Example32x33.hConductance
#print axioms Theorie.Pavages.Example32x33.hResistance
#print axioms Theorie.Pavages.Example32x33.hReorientedEnergy
#print axioms Theorie.Pavages.Example32x33.vVoltage
#print axioms Theorie.Pavages.Example32x33.vFlux
#print axioms Theorie.Pavages.Example32x33.vIncidence
#print axioms Theorie.Pavages.Example32x33.vLaplacian
#print axioms Theorie.Pavages.Example32x33.vIntCurrent
#print axioms Theorie.Pavages.Example32x33.vCurrent
#print axioms Theorie.Pavages.Example32x33.vCurrent_pos
#print axioms Theorie.Pavages.Example32x33.vCurrent_injective
#print axioms Theorie.Pavages.Example32x33.vIntIncidence
#print axioms Theorie.Pavages.Example32x33.vIncidence_eq
#print axioms Theorie.Pavages.Example32x33.vIntLaplacian
#print axioms Theorie.Pavages.Example32x33.vLaplacian_eq
#print axioms Theorie.Pavages.Example32x33.vIntDivergence
#print axioms Theorie.Pavages.Example32x33.vDivergence
#print axioms Theorie.Pavages.Example32x33.vIntEnergy
#print axioms Theorie.Pavages.Example32x33.vEnergy
#print axioms Theorie.Pavages.Example32x33.vInteriorFlux
#print axioms Theorie.Pavages.Example32x33.vReachesBottom
#print axioms Theorie.Pavages.Example32x33.vAccess
#print axioms Theorie.Pavages.Example32x33.vConnected
#print axioms Theorie.Pavages.Example32x33.vUnitVoltage
#print axioms Theorie.Pavages.Example32x33.vUnitVoltage_spec
#print axioms Theorie.Pavages.Example32x33.vUnitPotential
#print axioms Theorie.Pavages.Example32x33.vConductance
#print axioms Theorie.Pavages.Example32x33.vResistance
#print axioms Theorie.Pavages.Example32x33.vReorientedEnergy

end Theorie.Pavages.Example32x33
