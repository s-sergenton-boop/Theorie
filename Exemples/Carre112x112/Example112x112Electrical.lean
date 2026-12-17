import Exemples.Carre112x112.Example112x112Networks
import Certification.IntegerCertificates
import Reseaux.EdgeReorientation

/-! # Exact electrical and matrix data, independent of the level equivalences -/
open Theorie.Reseaux
open scoped BigOperators Matrix
namespace Theorie.Pavages.Example112x112

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def hVoltage : Fin 11 → ℤ := fun v => (hHeight v : ℤ)

def hFlux : Fin 11 → ℤ := ![-112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 112]

def hIncidence : Matrix (Fin 11) (Fin 21) ℤ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 1, 1, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def hLaplacian : Matrix (Fin 11) (Fin 11) ℤ :=
  Matrix.of ![![3, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 3, -1, 0, 0, 0, -1, 0, 0, 0, 0],
    ![-1, -1, 4, 0, -1, 0, -1, 0, 0, 0, 0],
    ![-1, 0, 0, 3, 0, -1, 0, -1, 0, 0, 0],
    ![0, 0, -1, 0, 3, -1, -1, 0, 0, 0, 0],
    ![0, 0, 0, -1, -1, 5, -1, -1, -1, 0, 0],
    ![0, -1, -1, 0, -1, -1, 6, 0, -1, 0, -1],
    ![0, 0, 0, -1, 0, -1, 0, 4, -1, -1, 0],
    ![0, 0, 0, 0, 0, -1, -1, -1, 5, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, -1, -1, 3, -1],
    ![0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 3]]

theorem hIntCurrent : ∀ i : Fin 21, hNetwork.intCurrent hVoltage i =
    ((example112x112Data i).side : ℤ) := by decide

theorem hCurrent (i : Fin 21) : hNetwork.current (fun v => (hVoltage v : ℝ)) i =
    ((example112x112Data i).side : ℝ) := by
  simp only [Network.intCurrent_cast, hIntCurrent, Int.cast_natCast]

theorem hCurrent_pos (i : Fin 21) : 0 < hNetwork.current (fun v => (hVoltage v : ℝ)) i := by
  rw [hCurrent]
  exact_mod_cast data_side_pos i

theorem hCurrent_injective : Function.Injective (hNetwork.current (fun v => (hVoltage v : ℝ))) := by
  intro i j h
  rw [hCurrent, hCurrent] at h
  exact data_side_injective (by exact_mod_cast h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem hIntIncidence : ∀ v e, hNetwork.intIncidence v e = hIncidence v e := by
  intro v e
  fin_cases v <;> fin_cases e <;> rfl

theorem hIncidence_eq : hNetwork.incidence ℤ = hIncidence := by
  rw [← hNetwork.intIncidence_eq]
  ext v e
  exact hIntIncidence v e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem hIntLaplacian : ∀ v w, hNetwork.intLaplacian v w = hLaplacian v w := by
  intro v w
  fin_cases v <;> fin_cases w <;> rfl

theorem hLaplacian_eq : hNetwork.laplacian ℤ = hLaplacian := by
  rw [← hNetwork.intLaplacian_eq]
  ext v w
  exact hIntLaplacian v w

theorem hIntDivergence : ∀ v, hNetwork.intDivergence hVoltage v = hFlux v := by decide

theorem hDivergence (v : Fin 11) : hNetwork.divergence (fun w => (hVoltage w : ℝ)) v =
    (hFlux v : ℝ) := by
  rw [hNetwork.intDivergence_cast, hIntDivergence]

theorem hIntEnergy : hNetwork.intEnergy hVoltage = 12544 := by decide

theorem hEnergy : hNetwork.energy (fun v => (hVoltage v : ℝ)) = 12544 := by
  norm_num [hNetwork.intEnergy_cast, hIntEnergy]

theorem hInteriorFlux : ∀ v : Fin 11, v ≠ 10 → v ≠ 0 → hFlux v = 0 := by decide

theorem hReachesBottom (v : Fin 11) : hNetwork.Reaches v 0 := by
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · change hNetwork.Reaches 1 0
    have h0 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨20, rfl, rfl⟩)
    exact h0
  · change hNetwork.Reaches 2 0
    have h0 : hNetwork.Reaches 2 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨18, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨20, rfl, rfl⟩)
    exact (h0).trans h1
  · change hNetwork.Reaches 3 0
    have h0 : hNetwork.Reaches 3 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨17, rfl, rfl⟩)
    exact h0
  · change hNetwork.Reaches 4 0
    have h0 : hNetwork.Reaches 4 2 :=
      Relation.ReflTransGen.single (Or.inl ⟨16, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 2 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨18, rfl, rfl⟩)
    have h2 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨20, rfl, rfl⟩)
    exact ((h0).trans h1).trans h2
  · change hNetwork.Reaches 5 0
    have h0 : hNetwork.Reaches 5 4 :=
      Relation.ReflTransGen.single (Or.inl ⟨14, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 4 2 :=
      Relation.ReflTransGen.single (Or.inl ⟨16, rfl, rfl⟩)
    have h2 : hNetwork.Reaches 2 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨18, rfl, rfl⟩)
    have h3 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨20, rfl, rfl⟩)
    exact (((h0).trans h1).trans h2).trans h3
  · change hNetwork.Reaches 6 0
    have h0 : hNetwork.Reaches 6 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨10, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨20, rfl, rfl⟩)
    exact (h0).trans h1
  · change hNetwork.Reaches 7 0
    have h0 : hNetwork.Reaches 7 5 :=
      Relation.ReflTransGen.single (Or.inl ⟨8, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 5 4 :=
      Relation.ReflTransGen.single (Or.inl ⟨14, rfl, rfl⟩)
    have h2 : hNetwork.Reaches 4 2 :=
      Relation.ReflTransGen.single (Or.inl ⟨16, rfl, rfl⟩)
    have h3 : hNetwork.Reaches 2 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨18, rfl, rfl⟩)
    have h4 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨20, rfl, rfl⟩)
    exact ((((h0).trans h1).trans h2).trans h3).trans h4
  · change hNetwork.Reaches 8 0
    have h0 : hNetwork.Reaches 8 6 :=
      Relation.ReflTransGen.single (Or.inl ⟨5, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 6 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨10, rfl, rfl⟩)
    have h2 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨20, rfl, rfl⟩)
    exact ((h0).trans h1).trans h2
  · change hNetwork.Reaches 9 0
    have h0 : hNetwork.Reaches 9 8 :=
      Relation.ReflTransGen.single (Or.inl ⟨3, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 8 6 :=
      Relation.ReflTransGen.single (Or.inl ⟨5, rfl, rfl⟩)
    have h2 : hNetwork.Reaches 6 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨10, rfl, rfl⟩)
    have h3 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨20, rfl, rfl⟩)
    exact (((h0).trans h1).trans h2).trans h3
  · change hNetwork.Reaches 10 0
    have h0 : hNetwork.Reaches 10 6 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    have h1 : hNetwork.Reaches 6 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨10, rfl, rfl⟩)
    have h2 : hNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨20, rfl, rfl⟩)
    exact ((h0).trans h1).trans h2

theorem hAccess (v : Fin 11) : hNetwork.Reaches v 10 ∨ hNetwork.Reaches v 0 :=
  Or.inr (hReachesBottom v)

theorem hConnected : hNetwork.connectivityGraph.Connected := by
  refine { nonempty := ⟨0⟩, preconnected := ?_ }
  intro x y
  exact (hNetwork.connectivityGraph_reachable x y).mpr
    ((hReachesBottom x).trans (hNetwork.reaches_reverse_path (hReachesBottom y)))

/-- Geometric potential divided by the pole voltage. -/
noncomputable def hUnitVoltage (v : Fin 11) : ℝ := (hVoltage v : ℝ) / 112

theorem hUnitVoltage_spec : hNetwork.IsUnitPotential 10 0 hUnitVoltage := by
  refine ⟨by norm_num [hUnitVoltage, hVoltage, hHeight_top],
    by norm_num [hUnitVoltage, hVoltage, hHeight_bottom], ?_⟩
  intro v h5 h0
  unfold hUnitVoltage
  norm_num [Network.divergence_div, hDivergence, hInteriorFlux v h5 h0]

theorem hUnitPotential : hNetwork.unitPotential 10 0 (by decide) hAccess = hUnitVoltage :=
  hNetwork.unitPotential_unique 10 0 hAccess _ _
    (hNetwork.unitPotential_spec 10 0 (by decide) hAccess) hUnitVoltage_spec

theorem hConductance : hNetwork.effectiveConductance 10 0 (by decide) hAccess = (112 : ℝ) / 112 := by
  rw [hNetwork.effectiveConductance_eq_of_unitPotential 10 0 (by decide) hAccess _ hUnitVoltage_spec]
  unfold hUnitVoltage
  have hflux : hFlux 10 = 112 := rfl
  norm_num [Network.divergence_div, hDivergence, hflux]

theorem hResistance : hNetwork.effectiveResistance 10 0 (by decide) hAccess
    (hReachesBottom 10) = (112 : ℝ) / 112 := by
  unfold Network.effectiveResistance
  norm_num [hConductance]

theorem hReorientedEnergy (m : Fin 21 → Bool) :
    (hNetwork.reorient m).energy (fun v => (hVoltage v : ℝ)) = 12544 := by
  rw [Network.reorient_energy, hEnergy]

def vVoltage : Fin 13 → ℤ := fun v => (vHeight v : ℤ)

def vFlux : Fin 13 → ℤ := ![-112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 112]

def vIncidence : Matrix (Fin 13) (Fin 21) ℤ :=
  Matrix.of ![![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1],
    ![1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]

def vLaplacian : Matrix (Fin 13) (Fin 13) ℤ :=
  Matrix.of ![![3, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 3, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, -1, 3, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 3, 0, 0, -1, 0, 0, -1, 0, 0, 0],
    ![0, -1, 0, 0, 3, -1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 3, -1, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, -1, 3, 0, -1, 0, 0, 0, 0],
    ![0, 0, -1, 0, -1, -1, 0, 5, 0, 0, -1, 0, -1],
    ![0, 0, 0, 0, 0, 0, -1, 0, 3, 0, -1, -1, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 3, 0, -1, -1],
    ![0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 3, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 3, -1],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, -1, 4]]

theorem vIntCurrent : ∀ i : Fin 21, vNetwork.intCurrent vVoltage i =
    ((example112x112Data i).side : ℤ) := by decide

theorem vCurrent (i : Fin 21) : vNetwork.current (fun v => (vVoltage v : ℝ)) i =
    ((example112x112Data i).side : ℝ) := by
  simp only [Network.intCurrent_cast, vIntCurrent, Int.cast_natCast]

theorem vCurrent_pos (i : Fin 21) : 0 < vNetwork.current (fun v => (vVoltage v : ℝ)) i := by
  rw [vCurrent]
  exact_mod_cast data_side_pos i

theorem vCurrent_injective : Function.Injective (vNetwork.current (fun v => (vVoltage v : ℝ))) := by
  intro i j h
  rw [vCurrent, vCurrent] at h
  exact data_side_injective (by exact_mod_cast h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem vIntIncidence : ∀ v e, vNetwork.intIncidence v e = vIncidence v e := by
  intro v e
  fin_cases v <;> fin_cases e <;> rfl

theorem vIncidence_eq : vNetwork.incidence ℤ = vIncidence := by
  rw [← vNetwork.intIncidence_eq]
  ext v e
  exact vIntIncidence v e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem vIntLaplacian : ∀ v w, vNetwork.intLaplacian v w = vLaplacian v w := by
  intro v w
  fin_cases v <;> fin_cases w <;> rfl

theorem vLaplacian_eq : vNetwork.laplacian ℤ = vLaplacian := by
  rw [← vNetwork.intLaplacian_eq]
  ext v w
  exact vIntLaplacian v w

theorem vIntDivergence : ∀ v, vNetwork.intDivergence vVoltage v = vFlux v := by decide

theorem vDivergence (v : Fin 13) : vNetwork.divergence (fun w => (vVoltage w : ℝ)) v =
    (vFlux v : ℝ) := by
  rw [vNetwork.intDivergence_cast, vIntDivergence]

theorem vIntEnergy : vNetwork.intEnergy vVoltage = 12544 := by decide

theorem vEnergy : vNetwork.energy (fun v => (vVoltage v : ℝ)) = 12544 := by
  norm_num [vNetwork.intEnergy_cast, vIntEnergy]

theorem vInteriorFlux : ∀ v : Fin 13, v ≠ 12 → v ≠ 0 → vFlux v = 0 := by decide

theorem vReachesBottom (v : Fin 13) : vNetwork.Reaches v 0 := by
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · change vNetwork.Reaches 1 0
    have h0 : vNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨10, rfl, rfl⟩)
    exact h0
  · change vNetwork.Reaches 2 0
    have h0 : vNetwork.Reaches 2 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨18, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨10, rfl, rfl⟩)
    exact (h0).trans h1
  · change vNetwork.Reaches 3 0
    have h0 : vNetwork.Reaches 3 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact h0
  · change vNetwork.Reaches 4 0
    have h0 : vNetwork.Reaches 4 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨11, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨10, rfl, rfl⟩)
    exact (h0).trans h1
  · change vNetwork.Reaches 5 0
    have h0 : vNetwork.Reaches 5 4 :=
      Relation.ReflTransGen.single (Or.inl ⟨12, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 4 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨11, rfl, rfl⟩)
    have h2 : vNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨10, rfl, rfl⟩)
    exact ((h0).trans h1).trans h2
  · change vNetwork.Reaches 6 0
    have h0 : vNetwork.Reaches 6 3 :=
      Relation.ReflTransGen.single (Or.inl ⟨5, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 3 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact (h0).trans h1
  · change vNetwork.Reaches 7 0
    have h0 : vNetwork.Reaches 7 5 :=
      Relation.ReflTransGen.single (Or.inl ⟨14, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 5 4 :=
      Relation.ReflTransGen.single (Or.inl ⟨12, rfl, rfl⟩)
    have h2 : vNetwork.Reaches 4 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨11, rfl, rfl⟩)
    have h3 : vNetwork.Reaches 1 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨10, rfl, rfl⟩)
    exact (((h0).trans h1).trans h2).trans h3
  · change vNetwork.Reaches 8 0
    have h0 : vNetwork.Reaches 8 6 :=
      Relation.ReflTransGen.single (Or.inl ⟨6, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 6 3 :=
      Relation.ReflTransGen.single (Or.inl ⟨5, rfl, rfl⟩)
    have h2 : vNetwork.Reaches 3 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact ((h0).trans h1).trans h2
  · change vNetwork.Reaches 9 0
    have h0 : vNetwork.Reaches 9 3 :=
      Relation.ReflTransGen.single (Or.inl ⟨1, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 3 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact (h0).trans h1
  · change vNetwork.Reaches 10 0
    have h0 : vNetwork.Reaches 10 8 :=
      Relation.ReflTransGen.single (Or.inl ⟨8, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 8 6 :=
      Relation.ReflTransGen.single (Or.inl ⟨6, rfl, rfl⟩)
    have h2 : vNetwork.Reaches 6 3 :=
      Relation.ReflTransGen.single (Or.inl ⟨5, rfl, rfl⟩)
    have h3 : vNetwork.Reaches 3 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact (((h0).trans h1).trans h2).trans h3
  · change vNetwork.Reaches 11 0
    have h0 : vNetwork.Reaches 11 9 :=
      Relation.ReflTransGen.single (Or.inl ⟨3, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 9 3 :=
      Relation.ReflTransGen.single (Or.inl ⟨1, rfl, rfl⟩)
    have h2 : vNetwork.Reaches 3 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact ((h0).trans h1).trans h2
  · change vNetwork.Reaches 12 0
    have h0 : vNetwork.Reaches 12 9 :=
      Relation.ReflTransGen.single (Or.inl ⟨2, rfl, rfl⟩)
    have h1 : vNetwork.Reaches 9 3 :=
      Relation.ReflTransGen.single (Or.inl ⟨1, rfl, rfl⟩)
    have h2 : vNetwork.Reaches 3 0 :=
      Relation.ReflTransGen.single (Or.inl ⟨0, rfl, rfl⟩)
    exact ((h0).trans h1).trans h2

theorem vAccess (v : Fin 13) : vNetwork.Reaches v 12 ∨ vNetwork.Reaches v 0 :=
  Or.inr (vReachesBottom v)

theorem vConnected : vNetwork.connectivityGraph.Connected := by
  refine { nonempty := ⟨0⟩, preconnected := ?_ }
  intro x y
  exact (vNetwork.connectivityGraph_reachable x y).mpr
    ((vReachesBottom x).trans (vNetwork.reaches_reverse_path (vReachesBottom y)))

/-- Geometric potential divided by the pole voltage. -/
noncomputable def vUnitVoltage (v : Fin 13) : ℝ := (vVoltage v : ℝ) / 112

theorem vUnitVoltage_spec : vNetwork.IsUnitPotential 12 0 vUnitVoltage := by
  refine ⟨by norm_num [vUnitVoltage, vVoltage, vHeight_top],
    by norm_num [vUnitVoltage, vVoltage, vHeight_bottom], ?_⟩
  intro v h5 h0
  unfold vUnitVoltage
  norm_num [Network.divergence_div, vDivergence, vInteriorFlux v h5 h0]

theorem vUnitPotential : vNetwork.unitPotential 12 0 (by decide) vAccess = vUnitVoltage :=
  vNetwork.unitPotential_unique 12 0 vAccess _ _
    (vNetwork.unitPotential_spec 12 0 (by decide) vAccess) vUnitVoltage_spec

theorem vConductance : vNetwork.effectiveConductance 12 0 (by decide) vAccess = (112 : ℝ) / 112 := by
  rw [vNetwork.effectiveConductance_eq_of_unitPotential 12 0 (by decide) vAccess _ vUnitVoltage_spec]
  unfold vUnitVoltage
  have hflux : vFlux 12 = 112 := rfl
  norm_num [Network.divergence_div, vDivergence, hflux]

theorem vResistance : vNetwork.effectiveResistance 12 0 (by decide) vAccess
    (vReachesBottom 12) = (112 : ℝ) / 112 := by
  unfold Network.effectiveResistance
  norm_num [vConductance]

theorem vReorientedEnergy (m : Fin 21 → Bool) :
    (vNetwork.reorient m).energy (fun v => (vVoltage v : ℝ)) = 12544 := by
  rw [Network.reorient_energy, vEnergy]

#print axioms Theorie.Pavages.Example112x112.hVoltage
#print axioms Theorie.Pavages.Example112x112.hFlux
#print axioms Theorie.Pavages.Example112x112.hIncidence
#print axioms Theorie.Pavages.Example112x112.hLaplacian
#print axioms Theorie.Pavages.Example112x112.hIntCurrent
#print axioms Theorie.Pavages.Example112x112.hCurrent
#print axioms Theorie.Pavages.Example112x112.hCurrent_pos
#print axioms Theorie.Pavages.Example112x112.hCurrent_injective
#print axioms Theorie.Pavages.Example112x112.hIntIncidence
#print axioms Theorie.Pavages.Example112x112.hIncidence_eq
#print axioms Theorie.Pavages.Example112x112.hIntLaplacian
#print axioms Theorie.Pavages.Example112x112.hLaplacian_eq
#print axioms Theorie.Pavages.Example112x112.hIntDivergence
#print axioms Theorie.Pavages.Example112x112.hDivergence
#print axioms Theorie.Pavages.Example112x112.hIntEnergy
#print axioms Theorie.Pavages.Example112x112.hEnergy
#print axioms Theorie.Pavages.Example112x112.hInteriorFlux
#print axioms Theorie.Pavages.Example112x112.hReachesBottom
#print axioms Theorie.Pavages.Example112x112.hAccess
#print axioms Theorie.Pavages.Example112x112.hConnected
#print axioms Theorie.Pavages.Example112x112.hUnitVoltage
#print axioms Theorie.Pavages.Example112x112.hUnitVoltage_spec
#print axioms Theorie.Pavages.Example112x112.hUnitPotential
#print axioms Theorie.Pavages.Example112x112.hConductance
#print axioms Theorie.Pavages.Example112x112.hResistance
#print axioms Theorie.Pavages.Example112x112.hReorientedEnergy
#print axioms Theorie.Pavages.Example112x112.vVoltage
#print axioms Theorie.Pavages.Example112x112.vFlux
#print axioms Theorie.Pavages.Example112x112.vIncidence
#print axioms Theorie.Pavages.Example112x112.vLaplacian
#print axioms Theorie.Pavages.Example112x112.vIntCurrent
#print axioms Theorie.Pavages.Example112x112.vCurrent
#print axioms Theorie.Pavages.Example112x112.vCurrent_pos
#print axioms Theorie.Pavages.Example112x112.vCurrent_injective
#print axioms Theorie.Pavages.Example112x112.vIntIncidence
#print axioms Theorie.Pavages.Example112x112.vIncidence_eq
#print axioms Theorie.Pavages.Example112x112.vIntLaplacian
#print axioms Theorie.Pavages.Example112x112.vLaplacian_eq
#print axioms Theorie.Pavages.Example112x112.vIntDivergence
#print axioms Theorie.Pavages.Example112x112.vDivergence
#print axioms Theorie.Pavages.Example112x112.vIntEnergy
#print axioms Theorie.Pavages.Example112x112.vEnergy
#print axioms Theorie.Pavages.Example112x112.vInteriorFlux
#print axioms Theorie.Pavages.Example112x112.vReachesBottom
#print axioms Theorie.Pavages.Example112x112.vAccess
#print axioms Theorie.Pavages.Example112x112.vConnected
#print axioms Theorie.Pavages.Example112x112.vUnitVoltage
#print axioms Theorie.Pavages.Example112x112.vUnitVoltage_spec
#print axioms Theorie.Pavages.Example112x112.vUnitPotential
#print axioms Theorie.Pavages.Example112x112.vConductance
#print axioms Theorie.Pavages.Example112x112.vResistance
#print axioms Theorie.Pavages.Example112x112.vReorientedEnergy

end Theorie.Pavages.Example112x112
