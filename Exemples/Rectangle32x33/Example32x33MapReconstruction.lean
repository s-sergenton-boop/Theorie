import Exemples.Rectangle32x33.Example32x33Map
import Exemples.ExampleSimplicityCertificates

/-! # Indexed reconstruction from the canonical marked map -/
open Theorie.Reseaux

namespace Theorie.Pavages.Example32x33

noncomputable def mapHVoltage : rotationMap.Vertex → ℝ :=
  (fun v => (hVoltage v : ℝ)) ∘ rotationMap.primalLabel hCompleted hRealizes

noncomputable def mapVVoltage : rotationMap.Face → ℝ :=
  (fun v => (vVoltage v : ℝ)) ∘ rotationMap.dualLabel vCompleted vRealizes

theorem mapHCurrent (e : Fin 9) : rotationMap.polarPrimal.current mapHVoltage e =
    hNetwork.current (fun v => (hVoltage v : ℝ)) e := rfl

theorem mapVCurrent (e : Fin 9) : rotationMap.polarDual.current mapVVoltage e =
    vNetwork.current (fun v => (vVoltage v : ℝ)) e := rfl

theorem mapCommonCurrents : rotationMap.polarDual.current mapVVoltage =
    rotationMap.polarPrimal.current mapHVoltage := by
  funext e
  rw [mapVCurrent, mapHCurrent, commonCurrents]

theorem mapHCurrent_pos (e : Fin 9) : 0 < rotationMap.polarPrimal.current mapHVoltage e := by
  rw [mapHCurrent]
  exact hCurrent_pos e

theorem mapHCurrent_injective : Function.Injective (rotationMap.polarPrimal.current mapHVoltage) := by
  intro e f h
  rw [mapHCurrent, mapHCurrent] at h
  exact hCurrent_injective h

theorem mapHVoltage_top : mapHVoltage rotationMap.polarTop = 33 := by
  change (hVoltage 5 : ℝ) = 33
  norm_num [hVoltage, hHeight_top]

theorem mapHVoltage_bottom : mapHVoltage rotationMap.polarBottom = 0 := by
  change (hVoltage 0 : ℝ) = 0
  norm_num [hVoltage, hHeight_bottom]

theorem mapVVoltage_right : mapVVoltage rotationMap.polarRight = 32 := by
  change (vVoltage 5 : ℝ) = 32
  norm_num [vVoltage, vHeight_top]

theorem mapVVoltage_left : mapVVoltage rotationMap.polarLeft = 0 := by
  change (vVoltage 0 : ℝ) = 0
  norm_num [vVoltage, vHeight_bottom]

theorem mapHEnergy : rotationMap.polarPrimal.energy mapHVoltage = 1056 := by
  rw [mapHVoltage, rotationMap.polarPrimal_energy hCompleted hRealizes]
  exact hEnergy

theorem mapVEnergy : rotationMap.polarDual.energy mapVVoltage = 1056 := by
  rw [mapVVoltage, rotationMap.polarDual_energy vCompleted vRealizes]
  exact vEnergy

noncomputable def mapActiveEquiv : Fin 9 ≃
    {e : Fin 9 // rotationMap.polarPrimal.current mapHVoltage e ≠ 0} :=
  allActiveEquiv rotationMap.polarPrimal mapHVoltage (fun e => (mapHCurrent_pos e).ne')

/-- Use the canonical map networks, not their finite labels, for reconstruction. -/
noncomputable def mapReconstructed : Tiling 32 33 9 := by
  letI : Finite rotationMap.Vertex := rotationMap.finite_vertex
  letI : Finite rotationMap.Face := rotationMap.finite_face
  letI : Fintype rotationMap.Vertex := Fintype.ofFinite _
  letI : Fintype rotationMap.Face := Fintype.ofFinite _
  exact reconstructedTiling rotationMap.polarPrimal rotationMap.polarDual
    rotationMap.polarTop rotationMap.polarBottom rotationMap.polarRight rotationMap.polarLeft
    (rotationMap.polar_completions_dual mapConnectedEuler.1 mapConnectedEuler.2).1
    mapHVoltage mapVVoltage mapCommonCurrents 32 33 (by norm_num) (by norm_num)
    mapHVoltage_top mapHVoltage_bottom mapVVoltage_right mapVVoltage_left mapActiveEquiv

theorem mapReconstructed_tile (i : Fin 9) : mapReconstructed.tile i = example32x33.tile i := by
  rw [← reconstructed_tile i]
  apply square_eq_of_coordinates
  · rfl
  · rfl
  · rfl

theorem mapReconstructed_perfect : mapReconstructed.IsPerfect := by
  intro i j h
  change (mapReconstructed.tile i).side = (mapReconstructed.tile j).side at h
  rw [mapReconstructed_tile, mapReconstructed_tile] at h
  exact example32x33_isPerfect h

theorem mapReconstructed_primitive : mapReconstructed.IsPrimitive := by
  obtain ⟨s, hs, hg⟩ := example32x33_isPrimitive
  exact ⟨s, fun i => (congrArg Square.side (mapReconstructed_tile i)).trans (hs i), hg⟩

theorem mapReconstructed_simple : mapReconstructed.IsSimple := by
  exact (mapReconstructed.isSimple_iff_natCornerTest example32x33Data data_side_pos
    (fun i => (mapReconstructed_tile i).trans rfl)).mpr example32x33_cornerTest

#print axioms Theorie.Pavages.Example32x33.mapHVoltage
#print axioms Theorie.Pavages.Example32x33.mapVVoltage
#print axioms Theorie.Pavages.Example32x33.mapHCurrent
#print axioms Theorie.Pavages.Example32x33.mapVCurrent
#print axioms Theorie.Pavages.Example32x33.mapCommonCurrents
#print axioms Theorie.Pavages.Example32x33.mapHCurrent_pos
#print axioms Theorie.Pavages.Example32x33.mapHCurrent_injective
#print axioms Theorie.Pavages.Example32x33.mapHVoltage_top
#print axioms Theorie.Pavages.Example32x33.mapHVoltage_bottom
#print axioms Theorie.Pavages.Example32x33.mapVVoltage_right
#print axioms Theorie.Pavages.Example32x33.mapVVoltage_left
#print axioms Theorie.Pavages.Example32x33.mapHEnergy
#print axioms Theorie.Pavages.Example32x33.mapVEnergy
#print axioms Theorie.Pavages.Example32x33.mapActiveEquiv
#print axioms Theorie.Pavages.Example32x33.mapReconstructed
#print axioms Theorie.Pavages.Example32x33.mapReconstructed_tile
#print axioms Theorie.Pavages.Example32x33.mapReconstructed_perfect
#print axioms Theorie.Pavages.Example32x33.mapReconstructed_primitive
#print axioms Theorie.Pavages.Example32x33.mapReconstructed_simple

end Theorie.Pavages.Example32x33
