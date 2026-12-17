import Exemples.Rectangle32x33.Example32x33Electrical
import Interfaces.PolarRoundTrip
import Reseaux.PolarConnectivity

/-! # Explicit polar duality and indexed reconstruction -/
open Theorie.Reseaux
open scoped Matrix
namespace Theorie.Pavages.Example32x33

def hCompleted : Network (Fin 6) (Option (Fin 9)) := hNetwork.addPolarEdge 5 0

def vCompleted : Network (Fin 6) (Option (Fin 9)) := vNetwork.addPolarEdge 0 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem completedIntOrthogonal : ∀ v w : Fin 6,
    (hCompleted.intIncidence * vCompleted.intIncidenceᵀ) v w = 0 := by
  intro v w
  fin_cases v <;> fin_cases w <;> rfl

theorem completedOrthogonal : hCompleted.IncidenceOrthogonal vCompleted := by
  apply (hCompleted.intIncidence_orthogonal_iff vCompleted).mp
  ext v w
  exact completedIntOrthogonal v w

theorem completedDual : hCompleted.IsIncidenceDual vCompleted := by
  refine ⟨completedOrthogonal, ?_, ?_, by decide⟩
  · exact (hNetwork.addPolarEdge_connected_iff 5 0 (hReachesBottom 5)).mpr hConnected
  · exact (vNetwork.addPolarEdge_connected_iff 0 5
      (vNetwork.reaches_reverse_path (vReachesBottom 5))).mpr vConnected

theorem commonCurrents : vNetwork.current (fun v => (vVoltage v : ℝ)) =
    hNetwork.current (fun v => (hVoltage v : ℝ)) := by
  funext i
  rw [vCurrent, hCurrent]

noncomputable def activeEquiv : Fin 9 ≃
    {i : Fin 9 // hNetwork.current (fun v => (hVoltage v : ℝ)) i ≠ 0} :=
  allActiveEquiv hNetwork _ (fun i => (hCurrent_pos i).ne')

noncomputable def reconstructed : Tiling 32 33 9 :=
  reconstructedTiling hNetwork vNetwork 5 0 5 0 completedOrthogonal
    (fun v => (hVoltage v : ℝ)) (fun v => (vVoltage v : ℝ)) commonCurrents
    32 33 (by norm_num) (by norm_num)
    (by norm_num [hVoltage, hHeight_top]) (by norm_num [hVoltage, hHeight_bottom])
    (by norm_num [vVoltage, vHeight_top]) (by norm_num [vVoltage, vHeight_bottom]) activeEquiv

theorem reconstructed_tile (i : Fin 9) : reconstructed.tile i = example32x33.tile i := by
  apply square_eq_of_coordinates
  · change min (vVoltage (vNetwork.tail i) : ℝ) (vVoltage (vNetwork.head i) : ℝ) =
      ((example32x33Data i).x : ℝ)
    simp only [vVoltage, Int.cast_natCast]
    have ht : (vHeight (vNetwork.tail i) : ℝ) =
        ((example32x33Data i).x : ℝ) + ((example32x33Data i).side : ℝ) := by exact_mod_cast vTail_data i
    have hh : (vHeight (vNetwork.head i) : ℝ) = ((example32x33Data i).x : ℝ) := by exact_mod_cast vHead_data i
    rw [ht, hh]
    exact min_eq_right (le_add_of_nonneg_right (by positivity))
  · change min (hVoltage (hNetwork.tail i) : ℝ) (hVoltage (hNetwork.head i) : ℝ) =
      ((example32x33Data i).y : ℝ)
    simp only [hVoltage, Int.cast_natCast]
    have ht : (hHeight (hNetwork.tail i) : ℝ) =
        ((example32x33Data i).y : ℝ) + ((example32x33Data i).side : ℝ) := by exact_mod_cast hTail_data i
    have hh : (hHeight (hNetwork.head i) : ℝ) = ((example32x33Data i).y : ℝ) := by exact_mod_cast hHead_data i
    rw [ht, hh]
    exact min_eq_right (le_add_of_nonneg_right (by positivity))
  · change |hNetwork.current (fun v => (hVoltage v : ℝ)) i| = ((example32x33Data i).side : ℝ)
    rw [abs_of_pos (hCurrent_pos i), hCurrent]

theorem reconstructed_perfect : reconstructed.IsPerfect := by
  intro i j h
  change (reconstructed.tile i).side = (reconstructed.tile j).side at h
  rw [reconstructed_tile, reconstructed_tile] at h
  exact example32x33_isPerfect h

theorem reconstructed_primitive : reconstructed.IsPrimitive := by
  obtain ⟨s, hs, hg⟩ := example32x33_isPrimitive
  exact ⟨s, fun i => (congrArg Square.side (reconstructed_tile i)).trans (hs i), hg⟩

#print axioms Theorie.Pavages.Example32x33.hCompleted
#print axioms Theorie.Pavages.Example32x33.vCompleted
#print axioms Theorie.Pavages.Example32x33.completedIntOrthogonal
#print axioms Theorie.Pavages.Example32x33.completedOrthogonal
#print axioms Theorie.Pavages.Example32x33.completedDual
#print axioms Theorie.Pavages.Example32x33.commonCurrents
#print axioms Theorie.Pavages.Example32x33.activeEquiv
#print axioms Theorie.Pavages.Example32x33.reconstructed
#print axioms Theorie.Pavages.Example32x33.reconstructed_tile
#print axioms Theorie.Pavages.Example32x33.reconstructed_perfect
#print axioms Theorie.Pavages.Example32x33.reconstructed_primitive

end Theorie.Pavages.Example32x33
