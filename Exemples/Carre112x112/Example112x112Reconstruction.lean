import Exemples.Carre112x112.Example112x112Electrical
import Interfaces.PolarRoundTrip
import Reseaux.PolarConnectivity

/-! # Explicit polar duality and indexed reconstruction -/
open Theorie.Reseaux
open scoped Matrix
namespace Theorie.Pavages.Example112x112

def hCompleted : Network (Fin 11) (Option (Fin 21)) := hNetwork.addPolarEdge 10 0

def vCompleted : Network (Fin 13) (Option (Fin 21)) := vNetwork.addPolarEdge 0 12

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem completedIntOrthogonal : ∀ (v : Fin 11) (w : Fin 13),
    (hCompleted.intIncidence * vCompleted.intIncidenceᵀ) v w = 0 := by
  intro v w
  fin_cases v <;> fin_cases w <;> rfl

theorem completedOrthogonal : hCompleted.IncidenceOrthogonal vCompleted := by
  apply (hCompleted.intIncidence_orthogonal_iff vCompleted).mp
  ext v w
  exact completedIntOrthogonal v w

theorem completedDual : hCompleted.IsIncidenceDual vCompleted := by
  refine ⟨completedOrthogonal, ?_, ?_, by decide⟩
  · exact (hNetwork.addPolarEdge_connected_iff 10 0 (hReachesBottom 10)).mpr hConnected
  · exact (vNetwork.addPolarEdge_connected_iff 0 12
      (vNetwork.reaches_reverse_path (vReachesBottom 12))).mpr vConnected

theorem commonCurrents : vNetwork.current (fun v => (vVoltage v : ℝ)) =
    hNetwork.current (fun v => (hVoltage v : ℝ)) := by
  funext i
  rw [vCurrent, hCurrent]

noncomputable def activeEquiv : Fin 21 ≃
    {i : Fin 21 // hNetwork.current (fun v => (hVoltage v : ℝ)) i ≠ 0} :=
  allActiveEquiv hNetwork _ (fun i => (hCurrent_pos i).ne')

noncomputable def reconstructed : Tiling 112 112 21 :=
  reconstructedTiling hNetwork vNetwork 10 0 12 0 completedOrthogonal
    (fun v => (hVoltage v : ℝ)) (fun v => (vVoltage v : ℝ)) commonCurrents
    112 112 (by norm_num) (by norm_num)
    (by norm_num [hVoltage, hHeight_top]) (by norm_num [hVoltage, hHeight_bottom])
    (by norm_num [vVoltage, vHeight_top]) (by norm_num [vVoltage, vHeight_bottom]) activeEquiv

theorem reconstructed_tile (i : Fin 21) : reconstructed.tile i = example112x112.tile i := by
  apply square_eq_of_coordinates
  · change min (vVoltage (vNetwork.tail i) : ℝ) (vVoltage (vNetwork.head i) : ℝ) =
      ((example112x112Data i).x : ℝ)
    simp only [vVoltage, Int.cast_natCast]
    have ht : (vHeight (vNetwork.tail i) : ℝ) =
        ((example112x112Data i).x : ℝ) + ((example112x112Data i).side : ℝ) := by exact_mod_cast vTail_data i
    have hh : (vHeight (vNetwork.head i) : ℝ) = ((example112x112Data i).x : ℝ) := by exact_mod_cast vHead_data i
    rw [ht, hh]
    exact min_eq_right (le_add_of_nonneg_right (by positivity))
  · change min (hVoltage (hNetwork.tail i) : ℝ) (hVoltage (hNetwork.head i) : ℝ) =
      ((example112x112Data i).y : ℝ)
    simp only [hVoltage, Int.cast_natCast]
    have ht : (hHeight (hNetwork.tail i) : ℝ) =
        ((example112x112Data i).y : ℝ) + ((example112x112Data i).side : ℝ) := by exact_mod_cast hTail_data i
    have hh : (hHeight (hNetwork.head i) : ℝ) = ((example112x112Data i).y : ℝ) := by exact_mod_cast hHead_data i
    rw [ht, hh]
    exact min_eq_right (le_add_of_nonneg_right (by positivity))
  · change |hNetwork.current (fun v => (hVoltage v : ℝ)) i| = ((example112x112Data i).side : ℝ)
    rw [abs_of_pos (hCurrent_pos i), hCurrent]

theorem reconstructed_perfect : reconstructed.IsPerfect := by
  intro i j h
  change (reconstructed.tile i).side = (reconstructed.tile j).side at h
  rw [reconstructed_tile, reconstructed_tile] at h
  exact example112x112_isPerfect h

theorem reconstructed_primitive : reconstructed.IsPrimitive := by
  obtain ⟨s, hs, hg⟩ := example112x112_isPrimitive
  exact ⟨s, fun i => (congrArg Square.side (reconstructed_tile i)).trans (hs i), hg⟩

#print axioms Theorie.Pavages.Example112x112.hCompleted
#print axioms Theorie.Pavages.Example112x112.vCompleted
#print axioms Theorie.Pavages.Example112x112.completedIntOrthogonal
#print axioms Theorie.Pavages.Example112x112.completedOrthogonal
#print axioms Theorie.Pavages.Example112x112.completedDual
#print axioms Theorie.Pavages.Example112x112.commonCurrents
#print axioms Theorie.Pavages.Example112x112.activeEquiv
#print axioms Theorie.Pavages.Example112x112.reconstructed
#print axioms Theorie.Pavages.Example112x112.reconstructed_tile
#print axioms Theorie.Pavages.Example112x112.reconstructed_perfect
#print axioms Theorie.Pavages.Example112x112.reconstructed_primitive

end Theorie.Pavages.Example112x112
