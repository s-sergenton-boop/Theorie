import Exemples.Rectangle130x79.WideExample2Electrical
import Interfaces.PolarRoundTrip
import Reseaux.PolarConnectivity

open Theorie.Reseaux
open scoped Matrix

namespace Theorie.Pavages.WideExample2

def hCompleted : Network (Fin 6) (Option (Fin 10)) := hNetwork.addPolarEdge 5 0

def vCompleted : Network (Fin 7) (Option (Fin 10)) := vNetwork.addPolarEdge 0 6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem completedIntOrthogonal : ∀ (v : Fin 6) (w : Fin 7),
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
  · exact (vNetwork.addPolarEdge_connected_iff 0 6
      (vNetwork.reaches_reverse_path (vReachesBottom 6))).mpr vConnected

theorem commonCurrents : vNetwork.current (fun v => (vVoltage v : ℝ)) =
    hNetwork.current (fun v => (hVoltage v : ℝ)) := by
  funext i
  rw [vCurrent, hCurrent]

noncomputable def activeEquiv : Fin 10 ≃
    {i : Fin 10 // hNetwork.current (fun v => (hVoltage v : ℝ)) i ≠ 0} :=
  allActiveEquiv hNetwork _ (fun i => (hCurrent_pos i).ne')

noncomputable def reconstructed : Tiling ((130 : ℕ) : ℝ) ((79 : ℕ) : ℝ) 10 :=
  reconstructedTiling hNetwork vNetwork 5 0 6 0 completedOrthogonal
    (fun v => (hVoltage v : ℝ)) (fun v => (vVoltage v : ℝ)) commonCurrents
    ((130 : ℕ) : ℝ) ((79 : ℕ) : ℝ) (by norm_num) (by norm_num)
    (by norm_num [hVoltage, hHeight_top]) (by norm_num [hVoltage, hHeight_bottom])
    (by norm_num [vVoltage, vHeight_top]) (by norm_num [vVoltage, vHeight_bottom]) activeEquiv

theorem reconstructed_tile (i : Fin 10) : reconstructed.tile i = wideExample2.tile i := by
  apply square_eq_of_coordinates
  · change min (vVoltage (vNetwork.tail i) : ℝ) (vVoltage (vNetwork.head i) : ℝ) =
      ((wideExample2Data i).x : ℝ)
    simp only [vVoltage, Int.cast_natCast]
    have ht : (vHeight (vNetwork.tail i) : ℝ) =
        ((wideExample2Data i).x : ℝ) + ((wideExample2Data i).side : ℝ) := by exact_mod_cast vTail_data i
    have hh : (vHeight (vNetwork.head i) : ℝ) = ((wideExample2Data i).x : ℝ) := by exact_mod_cast vHead_data i
    rw [ht, hh]
    exact min_eq_right (le_add_of_nonneg_right (by positivity))
  · change min (hVoltage (hNetwork.tail i) : ℝ) (hVoltage (hNetwork.head i) : ℝ) =
      ((wideExample2Data i).y : ℝ)
    simp only [hVoltage, Int.cast_natCast]
    have ht : (hHeight (hNetwork.tail i) : ℝ) =
        ((wideExample2Data i).y : ℝ) + ((wideExample2Data i).side : ℝ) := by exact_mod_cast hTail_data i
    have hh : (hHeight (hNetwork.head i) : ℝ) = ((wideExample2Data i).y : ℝ) := by exact_mod_cast hHead_data i
    rw [ht, hh]
    exact min_eq_right (le_add_of_nonneg_right (by positivity))
  · change |hNetwork.current (fun v => (hVoltage v : ℝ)) i| = ((wideExample2Data i).side : ℝ)
    rw [abs_of_pos (hCurrent_pos i), hCurrent]

theorem reconstructed_perfect : reconstructed.IsPerfect := by
  intro i j h
  change (reconstructed.tile i).side = (reconstructed.tile j).side at h
  rw [reconstructed_tile, reconstructed_tile] at h
  exact wideExample2_isPerfect h

theorem reconstructed_primitive : reconstructed.IsPrimitive := by
  obtain ⟨s, hs, hg⟩ := wideExample2_isPrimitive
  exact ⟨s, fun i => (congrArg Square.side (reconstructed_tile i)).trans (hs i), hg⟩

theorem reconstructed_simple : reconstructed.IsSimple :=
  (reconstructed.isSimple_iff_natCornerTest wideExample2Data data_side_pos
    (fun i => (reconstructed_tile i).trans rfl)).mpr wideExample2_cornerTest

#print axioms Theorie.Pavages.WideExample2.hCompleted
#print axioms Theorie.Pavages.WideExample2.vCompleted
#print axioms Theorie.Pavages.WideExample2.completedIntOrthogonal
#print axioms Theorie.Pavages.WideExample2.completedOrthogonal
#print axioms Theorie.Pavages.WideExample2.completedDual
#print axioms Theorie.Pavages.WideExample2.commonCurrents
#print axioms Theorie.Pavages.WideExample2.activeEquiv
#print axioms Theorie.Pavages.WideExample2.reconstructed
#print axioms Theorie.Pavages.WideExample2.reconstructed_tile
#print axioms Theorie.Pavages.WideExample2.reconstructed_perfect
#print axioms Theorie.Pavages.WideExample2.reconstructed_primitive
#print axioms Theorie.Pavages.WideExample2.reconstructed_simple

end Theorie.Pavages.WideExample2
