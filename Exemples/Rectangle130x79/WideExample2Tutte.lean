import Exemples.Rectangle130x79.WideExample2Reconstruction
import Exemples.Rectangle130x79.WideExample2Determinants
import Reseaux.PolarTutte
import Graphes.TutteDuality

/-! # Exact Tutte specializations of the certified polar completions -/

open Theorie.Reseaux

namespace Theorie.Pavages.WideExample2

variable {R : Type*} [CommRing R]

theorem vReachesTopForTutte (w : Fin 7) : vNetwork.Reaches w 6 :=
  (vReachesBottom w).trans (vNetwork.reaches_reverse_path (vReachesBottom 6))

theorem hDeleteTutte_one_one :
    (hCompleted.deleteEdge none).tutteValue Finset.univ (1 : R) 1 = 130 := by
  calc
    _ = ((hNetwork.spanningTrees 0).card : R) :=
      hNetwork.polarDelete_tutte_one_one 5 0 hReachesBottom
    _ = _ := by norm_num [hTreeCount]

theorem hContractTutte_one_one :
    (hCompleted.contractEdge none).tutteValue Finset.univ (1 : R) 1 = 79 := by
  calc
    _ = ((hNetwork.rootedSpanningForests {5,0}).card : R) :=
      hNetwork.polarContract_tutte_one_one 5 0 (by decide) hReachesBottom
    _ = _ := by norm_num [hForestCount]

theorem hCompletedTutte_one_one :
    hCompleted.tutteValue Finset.univ (1 : R) 1 = 209 := by
  norm_num [hCompleted,hNetwork.polarCompletion_tutte_one_one (R := R) 5 0 (by decide) hReachesBottom,hTreeCount,hForestCount]

theorem hTutte_two_two :
    hNetwork.tutteValue Finset.univ (2 : ℤ) 2 = 1024 := by
  rw [hNetwork.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem hCompletedTutte_two_two :
    hCompleted.tutteValue Finset.univ (2 : ℤ) 2 = 2048 := by
  rw [hCompleted.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem hPolarTutte_ratio :
    (hCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (hCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 = (130 : ℝ) / 79 := by
  rw [hDeleteTutte_one_one,hContractTutte_one_one]

theorem vDeleteTutte_one_one :
    (vCompleted.deleteEdge none).tutteValue Finset.univ (1 : R) 1 = 79 := by
  calc
    _ = ((vNetwork.spanningTrees 6).card : R) :=
      vNetwork.polarDelete_tutte_one_one 0 6 vReachesTopForTutte
    _ = _ := by norm_num [vNetwork.spanningTrees_eq 6 0,vTreeCount]

theorem vContractTutte_one_one :
    (vCompleted.contractEdge none).tutteValue Finset.univ (1 : R) 1 = 130 := by
  calc
    _ = ((vNetwork.rootedSpanningForests {0,6}).card : R) :=
      vNetwork.polarContract_tutte_one_one 0 6 (by decide) vReachesTopForTutte
    _ = _ := by norm_num [show ({0,6} : Finset (Fin 7)) = {6,0} from by decide,vForestCount]

theorem vCompletedTutte_one_one :
    vCompleted.tutteValue Finset.univ (1 : R) 1 = 209 := by
  norm_num [vCompleted,vNetwork.polarCompletion_tutte_one_one (R := R) 0 6 (by decide) vReachesTopForTutte,vNetwork.spanningTrees_eq 6 0,show ({0,6} : Finset (Fin 7)) = {6,0} from by decide,vTreeCount,vForestCount]

theorem vTutte_two_two :
    vNetwork.tutteValue Finset.univ (2 : ℤ) 2 = 1024 := by
  rw [vNetwork.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem vCompletedTutte_two_two :
    vCompleted.tutteValue Finset.univ (2 : ℤ) 2 = 2048 := by
  rw [vCompleted.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem vPolarTutte_ratio :
    (vCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (vCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 = (79 : ℝ) / 130 := by
  rw [vDeleteTutte_one_one,vContractTutte_one_one]

theorem completedTutte_swap (x y : R) :
    vCompleted.tutteValue Finset.univ x y = hCompleted.tutteValue Finset.univ y x :=
  completedDual.tutteValue_swap x y

theorem completedTuttePolynomial_swap :
    vCompleted.tuttePolynomial Finset.univ =
      hCompleted.tutteValue Finset.univ (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ)
        (MvPolynomial.X (0 : Fin 2)) :=
  completedDual.tuttePolynomial_eq_swapped

theorem hConductance_polarTutte :
    hNetwork.effectiveConductance 5 0 (by decide) hAccess =
      (hCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (hCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 := by
  calc
    _ = (130 : ℝ) / 79 := by norm_num [hConductance_from_counts]
    _ = _ := hPolarTutte_ratio.symm

theorem vConductance_polarTutte :
    vNetwork.effectiveConductance 6 0 (by decide) vAccess =
      (vCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (vCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 := by
  calc
    _ = (79 : ℝ) / 130 := by norm_num [vConductance_from_counts]
    _ = _ := vPolarTutte_ratio.symm

#print axioms Theorie.Pavages.WideExample2.vReachesTopForTutte
#print axioms Theorie.Pavages.WideExample2.hDeleteTutte_one_one
#print axioms Theorie.Pavages.WideExample2.hContractTutte_one_one
#print axioms Theorie.Pavages.WideExample2.hCompletedTutte_one_one
#print axioms Theorie.Pavages.WideExample2.hTutte_two_two
#print axioms Theorie.Pavages.WideExample2.hCompletedTutte_two_two
#print axioms Theorie.Pavages.WideExample2.hPolarTutte_ratio
#print axioms Theorie.Pavages.WideExample2.vDeleteTutte_one_one
#print axioms Theorie.Pavages.WideExample2.vContractTutte_one_one
#print axioms Theorie.Pavages.WideExample2.vCompletedTutte_one_one
#print axioms Theorie.Pavages.WideExample2.vTutte_two_two
#print axioms Theorie.Pavages.WideExample2.vCompletedTutte_two_two
#print axioms Theorie.Pavages.WideExample2.vPolarTutte_ratio
#print axioms Theorie.Pavages.WideExample2.completedTutte_swap
#print axioms Theorie.Pavages.WideExample2.completedTuttePolynomial_swap
#print axioms Theorie.Pavages.WideExample2.hConductance_polarTutte
#print axioms Theorie.Pavages.WideExample2.vConductance_polarTutte

end Theorie.Pavages.WideExample2
