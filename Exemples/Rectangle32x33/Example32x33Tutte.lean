import Exemples.Rectangle32x33.Example32x33Reconstruction
import Exemples.Rectangle32x33.Example32x33Determinants
import Reseaux.PolarTutte
import Graphes.TutteDuality

/-! # Exact Tutte specializations of the certified polar completions -/

open Theorie.Reseaux

namespace Theorie.Pavages.Example32x33

variable {R : Type*} [CommRing R]

theorem vReachesTopForTutte (w : Fin 6) : vNetwork.Reaches w 5 :=
  (vReachesBottom w).trans (vNetwork.reaches_reverse_path (vReachesBottom 5))

theorem hDeleteTutte_one_one :
    (hCompleted.deleteEdge none).tutteValue Finset.univ (1 : R) 1 = 64 := by
  calc
    _ = ((hNetwork.spanningTrees 0).card : R) :=
      hNetwork.polarDelete_tutte_one_one 5 0 hReachesBottom
    _ = _ := by norm_num [hTreeCount]

theorem hContractTutte_one_one :
    (hCompleted.contractEdge none).tutteValue Finset.univ (1 : R) 1 = 66 := by
  calc
    _ = ((hNetwork.rootedSpanningForests {5,0}).card : R) :=
      hNetwork.polarContract_tutte_one_one 5 0 (by decide) hReachesBottom
    _ = _ := by norm_num [hForestCount]

theorem hCompletedTutte_one_one :
    hCompleted.tutteValue Finset.univ (1 : R) 1 = 130 := by
  norm_num [hCompleted,hNetwork.polarCompletion_tutte_one_one (R := R) 5 0 (by decide) hReachesBottom,hTreeCount,hForestCount]

theorem hTutte_two_two :
    hNetwork.tutteValue Finset.univ (2 : ℤ) 2 = 512 := by
  rw [hNetwork.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem hCompletedTutte_two_two :
    hCompleted.tutteValue Finset.univ (2 : ℤ) 2 = 1024 := by
  rw [hCompleted.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem hPolarTutte_ratio :
    (hCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (hCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 = (64 : ℝ) / 66 := by
  rw [hDeleteTutte_one_one,hContractTutte_one_one]

theorem vDeleteTutte_one_one :
    (vCompleted.deleteEdge none).tutteValue Finset.univ (1 : R) 1 = 66 := by
  calc
    _ = ((vNetwork.spanningTrees 5).card : R) :=
      vNetwork.polarDelete_tutte_one_one 0 5 vReachesTopForTutte
    _ = _ := by norm_num [vNetwork.spanningTrees_eq 5 0,vTreeCount]

theorem vContractTutte_one_one :
    (vCompleted.contractEdge none).tutteValue Finset.univ (1 : R) 1 = 64 := by
  calc
    _ = ((vNetwork.rootedSpanningForests {0,5}).card : R) :=
      vNetwork.polarContract_tutte_one_one 0 5 (by decide) vReachesTopForTutte
    _ = _ := by norm_num [show ({0,5} : Finset (Fin 6)) = {5,0} from by decide,vForestCount]

theorem vCompletedTutte_one_one :
    vCompleted.tutteValue Finset.univ (1 : R) 1 = 130 := by
  norm_num [vCompleted,vNetwork.polarCompletion_tutte_one_one (R := R) 0 5 (by decide) vReachesTopForTutte,vNetwork.spanningTrees_eq 5 0,show ({0,5} : Finset (Fin 6)) = {5,0} from by decide,vTreeCount,vForestCount]

theorem vTutte_two_two :
    vNetwork.tutteValue Finset.univ (2 : ℤ) 2 = 512 := by
  rw [vNetwork.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem vCompletedTutte_two_two :
    vCompleted.tutteValue Finset.univ (2 : ℤ) 2 = 1024 := by
  rw [vCompleted.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem vPolarTutte_ratio :
    (vCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (vCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 = (66 : ℝ) / 64 := by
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
    _ = (64 : ℝ) / 66 := by norm_num [hConductance_from_counts]
    _ = _ := hPolarTutte_ratio.symm

theorem vConductance_polarTutte :
    vNetwork.effectiveConductance 5 0 (by decide) vAccess =
      (vCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (vCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 := by
  calc
    _ = (66 : ℝ) / 64 := by norm_num [vConductance_from_counts]
    _ = _ := vPolarTutte_ratio.symm

#print axioms Theorie.Pavages.Example32x33.vReachesTopForTutte
#print axioms Theorie.Pavages.Example32x33.hDeleteTutte_one_one
#print axioms Theorie.Pavages.Example32x33.hContractTutte_one_one
#print axioms Theorie.Pavages.Example32x33.hCompletedTutte_one_one
#print axioms Theorie.Pavages.Example32x33.hTutte_two_two
#print axioms Theorie.Pavages.Example32x33.hCompletedTutte_two_two
#print axioms Theorie.Pavages.Example32x33.hPolarTutte_ratio
#print axioms Theorie.Pavages.Example32x33.vDeleteTutte_one_one
#print axioms Theorie.Pavages.Example32x33.vContractTutte_one_one
#print axioms Theorie.Pavages.Example32x33.vCompletedTutte_one_one
#print axioms Theorie.Pavages.Example32x33.vTutte_two_two
#print axioms Theorie.Pavages.Example32x33.vCompletedTutte_two_two
#print axioms Theorie.Pavages.Example32x33.vPolarTutte_ratio
#print axioms Theorie.Pavages.Example32x33.completedTutte_swap
#print axioms Theorie.Pavages.Example32x33.completedTuttePolynomial_swap
#print axioms Theorie.Pavages.Example32x33.hConductance_polarTutte
#print axioms Theorie.Pavages.Example32x33.vConductance_polarTutte

end Theorie.Pavages.Example32x33
