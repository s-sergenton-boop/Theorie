import Exemples.Carre112x112.Example112x112Reconstruction
import Exemples.Carre112x112.Example112x112Determinants
import Reseaux.PolarTutte
import Graphes.TutteDuality

/-! # Exact Tutte specializations of the certified polar completions -/

open Theorie.Reseaux

namespace Theorie.Pavages.Example112x112

variable {R : Type*} [CommRing R]

theorem vReachesTopForTutte (w : Fin 13) : vNetwork.Reaches w 12 :=
  (vReachesBottom w).trans (vNetwork.reaches_reverse_path (vReachesBottom 12))

theorem hDeleteTutte_one_one :
    (hCompleted.deleteEdge none).tutteValue Finset.univ (1 : R) 1 = 37632 := by
  calc
    _ = ((hNetwork.spanningTrees 0).card : R) :=
      hNetwork.polarDelete_tutte_one_one 10 0 hReachesBottom
    _ = _ := by norm_num [hTreeCount]

theorem hContractTutte_one_one :
    (hCompleted.contractEdge none).tutteValue Finset.univ (1 : R) 1 = 37632 := by
  calc
    _ = ((hNetwork.rootedSpanningForests {10,0}).card : R) :=
      hNetwork.polarContract_tutte_one_one 10 0 (by decide) hReachesBottom
    _ = _ := by norm_num [hForestCount]

theorem hCompletedTutte_one_one :
    hCompleted.tutteValue Finset.univ (1 : R) 1 = 75264 := by
  norm_num [hCompleted,hNetwork.polarCompletion_tutte_one_one (R := R) 10 0 (by decide) hReachesBottom,hTreeCount,hForestCount]

theorem hTutte_two_two :
    hNetwork.tutteValue Finset.univ (2 : ℤ) 2 = 2097152 := by
  rw [hNetwork.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem hCompletedTutte_two_two :
    hCompleted.tutteValue Finset.univ (2 : ℤ) 2 = 4194304 := by
  rw [hCompleted.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem hPolarTutte_ratio :
    (hCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (hCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 = (37632 : ℝ) / 37632 := by
  rw [hDeleteTutte_one_one,hContractTutte_one_one]

theorem vDeleteTutte_one_one :
    (vCompleted.deleteEdge none).tutteValue Finset.univ (1 : R) 1 = 37632 := by
  calc
    _ = ((vNetwork.spanningTrees 12).card : R) :=
      vNetwork.polarDelete_tutte_one_one 0 12 vReachesTopForTutte
    _ = _ := by norm_num [vNetwork.spanningTrees_eq 12 0,vTreeCount]

theorem vContractTutte_one_one :
    (vCompleted.contractEdge none).tutteValue Finset.univ (1 : R) 1 = 37632 := by
  calc
    _ = ((vNetwork.rootedSpanningForests {0,12}).card : R) :=
      vNetwork.polarContract_tutte_one_one 0 12 (by decide) vReachesTopForTutte
    _ = _ := by norm_num [show ({0,12} : Finset (Fin 13)) = {12,0} from by decide,vForestCount]

theorem vCompletedTutte_one_one :
    vCompleted.tutteValue Finset.univ (1 : R) 1 = 75264 := by
  norm_num [vCompleted,vNetwork.polarCompletion_tutte_one_one (R := R) 0 12 (by decide) vReachesTopForTutte,vNetwork.spanningTrees_eq 12 0,show ({0,12} : Finset (Fin 13)) = {12,0} from by decide,vTreeCount,vForestCount]

theorem vTutte_two_two :
    vNetwork.tutteValue Finset.univ (2 : ℤ) 2 = 2097152 := by
  rw [vNetwork.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem vCompletedTutte_two_two :
    vCompleted.tutteValue Finset.univ (2 : ℤ) 2 = 4194304 := by
  rw [vCompleted.tutteValue_two_two]
  norm_num [Finset.card_univ]

theorem vPolarTutte_ratio :
    (vCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (vCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 = (37632 : ℝ) / 37632 := by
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
    hNetwork.effectiveConductance 10 0 (by decide) hAccess =
      (hCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (hCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 := by
  calc
    _ = (37632 : ℝ) / 37632 := by norm_num [hConductance_from_counts]
    _ = _ := hPolarTutte_ratio.symm

theorem vConductance_polarTutte :
    vNetwork.effectiveConductance 12 0 (by decide) vAccess =
      (vCompleted.deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      (vCompleted.contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 := by
  calc
    _ = (37632 : ℝ) / 37632 := by norm_num [vConductance_from_counts]
    _ = _ := vPolarTutte_ratio.symm

#print axioms Theorie.Pavages.Example112x112.vReachesTopForTutte
#print axioms Theorie.Pavages.Example112x112.hDeleteTutte_one_one
#print axioms Theorie.Pavages.Example112x112.hContractTutte_one_one
#print axioms Theorie.Pavages.Example112x112.hCompletedTutte_one_one
#print axioms Theorie.Pavages.Example112x112.hTutte_two_two
#print axioms Theorie.Pavages.Example112x112.hCompletedTutte_two_two
#print axioms Theorie.Pavages.Example112x112.hPolarTutte_ratio
#print axioms Theorie.Pavages.Example112x112.vDeleteTutte_one_one
#print axioms Theorie.Pavages.Example112x112.vContractTutte_one_one
#print axioms Theorie.Pavages.Example112x112.vCompletedTutte_one_one
#print axioms Theorie.Pavages.Example112x112.vTutte_two_two
#print axioms Theorie.Pavages.Example112x112.vCompletedTutte_two_two
#print axioms Theorie.Pavages.Example112x112.vPolarTutte_ratio
#print axioms Theorie.Pavages.Example112x112.completedTutte_swap
#print axioms Theorie.Pavages.Example112x112.completedTuttePolynomial_swap
#print axioms Theorie.Pavages.Example112x112.hConductance_polarTutte
#print axioms Theorie.Pavages.Example112x112.vConductance_polarTutte

end Theorie.Pavages.Example112x112
