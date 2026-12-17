import Exemples.Carre112x112.Example112x112SmithGroup
import Reseaux.GroupesCritiques.SmithCoordinates

/-! # The polar class in the certified Smith coordinates -/

open Theorie.Reseaux
open scoped Matrix

namespace Theorie.Pavages.Example112x112

theorem hSmithSource : (fun j : Fin 10 => groundedSource (10 : Fin 11) 0 (hTreeInteriorEquiv j)) =
    (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 10 → ℤ) := by
  funext j
  fin_cases j <;> rfl

theorem hPolarSmithCoordinate9 :
    hCriticalGroupSmithEquiv (hNetwork.polarClass 10 0) (9 : Fin 10) =
      (33936 : ZMod (hSmithFactors (9 : Fin 10))) := by
  unfold hCriticalGroupSmithEquiv
  rw [Network.criticalGroupEquivSmith_polarClass]
  change ((hSmithCertificate.left *ᵥ (fun j => groundedSource 10 0 (hTreeInteriorEquiv j))) (9 : Fin 10) :
    ZMod (hSmithFactors (9 : Fin 10))) = _
  calc
    _ = ((hSmithCertificate.left *ᵥ (![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 10 → ℤ)) (9 : Fin 10) :
        ZMod (hSmithFactors (9 : Fin 10))) := by rw [hSmithSource]
    _ = _ := by decide

theorem vSmithSource : (fun j : Fin 12 => groundedSource (12 : Fin 13) 0 (vTreeInteriorEquiv j)) =
    (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 12 → ℤ) := by
  funext j
  fin_cases j <;> rfl

theorem vPolarSmithCoordinate10 :
    vCriticalGroupSmithEquiv (vNetwork.polarClass 12 0) (10 : Fin 12) =
      (1 : ZMod (vSmithFactors (10 : Fin 12))) := by
  unfold vCriticalGroupSmithEquiv
  rw [Network.criticalGroupEquivSmith_polarClass]
  change ((vSmithCertificate.left *ᵥ (fun j => groundedSource 12 0 (vTreeInteriorEquiv j))) (10 : Fin 12) :
    ZMod (vSmithFactors (10 : Fin 12))) = _
  calc
    _ = ((vSmithCertificate.left *ᵥ (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 12 → ℤ)) (10 : Fin 12) :
        ZMod (vSmithFactors (10 : Fin 12))) := by rw [vSmithSource]
    _ = _ := by decide

theorem vPolarSmithCoordinate11 :
    vCriticalGroupSmithEquiv (vNetwork.polarClass 12 0) (11 : Fin 12) =
      (4872 : ZMod (vSmithFactors (11 : Fin 12))) := by
  unfold vCriticalGroupSmithEquiv
  rw [Network.criticalGroupEquivSmith_polarClass]
  change ((vSmithCertificate.left *ᵥ (fun j => groundedSource 12 0 (vTreeInteriorEquiv j))) (11 : Fin 12) :
    ZMod (vSmithFactors (11 : Fin 12))) = _
  calc
    _ = ((vSmithCertificate.left *ᵥ (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 12 → ℤ)) (11 : Fin 12) :
        ZMod (vSmithFactors (11 : Fin 12))) := by rw [vSmithSource]
    _ = _ := by decide

#print axioms Theorie.Pavages.Example112x112.hSmithSource
#print axioms Theorie.Pavages.Example112x112.hPolarSmithCoordinate9
#print axioms Theorie.Pavages.Example112x112.vSmithSource
#print axioms Theorie.Pavages.Example112x112.vPolarSmithCoordinate10
#print axioms Theorie.Pavages.Example112x112.vPolarSmithCoordinate11

end Theorie.Pavages.Example112x112
