import Exemples.Rectangle130x79.WideExample2SmithGroup
import Reseaux.GroupesCritiques.SmithCoordinates

/-! # The polar class in the certified Smith coordinates -/

open Theorie.Reseaux
open scoped Matrix

namespace Theorie.Pavages.WideExample2

theorem hSmithSource : (fun j : Fin 5 => groundedSource (5 : Fin 6) 0 (hTreeInteriorEquiv j)) =
    (![0, 0, 0, 0, 1] : Fin 5 → ℤ) := by
  funext j
  fin_cases j <;> rfl

theorem hPolarSmithCoordinate4 :
    hCriticalGroupSmithEquiv (hNetwork.polarClass 5 0) (4 : Fin 5) =
      (23 : ZMod (hSmithFactors (4 : Fin 5))) := by
  unfold hCriticalGroupSmithEquiv
  rw [Network.criticalGroupEquivSmith_polarClass]
  change ((hSmithCertificate.left *ᵥ (fun j => groundedSource 5 0 (hTreeInteriorEquiv j))) (4 : Fin 5) :
    ZMod (hSmithFactors (4 : Fin 5))) = _
  calc
    _ = ((hSmithCertificate.left *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℤ)) (4 : Fin 5) :
        ZMod (hSmithFactors (4 : Fin 5))) := by rw [hSmithSource]
    _ = _ := by decide

theorem vSmithSource : (fun j : Fin 6 => groundedSource (6 : Fin 7) 0 (vTreeInteriorEquiv j)) =
    (![0, 0, 0, 0, 0, 1] : Fin 6 → ℤ) := by
  funext j
  fin_cases j <;> rfl

theorem vPolarSmithCoordinate5 :
    vCriticalGroupSmithEquiv (vNetwork.polarClass 6 0) (5 : Fin 6) =
      (38 : ZMod (vSmithFactors (5 : Fin 6))) := by
  unfold vCriticalGroupSmithEquiv
  rw [Network.criticalGroupEquivSmith_polarClass]
  change ((vSmithCertificate.left *ᵥ (fun j => groundedSource 6 0 (vTreeInteriorEquiv j))) (5 : Fin 6) :
    ZMod (vSmithFactors (5 : Fin 6))) = _
  calc
    _ = ((vSmithCertificate.left *ᵥ (![0, 0, 0, 0, 0, 1] : Fin 6 → ℤ)) (5 : Fin 6) :
        ZMod (vSmithFactors (5 : Fin 6))) := by rw [vSmithSource]
    _ = _ := by decide

#print axioms Theorie.Pavages.WideExample2.hSmithSource
#print axioms Theorie.Pavages.WideExample2.hPolarSmithCoordinate4
#print axioms Theorie.Pavages.WideExample2.vSmithSource
#print axioms Theorie.Pavages.WideExample2.vPolarSmithCoordinate5

end Theorie.Pavages.WideExample2
