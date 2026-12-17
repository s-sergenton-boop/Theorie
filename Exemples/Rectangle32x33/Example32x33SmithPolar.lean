import Exemples.Rectangle32x33.Example32x33SmithGroup
import Reseaux.GroupesCritiques.SmithCoordinates

/-! # The polar class in the certified Smith coordinates -/

open Theorie.Reseaux
open scoped Matrix

namespace Theorie.Pavages.Example32x33

theorem hSmithSource : (fun j : Fin 5 => groundedSource (5 : Fin 6) 0 (treeInteriorEquiv j)) =
    (![0, 0, 0, 0, 1] : Fin 5 → ℤ) := by
  funext j
  fin_cases j <;> rfl

theorem hPolarSmithCoordinate3 :
    hCriticalGroupSmithEquiv (hNetwork.polarClass 5 0) (3 : Fin 5) =
      (0 : ZMod (hSmithFactors (3 : Fin 5))) := by
  unfold hCriticalGroupSmithEquiv
  rw [Network.criticalGroupEquivSmith_polarClass]
  change ((hSmithCertificate.left *ᵥ (fun j => groundedSource 5 0 (treeInteriorEquiv j))) (3 : Fin 5) :
    ZMod (hSmithFactors (3 : Fin 5))) = _
  calc
    _ = ((hSmithCertificate.left *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℤ)) (3 : Fin 5) :
        ZMod (hSmithFactors (3 : Fin 5))) := by rw [hSmithSource]
    _ = _ := by decide

theorem hPolarSmithCoordinate4 :
    hCriticalGroupSmithEquiv (hNetwork.polarClass 5 0) (4 : Fin 5) =
      (5 : ZMod (hSmithFactors (4 : Fin 5))) := by
  unfold hCriticalGroupSmithEquiv
  rw [Network.criticalGroupEquivSmith_polarClass]
  change ((hSmithCertificate.left *ᵥ (fun j => groundedSource 5 0 (treeInteriorEquiv j))) (4 : Fin 5) :
    ZMod (hSmithFactors (4 : Fin 5))) = _
  calc
    _ = ((hSmithCertificate.left *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℤ)) (4 : Fin 5) :
        ZMod (hSmithFactors (4 : Fin 5))) := by rw [hSmithSource]
    _ = _ := by decide

theorem vSmithSource : (fun j : Fin 5 => groundedSource (5 : Fin 6) 0 (treeInteriorEquiv j)) =
    (![0, 0, 0, 0, 1] : Fin 5 → ℤ) := by
  funext j
  fin_cases j <;> rfl

theorem vPolarSmithCoordinate4 :
    vCriticalGroupSmithEquiv (vNetwork.polarClass 5 0) (4 : Fin 5) =
      (34 : ZMod (vSmithFactors (4 : Fin 5))) := by
  unfold vCriticalGroupSmithEquiv
  rw [Network.criticalGroupEquivSmith_polarClass]
  change ((vSmithCertificate.left *ᵥ (fun j => groundedSource 5 0 (treeInteriorEquiv j))) (4 : Fin 5) :
    ZMod (vSmithFactors (4 : Fin 5))) = _
  calc
    _ = ((vSmithCertificate.left *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℤ)) (4 : Fin 5) :
        ZMod (vSmithFactors (4 : Fin 5))) := by rw [vSmithSource]
    _ = _ := by decide

#print axioms Theorie.Pavages.Example32x33.hSmithSource
#print axioms Theorie.Pavages.Example32x33.hPolarSmithCoordinate3
#print axioms Theorie.Pavages.Example32x33.hPolarSmithCoordinate4
#print axioms Theorie.Pavages.Example32x33.vSmithSource
#print axioms Theorie.Pavages.Example32x33.vPolarSmithCoordinate4

end Theorie.Pavages.Example32x33
