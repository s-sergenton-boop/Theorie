import Exemples.Rectangle32x33.Example32x33SmithPolar
import Exemples.Rectangle32x33.Example32x33CriticalGroup
import Exemples.Rectangle32x33.Example32x33Reconstruction
import Reseaux.GroupesCritiques.CommonPolarQuotient
import Certification.PolarQuotientCyclic

/-! # Certified common polar quotient of the two presentations -/

open Theorie.Reseaux

namespace Theorie.Pavages.Example32x33

noncomputable def polarQuotientEquiv :
    hNetwork.PolarQuotient 5 0 ≃ₗ[ℤ] vNetwork.PolarQuotient 5 0 :=
  hNetwork.commonPolarQuotientEquiv vNetwork 5 0 5 0 completedDual

theorem completedCriticalEquiv_polarClass :
    completedDual.criticalGroupEquiv 0 0 (hCompleted.polarClass 5 0) =
      -vCompleted.polarClass 5 0 :=
  hNetwork.completedCriticalEquiv_polarClass vNetwork 5 0 5 0 completedDual

noncomputable def hPolarQuotientZMod :
    hNetwork.PolarQuotient 5 0 ≃ₗ[ℤ] ZMod 2 := by
  let f := (smithCoordinateReduction hSmithFactors (3 : Fin 5) 2
    (by decide)).comp hCriticalGroupSmithEquiv.toLinearMap
  have hf : Function.Surjective f :=
    (smithCoordinateReduction_surjective hSmithFactors (3 : Fin 5) 2
      (by decide)).comp hCriticalGroupSmithEquiv.surjective
  have hp : f (hNetwork.polarClass 5 0) = 0 := by
    change ZMod.castHom (show 2 ∣ hSmithFactors (3 : Fin 5) from by decide)
      (ZMod 2) (hCriticalGroupSmithEquiv (hNetwork.polarClass 5 0) (3 : Fin 5)) = 0
    exact (congrArg (ZMod.castHom (show 2 ∣ hSmithFactors (3 : Fin 5) from by decide)
      (ZMod 2)) hPolarSmithCoordinate3).trans (by decide)
  exact markedQuotientEquivZMod (hNetwork.polarClass 5 0) 2 f hf hp
    ((hNetwork.polarQuotient_card 5 0).trans hPolarIndex)

noncomputable def vPolarQuotientZMod :
    vNetwork.PolarQuotient 5 0 ≃ₗ[ℤ] ZMod 2 :=
  polarQuotientEquiv.symm.trans hPolarQuotientZMod

#print axioms Theorie.Pavages.Example32x33.polarQuotientEquiv
#print axioms Theorie.Pavages.Example32x33.completedCriticalEquiv_polarClass
#print axioms Theorie.Pavages.Example32x33.hPolarQuotientZMod
#print axioms Theorie.Pavages.Example32x33.vPolarQuotientZMod

end Theorie.Pavages.Example32x33
