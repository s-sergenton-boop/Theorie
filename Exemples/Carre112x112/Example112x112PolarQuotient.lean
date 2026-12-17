import Exemples.Carre112x112.Example112x112SmithPolar
import Exemples.Carre112x112.Example112x112CriticalGroup
import Exemples.Carre112x112.Example112x112Reconstruction
import Reseaux.GroupesCritiques.CommonPolarQuotient
import Certification.PolarQuotientCyclic

/-! # Certified common polar quotient of the two presentations -/

open Theorie.Reseaux

namespace Theorie.Pavages.Example112x112

noncomputable def polarQuotientEquiv :
    hNetwork.PolarQuotient 10 0 ≃ₗ[ℤ] vNetwork.PolarQuotient 12 0 :=
  hNetwork.commonPolarQuotientEquiv vNetwork 10 0 12 0 completedDual

theorem completedCriticalEquiv_polarClass :
    completedDual.criticalGroupEquiv 0 0 (hCompleted.polarClass 10 0) =
      -vCompleted.polarClass 12 0 :=
  hNetwork.completedCriticalEquiv_polarClass vNetwork 10 0 12 0 completedDual

noncomputable def hPolarQuotientZMod :
    hNetwork.PolarQuotient 10 0 ≃ₗ[ℤ] ZMod 336 := by
  let f := (smithCoordinateReduction hSmithFactors (9 : Fin 10) 336
    (by decide)).comp hCriticalGroupSmithEquiv.toLinearMap
  have hf : Function.Surjective f :=
    (smithCoordinateReduction_surjective hSmithFactors (9 : Fin 10) 336
      (by decide)).comp hCriticalGroupSmithEquiv.surjective
  have hp : f (hNetwork.polarClass 10 0) = 0 := by
    change ZMod.castHom (show 336 ∣ hSmithFactors (9 : Fin 10) from by decide)
      (ZMod 336) (hCriticalGroupSmithEquiv (hNetwork.polarClass 10 0) (9 : Fin 10)) = 0
    exact (congrArg (ZMod.castHom (show 336 ∣ hSmithFactors (9 : Fin 10) from by decide)
      (ZMod 336)) hPolarSmithCoordinate9).trans (by decide)
  exact markedQuotientEquivZMod (hNetwork.polarClass 10 0) 336 f hf hp
    ((hNetwork.polarQuotient_card 10 0).trans hPolarIndex)

noncomputable def vPolarQuotientZMod :
    vNetwork.PolarQuotient 12 0 ≃ₗ[ℤ] ZMod 336 :=
  polarQuotientEquiv.symm.trans hPolarQuotientZMod

#print axioms Theorie.Pavages.Example112x112.polarQuotientEquiv
#print axioms Theorie.Pavages.Example112x112.completedCriticalEquiv_polarClass
#print axioms Theorie.Pavages.Example112x112.hPolarQuotientZMod
#print axioms Theorie.Pavages.Example112x112.vPolarQuotientZMod

end Theorie.Pavages.Example112x112
