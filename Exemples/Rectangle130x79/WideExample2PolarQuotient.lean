import Exemples.Rectangle130x79.WideExample2SmithPolar
import Exemples.Rectangle130x79.WideExample2CriticalGroup
import Exemples.Rectangle130x79.WideExample2Reconstruction
import Reseaux.GroupesCritiques.CommonPolarQuotient
import Certification.PolarQuotientCyclic

/-! # Certified common polar quotient of the two presentations -/

open Theorie.Reseaux

namespace Theorie.Pavages.WideExample2

noncomputable def polarQuotientEquiv :
    hNetwork.PolarQuotient 5 0 ≃ₗ[ℤ] vNetwork.PolarQuotient 6 0 :=
  hNetwork.commonPolarQuotientEquiv vNetwork 5 0 6 0 completedDual

theorem completedCriticalEquiv_polarClass :
    completedDual.criticalGroupEquiv 0 0 (hCompleted.polarClass 5 0) =
      -vCompleted.polarClass 6 0 :=
  hNetwork.completedCriticalEquiv_polarClass vNetwork 5 0 6 0 completedDual

noncomputable def hPolarQuotientZMod :
    hNetwork.PolarQuotient 5 0 ≃ₗ[ℤ] ZMod 1 := by
  let f := (smithCoordinateReduction hSmithFactors (4 : Fin 5) 1
    (by decide)).comp hCriticalGroupSmithEquiv.toLinearMap
  have hf : Function.Surjective f :=
    (smithCoordinateReduction_surjective hSmithFactors (4 : Fin 5) 1
      (by decide)).comp hCriticalGroupSmithEquiv.surjective
  have hp : f (hNetwork.polarClass 5 0) = 0 := by
    change ZMod.castHom (show 1 ∣ hSmithFactors (4 : Fin 5) from by decide)
      (ZMod 1) (hCriticalGroupSmithEquiv (hNetwork.polarClass 5 0) (4 : Fin 5)) = 0
    exact (congrArg (ZMod.castHom (show 1 ∣ hSmithFactors (4 : Fin 5) from by decide)
      (ZMod 1)) hPolarSmithCoordinate4).trans (by decide)
  exact markedQuotientEquivZMod (hNetwork.polarClass 5 0) 1 f hf hp
    ((hNetwork.polarQuotient_card 5 0).trans hPolarIndex)

noncomputable def vPolarQuotientZMod :
    vNetwork.PolarQuotient 6 0 ≃ₗ[ℤ] ZMod 1 :=
  polarQuotientEquiv.symm.trans hPolarQuotientZMod

#print axioms Theorie.Pavages.WideExample2.polarQuotientEquiv
#print axioms Theorie.Pavages.WideExample2.completedCriticalEquiv_polarClass
#print axioms Theorie.Pavages.WideExample2.hPolarQuotientZMod
#print axioms Theorie.Pavages.WideExample2.vPolarQuotientZMod

end Theorie.Pavages.WideExample2
