import Exemples.Rectangle130x79.WideExample2Determinants
import Interfaces.PrimitiveCriticalGroup
import Pavages.Symmetry
import Reseaux.GroupesCritiques.PolarGenerators

/-! # Exact polar orders, group cardinalities and indices -/

open Theorie.Reseaux

namespace Theorie.Pavages.WideExample2

theorem hPolarClass_order : addOrderOf (hNetwork.polarClass 5 0) = 130 := by
  refine wideExample2.primitive_polarClass_order_of_network (w := 130) wideExample2_isPrimitive
    (by norm_num) hNetwork 5 0 hReachesBottom
    (fun v => (hVoltage v : ℝ)) ?_ ?_ ?_ ?_
  · norm_num [hVoltage, hHeight_bottom]
  · intro v ht hb
    norm_num [hDivergence, hInteriorFlux v ht hb]
  · intro i
    exact hCurrent i
  · have hf : hFlux 5 = 130 := rfl
    norm_num [hDivergence, hf]

theorem hCriticalGroup_card : Nat.card (hNetwork.CriticalGroup 0) = 130 :=
  (hNetwork.criticalGroup_card 0 hReachesBottom).trans hTreeCount

theorem hPolarIndex : hNetwork.polarIndex 5 0 = 1 :=
  hNetwork.polarIndex_eq_of_order_and_card 5 0 (by decide)
    hPolarClass_order (by norm_num [hCriticalGroup_card])

theorem hPolarClass_generates :
    AddSubgroup.zmultiples (hNetwork.polarClass 5 0) = ⊤ :=
  (hNetwork.polarIndex_eq_one_iff 5 0).mp hPolarIndex

theorem vPolarClass_order : addOrderOf (vNetwork.polarClass 6 0) = 79 := by
  refine wideExample2.transpose.primitive_polarClass_order_of_network (w := 79) (wideExample2.transpose_isPrimitive_iff.mpr wideExample2_isPrimitive)
    (by norm_num) vNetwork 6 0 vReachesBottom
    (fun v => (vVoltage v : ℝ)) ?_ ?_ ?_ ?_
  · norm_num [vVoltage, vHeight_bottom]
  · intro v ht hb
    norm_num [vDivergence, vInteriorFlux v ht hb]
  · intro i
    exact vCurrent i
  · have hf : vFlux 6 = 79 := rfl
    norm_num [vDivergence, hf]

theorem vCriticalGroup_card : Nat.card (vNetwork.CriticalGroup 0) = 79 :=
  (vNetwork.criticalGroup_card 0 vReachesBottom).trans vTreeCount

theorem vPolarIndex : vNetwork.polarIndex 6 0 = 1 :=
  vNetwork.polarIndex_eq_of_order_and_card 6 0 (by decide)
    vPolarClass_order (by norm_num [vCriticalGroup_card])

theorem vPolarClass_generates :
    AddSubgroup.zmultiples (vNetwork.polarClass 6 0) = ⊤ :=
  (vNetwork.polarIndex_eq_one_iff 6 0).mp vPolarIndex

#print axioms Theorie.Pavages.WideExample2.hPolarClass_order
#print axioms Theorie.Pavages.WideExample2.hCriticalGroup_card
#print axioms Theorie.Pavages.WideExample2.hPolarIndex
#print axioms Theorie.Pavages.WideExample2.hPolarClass_generates
#print axioms Theorie.Pavages.WideExample2.vPolarClass_order
#print axioms Theorie.Pavages.WideExample2.vCriticalGroup_card
#print axioms Theorie.Pavages.WideExample2.vPolarIndex
#print axioms Theorie.Pavages.WideExample2.vPolarClass_generates

end Theorie.Pavages.WideExample2
