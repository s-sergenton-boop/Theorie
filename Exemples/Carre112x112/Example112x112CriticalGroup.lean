import Exemples.Carre112x112.Example112x112Determinants
import Interfaces.PrimitiveCriticalGroup
import Pavages.Symmetry
import Reseaux.GroupesCritiques.PolarGenerators

/-! # Exact polar orders, group cardinalities and indices -/

open Theorie.Reseaux

namespace Theorie.Pavages.Example112x112

theorem hPolarClass_order : addOrderOf (hNetwork.polarClass 10 0) = 112 := by
  refine example112x112.primitive_polarClass_order_of_network (w := 112) example112x112_isPrimitive
    (by norm_num) hNetwork 10 0 hReachesBottom
    (fun v => (hVoltage v : ℝ)) ?_ ?_ ?_ ?_
  · norm_num [hVoltage, hHeight_bottom]
  · intro v ht hb
    norm_num [hDivergence, hInteriorFlux v ht hb]
  · intro i
    exact hCurrent i
  · have hf : hFlux 10 = 112 := rfl
    norm_num [hDivergence, hf]

theorem hCriticalGroup_card : Nat.card (hNetwork.CriticalGroup 0) = 37632 :=
  (hNetwork.criticalGroup_card 0 hReachesBottom).trans hTreeCount

theorem hPolarIndex : hNetwork.polarIndex 10 0 = 336 :=
  hNetwork.polarIndex_eq_of_order_and_card 10 0 (by decide)
    hPolarClass_order (by norm_num [hCriticalGroup_card])

theorem hPolarClass_not_generates :
    AddSubgroup.zmultiples (hNetwork.polarClass 10 0) ≠ ⊤ := by
  intro hgen
  have he := (hNetwork.polarIndex_eq_one_iff 10 0).mpr hgen
  exact (by decide : 336 ≠ (1 : ℕ)) (hPolarIndex.symm.trans he)

theorem vPolarClass_order : addOrderOf (vNetwork.polarClass 12 0) = 112 := by
  refine example112x112.transpose.primitive_polarClass_order_of_network (w := 112) (example112x112.transpose_isPrimitive_iff.mpr example112x112_isPrimitive)
    (by norm_num) vNetwork 12 0 vReachesBottom
    (fun v => (vVoltage v : ℝ)) ?_ ?_ ?_ ?_
  · norm_num [vVoltage, vHeight_bottom]
  · intro v ht hb
    norm_num [vDivergence, vInteriorFlux v ht hb]
  · intro i
    exact vCurrent i
  · have hf : vFlux 12 = 112 := rfl
    norm_num [vDivergence, hf]

theorem vCriticalGroup_card : Nat.card (vNetwork.CriticalGroup 0) = 37632 :=
  (vNetwork.criticalGroup_card 0 vReachesBottom).trans vTreeCount

theorem vPolarIndex : vNetwork.polarIndex 12 0 = 336 :=
  vNetwork.polarIndex_eq_of_order_and_card 12 0 (by decide)
    vPolarClass_order (by norm_num [vCriticalGroup_card])

theorem vPolarClass_not_generates :
    AddSubgroup.zmultiples (vNetwork.polarClass 12 0) ≠ ⊤ := by
  intro hgen
  have he := (vNetwork.polarIndex_eq_one_iff 12 0).mpr hgen
  exact (by decide : 336 ≠ (1 : ℕ)) (vPolarIndex.symm.trans he)

#print axioms Theorie.Pavages.Example112x112.hPolarClass_order
#print axioms Theorie.Pavages.Example112x112.hCriticalGroup_card
#print axioms Theorie.Pavages.Example112x112.hPolarIndex
#print axioms Theorie.Pavages.Example112x112.hPolarClass_not_generates
#print axioms Theorie.Pavages.Example112x112.vPolarClass_order
#print axioms Theorie.Pavages.Example112x112.vCriticalGroup_card
#print axioms Theorie.Pavages.Example112x112.vPolarIndex
#print axioms Theorie.Pavages.Example112x112.vPolarClass_not_generates

end Theorie.Pavages.Example112x112
