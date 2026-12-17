import Exemples.Rectangle32x33.Example32x33Determinants
import Interfaces.PrimitiveCriticalGroup
import Pavages.Symmetry
import Reseaux.GroupesCritiques.PolarGenerators

/-! # Exact polar orders, group cardinalities and indices -/

open Theorie.Reseaux

namespace Theorie.Pavages.Example32x33

theorem hPolarClass_order : addOrderOf (hNetwork.polarClass 5 0) = 32 := by
  refine example32x33.primitive_polarClass_order_of_network (w := 32) example32x33_isPrimitive
    (by norm_num) hNetwork 5 0 hReachesBottom
    (fun v => (hVoltage v : ℝ)) ?_ ?_ ?_ ?_
  · norm_num [hVoltage, hHeight_bottom]
  · intro v ht hb
    norm_num [hDivergence, hInteriorFlux v ht hb]
  · intro i
    exact hCurrent i
  · have hf : hFlux 5 = 32 := rfl
    norm_num [hDivergence, hf]

theorem hCriticalGroup_card : Nat.card (hNetwork.CriticalGroup 0) = 64 :=
  (hNetwork.criticalGroup_card 0 hReachesBottom).trans hTreeCount

theorem hPolarIndex : hNetwork.polarIndex 5 0 = 2 :=
  hNetwork.polarIndex_eq_of_order_and_card 5 0 (by decide)
    hPolarClass_order (by norm_num [hCriticalGroup_card])

theorem hPolarClass_not_generates :
    AddSubgroup.zmultiples (hNetwork.polarClass 5 0) ≠ ⊤ := by
  intro hgen
  have he := (hNetwork.polarIndex_eq_one_iff 5 0).mpr hgen
  exact (by decide : 2 ≠ (1 : ℕ)) (hPolarIndex.symm.trans he)

theorem vPolarClass_order : addOrderOf (vNetwork.polarClass 5 0) = 33 := by
  refine example32x33.transpose.primitive_polarClass_order_of_network (w := 33) (example32x33.transpose_isPrimitive_iff.mpr example32x33_isPrimitive)
    (by norm_num) vNetwork 5 0 vReachesBottom
    (fun v => (vVoltage v : ℝ)) ?_ ?_ ?_ ?_
  · norm_num [vVoltage, vHeight_bottom]
  · intro v ht hb
    norm_num [vDivergence, vInteriorFlux v ht hb]
  · intro i
    exact vCurrent i
  · have hf : vFlux 5 = 33 := rfl
    norm_num [vDivergence, hf]

theorem vCriticalGroup_card : Nat.card (vNetwork.CriticalGroup 0) = 66 :=
  (vNetwork.criticalGroup_card 0 vReachesBottom).trans vTreeCount

theorem vPolarIndex : vNetwork.polarIndex 5 0 = 2 :=
  vNetwork.polarIndex_eq_of_order_and_card 5 0 (by decide)
    vPolarClass_order (by norm_num [vCriticalGroup_card])

theorem vPolarClass_not_generates :
    AddSubgroup.zmultiples (vNetwork.polarClass 5 0) ≠ ⊤ := by
  intro hgen
  have he := (vNetwork.polarIndex_eq_one_iff 5 0).mpr hgen
  exact (by decide : 2 ≠ (1 : ℕ)) (vPolarIndex.symm.trans he)

#print axioms Theorie.Pavages.Example32x33.hPolarClass_order
#print axioms Theorie.Pavages.Example32x33.hCriticalGroup_card
#print axioms Theorie.Pavages.Example32x33.hPolarIndex
#print axioms Theorie.Pavages.Example32x33.hPolarClass_not_generates
#print axioms Theorie.Pavages.Example32x33.vPolarClass_order
#print axioms Theorie.Pavages.Example32x33.vCriticalGroup_card
#print axioms Theorie.Pavages.Example32x33.vPolarIndex
#print axioms Theorie.Pavages.Example32x33.vPolarClass_not_generates

end Theorie.Pavages.Example32x33
