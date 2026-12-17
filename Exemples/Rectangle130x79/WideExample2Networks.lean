import Exemples.Rectangle130x79.WideExample2
import Pavages.Transpose
import Reseaux.Basic

/-! # Indexed level data of the first perfect member of the wide family -/

open Theorie.Reseaux

namespace Theorie.Pavages.WideExample2

def hHeight : Fin 6 → ℕ := ![0, 23, 34, 35, 38, 79]

def hNetwork : Network (Fin 6) (Fin 10) :=
  ⟨![4, 5, 4, 3, 5, 3, 1, 2, 2, 5], ![0, 4, 3, 0, 3, 1, 0, 0, 1, 2]⟩

theorem hHeight_injective : Function.Injective hHeight := by
  change ∀ i j : Fin 6, hHeight i = hHeight j → i = j
  decide

theorem hHeight_bottom : hHeight 0 = 0 := rfl

theorem hHeight_top : hHeight 5 = 79 := rfl

theorem hTail_data : ∀ i : Fin 10, hHeight (hNetwork.tail i) =
    (wideExample2Data i).y + (wideExample2Data i).side := by decide

theorem hHead_data : ∀ i : Fin 10, hHeight (hNetwork.head i) =
    (wideExample2Data i).y := by decide

theorem hCovered : ∀ w : Fin 6, w = 0 ∨ w = 5 ∨
    (∃ i : Fin 10, hNetwork.tail i = w) ∨ ∃ i : Fin 10, hNetwork.head i = w := by decide

theorem hNoLoop : ∀ e : Fin 10, hNetwork.tail e ≠ hNetwork.head e := by decide

def vHeight : Fin 7 → ℕ := ![0, 38, 41, 73, 85, 96, 130]

def vNetwork : Network (Fin 7) (Fin 10) :=
  ⟨![1, 2, 2, 3, 4, 4, 5, 6, 5, 6], ![0, 0, 1, 1, 2, 3, 3, 5, 4, 4]⟩

theorem vHeight_injective : Function.Injective vHeight := by
  change ∀ i j : Fin 7, vHeight i = vHeight j → i = j
  decide

theorem vHeight_bottom : vHeight 0 = 0 := rfl

theorem vHeight_top : vHeight 6 = 130 := rfl

theorem vTail_data : ∀ i : Fin 10, vHeight (vNetwork.tail i) =
    (wideExample2Data i).x + (wideExample2Data i).side := by decide

theorem vHead_data : ∀ i : Fin 10, vHeight (vNetwork.head i) =
    (wideExample2Data i).x := by decide

theorem vCovered : ∀ w : Fin 7, w = 0 ∨ w = 6 ∨
    (∃ i : Fin 10, vNetwork.tail i = w) ∨ ∃ i : Fin 10, vNetwork.head i = w := by decide

theorem vNoLoop : ∀ e : Fin 10, vNetwork.tail e ≠ vNetwork.head e := by decide

theorem data_side_pos : ∀ i : Fin 10, 0 < (wideExample2Data i).side := by decide

theorem data_side_injective : Function.Injective (fun i : Fin 10 => (wideExample2Data i).side) := by
  change ∀ i j : Fin 10, (wideExample2Data i).side = (wideExample2Data j).side → i = j
  decide

#print axioms Theorie.Pavages.WideExample2.hHeight
#print axioms Theorie.Pavages.WideExample2.hNetwork
#print axioms Theorie.Pavages.WideExample2.hHeight_injective
#print axioms Theorie.Pavages.WideExample2.hHeight_bottom
#print axioms Theorie.Pavages.WideExample2.hHeight_top
#print axioms Theorie.Pavages.WideExample2.hTail_data
#print axioms Theorie.Pavages.WideExample2.hHead_data
#print axioms Theorie.Pavages.WideExample2.hCovered
#print axioms Theorie.Pavages.WideExample2.hNoLoop
#print axioms Theorie.Pavages.WideExample2.vHeight
#print axioms Theorie.Pavages.WideExample2.vNetwork
#print axioms Theorie.Pavages.WideExample2.vHeight_injective
#print axioms Theorie.Pavages.WideExample2.vHeight_bottom
#print axioms Theorie.Pavages.WideExample2.vHeight_top
#print axioms Theorie.Pavages.WideExample2.vTail_data
#print axioms Theorie.Pavages.WideExample2.vHead_data
#print axioms Theorie.Pavages.WideExample2.vCovered
#print axioms Theorie.Pavages.WideExample2.vNoLoop
#print axioms Theorie.Pavages.WideExample2.data_side_pos
#print axioms Theorie.Pavages.WideExample2.data_side_injective

end Theorie.Pavages.WideExample2
