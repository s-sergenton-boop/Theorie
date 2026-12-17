import Exemples.Carre112x112.Example112x112
import Pavages.Transpose
import Reseaux.Basic
import Mathlib.Tactic.FinCases

/-! # Explicit finite data for both coordinate directions of 112×112
The edge labels are exactly the indices of example112x112Data. -/
open Theorie.Reseaux
namespace Theorie.Pavages.Example112x112

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def hHeight : Fin 11 → ℕ := ![0, 33, 37, 42, 53, 60, 62, 66, 77, 85, 112]

def hNetwork : Network (Fin 11) (Fin 21) :=
  ⟨![10, 10, 10, 9, 9, 8, 8, 8, 7, 7, 6, 6, 6, 6, 5, 5, 4, 3, 2, 2, 1], ![6, 8, 9, 8, 7, 6, 5, 7, 5, 3, 1, 2, 4, 5, 4, 3, 2, 0, 1, 0, 0]⟩

theorem hHeight_injective : Function.Injective hHeight := by
  change ∀ i j : Fin 11, hHeight i = hHeight j → i = j
  decide

theorem hHeight_bottom : hHeight 0 = 0 := rfl

theorem hHeight_top : hHeight 10 = 112 := rfl

theorem hTail_data : ∀ i : Fin 21, hHeight (hNetwork.tail i) =
    (example112x112Data i).y + (example112x112Data i).side := by decide

theorem hHead_data : ∀ i : Fin 21, hHeight (hNetwork.head i) =
    (example112x112Data i).y := by decide

theorem hCovered : ∀ w : Fin 11, w = 0 ∨ w = 10 ∨
    (∃ i : Fin 21, hNetwork.tail i = w) ∨ ∃ i : Fin 21, hNetwork.head i = w := by decide

theorem hNoLoop : ∀ e : Fin 21, hNetwork.tail e ≠ hNetwork.head e := by decide

def vHeight : Fin 13 → ℕ := ![0, 29, 33, 50, 54, 63, 65, 70, 82, 85, 88, 93, 112]

def vNetwork : Network (Fin 13) (Fin 21) :=
  ⟨![3, 9, 12, 11, 12, 6, 8, 11, 10, 12, 1, 4, 5, 6, 7, 10, 7, 12, 2, 7, 2], ![0, 3, 9, 9, 11, 3, 6, 8, 8, 10, 0, 1, 4, 5, 5, 7, 4, 7, 1, 2, 0]⟩

theorem vHeight_injective : Function.Injective vHeight := by
  change ∀ i j : Fin 13, vHeight i = vHeight j → i = j
  decide

theorem vHeight_bottom : vHeight 0 = 0 := rfl

theorem vHeight_top : vHeight 12 = 112 := rfl

theorem vTail_data : ∀ i : Fin 21, vHeight (vNetwork.tail i) =
    (example112x112Data i).x + (example112x112Data i).side := by decide

theorem vHead_data : ∀ i : Fin 21, vHeight (vNetwork.head i) =
    (example112x112Data i).x := by decide

theorem vCovered : ∀ w : Fin 13, w = 0 ∨ w = 12 ∨
    (∃ i : Fin 21, vNetwork.tail i = w) ∨ ∃ i : Fin 21, vNetwork.head i = w := by decide

theorem vNoLoop : ∀ e : Fin 21, vNetwork.tail e ≠ vNetwork.head e := by decide

theorem data_side_pos : ∀ i : Fin 21, 0 < (example112x112Data i).side := by decide

theorem data_side_injective : Function.Injective (fun i : Fin 21 => (example112x112Data i).side) := by
  change ∀ i j : Fin 21, (example112x112Data i).side = (example112x112Data j).side → i = j
  decide

#print axioms Theorie.Pavages.Example112x112.hHeight
#print axioms Theorie.Pavages.Example112x112.hNetwork
#print axioms Theorie.Pavages.Example112x112.hHeight_injective
#print axioms Theorie.Pavages.Example112x112.hHeight_bottom
#print axioms Theorie.Pavages.Example112x112.hHeight_top
#print axioms Theorie.Pavages.Example112x112.hTail_data
#print axioms Theorie.Pavages.Example112x112.hHead_data
#print axioms Theorie.Pavages.Example112x112.hCovered
#print axioms Theorie.Pavages.Example112x112.hNoLoop
#print axioms Theorie.Pavages.Example112x112.vHeight
#print axioms Theorie.Pavages.Example112x112.vNetwork
#print axioms Theorie.Pavages.Example112x112.vHeight_injective
#print axioms Theorie.Pavages.Example112x112.vHeight_bottom
#print axioms Theorie.Pavages.Example112x112.vHeight_top
#print axioms Theorie.Pavages.Example112x112.vTail_data
#print axioms Theorie.Pavages.Example112x112.vHead_data
#print axioms Theorie.Pavages.Example112x112.vCovered
#print axioms Theorie.Pavages.Example112x112.vNoLoop
#print axioms Theorie.Pavages.Example112x112.data_side_pos
#print axioms Theorie.Pavages.Example112x112.data_side_injective

end Theorie.Pavages.Example112x112
