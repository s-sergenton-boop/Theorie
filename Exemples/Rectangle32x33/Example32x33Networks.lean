import Exemples.Rectangle32x33.Example32x33
import Pavages.Transpose
import Reseaux.Basic
import Mathlib.Tactic.FinCases

/-! # Explicit finite data for both coordinate directions of 32×33
The edge labels are exactly the indices of example32x33Data. -/
open Theorie.Reseaux
namespace Theorie.Pavages.Example32x33

def hHeight : Fin 6 → ℕ := ![0, 14, 18, 24, 25, 33]

def hNetwork : Network (Fin 6) (Fin 9) :=
  ⟨![2, 1, 2, 3, 5, 4, 4, 5, 5], ![0, 0, 1, 1, 2, 2, 3, 3, 4]⟩

theorem hHeight_injective : Function.Injective hHeight := by
  change ∀ i j : Fin 6, hHeight i = hHeight j → i = j
  decide

theorem hHeight_bottom : hHeight 0 = 0 := rfl

theorem hHeight_top : hHeight 5 = 33 := rfl

theorem hTail_data : ∀ i : Fin 9, hHeight (hNetwork.tail i) =
    (example32x33Data i).y + (example32x33Data i).side := by decide

theorem hHead_data : ∀ i : Fin 9, hHeight (hNetwork.head i) =
    (example32x33Data i).y := by decide

theorem hCovered : ∀ w : Fin 6, w = 0 ∨ w = 5 ∨
    (∃ i : Fin 9, hNetwork.tail i = w) ∨ ∃ i : Fin 9, hNetwork.head i = w := by decide

theorem hNoLoop : ∀ e : Fin 9, hNetwork.tail e ≠ hNetwork.head e := by decide

def vHeight : Fin 6 → ℕ := ![0, 15, 18, 22, 23, 32]

def vNetwork : Network (Fin 6) (Fin 9) :=
  ⟨![2, 5, 3, 5, 1, 3, 4, 5, 4], ![0, 2, 2, 3, 0, 1, 3, 4, 1]⟩

theorem vHeight_injective : Function.Injective vHeight := by
  change ∀ i j : Fin 6, vHeight i = vHeight j → i = j
  decide

theorem vHeight_bottom : vHeight 0 = 0 := rfl

theorem vHeight_top : vHeight 5 = 32 := rfl

theorem vTail_data : ∀ i : Fin 9, vHeight (vNetwork.tail i) =
    (example32x33Data i).x + (example32x33Data i).side := by decide

theorem vHead_data : ∀ i : Fin 9, vHeight (vNetwork.head i) =
    (example32x33Data i).x := by decide

theorem vCovered : ∀ w : Fin 6, w = 0 ∨ w = 5 ∨
    (∃ i : Fin 9, vNetwork.tail i = w) ∨ ∃ i : Fin 9, vNetwork.head i = w := by decide

theorem vNoLoop : ∀ e : Fin 9, vNetwork.tail e ≠ vNetwork.head e := by decide

theorem data_side_pos : ∀ i : Fin 9, 0 < (example32x33Data i).side := by decide

theorem data_side_injective : Function.Injective (fun i : Fin 9 => (example32x33Data i).side) := by
  change ∀ i j : Fin 9, (example32x33Data i).side = (example32x33Data j).side → i = j
  decide

#print axioms Theorie.Pavages.Example32x33.hHeight
#print axioms Theorie.Pavages.Example32x33.hNetwork
#print axioms Theorie.Pavages.Example32x33.hHeight_injective
#print axioms Theorie.Pavages.Example32x33.hHeight_bottom
#print axioms Theorie.Pavages.Example32x33.hHeight_top
#print axioms Theorie.Pavages.Example32x33.hTail_data
#print axioms Theorie.Pavages.Example32x33.hHead_data
#print axioms Theorie.Pavages.Example32x33.hCovered
#print axioms Theorie.Pavages.Example32x33.hNoLoop
#print axioms Theorie.Pavages.Example32x33.vHeight
#print axioms Theorie.Pavages.Example32x33.vNetwork
#print axioms Theorie.Pavages.Example32x33.vHeight_injective
#print axioms Theorie.Pavages.Example32x33.vHeight_bottom
#print axioms Theorie.Pavages.Example32x33.vHeight_top
#print axioms Theorie.Pavages.Example32x33.vTail_data
#print axioms Theorie.Pavages.Example32x33.vHead_data
#print axioms Theorie.Pavages.Example32x33.vCovered
#print axioms Theorie.Pavages.Example32x33.vNoLoop
#print axioms Theorie.Pavages.Example32x33.data_side_pos
#print axioms Theorie.Pavages.Example32x33.data_side_injective

end Theorie.Pavages.Example32x33
