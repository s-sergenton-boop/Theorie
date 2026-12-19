import Reseaux.TransferMinorSpecializations
import Reseaux.ElementarySeries

/-! # Transfer-current certificate for a two-edge series path -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux.Elementary

local notation "Gs" => (seriesNetwork (Fin 1) (Fin 1))

/-- Every vertex of the historical two-edge path reaches its ground. -/
theorem transferSeries_reaches : ∀ v : Fin 3, (Gs).Reaches v 2 := by
  intro v
  rcases series_access (E := Fin 1) (F := Fin 1) (Or.inl ⟨0⟩) v with hv | hv
  · exact hv.trans (series_reaches ⟨0⟩ ⟨0⟩)
  · exact hv

/-- The incidence of the two-edge path determines both edge currents. -/
theorem transferSeries_incidence_injective :
    Function.Injective (fun x : Fin 1 ⊕ Fin 1 → ℝ => (Gs).incidence ℝ *ᵥ x) := by
  intro x y h
  have h0 := congrFun h (0 : Fin 3)
  have h2 := congrFun h (2 : Fin 3)
  norm_num [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Network.incidence,
    seriesNetwork] at h0 h2
  have hn20 : (2 : Fin 3) ≠ 0 := by decide
  have hn02 : (0 : Fin 3) ≠ 2 := by decide
  have hn12 : (1 : Fin 3) ≠ 2 := by decide
  simp [hn20, hn02, hn12] at h0 h2
  funext e
  cases e with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    linarith
  | inr i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    linarith

/-- L1. Positive weighted current transfer on a two-edge series path is the identity. -/
theorem transferSeries_currentTransferMatrix_identity
    (c : Fin 1 ⊕ Fin 1 → ℝ) (hc : ∀ e, 0 < c e) :
    (Gs).currentTransferMatrix c 2 = 1 := by
  classical
  have hd := (Gs).transferGroundedDet_isUnit c 2 hc transferSeries_reaches
  have hv (x : Fin 1 ⊕ Fin 1 → ℝ) :
      (Gs).currentTransferMatrix c 2 *ᵥ x = x :=
    transferSeries_incidence_injective
      ((Gs).incidence_mulVec_currentTransferMatrix c 2 hd x)
  ext i j
  have hh := congrFun (hv (fun e => if e = j then 1 else 0)) i
  simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using hh

#print axioms Theorie.Reseaux.Elementary.transferSeries_reaches
#print axioms Theorie.Reseaux.Elementary.transferSeries_incidence_injective
#print axioms Theorie.Reseaux.Elementary.transferSeries_currentTransferMatrix_identity

end Theorie.Reseaux.Elementary
