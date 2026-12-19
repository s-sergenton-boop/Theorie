import Reseaux.TransferMinorSpecializations
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Integral transfer numerator and exact spanning-tree counting identities -/

open scoped BigOperators Matrix

namespace Theorie

section AdjugateScaling

variable {m R : Type*} [Fintype m] [DecidableEq m] [Field R]

/-- J5. Multiplying the inverse by the determinant recovers the adjugate. -/
theorem transfer_det_smul_inverse (L : Matrix m m R) (h : IsUnit L.det) :
    L.det • L⁻¹ = L.adjugate := by
  rw [Matrix.nonsing_inv_apply L h, smul_smul, h.mul_val_inv, one_smul]

end AdjugateScaling

namespace Reseaux

/-- J5. Integral numerator of the unit-conductance transfer matrix. -/
noncomputable def Network.integralTransferNumerator
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (g : V) : Matrix E E ℤ :=
  (G.reducedIncidence {g} ℤ)ᵀ *
    (G.weightedReducedLaplacian {g} (fun _ => (1 : ℤ))).adjugate *
    G.reducedIncidence {g} ℤ



variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- J5. The rational unit-weight determinant is the tree count. -/
theorem Network.transferUnitDet_eq_card
    (G : Network V E) (g : V) :
    (G.weightedReducedLaplacian {g} (fun _ => (1 : ℚ))).det =
      ((G.spanningTrees g).card : ℚ) := by
  rw [G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum,
    G.weightedSpanningTreeSum_one]

/-- J5. The integral transfer numerator is the scaled rational transfer matrix. -/
theorem Network.integralTransferNumerator_map_eq_smul
    (G : Network V E) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : ℚ))).det) :
    (G.integralTransferNumerator g).map (Int.castRingHom ℚ) =
      ((G.spanningTrees g).card : ℚ) •
        G.currentTransferMatrix (fun _ => (1 : ℚ)) g := by
  let f := Int.castRingHom ℚ
  let L := G.weightedReducedLaplacian {g} (fun _ => (1 : ℤ))
  let M := G.weightedReducedLaplacian {g} (fun _ => (1 : ℚ))
  let B := G.reducedIncidence {g} ℚ
  have hl : L.map f = M := by
    dsimp [L, M]
    rw [G.transferWeightedReducedLaplacian_map]
    simp [f]
  have hb : (G.reducedIncidence {g} ℤ).map f = B :=
    G.transferReducedIncidence_map g f
  have ht : ((G.reducedIncidence {g} ℤ)ᵀ).map f = Bᵀ := by
    rw [← hb]
    rfl
  have ha : L.adjugate.map f = M.adjugate := by
    change f.mapMatrix L.adjugate = M.adjugate
    rw [f.map_adjugate]
    change (L.map f).adjugate = M.adjugate
    rw [hl]
  unfold Network.integralTransferNumerator
  change ((G.reducedIncidence {g} ℤ)ᵀ * L.adjugate *
    G.reducedIncidence {g} ℤ).map f = _
  simp only [Matrix.map_mul]
  rw [ht, ha, hb, ← transfer_det_smul_inverse M h]
  unfold Network.currentTransferMatrix Network.potentialTransferMatrix
  rw [Matrix.diagonal_one, Matrix.one_mul]
  change Bᵀ * (M.det • M⁻¹) * B = _ • (Bᵀ * M⁻¹ * B)
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [G.transferUnitDet_eq_card g]

/-- J5. Integral counting identity, including the empty prescription. -/
theorem Network.integralTransferNumerator_counting_identity
    (G : Network V E) (g : V) (A : Finset E)
    (h : IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : ℚ))).det) :
    ((G.spanningTrees g).card : ℤ) *
      transferPrincipalMinor (G.integralTransferNumerator g) A =
      ((G.spanningTrees g).card : ℤ) ^ A.card *
        (((G.spanningTrees g).filter (fun T => A ⊆ T)).card : ℤ) := by
  have hm := transferPrincipalMinor_map (G.integralTransferNumerator g)
    (Int.castRingHom ℚ) A
  rw [G.integralTransferNumerator_map_eq_smul g h,
    transferPrincipalMinor_smul] at hm
  have hc := G.spanningTreeContainingCard_eq_transferMinor (R := ℚ) g A h
  have he : (((G.spanningTrees g).card : ℤ) *
      transferPrincipalMinor (G.integralTransferNumerator g) A : ℤ) =
      ((G.spanningTrees g).card : ℤ) ^ A.card *
        (((G.spanningTrees g).filter (fun T => A ⊆ T)).card : ℤ) := by
    apply (Int.cast_injective (α := ℚ))
    push_cast
    change ((G.spanningTrees g).card : ℚ) *
      (Int.castRingHom ℚ) (transferPrincipalMinor (G.integralTransferNumerator g) A) = _
    rw [← hm, hc]
    ring
  exact he


/-- J5. Current and potential transfer coincide for unit conductances. -/
theorem Network.currentTransferMatrix_unit_eq_potentialTransferMatrix
    {R : Type*} [Field R] (G : Network V E) (g : V) :
    G.currentTransferMatrix (fun _ => (1 : R)) g =
      G.potentialTransferMatrix (fun _ => (1 : R)) g := by
  rw [G.currentTransferMatrix_eq_diagonal_mul, Matrix.diagonal_one, Matrix.one_mul]

/-- J5. Exact counting formula in terms of potential transfer. -/
theorem Network.spanningTreeContainingCard_eq_potentialMinor
    (G : Network V E) (g : V) (A : Finset E)
    (h : IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : ℚ))).det) :
    (((G.spanningTrees g).filter (fun T => A ⊆ T)).card : ℚ) =
      ((G.spanningTrees g).card : ℚ) *
        transferPrincipalMinor (G.potentialTransferMatrix (fun _ => (1 : ℚ)) g) A := by
  rw [← G.currentTransferMatrix_unit_eq_potentialTransferMatrix g]
  exact G.spanningTreeContainingCard_eq_transferMinor g A h


end Reseaux

#print axioms Theorie.transfer_det_smul_inverse
#print axioms Theorie.Reseaux.Network.integralTransferNumerator
#print axioms Theorie.Reseaux.Network.transferUnitDet_eq_card
#print axioms Theorie.Reseaux.Network.integralTransferNumerator_map_eq_smul
#print axioms Theorie.Reseaux.Network.integralTransferNumerator_counting_identity
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_unit_eq_potentialTransferMatrix
#print axioms Theorie.Reseaux.Network.spanningTreeContainingCard_eq_potentialMinor

end Theorie
