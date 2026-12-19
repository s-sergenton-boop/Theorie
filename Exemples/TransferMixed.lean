import Reseaux.TransferMinorConsequences
import Reseaux.WeightedRegression

/-! # Exact transfer matrices and principal minors for the weighted mixed network -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux.Elementary

local notation "cm" => (![2, 3, 7] : Fin 3 → ℝ)

/-- Every vertex of the historical mixed network reaches the ground. -/
theorem transferMixed_reaches : ∀ v : Bool, mixedNetwork.Reaches v false := by
  intro v
  cases v
  · exact Relation.ReflTransGen.refl
  · exact weightedMixed_reaches

/-- The first diagonal potential-transfer coefficient equals the effective resistance. -/
theorem transferMixed_potential_zero_zero :
    mixedNetwork.potentialTransferMatrix cm false 0 0 = 1 / 5 := by
  have h := mixedNetwork.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance_of_pos
    cm 0 weightedMixed_positive (by decide) transferMixed_reaches
  change mixedNetwork.currentTransferMatrix cm false 0 0 =
    2 * mixedNetwork.weightedEffectiveResistance cm true false weightedMixed_positive
      (by decide) (fun v => Or.inr (transferMixed_reaches v)) weightedMixed_reaches at h
  rw [weightedMixed_resistance] at h
  rw [mixedNetwork.currentTransferMatrix_apply] at h
  norm_num at h ⊢
  linarith

/-- L2. Exact potential transfer matrix of the weighted mixed network. -/
theorem transferMixed_potentialMatrix :
    mixedNetwork.potentialTransferMatrix cm false =
      (!![1/5, -1/5, 0; -1/5, 1/5, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h01 := weightedMixed_transfer_convention.2.1
  have h10 := weightedMixed_transfer_convention.1
  have hd := mixedNetwork.transferGroundedDet_isUnit cm false weightedMixed_positive transferMixed_reaches
  have ht := mixedNetwork.sum_currentTransferMatrix_diagonal cm false hd
  have hz0 := transferMixed_potential_zero_zero
  have hz2 (e : Fin 3) : mixedNetwork.potentialTransferMatrix cm false 2 e = 0 := by
    rw [mixedNetwork.potentialTransferMatrix_apply]
    apply mixedNetwork.weightedPotentialTransfer_loop_target
    decide
  have hz2r (e : Fin 3) : mixedNetwork.potentialTransferMatrix cm false e 2 = 0 := by
    calc
      _ = mixedNetwork.potentialTransferMatrix cm false 2 e := by
        exact congrFun (congrFun (mixedNetwork.potentialTransferMatrix_transpose cm false) 2) e
      _ = 0 := hz2 e
  simp only [Fin.sum_univ_three, mixedNetwork.currentTransferMatrix_apply] at ht
  rw [hz0, hz2 2] at ht
  norm_num at ht
  have hz1 : mixedNetwork.potentialTransferMatrix cm false 1 1 = 1 / 5 := by linarith
  ext i j
  all_goals
    have hm01 : mixedNetwork.potentialTransferMatrix cm false 0 1 = -1 / 5 := by
      rw [mixedNetwork.potentialTransferMatrix_apply]
      exact h01
    have hm10 : mixedNetwork.potentialTransferMatrix cm false 1 0 = -1 / 5 := by
      rw [mixedNetwork.potentialTransferMatrix_apply]
      exact h10
    fin_cases i <;> fin_cases j <;> norm_num [hz0, hz1, hz2, hz2r, hm01, hm10]
    all_goals first | exact hz2r _ | exact hz2 _

/-- L2. Exact physical current transfer matrix. -/
theorem transferMixed_currentMatrix :
    mixedNetwork.currentTransferMatrix cm false =
      (!![2/5, -2/5, 0; -3/5, 3/5, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  rw [mixedNetwork.currentTransferMatrix_apply, transferMixed_potentialMatrix]
  fin_cases i <;> fin_cases j <;> norm_num

/-- L2. Physical transfer is not symmetric for these unequal conductances. -/
theorem transferMixed_currentMatrix_not_symmetric :
    (mixedNetwork.currentTransferMatrix cm false)ᵀ ≠ mixedNetwork.currentTransferMatrix cm false := by
  intro h
  rw [transferMixed_currentMatrix] at h
  have hh := congrFun (congrFun h (0 : Fin 3)) (1 : Fin 3)
  norm_num [Matrix.transpose_apply] at hh

/-- L3. Exact symmetric transfer matrix of the historical mixed network. -/
theorem transferMixed_symmetricMatrix :
    mixedNetwork.symmetricTransferMatrix cm false =
      (!![2/5, -(Real.sqrt 6)/5, 0; -(Real.sqrt 6)/5, 3/5, 0; 0, 0, 0] :
        Matrix (Fin 3) (Fin 3) ℝ) := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold Network.symmetricTransferMatrix
  rw [transferMixed_potentialMatrix]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num <;> nlinarith [h2, h3, h23]

/-- L3. The exact mixed-network projection is symmetric. -/
theorem transferMixed_symmetricMatrix_transpose :
    (mixedNetwork.symmetricTransferMatrix cm false)ᵀ =
      mixedNetwork.symmetricTransferMatrix cm false :=
  mixedNetwork.symmetricTransferMatrix_transpose cm false

/-- L3. The exact mixed-network projection is idempotent. -/
theorem transferMixed_symmetricMatrix_idempotent :
    mixedNetwork.symmetricTransferMatrix cm false *
      mixedNetwork.symmetricTransferMatrix cm false =
        mixedNetwork.symmetricTransferMatrix cm false := by
  apply mixedNetwork.symmetricTransferMatrix_idempotent
  · exact fun e => le_of_lt (weightedMixed_positive e)
  · exact mixedNetwork.transferGroundedDet_isUnit cm false
      weightedMixed_positive transferMixed_reaches

/-- L3. The singleton principal minors are the exact diagonal coefficients. -/
theorem transferMixed_symmetricMatrix_singleton_minors :
    ∀ e : Fin 3, transferPrincipalMinor
      (mixedNetwork.symmetricTransferMatrix cm false) {e} =
        (![2/5, 3/5, 0] : Fin 3 → ℝ) e := by
  intro e
  rw [transferPrincipalMinor_singleton, transferMixed_symmetricMatrix]
  fin_cases e <;> norm_num

/-- L3. The principal minor of the two opposite parallel edges vanishes. -/
theorem transferMixed_symmetricMatrix_parallel_minor :
    transferPrincipalMinor (mixedNetwork.symmetricTransferMatrix cm false)
      ({0, 1} : Finset (Fin 3)) = 0 := by
  rw [mixedNetwork.symmetricTransferMatrix_principalMinor cm false _
    (fun e => le_of_lt (weightedMixed_positive e))]
  rw [transferMixed_currentMatrix, transferPrincipalMinor_pair _ 0 1 (by decide)]
  norm_num

#print axioms Theorie.Reseaux.Elementary.transferMixed_reaches
#print axioms Theorie.Reseaux.Elementary.transferMixed_potential_zero_zero
#print axioms Theorie.Reseaux.Elementary.transferMixed_potentialMatrix
#print axioms Theorie.Reseaux.Elementary.transferMixed_currentMatrix
#print axioms Theorie.Reseaux.Elementary.transferMixed_currentMatrix_not_symmetric
#print axioms Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix
#print axioms Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_transpose
#print axioms Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_idempotent
#print axioms Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_singleton_minors
#print axioms Theorie.Reseaux.Elementary.transferMixed_symmetricMatrix_parallel_minor

end Theorie.Reseaux.Elementary
