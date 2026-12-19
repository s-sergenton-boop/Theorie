import Reseaux.WeightedMatrixForest

/-! # Weighted forest enumeration by number of roots — IX.J.2 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E R : Type*} [Fintype V] [DecidableEq V]
variable [Fintype E] [DecidableEq E] [CommRing R]

/-- Univariate determinant with a common root variable. -/
theorem Network.weightedLaplacian_add_X_diagonal_det_eq_sum_rootCount (G : Network V E) (c : E → R) :
    (G.weightedLaplacian (fun e => Polynomial.C (c e)) +
      Matrix.diagonal (fun _ : V => Polynomial.X)).det =
      ∑ S : Finset V,
        Polynomial.C (G.weightedRootedForestSum S c) *
          Polynomial.X ^ S.card := by
  rw [G.weightedLaplacian_add_diagonal_det_eq_allRootedForestSum]
  unfold Network.weightedAllRootedForestSum
  apply Finset.sum_congr rfl
  intro S _
  rw [← G.weightedRootedForestSum_map S Polynomial.C c]
  rw [Finset.prod_const]

/-- F6. The coefficient of degree k counts weighted forests with k roots. -/
theorem Network.weightedLaplacian_add_X_diagonal_det_coeff (G : Network V E) (c : E → R)
    (k : ℕ) :
    ((G.weightedLaplacian (fun e => Polynomial.C (c e)) +
      Matrix.diagonal (fun _ : V => Polynomial.X)).det).coeff k =
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => S.card = k),
        G.weightedRootedForestSum S c := by
  rw [G.weightedLaplacian_add_X_diagonal_det_eq_sum_rootCount, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : S.card = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- Equivalent coefficient identity for X times identity plus the mapped Laplacian. -/
theorem Network.X_smul_one_add_weightedLaplacian_det_coeff (G : Network V E)
    (c : E → R) (k : ℕ) :
    (((Polynomial.X : Polynomial R) • (1 : Matrix V V (Polynomial R)) +
      (G.weightedLaplacian c).map (Polynomial.C : R →+* Polynomial R)).det).coeff k =
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => S.card = k),
        G.weightedRootedForestSum S c := by
  rw [G.weightedLaplacian_map, add_comm]
  have h : (Polynomial.X : Polynomial R) • (1 : Matrix V V (Polynomial R)) =
      Matrix.diagonal (fun _ : V => Polynomial.X) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h]
  exact G.weightedLaplacian_add_X_diagonal_det_coeff c k

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedLaplacian_add_X_diagonal_det_eq_sum_rootCount
#print axioms Theorie.Reseaux.Network.weightedLaplacian_add_X_diagonal_det_coeff
#print axioms Theorie.Reseaux.Network.X_smul_one_add_weightedLaplacian_det_coeff
