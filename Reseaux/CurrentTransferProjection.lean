import Reseaux.TransferMatrices
import Graphes.ReducedIncidenceSpaces

/-! # Current transfer projection, cycle space and weighted cut space -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E K : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [Field K]

/-- H2. Current transfer preserves reduced divergence. -/
theorem Network.reducedIncidence_mul_currentTransferMatrix
    (G : Network V E) (c : E → K) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.reducedIncidence {g} K * G.currentTransferMatrix c g =
      G.reducedIncidence {g} K := by
  unfold Network.currentTransferMatrix Network.potentialTransferMatrix
  simp only [← Matrix.mul_assoc]
  rw [← G.weightedReducedLaplacian_eq_gram,
    Matrix.mul_nonsing_inv _ h, Matrix.one_mul]

/-- H1. Current transfer is idempotent under invertibility. -/
theorem Network.currentTransferMatrix_idempotent
    (G : Network V E) (c : E → K) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.currentTransferMatrix c g * G.currentTransferMatrix c g =
      G.currentTransferMatrix c g := by
  have hb := G.reducedIncidence_mul_currentTransferMatrix c g h
  conv_lhs =>
    arg 1
    unfold Network.currentTransferMatrix Network.potentialTransferMatrix
  simp only [Matrix.mul_assoc] at *
  rw [hb]
  simp only [Network.currentTransferMatrix, Network.potentialTransferMatrix, Matrix.mul_assoc]

/-- H2. Preservation of full divergence. -/
theorem Network.incidence_mulVec_currentTransferMatrix
    (G : Network V E) (c : E → K) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) (x : E → K) :
    G.incidence K *ᵥ (G.currentTransferMatrix c g *ᵥ x) =
      G.incidence K *ᵥ x := by
  have hr : G.reducedIncidence {g} K *ᵥ
      (G.currentTransferMatrix c g *ᵥ x - x) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      G.reducedIncidence_mul_currentTransferMatrix c g h, sub_self]
  have hf := (G.reducedIncidence_mulVec_eq_zero_iff_full g _).mp hr
  rw [Matrix.mulVec_sub, sub_eq_zero] at hf
  exact hf

/-- H3. The kernel of current transfer is the historical cycle space. -/
theorem Network.currentTransferMatrix_ker_eq_cycleSpace
    (G : Network V E) (c : E → K) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    LinearMap.ker (G.currentTransferMatrix c g).mulVecLin = G.cycleSpace K := by
  ext x
  change G.currentTransferMatrix c g *ᵥ x = 0 ↔ G.incidence K *ᵥ x = 0
  constructor
  · intro hx
    have hd := G.incidence_mulVec_currentTransferMatrix c g h x
    rw [hx, Matrix.mulVec_zero] at hd
    exact hd.symm
  · intro hx
    have hr := (G.reducedIncidence_mulVec_eq_zero_iff_full g x).mpr hx
    unfold Network.currentTransferMatrix Network.potentialTransferMatrix
    simp only [← Matrix.mulVec_mulVec, hr, Matrix.mulVec_zero]

/-- H6. The complementary matrix is idempotent. -/
theorem Network.currentTransferMatrix_complement_idempotent
    (G : Network V E) (c : E → K) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    (1 - G.currentTransferMatrix c g) * (1 - G.currentTransferMatrix c g) =
      1 - G.currentTransferMatrix c g := by
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, G.currentTransferMatrix_idempotent c g h, sub_self, sub_zero]

/-- H6. The complementary projection has precisely the cycle space as image. -/
theorem Network.currentTransferMatrix_complement_range_eq_cycleSpace
    (G : Network V E) (c : E → K) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    LinearMap.range (1 - G.currentTransferMatrix c g).mulVecLin = G.cycleSpace K := by
  ext x
  constructor
  · rintro ⟨z, hz⟩
    change (1 - G.currentTransferMatrix c g) *ᵥ z = x at hz
    rw [← hz, ← G.currentTransferMatrix_ker_eq_cycleSpace c g h]
    change G.currentTransferMatrix c g *ᵥ
      ((1 - G.currentTransferMatrix c g) *ᵥ z) = 0
    rw [Matrix.mulVec_mulVec, mul_sub, Matrix.mul_one,
      G.currentTransferMatrix_idempotent c g h, sub_self, Matrix.zero_mulVec]
  · intro hx
    rw [← G.currentTransferMatrix_ker_eq_cycleSpace c g h] at hx
    change G.currentTransferMatrix c g *ᵥ x = 0 at hx
    refine ⟨x, ?_⟩
    change (1 - G.currentTransferMatrix c g) *ᵥ x = x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_zero]

/-- H4. The physical projection has weighted cut space as image. -/
theorem Network.currentTransferMatrix_range_eq_weightedCutSpace
    (G : Network V E) (c : E → K) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    LinearMap.range (G.currentTransferMatrix c g).mulVecLin =
      (G.cutSpace K).map (Matrix.diagonal c).mulVecLin := by
  rw [← G.reducedIncidence_transpose_range_eq_cutSpace g]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(G.reducedIncidence {g} K)ᵀ *ᵥ
      ((G.weightedReducedLaplacian {g} c)⁻¹ *ᵥ (G.reducedIncidence {g} K *ᵥ z)), ?_, ?_⟩
    · exact ⟨(G.weightedReducedLaplacian {g} c)⁻¹ *ᵥ (G.reducedIncidence {g} K *ᵥ z), rfl⟩
    · change _ = G.currentTransferMatrix c g *ᵥ z
      unfold Network.currentTransferMatrix Network.potentialTransferMatrix
      simp only [← Matrix.mulVec_mulVec]
      rfl
  · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
    refine ⟨Matrix.diagonal c *ᵥ ((G.reducedIncidence {g} K)ᵀ *ᵥ u), ?_⟩
    change G.currentTransferMatrix c g *ᵥ (Matrix.diagonal c *ᵥ ((G.reducedIncidence {g} K)ᵀ *ᵥ u)) =
      Matrix.diagonal c *ᵥ ((G.reducedIncidence {g} K)ᵀ *ᵥ u)
    unfold Network.currentTransferMatrix Network.potentialTransferMatrix
    simp only [Matrix.mulVec_mulVec]
    have hg := G.weightedReducedLaplacian_eq_gram {g} c
    calc
      _ = (Matrix.diagonal c * (G.reducedIncidence {g} K)ᵀ *
          ((G.weightedReducedLaplacian {g} c)⁻¹ * G.weightedReducedLaplacian {g} c)) *ᵥ u := by
            rw [hg]
            simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

omit [DecidableEq V] in
/-- H5. Weighted gradients and cycles are resistively orthogonal. -/
theorem Network.weightedCutSpace_resistive_orthogonal_cycleSpace
    (G : Network V E) (c : E → ℝ) (hc : ∀ e, 0 < c e)
    (x y : E → ℝ)
    (hx : x ∈ (G.cutSpace ℝ).map (Matrix.diagonal c).mulVecLin)
    (hy : y ∈ G.cycleSpace ℝ) :
    ∑ e : E, x e * y e / c e = 0 := by
  obtain ⟨z, hz, rfl⟩ := hx
  have ho := G.cutSpace_orthogonal_cycleSpace z y hz hy
  calc
    _ = ∑ e : E, z e * y e := by
      apply Finset.sum_congr rfl
      intro e _
      change (Matrix.diagonal c *ᵥ z) e * y e / c e = z e * y e
      have hd : (Matrix.diagonal c *ᵥ z) e = c e * z e := by
        simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      rw [hd]
      field_simp [ne_of_gt (hc e)]
    _ = 0 := ho

#print axioms Theorie.Reseaux.Network.reducedIncidence_mul_currentTransferMatrix
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_idempotent
#print axioms Theorie.Reseaux.Network.incidence_mulVec_currentTransferMatrix
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_ker_eq_cycleSpace
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_complement_idempotent
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_complement_range_eq_cycleSpace
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_range_eq_weightedCutSpace
#print axioms Theorie.Reseaux.Network.weightedCutSpace_resistive_orthogonal_cycleSpace

end Theorie.Reseaux
