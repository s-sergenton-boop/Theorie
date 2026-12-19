import Reseaux.CurrentTransferProjection

/-! # Symmetrized transfer projection and unit conductances -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- H7. Symmetrized transfer matrix. -/
noncomputable def Network.symmetricTransferMatrix
    (G : Network V E) (c : E → ℝ) (g : V) : Matrix E E ℝ :=
  Matrix.diagonal (fun e => Real.sqrt (c e)) * G.potentialTransferMatrix c g *
    Matrix.diagonal (fun e => Real.sqrt (c e))

omit [DecidableEq V] in
/-- H7. The square-root conductance diagonal squares to the conductance diagonal. -/
theorem transferSqrtDiagonal_sq (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    Matrix.diagonal (fun e => Real.sqrt (c e)) *
      Matrix.diagonal (fun e => Real.sqrt (c e)) = Matrix.diagonal c := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext e
  exact Real.mul_self_sqrt (hc e)

/-- H7. Algebraic identity underlying the symmetrized projection. -/
theorem Network.potentialTransferMatrix_mul_diagonal_mul_self
    {K : Type*} [Field K] (G : Network V E) (c : E → K) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.potentialTransferMatrix c g * Matrix.diagonal c * G.potentialTransferMatrix c g =
      G.potentialTransferMatrix c g := by
  have hb := G.reducedIncidence_mul_currentTransferMatrix c g h
  rw [Network.currentTransferMatrix_eq_diagonal_mul] at hb
  calc
    _ = (G.reducedIncidence {g} K)ᵀ * (G.weightedReducedLaplacian {g} c)⁻¹ *
        (G.reducedIncidence {g} K * (Matrix.diagonal c * G.potentialTransferMatrix c g)) := by
          conv_lhs =>
            arg 1
            arg 1
            unfold Network.potentialTransferMatrix
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hb]; rfl

/-- H7. The symmetrized transfer matrix is symmetric. -/
theorem Network.symmetricTransferMatrix_transpose
    (G : Network V E) (c : E → ℝ) (g : V) :
    (G.symmetricTransferMatrix c g)ᵀ = G.symmetricTransferMatrix c g := by
  unfold Network.symmetricTransferMatrix
  have hs : (Matrix.diagonal (fun e => Real.sqrt (c e)))ᵀ =
      Matrix.diagonal (fun e => Real.sqrt (c e)) := by
    simp
  simp only [Matrix.transpose_mul, hs, G.potentialTransferMatrix_transpose, Matrix.mul_assoc]

/-- H7. The symmetrized transfer matrix is idempotent. -/
theorem Network.symmetricTransferMatrix_idempotent
    (G : Network V E) (c : E → ℝ) (g : V)
    (hc : ∀ e, 0 ≤ c e)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.symmetricTransferMatrix c g * G.symmetricTransferMatrix c g =
      G.symmetricTransferMatrix c g := by
  let S : Matrix E E ℝ := Matrix.diagonal (fun e => Real.sqrt (c e))
  let Z := G.potentialTransferMatrix c g
  change (S * Z * S) * (S * Z * S) = S * Z * S
  have hs : S * S = Matrix.diagonal c := transferSqrtDiagonal_sq c hc
  have hz : Z * Matrix.diagonal c * Z = Z :=
    G.potentialTransferMatrix_mul_diagonal_mul_self c g h
  calc
    _ = S * (Z * (S * S) * Z) * S := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hs, hz]

/-- H8. In unit conductances, physical and symmetrized transfer coincide. -/
theorem Network.symmetricTransferMatrix_unit_eq_currentTransferMatrix
    (G : Network V E) (g : V) :
    G.symmetricTransferMatrix (fun _ => 1) g = G.currentTransferMatrix (fun _ => 1) g := by
  unfold Network.symmetricTransferMatrix Network.currentTransferMatrix
  simp only [Real.sqrt_one, Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one]

/-- H8. The image of unit transfer is the historical cut space. -/
theorem Network.symmetricTransferMatrix_unit_range_eq_cutSpace
    (G : Network V E) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : ℝ))).det) :
    LinearMap.range (G.symmetricTransferMatrix (fun _ => 1) g).mulVecLin = G.cutSpace ℝ := by
  rw [G.symmetricTransferMatrix_unit_eq_currentTransferMatrix,
    G.currentTransferMatrix_range_eq_weightedCutSpace _ g h, Matrix.diagonal_one]
  simp

/-- H8. The kernel of unit transfer is the historical cycle space. -/
theorem Network.symmetricTransferMatrix_unit_ker_eq_cycleSpace
    (G : Network V E) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : ℝ))).det) :
    LinearMap.ker (G.symmetricTransferMatrix (fun _ => 1) g).mulVecLin = G.cycleSpace ℝ := by
  rw [G.symmetricTransferMatrix_unit_eq_currentTransferMatrix]
  exact G.currentTransferMatrix_ker_eq_cycleSpace _ g h

#print axioms Theorie.Reseaux.Network.symmetricTransferMatrix
#print axioms Theorie.Reseaux.transferSqrtDiagonal_sq
#print axioms Theorie.Reseaux.Network.potentialTransferMatrix_mul_diagonal_mul_self
#print axioms Theorie.Reseaux.Network.symmetricTransferMatrix_transpose
#print axioms Theorie.Reseaux.Network.symmetricTransferMatrix_idempotent
#print axioms Theorie.Reseaux.Network.symmetricTransferMatrix_unit_eq_currentTransferMatrix
#print axioms Theorie.Reseaux.Network.symmetricTransferMatrix_unit_range_eq_cutSpace
#print axioms Theorie.Reseaux.Network.symmetricTransferMatrix_unit_ker_eq_cycleSpace


/-- H7. Intertwining of physical and symmetrized transfer. -/
theorem Network.currentTransferMatrix_mul_sqrtDiagonal
    (G : Network V E) (c : E → ℝ) (g : V) (hc : ∀ e, 0 ≤ c e) :
    G.currentTransferMatrix c g * Matrix.diagonal (fun e => Real.sqrt (c e)) =
      Matrix.diagonal (fun e => Real.sqrt (c e)) * G.symmetricTransferMatrix c g := by
  unfold Network.currentTransferMatrix Network.symmetricTransferMatrix
  rw [← transferSqrtDiagonal_sq c hc]
  simp only [Matrix.mul_assoc]

/-- H7. Symmetrized transfer has square-root weighted cut space as image. -/
theorem Network.symmetricTransferMatrix_range_eq_weightedCutSpace
    (G : Network V E) (c : E → ℝ) (g : V)
    (hc : ∀ e, 0 ≤ c e)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    LinearMap.range (G.symmetricTransferMatrix c g).mulVecLin =
      (G.cutSpace ℝ).map (Matrix.diagonal (fun e => Real.sqrt (c e))).mulVecLin := by
  rw [← G.reducedIncidence_transpose_range_eq_cutSpace g]
  let S : Matrix E E ℝ := Matrix.diagonal (fun e => Real.sqrt (c e))
  let B := G.reducedIncidence {g} ℝ
  let L := G.weightedReducedLaplacian {g} c
  have hs : S * S = Matrix.diagonal c := transferSqrtDiagonal_sq c hc
  have hg : L = B * Matrix.diagonal c * Bᵀ := G.weightedReducedLaplacian_eq_gram {g} c
  have hi : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul _ h
  change LinearMap.range (S * (Bᵀ * L⁻¹ * B) * S).mulVecLin =
    (LinearMap.range Bᵀ.mulVecLin).map S.mulVecLin
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨Bᵀ *ᵥ (L⁻¹ *ᵥ (B *ᵥ (S *ᵥ z))), ⟨_, rfl⟩, ?_⟩
    change S *ᵥ (Bᵀ *ᵥ (L⁻¹ *ᵥ (B *ᵥ (S *ᵥ z)))) =
      (S * (Bᵀ * L⁻¹ * B) * S) *ᵥ z
    simp only [← Matrix.mulVec_mulVec]
  · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
    refine ⟨S *ᵥ (Bᵀ *ᵥ u), ?_⟩
    change (S * (Bᵀ * L⁻¹ * B) * S) *ᵥ (S *ᵥ (Bᵀ *ᵥ u)) =
      S *ᵥ (Bᵀ *ᵥ u)
    simp only [Matrix.mulVec_mulVec]
    calc
      _ = (S * Bᵀ * (L⁻¹ * (B * (S * S) * Bᵀ))) *ᵥ u := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hs, ← hg, hi, Matrix.mul_one]

/-- H8. Unit transfer and its residual are Euclidean orthogonal. -/
theorem Network.symmetricTransferMatrix_unit_orthogonal_residual
    (G : Network V E) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : ℝ))).det)
    (x : E → ℝ) :
    ∑ e : E, (G.symmetricTransferMatrix (fun _ => 1) g *ᵥ x) e *
      (x - G.symmetricTransferMatrix (fun _ => 1) g *ᵥ x) e = 0 := by
  rw [G.symmetricTransferMatrix_unit_eq_currentTransferMatrix]
  apply G.cutSpace_orthogonal_cycleSpace
  · have hr := G.symmetricTransferMatrix_unit_range_eq_cutSpace g h
    rw [G.symmetricTransferMatrix_unit_eq_currentTransferMatrix] at hr
    rw [← hr]
    exact ⟨x, rfl⟩
  · rw [← G.currentTransferMatrix_complement_range_eq_cycleSpace _ g h]
    refine ⟨x, ?_⟩
    change (1 - G.currentTransferMatrix (fun _ => 1) g) *ᵥ x =
      x - G.currentTransferMatrix (fun _ => 1) g *ᵥ x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]

#print axioms Theorie.Reseaux.Network.currentTransferMatrix_mul_sqrtDiagonal
#print axioms Theorie.Reseaux.Network.symmetricTransferMatrix_range_eq_weightedCutSpace
#print axioms Theorie.Reseaux.Network.symmetricTransferMatrix_unit_orthogonal_residual

end Theorie.Reseaux
