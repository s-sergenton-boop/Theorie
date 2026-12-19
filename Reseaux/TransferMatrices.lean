import Reseaux.WeightedTransferCoefficients
import Reseaux.EdgeReorientation

/-! # Potential and current transfer matrices and edge reorientation -/
open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E K : Type*}

section AlgebraicTransfer

variable [Fintype V] [Fintype E] [DecidableEq V] [Field K]

/-- G1. Grounded potential transfer, with measured edges as rows. -/
noncomputable def Network.potentialTransferMatrix
    (G : Network V E) (c : E → K) (g : V) : Matrix E E K :=
  (G.reducedIncidence {g} K)ᵀ * (G.weightedReducedLaplacian {g} c)⁻¹ *
    G.reducedIncidence {g} K

/-- G2. Current transfer includes the conductance of the measured edge. -/
noncomputable def Network.currentTransferMatrix
    [DecidableEq E] (G : Network V E) (c : E → K) (g : V) : Matrix E E K :=
  Matrix.diagonal c * G.potentialTransferMatrix c g

/-- G3. Matrix relation between potential and current transfer. -/
theorem Network.currentTransferMatrix_eq_diagonal_mul
    [DecidableEq E] (G : Network V E) (c : E → K) (g : V) :
    G.currentTransferMatrix c g =
      Matrix.diagonal c * G.potentialTransferMatrix c g := by
  classical
  rfl

/-- G3. Entrywise conductance factor. -/
theorem Network.currentTransferMatrix_apply
    [DecidableEq E]
    (G : Network V E) (c : E → K) (g : V) (f e : E) :
    G.currentTransferMatrix c g f e =
      c f * G.potentialTransferMatrix c g f e := by
  classical
  rw [G.currentTransferMatrix_eq_diagonal_mul, Matrix.diagonal_mul]

end AlgebraicTransfer

section RealTransfer

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- G1. Compatibility with the historical scalar potential transfer. -/
theorem Network.potentialTransferMatrix_apply
    (G : Network V E) (c : E → ℝ) (g : V) (f e : E) :
    G.potentialTransferMatrix c g f e =
      G.weightedPotentialTransfer c g e f := by
  classical
  rw [Network.weightedPotentialTransfer, G.weightedSourceTransfer_eq_dotProduct]
  simp only [Network.potentialTransferMatrix, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Network.reducedIncidence, Matrix.submatrix_apply, id_eq,
    Network.incidence, pairSource, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.of_apply, eq_comm, mul_assoc]

/-- G2. Compatibility with the historical scalar current transfer. -/
theorem Network.currentTransferMatrix_eq_weightedCurrentTransfer
    [DecidableEq E]
    (G : Network V E) (c : E → ℝ) (g : V) (f e : E) :
    G.currentTransferMatrix c g f e =
      G.weightedCurrentTransfer c g e f := by
  rw [G.currentTransferMatrix_apply, G.potentialTransferMatrix_apply]
  rfl

/-- G3. Symmetry of the real potential transfer matrix. -/
theorem Network.potentialTransferMatrix_transpose
    (G : Network V E) (c : E → ℝ) (g : V) :
    (G.potentialTransferMatrix c g)ᵀ = G.potentialTransferMatrix c g := by
  ext f e
  rw [Matrix.transpose_apply, G.potentialTransferMatrix_apply,
    G.potentialTransferMatrix_apply, G.weightedPotentialTransfer_symm]

/-- G3. Weighted reciprocity of the current transfer matrix. -/
theorem Network.currentTransferMatrix_reciprocity
    [DecidableEq E]
    (G : Network V E) (c : E → ℝ) (g : V) (f e : E) :
    c e * G.currentTransferMatrix c g f e =
      c f * G.currentTransferMatrix c g e f := by
  rw [G.currentTransferMatrix_eq_weightedCurrentTransfer,
    G.currentTransferMatrix_eq_weightedCurrentTransfer]
  exact G.weightedCurrentTransfer_reciprocity c g e f

/-- G4. Independence of the admissible ground for potential transfer. -/
theorem Network.potentialTransferMatrix_ground_independent
    (G : Network V E) (c : E → ℝ) (g k : V)
    (hc : ∀ i : E, 0 < c i)
    (hg : ∀ v : V, G.Reaches v g)
    (hk : ∀ v : V, G.Reaches v k) :
    G.potentialTransferMatrix c g = G.potentialTransferMatrix c k := by
  ext f e
  rw [G.potentialTransferMatrix_apply, G.potentialTransferMatrix_apply]
  exact G.weightedPotentialTransfer_ground_independent c g k e f hc hg hk

/-- G4. Independence of the admissible ground for current transfer. -/
theorem Network.currentTransferMatrix_ground_independent
    [DecidableEq E]
    (G : Network V E) (c : E → ℝ) (g k : V)
    (hc : ∀ i : E, 0 < c i)
    (hg : ∀ v : V, G.Reaches v g)
    (hk : ∀ v : V, G.Reaches v k) :
    G.currentTransferMatrix c g = G.currentTransferMatrix c k := by
  ext f e
  rw [G.currentTransferMatrix_eq_weightedCurrentTransfer,
    G.currentTransferMatrix_eq_weightedCurrentTransfer]
  exact G.weightedCurrentTransfer_ground_independent c g k e f hc hg hk

end RealTransfer

end Theorie.Reseaux

namespace Theorie.Reseaux

section Reorientation

variable {V E K : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [Field K]

/-- G5. Diagonal signs associated with an edge reorientation. -/
def transferOrientationSign (m : E → Bool) : Matrix E E K :=
  Matrix.diagonal (fun e => if m e then -1 else 1)

omit [Fintype E] in
theorem transferOrientationSign_transpose (m : E → Bool) :
    (transferOrientationSign (K := K) m)ᵀ = transferOrientationSign m := by
  simp [transferOrientationSign]

theorem transferOrientationSign_sq (m : E → Bool) :
    transferOrientationSign (K := K) m * transferOrientationSign m = 1 := by
  unfold transferOrientationSign
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    cases hm : m i <;> simp [hm]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

omit [Fintype V] [DecidableEq V] in
theorem Network.reducedIncidence_reorient_eq_mul_sign
    (G : Network V E) (g : V) (m : E → Bool) :
    (G.reorient m).reducedIncidence {g} K =
      G.reducedIncidence {g} K * transferOrientationSign m := by
  ext v e
  rw [transferOrientationSign, Matrix.mul_diagonal]
  change (G.reorient m).incidence K v.val e =
    G.incidence K v.val e * (if m e then -1 else 1)
  rw [G.reorient_incidence]
  cases m e <;> simp

/-- G5. Signed diagonal conjugation of potential transfer. -/
theorem Network.potentialTransferMatrix_reorient
    (G : Network V E) (c : E → K) (g : V) (m : E → Bool) :
    (G.reorient m).potentialTransferMatrix c g =
      transferOrientationSign m * G.potentialTransferMatrix c g *
        transferOrientationSign m := by
  unfold Network.potentialTransferMatrix
  rw [G.reducedIncidence_reorient_eq_mul_sign, Matrix.transpose_mul,
    transferOrientationSign_transpose, G.weightedReducedLaplacian_reorient]
  simp only [Matrix.mul_assoc]

/-- G5. Signed diagonal conjugation of physical current transfer. -/
theorem Network.currentTransferMatrix_reorient
    (G : Network V E) (c : E → K) (g : V) (m : E → Bool) :
    (G.reorient m).currentTransferMatrix c g =
      transferOrientationSign m * G.currentTransferMatrix c g *
        transferOrientationSign m := by
  simp only [Network.currentTransferMatrix_eq_diagonal_mul,
    Network.potentialTransferMatrix_reorient]
  have h : Matrix.diagonal c * transferOrientationSign (K := K) m =
      transferOrientationSign m * Matrix.diagonal c := by
    simp only [transferOrientationSign, Matrix.diagonal_mul_diagonal]
    congr 1
    funext e
    exact mul_comm _ _
  simp only [← Matrix.mul_assoc]
  rw [h]

end Reorientation

#print axioms Theorie.Reseaux.Network.potentialTransferMatrix
#print axioms Theorie.Reseaux.Network.currentTransferMatrix
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_eq_diagonal_mul
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_apply
#print axioms Theorie.Reseaux.Network.potentialTransferMatrix_apply
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_eq_weightedCurrentTransfer
#print axioms Theorie.Reseaux.Network.potentialTransferMatrix_transpose
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_reciprocity
#print axioms Theorie.Reseaux.Network.potentialTransferMatrix_ground_independent
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_ground_independent
#print axioms Theorie.Reseaux.transferOrientationSign
#print axioms Theorie.Reseaux.transferOrientationSign_transpose
#print axioms Theorie.Reseaux.transferOrientationSign_sq
#print axioms Theorie.Reseaux.Network.reducedIncidence_reorient_eq_mul_sign
#print axioms Theorie.Reseaux.Network.potentialTransferMatrix_reorient
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_reorient

end Theorie.Reseaux
