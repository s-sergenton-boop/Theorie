import Reseaux.TransferMatrices
import Reseaux.WeightedMatrixTree
import Fondations.DeterminantPerturbations

/-! # Multiplicative and multivariate perturbations of weighted spanning trees -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E R : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

section Perturbation

variable [CommRing R]

/-- I3. Multiplicative conductance perturbation at the diagonal level. -/
theorem transfer_diagonal_perturbation (c x : E → R) :
    Matrix.diagonal (fun e => c e * (1 + x e)) =
      Matrix.diagonal c + Matrix.diagonal c * Matrix.diagonal x := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [mul_add]
  · simp [hij]

omit [Fintype V] [DecidableEq V] in
/-- I3. Multiplicative perturbation of the grounded weighted Laplacian. -/
theorem Network.weightedReducedLaplacian_multiplicative_perturbation
    (G : Network V E) (c x : E → R) (g : V) :
    G.weightedReducedLaplacian {g} (fun e => c e * (1 + x e)) =
      G.weightedReducedLaplacian {g} c +
        G.reducedIncidence {g} R * Matrix.diagonal c * Matrix.diagonal x *
          (G.reducedIncidence {g} R)ᵀ := by
  rw [G.weightedReducedLaplacian_eq_gram, G.weightedReducedLaplacian_eq_gram,
    transfer_diagonal_perturbation, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

end Perturbation

section Determinant

variable [Field R]

/-- I5. Determinantal perturbation expressed by the physical transfer matrix. -/
theorem Network.weightedReducedLaplacian_det_multiplicative_perturbation
    (G : Network V E) (c x : E → R) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    (G.weightedReducedLaplacian {g} (fun e => c e * (1 + x e))).det =
      (G.weightedReducedLaplacian {g} c).det *
        (1 + Matrix.diagonal x * G.currentTransferMatrix c g).det := by
  rw [G.weightedReducedLaplacian_multiplicative_perturbation]
  let B := G.reducedIncidence {g} R
  let L := G.weightedReducedLaplacian {g} c
  change (L + B * Matrix.diagonal c * Matrix.diagonal x * Bᵀ).det =
    L.det * (1 + Matrix.diagonal x * G.currentTransferMatrix c g).det
  rw [Matrix.det_add_mul (U := B * Matrix.diagonal c * Matrix.diagonal x)
    (V := Bᵀ) h]
  congr 1
  unfold Network.currentTransferMatrix Network.potentialTransferMatrix
  change (1 + Bᵀ * L⁻¹ * (B * Matrix.diagonal c * Matrix.diagonal x)).det =
    (1 + Matrix.diagonal x * (Matrix.diagonal c * (Bᵀ * L⁻¹ * B))).det
  have hd : Matrix.diagonal c * Matrix.diagonal x =
      Matrix.diagonal x * Matrix.diagonal c := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext e
    exact mul_comm _ _
  calc
    _ = (1 + (Bᵀ * L⁻¹ * B) * (Matrix.diagonal c * Matrix.diagonal x)).det := by
      simp only [Matrix.mul_assoc]
    _ = (1 + (Bᵀ * L⁻¹ * B) * (Matrix.diagonal x * Matrix.diagonal c)).det := by rw [hd]
    _ = (1 + (Matrix.diagonal x * Matrix.diagonal c) * (Bᵀ * L⁻¹ * B)).det :=
      Matrix.det_one_add_mul_comm (Bᵀ * L⁻¹ * B) (Matrix.diagonal x * Matrix.diagonal c)
    _ = _ := by rw [Matrix.mul_assoc]

/-- I5. Weighted spanning-tree perturbation at scalar conductances. -/
theorem Network.weightedSpanningTreeSum_multiplicative_perturbation
    (G : Network V E) (c x : E → R) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeSum g (fun e => c e * (1 + x e)) =
      G.weightedSpanningTreeSum g c *
        (1 + Matrix.diagonal x * G.currentTransferMatrix c g).det := by
  rw [← G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum,
    ← G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
  exact G.weightedReducedLaplacian_det_multiplicative_perturbation c x g h

end Determinant

#print axioms Theorie.Reseaux.transfer_diagonal_perturbation
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_multiplicative_perturbation
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_det_multiplicative_perturbation
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeSum_multiplicative_perturbation

end Theorie.Reseaux

namespace Theorie.Reseaux

section RingTransport

variable {V E R S : Type*} [CommRing R] [CommRing S]

/-- J5. Reduced incidence commutes with arbitrary ring homomorphisms. -/
theorem Network.transferReducedIncidence_map
    (G : Network V E) (g : V) (f : R →+* S) :
    (G.reducedIncidence {g} R).map f = G.reducedIncidence {g} S := by
  classical
  ext i j
  change f (G.incidence R i.val j) = G.incidence S i.val j
  exact G.incidence_map f i.val j

/-- J5. Reduced weighted Laplacians commute with ring homomorphisms. -/
theorem Network.transferWeightedReducedLaplacian_map
    [Fintype E] (G : Network V E) (g : V) (c : E → R) (f : R →+* S) :
    (G.weightedReducedLaplacian {g} c).map f =
      G.weightedReducedLaplacian {g} (fun e => f (c e)) := by
  classical
  ext i j
  change f (G.weightedLaplacian c i.val j.val) =
    G.weightedLaplacian (fun e => f (c e)) i.val j.val
  exact congrFun (congrFun (G.weightedLaplacian_map f c) i.val) j.val

end RingTransport

section PolynomialPerturbation

variable {V E R : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [Field R]

/-- I5. Formal multivariate perturbation identity for weighted spanning trees. -/
theorem Network.weightedSpanningTreeSum_polynomial_perturbation
    (G : Network V E) (c : E → R) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeSum g
      (fun e => MvPolynomial.C (c e) * (1 + MvPolynomial.X e)) =
      MvPolynomial.C (G.weightedSpanningTreeSum g c) *
        (1 + Matrix.diagonal MvPolynomial.X *
          (G.currentTransferMatrix c g).map
            (MvPolynomial.C : R →+* MvPolynomial E R)).det := by
  rw [← G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum,
    ← G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
  rw [G.weightedReducedLaplacian_multiplicative_perturbation]
  let B := G.reducedIncidence {g} R
  let L := G.weightedReducedLaplacian {g} c
  let f : R →+* MvPolynomial E R := MvPolynomial.C
  have hi : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  have hp := transfer_det_polynomial_perturbation L L⁻¹ B c hi
  have hb : B.map f = G.reducedIncidence {g} (MvPolynomial E R) :=
    G.transferReducedIncidence_map g f
  have ht : Bᵀ.map f = (B.map f)ᵀ := rfl
  have hd : (Matrix.diagonal c).map f =
      Matrix.diagonal (fun e => f (c e)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [f]
    · simp [f, hij]
  have hl : L.map f = G.weightedReducedLaplacian {g}
      (fun e => f (c e)) := G.transferWeightedReducedLaplacian_map g c f
  change (L.map f + (B * Matrix.diagonal c).map f * Matrix.diagonal MvPolynomial.X * Bᵀ.map f).det = f L.det * (1 + Matrix.diagonal MvPolynomial.X * (G.currentTransferMatrix c g).map f).det at hp
  rw [Matrix.map_mul, ht, hd, hb, hl] at hp
  exact hp


end PolynomialPerturbation

#print axioms Theorie.Reseaux.Network.transferReducedIncidence_map
#print axioms Theorie.Reseaux.Network.transferWeightedReducedLaplacian_map
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeSum_polynomial_perturbation

end Theorie.Reseaux
