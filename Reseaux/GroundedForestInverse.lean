import Fondations.GroundedMinorCoordinates
import Reseaux.DoubleRootedForestPairSigns
import Reseaux.WeightedTransferForms

/-! # Grounded cofactors and totalized forest inverse -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {E R : Type*}
/-- E1. The grounded determinant is the weighted spanning-tree sum, as a consequence of the all-minors theorem. -/
theorem Network.groundedDet_eq_spanningTreeSum_of_allMinors
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin n) E) (g : Fin n) (c : E → R) :
    (G.weightedReducedLaplacian {g} c).det = G.weightedSpanningTreeSum g c := by
  rw [G.weightedReducedLaplacian_det_eq_rootedForestSum_of_allMinors {g} c,
    G.weightedSpanningTreeSum_eq_rootedForestSum g c]

#print axioms Network.groundedDet_eq_spanningTreeSum_of_allMinors


/-- E1. Grounded cofactors are unsigned weighted sums of double-rooted forests. -/
theorem Network.groundedCofactor_eq_doubleRootedForestSum
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (g : Fin (n + 2))
    (a b : Fin (n + 1)) (c : E → R) :
    (-1 : R) ^ (a.val + b.val) *
      (((G.weightedLaplacian c).submatrix g.succAbove g.succAbove).submatrix
        a.succAbove b.succAbove).det =
      ∑ S ∈ G.doubleRootedSpanningForests {g, g.succAbove a} {g, g.succAbove b},
        edgeSetWeight c S := by
  classical
  let P : Finset (Fin (n + 2)) := {g, g.succAbove a}
  let Q : Finset (Fin (n + 2)) := {g, g.succAbove b}
  have hp : P.card = 2 := rootPair_card g _ (Fin.succAbove_ne g a)
  have hq : Q.card = 2 := rootPair_card g _ (Fin.succAbove_ne g b)
  have hpc : Pᶜ.card = n := groundedRootPair_complement_card g a
  have hqc : Qᶜ.card = n := groundedRootPair_complement_card g b
  rw [submatrix_grounded_eq_orderedDeletedMinor_pair,
    G.orderedDeletedMinor_weightedLaplacian_det_eq_signedForestSum P Q hp hq hpc hqc c,
    G.signedDoubleRootedForestSum_eq_sum_forests P Q (hq.trans hp.symm) hpc c,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hf := (G.mem_doubleRootedSpanningForests P Q S).mp hS
  rw [G.doubleRootedForestCoefficient_eq_sign P Q (hq.trans hp.symm) S hf]
  have hs : (deletedPositionSign P Q : R) *
      ((Equiv.Perm.sign ((G.restrictEdges S).rootCorrespondencePerm P Q hf
        (hq.trans hp.symm)) : ℤ) : R) = (-1 : R) ^ (a.val + b.val) := by
    have hz := congrArg (fun z : ℤ => (z : R)) ((G.restrictEdges S).groundedRootPair_sign_compensation g a b hf)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hz
  rw [← mul_assoc (deletedPositionSign P Q : R), hs, ← mul_assoc,
    ← pow_two, negOne_pow_sq_eq_one, one_mul]

#print axioms Network.groundedCofactor_eq_doubleRootedForestSum


/-- E2. Entries of the grounded adjugate are weighted double-rooted forest sums. -/
theorem Network.groundedAdjugate_apply_eq_doubleRootedForestSum
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (g : Fin (n + 2))
    (a b : Fin (n + 1)) (c : E → R) :
    Matrix.adjugate ((G.weightedLaplacian c).submatrix g.succAbove g.succAbove) a b =
      ∑ S ∈ G.doubleRootedSpanningForests {g, g.succAbove b} {g, g.succAbove a},
        edgeSetWeight c S := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact G.groundedCofactor_eq_doubleRootedForestSum g b a c

#print axioms Network.groundedAdjugate_apply_eq_doubleRootedForestSum


/-- E2. The determinant in canonical grounded coordinates is the spanning-tree sum. -/
theorem Network.groundedSubmatrix_det_eq_spanningTreeSum
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 1)) E) (g : Fin (n + 1)) (c : E → R) :
    ((G.weightedLaplacian c).submatrix g.succAbove g.succAbove).det =
      G.weightedSpanningTreeSum g c := by
  have h : ({g} : Finset (Fin (n + 1)))ᶜ.card = n := by
    rw [rootComplement_card_fin]
    simp
  rw [submatrix_grounded_eq_orderedDeletedMinor_singleton _ g h,
    G.orderedDeletedMinor_self_det_eq_reducedLaplacian_det {g} h c]
  exact G.groundedDet_eq_spanningTreeSum_of_allMinors g c

#print axioms Network.groundedSubmatrix_det_eq_spanningTreeSum


/-- E2. Grounded matrix invertibility is equivalent to the tree sum being a unit. -/
theorem Network.groundedSubmatrix_isUnit_iff_spanningTreeSum
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 1)) E) (g : Fin (n + 1)) (c : E → R) :
    IsUnit ((G.weightedLaplacian c).submatrix g.succAbove g.succAbove) ↔
      IsUnit (G.weightedSpanningTreeSum g c) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    G.groundedSubmatrix_det_eq_spanningTreeSum g c]

/-- E2. Forest expansion of the totalized grounded matrix inverse over a commutative ring. -/
theorem Network.groundedSubmatrix_inv_apply_eq_doubleRootedForestSum
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (g : Fin (n + 2))
    (a b : Fin (n + 1)) (c : E → R) :
    ((G.weightedLaplacian c).submatrix g.succAbove g.succAbove)⁻¹ a b =
      Ring.inverse (G.weightedSpanningTreeSum g c) *
        ∑ S ∈ G.doubleRootedSpanningForests {g, g.succAbove b} {g, g.succAbove a},
          edgeSetWeight c S := by
  rw [Matrix.inv_def, G.groundedSubmatrix_det_eq_spanningTreeSum g c,
    Matrix.smul_apply, smul_eq_mul,
    G.groundedAdjugate_apply_eq_doubleRootedForestSum g a b c]

#print axioms Network.groundedSubmatrix_isUnit_iff_spanningTreeSum
#print axioms Network.groundedSubmatrix_inv_apply_eq_doubleRootedForestSum


/-- The canonical grounded coordinates enumerate the interior vertex subtype. -/
theorem Network.groundedSubmatrix_eq_reducedLaplacian_submatrix
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 1)) E) (g : Fin (n + 1))
    (h : ({g} : Finset (Fin (n + 1)))ᶜ.card = n) (c : E → R) :
    (G.weightedLaplacian c).submatrix g.succAbove g.succAbove =
      (G.weightedReducedLaplacian {g} c).submatrix
        (orderedComplementEquiv {g} h) (orderedComplementEquiv {g} h) := by
  rw [submatrix_grounded_eq_orderedDeletedMinor_singleton _ g h]
  exact G.orderedDeletedMinor_self_eq_reducedLaplacian_submatrix {g} h c

#print axioms Network.groundedSubmatrix_eq_reducedLaplacian_submatrix


/-- E2. Forest expansion in the canonical interior vertex subtype. -/
theorem Network.weightedReducedLaplacian_inv_apply_eq_doubleRootedForestSum
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (g : Fin (n + 2))
    (i j : {v : Fin (n + 2) // v ∉ ({g} : Finset (Fin (n + 2)))})
    (c : E → R) :
    (G.weightedReducedLaplacian {g} c)⁻¹ i j =
      Ring.inverse (G.weightedSpanningTreeSum g c) *
        ∑ S ∈ G.doubleRootedSpanningForests {g, j.val} {g, i.val},
          edgeSetWeight c S := by
  have h : ({g} : Finset (Fin (n + 2)))ᶜ.card = n + 1 := by
    rw [rootComplement_card_fin]
    simp
  let e := orderedComplementEquiv {g} h
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  have hm := G.groundedSubmatrix_inv_apply_eq_doubleRootedForestSum g a b c
  rw [G.groundedSubmatrix_eq_reducedLaplacian_submatrix g h c,
    Matrix.inv_submatrix_equiv] at hm
  have he (t : Fin (n + 1)) : (e t).val = g.succAbove t := by
    change (orderedComplementEquiv {g} h t).val = _
    rw [orderedComplementEquiv_val, Finset.orderEmbOfFin_compl_singleton_apply]
    rfl
  rw [he a, he b]
  exact hm

/-- E2. Invertibility of the canonical grounded Laplacian. -/
theorem Network.weightedReducedLaplacian_singleton_isUnit_iff_spanningTreeSum
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin n) E) (g : Fin n) (c : E → R) :
    IsUnit (G.weightedReducedLaplacian {g} c) ↔
      IsUnit (G.weightedSpanningTreeSum g c) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    G.groundedDet_eq_spanningTreeSum_of_allMinors g c]

#print axioms Network.weightedReducedLaplacian_inv_apply_eq_doubleRootedForestSum
#print axioms Network.weightedReducedLaplacian_singleton_isUnit_iff_spanningTreeSum


/-- E2. Over a field, grounded invertibility is equivalent to a nonzero tree sum. -/
theorem Network.weightedReducedLaplacian_singleton_isUnit_iff_treeSum_ne_zero
    [Fintype E] [DecidableEq E] [Field R] {n : ℕ}
    (G : Network (Fin n) E) (g : Fin n) (c : E → R) :
    IsUnit (G.weightedReducedLaplacian {g} c) ↔
      G.weightedSpanningTreeSum g c ≠ 0 := by
  rw [G.weightedReducedLaplacian_singleton_isUnit_iff_spanningTreeSum g c,
    isUnit_iff_ne_zero]

/-- E2. Grounded inverse entries as forest-to-tree ratios over a field. -/
theorem Network.weightedReducedLaplacian_inv_apply_eq_forestRatio
    [Fintype E] [DecidableEq E] [Field R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (g : Fin (n + 2))
    (i j : {v : Fin (n + 2) // v ∉ ({g} : Finset (Fin (n + 2)))})
    (c : E → R) :
    (G.weightedReducedLaplacian {g} c)⁻¹ i j =
      (∑ S ∈ G.doubleRootedSpanningForests {g, j.val} {g, i.val},
        edgeSetWeight c S) / G.weightedSpanningTreeSum g c := by
  rw [G.weightedReducedLaplacian_inv_apply_eq_doubleRootedForestSum g i j c,
    Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

#print axioms Network.weightedReducedLaplacian_singleton_isUnit_iff_treeSum_ne_zero
#print axioms Network.weightedReducedLaplacian_inv_apply_eq_forestRatio



end Theorie.Reseaux
