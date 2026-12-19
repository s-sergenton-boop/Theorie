import Reseaux.WeightedAllMinorsBoundaryCases

/-! # Edgeless network all-minors certificate -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux
/-- F4. A disconnected network with two isolated vertices and no edges. -/
def chaikenEdgelessNetwork : Network (Fin 2) (Fin 0) where
  tail e := Fin.elim0 e
  head e := Fin.elim0 e

/-- F4. No admissible forest exists for the two distinct singleton roots. -/
theorem chaikenEdgeless_doubleRootedSpanningForests :
    chaikenEdgelessNetwork.doubleRootedSpanningForests
      ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have hc := (chaikenEdgelessNetwork.card_of_mem_doubleRootedSpanningForests
    ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) S hS).1
  have hcard : Fintype.card {v : Fin 2 // v ∉ ({0} : Finset (Fin 2))} = 1 := by decide
  rw [hcard] at hc
  have hle : S.card ≤ 0 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  rw [hc] at hle
  exact Nat.not_succ_le_zero 0 hle

/-- F4. The corresponding nonprincipal minor vanishes over every commutative ring. -/
theorem chaikenEdgeless_deletedMinor {R : Type*} [CommRing R]
    (c : Fin 0 → R) :
    (orderedDeletedMinor (chaikenEdgelessNetwork.weightedLaplacian c)
      ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
      (k := 1) (by decide) (by decide)).det = 0 := by
  exact chaikenEdgelessNetwork.orderedDeletedMinor_det_eq_zero_of_empty_doubleRootedForests
    _ _ (by decide) (by decide) (by decide) c chaikenEdgeless_doubleRootedSpanningForests

#print axioms chaikenEdgelessNetwork
#print axioms chaikenEdgeless_doubleRootedSpanningForests
#print axioms chaikenEdgeless_deletedMinor


/-- F4. Direct computation of the weighted Laplacian of the edgeless network. -/
theorem chaikenEdgeless_weightedLaplacian_eq_zero {R : Type*} [CommRing R]
    (c : Fin 0 → R) :
    chaikenEdgelessNetwork.weightedLaplacian c = 0 := by
  ext u v
  rw [Network.weightedLaplacian_apply]
  simp

/-- F4. Independent direct computation of the nonprincipal minor. -/
theorem chaikenEdgeless_deletedMinor_direct {R : Type*} [CommRing R]
    (c : Fin 0 → R) :
    (orderedDeletedMinor (chaikenEdgelessNetwork.weightedLaplacian c)
      ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
      (k := 1) (by decide) (by decide)).det = 0 := by
  rw [chaikenEdgeless_weightedLaplacian_eq_zero, Matrix.det_fin_one]
  rfl

/-- F4. The signed forest sum of the edgeless example is empty. -/
theorem chaikenEdgeless_signedForestSum {R : Type*} [CommRing R]
    (c : Fin 0 → R) :
    chaikenEdgelessNetwork.signedDoubleRootedForestSum
      ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
      (by decide) 1 c = 0 := by
  exact chaikenEdgelessNetwork.signedDoubleRootedForestSum_eq_zero_of_empty
    _ _ (by decide) (by decide) c chaikenEdgeless_doubleRootedSpanningForests

#print axioms chaikenEdgeless_weightedLaplacian_eq_zero
#print axioms chaikenEdgeless_deletedMinor_direct
#print axioms chaikenEdgeless_signedForestSum

end Theorie.Reseaux
