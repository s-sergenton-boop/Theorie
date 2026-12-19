import Fondations.DiagonalDeterminant
import Reseaux.WeightedMatrixTree

/-! # Weighted matrix-forest theorem — IX.J.2 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E R : Type*} [Fintype V]
variable [Fintype E] [DecidableEq E]

section ForestSum

variable [CommSemiring R]

/-- F1. Sum over all rooted spanning forests with edge and root weights. -/
noncomputable def Network.weightedAllRootedForestSum (G : Network V E)
    (c : E → R) (z : V → R) : R :=
  ∑ S : Finset V, G.weightedRootedForestSum S c * (∏ v ∈ S, z v)

/-- Explicit expansion over root sets and admissible edge sets. -/
theorem Network.weightedAllRootedForestSum_eq_sum (G : Network V E)
    (c : E → R) (z : V → R) :
    G.weightedAllRootedForestSum c z =
      ∑ S : Finset V, ∑ A ∈ G.rootedSpanningForests S,
        edgeSetWeight c A * (∏ v ∈ S, z v) := by
  unfold Network.weightedAllRootedForestSum Network.weightedRootedForestSum
  simp only [Finset.sum_mul]

/-- Compatibility with change of coefficient semiring. -/
theorem Network.weightedAllRootedForestSum_map {T : Type*} [CommSemiring T]
    (G : Network V E) (f : R →+* T) (c : E → R) (z : V → R) :
    f (G.weightedAllRootedForestSum c z) =
      G.weightedAllRootedForestSum (fun e => f (c e)) (fun v => f (z v)) := by
  simp only [Network.weightedAllRootedForestSum, map_sum, map_mul, map_prod,
    Network.weightedRootedForestSum_map]

end ForestSum

section Determinants

variable [DecidableEq V] [CommRing R]

/-- F3. Weighted matrix-forest theorem with independent root weights. -/
theorem Network.weightedLaplacian_add_diagonal_det_eq_allRootedForestSum
    (G : Network V E) (c : E → R) (z : V → R) :
    (G.weightedLaplacian c + Matrix.diagonal z).det =
      G.weightedAllRootedForestSum c z := by
  rw [Theorie.det_add_diagonal_eq_sum_principalMinors]
  unfold Network.weightedAllRootedForestSum
  apply Finset.sum_congr rfl
  intro S _
  change (G.weightedReducedLaplacian S c).det * (∏ v ∈ S, z v) = _
  rw [G.weightedReducedLaplacian_det_eq_rootedForestSum]

/-- F5. Unit root weights give the determinant of identity plus Laplacian. -/
theorem Network.one_add_weightedLaplacian_det_eq_sum_rootedForestSums
    (G : Network V E) (c : E → R) :
    (1 + G.weightedLaplacian c).det =
      ∑ S : Finset V, G.weightedRootedForestSum S c := by
  rw [add_comm, ← Matrix.diagonal_one,
    G.weightedLaplacian_add_diagonal_det_eq_allRootedForestSum]
  simp [Network.weightedAllRootedForestSum]

end Determinants

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedAllRootedForestSum
#print axioms Theorie.Reseaux.Network.weightedAllRootedForestSum_eq_sum
#print axioms Theorie.Reseaux.Network.weightedAllRootedForestSum_map
#print axioms Theorie.Reseaux.Network.weightedLaplacian_add_diagonal_det_eq_allRootedForestSum
#print axioms Theorie.Reseaux.Network.one_add_weightedLaplacian_det_eq_sum_rootedForestSums
