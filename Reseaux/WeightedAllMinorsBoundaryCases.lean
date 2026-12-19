import Reseaux.WeightedAllMinorsCompatibility
import Reseaux.WeightedForestBoundaryCases

/-! # Boundary cases of the weighted all-minors theorem -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux
/-- F4. The signed forest sum vanishes when no admissible forest exists. -/
theorem Network.signedDoubleRootedForestSum_eq_zero_of_empty
    {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    {n m : ℕ} (G : Network (Fin n) E)
    (P Q : Finset (Fin n)) (hc : Q.card = P.card)
    (hp : Pᶜ.card = m) (c : E → R)
    (h : G.doubleRootedSpanningForests P Q = ∅) :
    G.signedDoubleRootedForestSum P Q hc m c = 0 := by
  classical
  rw [G.signedDoubleRootedForestSum_eq_sum_forests P Q hc hp c, h]
  simp

/-- F4. A Laplacian minor vanishes when its admissible forest family is empty. -/
theorem Network.orderedDeletedMinor_det_eq_zero_of_empty_doubleRootedForests
    {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    {n m : ℕ} (G : Network (Fin n) E)
    (P Q : Finset (Fin n)) (hc : Q.card = P.card)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m) (c : E → R)
    (h : G.doubleRootedSpanningForests P Q = ∅) :
    (orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq).det = 0 := by
  classical
  have hz := G.signedDoubleRootedForestSum_eq_zero_of_empty P Q hc hp c h
  rw [G.signedDoubleRootedForestSum_eq_signedMinor P Q hc hp hq c] at hz
  have hs : (deletedPositionSign P Q : R) ^ 2 = 1 := deletedPositionSign_sq_ring P Q
  calc
    _ = (deletedPositionSign P Q : R) ^ 2 *
        (orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq).det := by rw [hs, one_mul]
    _ = (deletedPositionSign P Q : R) *
        ((deletedPositionSign P Q : R) *
          (orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq).det) := by ring
    _ = 0 := by rw [hz, mul_zero]

#print axioms Network.signedDoubleRootedForestSum_eq_zero_of_empty
#print axioms Network.orderedDeletedMinor_det_eq_zero_of_empty_doubleRootedForests


/-- F5. With all vertices rooted, the empty forest is the unique admissible forest. -/
theorem Network.doubleRootedSpanningForests_fullBoundary
    {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (G : Network (Fin n) E) :
    G.doubleRootedSpanningForests Finset.univ Finset.univ = {∅} := by
  rw [G.doubleRootedSpanningForests_self, G.rootedSpanningForests_fullBoundary]

/-- F5. The signed forest sum with all vertices rooted is one. -/
theorem Network.signedDoubleRootedForestSum_fullBoundary
    {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    {n : ℕ} (G : Network (Fin n) E) (c : E → R) :
    G.signedDoubleRootedForestSum Finset.univ Finset.univ rfl 0 c = 1 := by
  have hp : (Finset.univ : Finset (Fin n))ᶜ.card = 0 := by simp
  rw [G.signedDoubleRootedForestSum_self Finset.univ hp c,
    G.weightedRootedForestSum_fullBoundary]

/-- F5. Deleting all rows and columns gives determinant one. -/
theorem Network.orderedDeletedMinor_det_fullBoundary
    {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    {n : ℕ} (G : Network (Fin n) E) (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c)
      Finset.univ Finset.univ (k := 0) (by simp) (by simp)).det = 1 := by
  rw [G.orderedDeletedMinor_self_det_eq_reducedLaplacian_det Finset.univ (by simp) c,
    G.weightedReducedLaplacian_det_eq_rootedForestSum_of_allMinors,
    G.weightedRootedForestSum_fullBoundary]

#print axioms Network.doubleRootedSpanningForests_fullBoundary
#print axioms Network.signedDoubleRootedForestSum_fullBoundary
#print axioms Network.orderedDeletedMinor_det_fullBoundary


/-- F5. A nonempty vertex set without roots has no admissible forest. -/
theorem Network.doubleRootedSpanningForests_emptyBoundary
    {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    [Nonempty (Fin n)] (G : Network (Fin n) E) :
    G.doubleRootedSpanningForests ∅ ∅ = ∅ := by
  rw [G.doubleRootedSpanningForests_self, G.rootedSpanningForests_emptyBoundary]

/-- F5. The signed forest sum without roots on a nonempty vertex set is zero. -/
theorem Network.signedDoubleRootedForestSum_emptyBoundary
    {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    {n : ℕ} [Nonempty (Fin n)] (G : Network (Fin n) E) (c : E → R) :
    G.signedDoubleRootedForestSum ∅ ∅ rfl n c = 0 := by
  have hp : (∅ : Finset (Fin n))ᶜ.card = n := by simp
  rw [G.signedDoubleRootedForestSum_self ∅ hp c,
    G.weightedRootedForestSum_emptyBoundary]

/-- F5. The full Laplacian minor on a nonempty vertex set has determinant zero. -/
theorem Network.orderedDeletedMinor_det_emptyBoundary
    {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    {n : ℕ} [Nonempty (Fin n)] (G : Network (Fin n) E) (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c)
      ∅ ∅ (k := n) (by simp) (by simp)).det = 0 := by
  rw [G.orderedDeletedMinor_self_det_eq_reducedLaplacian_det ∅ (by simp) c,
    G.weightedReducedLaplacian_det_eq_rootedForestSum_of_allMinors,
    G.weightedRootedForestSum_emptyBoundary]

#print axioms Network.doubleRootedSpanningForests_emptyBoundary
#print axioms Network.signedDoubleRootedForestSum_emptyBoundary
#print axioms Network.orderedDeletedMinor_det_emptyBoundary


/-- F5. On the empty vertex set the empty forest is uniquely admissible. -/
theorem Network.doubleRootedSpanningForests_emptyVertices
    {E : Type*} [Fintype E] [DecidableEq E]
    (G : Network (Fin 0) E) :
    G.doubleRootedSpanningForests ∅ ∅ = {∅} := by
  have h : (∅ : Finset (Fin 0)) = Finset.univ := by decide
  rw [h, G.doubleRootedSpanningForests_fullBoundary]

/-- F5. The signed forest sum on the empty vertex set is one. -/
theorem Network.signedDoubleRootedForestSum_emptyVertices
    {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network (Fin 0) E) (c : E → R) :
    G.signedDoubleRootedForestSum ∅ ∅ rfl 0 c = 1 := by
  have hp : (∅ : Finset (Fin 0))ᶜ.card = 0 := by decide
  rw [G.signedDoubleRootedForestSum_self ∅ hp c,
    G.weightedRootedForestSum_emptyVertices]

/-- F5. The Laplacian determinant of the empty network is one. -/
theorem Network.orderedDeletedMinor_det_emptyVertices
    {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network (Fin 0) E) (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c)
      ∅ ∅ (k := 0) (by decide) (by decide)).det = 1 := by
  rw [G.orderedDeletedMinor_self_det_eq_reducedLaplacian_det ∅ (by decide) c,
    G.weightedReducedLaplacian_det_eq_rootedForestSum_of_allMinors,
    G.weightedRootedForestSum_emptyVertices]

#print axioms Network.doubleRootedSpanningForests_emptyVertices
#print axioms Network.signedDoubleRootedForestSum_emptyVertices
#print axioms Network.orderedDeletedMinor_det_emptyVertices

end Theorie.Reseaux
