import Reseaux.WeightedMatrixTree

/-! # Weighted forest boundary cases — IX.J.2 -/

open scoped BigOperators Matrix
namespace Theorie.Reseaux

section BoundaryCases

variable {V E R : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [CommRing R]


omit [DecidableEq E] in
/-- H5. A full boundary gives an empty reduced determinant. -/
theorem Network.weightedReducedLaplacian_det_fullBoundary
    (G : Network V E) (c : E → R) :
    (G.weightedReducedLaplacian Finset.univ c).det = 1 := by
  classical
  let : IsEmpty {v : V // v ∉ (Finset.univ : Finset V)} :=
    ⟨fun v => v.property (Finset.mem_univ _)⟩
  exact Matrix.det_isEmpty

/-- H5. A full boundary has weighted forest sum one. -/
theorem Network.weightedRootedForestSum_fullBoundary
    (G : Network V E) (c : E → R) :
    G.weightedRootedForestSum Finset.univ c = 1 := by
  rw [← G.weightedReducedLaplacian_det_eq_rootedForestSum]
  exact G.weightedReducedLaplacian_det_fullBoundary c

/-- H5. No vertices and no roots give weighted forest sum one. -/
theorem Network.weightedRootedForestSum_emptyVertices [IsEmpty V]
    (G : Network V E) (c : E → R) :
    G.weightedRootedForestSum ∅ c = 1 := by
  have h : (∅ : Finset V) = Finset.univ := by
    ext v
    exact isEmptyElim v
  rw [h, G.weightedRootedForestSum_fullBoundary]

omit [Fintype V] [DecidableEq V] in
/-- H5. A nonempty vertex set without roots has no rooted spanning forest. -/
theorem Network.rootedSpanningForests_emptyBoundary [Nonempty V]
    (G : Network V E) :
    G.rootedSpanningForests ∅ = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  have hf := (G.mem_rootedSpanningForests ∅ A).mp hA
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨b, hb, _⟩ := hf.1 v
  exact Finset.notMem_empty b hb

omit [Fintype V] [DecidableEq V] in
/-- H5. No roots on a nonempty vertex set give zero weighted forest sum. -/
theorem Network.weightedRootedForestSum_emptyBoundary [Nonempty V]
    (G : Network V E) (c : E → R) :
    G.weightedRootedForestSum ∅ c = 0 := by
  simp [Network.weightedRootedForestSum, G.rootedSpanningForests_emptyBoundary]

/-- H5. On one vertex the weighted tree sum is one, even with loops. -/
theorem Network.weightedSpanningTreeSum_singleVertex [Subsingleton V]
    (G : Network V E) (b : V) (c : E → R) :
    G.weightedSpanningTreeSum b c = 1 := by
  rw [G.weightedSpanningTreeSum_eq_rootedForestSum]
  have h : ({b} : Finset V) = Finset.univ := by
    ext v
    simp [Subsingleton.elim v b]
  rw [h, G.weightedRootedForestSum_fullBoundary]


/-- H5. With every vertex rooted, the empty forest is the unique rooted spanning forest. -/
theorem Network.rootedSpanningForests_fullBoundary
    (G : Network V E) :
    G.rootedSpanningForests Finset.univ = {∅} := by
  classical
  ext A
  rw [Finset.mem_singleton, G.mem_rootedSpanningForests,
    Network.isRootedForest_iff_reachesBoundary_card]
  constructor
  · intro h
    apply Finset.card_eq_zero.mp
    simpa using h.2
  · intro h
    subst A
    constructor
    · intro v
      exact ⟨v, Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    · simp

#print axioms Theorie.Reseaux.Network.rootedSpanningForests_fullBoundary

end BoundaryCases

#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_det_fullBoundary
#print axioms Theorie.Reseaux.Network.weightedRootedForestSum_fullBoundary
#print axioms Theorie.Reseaux.Network.weightedRootedForestSum_emptyVertices
#print axioms Theorie.Reseaux.Network.rootedSpanningForests_emptyBoundary
#print axioms Theorie.Reseaux.Network.weightedRootedForestSum_emptyBoundary
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeSum_singleVertex

end Theorie.Reseaux
