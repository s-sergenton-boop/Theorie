import Reseaux.WeightedAllMinorsCompatibility

/-! # Single-edge all-minors certificate -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux
/-- F1. The numbered network with two vertices and one edge. -/
def chaikenSingleEdgeNetwork : Network (Fin 2) Unit where
  tail _ := 0
  head _ := 1

/-- F1. The off-diagonal weighted Laplacian entry is the negative edge weight. -/
theorem chaikenSingleEdge_laplacian_offDiagonal {R : Type*} [CommRing R]
    (c : R) :
    chaikenSingleEdgeNetwork.weightedLaplacian (fun _ => c) 1 0 = -c := by
  classical
  rw [Network.weightedLaplacian_apply]
  norm_num [Network.incidence, chaikenSingleEdgeNetwork]

/-- F1. The nonprincipal deleted minor has the negative sign. -/
theorem chaikenSingleEdge_deletedMinor {R : Type*} [CommRing R]
    (c : R) :
    (orderedDeletedMinor
      (chaikenSingleEdgeNetwork.weightedLaplacian (fun _ => c))
      ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
      (k := 1) (by decide) (by decide)).det = -c := by
  classical
  rw [Matrix.det_fin_one]
  unfold orderedDeletedMinor
  change chaikenSingleEdgeNetwork.weightedLaplacian (fun _ => c) (({0} : Finset (Fin 2))ᶜ.orderEmbOfFin (by decide : ({0} : Finset (Fin 2))ᶜ.card = 1) 0) (({1} : Finset (Fin 2))ᶜ.orderEmbOfFin (by decide : ({1} : Finset (Fin 2))ᶜ.card = 1) 0) = -c
  have hr : ({0} : Finset (Fin 2))ᶜ.orderEmbOfFin (by decide : ({0} : Finset (Fin 2))ᶜ.card = 1) 0 = 1 := by
    have hm := Finset.orderEmbOfFin_mem ({0} : Finset (Fin 2))ᶜ (by decide : ({0} : Finset (Fin 2))ᶜ.card = 1) (0 : Fin 1)
    generalize he : ({0} : Finset (Fin 2))ᶜ.orderEmbOfFin (by decide : ({0} : Finset (Fin 2))ᶜ.card = 1) 0 = x at hm ⊢
    fin_cases x <;> simp_all
  have hq : ({1} : Finset (Fin 2))ᶜ.orderEmbOfFin (by decide : ({1} : Finset (Fin 2))ᶜ.card = 1) 0 = 0 := by
    have hm := Finset.orderEmbOfFin_mem ({1} : Finset (Fin 2))ᶜ (by decide : ({1} : Finset (Fin 2))ᶜ.card = 1) (0 : Fin 1)
    generalize he : ({1} : Finset (Fin 2))ᶜ.orderEmbOfFin (by decide : ({1} : Finset (Fin 2))ᶜ.card = 1) 0 = x at hm ⊢
    fin_cases x <;> simp_all
  rw [hr, hq]
  exact chaikenSingleEdge_laplacian_offDiagonal c

#print axioms chaikenSingleEdgeNetwork
#print axioms chaikenSingleEdge_laplacian_offDiagonal
#print axioms chaikenSingleEdge_deletedMinor


/-- F1. The unique edge set is a double-rooted spanning forest. -/
theorem chaikenSingleEdge_full_doubleRooted :
    (chaikenSingleEdgeNetwork.restrictEdges (Finset.univ : Finset Unit)).IsDoubleRootedForest
      ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) := by
  classical
  let G := chaikenSingleEdgeNetwork.restrictEdges (Finset.univ : Finset Unit)
  have he : G.Reaches (0 : Fin 2) 1 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨(), Finset.mem_univ _⟩, rfl, rfl⟩
  have hrev := G.reaches_reverse_path he
  change G.IsDoubleRootedForest {0} {1}
  rw [Network.isDoubleRootedForest_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨0, by simp, ?_⟩
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact hrev
  · intro v
    refine ⟨1, by simp, ?_⟩
    fin_cases v
    · exact he
    · exact Relation.ReflTransGen.refl
  · decide
  · decide

/-- F1. The family of admissible forests consists of the full edge set alone. -/
theorem chaikenSingleEdge_doubleRootedSpanningForests :
    chaikenSingleEdgeNetwork.doubleRootedSpanningForests
      ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) =
      {Finset.univ} := by
  classical
  ext S
  simp only [Finset.mem_singleton]
  constructor
  · intro hS
    have hc := (chaikenSingleEdgeNetwork.card_of_mem_doubleRootedSpanningForests _ _ S hS).1
    have hn : Fintype.card {v : Fin 2 // v ∉ ({0} : Finset (Fin 2))} = 1 := by decide
    rw [hn] at hc
    apply Finset.eq_univ_of_card
    simpa using hc
  · intro hS
    subst S
    exact (chaikenSingleEdgeNetwork.mem_doubleRootedSpanningForests _ _ _).mpr
      chaikenSingleEdge_full_doubleRooted

#print axioms chaikenSingleEdge_full_doubleRooted
#print axioms chaikenSingleEdge_doubleRootedSpanningForests


/-- F1. The unsigned forest contribution is the unique edge weight. -/
theorem chaikenSingleEdge_unsignedForestSum {R : Type*} [CommRing R]
    (c : R) :
    (∑ S ∈ chaikenSingleEdgeNetwork.doubleRootedSpanningForests
      ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)),
      edgeSetWeight (fun _ => c) S) = c := by
  classical
  rw [chaikenSingleEdge_doubleRootedSpanningForests]
  simp [edgeSetWeight]

/-- F1. The deleted-position sign is negative. -/
theorem chaikenSingleEdge_deletedPositionSign :
    deletedPositionSign ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) = -1 := by
  norm_num [deletedPositionSign]

/-- F1. Every matching permutation on a singleton has positive sign. -/
theorem chaikenSingleEdge_matchingSign (p : Equiv.Perm (Fin 1)) :
    Equiv.Perm.sign p = 1 := by
  have hp : p = 1 := Subsingleton.elim _ _
  simp [hp]

#print axioms chaikenSingleEdge_unsignedForestSum
#print axioms chaikenSingleEdge_deletedPositionSign
#print axioms chaikenSingleEdge_matchingSign


/-- F1. The signed forest sum has positive matching coefficient. -/
theorem chaikenSingleEdge_signedForestSum {R : Type*} [CommRing R]
    (c : R) :
    chaikenSingleEdgeNetwork.signedDoubleRootedForestSum
      ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) (by decide) 1
      (fun _ => c) = c := by
  classical
  rw [chaikenSingleEdgeNetwork.signedDoubleRootedForestSum_eq_signedMinor
    _ _ _ (by decide) (by decide)]
  rw [chaikenSingleEdge_deletedPositionSign, chaikenSingleEdge_deletedMinor]
  push_cast
  ring

#print axioms chaikenSingleEdge_signedForestSum



end Theorie.Reseaux
