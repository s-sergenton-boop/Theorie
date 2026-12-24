import Reseaux.DoubleRootedForestPairSigns

/-! # Common-root all-minors certificate -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux
/-- F2. A network with one isolated common root and one edge. -/
def chaikenCommonRootNetwork : Network (Fin 3) Unit where
  tail _ := 1
  head _ := 2

/-- F2. The full edge set is rooted at both prescribed root pairs. -/
theorem chaikenCommonRoot_full_doubleRooted :
    (chaikenCommonRootNetwork.restrictEdges (Finset.univ : Finset Unit)).IsDoubleRootedForest
      ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) := by
  classical
  let G := chaikenCommonRootNetwork.restrictEdges (Finset.univ : Finset Unit)
  have he : G.Reaches (1 : Fin 3) 2 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨(), Finset.mem_univ _⟩, rfl, rfl⟩
  have hrev := G.reaches_reverse_path he
  change G.IsDoubleRootedForest {0, 1} {0, 2}
  rw [Network.isDoubleRootedForest_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact ⟨0, by decide, Relation.ReflTransGen.refl⟩
    · exact ⟨1, by decide, Relation.ReflTransGen.refl⟩
    · exact ⟨1, by decide, hrev⟩
  · intro v
    fin_cases v
    · exact ⟨0, by decide, Relation.ReflTransGen.refl⟩
    · exact ⟨2, by decide, he⟩
    · exact ⟨2, by decide, Relation.ReflTransGen.refl⟩
  · decide
  · decide

#print axioms chaikenCommonRootNetwork
#print axioms chaikenCommonRoot_full_doubleRooted


/-- F2. The full edge set is the unique admissible forest. -/
theorem chaikenCommonRoot_doubleRootedSpanningForests :
    chaikenCommonRootNetwork.doubleRootedSpanningForests
      ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) =
      {Finset.univ} := by
  classical
  ext S
  simp only [Finset.mem_singleton]
  constructor
  · intro hS
    have hc := (chaikenCommonRootNetwork.card_of_mem_doubleRootedSpanningForests _ _ S hS).1
    have hn : Fintype.card {v : Fin 3 // v ∉ ({0, 1} : Finset (Fin 3))} = 1 := by decide
    rw [hn] at hc
    apply Finset.eq_univ_of_card
    simpa using hc
  · intro hS
    subst S
    exact (chaikenCommonRootNetwork.mem_doubleRootedSpanningForests _ _ _).mpr
      chaikenCommonRoot_full_doubleRooted

/-- F2. The common root is fixed by the matching. -/
theorem chaikenCommonRoot_matching_common :
    (chaikenCommonRootNetwork.restrictEdges (Finset.univ : Finset Unit)).rootCorrespondence
      ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3))
      chaikenCommonRoot_full_doubleRooted ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  apply Network.rootCorrespondence_common

/-- F2. The remaining root is matched to the remaining target root. -/
theorem chaikenCommonRoot_matching_other :
    (chaikenCommonRootNetwork.restrictEdges (Finset.univ : Finset Unit)).rootCorrespondence
      ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3))
      chaikenCommonRoot_full_doubleRooted ⟨1, by decide⟩ = ⟨2, by decide⟩ := by
  exact Network.rootCorrespondence_pair_other _ 0 1 2 (by decide) _

#print axioms chaikenCommonRoot_doubleRootedSpanningForests
#print axioms chaikenCommonRoot_matching_common
#print axioms chaikenCommonRoot_matching_other


/-- F2. The matching of the two ordered root pairs has positive sign. -/
theorem chaikenCommonRoot_matchingSign :
    Equiv.Perm.sign
      ((chaikenCommonRootNetwork.restrictEdges (Finset.univ : Finset Unit)).rootCorrespondencePerm
        ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3))
        chaikenCommonRoot_full_doubleRooted (by decide)) = 1 := by
  apply Units.ext
  have h := (chaikenCommonRootNetwork.restrictEdges (Finset.univ : Finset Unit)).rootCorrespondencePerm_pair_sign (0 : Fin 3) 1 2 (by decide) (by decide) chaikenCommonRoot_full_doubleRooted
  have ho : ((0 : Fin 3) < 1 ↔ (0 : Fin 3) < 2) := by decide
  rw [ite_eq_left ho] at h
  exact h

/-- F2. The deleted-position sign is negative. -/
theorem chaikenCommonRoot_deletedPositionSign :
    deletedPositionSign ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) = -1 := by
  norm_num [deletedPositionSign, Finset.sum_insert]

/-- F2. The unsigned forest contribution is the unique edge weight. -/
theorem chaikenCommonRoot_unsignedForestSum {R : Type*} [CommRing R]
    (c : R) :
    (∑ S ∈ chaikenCommonRootNetwork.doubleRootedSpanningForests
      ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)),
      edgeSetWeight (fun _ => c) S) = c := by
  classical
  rw [chaikenCommonRoot_doubleRootedSpanningForests]
  simp [edgeSetWeight]

#print axioms chaikenCommonRoot_matchingSign
#print axioms chaikenCommonRoot_deletedPositionSign
#print axioms chaikenCommonRoot_unsignedForestSum


/-- F2. The remaining off-diagonal Laplacian entry is the negative edge weight. -/
theorem chaikenCommonRoot_laplacian_offDiagonal {R : Type*} [CommRing R]
    (c : R) :
    chaikenCommonRootNetwork.weightedLaplacian (fun _ => c) 2 1 = -c := by
  classical
  rw [Network.weightedLaplacian_apply]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [Network.incidence, chaikenCommonRootNetwork, h12, h21]

/-- F2. Direct computation of the nonprincipal minor with a common root. -/
theorem chaikenCommonRoot_deletedMinor {R : Type*} [CommRing R]
    (c : R) :
    (orderedDeletedMinor
      (chaikenCommonRootNetwork.weightedLaplacian (fun _ => c))
      ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3))
      (k := 1) (by decide) (by decide)).det = -c := by
  classical
  rw [Matrix.det_fin_one]
  unfold orderedDeletedMinor
  change chaikenCommonRootNetwork.weightedLaplacian (fun _ => c) (({0, 1} : Finset (Fin 3))ᶜ.orderEmbOfFin (by decide : ({0, 1} : Finset (Fin 3))ᶜ.card = 1) 0) (({0, 2} : Finset (Fin 3))ᶜ.orderEmbOfFin (by decide : ({0, 2} : Finset (Fin 3))ᶜ.card = 1) 0) = -c
  have hr : ({0, 1} : Finset (Fin 3))ᶜ.orderEmbOfFin (by decide : ({0, 1} : Finset (Fin 3))ᶜ.card = 1) 0 = 2 := by
    have hm := Finset.orderEmbOfFin_mem ({0, 1} : Finset (Fin 3))ᶜ (by decide : ({0, 1} : Finset (Fin 3))ᶜ.card = 1) (0 : Fin 1)
    generalize he : ({0, 1} : Finset (Fin 3))ᶜ.orderEmbOfFin (by decide : ({0, 1} : Finset (Fin 3))ᶜ.card = 1) 0 = x at hm ⊢
    fin_cases x <;> simp_all
  have hq : ({0, 2} : Finset (Fin 3))ᶜ.orderEmbOfFin (by decide : ({0, 2} : Finset (Fin 3))ᶜ.card = 1) 0 = 1 := by
    have hm := Finset.orderEmbOfFin_mem ({0, 2} : Finset (Fin 3))ᶜ (by decide : ({0, 2} : Finset (Fin 3))ᶜ.card = 1) (0 : Fin 1)
    generalize he : ({0, 2} : Finset (Fin 3))ᶜ.orderEmbOfFin (by decide : ({0, 2} : Finset (Fin 3))ᶜ.card = 1) 0 = x at hm ⊢
    fin_cases x <;> simp_all
  rw [hr, hq]
  exact chaikenCommonRoot_laplacian_offDiagonal c

#print axioms chaikenCommonRoot_laplacian_offDiagonal
#print axioms chaikenCommonRoot_deletedMinor


/-- F2. The signed forest sum for the common-root example equals the edge weight. -/
theorem chaikenCommonRoot_signedForestSum {R : Type*} [CommRing R]
    (c : R) :
    chaikenCommonRootNetwork.signedDoubleRootedForestSum
      ({0, 1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) (by decide) 1
      (fun _ => c) = c := by
  classical
  rw [chaikenCommonRootNetwork.signedDoubleRootedForestSum_eq_signedMinor
    _ _ _ (by decide) (by decide)]
  rw [chaikenCommonRoot_deletedPositionSign, chaikenCommonRoot_deletedMinor]
  push_cast
  ring

#print axioms chaikenCommonRoot_signedForestSum

end Theorie.Reseaux
