import Reseaux.DoubleRootedForestPairSigns

/-! # Independent weighted K4 all-minors certificate -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux
/-- F3. The complete graph on four numbered vertices, with six numbered edges. -/
def chaikenK4Network : Network (Fin 4) (Fin 6) where
  tail := ![0, 0, 0, 1, 1, 2]
  head := ![1, 2, 3, 2, 3, 3]

/-- F3. The forest corresponding to the order-preserving matching. -/
def chaikenK4PositiveForest : Finset (Fin 6) := {1, 4}

/-- F3. The forest corresponding to the transposed matching. -/
def chaikenK4NegativeForest : Finset (Fin 6) := {2, 3}

/-- F3. The two candidate forests are distinct. -/
theorem chaikenK4_forests_ne :
    chaikenK4PositiveForest ≠ chaikenK4NegativeForest := by
  decide

/-- F3. The two candidate forests each contain exactly two edges. -/
theorem chaikenK4_forests_card :
    chaikenK4PositiveForest.card = 2 ∧ chaikenK4NegativeForest.card = 2 := by
  decide

#print axioms chaikenK4Network
#print axioms chaikenK4PositiveForest
#print axioms chaikenK4NegativeForest
#print axioms chaikenK4_forests_ne
#print axioms chaikenK4_forests_card


/-- F3. The order-preserving candidate is a double-rooted spanning forest. -/
theorem chaikenK4PositiveForest_doubleRooted :
    (chaikenK4Network.restrictEdges chaikenK4PositiveForest).IsDoubleRootedForest
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by
  classical
  let G := chaikenK4Network.restrictEdges chaikenK4PositiveForest
  have h02 : G.Reaches (0 : Fin 4) 2 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨1, by decide⟩, rfl, rfl⟩
  have h13 : G.Reaches (1 : Fin 4) 3 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨4, by decide⟩, rfl, rfl⟩
  have h20 := G.reaches_reverse_path h02
  have h31 := G.reaches_reverse_path h13
  change G.IsDoubleRootedForest {0, 1} {2, 3}
  rw [Network.isDoubleRootedForest_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact ⟨0, by decide, Relation.ReflTransGen.refl⟩
    · exact ⟨1, by decide, Relation.ReflTransGen.refl⟩
    · exact ⟨0, by decide, h20⟩
    · exact ⟨1, by decide, h31⟩
  · intro v
    fin_cases v
    · exact ⟨2, by decide, h02⟩
    · exact ⟨3, by decide, h13⟩
    · exact ⟨2, by decide, Relation.ReflTransGen.refl⟩
    · exact ⟨3, by decide, Relation.ReflTransGen.refl⟩
  · decide
  · decide

/-- F3. The positive forest belongs to the admissible forest family. -/
theorem chaikenK4PositiveForest_mem :
    chaikenK4PositiveForest ∈ chaikenK4Network.doubleRootedSpanningForests
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by
  exact (chaikenK4Network.mem_doubleRootedSpanningForests _ _ _).mpr
    chaikenK4PositiveForest_doubleRooted

#print axioms chaikenK4PositiveForest_doubleRooted
#print axioms chaikenK4PositiveForest_mem


/-- F3. The transposed candidate is a double-rooted spanning forest. -/
theorem chaikenK4NegativeForest_doubleRooted :
    (chaikenK4Network.restrictEdges chaikenK4NegativeForest).IsDoubleRootedForest
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by
  classical
  let G := chaikenK4Network.restrictEdges chaikenK4NegativeForest
  have h03 : G.Reaches (0 : Fin 4) 3 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨2, by decide⟩, rfl, rfl⟩
  have h12 : G.Reaches (1 : Fin 4) 2 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨3, by decide⟩, rfl, rfl⟩
  have h30 := G.reaches_reverse_path h03
  have h21 := G.reaches_reverse_path h12
  change G.IsDoubleRootedForest {0, 1} {2, 3}
  rw [Network.isDoubleRootedForest_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact ⟨0, by decide, Relation.ReflTransGen.refl⟩
    · exact ⟨1, by decide, Relation.ReflTransGen.refl⟩
    · exact ⟨1, by decide, h21⟩
    · exact ⟨0, by decide, h30⟩
  · intro v
    fin_cases v
    · exact ⟨3, by decide, h03⟩
    · exact ⟨2, by decide, h12⟩
    · exact ⟨2, by decide, Relation.ReflTransGen.refl⟩
    · exact ⟨3, by decide, Relation.ReflTransGen.refl⟩
  · decide
  · decide

/-- F3. The negative forest belongs to the admissible forest family. -/
theorem chaikenK4NegativeForest_mem :
    chaikenK4NegativeForest ∈ chaikenK4Network.doubleRootedSpanningForests
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) := by
  exact (chaikenK4Network.mem_doubleRootedSpanningForests _ _ _).mpr
    chaikenK4NegativeForest_doubleRooted

#print axioms chaikenK4NegativeForest_doubleRooted
#print axioms chaikenK4NegativeForest_mem


/-- F3. An admissible forest cannot contain an edge joining two roots of the same root set. -/
theorem chaikenK4_doubleRooted_excludes_internalEdges
    (S : Finset (Fin 6))
    (h : (chaikenK4Network.restrictEdges S).IsDoubleRootedForest
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))) :
    (0 : Fin 6) ∉ S ∧ (5 : Fin 6) ∉ S := by
  classical
  constructor
  · intro he
    have hr : (chaikenK4Network.restrictEdges S).Reaches (0 : Fin 4) 1 := by
      apply Relation.ReflTransGen.single
      exact Or.inl ⟨⟨0, he⟩, rfl, rfl⟩
    have heq : (0 : Fin 4) = 1 := h.1.2.1 0 (by decide) 1 (by decide) hr
    exact (by decide : (0 : Fin 4) ≠ 1) heq
  · intro he
    have hr : (chaikenK4Network.restrictEdges S).Reaches (2 : Fin 4) 3 := by
      apply Relation.ReflTransGen.single
      exact Or.inl ⟨⟨5, he⟩, rfl, rfl⟩
    have heq : (2 : Fin 4) = 3 := h.2.2.1 2 (by decide) 3 (by decide) hr
    exact (by decide : (2 : Fin 4) ≠ 3) heq

#print axioms chaikenK4_doubleRooted_excludes_internalEdges


/-- F3. Two cross edges sharing an endpoint cannot belong to an admissible forest. -/
theorem chaikenK4_doubleRooted_excludes_incompatiblePairs
    (S : Finset (Fin 6))
    (h : (chaikenK4Network.restrictEdges S).IsDoubleRootedForest
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))) :
    ¬ ((1 : Fin 6) ∈ S ∧ (2 : Fin 6) ∈ S) ∧
    ¬ ((1 : Fin 6) ∈ S ∧ (3 : Fin 6) ∈ S) ∧
    ¬ ((2 : Fin 6) ∈ S ∧ (4 : Fin 6) ∈ S) ∧
    ¬ ((3 : Fin 6) ∈ S ∧ (4 : Fin 6) ∈ S) := by
  classical
  let G := chaikenK4Network.restrictEdges S
  have h02 (he : (1 : Fin 6) ∈ S) : G.Reaches (0 : Fin 4) 2 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨1, he⟩, rfl, rfl⟩
  have h03 (he : (2 : Fin 6) ∈ S) : G.Reaches (0 : Fin 4) 3 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨2, he⟩, rfl, rfl⟩
  have h12 (he : (3 : Fin 6) ∈ S) : G.Reaches (1 : Fin 4) 2 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨3, he⟩, rfl, rfl⟩
  have h13 (he : (4 : Fin 6) ∈ S) : G.Reaches (1 : Fin 4) 3 := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨4, he⟩, rfl, rfl⟩
  have hn01 : ¬ G.Reaches (0 : Fin 4) 1 := by
    intro hr
    exact (by decide : (0 : Fin 4) ≠ 1) (h.1.2.1 0 (by decide) 1 (by decide) hr)
  have hn23 : ¬ G.Reaches (2 : Fin 4) 3 := by
    intro hr
    exact (by decide : (2 : Fin 4) ≠ 3) (h.2.2.1 2 (by decide) 3 (by decide) hr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨ha, hb⟩
    exact hn23 ((G.reaches_reverse_path (h02 ha)).trans (h03 hb))
  · rintro ⟨ha, hb⟩
    exact hn01 ((h02 ha).trans (G.reaches_reverse_path (h12 hb)))
  · rintro ⟨ha, hb⟩
    exact hn01 ((h03 ha).trans (G.reaches_reverse_path (h13 hb)))
  · rintro ⟨ha, hb⟩
    exact hn23 ((G.reaches_reverse_path (h12 ha)).trans (h13 hb))

#print axioms chaikenK4_doubleRooted_excludes_incompatiblePairs


/-- F3. Finite classification of the edge sets satisfying the necessary constraints. -/
theorem chaikenK4_edgeSet_classification :
    ∀ S : Finset (Fin 6),
      S.card = 2 →
      (0 : Fin 6) ∉ S → (5 : Fin 6) ∉ S →
      ¬ ((1 : Fin 6) ∈ S ∧ (2 : Fin 6) ∈ S) →
      ¬ ((1 : Fin 6) ∈ S ∧ (3 : Fin 6) ∈ S) →
      ¬ ((2 : Fin 6) ∈ S ∧ (4 : Fin 6) ∈ S) →
      ¬ ((3 : Fin 6) ∈ S ∧ (4 : Fin 6) ∈ S) →
      S = chaikenK4PositiveForest ∨ S = chaikenK4NegativeForest := by
  decide

/-- F3. The two exhibited forests exhaust the admissible forest family. -/
theorem chaikenK4_doubleRootedSpanningForests :
    chaikenK4Network.doubleRootedSpanningForests
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) =
      {chaikenK4PositiveForest, chaikenK4NegativeForest} := by
  classical
  ext S
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    have h := (chaikenK4Network.mem_doubleRootedSpanningForests _ _ S).mp hS
    have hc := (chaikenK4Network.card_of_mem_doubleRootedSpanningForests _ _ S hS).1
    have hn : Fintype.card {v : Fin 4 // v ∉ ({0, 1} : Finset (Fin 4))} = 2 := by decide
    rw [hn] at hc
    obtain ⟨h0, h5⟩ := chaikenK4_doubleRooted_excludes_internalEdges S h
    obtain ⟨h12, h13, h24, h34⟩ := chaikenK4_doubleRooted_excludes_incompatiblePairs S h
    exact chaikenK4_edgeSet_classification S hc h0 h5 h12 h13 h24 h34
  · rintro (rfl | rfl)
    · exact chaikenK4PositiveForest_mem
    · exact chaikenK4NegativeForest_mem

#print axioms chaikenK4_edgeSet_classification
#print axioms chaikenK4_doubleRootedSpanningForests


/-- F3. The positive forest matches 0 with 2 and 1 with 3. -/
theorem chaikenK4PositiveForest_matching :
    let G := chaikenK4Network.restrictEdges chaikenK4PositiveForest
    let P : Finset (Fin 4) := {0, 1}
    let Q : Finset (Fin 4) := {2, 3}
    G.rootCorrespondence P Q chaikenK4PositiveForest_doubleRooted ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
    G.rootCorrespondence P Q chaikenK4PositiveForest_doubleRooted ⟨1, by decide⟩ = ⟨3, by decide⟩ := by
  dsimp only
  constructor
  · apply Network.rootCorrespondence_unique
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨1, by decide⟩, rfl, rfl⟩
  · apply Network.rootCorrespondence_unique
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨4, by decide⟩, rfl, rfl⟩

/-- F3. The negative forest matches 0 with 3 and 1 with 2. -/
theorem chaikenK4NegativeForest_matching :
    let G := chaikenK4Network.restrictEdges chaikenK4NegativeForest
    let P : Finset (Fin 4) := {0, 1}
    let Q : Finset (Fin 4) := {2, 3}
    G.rootCorrespondence P Q chaikenK4NegativeForest_doubleRooted ⟨0, by decide⟩ = ⟨3, by decide⟩ ∧
    G.rootCorrespondence P Q chaikenK4NegativeForest_doubleRooted ⟨1, by decide⟩ = ⟨2, by decide⟩ := by
  dsimp only
  constructor
  · apply Network.rootCorrespondence_unique
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨2, by decide⟩, rfl, rfl⟩
  · apply Network.rootCorrespondence_unique
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨⟨3, by decide⟩, rfl, rfl⟩

#print axioms chaikenK4PositiveForest_matching
#print axioms chaikenK4NegativeForest_matching


/-- F3. The ordered enumeration of the first root set. -/
theorem chaikenK4_orderedRoots_P :
    ({0, 1} : Finset (Fin 4)).orderEmbOfFin (by decide : ({0, 1} : Finset (Fin 4)).card = 2) 0 = 0 ∧
    ({0, 1} : Finset (Fin 4)).orderEmbOfFin (by decide : ({0, 1} : Finset (Fin 4)).card = 2) 1 = 1 := by
  constructor
  · have h := rootPair_orderEmb_zero (0 : Fin 4) 1 (by decide)
    have ho : min (0 : Fin 4) 1 = 0 := by decide
    rw [ho] at h
    exact h
  · have h := rootPair_orderEmb_one (0 : Fin 4) 1 (by decide)
    have ho : max (0 : Fin 4) 1 = 1 := by decide
    rw [ho] at h
    exact h

/-- F3. The ordered enumeration of the second root set. -/
theorem chaikenK4_orderedRoots_Q :
    ({2, 3} : Finset (Fin 4)).orderEmbOfFin (by decide : ({2, 3} : Finset (Fin 4)).card = 2) 0 = 2 ∧
    ({2, 3} : Finset (Fin 4)).orderEmbOfFin (by decide : ({2, 3} : Finset (Fin 4)).card = 2) 1 = 3 := by
  constructor
  · have h := rootPair_orderEmb_zero (2 : Fin 4) 3 (by decide)
    have ho : min (2 : Fin 4) 3 = 2 := by decide
    rw [ho] at h
    exact h
  · have h := rootPair_orderEmb_one (2 : Fin 4) 3 (by decide)
    have ho : max (2 : Fin 4) 3 = 3 := by decide
    rw [ho] at h
    exact h

#print axioms chaikenK4_orderedRoots_P
#print axioms chaikenK4_orderedRoots_Q


/-- F3. The positive forest preserves the first root rank. -/
theorem chaikenK4PositiveForest_rank_zero :
    (chaikenK4Network.restrictEdges chaikenK4PositiveForest).rootCorrespondencePermOfCard
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      chaikenK4PositiveForest_doubleRooted (by decide : ({0, 1} : Finset (Fin 4)).card = 2)
      (by decide) 0 = 0 := by
  classical
  let G := chaikenK4Network.restrictEdges chaikenK4PositiveForest
  let P : Finset (Fin 4) := {0, 1}
  let Q : Finset (Fin 4) := {2, 3}
  have hp : P.card = 2 := by decide
  have hq : Q.card = 2 := by decide
  let p := G.rootCorrespondencePermOfCard P Q chaikenK4PositiveForest_doubleRooted hp hq
  change p 0 = 0
  have hr := G.reaches_rootCorrespondencePermOfCard P Q chaikenK4PositiveForest_doubleRooted hp hq (0 : Fin 2)
  change G.Reaches (P.orderEmbOfFin hp 0) (Q.orderEmbOfFin hq (p 0)) at hr
  rw [chaikenK4_orderedRoots_P.1] at hr
  have hm := Finset.orderEmbOfFin_mem Q hq (p 0)
  have he := G.rootCorrespondence_unique P Q chaikenK4PositiveForest_doubleRooted
    ⟨0, by decide⟩ ⟨Q.orderEmbOfFin hq (p 0), hm⟩ hr
  rw [chaikenK4PositiveForest_matching.1] at he
  have hv := congrArg Subtype.val he
  change (2 : Fin 4) = Q.orderEmbOfFin hq (p 0) at hv
  apply (Q.orderEmbOfFin hq).injective
  rw [chaikenK4_orderedRoots_Q.1]
  exact hv.symm

/-- F3. The negative forest reverses the first root rank. -/
theorem chaikenK4NegativeForest_rank_zero :
    (chaikenK4Network.restrictEdges chaikenK4NegativeForest).rootCorrespondencePermOfCard
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      chaikenK4NegativeForest_doubleRooted (by decide : ({0, 1} : Finset (Fin 4)).card = 2)
      (by decide) 0 = 1 := by
  classical
  let G := chaikenK4Network.restrictEdges chaikenK4NegativeForest
  let P : Finset (Fin 4) := {0, 1}
  let Q : Finset (Fin 4) := {2, 3}
  have hp : P.card = 2 := by decide
  have hq : Q.card = 2 := by decide
  let p := G.rootCorrespondencePermOfCard P Q chaikenK4NegativeForest_doubleRooted hp hq
  change p 0 = 1
  have hr := G.reaches_rootCorrespondencePermOfCard P Q chaikenK4NegativeForest_doubleRooted hp hq (0 : Fin 2)
  change G.Reaches (P.orderEmbOfFin hp 0) (Q.orderEmbOfFin hq (p 0)) at hr
  rw [chaikenK4_orderedRoots_P.1] at hr
  have hm := Finset.orderEmbOfFin_mem Q hq (p 0)
  have he := G.rootCorrespondence_unique P Q chaikenK4NegativeForest_doubleRooted
    ⟨0, by decide⟩ ⟨Q.orderEmbOfFin hq (p 0), hm⟩ hr
  rw [chaikenK4NegativeForest_matching.1] at he
  have hv := congrArg Subtype.val he
  change (3 : Fin 4) = Q.orderEmbOfFin hq (p 0) at hv
  apply (Q.orderEmbOfFin hq).injective
  rw [chaikenK4_orderedRoots_Q.2]
  exact hv.symm

#print axioms chaikenK4PositiveForest_rank_zero
#print axioms chaikenK4NegativeForest_rank_zero


/-- F3. The order-preserving forest has positive matching sign. -/
theorem chaikenK4PositiveForest_matchingSign :
    (Equiv.Perm.sign ((chaikenK4Network.restrictEdges chaikenK4PositiveForest).rootCorrespondencePermOfCard
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      chaikenK4PositiveForest_doubleRooted (by decide : ({0, 1} : Finset (Fin 4)).card = 2)
      (by decide)) : ℤ) = 1 := by
  have h := finTwoPerm_sign_of_apply _ 0 0 chaikenK4PositiveForest_rank_zero
  simpa using h

/-- F3. The order-reversing forest has negative matching sign. -/
theorem chaikenK4NegativeForest_matchingSign :
    (Equiv.Perm.sign ((chaikenK4Network.restrictEdges chaikenK4NegativeForest).rootCorrespondencePermOfCard
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      chaikenK4NegativeForest_doubleRooted (by decide : ({0, 1} : Finset (Fin 4)).card = 2)
      (by decide)) : ℤ) = -1 := by
  have h := finTwoPerm_sign_of_apply _ 0 1 chaikenK4NegativeForest_rank_zero
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simpa [hn] using h

/-- F3. The deleted-position sign is positive for the disjoint root pairs. -/
theorem chaikenK4_deletedPositionSign :
    deletedPositionSign ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)) = 1 := by
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  norm_num [deletedPositionSign, Finset.sum_insert, h23]

#print axioms chaikenK4PositiveForest_matchingSign
#print axioms chaikenK4NegativeForest_matchingSign
#print axioms chaikenK4_deletedPositionSign


/-- F3. Direct computation of the four cross entries of the weighted Laplacian. -/
theorem chaikenK4_laplacian_crossEntries {R : Type*} [CommRing R]
    (c : Fin 6 → R) :
    chaikenK4Network.weightedLaplacian c 2 0 = -c 1 ∧
    chaikenK4Network.weightedLaplacian c 2 1 = -c 3 ∧
    chaikenK4Network.weightedLaplacian c 3 0 = -c 2 ∧
    chaikenK4Network.weightedLaplacian c 3 1 = -c 4 := by
  classical
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h10 := Ne.symm h01
  have h20 := Ne.symm h02
  have h30 := Ne.symm h03
  have h21 := Ne.symm h12
  have h31 := Ne.symm h13
  have h32 := Ne.symm h23
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Network.weightedLaplacian_apply, Fin.sum_univ_six] <;>
    norm_num [Network.incidence, chaikenK4Network, h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32] <;>
    simp [Matrix.cons_val, h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32]

#print axioms chaikenK4_laplacian_crossEntries


/-- F3. The two root sets are complementary. -/
theorem chaikenK4_rootComplements :
    ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} ∧
    ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by
  decide

/-- F3. Direct determinant computation, independent of the all-minors theorem. -/
theorem chaikenK4_deletedMinor {R : Type*} [CommRing R]
    (c : Fin 6 → R) :
    (orderedDeletedMinor (chaikenK4Network.weightedLaplacian c)
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      (k := 2) (by decide) (by decide)).det =
      c 1 * c 4 - c 3 * c 2 := by
  classical
  rw [Matrix.det_fin_two]
  unfold orderedDeletedMinor
  simp only [Matrix.submatrix_apply]
  have transport (S T : Finset (Fin 4)) (hs : S.card = 2) (ht : T.card = 2) (he : S = T) (i : Fin 2) : S.orderEmbOfFin hs i = T.orderEmbOfFin ht i := by
    subst T
    rfl
  have hr0 := (transport ({0, 1} : Finset (Fin 4))ᶜ {2, 3} (by decide) (by decide) chaikenK4_rootComplements.1 0).trans chaikenK4_orderedRoots_Q.1
  have hr1 := (transport ({0, 1} : Finset (Fin 4))ᶜ {2, 3} (by decide) (by decide) chaikenK4_rootComplements.1 1).trans chaikenK4_orderedRoots_Q.2
  have hc0 := (transport ({2, 3} : Finset (Fin 4))ᶜ {0, 1} (by decide) (by decide) chaikenK4_rootComplements.2 0).trans chaikenK4_orderedRoots_P.1
  have hc1 := (transport ({2, 3} : Finset (Fin 4))ᶜ {0, 1} (by decide) (by decide) chaikenK4_rootComplements.2 1).trans chaikenK4_orderedRoots_P.2
  rw [hr0, hr1, hc0, hc1]
  obtain ⟨h20, h21, h30, h31⟩ := chaikenK4_laplacian_crossEntries c
  rw [h20, h21, h30, h31]
  ring

#print axioms chaikenK4_rootComplements
#print axioms chaikenK4_deletedMinor


/-- F3. The positive forest has coefficient one in the signed forest sum. -/
theorem chaikenK4PositiveForest_coefficient :
    chaikenK4Network.doubleRootedForestCoefficient
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      (by decide) chaikenK4PositiveForest = 1 := by
  rw [chaikenK4Network.doubleRootedForestCoefficient_eq_sign _ _ _ _
    chaikenK4PositiveForest_doubleRooted]
  rw [← Network.rootCorrespondencePermOfCard_sign _ _ _ _
    (by decide : ({0, 1} : Finset (Fin 4)).card = 2)
    (by decide)]
  exact chaikenK4PositiveForest_matchingSign

/-- F3. The negative forest has coefficient minus one in the signed forest sum. -/
theorem chaikenK4NegativeForest_coefficient :
    chaikenK4Network.doubleRootedForestCoefficient
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      (by decide) chaikenK4NegativeForest = -1 := by
  rw [chaikenK4Network.doubleRootedForestCoefficient_eq_sign _ _ _ _
    chaikenK4NegativeForest_doubleRooted]
  rw [← Network.rootCorrespondencePermOfCard_sign _ _ _ _
    (by decide : ({0, 1} : Finset (Fin 4)).card = 2)
    (by decide)]
  exact chaikenK4NegativeForest_matchingSign

/-- F3. The two forest weights over an arbitrary commutative ring. -/
theorem chaikenK4_forestWeights {R : Type*} [CommRing R]
    (c : Fin 6 → R) :
    edgeSetWeight c chaikenK4PositiveForest = c 1 * c 4 ∧
    edgeSetWeight c chaikenK4NegativeForest = c 2 * c 3 := by
  have h14 : (1 : Fin 6) ≠ 4 := by decide
  have h23 : (2 : Fin 6) ≠ 3 := by decide
  constructor
  · simp [edgeSetWeight, chaikenK4PositiveForest, Finset.prod_insert, h14]
  · simp [edgeSetWeight, chaikenK4NegativeForest, Finset.prod_insert, h23]

#print axioms chaikenK4PositiveForest_coefficient
#print axioms chaikenK4NegativeForest_coefficient
#print axioms chaikenK4_forestWeights


/-- F3. Independent evaluation of the signed forest sum for K4. -/
theorem chaikenK4_signedForestSum {R : Type*} [CommRing R]
    (c : Fin 6 → R) :
    chaikenK4Network.signedDoubleRootedForestSum
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      (by decide) 2 c = c 1 * c 4 - c 3 * c 2 := by
  classical
  rw [chaikenK4Network.signedDoubleRootedForestSum_eq_sum_forests _ _ _ (by decide) c]
  rw [chaikenK4_doubleRootedSpanningForests]
  rw [Finset.sum_insert (by simpa using chaikenK4_forests_ne), Finset.sum_singleton]
  rw [chaikenK4PositiveForest_coefficient, chaikenK4NegativeForest_coefficient]
  rw [(chaikenK4_forestWeights c).1, (chaikenK4_forestWeights c).2]
  push_cast
  ring

#print axioms chaikenK4_signedForestSum


/-- F3. Agreement of the independently computed determinant and forest sum. -/
theorem chaikenK4_minor_eq_signedForestSum {R : Type*} [CommRing R]
    (c : Fin 6 → R) :
    (orderedDeletedMinor (chaikenK4Network.weightedLaplacian c)
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      (k := 2) (by decide) (by decide)).det =
    chaikenK4Network.signedDoubleRootedForestSum
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      (by decide) 2 c := by
  rw [chaikenK4_deletedMinor, chaikenK4_signedForestSum]

/-- F3. Exactly two admissible forests occur. -/
theorem chaikenK4_doubleRootedSpanningForests_card :
    (chaikenK4Network.doubleRootedSpanningForests
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))).card = 2 := by
  classical
  rw [chaikenK4_doubleRootedSpanningForests]
  simp [chaikenK4_forests_ne]

/-- F3. The nonprincipal minor vanishes at unit weights. -/
theorem chaikenK4_deletedMinor_unitWeights {R : Type*} [CommRing R] :
    (orderedDeletedMinor (chaikenK4Network.weightedLaplacian (fun _ => (1 : R)))
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      (k := 2) (by decide) (by decide)).det = 0 := by
  rw [chaikenK4_deletedMinor]
  simp

/-- F3. The two admissible forests cancel at unit weights. -/
theorem chaikenK4_signedForestSum_unitWeights {R : Type*} [CommRing R] :
    chaikenK4Network.signedDoubleRootedForestSum
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
      (by decide) 2 (fun _ => (1 : R)) = 0 := by
  rw [chaikenK4_signedForestSum]
  simp

#print axioms chaikenK4_minor_eq_signedForestSum
#print axioms chaikenK4_doubleRootedSpanningForests_card
#print axioms chaikenK4_deletedMinor_unitWeights
#print axioms chaikenK4_signedForestSum_unitWeights

end Theorie.Reseaux
