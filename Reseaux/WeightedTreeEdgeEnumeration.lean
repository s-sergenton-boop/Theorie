import Reseaux.WeightedForestEnumeration

/-! # Weighted enumeration of spanning trees containing an edge — IX.J.2 -/

open scoped BigOperators
namespace Theorie.Reseaux
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- G5. Inserting an indexed non-loop joins a two-root forest into a spanning tree. -/
theorem Network.mem_rootedSpanningForests_iff_insert_mem_spanningTrees
    (G : Network V E) (e : E) (S : Finset E)
    (hl : G.tail e ≠ G.head e) (he : e ∉ S) :
    S ∈ G.rootedSpanningForests {G.tail e, G.head e} ↔
      insert e S ∈ G.spanningTrees (G.head e) := by
  classical
  let a := G.tail e
  let b := G.head e
  let K := G.restrictEdges S
  let T := G.restrictEdges (insert e S)
  have ha : a ∉ ({b} : Finset V) := by simpa [a, b] using hl
  have hc := Fintype.card_congr (splitOffBoundaryVertex {b} a ha)
  rw [Fintype.card_sum, Fintype.card_unit] at hc
  change S ∈ G.rootedSpanningForests {a, b} ↔ insert e S ∈ G.spanningTrees b
  rw [Network.spanningTrees, G.mem_rootedSpanningForests, G.mem_rootedSpanningForests,
    K.isRootedForest_iff_reachesBoundary_card, T.isRootedForest_iff_reachesBoundary_card]
  simp only [Fintype.card_coe, Finset.card_insert_of_notMem he]
  have hab : T.Reaches a b :=
    Relation.ReflTransGen.single (Or.inl ⟨⟨e, Finset.mem_insert_self _ _⟩, rfl, rfl⟩)
  constructor
  · rintro ⟨hr, hs⟩
    constructor
    · intro v
      obtain ⟨w, hw, hvw⟩ := hr v
      have hp : T.Reaches v w := G.reaches_restrictEdges_mono (Finset.subset_insert e S) hvw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨b, by simp, hp.trans hab⟩
      · exact ⟨b, by simp, hp⟩
    · omega
  · rintro ⟨hr, hs⟩
    constructor
    · intro v
      obtain ⟨w, hw, hvw⟩ := hr v
      have hwb : w = b := by simpa using hw
      subst w
      change Relation.ReflTransGen T.Adj v b at hvw
      refine hvw.head_induction_on ?_ ?_
      · exact ⟨b, by simp, Relation.ReflTransGen.refl⟩
      · intro x y hxy _ ih
        obtain ⟨r, hr, hyr⟩ := ih
        change T.Step x y ∨ T.Step y x at hxy
        rcases hxy with ⟨f, ht, hh⟩ | ⟨f, ht, hh⟩
        · by_cases hf : f.val = e
          · have hx : x = a := by change G.tail f.val = x at ht; rw [hf] at ht; exact ht.symm
            exact ⟨a, by simp, hx.symm ▸ Relation.ReflTransGen.refl⟩
          · have hfs : f.val ∈ S := (Finset.mem_insert.mp f.property).resolve_left hf
            have hstep : K.Step x y := ⟨⟨f.val, hfs⟩, ht, hh⟩
            exact ⟨r, hr, (Relation.ReflTransGen.single (show K.Adj x y from Or.inl hstep)).trans hyr⟩
        · by_cases hf : f.val = e
          · have hx : x = b := by change G.head f.val = x at hh; rw [hf] at hh; exact hh.symm
            exact ⟨b, by simp, hx.symm ▸ Relation.ReflTransGen.refl⟩
          · have hfs : f.val ∈ S := (Finset.mem_insert.mp f.property).resolve_left hf
            have hstep : K.Step y x := ⟨⟨f.val, hfs⟩, ht, hh⟩
            exact ⟨r, hr, (Relation.ReflTransGen.single (show K.Adj x y from Or.inr hstep)).trans hyr⟩
    · omega

end Theorie.Reseaux

namespace Theorie.Reseaux
variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A two-root forest cannot contain an edge joining its distinct roots. -/
theorem Network.notMem_of_mem_twoRootForest (G : Network V E)
    (e : E) (S : Finset E) (hl : G.tail e ≠ G.head e)
    (hS : S ∈ G.rootedSpanningForests {G.tail e, G.head e}) : e ∉ S := by
  intro he
  have hf := (G.mem_rootedSpanningForests _ S).mp hS
  apply hl
  apply hf.2.1 (G.tail e) (by simp) (G.head e) (by simp)
  exact Relation.ReflTransGen.single (Or.inl ⟨⟨e, he⟩, rfl, rfl⟩)

variable [Fintype V]

/-- G5. Weighted trees containing an edge correspond to two-root forests. -/
theorem Network.sum_weightedSpanningTrees_containing_eq_mul_forest
    {R : Type*} [CommSemiring R] (G : Network V E)
    (c : E → R) (e : E) (hl : G.tail e ≠ G.head e) :
    (∑ T ∈ (G.spanningTrees (G.head e)).filter (fun T => e ∈ T),
      edgeSetWeight c T) =
      c e * G.weightedRootedForestSum {G.tail e, G.head e} c := by
  classical
  unfold Network.weightedRootedForestSum
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun S _ => insert e S) ?_ ?_ ?_ ?_
  · intro S hS
    have he := G.notMem_of_mem_twoRootForest e S hl hS
    exact Finset.mem_filter.mpr
      ⟨(G.mem_rootedSpanningForests_iff_insert_mem_spanningTrees e S hl he).mp hS,
        Finset.mem_insert_self _ _⟩
  · intro S hS U hU h
    have hh := congrArg (fun A : Finset E => A.erase e) h
    rw [Finset.erase_insert (G.notMem_of_mem_twoRootForest e S hl hS),
      Finset.erase_insert (G.notMem_of_mem_twoRootForest e U hl hU)] at hh
    exact hh
  · intro T hT
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hT
    refine ⟨T.erase e, ?_, Finset.insert_erase he⟩
    apply (G.mem_rootedSpanningForests_iff_insert_mem_spanningTrees e (T.erase e) hl (by simp)).mpr
    rwa [Finset.insert_erase he]
  · intro S hS
    exact (edgeSetWeight_insert c S e (G.notMem_of_mem_twoRootForest e S hl hS)).symm

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.mem_rootedSpanningForests_iff_insert_mem_spanningTrees
#print axioms Theorie.Reseaux.Network.notMem_of_mem_twoRootForest
#print axioms Theorie.Reseaux.Network.sum_weightedSpanningTrees_containing_eq_mul_forest
