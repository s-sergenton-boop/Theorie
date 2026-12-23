import Matroides.GraphicMatroidConnectivity

/-! # Non-uniqueness of graph reconstruction from a graphic matroid

The four-vertex path and the three-leaf star have isomorphic graphic
matroids but non-isomorphic simple supports.
-/


namespace Theorie.Reseaux
open Theorie.Matroides

def graphicMatroidPathFour : Network (Fin 4) (Fin 3) where
  tail e := e.castSucc
  head e := e.succ

def graphicMatroidStarFour : Network (Fin 4) (Fin 3) where
  tail _ := 0
  head e := e.succ

theorem graphicMatroidPathFour_loopless (e : Fin 3) :
    graphicMatroidPathFour.tail e ≠ graphicMatroidPathFour.head e := by
  fin_cases e <;> decide

theorem graphicMatroidStarFour_loopless (e : Fin 3) :
    graphicMatroidStarFour.tail e ≠ graphicMatroidStarFour.head e := by
  fin_cases e <;> decide

theorem graphicMatroidPathFour_reaches_root (v : Fin 4) :
    graphicMatroidPathFour.Reaches v 0 := by
  have h10 : graphicMatroidPathFour.Reaches 1 0 :=
    Relation.ReflTransGen.single (Or.inr ⟨0, rfl, rfl⟩)
  have h21 : graphicMatroidPathFour.Reaches 2 1 :=
    Relation.ReflTransGen.single (Or.inr ⟨1, rfl, rfl⟩)
  have h32 : graphicMatroidPathFour.Reaches 3 2 :=
    Relation.ReflTransGen.single (Or.inr ⟨2, rfl, rfl⟩)
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact h10
  · exact h21.trans h10
  · exact h32.trans (h21.trans h10)

theorem graphicMatroidStarFour_reaches_root (v : Fin 4) :
    graphicMatroidStarFour.Reaches v 0 := by
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inr ⟨0, rfl, rfl⟩)
  · exact Relation.ReflTransGen.single (Or.inr ⟨1, rfl, rfl⟩)
  · exact Relation.ReflTransGen.single (Or.inr ⟨2, rfl, rfl⟩)

theorem graphicMatroidPathFour_independent :
    graphicMatroidPathFour.IsEdgeIndependent Finset.univ :=
  graphicMatroidPathFour.univ_independent_of_reaches_card_sub_one 0
    graphicMatroidPathFour_reaches_root (by decide)

theorem graphicMatroidStarFour_independent :
    graphicMatroidStarFour.IsEdgeIndependent Finset.univ :=
  graphicMatroidStarFour.univ_independent_of_reaches_card_sub_one 0
    graphicMatroidStarFour_reaches_root (by decide)

theorem graphicMatroidPathFour_tree :
    Finset.univ ∈ graphicMatroidPathFour.spanningTrees 0 := by
  apply (graphicMatroidPathFour.isEdgeBasis_univ_iff_mem_spanningTrees 0
    graphicMatroidPathFour_reaches_root Finset.univ).mp
  exact ⟨Finset.Subset.rfl, graphicMatroidPathFour_independent, rfl⟩

theorem graphicMatroidStarFour_tree :
    Finset.univ ∈ graphicMatroidStarFour.spanningTrees 0 := by
  apply (graphicMatroidStarFour.isEdgeBasis_univ_iff_mem_spanningTrees 0
    graphicMatroidStarFour_reaches_root Finset.univ).mp
  exact ⟨Finset.Subset.rfl, graphicMatroidStarFour_independent, rfl⟩

#print axioms graphicMatroidPathFour
#print axioms graphicMatroidStarFour
#print axioms graphicMatroidPathFour_loopless
#print axioms graphicMatroidStarFour_loopless
#print axioms graphicMatroidPathFour_reaches_root
#print axioms graphicMatroidStarFour_reaches_root
#print axioms graphicMatroidPathFour_independent
#print axioms graphicMatroidStarFour_independent
#print axioms graphicMatroidPathFour_tree
#print axioms graphicMatroidStarFour_tree

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides

theorem graphicMatroidStarFour_center (v : Fin 4) (hv : v ≠ 0) :
    graphicMatroidStarFour.Adj 0 v := by
  fin_cases v
  · exact False.elim (hv rfl)
  · exact Or.inl ⟨0, rfl, rfl⟩
  · exact Or.inl ⟨1, rfl, rfl⟩
  · exact Or.inl ⟨2, rfl, rfl⟩

theorem graphicMatroidPathFour_no_center (v : Fin 4) :
    ∃ w : Fin 4, w ≠ v ∧ ¬ graphicMatroidPathFour.Adj v w := by
  fin_cases v
  · refine ⟨2, by decide, ?_⟩
    rintro (⟨e, ht, hh⟩ | ⟨e, ht, hh⟩) <;> fin_cases e <;> simp [graphicMatroidPathFour] at ht hh
  · refine ⟨3, by decide, ?_⟩
    rintro (⟨e, ht, hh⟩ | ⟨e, ht, hh⟩) <;> fin_cases e <;> simp [graphicMatroidPathFour] at ht hh
  · refine ⟨0, by decide, ?_⟩
    rintro (⟨e, ht, hh⟩ | ⟨e, ht, hh⟩) <;> fin_cases e <;> simp [graphicMatroidPathFour] at ht hh
  · refine ⟨1, by decide, ?_⟩
    rintro (⟨e, ht, hh⟩ | ⟨e, ht, hh⟩) <;> fin_cases e <;> simp [graphicMatroidPathFour] at ht hh

theorem pathFour_starFour_no_adjacency_equiv :
    ¬ ∃ f : Fin 4 ≃ Fin 4, ∀ u v,
      graphicMatroidStarFour.Adj u v ↔ graphicMatroidPathFour.Adj (f u) (f v) := by
  rintro ⟨f, hf⟩
  obtain ⟨w, hw, hn⟩ := graphicMatroidPathFour_no_center (f 0)
  have hne : f.symm w ≠ 0 := by
    intro he
    apply hw
    calc
      w = f (f.symm w) := (f.apply_symm_apply w).symm
      _ = f 0 := congrArg f he
  have ha := (hf 0 (f.symm w)).mp (graphicMatroidStarFour_center (f.symm w) hne)
  rw [f.apply_symm_apply] at ha
  exact hn ha

theorem pathFour_starFour_no_graphIso :
    ¬ Nonempty ((graphicMatroidStarFour.simpleSupport graphicMatroidStarFour_loopless) ≃g
      (graphicMatroidPathFour.simpleSupport graphicMatroidPathFour_loopless)) := by
  rintro ⟨f⟩
  apply pathFour_starFour_no_adjacency_equiv
  refine ⟨f.toEquiv, ?_⟩
  intro u v
  exact f.map_rel_iff.symm

theorem pathFour_starFour_same_edge_count :
    (Finset.univ : Finset (Fin 3)).card = 3 ∧
      Fintype.card (Fin 3) = 3 := by decide

theorem pathFour_starFour_graphicMatroid_iso :
    graphicMatroidPathFour.graphicMatroid.mapEquiv (Equiv.refl (Fin 3)) =
      graphicMatroidStarFour.graphicMatroid := by
  apply (graphicMatroidPathFour.graphicMatroid_map_eq_iff_indep
    graphicMatroidStarFour (Equiv.refl (Fin 3))).mpr
  intro X
  exact ⟨fun _ => graphicMatroidStarFour.graphicMatroid_all_indep_of_univ_independent
    graphicMatroidStarFour_independent _, fun _ =>
    graphicMatroidPathFour.graphicMatroid_all_indep_of_univ_independent
      graphicMatroidPathFour_independent _⟩

theorem graphicMatroid_nonUniqueness_witness :
    Finset.univ ∈ graphicMatroidPathFour.spanningTrees 0 ∧
    Finset.univ ∈ graphicMatroidStarFour.spanningTrees 0 ∧
    Fintype.card (Fin 3) = 3 ∧
    (¬ Nonempty ((graphicMatroidStarFour.simpleSupport graphicMatroidStarFour_loopless) ≃g
      (graphicMatroidPathFour.simpleSupport graphicMatroidPathFour_loopless))) ∧
    (∃ f : Fin 3 ≃ Fin 3, graphicMatroidPathFour.graphicMatroid.mapEquiv f =
      graphicMatroidStarFour.graphicMatroid) :=
  ⟨graphicMatroidPathFour_tree, graphicMatroidStarFour_tree, pathFour_starFour_same_edge_count.2,
    pathFour_starFour_no_graphIso, ⟨Equiv.refl _, pathFour_starFour_graphicMatroid_iso⟩⟩

#print axioms graphicMatroidStarFour_center
#print axioms graphicMatroidPathFour_no_center
#print axioms pathFour_starFour_no_adjacency_equiv
#print axioms pathFour_starFour_no_graphIso
#print axioms pathFour_starFour_same_edge_count
#print axioms pathFour_starFour_graphicMatroid_iso
#print axioms graphicMatroid_nonUniqueness_witness

end Theorie.Reseaux
