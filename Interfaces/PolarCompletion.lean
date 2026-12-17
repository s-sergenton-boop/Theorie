import Pavages.IncidentComposite
import Pavages.OrderSpectrum
import Graphes.InducedComponents
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Polar completion and vertex connectivity of simple perfect tilings

The completion here is the abstract simple support with the polar edge
inserted. We prove that the edge is new for a nontrivial simple perfect
tiling. This is a necessary condition, not a reconstruction or converse.
-/
open Set Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Perfection makes the unordered endpoint pair injective on tile indices. -/
theorem component_edgePair_injective (hp : T.IsPerfect) :
    Function.Injective (componentNetwork T).edgePair := by
  apply (componentNetwork T).edgePair_injective_of_abs_current (u := componentPotential T)
  intro i j hij
  change
    |(componentNetwork T).current (componentPotential T) i| =
    |(componentNetwork T).current (componentPotential T) j| at hij
  rw [componentNetwork_current T i, componentNetwork_current T j] at hij
  rw [abs_of_pos (T.tile i).side_pos, abs_of_pos (T.tile j).side_pos] at hij
  exact hp hij

theorem componentSupportGraph_card_edgeSet (hp : T.IsPerfect) :
    Nat.card (componentSupportGraph T).edgeSet = n := by
  have he := Nat.card_congr ((componentNetwork T).supportEdgeEquiv
    (componentNetwork_no_loop T) (component_edgePair_injective T hp))
  simpa [componentSupportGraph] using he.symm

/-- A nontrivial perfect tiling has enough vertices for 3-connectivity. -/
theorem three_lt_card_components (hp : T.IsPerfect) (hn : 1 < n) :
    3 < Nat.card (HComponent T) := by
  classical
  let : Finite (HComponent T) := finite_components T
  let : Fintype (HComponent T) := Fintype.ofFinite _
  have he : Fintype.card (componentSupportGraph T).edgeSet = n := by
    rw [← Nat.card_eq_fintype_card]
    exact componentSupportGraph_card_edgeSet T hp
  have hbound := (componentSupportGraph T).card_edgeFinset_le_card_choose_two
  rw [SimpleGraph.edgeFinset_card, he, ← Nat.card_eq_fintype_card] at hbound
  have hnine : 9 ≤ n := by
    rcases T.order_eq_one_or_nine_le hp with h | h
    · omega
    · exact h
  by_contra h
  have hle : Nat.card (HComponent T) ≤ 3 := by omega
  have hchoose := Nat.choose_le_choose 2 hle
  have hthree : Nat.choose 3 2 = 3 := by decide
  omega

theorem component_compl_nonempty (hV : 3 < Nat.card (HComponent T))
    (S : Finset (HComponent T)) (hS : S.card ≤ 2) :
    ((S : Set (HComponent T))ᶜ).Nonempty := by
  classical
  let : Finite (HComponent T) := finite_components T
  let : Fintype (HComponent T) := Fintype.ofFinite _
  have hc : S.card < (Finset.univ : Finset (HComponent T)).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨v,hv⟩

/-- A simple nontrivial perfect tiling has no tile joining the two poles. -/
theorem componentSupportGraph_not_adj_poles (hp : T.IsPerfect) (hs : T.IsSimple)
    (hn : 1 < n) : ¬ (componentSupportGraph T).Adj (topPole T) (bottomPole T) := by
  classical
  intro hpol
  let G := componentSupportGraph T
  let S : Finset (HComponent T) := {topPole T, bottomPole T}
  let R : Set (HComponent T) := (S : Set (HComponent T))ᶜ
  have hS : S.card ≤ 2 := by simp [S, topPole_ne_bottomPole T]
  obtain ⟨c,hc⟩ := component_compl_nonempty T (three_lt_card_components T hp hn) S hS
  let D : (G.induce R).ConnectedComponent := (G.induce R).connectedComponentMk ⟨c,hc⟩
  let C := componentVertices G R D
  have ht : topPole T ∉ C := by
    intro h
    have hm : topPole T ∈ R := componentVertices_subset G R D h
    exact hm (by simp [S])
  have hb : bottomPole T ∉ C := by
    intro h
    have hm : bottomPole T ∈ R := componentVertices_subset G R D h
    exact hm (by simp [S])
  have hB : vertexBoundary G C ⊆ (S : Set (HComponent T)) := by
    intro v hv
    have h := vertexBoundary_componentVertices_subset G R D hv
    simpa [R] using h
  have hproper : ∃ i : Fin n, i ∉ incidentTiles T C := by
    rcases (componentSupportGraph_adj T).mp hpol with ⟨i,hi,hj⟩ | ⟨i,hi,hj⟩
    · refine ⟨i, ?_⟩
      change ¬ ((componentNetwork T).tail i ∈ C ∨ (componentNetwork T).head i ∈ C)
      rw [hi,hj]
      exact fun h => h.elim ht hb
    · refine ⟨i, ?_⟩
      change ¬ ((componentNetwork T).tail i ∈ C ∨ (componentNetwork T).head i ∈ C)
      rw [hi,hj]
      exact fun h => h.elim hb ht
  exact hs (isComposite_of_small_component_boundary T C
    (componentVertices_nonempty G R D) (componentVertices_connected G R D)
    ht hb S hS hB hproper)

/-- The abstract simple graph completed by the unordered polar pair.
No embedding or dual graph is introduced. -/
noncomputable def completedComponentGraph : SimpleGraph (HComponent T) :=
  SimpleGraph.fromEdgeSet (insert s(topPole T, bottomPole T) (componentSupportGraph T).edgeSet)

theorem completedComponentGraph_edgeSet : (completedComponentGraph T).edgeSet =
    insert s(topPole T, bottomPole T) (componentSupportGraph T).edgeSet := by
  rw [completedComponentGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases Set.mem_insert_iff.mp h with he | he
    · rw [he, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
      exact topPole_ne_bottomPole T
    · exact fun hd => (componentSupportGraph T).not_isDiag_of_mem_edgeSet he
        (Sym2.mem_diagSet.mp hd)

theorem completedComponentGraph_adj {u v : HComponent T} :
    (completedComponentGraph T).Adj u v ↔
      (componentSupportGraph T).Adj u v ∨
        (u = topPole T ∧ v = bottomPole T) ∨ (u = bottomPole T ∧ v = topPole T) := by
  rw [← SimpleGraph.mem_edgeSet, completedComponentGraph_edgeSet]
  simp only [Set.mem_insert_iff, SimpleGraph.mem_edgeSet, Sym2.eq_iff]
  tauto

theorem completedComponentGraph_adj_poles :
    (completedComponentGraph T).Adj (topPole T) (bottomPole T) :=
  (completedComponentGraph_adj T).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))

/-- On a vertex set avoiding both poles the completion changes no edge. -/
theorem completedComponentGraph_induce_eq (C : Set (HComponent T))
    (ht : topPole T ∉ C) (hb : bottomPole T ∉ C) :
    (completedComponentGraph T).induce C = (componentSupportGraph T).induce C := by
  ext u v
  change (completedComponentGraph T).Adj u.val v.val ↔ (componentSupportGraph T).Adj u.val v.val
  rw [completedComponentGraph_adj]
  constructor
  · rintro (h | ⟨hu,_⟩ | ⟨hu,_⟩)
    · exact h
    · exact False.elim (ht (hu ▸ u.property))
    · exact False.elim (hb (hu ▸ u.property))
  · exact Or.inl

/-- The polar completion of a simple nontrivial perfect tiling has n+1 edges. -/
theorem completedComponentGraph_card_edgeSet (hp : T.IsPerfect) (hs : T.IsSimple)
    (hn : 1 < n) : Nat.card (completedComponentGraph T).edgeSet = n + 1 := by
  classical
  let : Finite (HComponent T) := finite_components T
  let : Fintype (HComponent T) := Fintype.ofFinite _
  have he : (completedComponentGraph T).edgeFinset =
      insert s(topPole T, bottomPole T) (componentSupportGraph T).edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert,
      completedComponentGraph_edgeSet, Set.mem_insert_iff]
  have hnot : s(topPole T, bottomPole T) ∉ (componentSupportGraph T).edgeFinset := by
    intro h
    have hm := SimpleGraph.mem_edgeFinset.mp h
    rw [SimpleGraph.mem_edgeSet] at hm
    exact componentSupportGraph_not_adj_poles T hp hs hn hm
  calc
    Nat.card (completedComponentGraph T).edgeSet = (completedComponentGraph T).edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
    _ = (componentSupportGraph T).edgeFinset.card + 1 := by
      rw [he, Finset.card_insert_of_notMem hnot]
    _ = n + 1 := by
      rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, componentSupportGraph_card_edgeSet T hp]

/-- Necessary vertex 3-connectivity of the completed horizontal component
support of a simple nontrivial perfect tiling (cf. B02 (5.23)). -/
theorem completedComponentGraph_three_connected (hp : T.IsPerfect) (hs : T.IsSimple)
    (hn : 1 < n) : IsVertexConnected (completedComponentGraph T) 3 := by
  classical
  have hV := three_lt_card_components T hp hn
  refine ⟨hV, ?_⟩
  intro S hS'
  have hS : S.card ≤ 2 := by omega
  let R : Set (HComponent T) := (S : Set (HComponent T))ᶜ
  let G := completedComponentGraph T
  change (G.induce R).Connected
  by_contra hnc
  obtain ⟨C,D,hCD,ht,hb⟩ := exists_induced_component_avoiding_adjacent G R
    (component_compl_nonempty T hV S hS) hnc (completedComponentGraph_adj_poles T)
  let A := componentVertices G R C
  have hconn : ((componentSupportGraph T).induce A).Connected := by
    rw [← completedComponentGraph_induce_eq T A ht hb]
    exact componentVertices_connected G R C
  have hB : vertexBoundary (componentSupportGraph T) A ⊆ (S : Set (HComponent T)) := by
    intro v hv
    obtain ⟨hvA,u,hu,huv⟩ := (mem_vertexBoundary (componentSupportGraph T)).mp hv
    have hvG : v ∈ vertexBoundary G A := (mem_vertexBoundary G).mpr
      ⟨hvA,u,hu,(completedComponentGraph_adj T).mpr (Or.inl huv)⟩
    have h := vertexBoundary_componentVertices_subset G R C hvG
    simpa [R] using h
  obtain ⟨d,hd⟩ := componentVertices_nonempty G R D
  have hdA : d ∉ A := fun h => (Set.disjoint_left.mp (componentVertices_disjoint G hCD)) h hd
  have hdS : d ∉ (S : Set (HComponent T)) := componentVertices_subset G R D hd
  have hproper := exists_tile_not_incident_of_outside T hB hdA hdS
  exact hs (isComposite_of_small_component_boundary T A
    (componentVertices_nonempty G R C) hconn ht hb S hS hB hproper)

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.component_edgePair_injective
#print axioms Theorie.Pavages.HorizontalSides.componentSupportGraph_card_edgeSet
#print axioms Theorie.Pavages.HorizontalSides.three_lt_card_components
#print axioms Theorie.Pavages.HorizontalSides.component_compl_nonempty
#print axioms Theorie.Pavages.HorizontalSides.componentSupportGraph_not_adj_poles
#print axioms Theorie.Pavages.HorizontalSides.completedComponentGraph
#print axioms Theorie.Pavages.HorizontalSides.completedComponentGraph_edgeSet
#print axioms Theorie.Pavages.HorizontalSides.completedComponentGraph_adj
#print axioms Theorie.Pavages.HorizontalSides.completedComponentGraph_adj_poles
#print axioms Theorie.Pavages.HorizontalSides.completedComponentGraph_induce_eq
#print axioms Theorie.Pavages.HorizontalSides.completedComponentGraph_card_edgeSet
#print axioms Theorie.Pavages.HorizontalSides.completedComponentGraph_three_connected
