import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Topology.Connected.Basic

/-!
# Intersection graphs of finite closed connected families

The graph is the ordinary intersection graph on the index type, without loops.
The topological interpretation is in terms of `connectedComponentIn`.
See B09 and B10 and the deductive proof in THEOREMES.md (review 028).
-/

namespace Theorie.Topologie

variable {X I : Type*}

/-- The simple intersection graph of an indexed family of sets. -/
def intersectionGraph (S : I → Set X) : SimpleGraph I where
  Adj i j := i ≠ j ∧ (S i ∩ S j).Nonempty
  symm := ⟨by
    intro i j h
    obtain ⟨x, hx, hy⟩ := h.2
    exact ⟨h.1.symm, x, hy, hx⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩

theorem intersectionGraph_adj (S : I → Set X) (i j : I) :
    (intersectionGraph S).Adj i j ↔ i ≠ j ∧ (S i ∩ S j).Nonempty := Iff.rfl

theorem component_eq_of_intersection (S : I → Set X) {i j : I}
    (h : (S i ∩ S j).Nonempty) :
    (intersectionGraph S).connectedComponentMk i =
      (intersectionGraph S).connectedComponentMk j := by
  by_cases hij : i = j
  · rw [hij]
  · exact SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable ((intersectionGraph_adj S i j).mpr ⟨hij, h⟩))

/-- The union of the sets indexed by the vertices of a graph component. -/
def componentUnion (S : I → Set X) (c : (intersectionGraph S).ConnectedComponent) : Set X :=
  ⋃ i : c.supp, S i.val

theorem mem_componentUnion (S : I → Set X) (c : (intersectionGraph S).ConnectedComponent)
    (x : X) : x ∈ componentUnion S c ↔ ∃ i ∈ c.supp, x ∈ S i := by
  change (x ∈ ⋃ i : c.supp, S i.val) ↔ _
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact ⟨i.val, i.property, hi⟩
  · rintro ⟨i, hi, hx⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩

theorem componentUnion_subset (S : I → Set X) (c : (intersectionGraph S).ConnectedComponent) :
    componentUnion S c ⊆ ⋃ i, S i := by
  intro x hx
  obtain ⟨i, _, hi⟩ := (mem_componentUnion S c x).mp hx
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

theorem componentUnion_disjoint (S : I → Set X)
    {c d : (intersectionGraph S).ConnectedComponent} (hcd : c ≠ d) :
    Disjoint (componentUnion S c) (componentUnion S d) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hic, hi⟩ := (mem_componentUnion S c x).mp hx
  obtain ⟨j, hjd, hj⟩ := (mem_componentUnion S d x).mp hy
  have hij := component_eq_of_intersection S (i := i) (j := j) ⟨x, hi, hj⟩
  change (intersectionGraph S).connectedComponentMk i = c at hic
  change (intersectionGraph S).connectedComponentMk j = d at hjd
  exact hcd (hic.symm.trans (hij.trans hjd))

variable [TopologicalSpace X]

/-- Connectedness of each component union needs no finiteness or closedness. -/
theorem componentUnion_isConnected (S : I → Set X) (hS : ∀ i, IsConnected (S i))
    (c : (intersectionGraph S).ConnectedComponent) : IsConnected (componentUnion S c) := by
  obtain ⟨k, hk⟩ := c.nonempty_supp
  let : Nonempty c.supp := ⟨⟨k, hk⟩⟩
  change IsConnected (⋃ i : c.supp, S i.val)
  apply IsConnected.iUnion_of_reflTransGen (fun i : c.supp => hS i.val)
  intro i j
  have hp := (SimpleGraph.reachable_iff_reflTransGen i j).mp
    (c.connected_toSimpleGraph.preconnected i j)
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    exact ih.tail ((intersectionGraph_adj S _ _).mp ((c.toSimpleGraph_adj _ _).mp h)).2

theorem componentUnion_isClosed [Finite I] (S : I → Set X)
    (hS : ∀ i, IsClosed (S i)) (c : (intersectionGraph S).ConnectedComponent) :
    IsClosed (componentUnion S c) := by
  change IsClosed (⋃ i : c.supp, S i.val)
  exact isClosed_iUnion_of_finite (fun i : c.supp => hS i.val)

/-- A graph component union is exactly the relative connected component of any of its points. -/
theorem componentUnion_eq_connectedComponentIn [Finite I] (S : I → Set X)
    (hclosed : ∀ i, IsClosed (S i)) (hconn : ∀ i, IsConnected (S i))
    (c : (intersectionGraph S).ConnectedComponent) {x : X}
    (hx : x ∈ componentUnion S c) :
    componentUnion S c = connectedComponentIn (⋃ i, S i) x := by
  classical
  let B : Set X := ⋃ j : {j : I // j ∉ c.supp}, S j.val
  have hB : IsClosed B := by
    change IsClosed (⋃ j : {j : I // j ∉ c.supp}, S j.val)
    exact isClosed_iUnion_of_finite (fun j => hclosed j.val)
  have hcover : (⋃ i, S i) ⊆ componentUnion S c ∪ B := by
    intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    by_cases hjc : j ∈ c.supp
    · exact Or.inl ((mem_componentUnion S c y).mpr ⟨j, hjc, hj⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hjc⟩, hj⟩)
  have hsep : ∀ {y : X}, y ∈ componentUnion S c → y ∈ B → False := by
    intro y hy hyB
    change y ∈ ⋃ j : {j : I // j ∉ c.supp}, S j.val at hyB
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyB
    have hjc : (intersectionGraph S).connectedComponentMk j.val ≠ c := j.property
    have hy' : y ∈ componentUnion S ((intersectionGraph S).connectedComponentMk j.val) :=
      (mem_componentUnion S _ y).mpr ⟨j.val, rfl, hj⟩
    exact Set.disjoint_left.mp (componentUnion_disjoint S hjc.symm) hy hy'
  apply le_antisymm
  · exact (componentUnion_isConnected S hconn c).isPreconnected.subset_connectedComponentIn
      hx (componentUnion_subset S c)
  · intro y hy
    by_contra hn
    have hyB : y ∈ B := (hcover (connectedComponentIn_subset _ _ hy)).resolve_left hn
    have hx' := mem_connectedComponentIn (componentUnion_subset S c hx)
    obtain ⟨z, hz⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
      (componentUnion S c) B (componentUnion_isClosed S hclosed c) hB
      (fun _ hw => hcover (connectedComponentIn_subset _ _ hw))
      ⟨x, hx', hx⟩ ⟨y, hy, hyB⟩
    exact hsep hz.2.1 hz.2.2

/-- Pointwise form of the component correspondence. -/
theorem connectedComponentIn_eq_componentUnion [Finite I] (S : I → Set X)
    (hclosed : ∀ i, IsClosed (S i)) (hconn : ∀ i, IsConnected (S i))
    {i : I} {x : X} (hx : x ∈ S i) :
    connectedComponentIn (⋃ j, S j) x =
      componentUnion S ((intersectionGraph S).connectedComponentMk i) := by
  symm
  exact componentUnion_eq_connectedComponentIn S hclosed hconn _
    ((mem_componentUnion S _ x).mpr ⟨i, rfl, hx⟩)

theorem componentUnion_injective (S : I → Set X) (hconn : ∀ i, IsConnected (S i)) :
    Function.Injective (componentUnion S) := by
  intro c d hcd
  by_contra hn
  obtain ⟨x, hx⟩ := (componentUnion_isConnected S hconn c).nonempty
  exact Set.disjoint_left.mp (componentUnion_disjoint S hn) hx (hcd ▸ hx)

/-- The image consists of precisely the topological components of the union. -/
theorem range_componentUnion [Finite I] (S : I → Set X)
    (hclosed : ∀ i, IsClosed (S i)) (hconn : ∀ i, IsConnected (S i)) :
    Set.range (componentUnion S) =
      {t : Set X | ∃ x ∈ ⋃ i, S i, t = connectedComponentIn (⋃ i, S i) x} := by
  ext t
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := (componentUnion_isConnected S hconn c).nonempty
    exact ⟨x, componentUnion_subset S c hx,
      componentUnion_eq_connectedComponentIn S hclosed hconn c hx⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨(intersectionGraph S).connectedComponentMk i,
      (connectedComponentIn_eq_componentUnion S hclosed hconn hi).symm⟩

#print axioms intersectionGraph
#print axioms intersectionGraph_adj
#print axioms component_eq_of_intersection
#print axioms componentUnion
#print axioms mem_componentUnion
#print axioms componentUnion_subset
#print axioms componentUnion_disjoint
#print axioms componentUnion_isConnected
#print axioms componentUnion_isClosed
#print axioms componentUnion_eq_connectedComponentIn
#print axioms connectedComponentIn_eq_componentUnion
#print axioms componentUnion_injective
#print axioms range_componentUnion

end Theorie.Topologie
