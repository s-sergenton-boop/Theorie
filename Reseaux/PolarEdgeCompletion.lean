import Graphes.TreeDuality
import Mathlib.Data.Finset.Option

/-! # Indexed polar completion

Adding an edge preserves its identity even when another edge has the same
endpoints. The two reachability lemmas distinguish restrictions containing
that edge from restrictions omitting it. No embedding is assumed.
-/

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Add one indexed edge, directed from a to b, without changing vertices. -/
def Network.addPolarEdge (G : Network V E) (a b : V) : Network V (Option E) where
  tail := fun | none => a | some e => G.tail e
  head := fun | none => b | some e => G.head e

/-- The original incidence columns are unchanged. -/
theorem Network.incidence_addPolarEdge_some (G : Network V E) (a b : V)
    (R : Type*) [Ring R] (v : V) (e : E) :
    (G.addPolarEdge a b).incidence R v (some e) = G.incidence R v e := by
  rfl

/-- The extra column has the signs of the ordered pair of endpoints. -/
theorem Network.incidence_addPolarEdge_none (G : Network V E) (a b : V)
    (R : Type*) [Ring R] (v : V) :
    (G.addPolarEdge a b).incidence R v none =
      (by classical exact (if a = v then (1 : R) else 0) - (if b = v then 1 else 0)) := by
  classical
  rfl

/-- All paths using retained original edges lift to the completed restriction. -/
theorem Network.reaches_restrict_addPolarEdge_of_reaches (G : Network V E)
    (a b : V) (T : Finset (Option E)) {x y : V}
    (h : (G.restrictEdges T.eraseNone).Reaches x y) :
    ((G.addPolarEdge a b).restrictEdges T).Reaches x y := by
  apply (G.restrictEdges T.eraseNone).reaches_transfer_of_edgePaths
    ((G.addPolarEdge a b).restrictEdges T) _ h
  intro e
  exact Relation.ReflTransGen.single (Or.inl
    ⟨⟨some e.val, Finset.mem_eraseNone.mp e.property⟩, rfl, rfl⟩)

/-- Omitting the added edge gives exactly the original restricted reachability. -/
theorem Network.reaches_restrict_addPolarEdge_iff_of_not_mem (G : Network V E)
    (a b : V) (T : Finset (Option E)) (hn : none ∉ T) (x y : V) :
    ((G.addPolarEdge a b).restrictEdges T).Reaches x y ↔
      (G.restrictEdges T.eraseNone).Reaches x y := by
  constructor
  · intro h
    apply ((G.addPolarEdge a b).restrictEdges T).reaches_transfer_of_edgePaths
      (G.restrictEdges T.eraseNone) _ h
    rintro ⟨e, he⟩
    cases e with
    | none => exact (hn he).elim
    | some f =>
      exact Relation.ReflTransGen.single (Or.inl
        ⟨⟨f, Finset.mem_eraseNone.mpr he⟩, rfl, rfl⟩)
  · exact G.reaches_restrict_addPolarEdge_of_reaches a b T

/-- If the added edge is retained, reaching a is equivalent to reaching one
    of the two roots using only retained original edges. -/
theorem Network.reaches_root_restrict_addPolarEdge_iff_of_mem (G : Network V E)
    (a b : V) (T : Finset (Option E)) (hn : none ∈ T) :
    (∀ v : V, ((G.addPolarEdge a b).restrictEdges T).Reaches v a) ↔
      (∀ v : V, (G.restrictEdges T.eraseNone).Reaches v a ∨
        (G.restrictEdges T.eraseNone).Reaches v b) := by
  let K := G.restrictEdges T.eraseNone
  let L := (G.addPolarEdge a b).restrictEdges T
  change (∀ v : V, L.Reaches v a) ↔
    (∀ v : V, K.Reaches v a ∨ K.Reaches v b)
  constructor
  · intro hr
    let p : V → Prop := fun v => K.Reaches v a ∨ K.Reaches v b
    have ha : p a := Or.inl Relation.ReflTransGen.refl
    have hb : p b := Or.inr Relation.ReflTransGen.refl
    have hedge : ∀ e : ↥T, p (L.tail e) = p (L.head e) := by
      rintro ⟨e, he⟩
      cases e with
      | none =>
        change p a = p b
        exact propext ⟨fun _ => hb, fun _ => ha⟩
      | some f =>
        let d : ↥T.eraseNone := ⟨f, Finset.mem_eraseNone.mpr he⟩
        change p (K.tail d) = p (K.head d)
        have hpath : K.Reaches (K.tail d) (K.head d) :=
          Relation.ReflTransGen.single (Or.inl ⟨d, rfl, rfl⟩)
        have hrev := K.reaches_reverse_path hpath
        apply propext
        constructor
        · rintro (h | h)
          · exact Or.inl (hrev.trans h)
          · exact Or.inr (hrev.trans h)
        · rintro (h | h)
          · exact Or.inl (hpath.trans h)
          · exact Or.inr (hpath.trans h)
    intro v
    have hp := (L.endpoint_eq_iff_reaches_eq p).mp hedge v a (hr v)
    change p v
    exact Eq.mpr hp ha
  · intro hr v
    have hab : L.Reaches a b := Relation.ReflTransGen.single
      (Or.inl ⟨⟨none, hn⟩, rfl, rfl⟩)
    rcases hr v with h | h
    · exact G.reaches_restrict_addPolarEdge_of_reaches a b T h
    · exact (G.reaches_restrict_addPolarEdge_of_reaches a b T h).trans
        (L.reaches_reverse_path hab)

#print axioms Network.addPolarEdge
#print axioms Network.incidence_addPolarEdge_some
#print axioms Network.incidence_addPolarEdge_none
#print axioms Network.reaches_restrict_addPolarEdge_of_reaches
#print axioms Network.reaches_restrict_addPolarEdge_iff_of_not_mem
#print axioms Network.reaches_root_restrict_addPolarEdge_iff_of_mem

end Theorie.Reseaux
