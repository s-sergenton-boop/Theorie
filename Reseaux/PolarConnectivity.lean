import Reseaux.PolarCrossIncidence

/-! # Connectivity after removing the polar edges
Crossed orthogonality and the non-loop condition on the opposite polar
edge force the original poles to be linked. -/
open scoped BigOperators Matrix
namespace Theorie.Reseaux
variable {V U E : Type*}

/-- Crossed orthogonality prohibits separated primal poles when the
opposite poles are distinct. No connectedness assumption is used. -/
theorem Network.polar_reaches_poles [Fintype V] [Fintype U] [Fintype E]
    (G : Network V E) (D : Network U E) (t b : V) (r l : U)
    (hne : r ≠ l)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r)) :
    G.Reaches t b := by
  classical
  by_contra hn
  let p : V → ℝ := fun v => if G.Reaches v b then 0 else 1
  let q : U → ℝ := fun z => if z = r then 1 else 0
  have hz : ∀ e : E, G.current p e = 0 := by
    intro e
    have he : G.Reaches (G.tail e) (G.head e) :=
      Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
    have he' : G.Reaches (G.tail e) b ↔ G.Reaches (G.head e) b :=
      ⟨fun h => (G.reaches_reverse_path he).trans h, fun h => he.trans h⟩
    change (if G.Reaches (G.tail e) b then (0 : ℝ) else 1) -
      (if G.Reaches (G.head e) b then 0 else 1) = 0
    rw [he', sub_self]
  have ht : p t = 1 := by simp [p, hn]
  have hb : p b = 0 := by
    have h : G.Reaches b b := Relation.ReflTransGen.refl
    simp [p, h]
  have hr : q r = 1 := by simp [q]
  have hl : q l = 0 := by simp [q, hne.symm]
  have hs := G.polar_sum_current_mul_current D t b r l ho p q
  simp [hz, ht, hb, hr, hl] at hs

/-- An edge whose endpoints are already linked cannot change reachability. -/
theorem Network.addPolarEdge_reaches_iff (G : Network V E) (a b : V)
    (hab : G.Reaches a b) (x y : V) :
    (G.addPolarEdge a b).Reaches x y ↔ G.Reaches x y := by
  constructor
  · intro h
    apply (G.addPolarEdge a b).reaches_transfer_of_edgePaths G _ h
    intro e
    cases e with
    | none => exact hab
    | some e => exact Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
  · intro h
    apply G.reaches_transfer_of_edgePaths (G.addPolarEdge a b) _ h
    intro e
    exact Relation.ReflTransGen.single (Or.inl ⟨some e, rfl, rfl⟩)

theorem Network.addPolarEdge_connected_iff (G : Network V E) (a b : V)
    (hab : G.Reaches a b) :
    (G.addPolarEdge a b).connectivityGraph.Connected ↔ G.connectivityGraph.Connected := by
  constructor
  · intro h
    refine { nonempty := h.nonempty, preconnected := ?_ }
    intro x y
    apply (G.connectivityGraph_reachable x y).mpr
    apply (G.addPolarEdge_reaches_iff a b hab x y).mp
    exact ((G.addPolarEdge a b).connectivityGraph_reachable x y).mp (h.preconnected x y)
  · intro h
    refine { nonempty := h.nonempty, preconnected := ?_ }
    intro x y
    apply ((G.addPolarEdge a b).connectivityGraph_reachable x y).mpr
    apply (G.addPolarEdge_reaches_iff a b hab x y).mpr
    exact (G.connectivityGraph_reachable x y).mp (h.preconnected x y)

/-- For incidence-dual completions, two non-loop polar edges imply
connectedness of both original networks. -/
theorem Network.connected_of_polar_dual [Fintype V] [Fintype U] [Fintype E]
    (G : Network V E) (D : Network U E) (t b : V) (r l : U)
    (hne : t ≠ b) (hdne : r ≠ l)
    (hd : (G.addPolarEdge t b).IsIncidenceDual (D.addPolarEdge l r)) :
    G.connectivityGraph.Connected ∧ D.connectivityGraph.Connected := by
  have hG := G.polar_reaches_poles D t b r l hdne hd.1
  have hD := D.polar_reaches_poles G l r b t hne.symm hd.1.symm
  exact ⟨(G.addPolarEdge_connected_iff t b hG).mp hd.2.1,
    (D.addPolarEdge_connected_iff l r hD).mp hd.2.2.1⟩

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.polar_reaches_poles
#print axioms Theorie.Reseaux.Network.addPolarEdge_reaches_iff
#print axioms Theorie.Reseaux.Network.addPolarEdge_connected_iff
#print axioms Theorie.Reseaux.Network.connected_of_polar_dual
