import Reseaux.PolarThresholdCounting

/-! # Independent changes of edge orientation
The same mask is used on the two networks for signed duality; unoriented
geometry and the electrical energy do not depend on the mask. -/
open scoped BigOperators Matrix
namespace Theorie.Reseaux
variable {V U E : Type*}

/-- Reverse exactly the edges marked true, retaining their indices. -/
def Network.reorient (G : Network V E) (m : E → Bool) : Network V E where
  tail e := if m e then G.head e else G.tail e
  head e := if m e then G.tail e else G.head e

theorem Network.reorient_current (G : Network V E) (m : E → Bool) (p : V → ℝ) (e : E) :
    (G.reorient m).current p e = (if m e then -G.current p e else G.current p e) := by
  cases h : m e <;> simp [Network.reorient, Network.current, h]

theorem Network.reorient_abs_current (G : Network V E) (m : E → Bool) (p : V → ℝ) (e : E) :
    |(G.reorient m).current p e| = |G.current p e| := by
  rw [G.reorient_current]
  cases h : m e <;> simp

theorem Network.reorient_active_iff (G : Network V E) (m : E → Bool) (p : V → ℝ) (e : E) :
    (G.reorient m).current p e ≠ 0 ↔ G.current p e ≠ 0 := by
  rw [G.reorient_current]
  cases h : m e <;> simp

theorem Network.reorient_twice (G : Network V E) (m : E → Bool) :
    (G.reorient m).reorient m = G := by
  cases G with
  | mk tail head =>
    have ht : (((Network.mk tail head).reorient m).reorient m).tail = tail := by
      funext e
      cases h : m e <;> simp [Network.reorient, h]
    have hh : (((Network.mk tail head).reorient m).reorient m).head = head := by
      funext e
      cases h : m e <;> simp [Network.reorient, h]
    exact congrArg₂ Network.mk ht hh

theorem Network.reorient_reaches_forward (G : Network V E) (m : E → Bool) {a b : V}
    (h : G.Reaches a b) : (G.reorient m).Reaches a b := by
  apply G.reaches_transfer_of_edgePaths (G.reorient m) _ h
  intro e
  apply Relation.ReflTransGen.single
  cases hm : m e
  · exact Or.inl ⟨e, by simp [Network.reorient, hm], by simp [Network.reorient, hm]⟩
  · exact Or.inr ⟨e, by simp [Network.reorient, hm], by simp [Network.reorient, hm]⟩

theorem Network.reorient_reaches_iff (G : Network V E) (m : E → Bool) (a b : V) :
    (G.reorient m).Reaches a b ↔ G.Reaches a b := by
  constructor
  · intro h
    have hh := (G.reorient m).reorient_reaches_forward m h
    rw [G.reorient_twice] at hh
    exact hh
  · exact G.reorient_reaches_forward m

theorem Network.reorient_connected_iff (G : Network V E) (m : E → Bool) :
    (G.reorient m).connectivityGraph.Connected ↔ G.connectivityGraph.Connected := by
  constructor
  · intro h
    exact { nonempty := h.nonempty, preconnected := fun a b =>
      (G.connectivityGraph_reachable a b).mpr ((G.reorient_reaches_iff m a b).mp
        (((G.reorient m).connectivityGraph_reachable a b).mp (h.preconnected a b))) }
  · intro h
    exact { nonempty := h.nonempty, preconnected := fun a b =>
      ((G.reorient m).connectivityGraph_reachable a b).mpr ((G.reorient_reaches_iff m a b).mpr
        ((G.connectivityGraph_reachable a b).mp (h.preconnected a b))) }

theorem Network.reorient_incidence (G : Network V E) (m : E → Bool)
    (R : Type*) [Ring R] (v : V) (e : E) :
    (G.reorient m).incidence R v e = (if m e then -G.incidence R v e else G.incidence R v e) := by
  classical
  cases h : m e <;> simp [Network.incidence, Network.reorient, h]

theorem Network.reorient_energy [Fintype E] (G : Network V E) (m : E → Bool) (p : V → ℝ) :
    (G.reorient m).energy p = G.energy p := by
  unfold Network.energy
  apply Finset.sum_congr rfl
  intro e _
  rw [G.reorient_current]
  cases h : m e <;> simp

theorem Network.reorient_divergence [Fintype E] (G : Network V E) (m : E → Bool) (p : V → ℝ) :
    (G.reorient m).divergence p = G.divergence p := by
  rw [← (G.reorient m).incidence_current_divergence, ← G.incidence_current_divergence]
  funext v
  change (∑ e : E, (G.reorient m).incidence ℝ v e * (G.reorient m).current p e) =
    ∑ e : E, G.incidence ℝ v e * G.current p e
  apply Finset.sum_congr rfl
  intro e _
  rw [G.reorient_incidence, G.reorient_current]
  cases h : m e <;> simp

theorem Network.reorient_unitPotential_iff [Fintype E] (G : Network V E) (m : E → Bool)
    (a b : V) (p : V → ℝ) : (G.reorient m).IsUnitPotential a b p ↔ G.IsUnitPotential a b p := by
  unfold Network.IsUnitPotential
  rw [G.reorient_divergence]

theorem Network.reorient_unitPotential_eq [Fintype V] [Fintype E] (G : Network V E)
    (m : E → Bool) (a b : V) (hne : a ≠ b)
    (hr : ∀ v, G.Reaches v a ∨ G.Reaches v b)
    (hs : ∀ v, (G.reorient m).Reaches v a ∨ (G.reorient m).Reaches v b) :
    (G.reorient m).unitPotential a b hne hs = G.unitPotential a b hne hr := by
  apply G.unitPotential_unique a b hr
  · exact (G.reorient_unitPotential_iff m a b _).mp ((G.reorient m).unitPotential_spec a b hne hs)
  · exact G.unitPotential_spec a b hne hr

theorem Network.reorient_conductance [Fintype V] [Fintype E] (G : Network V E)
    (m : E → Bool) (a b : V) (hne : a ≠ b)
    (hr : ∀ v, G.Reaches v a ∨ G.Reaches v b)
    (hs : ∀ v, (G.reorient m).Reaches v a ∨ (G.reorient m).Reaches v b) :
    (G.reorient m).effectiveConductance a b hne hs = G.effectiveConductance a b hne hr := by
  let p := G.unitPotential a b hne hr
  have hp := G.unitPotential_spec a b hne hr
  have hq := (G.reorient_unitPotential_iff m a b p).mpr hp
  rw [(G.reorient m).effectiveConductance_eq_of_unitPotential a b hne hs p hq,
    G.effectiveConductance_eq_of_unitPotential a b hne hr p hp, G.reorient_divergence]

theorem Network.reorient_incidence_product [Fintype E] (G : Network V E) (D : Network U E)
    (m : E → Bool) : (G.reorient m).incidence ℤ * ((D.reorient m).incidence ℤ)ᵀ =
      G.incidence ℤ * (D.incidence ℤ)ᵀ := by
  ext v u
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [G.reorient_incidence, D.reorient_incidence]
  cases h : m e <;> simp

theorem Network.reorient_orthogonal_iff [Fintype E] (G : Network V E) (D : Network U E)
    (m : E → Bool) : (G.reorient m).IncidenceOrthogonal (D.reorient m) ↔ G.IncidenceOrthogonal D := by
  unfold Network.IncidenceOrthogonal
  rw [G.reorient_incidence_product]

theorem Network.reorient_dual_iff [Fintype V] [Fintype U] [Fintype E]
    (G : Network V E) (D : Network U E) (m : E → Bool) :
    (G.reorient m).IsIncidenceDual (D.reorient m) ↔ G.IsIncidenceDual D := by
  unfold Network.IsIncidenceDual
  rw [G.reorient_orthogonal_iff, G.reorient_connected_iff, D.reorient_connected_iff]

theorem Network.reorient_addPolarEdge (G : Network V E) (m : E → Bool) (a b : V) :
    (G.reorient m).addPolarEdge a b =
      (G.addPolarEdge a b).reorient (fun | none => false | some e => m e) := by
  have ht : ((G.reorient m).addPolarEdge a b).tail =
      ((G.addPolarEdge a b).reorient (fun | none => false | some e => m e)).tail := by
    funext e
    cases e with
    | none => rfl
    | some e => cases h : m e <;> simp [Network.reorient, Network.addPolarEdge, h]
  have hh : ((G.reorient m).addPolarEdge a b).head =
      ((G.addPolarEdge a b).reorient (fun | none => false | some e => m e)).head := by
    funext e
    cases e with
    | none => rfl
    | some e => cases h : m e <;> simp [Network.reorient, Network.addPolarEdge, h]
  exact congrArg₂ Network.mk ht hh

theorem Network.reorient_common_currents (G : Network V E) (D : Network U E)
    (m : E → Bool) (p : V → ℝ) (q : U → ℝ) :
    (D.reorient m).current q = (G.reorient m).current p ↔ D.current q = G.current p := by
  constructor
  · intro h
    funext e
    have he := congrFun h e
    rw [D.reorient_current, G.reorient_current] at he
    cases hm : m e <;> simpa [hm] using he
  · intro h
    funext e
    rw [D.reorient_current, G.reorient_current, h]

theorem Network.reorient_halfOpen_iff (G : Network V E) (D : Network U E)
    (m k : E → Bool) (p : V → ℝ) (q : U → ℝ) (x y : ℝ) (e : E) :
    (G.reorient m).HalfOpenContains (D.reorient k) p q x y e ↔
      G.HalfOpenContains D p q x y e := by
  cases hm : m e <;> cases hk : k e <;>
    simp [Network.HalfOpenContains, Network.reorient, hm, hk, min_comm, max_comm]

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.reorient
#print axioms Theorie.Reseaux.Network.reorient_current
#print axioms Theorie.Reseaux.Network.reorient_abs_current
#print axioms Theorie.Reseaux.Network.reorient_active_iff
#print axioms Theorie.Reseaux.Network.reorient_twice
#print axioms Theorie.Reseaux.Network.reorient_reaches_forward
#print axioms Theorie.Reseaux.Network.reorient_reaches_iff
#print axioms Theorie.Reseaux.Network.reorient_connected_iff
#print axioms Theorie.Reseaux.Network.reorient_incidence
#print axioms Theorie.Reseaux.Network.reorient_energy
#print axioms Theorie.Reseaux.Network.reorient_divergence
#print axioms Theorie.Reseaux.Network.reorient_unitPotential_iff
#print axioms Theorie.Reseaux.Network.reorient_unitPotential_eq
#print axioms Theorie.Reseaux.Network.reorient_conductance
#print axioms Theorie.Reseaux.Network.reorient_incidence_product
#print axioms Theorie.Reseaux.Network.reorient_orthogonal_iff
#print axioms Theorie.Reseaux.Network.reorient_dual_iff
#print axioms Theorie.Reseaux.Network.reorient_addPolarEdge
#print axioms Theorie.Reseaux.Network.reorient_common_currents
#print axioms Theorie.Reseaux.Network.reorient_halfOpen_iff
