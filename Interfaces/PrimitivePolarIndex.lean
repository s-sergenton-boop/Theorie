import Interfaces.PrimitiveCriticalGroupCard

/-! # The polar index in every compatible presentation -/

namespace Theorie.Pavages

open Theorie.Reseaux HorizontalSides

variable {W H : ℝ} {n : ℕ}

/-- The index itself supplies the common multiplier, not just an existential
witness; this holds also for networks with separate same-height vertices. -/
theorem Tiling.primitive_polarIndex_counts_of_network (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Network V (Fin n)) (top bot : V) (hne : top ≠ bot)
    (hr : ∀ v, G.Reaches v bot) (p : V → ℝ)
    (htop : p top = H) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hc : ∀ i, G.current p i = (T.tile i).side)
    (hflux : G.divergence p top = W) :
    0 < G.polarIndex top bot ∧
      Nat.card (G.CriticalGroup bot) = G.polarIndex top bot * w ∧
      (G.rootedSpanningForests {top,bot}).card = G.polarIndex top bot * h ∧
      G.treeForestFactor top bot = G.polarIndex top bot * Nat.gcd w h ∧
      ((G.addPolarEdge top bot).spanningTrees top).card = G.polarIndex top bot * (w+h) := by
  obtain ⟨m,hm,ht,hf,hk,hcpl⟩ := T.primitive_counts_and_factor_of_network hp hw hh
    G top bot hne hr p htop hbot hkir hc hflux
  have ho := T.primitive_polarClass_order_of_network hp hw G top bot hr p hbot hkir hc hflux
  have he := G.polar_order_mul_index_eq_trees top bot hr
  rw [ho, ht, Nat.mul_comm m w] at he
  have hwpos : 0 < w := by
    have hh' := T.width_pos
    rw [hw] at hh'
    exact_mod_cast hh'
  have hi : G.polarIndex top bot = m := mul_left_cancel₀ hwpos.ne' he
  rw [hi, G.criticalGroup_card bot hr]
  exact ⟨hm,ht,hf,hk,hcpl⟩

theorem Tiling.primitive_component_polarIndex_counts (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ)) :
    letI : Fintype (HComponent T) := @Fintype.ofFinite _ (finite_components T)
    letI : DecidableEq (HComponent T) := Classical.decEq _
    let G := componentNetwork T
    let a := topPole T
    let b := bottomPole T
    0 < G.polarIndex a b ∧
      Nat.card (G.CriticalGroup b) = G.polarIndex a b * w ∧
      (G.rootedSpanningForests {a,b}).card = G.polarIndex a b * h ∧
      G.treeForestFactor a b = G.polarIndex a b * Nat.gcd w h ∧
      ((G.addPolarEdge a b).spanningTrees a).card = G.polarIndex a b * (w+h) := by
  classical
  let : Fintype (HComponent T) := @Fintype.ofFinite _ (finite_components T)
  exact T.primitive_polarIndex_counts_of_network hp hw hh (componentNetwork T)
    (topPole T) (bottomPole T) (topPole_ne_bottomPole T)
    (fun v => componentNetwork_connected T v (bottomPole T)) (componentPotential T)
    (componentPotential_top T) (componentPotential_bottom T)
    (fun v ht hb => componentNetwork_kirchhoff T v hb ht)
    (componentNetwork_current T) (componentNetwork_top T)

#print axioms Tiling.primitive_polarIndex_counts_of_network
#print axioms Tiling.primitive_component_polarIndex_counts

end Theorie.Pavages
