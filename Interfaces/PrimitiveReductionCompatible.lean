import Interfaces.PrimitivePolarIndex
import Reseaux.GroupesCritiques.CurrentReductionCritical

/-! # Full-current reduction in every compatible primitive presentation. -/

namespace Theorie.Pavages

open Theorie.Reseaux

variable {W H : ℝ} {n : ℕ}

/-- The intrinsic content, not a chosen multiplier, gives the full
dimensions and completion count for any compatible primitive tiling. -/
theorem Tiling.primitive_currentReduction_counts_of_network (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Network V (Fin n)) (top bot : V) (hne : top ≠ bot)
    (hr : ∀ v, G.Reaches v bot) (p : V → ℝ)
    (htop : p top = H) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hc : ∀ i, G.current p i = (T.tile i).side)
    (hflux : G.divergence p top = W) :
    0 < G.currentReduction top bot ∧
      (G.spanningTrees bot).card = G.currentReduction top bot * w ∧
      (G.rootedSpanningForests {top,bot}).card = G.currentReduction top bot * h ∧
      G.treeForestFactor top bot = G.currentReduction top bot * Nat.gcd w h ∧
      ((G.addPolarEdge top bot).spanningTrees top).card = G.currentReduction top bot * (w+h) := by
  have he := T.primitive_polarIndex_counts_of_network hp hw hh G top bot hne hr p htop hbot hkir hc hflux
  rw [G.criticalGroup_card bot hr, ← G.currentReduction_eq_polarIndex top bot hne hr] at he
  exact he

#print axioms Tiling.primitive_currentReduction_counts_of_network

end Theorie.Pavages
