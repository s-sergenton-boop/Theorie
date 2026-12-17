import Interfaces.PrimitivePotentialDenominators
import Reseaux.GroupesCritiques.CriticalGroup

/-! # Exact order of the polar class of a primitive tiling -/

namespace Theorie.Pavages

open Theorie.Reseaux HorizontalSides

variable {W H : ℝ} {n : ℕ}

/-- The order of the polar source class equals the primitive width, for
every compatible network connected to its sink. -/
theorem Tiling.primitive_polarClass_order_of_network (T : Tiling W H n)
    (hp : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Network V (Fin n)) (top bot : V)
    (hr : ∀ v, G.Reaches v bot)
    (p : V → ℝ) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hc : ∀ i, G.current p i = (T.tile i).side)
    (hflux : G.divergence p top = W) :
    addOrderOf (G.polarClass top bot) = w :=
  addOrderOf_eq_of_multiples_iff _ w (fun D =>
    (G.polarClass_nsmul_zero_iff top bot D).trans
      (T.primitive_grounded_source_iff hp hw G top bot hr p hbot hkir hc hflux D))

theorem Tiling.primitive_level_polarClass_order (T : Tiling W H n)
    (hp : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ)) :
    addOrderOf (T.levelNetwork.polarClass T.topLevel T.bottomLevel) = w :=
  addOrderOf_eq_of_multiples_iff _ w (fun D =>
    (T.levelNetwork.polarClass_nsmul_zero_iff T.topLevel T.bottomLevel D).trans
      (T.primitive_level_grounded_source_iff hp hw D))

theorem Tiling.primitive_component_polarClass_order (T : Tiling W H n)
    (hp : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ)) :
    letI : Fintype (HComponent T) := @Fintype.ofFinite _ (finite_components T)
    letI : DecidableEq (HComponent T) := Classical.decEq _
    addOrderOf ((componentNetwork T).polarClass (topPole T) (bottomPole T)) = w := by
  classical
  let : Fintype (HComponent T) := @Fintype.ofFinite _ (finite_components T)
  exact T.primitive_polarClass_order_of_network hp hw (componentNetwork T)
    (topPole T) (bottomPole T)
    (fun v => componentNetwork_connected T v (bottomPole T)) (componentPotential T)
    (componentPotential_bottom T) (fun v ht hb => componentNetwork_kirchhoff T v hb ht)
    (componentNetwork_current T) (componentNetwork_top T)

#print axioms Tiling.primitive_polarClass_order_of_network
#print axioms Tiling.primitive_level_polarClass_order
#print axioms Tiling.primitive_component_polarClass_order

end Theorie.Pavages
