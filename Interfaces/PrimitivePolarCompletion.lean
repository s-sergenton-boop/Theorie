import Interfaces.PrimitivePolarIndex
import Reseaux.GroupesCritiques.CriticalPolarQuotient

/-! # The polar class in a completed compatible primitive network -/

namespace Theorie.Pavages

open Theorie.Reseaux

variable {W H : ℝ} {n : ℕ}

theorem Tiling.primitive_completed_polarClass_order_of_network (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Network V (Fin n)) (a b : V) (hne : a ≠ b)
    (hr : ∀ v, G.Reaches v b) (p : V → ℝ)
    (htop : p a = H) (hbot : p b = 0)
    (hkir : ∀ v, v ≠ a → v ≠ b → G.divergence p v = 0)
    (hc : ∀ i, G.current p i = (T.tile i).side)
    (hflux : G.divergence p a = W) :
    addOrderOf ((G.addPolarEdge a b).polarClass a b) = w+h := by
  obtain ⟨hm,_,_,_,ht⟩ := T.primitive_polarIndex_counts_of_network hp hw hh G a b hne
    hr p htop hbot hkir hc hflux
  have hr' (v : V) : (G.addPolarEdge a b).Reaches v b :=
    (G.addPolarEdge_reaches_iff a b (hr a) v b).mpr (hr v)
  have he := (G.addPolarEdge a b).polar_order_mul_index_eq_trees a b hr'
  rw [G.polarIndex_addPolarEdge a b, (G.addPolarEdge a b).spanningTrees_eq b a,
    ht, Nat.mul_comm (G.polarIndex a b) (w+h)] at he
  exact mul_right_cancel₀ hm.ne' he

#print axioms Tiling.primitive_completed_polarClass_order_of_network

end Theorie.Pavages
