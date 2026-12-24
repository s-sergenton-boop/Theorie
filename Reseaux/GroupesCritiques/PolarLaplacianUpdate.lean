import Reseaux.GroundedIntegerSystems
import Reseaux.PolarCrossIncidence

/-! # The grounded rank-one update under adding the polar edge -/

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem Network.laplacian_addPolarEdge_mulVec (G : Network V E) (a b : V)
    (u : V → ℤ) (v : V) :
    ((G.addPolarEdge a b).laplacian ℤ *ᵥ u) v =
      (G.laplacian ℤ *ᵥ u) v +
        (u a-u b) * ((if a = v then (1 : ℤ) else 0) - (if b = v then 1 else 0)) := by
  have he : (fun e => (((G.addPolarEdge a b).incidence ℤ)ᵀ *ᵥ u) (some e)) =
      (G.incidence ℤ)ᵀ *ᵥ u := by
    funext e
    calc
      _ = u (G.tail e) - u (G.head e) :=
        (G.addPolarEdge a b).transpose_incidence_mulVec u (some e)
      _ = _ := (G.transpose_incidence_mulVec u e).symm
  have hn : (((G.addPolarEdge a b).incidence ℤ)ᵀ *ᵥ u) none = u a-u b :=
    (G.addPolarEdge a b).transpose_incidence_mulVec u none
  calc
    _ = (G.addPolarEdge a b).incidence ℤ v none *
        (((G.addPolarEdge a b).incidence ℤ)ᵀ *ᵥ u) none +
        (G.incidence ℤ *ᵥ (fun e =>
          (((G.addPolarEdge a b).incidence ℤ)ᵀ *ᵥ u) (some e))) v := by
      rw [Network.laplacian, ← Matrix.mulVec_mulVec,
        G.incidence_mulVec_addPolarEdge a b]
    _ = _ := by
      rw [hn,he,Matrix.mulVec_mulVec,← Network.laplacian,
        Network.incidence_addPolarEdge_none]
      ring

/-- Grounding at b makes the new column exactly the unit source at a. -/
theorem Network.reducedLaplacian_addPolarEdge_mulVec (G : Network V E) (a b : V)
    (z : {v : V // v ∉ ({b} : Finset V)} → ℤ) :
    (G.addPolarEdge a b).reducedLaplacian {b} ℤ *ᵥ z =
      G.reducedLaplacian {b} ℤ *ᵥ z +
        (zeroExtend {b} z a) • groundedSource a b := by
  funext v
  change ((G.addPolarEdge a b).reducedLaplacian {b} ℤ *ᵥ z) v =
    (G.reducedLaplacian {b} ℤ *ᵥ z) v +
      zeroExtend {b} z a * groundedSource a b v
  rw [Network.reducedLaplacian_mulVec, Network.reducedLaplacian_mulVec,
    G.laplacian_addPolarEdge_mulVec]
  have hb : v.val ≠ b := by simpa using v.property
  have hz : zeroExtend {b} z b = 0 := zeroExtend_boundary _ _ (by simp)
  have hs : ((if a = v.val then (1 : ℤ) else 0) - (if b = v.val then 1 else 0)) =
      groundedSource a b v := by
    rw [ite_eq_right hb.symm, sub_zero]
    unfold groundedSource
    by_cases h : a = v.val
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [hz,sub_zero,hs]

#print axioms Network.laplacian_addPolarEdge_mulVec
#print axioms Network.reducedLaplacian_addPolarEdge_mulVec

end Theorie.Reseaux
