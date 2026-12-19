import Fondations.WeightedCauchyBinet
import Mathlib.Data.Finset.Sort

/-! # Transport of ordered enumerations and permutation signs -/

namespace Theorie.Reseaux

/-- Increasing relabellings preserve the ordered enumeration of a finite subset. -/
theorem orderEmbOfFin_transport {U W : Type*}
    [LinearOrder U] [LinearOrder W]
    (P : Finset U) (Q : Finset W) (e : U ≃ W)
    (he : StrictMono e) (hm : ∀ u : U, u ∈ P ↔ e u ∈ Q)
    {k : ℕ} (hp : P.card = k) (hq : Q.card = k) (i : Fin k) :
    e (P.orderEmbOfFin hp i) = Q.orderEmbOfFin hq i := by
  have hh : (fun j : Fin k => e (P.orderEmbOfFin hp j)) =
      (Q.orderEmbOfFin hq : Fin k → W) := by
    apply Finset.orderEmbOfFin_unique hq
    · intro j
      exact (hm _).mp (P.orderEmbOfFin_mem hp j)
    · exact he.comp (P.orderEmbOfFin hp).strictMono
  exact congrFun hh i

#print axioms orderEmbOfFin_transport


/-- Ordered enumeration commutes with transport of its index cardinality. -/
theorem orderEmbOfFin_cast {W : Type*} [LinearOrder W]
    (S : Finset W) {k l : ℕ} (hk : S.card = k) (hl : S.card = l)
    (h : k = l) (i : Fin k) :
    S.orderEmbOfFin hk i = S.orderEmbOfFin hl (Fin.cast h i) := by
  subst l
  rfl

#print axioms orderEmbOfFin_cast

/-- Transport of a finite permutation along an equality of cardinalities preserves its sign. -/
theorem sign_finPerm_of_cast_commutes {k l : ℕ}
    (h : k = l) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    (hc : ∀ i, Fin.cast h (σ i) = τ (Fin.cast h i)) :
    Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
  subst l
  have he : σ = τ := by
    apply Equiv.ext
    intro i
    simpa using hc i
  rw [he]


#print axioms sign_finPerm_of_cast_commutes

end Theorie.Reseaux
