import Fondations.MarkedIntegerQuotients
import Certification.IntegerSmithCokernel
import Mathlib.SetTheory.Cardinal.Finite

/-! # Cyclic marked quotients certified by surjective coordinates -/

namespace Theorie.Reseaux

/-- A coordinate in a Smith product can be reduced modulo any divisor
of its factor. -/
noncomputable def smithCoordinateReduction {ι : Type*}
    (d : ι → ℕ) (i : ι) (m : ℕ) (hd : m ∣ d i) :
    (∀ j, ZMod (d j)) →ₗ[ℤ] ZMod m :=
  ({ toFun := fun x => ZMod.castHom hd (ZMod m) (x i)
     map_zero' := map_zero _
     map_add' := fun x y => map_add _ (x i) (y i) } :
    (∀ j, ZMod (d j)) →+ ZMod m).toIntLinearMap

theorem smithCoordinateReduction_surjective {ι : Type*}
    (d : ι → ℕ) (i : ι) (m : ℕ) (hd : m ∣ d i) :
    Function.Surjective (smithCoordinateReduction d i m hd) := by
  classical
  intro y
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective hd y
  refine ⟨Pi.single i x,?_⟩
  change ZMod.castHom hd (ZMod m) ((Pi.single i x : ∀ j, ZMod (d j)) i) = y
  simpa using hx

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-- A surjective coordinate killing the marked element identifies the
quotient with a cyclic group, provided its cardinal is already known. -/
noncomputable def markedQuotientEquivZMod (p : M) (m : ℕ) [NeZero m]
    (f : M →ₗ[ℤ] ZMod m) (hs : Function.Surjective f) (hp : f p = 0)
    (hc : Nat.card (M ⧸ Submodule.span ℤ {p}) = m) :
    (M ⧸ Submodule.span ℤ {p}) ≃ₗ[ℤ] ZMod m := by
  let P := Submodule.span ℤ {p}
  have hk : P ≤ f.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    have he : x = p := Set.mem_singleton_iff.mp hx
    subst x
    exact hp
  let e : (M ⧸ P) ≃+ ZMod m := by
    letI : Module ℤ (M ⧸ P) := Submodule.Quotient.module P
    let g := P.liftQ f hk
    have hgs : Function.Surjective g := by
      intro y
      obtain ⟨x,hx⟩ := hs y
      exact ⟨P.mkQ x, (Submodule.liftQ_apply P f x).trans hx⟩
    letI : Finite (M ⧸ P) := Nat.finite_of_card_ne_zero (by
      change Nat.card (M ⧸ Submodule.span ℤ {p}) ≠ 0
      rw [hc]
      exact NeZero.ne m)
    have hcard : Nat.card (M ⧸ P) = Nat.card (ZMod m) := by
      rw [show Nat.card (M ⧸ P) = m from hc, Nat.card_eq_fintype_card, ZMod.card]
    exact (LinearEquiv.ofBijective g
      ((Nat.bijective_iff_surjective_and_card g).mpr ⟨hgs,hcard⟩)).toAddEquiv
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun r x => map_zsmul e r x }

#print axioms smithCoordinateReduction
#print axioms smithCoordinateReduction_surjective
#print axioms markedQuotientEquivZMod

end Theorie.Reseaux
