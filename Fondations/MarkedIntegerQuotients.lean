import Fondations.IntegerPolarQuotient

/-! # Marked integer modules and their quotients -/

namespace Theorie.Reseaux

variable {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N]

/-- Respect the distinguished element itself. -/
def PreservesMarkedClass (f : M ≃ₗ[ℤ] N) (p : M) (q : N) : Prop :=
  f p = q

/-- Respect the element up to reversal of its sign. -/
def PreservesMarkedClassUpToSign (f : M ≃ₗ[ℤ] N) (p : M) (q : N) : Prop :=
  f p = q ∨ f p = -q

/-- Respect the cyclic submodule, not necessarily its particular generator. -/
def PreservesMarkedSpan (f : M ≃ₗ[ℤ] N) (p : M) (q : N) : Prop :=
  Submodule.map f.toLinearMap (Submodule.span ℤ {p}) = Submodule.span ℤ {q}

theorem PreservesMarkedClass.upToSign {f : M ≃ₗ[ℤ] N} {p : M} {q : N}
    (h : PreservesMarkedClass f p q) : PreservesMarkedClassUpToSign f p q :=
  Or.inl h

theorem integerSpan_neg (q : N) : Submodule.span ℤ {-q} = Submodule.span ℤ {q} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    have hx' : x = -q := Set.mem_singleton_iff.mp hx
    rw [hx']
    exact (Submodule.span ℤ {q}).neg_mem (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro x hx
    have hx' : x = q := Set.mem_singleton_iff.mp hx
    rw [hx']
    have hn : -q ∈ Submodule.span ℤ {-q} := Submodule.subset_span (by simp)
    simpa using (Submodule.span ℤ {-q}).neg_mem hn

theorem PreservesMarkedClassUpToSign.preservesSpan {f : M ≃ₗ[ℤ] N} {p : M} {q : N}
    (h : PreservesMarkedClassUpToSign f p q) : PreservesMarkedSpan f p q := by
  unfold PreservesMarkedSpan
  rw [Submodule.map_span, Set.image_singleton]
  change Submodule.span ℤ {f p} = Submodule.span ℤ {q}
  rcases h with hp | hp
  · rw [hp]
  · rw [hp, integerSpan_neg]

/-- An equivalence of marked submodules induces an equivalence of quotients. -/
noncomputable def markedQuotientEquiv (f : M ≃ₗ[ℤ] N) (p : M) (q : N)
    (h : PreservesMarkedSpan f p q) :
    (M ⧸ Submodule.span ℤ {p}) ≃ₗ[ℤ] (N ⧸ Submodule.span ℤ {q}) := by
  let e : (M ⧸ Submodule.span ℤ {p}) ≃+ (N ⧸ Submodule.span ℤ {q}) := by
    letI : Module ℤ (M ⧸ Submodule.span ℤ {p}) :=
      Submodule.Quotient.module (Submodule.span ℤ {p})
    letI : Module ℤ (N ⧸ Submodule.span ℤ {q}) :=
      Submodule.Quotient.module (Submodule.span ℤ {q})
    exact (Submodule.Quotient.equiv _ _ f h).toAddEquiv
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun r x => map_zsmul e r x }

#print axioms PreservesMarkedClass
#print axioms PreservesMarkedClassUpToSign
#print axioms PreservesMarkedSpan
#print axioms PreservesMarkedClass.upToSign
#print axioms integerSpan_neg
#print axioms PreservesMarkedClassUpToSign.preservesSpan
#print axioms markedQuotientEquiv

end Theorie.Reseaux
