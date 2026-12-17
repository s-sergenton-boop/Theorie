import Reseaux.GroupesCritiques.CriticalGroupDuality

/-! # Naturality of the edge presentation of the critical group -/

open scoped Matrix

namespace Theorie.Reseaux

/-- Transport along equality of submodules preserves the class of a vector. -/
theorem integerQuotEquivOfEq_mkQ {M : Type*} [AddCommGroup M] [Module ℤ M]
    (P Q : Submodule ℤ M) (h : P = Q) (x : M) :
    P.quotEquivOfEq Q h (P.mkQ x) = Q.mkQ x := by
  subst Q
  rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Gram presentation sends an edge vector to its image under the matrix. -/
theorem gramCokernelEquiv_class (A : Matrix ι κ ℤ)
    (h : Function.Surjective A.mulVecLin) (x : κ → ℤ) :
    gramCokernelEquiv A h
        ((LinearMap.ker A.mulVecLin ⊔ LinearMap.range (Aᵀ).mulVecLin).mkQ x) =
      (LinearMap.range (A * Aᵀ).mulVecLin).mkQ (A *ᵥ x) := by
  unfold gramCokernelEquiv
  rw [LinearEquiv.trans_apply, integerQuotEquivOfEq_mkQ]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The canonical edge quotient equivalence is induced by grounded incidence. -/
theorem Network.edgeCriticalEquiv_class (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (x : E → ℤ) :
    G.edgeCriticalEquiv b hr ((G.intCycleLattice ⊔ G.intCutLattice).mkQ x) =
      integerMatrixClass (G.reducedLaplacian {b} ℤ)
        (G.reducedIncidence {b} ℤ *ᵥ x) := by
  unfold Network.edgeCriticalEquiv
  simp only [LinearEquiv.trans_apply, integerQuotEquivOfEq_mkQ,
    gramCokernelEquiv_class, integerMatrixClass]

/-- Class of a signed oriented edge, using its chosen direction. -/
noncomputable def Network.edgeClass (G : Network V E) [DecidableEq E] (e : E) :
    G.EdgeCriticalQuotient :=
  (G.intCycleLattice ⊔ G.intCutLattice).mkQ (Pi.single e 1)

theorem Network.edgeCriticalEquiv_edgeClass (G : Network V E) [DecidableEq E]
    (b : V) (hr : ∀ v, G.Reaches v b) (e : E) :
    G.edgeCriticalEquiv b hr (G.edgeClass e) =
      G.polarClass (G.tail e) b - G.polarClass (G.head e) b := by
  have he : G.reducedIncidence {b} ℤ *ᵥ Pi.single e 1 =
      groundedSource (G.tail e) b - groundedSource (G.head e) b := by
    rw [Matrix.mulVec_single_one]
    funext v
    by_cases ht : G.tail e = v.val <;> by_cases hh : G.head e = v.val <;>
      simp [Matrix.col, Network.reducedIncidence, Network.incidence, groundedSource,
        ht, hh, eq_comm]
  rw [Network.edgeClass, G.edgeCriticalEquiv_class, he]
  change (LinearMap.range (G.reducedLaplacian {b} ℤ).mulVecLin).mkQ
      (groundedSource (G.tail e) b - groundedSource (G.head e) b) = _
  exact map_sub _ _ _

/-- A class whose tail is the source and whose head is the ground is polar. -/
theorem Network.edgeCriticalEquiv_polarEdge (G : Network V E) [DecidableEq E]
    (a b : V) (hr : ∀ v, G.Reaches v b) (e : E)
    (ht : G.tail e = a) (hh : G.head e = b) :
    G.edgeCriticalEquiv b hr (G.edgeClass e) = G.polarClass a b := by
  have hz : groundedSource b b = 0 := by
    funext v
    have hv : v.val ≠ b := by simpa using v.property
    simp [groundedSource, hv]
  rw [G.edgeCriticalEquiv_edgeClass, ht, hh]
  have hp : G.polarClass b b = 0 := by
    unfold Network.polarClass integerMatrixClass
    rw [hz, map_zero]
  rw [hp, sub_zero]

/-- Reversing the endpoint convention negates the polar class. -/
theorem Network.edgeCriticalEquiv_reversePolarEdge (G : Network V E) [DecidableEq E]
    (a b : V) (hr : ∀ v, G.Reaches v b) (e : E)
    (ht : G.tail e = b) (hh : G.head e = a) :
    G.edgeCriticalEquiv b hr (G.edgeClass e) = -G.polarClass a b := by
  have hz : groundedSource b b = 0 := by
    funext v
    have hv : v.val ≠ b := by simpa using v.property
    simp [groundedSource, hv]
  rw [G.edgeCriticalEquiv_edgeClass, ht, hh]
  have hp : G.polarClass b b = 0 := by
    unfold Network.polarClass integerMatrixClass
    rw [hz, map_zero]
  rw [hp, zero_sub]

#print axioms integerQuotEquivOfEq_mkQ
#print axioms gramCokernelEquiv_class
#print axioms Network.edgeCriticalEquiv_class
#print axioms Network.edgeClass
#print axioms Network.edgeCriticalEquiv_edgeClass
#print axioms Network.edgeCriticalEquiv_polarEdge
#print axioms Network.edgeCriticalEquiv_reversePolarEdge

end Theorie.Reseaux
