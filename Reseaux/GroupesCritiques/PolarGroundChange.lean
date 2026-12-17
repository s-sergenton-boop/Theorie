import Reseaux.GroupesCritiques.CriticalMarkedDuality

/-! # Bases at different grounded vertices and polar reversal -/

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem Network.polarClass_self (G : Network V E) (b : V) :
    G.polarClass b b = 0 := by
  have hz : groundedSource b b = 0 := by
    funext v
    have hv : v.val ≠ b := by simpa using v.property
    simp [groundedSource, hv]
  unfold Network.polarClass integerMatrixClass
  rw [hz, map_zero]

/-- A path flow represents the difference of the sources at its endpoints
relative to any ground. -/
theorem Network.edgeCriticalEquiv_sourceDifference (G : Network V E)
    (a b r : V) (hr : ∀ v, G.Reaches v r) (j : E → ℤ)
    (hj : G.incidence ℤ *ᵥ j =
      fun v => (if a = v then (1 : ℤ) else 0) - (if b = v then 1 else 0)) :
    G.edgeCriticalEquiv r hr ((G.intCycleLattice ⊔ G.intCutLattice).mkQ j) =
      G.polarClass a r - G.polarClass b r := by
  have he : G.reducedIncidence {r} ℤ *ᵥ j =
      groundedSource a r - groundedSource b r := by
    funext v
    change (G.incidence ℤ *ᵥ j) v.val = _
    rw [hj]
    by_cases ha : a = v.val <;> by_cases hb : b = v.val <;>
      simp [groundedSource, ha, hb, eq_comm]
  rw [G.edgeCriticalEquiv_class, he]
  change (LinearMap.range (G.reducedLaplacian {r} ℤ).mulVecLin).mkQ
    (groundedSource a r - groundedSource b r) = _
  exact map_sub _ _ _

/-- Changing the ground transports a polar class as a difference, not as
a new source at only one vertex. -/
theorem Network.criticalGroupChangeGround_polarClass (G : Network V E)
    (a b r : V) (hc : G.connectivityGraph.Connected) :
    G.criticalGroupChangeGround b r hc (G.polarClass a b) =
      G.polarClass a r - G.polarClass b r := by
  let hrB : ∀ v, G.Reaches v b :=
    fun v => (G.connectivityGraph_reachable v b).mp (hc.preconnected v b)
  let hrR : ∀ v, G.Reaches v r :=
    fun v => (G.connectivityGraph_reachable v r).mp (hc.preconnected v r)
  obtain ⟨j,hj⟩ := G.incidence_image_source_difference (hrB a)
  have he := G.edgeCriticalEquiv_sourceDifference a b b hrB j hj
  rw [G.polarClass_self, sub_zero] at he
  rw [← he]
  unfold Network.criticalGroupChangeGround
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact G.edgeCriticalEquiv_sourceDifference a b r hrR j hj

theorem Network.criticalGroupChangeGround_reversePolarClass (G : Network V E)
    (a b : V) (hc : G.connectivityGraph.Connected) :
    G.criticalGroupChangeGround b a hc (G.polarClass a b) = -G.polarClass b a := by
  rw [G.criticalGroupChangeGround_polarClass, G.polarClass_self, zero_sub]

noncomputable def Network.polarQuotientReversePolesEquiv (G : Network V E)
    (a b : V) (hc : G.connectivityGraph.Connected) :
    G.PolarQuotient a b ≃ₗ[ℤ] G.PolarQuotient b a :=
  markedQuotientEquiv (G.criticalGroupChangeGround b a hc)
    (G.polarClass a b) (G.polarClass b a)
    (PreservesMarkedClassUpToSign.preservesSpan
      (Or.inr (G.criticalGroupChangeGround_reversePolarClass a b hc)))

#print axioms Network.polarClass_self
#print axioms Network.edgeCriticalEquiv_sourceDifference
#print axioms Network.criticalGroupChangeGround_polarClass
#print axioms Network.criticalGroupChangeGround_reversePolarClass
#print axioms Network.polarQuotientReversePolesEquiv

end Theorie.Reseaux
