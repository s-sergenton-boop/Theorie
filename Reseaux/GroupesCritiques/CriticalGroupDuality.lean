import Fondations.IncidenceCokernel
import Graphes.GroundedIncidenceLattices
import Reseaux.GroupesCritiques.CriticalGroup

/-! # Integral critical group duality
Both dual networks have the same integral edge quotient, with the cycle
and cut lattices interchanged.
-/

open scoped Matrix

namespace Theorie.Reseaux

variable {V U E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The edge quotient does not depend on a choice of ground vertex. -/
abbrev Network.EdgeCriticalQuotient (G : Network V E) :=
  (E → ℤ) ⧸ (G.intCycleLattice ⊔ G.intCutLattice)

noncomputable def Network.edgeCriticalEquiv (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    G.EdgeCriticalQuotient ≃ₗ[ℤ] G.CriticalGroup b := by
  let A := G.reducedIncidence {b} ℤ
  have he : LinearMap.ker A.mulVecLin ⊔ LinearMap.range (Aᵀ).mulVecLin =
      G.intCycleLattice ⊔ G.intCutLattice := by
    exact congrArg₂ (· ⊔ ·) (G.reducedIncidence_ker_eq_intCycleLattice b)
      (G.reducedIncidence_transpose_range_eq_intCutLattice b)
  have hL : A * Aᵀ = G.reducedLaplacian {b} ℤ :=
    (G.reducedLaplacian_eq_reducedIncidence_gram {b} ℤ).symm
  have heL : LinearMap.range (A * Aᵀ).mulVecLin =
      LinearMap.range (G.reducedLaplacian {b} ℤ).mulVecLin := by rw [hL]
  exact ((G.intCycleLattice ⊔ G.intCutLattice).quotEquivOfEq _ he.symm).trans
    ((gramCokernelEquiv A (G.reducedIncidence_surjective b hr)).trans
      ((LinearMap.range (A * Aᵀ).mulVecLin).quotEquivOfEq _
        heL))

/-- In a connected network different grounds give isomorphic critical groups. -/
noncomputable def Network.criticalGroupChangeGround (G : Network V E) (a b : V)
    (hc : G.connectivityGraph.Connected) :
    G.CriticalGroup a ≃ₗ[ℤ] G.CriticalGroup b :=
  (G.edgeCriticalEquiv a
    (fun v => (G.connectivityGraph_reachable v a).mp (hc.preconnected v a))).symm.trans
      (G.edgeCriticalEquiv b
        (fun v => (G.connectivityGraph_reachable v b).mp (hc.preconnected v b)))

variable [Fintype U] [DecidableEq U]

/-- Incidence-dual connected networks have linearly equivalent critical
groups over ℤ, including when there are loops or parallel edge indices. -/
noncomputable def Network.IsIncidenceDual.criticalGroupEquiv
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D) (a : V) (b : U) :
    G.CriticalGroup a ≃ₗ[ℤ] D.CriticalGroup b := by
  have he : G.intCycleLattice ⊔ G.intCutLattice =
      D.intCycleLattice ⊔ D.intCutLattice := by
    rw [h.intCutLattice_eq_intCycleLattice,h.intCycleLattice_eq_intCutLattice,sup_comm]
  exact (G.edgeCriticalEquiv a
    (fun v => (G.connectivityGraph_reachable v a).mp (h.2.1.preconnected v a))).symm.trans
    (((G.intCycleLattice ⊔ G.intCutLattice).quotEquivOfEq _ he).trans
      (D.edgeCriticalEquiv b
        (fun v => (D.connectivityGraph_reachable v b).mp (h.2.2.1.preconnected v b))))

#print axioms Network.EdgeCriticalQuotient
#print axioms Network.edgeCriticalEquiv
#print axioms Network.criticalGroupChangeGround
#print axioms Network.IsIncidenceDual.criticalGroupEquiv

end Theorie.Reseaux
