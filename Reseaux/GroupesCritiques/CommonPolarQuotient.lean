import Reseaux.GroupesCritiques.CriticalMarkedDuality
import Reseaux.GroupesCritiques.ReversePolarCompletion

/-! # Common polar quotient of the two original electrical networks -/

namespace Theorie.Reseaux

variable {V U E : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype E]

/-- With common edge indices, duality after oppositely oriented polar
completion identifies the original polar quotients, not only their sizes. -/
noncomputable def Network.commonPolarQuotientEquiv
    (G : Network V E) (D : Network U E) (a b : V) (c d : U)
    (h : (G.addPolarEdge a b).IsIncidenceDual (D.addPolarEdge d c)) :
    G.PolarQuotient a b ≃ₗ[ℤ] D.PolarQuotient c d :=
  (G.polarQuotientCompletionEquiv a b).trans
    ((h.polarQuotientEquiv a b c d none (Or.inl ⟨rfl,rfl⟩)
      (Or.inr ⟨rfl,rfl⟩)).trans
        (D.polarQuotientReverseCompletionEquiv c d).symm)

/-- The marked equivalence on the completed groups sends the horizontal
polar class to the negative of the vertical class in this convention. -/
theorem Network.completedCriticalEquiv_polarClass
    (G : Network V E) (D : Network U E) (a b : V) (c d : U)
    (h : (G.addPolarEdge a b).IsIncidenceDual (D.addPolarEdge d c)) :
    h.criticalGroupEquiv b d ((G.addPolarEdge a b).polarClass a b) =
      -(D.addPolarEdge d c).polarClass c d := by
  classical
  let hrG : ∀ v, (G.addPolarEdge a b).Reaches v b :=
    fun v => ((G.addPolarEdge a b).connectivityGraph_reachable v b).mp (h.2.1.preconnected v b)
  let hrD : ∀ v, (D.addPolarEdge d c).Reaches v d :=
    fun v => ((D.addPolarEdge d c).connectivityGraph_reachable v d).mp (h.2.2.1.preconnected v d)
  have he := h.criticalGroupEquiv_edgeClass b d none
  change h.criticalGroupEquiv b d
      ((G.addPolarEdge a b).edgeCriticalEquiv b hrG ((G.addPolarEdge a b).edgeClass none)) =
    (D.addPolarEdge d c).edgeCriticalEquiv d hrD ((D.addPolarEdge d c).edgeClass none) at he
  rw [(G.addPolarEdge a b).edgeCriticalEquiv_polarEdge a b hrG none rfl rfl,
    (D.addPolarEdge d c).edgeCriticalEquiv_reversePolarEdge c d hrD none rfl rfl] at he
  exact he

#print axioms Network.commonPolarQuotientEquiv
#print axioms Network.completedCriticalEquiv_polarClass

end Theorie.Reseaux
