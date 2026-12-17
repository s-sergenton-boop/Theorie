import Reseaux.GroupesCritiques.CriticalEdgeClasses
import Reseaux.GroupesCritiques.CriticalPolarQuotient
import Fondations.MarkedIntegerQuotients

/-! # The incidence dual equivalence respects a common marked edge -/

namespace Theorie.Reseaux

variable {V U E : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype E] [DecidableEq E]

/-- The duality equivalence constructed in IX.E sends the class of each
common edge to the class of that very edge on the dual side. -/
theorem Network.IsIncidenceDual.criticalGroupEquiv_edgeClass
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D)
    (b : V) (d : U) (e : E) :
    h.criticalGroupEquiv b d
      (G.edgeCriticalEquiv b
        (fun v => (G.connectivityGraph_reachable v b).mp (h.2.1.preconnected v b))
        (G.edgeClass e)) =
      D.edgeCriticalEquiv d
        (fun v => (D.connectivityGraph_reachable v d).mp (h.2.2.1.preconnected v d))
        (D.edgeClass e) := by
  unfold Network.IsIncidenceDual.criticalGroupEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  unfold Network.edgeClass
  rw [integerQuotEquivOfEq_mkQ]

omit [DecidableEq E] in
/-- The two endpoint conventions may be chosen independently. -/
theorem Network.IsIncidenceDual.criticalGroupEquiv_polarClass
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D)
    (a b : V) (c d : U) (e : E)
    (hg : (G.tail e = a ∧ G.head e = b) ∨ (G.tail e = b ∧ G.head e = a))
    (hd : (D.tail e = c ∧ D.head e = d) ∨ (D.tail e = d ∧ D.head e = c)) :
    PreservesMarkedClassUpToSign (h.criticalGroupEquiv b d)
      (G.polarClass a b) (D.polarClass c d) := by
  classical
  let hrG : ∀ v, G.Reaches v b :=
    fun v => (G.connectivityGraph_reachable v b).mp (h.2.1.preconnected v b)
  let hrD : ∀ v, D.Reaches v d :=
    fun v => (D.connectivityGraph_reachable v d).mp (h.2.2.1.preconnected v d)
  have he := h.criticalGroupEquiv_edgeClass b d e
  change h.criticalGroupEquiv b d (G.edgeCriticalEquiv b hrG (G.edgeClass e)) =
    D.edgeCriticalEquiv d hrD (D.edgeClass e) at he
  rcases hg with ⟨ht,hh⟩ | ⟨ht,hh⟩
  · rw [G.edgeCriticalEquiv_polarEdge a b hrG e ht hh] at he
    rcases hd with ⟨ht',hh'⟩ | ⟨ht',hh'⟩
    · rw [D.edgeCriticalEquiv_polarEdge c d hrD e ht' hh'] at he
      exact Or.inl he
    · rw [D.edgeCriticalEquiv_reversePolarEdge c d hrD e ht' hh'] at he
      exact Or.inr he
  · rw [G.edgeCriticalEquiv_reversePolarEdge a b hrG e ht hh, map_neg] at he
    rcases hd with ⟨ht',hh'⟩ | ⟨ht',hh'⟩
    · rw [D.edgeCriticalEquiv_polarEdge c d hrD e ht' hh'] at he
      exact Or.inr (by simpa using congrArg (fun z => -z) he)
    · rw [D.edgeCriticalEquiv_reversePolarEdge c d hrD e ht' hh'] at he
      exact Or.inl (by simpa using congrArg (fun z => -z) he)

/-- A shared edge marking the two poles identifies the polar quotients. -/
noncomputable def Network.IsIncidenceDual.polarQuotientEquiv
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D)
    (a b : V) (c d : U) (e : E)
    (hg : (G.tail e = a ∧ G.head e = b) ∨ (G.tail e = b ∧ G.head e = a))
    (hd : (D.tail e = c ∧ D.head e = d) ∨ (D.tail e = d ∧ D.head e = c)) :
    G.PolarQuotient a b ≃ₗ[ℤ] D.PolarQuotient c d :=
  markedQuotientEquiv (h.criticalGroupEquiv b d) (G.polarClass a b)
    (D.polarClass c d) (h.criticalGroupEquiv_polarClass a b c d e hg hd).preservesSpan

#print axioms Network.IsIncidenceDual.criticalGroupEquiv_edgeClass
#print axioms Network.IsIncidenceDual.criticalGroupEquiv_polarClass
#print axioms Network.IsIncidenceDual.polarQuotientEquiv

end Theorie.Reseaux
