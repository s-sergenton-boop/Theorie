import Fondations.IntegerPolarQuotient
import Reseaux.GroupesCritiques.CriticalGroupCard
import Reseaux.GroupesCritiques.PolarLaplacianUpdate
import Reseaux.PolarConnectivity

/-! # The quotient by the polar class survives polar completion -/

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

abbrev Network.PolarQuotient (G : Network V E) (a b : V) :=
  IntegerPolarQuotient (G.reducedLaplacian {b} ℤ) (groundedSource a b)

theorem Network.polarQuotient_card (G : Network V E) (a b : V) :
    Nat.card (G.PolarQuotient a b) = G.polarIndex a b :=
  integerPolarQuotient_card _ _

/-- Completion preserves the quotient as a group, not only its size. -/
noncomputable def Network.polarQuotientCompletionEquiv (G : Network V E) (a b : V) :
    G.PolarQuotient a b ≃ₗ[ℤ] (G.addPolarEdge a b).PolarQuotient a b :=
  integerPolarQuotientEquivOfUpdate _ _ _ (fun z =>
    ⟨zeroExtend {b} z a, G.reducedLaplacian_addPolarEdge_mulVec a b z⟩)

theorem Network.polarIndex_addPolarEdge (G : Network V E) (a b : V) :
    (G.addPolarEdge a b).polarIndex a b = G.polarIndex a b := by
  rw [← Network.polarQuotient_card, ← Network.polarQuotient_card]
  exact Nat.card_congr (G.polarQuotientCompletionEquiv a b).symm.toEquiv

#print axioms Network.PolarQuotient
#print axioms Network.polarQuotient_card
#print axioms Network.polarQuotientCompletionEquiv
#print axioms Network.polarIndex_addPolarEdge

end Theorie.Reseaux
