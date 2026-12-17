import Reseaux.GroupesCritiques.CriticalGroupCard

/-! # When the polar class generates the entire critical group -/

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem Network.polarIndex_eq_one_iff (G : Network V E) (a b : V) :
    G.polarIndex a b = 1 ↔ AddSubgroup.zmultiples (G.polarClass a b) = ⊤ :=
  AddSubgroup.index_eq_one

theorem Network.polarIndex_eq_of_order_and_card (G : Network V E) (a b : V)
    {w m : ℕ} (hw : 0 < w)
    (ho : addOrderOf (G.polarClass a b) = w)
    (hc : Nat.card (G.CriticalGroup b) = m*w) :
    G.polarIndex a b = m := by
  have he := G.polar_order_mul_index a b
  rw [ho,hc,Nat.mul_comm m w] at he
  exact mul_left_cancel₀ hw.ne' he

/-- A nonzero critical group cardinal equal to the polar order implies
that the polar class generates it. No splitting claim is made otherwise. -/
theorem Network.polarClass_generates_of_order_eq_card (G : Network V E) (a b : V)
    (hc : 0 < Nat.card (G.CriticalGroup b))
    (ho : addOrderOf (G.polarClass a b) = Nat.card (G.CriticalGroup b)) :
    AddSubgroup.zmultiples (G.polarClass a b) = ⊤ := by
  apply (G.polarIndex_eq_one_iff a b).mp
  exact G.polarIndex_eq_of_order_and_card a b hc ho (by rw [one_mul])

#print axioms Network.polarIndex_eq_one_iff
#print axioms Network.polarIndex_eq_of_order_and_card
#print axioms Network.polarClass_generates_of_order_eq_card

end Theorie.Reseaux
