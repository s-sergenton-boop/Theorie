import Reseaux.GroupesCritiques.CriticalGroup
import Fondations.IntegerMatrixCokernelCard

/-! # Tree counts and critical group cardinality -/

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem Network.criticalGroup_finite (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) : Finite (G.CriticalGroup b) :=
  integerMatrixCokernel_finite _
    (G.reducedLaplacian_int_det_ne_zero {b} (fun v => ⟨b,by simp,hr v⟩))

variable [DecidableEq E]

theorem Network.criticalGroup_card (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    Nat.card (G.CriticalGroup b) = (G.spanningTrees b).card := by
  calc
    Nat.card (G.CriticalGroup b) = (G.reducedLaplacian {b} ℤ).det.natAbs :=
      integerMatrixCokernel_card _
        (G.reducedLaplacian_int_det_ne_zero {b} (fun v => ⟨b,by simp,hr v⟩))
    _ = (G.spanningTrees b).card := by
      simp only [G.reducedLaplacian_singleton_det_eq_card_spanningTrees, Int.natAbs_natCast]

theorem Network.polar_order_mul_index_eq_trees (G : Network V E) (a b : V)
    (hr : ∀ v, G.Reaches v b) :
    addOrderOf (G.polarClass a b) * G.polarIndex a b = (G.spanningTrees b).card := by
  rw [G.polar_order_mul_index, G.criticalGroup_card b hr]

#print axioms Network.criticalGroup_finite
#print axioms Network.criticalGroup_card
#print axioms Network.polar_order_mul_index_eq_trees

end Theorie.Reseaux
