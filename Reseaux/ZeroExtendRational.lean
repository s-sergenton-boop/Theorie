import Reseaux.Rational

/-! # Rational casting and extension by zero — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- H3. Extension by zero commutes with rational-to-real casting. -/
theorem zeroExtend_ratCast
    [DecidableEq V] (S : Finset V)
    (z : {v : V // v ∉ S} → ℚ) (v : V) :
    (Rat.castHom ℝ) (zeroExtend S z v) =
      zeroExtend S (fun i => (z i : ℝ)) v := by
  by_cases hv : v ∈ S
  · rw [zeroExtend_boundary S z hv, zeroExtend_boundary S _ hv]
    norm_num
  · let i : {v : V // v ∉ S} := ⟨v, hv⟩
    change (Rat.castHom ℝ) (zeroExtend S z i.val) = zeroExtend S (fun k => (z k : ℝ)) i.val
    rw [zeroExtend_interior S z i, zeroExtend_interior S _ i]
    rfl

end Theorie.Reseaux

#print axioms Theorie.Reseaux.zeroExtend_ratCast
