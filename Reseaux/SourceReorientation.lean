import Reseaux.TransferCoefficients
import Reseaux.EdgeReorientation

/-! # Elementary sources under edge reorientation — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- H2. Elementary edge injections transform with the orientation sign. -/
theorem Network.pairSource_reorient
    [DecidableEq V] (G : Network V E) (m : E → Bool) (e : E) :
    pairSource ℝ ((G.reorient m).tail e) ((G.reorient m).head e) =
      (if m e then (-1 : ℝ) else 1) • pairSource ℝ (G.tail e) (G.head e) := by
  cases hm : m e
  · simp [Network.reorient, hm]
  · simpa only [Network.reorient, hm, ite_true, neg_one_smul] using
      pairSource_reverse ℝ (G.tail e) (G.head e)

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.pairSource_reorient
