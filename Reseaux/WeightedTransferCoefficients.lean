import Reseaux.WeightedTransferForms

/-! # Weighted potential and current transfer — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

section WeightedEdgeTransfer

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- G7. Potential transfer from an elementary edge source e to an edge f. -/
noncomputable def Network.weightedPotentialTransfer
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E) : ℝ :=
  G.weightedSourceTransfer c g
    (pairSource ℝ (G.tail e) (G.head e))
    (pairSource ℝ (G.tail f) (G.head f))

/-- G7. Physical current transfer includes the conductance of the measured edge. -/
noncomputable def Network.weightedCurrentTransfer
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E) : ℝ :=
  c f * G.weightedPotentialTransfer c g e f

/-- G7. Reciprocity of potential transfer. -/
theorem Network.weightedPotentialTransfer_symm
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E) :
    G.weightedPotentialTransfer c g e f = G.weightedPotentialTransfer c g f e := by
  unfold Network.weightedPotentialTransfer
  exact G.weightedSourceTransfer_symm c g _ _

/-- G7. Weighted reciprocity of physical current transfer. -/
theorem Network.weightedCurrentTransfer_reciprocity
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E) :
    c e * G.weightedCurrentTransfer c g e f =
      c f * G.weightedCurrentTransfer c g f e := by
  unfold Network.weightedCurrentTransfer
  rw [G.weightedPotentialTransfer_symm c g e f]
  ring

/-- G7. A loop source produces zero potential transfer. -/
theorem Network.weightedPotentialTransfer_loop_source
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E)
    (he : G.tail e = G.head e) :
    G.weightedPotentialTransfer c g e f = 0 := by
  rw [G.weightedPotentialTransfer_symm c g e f]
  unfold Network.weightedPotentialTransfer
  rw [he, pairSource_self, G.weightedSourceTransfer_eq_sum_mul_potential]
  simp

/-- G7. A loop measures zero potential transfer. -/
theorem Network.weightedPotentialTransfer_loop_target
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E)
    (hf : G.tail f = G.head f) :
    G.weightedPotentialTransfer c g e f = 0 := by
  rw [G.weightedPotentialTransfer_symm c g e f]
  exact G.weightedPotentialTransfer_loop_source c g f e hf

end WeightedEdgeTransfer

section WeightedEdgeTransferInterpretation

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- G7. Potential transfer measures the oriented voltage drop. -/
theorem Network.weightedPotentialTransfer_eq_current
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E) :
    G.weightedPotentialTransfer c g e f =
      G.current (G.weightedGroundedGeneralPotential c g
        (pairSource ℝ (G.tail e) (G.head e))) f := by
  unfold Network.weightedPotentialTransfer
  rw [G.weightedSourceTransfer_eq_sum_mul_potential]
  unfold Network.current
  simp [pairSource, sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- G7. Physical current transfer measures the weighted edge current. -/
theorem Network.weightedCurrentTransfer_eq_weightedCurrent
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E) :
    G.weightedCurrentTransfer c g e f =
      G.weightedCurrent c (G.weightedGroundedGeneralPotential c g
        (pairSource ℝ (G.tail e) (G.head e))) f := by
  unfold Network.weightedCurrentTransfer
  rw [G.weightedPotentialTransfer_eq_current]
  rfl

/-- G7. Potential transfer is independent of the admissible ground. -/
theorem Network.weightedPotentialTransfer_ground_independent
    (G : Network V E) (c : E → ℝ) (g k : V) (e f : E)
    (hc : ∀ i : E, 0 < c i)
    (hg : ∀ v : V, G.Reaches v g)
    (hk : ∀ v : V, G.Reaches v k) :
    G.weightedPotentialTransfer c g e f =
      G.weightedPotentialTransfer c k e f := by
  unfold Network.weightedPotentialTransfer
  exact G.weightedSourceTransfer_ground_independent c g k _ _ hc hg hk
    (sum_pairSource ℝ (G.tail e) (G.head e))
    (sum_pairSource ℝ (G.tail f) (G.head f))

/-- G7. Physical current transfer is independent of the admissible ground. -/
theorem Network.weightedCurrentTransfer_ground_independent
    (G : Network V E) (c : E → ℝ) (g k : V) (e f : E)
    (hc : ∀ i : E, 0 < c i)
    (hg : ∀ v : V, G.Reaches v g)
    (hk : ∀ v : V, G.Reaches v k) :
    G.weightedCurrentTransfer c g e f =
      G.weightedCurrentTransfer c k e f := by
  unfold Network.weightedCurrentTransfer
  rw [G.weightedPotentialTransfer_ground_independent c g k e f hc hg hk]

/-- G7. A loop source produces zero physical current transfer. -/
theorem Network.weightedCurrentTransfer_loop_source
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E)
    (he : G.tail e = G.head e) :
    G.weightedCurrentTransfer c g e f = 0 := by
  unfold Network.weightedCurrentTransfer
  rw [G.weightedPotentialTransfer_loop_source c g e f he, mul_zero]

/-- G7. A loop carries zero physical current transfer. -/
theorem Network.weightedCurrentTransfer_loop_target
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E)
    (hf : G.tail f = G.head f) :
    G.weightedCurrentTransfer c g e f = 0 := by
  unfold Network.weightedCurrentTransfer
  rw [G.weightedPotentialTransfer_loop_target c g e f hf, mul_zero]

end WeightedEdgeTransferInterpretation

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedPotentialTransfer
#print axioms Theorie.Reseaux.Network.weightedCurrentTransfer
#print axioms Theorie.Reseaux.Network.weightedPotentialTransfer_symm
#print axioms Theorie.Reseaux.Network.weightedCurrentTransfer_reciprocity
#print axioms Theorie.Reseaux.Network.weightedPotentialTransfer_loop_source
#print axioms Theorie.Reseaux.Network.weightedPotentialTransfer_loop_target
#print axioms Theorie.Reseaux.Network.weightedPotentialTransfer_eq_current
#print axioms Theorie.Reseaux.Network.weightedCurrentTransfer_eq_weightedCurrent
#print axioms Theorie.Reseaux.Network.weightedPotentialTransfer_ground_independent
#print axioms Theorie.Reseaux.Network.weightedCurrentTransfer_ground_independent
#print axioms Theorie.Reseaux.Network.weightedCurrentTransfer_loop_source
#print axioms Theorie.Reseaux.Network.weightedCurrentTransfer_loop_target
