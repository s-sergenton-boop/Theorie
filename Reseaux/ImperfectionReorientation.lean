import Reseaux.ImperfectionTransferArithmetic
import Reseaux.EdgeReorientation

/-! # Orientation independence for full-current reduction. -/

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V]

/-- Equality of signed pair sources identifies the ordered endpoints
of a nonzero pair. -/
theorem pairSource_eq_iff_endpoints (a b c d : V) (hab : a ≠ b) :
    pairSource ℝ a b = pairSource ℝ c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have ha := congrFun h a
    have hac : a = c := by
      by_contra hn
      by_cases had : a = d
      · subst d
        norm_num [pairSource, hab, hn] at ha
      · norm_num [pairSource, hab, hn, had] at ha
    subst c
    have hb := congrFun h b
    have hbd : b = d := by
      by_contra hn
      norm_num [pairSource, hab.symm, hn] at hb
    exact ⟨rfl, hbd⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable [Fintype E]

omit [DecidableEq V] in
theorem Network.cutEdges_reorient_eq (G : Network V E) (m : E → Bool) (S : Set V) :
    (G.reorient m).cutEdges S = G.cutEdges S := by
  ext e
  rw [(G.reorient m).mem_cutEdges, G.mem_cutEdges]
  cases h : m e
  · simp [Network.reorient, h]
  · simp [Network.reorient, h, iff_comm]

variable [Fintype V]

/-- With vertex sources fixed, the integral transpedance is unaffected
by a change of orientation of edges. -/
theorem Network.groundedTranspedance_reorient_eq (G : Network V E) (m : E → Bool)
    (g a b c d : V) :
    (G.reorient m).groundedTranspedance g a b c d = G.groundedTranspedance g a b c d := by
  have hL : (G.reorient m).laplacian ℤ = G.laplacian ℤ :=
    G.reorient_incidence_product G m
  have hR : (G.reorient m).reducedLaplacian {g} ℤ = G.reducedLaplacian {g} ℤ := by
    unfold Network.reducedLaplacian
    rw [hL]
  unfold Network.groundedTranspedance
  rw [hR]

/-- A full current changes sign exactly on the reversed indices. -/
theorem Network.fullCurrent_reorient (G : Network V E) (m : E → Bool) (a b : V) (e : E) :
    (G.reorient m).fullCurrent a b e =
      if m e then -G.fullCurrent a b e else G.fullCurrent a b e := by
  unfold Network.fullCurrent
  rw [G.groundedTranspedance_reorient_eq]
  cases h : m e
  · simp [Network.reorient, h]
  · simpa [Network.reorient, h] using
      G.groundedTranspedance_reverse_right b a b (G.tail e) (G.head e)

/-- Full-current magnitudes are intrinsic to the unoriented edges. -/
theorem Network.fullCurrent_natAbs_reorient (G : Network V E) (m : E → Bool) (a b : V) (e : E) :
    ((G.reorient m).fullCurrent a b e).natAbs = (G.fullCurrent a b e).natAbs := by
  rw [G.fullCurrent_reorient]
  cases m e <;> simp

/-- Full-current content is independent of edge orientation. -/
theorem Network.currentReduction_reorient (G : Network V E) (m : E → Bool) (a b : V) :
    (G.reorient m).currentReduction a b = G.currentReduction a b := by
  unfold Network.currentReduction
  simp_rw [G.fullCurrent_natAbs_reorient]

/-- Reversing exactly the negative full currents makes their new
signed values equal to the old magnitudes. -/
theorem Network.fullCurrent_reorient_nonnegative (G : Network V E) (a b : V) (e : E) :
    (G.reorient (fun i => decide (G.fullCurrent a b i < 0))).fullCurrent a b e =
      ((G.fullCurrent a b e).natAbs : ℤ) := by
  rw [G.fullCurrent_reorient]
  by_cases h : G.fullCurrent a b e < 0
  · simpa [h] using (Int.ofNat_natAbs_of_nonpos h.le).symm
  · simpa [h] using (Int.natAbs_of_nonneg (le_of_not_gt h)).symm

#print axioms pairSource_eq_iff_endpoints
#print axioms Network.cutEdges_reorient_eq
#print axioms Network.groundedTranspedance_reorient_eq
#print axioms Network.fullCurrent_reorient
#print axioms Network.fullCurrent_natAbs_reorient
#print axioms Network.currentReduction_reorient
#print axioms Network.fullCurrent_reorient_nonnegative

end Theorie.Reseaux
