import Reseaux.TransferContraction
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Content of integral currents

The Brooks--Smith--Stone--Tutte reduction is the gcd of the signed full
currents, taken on the actual indexed edges. No positivity assumption
on individual currents, and no simplicity assumption on the network. -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
/-- Full (determinant-scaled) signed current of the polar source. -/
noncomputable def Network.fullCurrent (G : Network V E) (a b : V) (e : E) : ℤ :=
  G.groundedTranspedance b a b (G.tail e) (G.head e)

omit [DecidableEq E] in
/-- Positive content for a connected network with distinct poles;
defined also for arbitrary, possibly degenerate networks. -/
noncomputable def Network.currentReduction (G : Network V E) (a b : V) : ℕ :=
  Finset.univ.gcd (fun e => (G.fullCurrent a b e).natAbs)

theorem Network.fullCurrent_cast (G : Network V E) (a b : V)
    (hr : ∀ v, G.Reaches v b) (e : E) :
    (G.fullCurrent a b e : ℝ) =
      ((G.spanningTrees b).card : ℝ) * G.current (G.groundedTransferPotential b a b) e := by
  change (G.groundedTranspedance b a b (G.tail e) (G.head e) : ℝ) =
    ((G.spanningTrees b).card : ℝ) * (G.groundedTransferPotential b a b (G.tail e) -
      G.groundedTransferPotential b a b (G.head e))
  rw [G.groundedTranspedance_eq_treeCount_mul _ _ _ _ _ hr, G.groundedTransfer_eq_difference]

omit [DecidableEq E] in
theorem Network.dvd_currentReduction_iff (G : Network V E) (a b : V) (m : ℕ) :
    m ∣ G.currentReduction a b ↔ ∀ e, (m : ℤ) ∣ G.fullCurrent a b e := by
  unfold Network.currentReduction
  simp only [Finset.dvd_gcd_iff, Finset.mem_univ, true_implies, Int.natCast_dvd]

omit [DecidableEq E] in
theorem Network.currentReduction_dvd_fullCurrent (G : Network V E) (a b : V) (e : E) :
    (G.currentReduction a b : ℤ) ∣ G.fullCurrent a b e :=
  (G.dvd_currentReduction_iff a b _).mp (dvd_refl _) e

theorem Network.currentReduction_pos (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    0 < G.currentReduction a b := by
  by_contra hn
  have hz : G.currentReduction a b = 0 := by omega
  have hz' : ∀ e, G.fullCurrent a b e = 0 := by
    intro e
    have h := G.currentReduction_dvd_fullCurrent a b e
    simpa [hz] using h
  have ht : (0 : ℝ) < (G.spanningTrees b).card := by
    exact_mod_cast G.treeCount_pos_of_access b hr
  have hc : ∀ e, G.current (G.groundedTransferPotential b a b) e = 0 := by
    intro e
    have he := G.fullCurrent_cast a b hr e
    rw [hz' e, Int.cast_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ht.ne'
  have hv := G.potential_eq_of_reaches (G.groundedTransferPotential b a b) hc (hr a)
  have hp := G.groundedTransfer_diagonal_pos b a b hne hr
  rw [G.groundedTransfer_eq_difference, hv, sub_self] at hp
  exact (lt_irrefl 0) hp

/-- Magnitudes of the reduced currents have gcd one. Signed reduced
currents may therefore be reconstructed by exact integer division. -/
theorem Network.currentReduction_normalized_gcd (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    Finset.univ.gcd (fun e => (G.fullCurrent a b e).natAbs / G.currentReduction a b) = 1 := by
  have hn : (Finset.univ.gcd (fun e => (G.fullCurrent a b e).natAbs)) ≠ 0 :=
    (G.currentReduction_pos a b hne hr).ne'
  obtain ⟨e, he, hj⟩ := Finset.gcd_ne_zero_iff.mp hn
  exact Finset.gcd_div_eq_one he hj

/-- Divisibility of the full current family can be transported through
the existing grounded-potential integrality theorem. -/
theorem Network.currentReduction_scaledPotential_integral (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    ClearsDenominators 1 (fun v =>
      (((G.spanningTrees b).card : ℝ) / (G.currentReduction a b : ℝ)) *
        G.groundedTransferPotential b a b v) := by
  let m := G.currentReduction a b
  let τ := (G.spanningTrees b).card
  let p := G.groundedTransferPotential b a b
  let u : V → ℝ := fun v => ((τ : ℝ) / (m : ℝ)) * p v
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (G.currentReduction_pos a b hne hr).ne'
  have hg : u b = 0 := by
    change ((τ : ℝ) / (m : ℝ)) * G.groundedTransferPotential b a b b = 0
    rw [G.groundedTransferPotential_ground, mul_zero]
  apply (G.clearsDenominators_grounded_iff 1 u b hg hr).mpr
  intro e
  obtain ⟨z, hz⟩ := G.currentReduction_dvd_fullCurrent a b e
  have hcast : (G.fullCurrent a b e : ℝ) = (m : ℝ) * (z : ℝ) := by exact_mod_cast hz
  rw [G.fullCurrent_cast a b hr] at hcast
  refine ⟨z, ?_⟩
  rw [Nat.cast_one, one_mul]
  change ((τ : ℝ) / (m : ℝ)) * p (G.tail e) -
    ((τ : ℝ) / (m : ℝ)) * p (G.head e) = (z : ℝ)
  rw [← mul_sub]
  calc
    _ = ((τ : ℝ) * G.current p e) / (m : ℝ) := by
      unfold Network.current
      ring
    _ = (z : ℝ) := (div_eq_iff hm).mpr (by rw [hcast, mul_comm])

/-- The reduction divides the full current entering the source. -/
theorem Network.currentReduction_dvd_treeCount (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    G.currentReduction a b ∣ (G.spanningTrees b).card := by
  let m := G.currentReduction a b
  let τ := (G.spanningTrees b).card
  let u : V → ℝ := fun v => ((τ : ℝ) / (m : ℝ)) * G.groundedTransferPotential b a b v
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (G.currentReduction_pos a b hne hr).ne'
  have hu : ClearsDenominators 1 u := G.currentReduction_scaledPotential_integral a b hne hr
  have hc := G.clearsDenominators_current 1 u hu
  have hc' : ∀ e, ∃ z : ℤ, ((1 : ℤ) : ℝ) * G.current u e = (z : ℝ) := by
    simpa only [ClearsDenominators, Int.cast_one, Nat.cast_one] using hc
  obtain ⟨z, hz⟩ := G.divergence_integral_of_current_integral u 1 hc' a
  have hd : G.divergence u a = (τ : ℝ) / (m : ℝ) := by
    change G.divergence (fun v => ((τ : ℝ) / (m : ℝ)) * G.groundedTransferPotential b a b v) a = _
    rw [G.divergence_real_smul, G.groundedTransferPotential_divergence b a b hr]
    simp [pairSource, hne]
  rw [Int.cast_one, one_mul, hd] at hz
  have he : (τ : ℝ) = (m : ℝ) * (z : ℝ) := by
    exact ((div_eq_iff hm).mp hz).trans (mul_comm _ _)
  have hi : (τ : ℤ) = (m : ℤ) * z := by exact_mod_cast he
  exact Int.natCast_dvd_natCast.mp ⟨z, hi⟩

/-- The reduction also divides the full polar voltage (the forest count). -/
theorem Network.currentReduction_dvd_twoForestCount (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    G.currentReduction a b ∣ (G.rootedSpanningForests {a,b}).card := by
  let m := G.currentReduction a b
  let τ := (G.spanningTrees b).card
  let F := (G.rootedSpanningForests {a,b}).card
  let p := G.groundedTransferPotential b a b
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (G.currentReduction_pos a b hne hr).ne'
  obtain ⟨z, hz⟩ := G.currentReduction_scaledPotential_integral a b hne hr a
  rw [Nat.cast_one, one_mul] at hz
  change ((τ : ℝ) / (m : ℝ)) * p a = (z : ℝ) at hz
  have hA := G.groundedTranspedance_eq_treeCount_mul b a b a b hr
  rw [G.groundedTranspedance_diagonal b a b hne hr hr, Int.cast_natCast,
    G.groundedTransfer_eq_difference, G.groundedTransferPotential_ground, sub_zero] at hA
  have hmul : (m : ℝ) * ((τ : ℝ) / (m : ℝ)) = (τ : ℝ) := by
    rw [mul_comm, div_mul_cancel₀ _ hm]
  have he : (F : ℝ) = (m : ℝ) * (z : ℝ) := calc
    _ = (τ : ℝ) * p a := hA
    _ = (m : ℝ) * (((τ : ℝ) / (m : ℝ)) * p a) := by rw [← mul_assoc, hmul]
    _ = _ := by rw [hz]
  have hi : (F : ℤ) = (m : ℤ) * z := by exact_mod_cast he
  exact Int.natCast_dvd_natCast.mp ⟨z, hi⟩

#print axioms Network.fullCurrent
#print axioms Network.currentReduction
#print axioms Network.fullCurrent_cast
#print axioms Network.dvd_currentReduction_iff
#print axioms Network.currentReduction_dvd_fullCurrent
#print axioms Network.currentReduction_pos
#print axioms Network.currentReduction_normalized_gcd
#print axioms Network.currentReduction_scaledPotential_integral
#print axioms Network.currentReduction_dvd_treeCount
#print axioms Network.currentReduction_dvd_twoForestCount

end Theorie.Reseaux
