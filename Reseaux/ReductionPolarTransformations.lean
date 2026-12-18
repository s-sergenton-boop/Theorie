import Reseaux.ReductionDivisibility
import Reseaux.PolarTreeDuality

/-! # Polar transformations and zero full currents

B02 (6.11) in the connected nonloop deletion case, and the polar
adjunction invariance used in (6.16). -/

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- Adding a polar edge leaves all transpedances with the polar source
unchanged (B02 2.36). -/
theorem Network.groundedTranspedance_addPolarEdge_source (G : Network V E)
    (g a b c d : V) (hr : ∀ v, G.Reaches v g) :
    (G.addPolarEdge a b).groundedTranspedance g a b c d =
      G.groundedTranspedance g a b c d := by
  have h := G.groundedTranspedance_addPolarEdge_mul g a b c d a b hr
  rw [mul_comm (G.groundedTranspedance g a b c d)
    (G.groundedTranspedance g a b a b), sub_self] at h
  have ht : ((G.spanningTrees g).card : ℤ) ≠ 0 := by
    exact_mod_cast (G.treeCount_pos_of_access g hr).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht)

/-- Existing full currents are unchanged by adding one polar edge. -/
theorem Network.fullCurrent_addPolarEdge_some (G : Network V E)
    (a b : V) (hr : ∀ v, G.Reaches v b) (e : E) :
    (G.addPolarEdge a b).fullCurrent a b (some e) = G.fullCurrent a b e := by
  exact G.groundedTranspedance_addPolarEdge_source b a b (G.tail e) (G.head e) hr

/-- The full voltage (two-root forest count) is unchanged by polar adjunction. -/
theorem Network.forestCount_addPolarEdge_eq (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    ((G.addPolarEdge a b).rootedSpanningForests {a,b}).card =
      (G.rootedSpanningForests {a,b}).card := by
  let D := G.addPolarEdge a b
  have hh : ∀ v, D.Reaches v b := fun v => G.reaches_addPolarEdge a b (hr v)
  have h := G.groundedTranspedance_addPolarEdge_source b a b a b hr
  rw [D.groundedTranspedance_diagonal b a b hne hh hh,
    G.groundedTranspedance_diagonal b a b hne hr hr] at h
  exact_mod_cast h

/-- A zero full current on a deletable edge leaves the grounded
unit-current potential unchanged. -/
theorem Network.groundedTransferPotential_deleteEdge_of_fullCurrent_zero (G : Network V E)
    (a b : V) (e : E) (hr : ∀ v, G.Reaches v b)
    (hh : ∀ v, (G.deleteEdge e).Reaches v b) (hz : G.fullCurrent a b e = 0) :
    (G.deleteEdge e).groundedTransferPotential b a b =
      G.groundedTransferPotential b a b := by
  have ht : ((G.spanningTrees b).card : ℝ) ≠ 0 := by
    exact_mod_cast (G.treeCount_pos_of_access b hr).ne'
  have hc := G.fullCurrent_cast a b hr e
  rw [hz, Int.cast_zero] at hc
  have hc0 := (mul_eq_zero.mp hc.symm).resolve_left ht
  have hZ : G.groundedTransfer ℝ b a b (G.tail e) (G.head e) = 0 := by
    rw [G.groundedTransfer_eq_difference]
    exact hc0
  funext v
  have h := G.groundedTransfer_deleteEdge b a b v b e hr hh
  rw [hZ, zero_mul, zero_div, add_zero] at h
  simpa only [(G.deleteEdge e).groundedTransfer_eq_difference,
    G.groundedTransfer_eq_difference, (G.deleteEdge e).groundedTransferPotential_ground,
    G.groundedTransferPotential_ground, sub_zero] using h

/-- Qualified B02 (6.11): if a nonloop zero-current edge can be deleted
without disconnecting the network, the full-current content exceeds one. -/
theorem Network.currentReduction_gt_one_of_fullCurrent_zero_delete_connected (G : Network V E)
    (a b : V) (hne : a ≠ b) (e : E) (he : G.tail e ≠ G.head e)
    (hr : ∀ v, G.Reaches v b) (hh : ∀ v, (G.deleteEdge e).Reaches v b)
    (hz : G.fullCurrent a b e = 0) :
    1 < G.currentReduction a b := by
  let D := G.deleteEdge e
  have hpot := G.groundedTransferPotential_deleteEdge_of_fullCurrent_zero a b e hr hh hz
  have hd : ClearsDenominators (D.spanningTrees b).card (D.groundedTransferPotential b a b) :=
    (D.clearsGroundedTransfer_iff_treeCount_dvd_mul_reduction a b hh _).mpr
      ⟨D.currentReduction a b, rfl⟩
  rw [hpot] at hd
  have hdiv := (G.clearsGroundedTransfer_iff a b hne hr _).mp hd
  have hsum := G.treeCount_delete_add_contract b e hr he
  have hC := (G.contractEdge e).treeCount_pos_of_access (G.contractVertex e b)
    (G.contractEdge_reaches e b hr)
  change (D.spanningTrees b).card + _ = _ at hsum
  have hlt : (D.spanningTrees b).card < (G.spanningTrees b).card := by omega
  have hm := G.currentReduction_pos a b hne hr
  by_contra hn
  have hm1 : G.currentReduction a b = 1 := by omega
  rw [hm1, Nat.div_one] at hdiv
  have hle := Nat.le_of_dvd (D.treeCount_pos_of_access b hh) hdiv
  omega

#print axioms Network.groundedTranspedance_addPolarEdge_source
#print axioms Network.fullCurrent_addPolarEdge_some
#print axioms Network.forestCount_addPolarEdge_eq
#print axioms Network.groundedTransferPotential_deleteEdge_of_fullCurrent_zero
#print axioms Network.currentReduction_gt_one_of_fullCurrent_zero_delete_connected

end Theorie.Reseaux
