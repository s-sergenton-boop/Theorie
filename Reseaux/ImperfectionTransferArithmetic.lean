import Reseaux.ImperfectionCutStructure
import Reseaux.ReductionPerfectionArithmetic
import Mathlib.Data.Nat.GCD.Basic

/-! # The single-completion gcd inequality of B02 (6.19).

The difference of transpedances is a nonzero integer of magnitude
smaller than the complexity, and the rank-one identity supplies
the necessary divisibility. -/

namespace Theorie.Reseaux

/-- Elementary arithmetic step in B02 (6.18)--(6.19). -/
theorem gcd_gt_one_of_dvd_mul_of_pos_lt (C t q : ℕ)
    (hq : 0 < q) (hql : q < C) (h : C ∣ t * q) :
    1 < Nat.gcd C t := by
  have hg : Nat.gcd C t ≠ 0 := by
    intro hz
    have hd := Nat.gcd_dvd_left C t
    rw [hz] at hd
    have hC : C = 0 := by simpa using hd
    omega
  by_contra hn
  have hc : Nat.Coprime C t := by
    change Nat.gcd C t = 1
    omega
  exact (not_le_of_gt hql) (Nat.le_of_dvd hq (hc.dvd_of_dvd_mul_left h))

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- A strictly bounded positive transfer difference for equal signed
full currents yields the gcd inequality for the tree count. -/
theorem Network.gcd_treeCount_fullCurrent_gt_one_of_transfer_difference (G : Network V E)
    (a b : V) (e f : E) (hr : ∀ v, G.Reaches v b)
    (hJ : G.fullCurrent a b e = G.fullCurrent a b f)
    (hlo : 0 < G.groundedTransfer ℝ b (G.tail e) (G.head e) (G.tail e) (G.head e) -
       G.groundedTransfer ℝ b (G.tail e) (G.head e) (G.tail f) (G.head f))
    (hhi : G.groundedTransfer ℝ b (G.tail e) (G.head e) (G.tail e) (G.head e) -
       G.groundedTransfer ℝ b (G.tail e) (G.head e) (G.tail f) (G.head f) < 1) :
    1 < Nat.gcd (G.spanningTrees b).card (G.fullCurrent a b e).natAbs := by
  let C := (G.spanningTrees b).card
  let x := G.tail e
  let y := G.head e
  let z := G.tail f
  let w := G.head f
  let q := G.groundedTranspedance b x y x y - G.groundedTranspedance b x y z w
  have hC : (0 : ℝ) < C := by exact_mod_cast G.treeCount_pos_of_access b hr
  have hqR : (q : ℝ) = (C : ℝ) *
      (G.groundedTransfer ℝ b x y x y - G.groundedTransfer ℝ b x y z w) := by
    change ((G.groundedTranspedance b x y x y - G.groundedTranspedance b x y z w : ℤ) : ℝ) = _
    rw [Int.cast_sub, G.groundedTranspedance_eq_treeCount_mul b x y x y hr,
      G.groundedTranspedance_eq_treeCount_mul b x y z w hr]
    ring
  have hqposR : (0 : ℝ) < q := by
    rw [hqR]
    exact mul_pos hC hlo
  have hqltR : (q : ℝ) < C := by
    rw [hqR]
    have hh := mul_lt_mul_of_pos_left hhi hC
    simpa only [mul_one] using hh
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hqposR
  have hqlt : q < (C : ℤ) := by exact_mod_cast hqltR
  have hqabs : (q.natAbs : ℤ) < (C : ℤ) := by rwa [Int.natAbs_of_nonneg hqpos.le]
  have hqabs' : q.natAbs < C := by exact_mod_cast hqabs
  have hm := G.treeCount_dvd_transpedance_minor b a b z w x y hr
  change (C : ℤ) ∣ G.fullCurrent a b f * G.groundedTranspedance b x y x y -
    G.fullCurrent a b e * G.groundedTranspedance b x y z w at hm
  rw [← hJ, ← mul_sub] at hm
  change (C : ℤ) ∣ G.fullCurrent a b e * q at hm
  have hd := Int.natCast_dvd.mp hm
  rw [Int.natAbs_mul] at hd
  exact gcd_gt_one_of_dvd_mul_of_pos_lt C _ q.natAbs (Int.natAbs_pos.mpr hqpos.ne') hqabs' hd

/-- Under the two cut hypotheses, one of the opposite differences is
positive, and both are bounded above strictly by one. -/
theorem Network.gcd_treeCount_fullCurrent_gt_one_of_cut_pair (G : Network V E)
    (a b : V) (e f : E) (hef : e ≠ f)
    (he : G.tail e ≠ G.head e) (hf : G.tail f ≠ G.head f)
    (hr : ∀ v, G.Reaches v b)
    (hJ : G.fullCurrent a b e = G.fullCurrent a b f)
    (hsrc : pairSource ℝ (G.tail e) (G.head e) ≠ pairSource ℝ (G.tail f) (G.head f))
    (hcutE : ∀ S : Set V, e ∈ G.cutEdges S → ∃ k ∈ G.cutEdges S, k ≠ e ∧ k ≠ f)
    (hcutF : ∀ S : Set V, f ∈ G.cutEdges S → ∃ k ∈ G.cutEdges S, k ≠ f ∧ k ≠ e) :
    1 < Nat.gcd (G.spanningTrees b).card (G.fullCurrent a b e).natAbs := by
  have hsum := G.groundedTransfer_edge_difference_sum_pos b e f hr hsrc
  have hE := G.groundedTransfer_edge_difference_bounds b e f hef he hr hcutE
  have hF := G.groundedTransfer_edge_difference_bounds b f e hef.symm hf hr hcutF
  by_cases hp : 0 < G.groundedTransfer ℝ b (G.tail e) (G.head e) (G.tail e) (G.head e) -
      G.groundedTransfer ℝ b (G.tail e) (G.head e) (G.tail f) (G.head f)
  · exact G.gcd_treeCount_fullCurrent_gt_one_of_transfer_difference a b e f hr hJ hp hE.2
  · have hp' : 0 < G.groundedTransfer ℝ b (G.tail f) (G.head f) (G.tail f) (G.head f) -
        G.groundedTransfer ℝ b (G.tail f) (G.head f) (G.tail e) (G.head e) := by
      linarith
    have h := G.gcd_treeCount_fullCurrent_gt_one_of_transfer_difference a b f e hr hJ.symm hp' hF.2
    simpa only [← hJ] using h

/-- The one-step inequality (6.19), for equal oriented full currents
on a nontrivial pair. The two sources must differ. -/
theorem Network.gcd_tree_add_forest_fullCurrent_gt_one_of_nontrivial_pair (G : Network V E)
    (a b : V) (hne : a ≠ b) (e f : E) (hef : e ≠ f)
    (he : G.tail e ≠ G.head e) (hf : G.tail f ≠ G.head f)
    (hr : ∀ v, G.Reaches v b)
    (hJ : G.fullCurrent a b e = G.fullCurrent a b f)
    (hnz : G.fullCurrent a b e ≠ 0)
    (hsrc : pairSource ℝ (G.tail e) (G.head e) ≠ pairSource ℝ (G.tail f) (G.head f))
    (hno : G.NoPolarPairCut a b e f) :
    1 < Nat.gcd ((G.spanningTrees b).card + (G.rootedSpanningForests {a,b}).card)
      (G.fullCurrent a b e).natAbs := by
  let D := G.addPolarEdge a b
  have hh : ∀ v, D.Reaches v b := fun v => G.reaches_addPolarEdge a b (hr v)
  have heJ := G.fullCurrent_addPolarEdge_some a b hr e
  have hfJ := G.fullCurrent_addPolarEdge_some a b hr f
  have hJ' : D.fullCurrent a b (some e) = D.fullCurrent a b (some f) :=
    heJ.trans (hJ.trans hfJ.symm)
  have hcutE : ∀ S : Set V, some e ∈ D.cutEdges S →
      ∃ k ∈ D.cutEdges S, k ≠ some e ∧ k ≠ some f :=
    G.polarCompletion_cut_third a b e f hr hnz hno
  have hno' : G.NoPolarPairCut a b f e := by
    intro S hs heq
    exact hno S hs (by simpa only [Finset.pair_comm] using heq)
  have hnz' : G.fullCurrent a b f ≠ 0 := hJ ▸ hnz
  have hcutF : ∀ S : Set V, some f ∈ D.cutEdges S →
      ∃ k ∈ D.cutEdges S, k ≠ some f ∧ k ≠ some e :=
    G.polarCompletion_cut_third a b f e hr hnz' hno'
  have hg := D.gcd_treeCount_fullCurrent_gt_one_of_cut_pair a b (some e) (some f)
    (fun h => hef (Option.some.inj h)) he hf hh hJ' hsrc hcutE hcutF
  have hcount : (D.spanningTrees b).card =
      (G.spanningTrees b).card + (G.rootedSpanningForests {a,b}).card := by
    rw [D.spanningTrees_eq b a, G.card_polarTrees_eq_add a b hne, G.spanningTrees_eq a b]
  rw [hcount, heJ] at hg
  exact hg

#print axioms gcd_gt_one_of_dvd_mul_of_pos_lt
#print axioms Network.gcd_treeCount_fullCurrent_gt_one_of_transfer_difference
#print axioms Network.gcd_treeCount_fullCurrent_gt_one_of_cut_pair
#print axioms Network.gcd_tree_add_forest_fullCurrent_gt_one_of_nontrivial_pair

end Theorie.Reseaux
