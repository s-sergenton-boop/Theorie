import Reseaux.TransferContraction
import Graphes.TutteMinors

/-! # Tree counts and integer transfer coefficients under indexed minors

Connect the determinant update and the quantitative Rayleigh identity
to the existing deletion--contraction laws. The bridge case is separate
from the nonsingular deletion identity. -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
theorem Network.deleteEdge_reaches_of_endpoints (G : Network V E) (e : E)
    (h : (G.deleteEdge e).Reaches (G.tail e) (G.head e))
    {a b : V} (hr : G.Reaches a b) : (G.deleteEdge e).Reaches a b := by
  apply G.reaches_transfer_of_edgePaths (G.deleteEdge e) _ hr
  intro k
  by_cases hk : k = e
  · subst k
    exact h
  · exact Relation.ReflTransGen.single (Or.inl ⟨⟨k, by simp [hk]⟩, rfl, rfl⟩)

/-- The determinant update holds even when deletion disconnects the network. -/
theorem Network.treeCount_deleteEdge_transfer (G : Network V E) (g : V) (e : E)
    (hg : ∀ v, G.Reaches v g) :
    (((G.deleteEdge e).spanningTrees g).card : ℤ) +
      G.groundedTranspedance g (G.tail e) (G.head e) (G.tail e) (G.head e) =
      (G.spanningTrees g).card := by
  have hmat : (G.deleteEdge e).reducedLaplacian {g} ℝ = G.reducedLaplacian {g} ℝ +
      (-1 : ℝ) • Matrix.vecMulVec (groundedPairSource ℝ g (G.tail e) (G.head e))
        (groundedPairSource ℝ g (G.tail e) (G.head e)) := by
    simpa only [neg_smul, one_smul, sub_eq_add_neg] using
      G.reducedLaplacian_deleteEdge_rankOne ℝ g e
  have hd := G.groundedTransfer_rankOne_treeCount (G.deleteEdge e) g _ _ (-1) hg hmat
  have hA := G.groundedTranspedance_eq_treeCount_mul g
    (G.tail e) (G.head e) (G.tail e) (G.head e) hg
  have hh : (((G.deleteEdge e).spanningTrees g).card : ℝ) +
      (G.groundedTranspedance g (G.tail e) (G.head e) (G.tail e) (G.head e) : ℝ) =
        (G.spanningTrees g).card := by
    rw [hd, hA]
    ring
  exact_mod_cast hh

/-- Deletion-contraction for actual spanning-tree counts, including bridges.
Loops are excluded: deleting a loop preserves the tree count. -/
theorem Network.treeCount_delete_add_contract (G : Network V E) (g : V) (e : E)
    (hg : ∀ v, G.Reaches v g) (hne : G.tail e ≠ G.head e) :
    ((G.deleteEdge e).spanningTrees g).card +
      ((G.contractEdge e).spanningTrees (G.contractVertex e g)).card =
        (G.spanningTrees g).card := by
  let D := G.deleteEdge e
  let C := G.contractEdge e
  have hc := G.contractEdge_reaches e g hg
  by_cases hb : D.Reaches (G.tail e) (G.head e)
  · have hh : ∀ v, D.Reaches v g := fun v => G.deleteEdge_reaches_of_endpoints e hb (hg v)
    have h := G.tutteValue_ordinary e hne hb (1 : ℤ) 1
    rw [G.tutteValue_one_one_tree_count g hg,
      D.tutteValue_one_one_tree_count g hh,
      C.tutteValue_one_one_tree_count (G.contractVertex e g) hc] at h
    exact_mod_cast h.symm
  · have hn : ¬ D.ReachesBoundary {g} := by
      intro h
      obtain ⟨v, hv, ht⟩ := h (G.tail e)
      obtain ⟨w, hw, hh⟩ := h (G.head e)
      have hv' : v = g := by simpa using hv
      have hw' : w = g := by simpa using hw
      subst v
      subst w
      exact hb (ht.trans (D.reaches_reverse_path hh))
    have hz := D.reducedLaplacian_int_det_eq_zero_of_not_reachesBoundary {g} hn
    rw [D.reducedLaplacian_singleton_det_eq_card_spanningTrees] at hz
    have hz' : (D.spanningTrees g).card = 0 := by exact_mod_cast hz
    have h := G.tutteValue_bridge e hb (1 : ℤ) 1
    rw [G.tutteValue_one_one_tree_count g hg,
      C.tutteValue_one_one_tree_count (G.contractVertex e g) hc, one_mul] at h
    change (D.spanningTrees g).card + (C.spanningTrees (G.contractVertex e g)).card = _
    rw [hz', zero_add]
    exact_mod_cast h.symm

/-- The nonloop contracted tree count is the original diagonal transpedance. -/
theorem Network.treeCount_contractEdge_eq_transpedance (G : Network V E) (g : V) (e : E)
    (hg : ∀ v, G.Reaches v g) (hne : G.tail e ≠ G.head e) :
    (((G.contractEdge e).spanningTrees (G.contractVertex e g)).card : ℤ) =
      G.groundedTranspedance g (G.tail e) (G.head e) (G.tail e) (G.head e) := by
  have hd := G.treeCount_deleteEdge_transfer g e hg
  have h := G.treeCount_delete_add_contract g e hg hne
  have hs : (((G.deleteEdge e).spanningTrees g).card : ℤ) +
      (((G.contractEdge e).spanningTrees (G.contractVertex e g)).card : ℤ) =
        (G.spanningTrees g).card := by exact_mod_cast h
  omega

/-- Integer transpedance identity for a connected deletion. -/
theorem Network.groundedTranspedance_deleteEdge_mul (G : Network V E) (g a b c d : V) (e : E)
    (hg : ∀ v, G.Reaches v g) (hh : ∀ v, (G.deleteEdge e).Reaches v g) :
    ((G.spanningTrees g).card : ℤ) *
        (G.groundedTranspedance g a b c d - (G.deleteEdge e).groundedTranspedance g a b c d) =
      G.groundedTranspedance g a b c d * G.groundedTranspedance g (G.tail e) (G.head e) (G.tail e) (G.head e) -
        G.groundedTranspedance g a b (G.tail e) (G.head e) * G.groundedTranspedance g (G.tail e) (G.head e) c d := by
  let H := G.deleteEdge e
  let x := G.tail e
  let y := G.head e
  have hmat : H.reducedLaplacian {g} ℝ = G.reducedLaplacian {g} ℝ +
      (-1 : ℝ) • Matrix.vecMulVec (groundedPairSource ℝ g x y) (groundedPairSource ℝ g x y) := by
    simpa only [neg_smul, one_smul, sub_eq_add_neg] using
      G.reducedLaplacian_deleteEdge_rankOne ℝ g e
  have hc := G.groundedTransfer_rankOne_treeCount H g x y (-1) hg hmat
  have hden := G.groundedTransfer_rankOne_den_ne_zero H g x y (-1) hg hh hmat
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hc hden
  have hz := G.groundedTransfer_deleteEdge g a b c d e hg hh
  change H.groundedTransfer ℝ g a b c d = G.groundedTransfer ℝ g a b c d +
      G.groundedTransfer ℝ g a b x y * G.groundedTransfer ℝ g x y c d /
        (1 - G.groundedTransfer ℝ g x y x y) at hz
  have he : ((G.spanningTrees g).card : ℝ) *
      ((G.groundedTranspedance g a b c d : ℝ) - (H.groundedTranspedance g a b c d : ℝ)) =
    (G.groundedTranspedance g a b c d : ℝ) * (G.groundedTranspedance g x y x y : ℝ) -
      (G.groundedTranspedance g a b x y : ℝ) * (G.groundedTranspedance g x y c d : ℝ) := by
    rw [H.groundedTranspedance_eq_treeCount_mul g a b c d hh,
      G.groundedTranspedance_eq_treeCount_mul g a b c d hg,
      G.groundedTranspedance_eq_treeCount_mul g x y x y hg,
      G.groundedTranspedance_eq_treeCount_mul g a b x y hg,
      G.groundedTranspedance_eq_treeCount_mul g x y c d hg, hc, hz]
    field_simp [hden]
    ring
  exact_mod_cast he

/-- Integer transpedance identity under contraction of a nonloop edge. -/
theorem Network.groundedTranspedance_contractEdge_mul (G : Network V E)
    (g a b c d : V) (e : E) (hg : ∀ v, G.Reaches v g) (hne : G.tail e ≠ G.head e) :
    ((G.spanningTrees g).card : ℤ) *
      (G.contractEdge e).groundedTranspedance (G.contractVertex e g)
        (G.contractVertex e a) (G.contractVertex e b)
        (G.contractVertex e c) (G.contractVertex e d) =
      G.groundedTranspedance g a b c d * G.groundedTranspedance g (G.tail e) (G.head e) (G.tail e) (G.head e) -
        G.groundedTranspedance g a b (G.tail e) (G.head e) * G.groundedTranspedance g (G.tail e) (G.head e) c d := by
  let H := G.contractEdge e
  let f := G.contractVertex e
  let x := G.tail e
  let y := G.head e
  have hh := G.contractEdge_reaches e g hg
  have hcount := G.treeCount_contractEdge_eq_transpedance g e hg hne
  have hc : ((H.spanningTrees (f g)).card : ℝ) =
      (G.groundedTranspedance g x y x y : ℝ) := by exact_mod_cast hcount
  have hden : G.groundedTransfer ℝ g x y x y ≠ 0 :=
    ne_of_gt (G.groundedTransfer_diagonal_pos g x y hne hg)
  have hz := G.groundedTransfer_contractEdge e g a b c d hg
  change H.groundedTransfer ℝ (f g) (f a) (f b) (f c) (f d) =
      G.groundedTransfer ℝ g a b c d -
        G.groundedTransfer ℝ g a b x y * G.groundedTransfer ℝ g x y c d /
          G.groundedTransfer ℝ g x y x y at hz
  have he : ((G.spanningTrees g).card : ℝ) *
      (H.groundedTranspedance (f g) (f a) (f b) (f c) (f d) : ℝ) =
      (G.groundedTranspedance g a b c d : ℝ) * (G.groundedTranspedance g x y x y : ℝ) -
      (G.groundedTranspedance g a b x y : ℝ) * (G.groundedTranspedance g x y c d : ℝ) := by
    rw [H.groundedTranspedance_eq_treeCount_mul _ _ _ _ _ hh, hc,
      G.groundedTranspedance_eq_treeCount_mul g a b c d hg,
      G.groundedTranspedance_eq_treeCount_mul g x y x y hg,
      G.groundedTranspedance_eq_treeCount_mul g a b x y hg,
      G.groundedTranspedance_eq_treeCount_mul g x y c d hg, hz]
    field_simp [hden]
  exact_mod_cast he

/-- Identification of a distinct pair, realized by adjoining a fresh index
and contracting it. No weighted network is needed for ideal shorting. -/
theorem Network.groundedTransfer_identifyPair (G : Network V E)
    (g a b c d x y : V) (hg : ∀ v, G.Reaches v g) (hne : x ≠ y) :
    ((G.addPolarEdge x y).contractEdge none).groundedTransfer ℝ
      ((G.addPolarEdge x y).contractVertex none g)
      ((G.addPolarEdge x y).contractVertex none a)
      ((G.addPolarEdge x y).contractVertex none b)
      ((G.addPolarEdge x y).contractVertex none c)
      ((G.addPolarEdge x y).contractVertex none d) =
    G.groundedTransfer ℝ g a b c d -
      G.groundedTransfer ℝ g a b x y * G.groundedTransfer ℝ g x y c d /
        G.groundedTransfer ℝ g x y x y := by
  let H := G.addPolarEdge x y
  have hh : ∀ v, H.Reaches v g := fun v => G.reaches_addPolarEdge x y (hg v)
  have he := H.groundedTransfer_contractEdge none g a b c d hh
  change (H.contractEdge none).groundedTransfer ℝ (H.contractVertex none g)
      (H.contractVertex none a) (H.contractVertex none b)
      (H.contractVertex none c) (H.contractVertex none d) =
    H.groundedTransfer ℝ g a b c d -
      H.groundedTransfer ℝ g a b x y * H.groundedTransfer ℝ g x y c d /
        H.groundedTransfer ℝ g x y x y at he
  rw [he]
  change (G.addPolarEdge x y).groundedTransfer ℝ g a b c d -
    (G.addPolarEdge x y).groundedTransfer ℝ g a b x y *
      (G.addPolarEdge x y).groundedTransfer ℝ g x y c d /
        (G.addPolarEdge x y).groundedTransfer ℝ g x y x y = _
  rw [G.groundedTransfer_addPolarEdge g a b c d x y hg,
    G.groundedTransfer_addPolarEdge g a b x y x y hg,
    G.groundedTransfer_addPolarEdge g x y c d x y hg,
    G.groundedTransfer_addPolarEdge g x y x y x y hg]
  let r := G.groundedTransfer ℝ g x y x y
  let u := G.groundedTransfer ℝ g a b x y
  let v := G.groundedTransfer ℝ g x y c d
  let z := G.groundedTransfer ℝ g a b c d
  have hp : 0 < r := G.groundedTransfer_diagonal_pos g x y hne hg
  have h1 : 1 + r ≠ 0 := by linarith
  have hr : r ≠ 0 := hp.ne'
  have hsub (t : ℝ) : t - t * r / (1 + r) = t / (1 + r) := by
    field_simp [h1]
    ring
  change z - u * v / (1 + r) -
    (u - u * r / (1 + r)) * (v - r * v / (1 + r)) /
      (r - r * r / (1 + r)) = z - u * v / r
  rw [mul_comm r v, hsub u, hsub v, hsub r]
  have hquot : r / (1 + r) ≠ 0 := div_ne_zero hr h1
  field_simp [h1, hr, hquot]
  ring

#print axioms Network.deleteEdge_reaches_of_endpoints
#print axioms Network.treeCount_deleteEdge_transfer
#print axioms Network.treeCount_delete_add_contract
#print axioms Network.treeCount_contractEdge_eq_transpedance
#print axioms Network.groundedTranspedance_deleteEdge_mul
#print axioms Network.groundedTranspedance_contractEdge_mul
#print axioms Network.groundedTransfer_identifyPair

end Theorie.Reseaux
