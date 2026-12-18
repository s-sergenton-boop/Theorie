import Reseaux.TransferForms
import Fondations.RankOneUpdates
import Graphes.GraphicDeletion

/-! # Edge addition and deletion as rank-one Laplacian updates

The new coefficient is a signed pair source. Connectivity controls the
inverse formula, while the determinant detects singular deletion. -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E F : Type*} [DecidableEq V] [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
/-- Incidence columns equal source differences, including a zero loop column. -/
theorem Network.incidence_eq_pairSource (G : Network V E)
    (R : Type*) [Ring R] (e : E) (v : V) :
    G.incidence R v e = pairSource R (G.tail e) (G.head e) v := by
  classical
  by_cases ht : v = G.tail e <;> by_cases hh : v = G.head e <;>
    simp [Network.incidence, pairSource, ht, hh, eq_comm]

omit [Fintype V] in
/-- Adjoining a fresh index gives a rank-one update at any ground. -/
theorem Network.reducedLaplacian_addPolarEdge_rankOne (G : Network V E)
    (R : Type*) [CommRing R] (g a b : V) :
    (G.addPolarEdge a b).reducedLaplacian {g} R =
      G.reducedLaplacian {g} R +
        Matrix.vecMulVec (groundedPairSource R g a b) (groundedPairSource R g a b) := by
  ext i j
  change (∑ e : Option E, (G.addPolarEdge a b).incidence R i.val e *
      (G.addPolarEdge a b).incidence R j.val e) =
    (∑ e : E, G.incidence R i.val e * G.incidence R j.val e) +
      pairSource R a b i.val * pairSource R a b j.val
  rw [Fintype.sum_option]
  simp only [Network.incidence_addPolarEdge_some]
  have h (v : V) : (G.addPolarEdge a b).incidence R v none = pairSource R a b v :=
    (G.addPolarEdge a b).incidence_eq_pairSource R none v
  rw [h, h]
  ring

omit [Fintype V] in
/-- Deletion is the opposite update with the original edge column. -/
theorem Network.reducedLaplacian_deleteEdge_rankOne [DecidableEq E] (G : Network V E)
    (R : Type*) [CommRing R] (g : V) (e : E) :
    (G.deleteEdge e).reducedLaplacian {g} R =
      G.reducedLaplacian {g} R -
        Matrix.vecMulVec (groundedPairSource R g (G.tail e) (G.head e))
          (groundedPairSource R g (G.tail e) (G.head e)) := by
  ext i j
  let f : E → R := fun k => G.incidence R i.val k * G.incidence R j.val k
  change (∑ k : ↥(Finset.univ.erase e : Finset E), f k.val) =
    (∑ k : E, f k) - pairSource R (G.tail e) (G.head e) i.val *
      pairSource R (G.tail e) (G.head e) j.val
  rw [← Finset.sum_subtype (Finset.univ.erase e) (fun k => by simp) f]
  have h := Finset.sum_erase_add (Finset.univ : Finset E) f (Finset.mem_univ e)
  have he : f e = pairSource R (G.tail e) (G.head e) i.val *
      pairSource R (G.tail e) (G.head e) j.val := by
    simp only [f, G.incidence_eq_pairSource]
  rw [he] at h
  exact eq_sub_of_add_eq h

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem Network.reaches_addPolarEdge (G : Network V E) (a b : V) {v w : V}
    (h : G.Reaches v w) : (G.addPolarEdge a b).Reaches v w := by
  apply G.reaches_transfer_of_edgePaths (G.addPolarEdge a b) _ h
  intro e
  exact Relation.ReflTransGen.single (Or.inl ⟨some e, rfl, rfl⟩)

variable [Fintype F]

/-- The denominator of a rank-one inverse formula is nonzero exactly when
the new grounded matrix is nonsingular, assuming the old network connected. -/
theorem Network.groundedTransfer_rankOne_det (G : Network V E) (H : Network V F)
    (g x y : V) (l : ℝ) (hr : ∀ v, G.Reaches v g)
    (hmat : H.reducedLaplacian {g} ℝ = G.reducedLaplacian {g} ℝ +
      l • Matrix.vecMulVec (groundedPairSource ℝ g x y) (groundedPairSource ℝ g x y)) :
    (H.reducedLaplacian {g} ℝ).det =
      (G.reducedLaplacian {g} ℝ).det * (1 + l * G.groundedTransfer ℝ g x y x y) := by
  have hA := (Matrix.isUnit_iff_isUnit_det _).mp
    (G.reducedLaplacian_isUnit {g} (fun v => ⟨g, by simp, hr v⟩))
  rw [hmat]
  exact matrix_det_rankOne _ _ _ _ hA

theorem Network.groundedTransfer_rankOne_den_ne_zero (G : Network V E) (H : Network V F)
    (g x y : V) (l : ℝ) (hg : ∀ v, G.Reaches v g) (hh : ∀ v, H.Reaches v g)
    (hmat : H.reducedLaplacian {g} ℝ = G.reducedLaplacian {g} ℝ +
      l • Matrix.vecMulVec (groundedPairSource ℝ g x y) (groundedPairSource ℝ g x y)) :
    1 + l * G.groundedTransfer ℝ g x y x y ≠ 0 := by
  have hn := H.reducedLaplacian_det_ne_zero {g} (fun v => ⟨g, by simp, hh v⟩)
  rw [G.groundedTransfer_rankOne_det H g x y l hg hmat] at hn
  exact (mul_ne_zero_iff.mp hn).2

theorem Network.groundedTransfer_rankOne_eq (G : Network V E) (H : Network V F)
    (g a b c d x y : V) (l : ℝ) (hg : ∀ v, G.Reaches v g) (hh : ∀ v, H.Reaches v g)
    (hmat : H.reducedLaplacian {g} ℝ = G.reducedLaplacian {g} ℝ +
      l • Matrix.vecMulVec (groundedPairSource ℝ g x y) (groundedPairSource ℝ g x y)) :
    H.groundedTransfer ℝ g a b c d = G.groundedTransfer ℝ g a b c d -
      l * G.groundedTransfer ℝ g a b x y * G.groundedTransfer ℝ g x y c d /
        (1 + l * G.groundedTransfer ℝ g x y x y) := by
  have hA := (Matrix.isUnit_iff_isUnit_det _).mp
    (G.reducedLaplacian_isUnit {g} (fun v => ⟨g, by simp, hg v⟩))
  have hd := G.groundedTransfer_rankOne_den_ne_zero H g x y l hg hh hmat
  unfold Network.groundedTransfer at hd ⊢
  rw [hmat, matrix_inv_rankOne_mulVec _ _ _ _ l hA hd,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

theorem Network.groundedTransfer_addPolarEdge (G : Network V E)
    (g a b c d x y : V) (hr : ∀ v, G.Reaches v g) :
    (G.addPolarEdge x y).groundedTransfer ℝ g a b c d =
      G.groundedTransfer ℝ g a b c d -
        G.groundedTransfer ℝ g a b x y * G.groundedTransfer ℝ g x y c d /
          (1 + G.groundedTransfer ℝ g x y x y) := by
  have hmat : (G.addPolarEdge x y).reducedLaplacian {g} ℝ =
      G.reducedLaplacian {g} ℝ +
        (1 : ℝ) • Matrix.vecMulVec (groundedPairSource ℝ g x y) (groundedPairSource ℝ g x y) := by
    simpa only [one_smul] using G.reducedLaplacian_addPolarEdge_rankOne ℝ g x y
  simpa only [one_mul] using G.groundedTransfer_rankOne_eq (G.addPolarEdge x y)
    g a b c d x y 1 hr (fun v => G.reaches_addPolarEdge x y (hr v)) hmat

theorem Network.groundedTransfer_deleteEdge [DecidableEq E] (G : Network V E)
    (g a b c d : V) (e : E) (hg : ∀ v, G.Reaches v g)
    (hh : ∀ v, (G.deleteEdge e).Reaches v g) :
    (G.deleteEdge e).groundedTransfer ℝ g a b c d =
      G.groundedTransfer ℝ g a b c d +
        G.groundedTransfer ℝ g a b (G.tail e) (G.head e) *
          G.groundedTransfer ℝ g (G.tail e) (G.head e) c d /
            (1 - G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail e) (G.head e)) := by
  have hmat : (G.deleteEdge e).reducedLaplacian {g} ℝ =
      G.reducedLaplacian {g} ℝ +
        (-1 : ℝ) • Matrix.vecMulVec (groundedPairSource ℝ g (G.tail e) (G.head e))
          (groundedPairSource ℝ g (G.tail e) (G.head e)) := by
    simpa only [neg_smul, one_smul, sub_eq_add_neg] using
      G.reducedLaplacian_deleteEdge_rankOne ℝ g e
  simpa only [neg_mul, one_mul, neg_div, sub_eq_add_neg, neg_neg] using
    G.groundedTransfer_rankOne_eq (G.deleteEdge e)
      g a b c d (G.tail e) (G.head e) (-1) hg hh hmat

theorem Network.deleteEdge_det_eq_zero_iff [DecidableEq E] (G : Network V E)
    (g : V) (e : E) (hg : ∀ v, G.Reaches v g) :
    ((G.deleteEdge e).reducedLaplacian {g} ℝ).det = 0 ↔
      G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail e) (G.head e) = 1 := by
  have hmat : (G.deleteEdge e).reducedLaplacian {g} ℝ =
      G.reducedLaplacian {g} ℝ +
        (-1 : ℝ) • Matrix.vecMulVec (groundedPairSource ℝ g (G.tail e) (G.head e))
          (groundedPairSource ℝ g (G.tail e) (G.head e)) := by
    simpa only [neg_smul, one_smul, sub_eq_add_neg] using
      G.reducedLaplacian_deleteEdge_rankOne ℝ g e
  rw [G.groundedTransfer_rankOne_det (G.deleteEdge e) g _ _ (-1) hg hmat,
    mul_eq_zero]
  have hn := G.reducedLaplacian_det_ne_zero {g} (fun v => ⟨g, by simp, hg v⟩)
  simp only [hn, false_or, neg_mul, one_mul]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Determinant update in terms of actual tree counts. -/
theorem Network.groundedTransfer_rankOne_treeCount [DecidableEq E] [DecidableEq F]
    (G : Network V E) (H : Network V F)
    (g x y : V) (l : ℝ) (hg : ∀ v, G.Reaches v g)
    (hmat : H.reducedLaplacian {g} ℝ = G.reducedLaplacian {g} ℝ +
      l • Matrix.vecMulVec (groundedPairSource ℝ g x y) (groundedPairSource ℝ g x y)) :
    ((H.spanningTrees g).card : ℝ) =
      ((G.spanningTrees g).card : ℝ) * (1 + l * G.groundedTransfer ℝ g x y x y) := by
  have h := G.groundedTransfer_rankOne_det H g x y l hg hmat
  rw [← H.cast_reducedLaplacian_det, ← G.cast_reducedLaplacian_det,
    H.reducedLaplacian_singleton_det_eq_card_spanningTrees,
    G.reducedLaplacian_singleton_det_eq_card_spanningTrees, Int.cast_natCast, Int.cast_natCast] at h
  exact h

/-- Integer divisibility identity for the addition of a single indexed edge.
This is the rank-one identity used in the arithmetic of full currents. -/
theorem Network.groundedTranspedance_addPolarEdge_mul [DecidableEq E] (G : Network V E)
    (g a b c d x y : V) (hg : ∀ v, G.Reaches v g) :
    ((G.spanningTrees g).card : ℤ) *
        ((G.addPolarEdge x y).groundedTranspedance g a b c d - G.groundedTranspedance g a b c d) =
      G.groundedTranspedance g a b c d * G.groundedTranspedance g x y x y -
        G.groundedTranspedance g a b x y * G.groundedTranspedance g x y c d := by
  let H := G.addPolarEdge x y
  have hh (v : V) : H.Reaches v g := G.reaches_addPolarEdge x y (hg v)
  have hmat : H.reducedLaplacian {g} ℝ = G.reducedLaplacian {g} ℝ +
      (1 : ℝ) • Matrix.vecMulVec (groundedPairSource ℝ g x y) (groundedPairSource ℝ g x y) := by
    simpa only [one_smul] using G.reducedLaplacian_addPolarEdge_rankOne ℝ g x y
  have hcount := G.groundedTransfer_rankOne_treeCount H g x y 1 hg hmat
  have hden := G.groundedTransfer_rankOne_den_ne_zero H g x y 1 hg hh hmat
  rw [one_mul] at hcount hden
  have hz := G.groundedTransfer_addPolarEdge g a b c d x y hg
  change H.groundedTransfer ℝ g a b c d = _ at hz
  have he : ((G.spanningTrees g).card : ℝ) *
      ((H.groundedTranspedance g a b c d : ℝ) - (G.groundedTranspedance g a b c d : ℝ)) =
    (G.groundedTranspedance g a b c d : ℝ) * (G.groundedTranspedance g x y x y : ℝ) -
      (G.groundedTranspedance g a b x y : ℝ) * (G.groundedTranspedance g x y c d : ℝ) := by
    rw [H.groundedTranspedance_eq_treeCount_mul g a b c d hh,
      G.groundedTranspedance_eq_treeCount_mul g a b c d hg,
      G.groundedTranspedance_eq_treeCount_mul g x y x y hg,
      G.groundedTranspedance_eq_treeCount_mul g a b x y hg,
      G.groundedTranspedance_eq_treeCount_mul g x y c d hg,
      hcount, hz]
    field_simp [hden]
    ring
  exact_mod_cast he

theorem Network.treeCount_dvd_transpedance_minor [DecidableEq E] (G : Network V E)
    (g a b c d x y : V) (hg : ∀ v, G.Reaches v g) :
    ((G.spanningTrees g).card : ℤ) ∣
      G.groundedTranspedance g a b c d * G.groundedTranspedance g x y x y -
        G.groundedTranspedance g a b x y * G.groundedTranspedance g x y c d :=
  ⟨_, (G.groundedTranspedance_addPolarEdge_mul g a b c d x y hg).symm⟩

#print axioms Network.incidence_eq_pairSource
#print axioms Network.reducedLaplacian_addPolarEdge_rankOne
#print axioms Network.reducedLaplacian_deleteEdge_rankOne
#print axioms Network.reaches_addPolarEdge
#print axioms Network.groundedTransfer_rankOne_det
#print axioms Network.groundedTransfer_rankOne_den_ne_zero
#print axioms Network.groundedTransfer_rankOne_eq
#print axioms Network.groundedTransfer_addPolarEdge
#print axioms Network.groundedTransfer_deleteEdge
#print axioms Network.deleteEdge_det_eq_zero_iff
#print axioms Network.groundedTransfer_rankOne_treeCount
#print axioms Network.groundedTranspedance_addPolarEdge_mul
#print axioms Network.treeCount_dvd_transpedance_minor

end Theorie.Reseaux
