import Reseaux.GroupesCritiques.MonodromyPairing
import Reseaux.GroupesCritiques.CurrentReductionCritical
import Reseaux.GroupesCritiques.CriticalMarkedDuality

/-! # IX.K.4 — Intrinsic polar classes, transfer and incidence duality -/

noncomputable section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The intrinsic polar class, independent of a grounded presentation. -/
def intrinsicPolarClass (G : Network V E) (a b : V) : Jacobian G :=
  jacobianClass G (vertexDifference a b)

theorem intrinsicPolarClass_self (G : Network V E) (a : V) :
    intrinsicPolarClass G a a = 0 := by
  have h : vertexDifference a a = 0 := by
    apply Subtype.ext
    funext v
    simp [vertexDifference, pairSource]
  rw [intrinsicPolarClass, h, map_zero]

theorem intrinsicPolarClass_add (G : Network V E) (a b c : V) :
    intrinsicPolarClass G a b + intrinsicPolarClass G b c = intrinsicPolarClass G a c := by
  have h : vertexDifference a b + vertexDifference b c = vertexDifference a c := by
    apply Subtype.ext
    funext v
    change ((if v = a then 1 else 0) - (if v = b then 1 else 0) : ℤ) +
      ((if v = b then 1 else 0) - (if v = c then 1 else 0)) = _
    change _ = ((if v = a then 1 else 0) - (if v = c then 1 else 0) : ℤ)
    ring
  unfold intrinsicPolarClass
  rw [← map_add, h]

theorem intrinsicPolarClass_reverse (G : Network V E) (a b : V) :
    intrinsicPolarClass G b a = -intrinsicPolarClass G a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [intrinsicPolarClass_add, intrinsicPolarClass_self]

theorem divisorRestriction_vertexDifference_ground (a b : V) :
    divisorRestriction b (vertexDifference a b) = groundedSource a b := by
  funext i
  have hi : i.val ≠ b := by simpa using i.property
  change ((if i.val = a then 1 else 0) - (if i.val = b then 1 else 0) : ℤ) = _
  simp [groundedSource, hi]

theorem jacobianCriticalEquiv_polarClass (G : Network V E) (a b : V) :
    jacobianCriticalEquiv G b (intrinsicPolarClass G a b) = G.polarClass a b := by
  rw [intrinsicPolarClass, jacobianCriticalEquiv_class,
    divisorRestriction_vertexDifference_ground, Network.polarClass]

omit [Fintype E] in
theorem rationalDivisorRestriction_vertexDifference (g a b : V) :
    rationalDivisorRestriction g (vertexDifference a b) =
      groundedPairSource ℚ g a b := by
  funext i
  change (((if i.val = a then 1 else 0) - (if i.val = b then 1 else 0) : ℤ) : ℚ) = _
  simp [groundedPairSource, pairSource, eq_comm]

theorem monodromyPair_polar_transfer (G : Network V E) (g a b c d : V)
    (hr : ∀ v, G.Reaches v g) :
    monodromyPair G g hr (intrinsicPolarClass G a b) (intrinsicPolarClass G c d) =
      (G.groundedTransfer ℚ g a b c d : RationalModInteger) := by
  rw [monodromyPair_symm G g hr]
  unfold intrinsicPolarClass
  rw [monodromyPair_reducedInverse, rationalDivisorRestriction_vertexDifference,
    rationalDivisorRestriction_vertexDifference]
  rfl

theorem monodromyPair_polar_transfer_ground_independent (G : Network V E)
    (g k a b c d : V) (hg : ∀ v, G.Reaches v g) (hk : ∀ v, G.Reaches v k) :
    monodromyPair G g hg (intrinsicPolarClass G a b) (intrinsicPolarClass G c d) =
      (G.groundedTransfer ℚ k a b c d : RationalModInteger) := by
  rw [monodromyPair_polar_transfer, G.groundedTransfer_rat_ground_independent g k a b c d hg hk]

theorem polar_transfer_real_potential (G : Network V E) (g a b c d : V)
    (hne : a ≠ b) (hg : ∀ v, G.Reaches v g) (hb : ∀ v, G.Reaches v b) :
    (G.groundedTransfer ℚ g a b c d : ℝ) =
      G.unitCurrentPotential a b hne hb c - G.unitCurrentPotential a b hne hb d := by
  rw [G.groundedTransfer_rat_cast g a b c d hg,
    G.groundedTransfer_eq_unitCurrent_difference g a b c d hne hg hb]

section ArithmeticTransfer

variable [DecidableEq E]

theorem monodromyPair_polar_transpedance (G : Network V E)
    (g a b c d : V) (hr : ∀ v, G.Reaches v g) :
    monodromyPair G g hr (intrinsicPolarClass G a b) (intrinsicPolarClass G c d) =
      (((G.groundedTranspedance g a b c d : ℚ) /
        ((G.spanningTrees g).card : ℚ)) : RationalModInteger) := by
  rw [monodromyPair_polar_transfer, G.groundedTransfer_eq_transpedance_div_treeCount g a b c d hr]

end ArithmeticTransfer

private theorem monodromyPair_zero_of_polar_generators (G : Network V E) (g : V)
    (hr : ∀ v, G.Reaches v g) (x : Jacobian G)
    (h : ∀ v, monodromyPair G g hr x (intrinsicPolarClass G v g) = 0) :
    x = 0 := by
  apply monodromyPair_nondegenerate G g hr x
  intro y
  obtain ⟨D, rfl⟩ := (principalDivisors G).mkQ_surjective y
  change monodromyPair G g hr x (jacobianClass G D) = 0
  rw [jacobianClass_sum_vertexDifference G D g]
  simp only [map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro v _
  change D.val v • monodromyPair G g hr x (intrinsicPolarClass G v g) = 0
  rw [h v, smul_zero]

theorem intrinsicPolarClass_nsmul_zero_iff_den (G : Network V E)
    (g a b : V) (hr : ∀ v, G.Reaches v g) (n : ℕ) :
    n • intrinsicPolarClass G a b = 0 ↔
      ∀ v : V, (G.groundedTransfer ℚ g a b v g).den ∣ n := by
  have hp (v : V) :
      monodromyPair G g hr (n • intrinsicPolarClass G a b) (intrinsicPolarClass G v g) = 0 ↔
        (G.groundedTransfer ℚ g a b v g).den ∣ n := by
    rw [map_nsmul]
    change n • monodromyPair G g hr (intrinsicPolarClass G a b) (intrinsicPolarClass G v g) = 0 ↔ _
    rw [monodromyPair_polar_transfer,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, rationalModInteger_order]
  constructor
  · intro hn v
    apply (hp v).mp
    rw [hn, map_zero, LinearMap.zero_apply]
  · intro hn
    apply monodromyPair_zero_of_polar_generators G g hr
    intro v
    exact (hp v).mpr (hn v)

theorem intrinsicPolarClass_order_eq_lcm_den (G : Network V E)
    (g a b : V) (hr : ∀ v, G.Reaches v g) :
    addOrderOf (intrinsicPolarClass G a b) =
      Finset.univ.lcm (fun v : V => (G.groundedTransfer ℚ g a b v g).den) := by
  apply addOrderOf_eq_of_multiples_iff
  intro n
  rw [intrinsicPolarClass_nsmul_zero_iff_den G g a b hr n, Finset.lcm_dvd_iff]
  simp only [Finset.mem_univ, true_implies]

theorem intrinsicPolarClass_order_eq_historical (G : Network V E) (a b : V) :
    addOrderOf (intrinsicPolarClass G a b) = addOrderOf (G.polarClass a b) := by
  rw [← jacobianCriticalEquiv_polarClass G a b]
  exact (addOrderOf_injective (jacobianCriticalEquiv G b).toAddMonoidHom
    (jacobianCriticalEquiv G b).injective (intrinsicPolarClass G a b)).symm

theorem intrinsicPolarClass_order_eq_reduction [DecidableEq E]
    (G : Network V E) (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    addOrderOf (intrinsicPolarClass G a b) =
      (G.spanningTrees b).card / G.currentReduction a b := by
  rw [intrinsicPolarClass_order_eq_historical,
    G.polarClass_order_eq_treeCount_div_reduction a b hne hr]

def intrinsicPolarIndex (G : Network V E) (a b : V) : ℕ :=
  (AddSubgroup.zmultiples (intrinsicPolarClass G a b)).index

theorem intrinsicPolarIndex_eq_historical (G : Network V E) (a b : V) :
    intrinsicPolarIndex G a b = G.polarIndex a b := by
  unfold intrinsicPolarIndex Network.polarIndex
  rw [← jacobianCriticalEquiv_polarClass G a b]
  let e := (jacobianCriticalEquiv G b).toAddEquiv
  let p := intrinsicPolarClass G a b
  change (AddSubgroup.zmultiples p).index = (AddSubgroup.zmultiples (e p)).index
  have hm : (AddSubgroup.zmultiples p).map e.toAddMonoidHom = AddSubgroup.zmultiples (e p) :=
    AddMonoidHom.map_zmultiples e.toAddMonoidHom p
  rw [← hm]
  exact (AddSubgroup.index_map_equiv (AddSubgroup.zmultiples p) e).symm

theorem intrinsicPolarIndex_eq_reduction [DecidableEq E]
    (G : Network V E) (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    intrinsicPolarIndex G a b = G.currentReduction a b := by
  rw [intrinsicPolarIndex_eq_historical, G.currentReduction_eq_polarIndex a b hne hr]

section IncidenceDuality

variable {U : Type*} [Fintype U] [DecidableEq U]

def jacobianIncidenceDualEquiv {G : Network V E} {D : Network U E}
    (h : G.IsIncidenceDual D) (b : V) (d : U) : Jacobian G ≃ₗ[ℤ] Jacobian D :=
  ((jacobianCriticalEquiv G b).trans (h.criticalGroupEquiv b d)).trans
    (jacobianCriticalEquiv D d).symm

theorem jacobianIncidenceDualEquiv_polarClass
    {G : Network V E} {D : Network U E} (h : G.IsIncidenceDual D)
    (a b : V) (c d : U) (e : E)
    (hg : (G.tail e = a ∧ G.head e = b) ∨ (G.tail e = b ∧ G.head e = a))
    (hd : (D.tail e = c ∧ D.head e = d) ∨ (D.tail e = d ∧ D.head e = c)) :
    PreservesMarkedClassUpToSign (jacobianIncidenceDualEquiv h b d)
      (intrinsicPolarClass G a b) (intrinsicPolarClass D c d) := by
  have hp := h.criticalGroupEquiv_polarClass a b c d e hg hd
  unfold PreservesMarkedClassUpToSign at hp ⊢
  unfold jacobianIncidenceDualEquiv
  simp only [LinearEquiv.trans_apply, jacobianCriticalEquiv_polarClass]
  rcases hp with hp | hp
  · left
    rw [hp, ← jacobianCriticalEquiv_polarClass D c d, LinearEquiv.symm_apply_apply]
  · right
    rw [hp, map_neg, ← jacobianCriticalEquiv_polarClass D c d, LinearEquiv.symm_apply_apply]

end IncidenceDuality

end Theorie.Reseaux
