import Mathlib.LinearAlgebra.Matrix.PosDef
import Reseaux.TransferCoefficients

/-! # Bilinear forms of grounded inverse Laplacians

General balanced sources recover the intrinsic form; pair sources specialize
to the previously defined transfer coefficients. -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- The inverse of the grounded Laplacian as a bilinear form, in the
coordinates outside the ground. The first argument is the test source. -/
noncomputable def Network.groundedTransferForm (G : Network V E)
    (K : Type*) [Field K] (g : V) :
    LinearMap.BilinForm K ({v : V // v ∉ ({g} : Finset V)} → K) :=
  Matrix.toBilin' (G.reducedLaplacian {g} K)⁻¹

theorem Network.groundedTransferForm_apply (G : Network V E)
    (K : Type*) [Field K] (g : V)
    (s t : {v : V // v ∉ ({g} : Finset V)} → K) :
    G.groundedTransferForm K g t s = t ⬝ᵥ (G.reducedLaplacian {g} K)⁻¹ *ᵥ s :=
  Matrix.toBilin'_apply' _ _ _

theorem Network.groundedTransferForm_pair (G : Network V E)
    (K : Type*) [Field K] (g a b c d : V) :
    G.groundedTransferForm K g (groundedPairSource K g c d)
      (groundedPairSource K g a b) = G.groundedTransfer K g a b c d :=
  G.groundedTransferForm_apply K g _ _

theorem Network.groundedTransferForm_symm (G : Network V E)
    (K : Type*) [Field K] (g : V) : (G.groundedTransferForm K g).IsSymm := by
  unfold Network.groundedTransferForm
  rw [Matrix.isSymm_toBilin'_iff_isSymm]
  change ((G.reducedLaplacian {g} K)⁻¹)ᵀ = (G.reducedLaplacian {g} K)⁻¹
  rw [Matrix.transpose_nonsing_inv, G.reducedLaplacian_transpose]

/-- Pairing an interior vector with a restricted full vector. -/
theorem dotProduct_restrict_zeroExtend (R : Type*) [Ring R] (g : V)
    (s : V → R) (z : {v : V // v ∉ ({g} : Finset V)} → R) :
    (fun i : {v : V // v ∉ ({g} : Finset V)} => s i.val) ⬝ᵥ z = ∑ v : V, s v * zeroExtend {g} z v := by
  let f : V → R := fun v => s v * zeroExtend {g} z v
  calc
    _ = ∑ i : {v : V // v ∉ ({g} : Finset V)}, f i.val := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      simp [f, zeroExtend_interior]
    _ = ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ ({g} : Finset V)), f v := by
      exact (Finset.sum_subtype _ (fun v => by simp) f).symm
    _ = ∑ v : V, f v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ ({g} : Finset V)
      · simp [hv, f, zeroExtend_boundary {g} z hv]
      · simp [hv]

/-- Energy on zero-extended grounded coordinates. -/
theorem Network.reducedLaplacian_quadratic_eq_energy (G : Network V E) (g : V)
    (z : {v : V // v ∉ ({g} : Finset V)} → ℝ) :
    z ⬝ᵥ G.reducedLaplacian {g} ℝ *ᵥ z = G.energy (zeroExtend {g} z) := by
  have he : G.reducedLaplacian {g} ℝ *ᵥ z =
      fun i => G.divergence (zeroExtend {g} z) i.val := by
    funext i
    rw [G.reducedLaplacian_mulVec, G.laplacian_mulVec_divergence]
  rw [he, dotProduct_comm, dotProduct_restrict_zeroExtend,
    G.energy_eq_sum_mul_divergence]
  apply Finset.sum_congr rfl
  intro v _
  exact mul_comm _ _

theorem Network.reducedLaplacian_grounded_posDef (G : Network V E) (g : V)
    (hr : ∀ v, G.Reaches v g) : (G.reducedLaplacian {g} ℝ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    exact G.reducedLaplacian_transpose {g} ℝ
  · intro z hz
    have hn : 0 ≤ G.energy (zeroExtend {g} z) := G.energy_nonneg _
    have hne : G.energy (zeroExtend {g} z) ≠ 0 := by
      intro h
      have hc := (G.energy_eq_zero_iff _).mp h
      have hzero : z = 0 := by
        funext i
        have hp := G.potential_eq_of_reaches (zeroExtend {g} z) hc (hr i.val)
        rw [zeroExtend_interior, zeroExtend_boundary {g} z (by simp)] at hp
        exact hp
      exact hz hzero
    have hp := lt_of_le_of_ne hn (Ne.symm hne)
    simpa [G.reducedLaplacian_quadratic_eq_energy] using hp

theorem Network.groundedTransferForm_pos (G : Network V E) (g : V)
    (hr : ∀ v, G.Reaches v g)
    {s : {v : V // v ∉ ({g} : Finset V)} → ℝ} (hs : s ≠ 0) :
    0 < G.groundedTransferForm ℝ g s s := by
  have h := (G.reducedLaplacian_grounded_posDef g hr).inv.dotProduct_mulVec_pos hs
  simpa [G.groundedTransferForm_apply] using h

/-- Potential for an arbitrary (full) source vector restricted outside g. -/
noncomputable def Network.groundedGeneralPotential (G : Network V E)
    (g : V) (s : V → ℝ) : V → ℝ :=
  zeroExtend {g} ((G.reducedLaplacian {g} ℝ)⁻¹ *ᵥ (fun i => s i.val))

theorem Network.groundedGeneralPotential_pair (G : Network V E) (g a b : V) :
    G.groundedGeneralPotential g (pairSource ℝ a b) =
      G.groundedTransferPotential g a b := rfl

theorem Network.groundedGeneralPotential_divergence_off_ground (G : Network V E)
    (g : V) (s : V → ℝ) (hr : ∀ v, G.Reaches v g) (v : V) (hv : v ≠ g) :
    G.divergence (G.groundedGeneralPotential g s) v = s v := by
  let L := G.reducedLaplacian {g} ℝ
  let z := L⁻¹ *ᵥ (fun i => s i.val)
  have hu : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp
    (G.reducedLaplacian_isUnit {g} (fun x => ⟨g, by simp, hr x⟩))
  have hz : L *ᵥ z = fun i => s i.val := by
    change L *ᵥ L⁻¹ *ᵥ (fun i => s i.val) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hu, Matrix.one_mulVec]
  let i : {x : V // x ∉ ({g} : Finset V)} := ⟨v, by simpa using hv⟩
  have he := congrFun hz i
  change (G.reducedLaplacian {g} ℝ *ᵥ z) i = s v at he
  rw [G.reducedLaplacian_mulVec, G.laplacian_mulVec_divergence] at he
  exact he

theorem Network.groundedGeneralPotential_divergence (G : Network V E)
    (g : V) (s : V → ℝ) (hs : ∑ v, s v = 0) (hr : ∀ v, G.Reaches v g)
    (v : V) : G.divergence (G.groundedGeneralPotential g s) v = s v := by
  have he (x : V) (hx : x ≠ g) :=
    G.groundedGeneralPotential_divergence_off_ground g s hr x hx
  by_cases hv : v = g
  · subst v
    have hsum : ∑ x : V, (G.divergence (G.groundedGeneralPotential g s) x - s x) = 0 := by
      rw [Finset.sum_sub_distrib, G.sum_divergence_eq_zero, hs, sub_self]
    rw [Finset.sum_eq_single g] at hsum
    · exact sub_eq_zero.mp hsum
    · intro x _ hx
      rw [he x hx, sub_self]
    · simp
  · exact he v hv

/-- The form on full sources is its restriction to grounded coordinates.
The independence theorem below requires both sources to be balanced. -/
noncomputable def Network.sourceTransfer (G : Network V E) (g : V) (s t : V → ℝ) : ℝ :=
  G.groundedTransferForm ℝ g (fun i => t i.val) (fun i => s i.val)

theorem Network.sourceTransfer_pair (G : Network V E) (g a b c d : V) :
    G.sourceTransfer g (pairSource ℝ a b) (pairSource ℝ c d) =
      G.groundedTransfer ℝ g a b c d := G.groundedTransferForm_pair ℝ g a b c d

theorem Network.sourceTransfer_eq_sum (G : Network V E) (g : V) (s t : V → ℝ) :
    G.sourceTransfer g s t = ∑ v : V, t v * G.groundedGeneralPotential g s v := by
  unfold Network.sourceTransfer Network.groundedGeneralPotential
  rw [G.groundedTransferForm_apply, dotProduct_restrict_zeroExtend]

theorem Network.sourceTransfer_symm (G : Network V E) (g : V) (s t : V → ℝ) :
    G.sourceTransfer g s t = G.sourceTransfer g t s :=
  (G.groundedTransferForm_symm ℝ g).eq _ _

/-- Intrinsic expression as the current scalar product. -/
theorem Network.sourceTransfer_eq_sum_current_mul (G : Network V E) (g : V)
    (s t : V → ℝ) (ht : ∑ v, t v = 0) (hr : ∀ v, G.Reaches v g) :
    G.sourceTransfer g s t =
      ∑ e : E, G.current (G.groundedGeneralPotential g s) e *
        G.current (G.groundedGeneralPotential g t) e := by
  rw [G.sourceTransfer_eq_sum]
  calc
    _ = ∑ v : V, G.groundedGeneralPotential g s v *
        G.divergence (G.groundedGeneralPotential g t) v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [G.groundedGeneralPotential_divergence g t ht hr v, mul_comm]
    _ = _ := G.sum_mul_divergence _ _

theorem Network.sourceTransfer_ground_independent (G : Network V E)
    (g k : V) (s t : V → ℝ) (hs : ∑ v, s v = 0) (ht : ∑ v, t v = 0)
    (hg : ∀ v, G.Reaches v g) (hk : ∀ v, G.Reaches v k) :
    G.sourceTransfer g s t = G.sourceTransfer k s t := by
  rw [G.sourceTransfer_eq_sum, G.sourceTransfer_eq_sum]
  let u := G.groundedGeneralPotential g s
  let w := G.groundedGeneralPotential k s
  have he (v : V) : u v - w v = u g - w g := by
    have h := G.potential_difference_eq_of_divergence_eq g hg u w
      (fun x => (G.groundedGeneralPotential_divergence g s hs hg x).trans
        (G.groundedGeneralPotential_divergence k s hs hk x).symm) v g
    linarith
  change (∑ v, t v * u v) = ∑ v, t v * w v
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, he]
  rw [← Finset.sum_mul, ht, zero_mul]

theorem Network.sourceTransfer_pos (G : Network V E) (g : V) (s : V → ℝ)
    (hs : ∑ v, s v = 0) (hne : s ≠ 0) (hr : ∀ v, G.Reaches v g) :
    0 < G.sourceTransfer g s s := by
  have hres : (fun i : {v : V // v ∉ ({g} : Finset V)} => s i.val) ≠ 0 := by
    intro h
    have hz (v : V) (hv : v ≠ g) : s v = 0 :=
      congrFun h ⟨v, by simpa using hv⟩
    have hg : s g = 0 := by
      rw [Finset.sum_eq_single g] at hs
      · exact hs
      · intro v _ hv
        exact hz v hv
      · simp
    apply hne
    funext v
    by_cases hv : v = g
    · simpa [hv] using hg
    · exact hz v hv
  exact G.groundedTransferForm_pos g hr hres

/-- Pair-source energies give the diagonal of the inverse form. -/
theorem Network.groundedTransfer_eq_energy (G : Network V E)
    (g a b : V) (hr : ∀ v, G.Reaches v g) :
    G.groundedTransfer ℝ g a b a b = G.energy (G.groundedTransferPotential g a b) := by
  rw [← G.sourceTransfer_pair g a b a b,
    G.sourceTransfer_eq_sum_current_mul g _ _ (sum_pairSource ℝ a b) hr,
    G.groundedGeneralPotential_pair]
  simp [Network.energy, pow_two]

theorem Network.groundedTranspedance_symm (G : Network V E)
    (g a b c d : V) :
    G.groundedTranspedance g a b c d = G.groundedTranspedance g c d a b := by
  have ht : ((G.reducedLaplacian {g} ℤ).adjugate)ᵀ =
      (G.reducedLaplacian {g} ℤ).adjugate := by
    rw [Matrix.adjugate_transpose, G.reducedLaplacian_transpose]
  unfold Network.groundedTranspedance
  conv_lhs => rw [← ht]
  exact Matrix.dotProduct_transpose_mulVec _ _ _

theorem Network.groundedTranspedance_self_left (G : Network V E) (g a c d : V) :
    G.groundedTranspedance g a a c d = 0 := by
  simp [Network.groundedTranspedance, groundedPairSource_self]

theorem Network.groundedTranspedance_self_right (G : Network V E) (g a b c : V) :
    G.groundedTranspedance g a b c c = 0 := by
  simp [Network.groundedTranspedance, groundedPairSource_self]

theorem Network.groundedTranspedance_reverse_left (G : Network V E) (g a b c d : V) :
    G.groundedTranspedance g b a c d = -G.groundedTranspedance g a b c d := by
  unfold Network.groundedTranspedance
  rw [groundedPairSource_reverse ℤ g a b, Matrix.mulVec_neg, dotProduct_neg]

theorem Network.groundedTranspedance_reverse_right (G : Network V E) (g a b c d : V) :
    G.groundedTranspedance g a b d c = -G.groundedTranspedance g a b c d := by
  unfold Network.groundedTranspedance
  rw [groundedPairSource_reverse ℤ g c d, neg_dotProduct]

theorem Network.groundedTranspedance_comp_left (G : Network V E) (g a b c u v : V) :
    G.groundedTranspedance g a b u v + G.groundedTranspedance g b c u v =
      G.groundedTranspedance g a c u v := by
  unfold Network.groundedTranspedance
  rw [← dotProduct_add, ← Matrix.mulVec_add, groundedPairSource_comp]

theorem Network.groundedTranspedance_comp_right (G : Network V E) (g a b c u v : V) :
    G.groundedTranspedance g u v a b + G.groundedTranspedance g u v b c =
      G.groundedTranspedance g u v a c := by
  unfold Network.groundedTranspedance
  rw [← add_dotProduct, groundedPairSource_comp]

theorem Network.groundedTranspedance_four_diagonal [DecidableEq E] (G : Network V E)
    (g a b c d : V) (hr : ∀ v, G.Reaches v g) :
    2 * G.groundedTranspedance g a b c d =
      G.groundedTranspedance g a d a d + G.groundedTranspedance g b c b c -
        G.groundedTranspedance g a c a c - G.groundedTranspedance g b d b d := by
  have hh : (2 : ℝ) * (G.groundedTranspedance g a b c d : ℝ) =
      (G.groundedTranspedance g a d a d : ℝ) + (G.groundedTranspedance g b c b c : ℝ) -
        (G.groundedTranspedance g a c a c : ℝ) - (G.groundedTranspedance g b d b d : ℝ) := by
    rw [G.groundedTranspedance_eq_treeCount_mul g a b c d hr,
      G.groundedTranspedance_eq_treeCount_mul g a d a d hr,
      G.groundedTranspedance_eq_treeCount_mul g b c b c hr,
      G.groundedTranspedance_eq_treeCount_mul g a c a c hr,
      G.groundedTranspedance_eq_treeCount_mul g b d b d hr]
    linear_combination ((G.spanningTrees g).card : ℝ) *
      (G.groundedTransfer_four_diagonal ℝ g a b c d)
  exact_mod_cast hh

#print axioms Network.groundedTransferForm
#print axioms Network.groundedTransferForm_apply
#print axioms Network.groundedTransferForm_pair
#print axioms Network.groundedTransferForm_symm
#print axioms dotProduct_restrict_zeroExtend
#print axioms Network.reducedLaplacian_quadratic_eq_energy
#print axioms Network.reducedLaplacian_grounded_posDef
#print axioms Network.groundedTransferForm_pos
#print axioms Network.groundedGeneralPotential
#print axioms Network.groundedGeneralPotential_pair
#print axioms Network.groundedGeneralPotential_divergence_off_ground
#print axioms Network.groundedGeneralPotential_divergence
#print axioms Network.sourceTransfer
#print axioms Network.sourceTransfer_pair
#print axioms Network.sourceTransfer_eq_sum
#print axioms Network.sourceTransfer_symm
#print axioms Network.sourceTransfer_eq_sum_current_mul
#print axioms Network.sourceTransfer_ground_independent
#print axioms Network.sourceTransfer_pos
#print axioms Network.groundedTransfer_eq_energy
#print axioms Network.groundedTranspedance_symm
#print axioms Network.groundedTranspedance_self_left
#print axioms Network.groundedTranspedance_self_right
#print axioms Network.groundedTranspedance_reverse_left
#print axioms Network.groundedTranspedance_reverse_right
#print axioms Network.groundedTranspedance_comp_left
#print axioms Network.groundedTranspedance_comp_right
#print axioms Network.groundedTranspedance_four_diagonal

end Theorie.Reseaux
