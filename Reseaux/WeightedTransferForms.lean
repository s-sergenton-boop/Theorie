import Reseaux.WeightedEffectiveResistance
import Reseaux.TransferForms
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Weighted transfer forms and grounded potentials — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- G1. Totalized matrix-defined grounded potential for an arbitrary source.
    Positive conductances, access to the ground and source balance give the full
    electrical specification (weightedGroundedGeneralPotential_laplacian). -/
noncomputable def Network.weightedGroundedGeneralPotential
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ)
    (g : V) (s : V → ℝ) : V → ℝ :=
  zeroExtend {g}
    ((G.weightedReducedLaplacian {g} c)⁻¹ *ᵥ
      (fun v => s v.val))

/-- The grounded potential vanishes at the ground vertex. -/
theorem Network.weightedGroundedGeneralPotential_ground
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ)
    (g : V) (s : V → ℝ) :
    G.weightedGroundedGeneralPotential c g s g = 0 := by
  unfold Network.weightedGroundedGeneralPotential
  exact zeroExtend_boundary _ _ (Finset.mem_singleton_self g)

/-- Interior coordinates recover the reduced inverse solution. -/
theorem Network.weightedGroundedGeneralPotential_interior
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ)
    (g : V) (s : V → ℝ)
    (v : {v : V // v ∉ ({g} : Finset V)}) :
    G.weightedGroundedGeneralPotential c g s v.val =
      ((G.weightedReducedLaplacian {g} c)⁻¹ *ᵥ
        (fun w => s w.val)) v := by
  unfold Network.weightedGroundedGeneralPotential
  exact zeroExtend_interior _ _ v

/-- G1. Every normalized solution agrees with the grounded inverse potential. -/
theorem Network.weightedGroundedGeneralPotential_unique
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ)
    (g : V) (s p : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v g)
    (hp : p g = 0)
    (hL : G.weightedLaplacian c *ᵥ p = s) :
    p = G.weightedGroundedGeneralPotential c g s := by
  classical
  have ha : ∀ a : V, ∃ b : V, b ∈ ({g} : Finset V) ∧ G.Reaches a b := by
    intro a
    exact ⟨g, Finset.mem_singleton_self g, hr a⟩
  have hi := G.weightedDirichlet_interior_eq_inv {g} c (fun _ => 0) s p hc ha
    (by intro a h; have he : a = g := Finset.mem_singleton.mp h; simpa [he] using hp)
    (by intro a _; rw [hL])
  have hz : (fun a : V => if a ∈ ({g} : Finset V) then (0 : ℝ) else 0) = 0 := by
    funext a
    simp
  rw [hz, Matrix.mulVec_zero] at hi
  simp only [Pi.zero_apply, sub_zero] at hi
  funext v
  by_cases hv : v = g
  · subst v
    rw [hp, G.weightedGroundedGeneralPotential_ground]
  · let w : {v : V // v ∉ ({g} : Finset V)} := ⟨v, by simpa using hv⟩
    exact (congrFun hi w).trans (G.weightedGroundedGeneralPotential_interior c g s w).symm

/-- G1. A balanced source is recovered by the full weighted Laplacian. -/
theorem Network.weightedGroundedGeneralPotential_laplacian
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ)
    (g : V) (s : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v g)
    (hs : ∑ v : V, s v = 0) :
    G.weightedLaplacian c *ᵥ G.weightedGroundedGeneralPotential c g s = s := by
  obtain ⟨p, hp, hL⟩ := G.exists_weightedGroundedPotential g c s hc hr hs
  rw [← G.weightedGroundedGeneralPotential_unique c g s p hc hr hp hL]
  exact hL

/-- G2. Weighted inverse bilinear form on grounded coordinates. -/
noncomputable def Network.weightedGroundedTransferForm
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ) (g : V) :
    LinearMap.BilinForm ℝ
      ({v : V // v ∉ ({g} : Finset V)} → ℝ) :=
  ((G.weightedReducedLaplacian {g} c)⁻¹).toBilin'

/-- G2. The first source is injected, the second is measured, as in IX.I.
    The formula is totalized; intrinsic electrical interpretation requires
    admissible positive conductances, a reachable ground and balanced sources. -/
noncomputable def Network.weightedSourceTransfer
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ)
    (g : V) (s t : V → ℝ) : ℝ :=
  G.weightedGroundedTransferForm c g
    (fun v => t v.val) (fun v => s v.val)

/-- G2. Matrix expression of the weighted transfer pairing. -/
theorem Network.weightedSourceTransfer_eq_dotProduct
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ)
    (g : V) (s t : V → ℝ) :
    G.weightedSourceTransfer c g s t =
      (fun v : {v : V // v ∉ ({g} : Finset V)} => t v.val) ⬝ᵥ
        (G.weightedReducedLaplacian {g} c)⁻¹ *ᵥ
          (fun v => s v.val) := by
  unfold Network.weightedSourceTransfer Network.weightedGroundedTransferForm
  rw [Matrix.toBilin'_apply']

/-- G2. The transfer pairing evaluates a source against a grounded potential. -/
theorem Network.weightedSourceTransfer_eq_sum_mul_potential
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ)
    (g : V) (s t : V → ℝ) :
    G.weightedSourceTransfer c g s t =
      ∑ v : V, t v * G.weightedGroundedGeneralPotential c g s v := by
  rw [G.weightedSourceTransfer_eq_dotProduct]
  unfold Network.weightedGroundedGeneralPotential
  rw [dotProduct_restrict_zeroExtend]

section WeightedTransferSymmetry

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- G3. Symmetry of the weighted grounded bilinear form. -/
theorem Network.weightedGroundedTransferForm_isSymm
    (G : Network V E) (c : E → ℝ) (g : V) :
    (G.weightedGroundedTransferForm c g).IsSymm := by
  unfold Network.weightedGroundedTransferForm
  rw [Matrix.isSymm_toBilin'_iff_isSymm]
  exact G.weightedReducedLaplacian_inverse_transpose {g} c

/-- G3. Reciprocity of the weighted source transfer. -/
theorem Network.weightedSourceTransfer_symm
    (G : Network V E) (c : E → ℝ) (g : V) (s t : V → ℝ) :
    G.weightedSourceTransfer c g s t = G.weightedSourceTransfer c g t s :=
  (G.weightedGroundedTransferForm_isSymm c g).eq _ _

/-- G3. Additivity in the second source. -/
theorem Network.weightedSourceTransfer_add_right
    (G : Network V E) (c : E → ℝ) (g : V) (s t u : V → ℝ) :
    G.weightedSourceTransfer c g s (t + u) =
      G.weightedSourceTransfer c g s t + G.weightedSourceTransfer c g s u := by
  simp only [G.weightedSourceTransfer_eq_sum_mul_potential, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- G3. Additivity in the first source. -/
theorem Network.weightedSourceTransfer_add_left
    (G : Network V E) (c : E → ℝ) (g : V) (s u t : V → ℝ) :
    G.weightedSourceTransfer c g (s + u) t =
      G.weightedSourceTransfer c g s t + G.weightedSourceTransfer c g u t := by
  rw [G.weightedSourceTransfer_symm c g (s + u) t, G.weightedSourceTransfer_add_right,
    G.weightedSourceTransfer_symm c g t s, G.weightedSourceTransfer_symm c g t u]

/-- G3. Homogeneity in the second source. -/
theorem Network.weightedSourceTransfer_smul_right
    (G : Network V E) (c : E → ℝ) (g : V) (r : ℝ) (s t : V → ℝ) :
    G.weightedSourceTransfer c g s (r • t) =
      r * G.weightedSourceTransfer c g s t := by
  simp only [G.weightedSourceTransfer_eq_sum_mul_potential, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- G3. Homogeneity in the first source. -/
theorem Network.weightedSourceTransfer_smul_left
    (G : Network V E) (c : E → ℝ) (g : V) (r : ℝ) (s t : V → ℝ) :
    G.weightedSourceTransfer c g (r • s) t =
      r * G.weightedSourceTransfer c g s t := by
  rw [G.weightedSourceTransfer_symm c g (r • s) t, G.weightedSourceTransfer_smul_right,
    G.weightedSourceTransfer_symm c g t s]

end WeightedTransferSymmetry

/-- G4. The weighted transfer of balanced sources is independent of the ground. -/
theorem Network.weightedSourceTransfer_ground_independent
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℝ)
    (g k : V) (s t : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hg : ∀ v : V, G.Reaches v g)
    (hk : ∀ v : V, G.Reaches v k)
    (hs : ∑ v : V, s v = 0)
    (ht : ∑ v : V, t v = 0) :
    G.weightedSourceTransfer c g s t =
      G.weightedSourceTransfer c k s t := by
  classical
  rw [G.weightedSourceTransfer_symm c g s t, G.weightedSourceTransfer_symm c k s t]
  let p := G.weightedGroundedGeneralPotential c g t
  let q := G.weightedGroundedGeneralPotential c k t
  have hL : G.weightedLaplacian c *ᵥ p = G.weightedLaplacian c *ᵥ q :=
    (G.weightedGroundedGeneralPotential_laplacian c g t hc hg ht).trans
      (G.weightedGroundedGeneralPotential_laplacian c k t hc hk ht).symm
  have hz : G.weightedLaplacian c *ᵥ (p - q) = 0 := by
    rw [Matrix.mulVec_sub, hL, sub_self]
  have he := (G.weightedLaplacian_mulVec_eq_zero_iff_reaches c (p - q) hc).mp hz
  have hd (v : V) : p v = q v + (p g - q g) := by
    have hh := he v g (hg v)
    change p v - q v = p g - q g at hh
    linarith
  rw [G.weightedSourceTransfer_eq_sum_mul_potential,
    G.weightedSourceTransfer_eq_sum_mul_potential]
  change (∑ v : V, s v * p v) = ∑ v : V, s v * q v
  calc
    (∑ v : V, s v * p v) = ∑ v : V, s v * (q v + (p g - q g)) := by
      apply Finset.sum_congr rfl
      intro v _
      exact congrArg (fun x : ℝ => s v * x) (hd v)
    _ = (∑ v : V, s v * q v) + (∑ v : V, s v) * (p g - q g) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ = ∑ v : V, s v * q v := by
      rw [hs, zero_mul, add_zero]

section WeightedTransferEnergy

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- G5. The weighted transfer equals the bilinear potential energy. -/
theorem Network.weightedSourceTransfer_eq_gradient_pairing
    (G : Network V E) (c : E → ℝ) (g : V) (s t : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v g)
    (hs : ∑ v : V, s v = 0) :
    G.weightedSourceTransfer c g s t =
      ∑ e : E, c e * G.current (G.weightedGroundedGeneralPotential c g s) e *
        G.current (G.weightedGroundedGeneralPotential c g t) e := by
  rw [G.weightedSourceTransfer_symm c g s t]
  let p := G.weightedGroundedGeneralPotential c g s
  let q := G.weightedGroundedGeneralPotential c g t
  have hp : G.weightedLaplacian c *ᵥ p = s :=
    G.weightedGroundedGeneralPotential_laplacian c g s hc hr hs
  calc
    G.weightedSourceTransfer c g t s = ∑ v : V, s v * q v :=
      G.weightedSourceTransfer_eq_sum_mul_potential c g t s
    _ = ∑ v : V, q v * (G.weightedLaplacian c *ᵥ p) v := by
      rw [hp]
      apply Finset.sum_congr rfl
      intro v _
      exact mul_comm _ _
    _ = ∑ e : E, c e * G.current q e * G.current p e :=
      G.weightedLaplacian_green c q p
    _ = ∑ e : E, c e * G.current p e * G.current q e := by
      apply Finset.sum_congr rfl
      intro e _
      ring

/-- G5. The weighted transfer equals the resistive current pairing. -/
theorem Network.weightedSourceTransfer_eq_current_pairing
    (G : Network V E) (c : E → ℝ) (g : V) (s t : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v g)
    (hs : ∑ v : V, s v = 0) :
    G.weightedSourceTransfer c g s t =
      ∑ e : E, (c e)⁻¹ *
        G.weightedCurrent c (G.weightedGroundedGeneralPotential c g s) e *
        G.weightedCurrent c (G.weightedGroundedGeneralPotential c g t) e := by
  rw [G.weightedSourceTransfer_eq_gradient_pairing c g s t hc hr hs]
  apply Finset.sum_congr rfl
  intro e _
  rw [G.weightedCurrent_ohm c _ e (hc e)]
  unfold Network.weightedCurrent Network.current
  ring

end WeightedTransferEnergy

section WeightedTransferPositivity

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- G5. The diagonal transfer equals weighted potential energy. -/
theorem Network.weightedSourceTransfer_eq_energy
    (G : Network V E) (c : E → ℝ) (g : V) (s : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v g)
    (hs : ∑ v : V, s v = 0) :
    G.weightedSourceTransfer c g s s =
      G.weightedEnergy c (G.weightedGroundedGeneralPotential c g s) := by
  rw [G.weightedSourceTransfer_eq_gradient_pairing c g s s hc hr hs]
  unfold Network.weightedEnergy Network.current
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- G5. The diagonal transfer equals weighted flow energy. -/
theorem Network.weightedSourceTransfer_eq_flowEnergy
    (G : Network V E) (c : E → ℝ) (g : V) (s : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v g)
    (hs : ∑ v : V, s v = 0) :
    G.weightedSourceTransfer c g s s =
      weightedFlowEnergy c (G.weightedCurrent c (G.weightedGroundedGeneralPotential c g s)) := by
  rw [G.weightedSourceTransfer_eq_energy c g s hc hr hs]
  exact G.weightedEnergy_eq_flowEnergy c _ (fun e => ne_of_gt (hc e))

/-- G5. Nonnegativity of the weighted transfer on balanced sources. -/
theorem Network.weightedSourceTransfer_nonneg
    (G : Network V E) (c : E → ℝ) (g : V) (s : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v g)
    (hs : ∑ v : V, s v = 0) :
    0 ≤ G.weightedSourceTransfer c g s s := by
  rw [G.weightedSourceTransfer_eq_energy c g s hc hr hs]
  exact G.weightedEnergy_nonneg c _ (fun e => (hc e).le)

/-- G5. Strict positivity for every nonzero balanced source. -/
theorem Network.weightedSourceTransfer_pos
    (G : Network V E) (c : E → ℝ) (g : V) (s : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, G.Reaches v g)
    (hs : ∑ v : V, s v = 0)
    (hne : s ≠ 0) :
    0 < G.weightedSourceTransfer c g s s := by
  have hn := G.weightedSourceTransfer_nonneg c g s hc hr hs
  apply lt_of_le_of_ne hn
  intro hz
  have he : G.weightedEnergy c (G.weightedGroundedGeneralPotential c g s) = 0 := by
    rw [← G.weightedSourceTransfer_eq_energy c g s hc hr hs]
    exact hz.symm
  have hi := (G.weightedEnergy_eq_zero_iff c _ hc).mp he
  have hL := (G.weightedLaplacian_mulVec_eq_zero_iff_current c _ hc).mpr hi
  rw [G.weightedGroundedGeneralPotential_laplacian c g s hc hr hs] at hL
  exact hne hL

end WeightedTransferPositivity

section WeightedResistanceTransfer

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- G6. Effective resistance is the diagonal transfer of an elementary injection. -/
theorem Network.weightedEffectiveResistance_eq_sourceTransfer
    (G : Network V E) (c : E → ℝ) (a b g : V)
    (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
    (hb : ∀ v : V, G.Reaches v b)
    (hg : ∀ v : V, G.Reaches v g) :
    G.weightedEffectiveResistance c a b hc hne (fun v => Or.inr (hb v)) (hb a) =
      G.weightedSourceTransfer c g (pairSource ℝ a b) (pairSource ℝ a b) := by
  classical
  let hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b := fun v => Or.inr (hb v)
  let p := G.weightedUnitCurrentPotential c a b hc hne hr (hb a)
  have hp := G.weightedUnitCurrentPotential_boundary c a b hc hne hr (hb a)
  change p a = G.weightedEffectiveResistance c a b hc hne hr (hb a) ∧ p b = 0 at hp
  have hL : G.weightedLaplacian c *ᵥ p = pairSource ℝ a b := by
    have hl := G.weightedUnitCurrentPotential_laplacian c a b hc hne hr (hb a)
    funext v
    have hv := congrFun hl v
    change (G.weightedLaplacian c *ᵥ p) v = _ at hv
    by_cases ha : v = a <;> by_cases hbv : v = b <;>
      simpa only [pairSource, ha, hbv, ite_true, ite_false] using hv
  have he := G.weightedGroundedGeneralPotential_unique c b (pairSource ℝ a b) p hc hb hp.2 hL
  have hs : ∑ v : V, pairSource ℝ a b v = 0 := sum_pairSource ℝ a b
  rw [← G.weightedSourceTransfer_ground_independent c b g _ _ hc hb hg hs hs]
  rw [G.weightedSourceTransfer_eq_sum_mul_potential, ← he]
  have hsum : (∑ v : V, pairSource ℝ a b v * p v) = p a - p b := by
    simp [pairSource, sub_mul, Finset.sum_sub_distrib]
  rw [hsum, hp.1, hp.2, sub_zero]

/-- G6. Effective resistance is the inverse reduced Laplacian quadratic form. -/
theorem Network.weightedEffectiveResistance_eq_grounded_inverse
    (G : Network V E) (c : E → ℝ) (a b g : V)
    (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
    (hb : ∀ v : V, G.Reaches v b)
    (hg : ∀ v : V, G.Reaches v g) :
    G.weightedEffectiveResistance c a b hc hne (fun v => Or.inr (hb v)) (hb a) =
      (fun v : {v : V // v ∉ ({g} : Finset V)} => pairSource ℝ a b v.val) ⬝ᵥ
        (G.weightedReducedLaplacian {g} c)⁻¹ *ᵥ
          (fun v => pairSource ℝ a b v.val) := by
  rw [G.weightedEffectiveResistance_eq_sourceTransfer c a b g hc hne hb hg]
  exact G.weightedSourceTransfer_eq_dotProduct c g _ _

end WeightedResistanceTransfer

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedGroundedGeneralPotential
#print axioms Theorie.Reseaux.Network.weightedGroundedGeneralPotential_ground
#print axioms Theorie.Reseaux.Network.weightedGroundedGeneralPotential_interior
#print axioms Theorie.Reseaux.Network.weightedGroundedGeneralPotential_unique
#print axioms Theorie.Reseaux.Network.weightedGroundedGeneralPotential_laplacian
#print axioms Theorie.Reseaux.Network.weightedGroundedTransferForm
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_eq_dotProduct
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_eq_sum_mul_potential
#print axioms Theorie.Reseaux.Network.weightedGroundedTransferForm_isSymm
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_symm
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_add_right
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_add_left
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_smul_right
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_smul_left
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_ground_independent
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_eq_gradient_pairing
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_eq_current_pairing
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_eq_energy
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_eq_flowEnergy
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_nonneg
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_pos
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_eq_sourceTransfer
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_eq_grounded_inverse
