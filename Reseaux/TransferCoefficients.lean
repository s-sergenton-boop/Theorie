import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Reseaux.GroundedIntegerSystems
import Reseaux.Rational

/-! # Transfer coefficients of a unit network

The reduced inverse is paired with differences of vertex indicators.
The ground is kept explicit for the algebra; its independence is a
theorem under connectivity. Vertex pairs may be degenerate.
-/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V]

/-- A signed source at an ordered pair of vertices. -/
def pairSource (R : Type*) [Ring R] (a b : V) (v : V) : R :=
  (if v = a then 1 else 0) - (if v = b then 1 else 0)

/-- Restrict a source pair to the coordinates other than the ground. -/
def groundedPairSource (R : Type*) [Ring R] (g a b : V) :
    {v : V // v ∉ ({g} : Finset V)} → R :=
  fun i => pairSource R a b i.val

theorem pairSource_self (R : Type*) [Ring R] (a : V) :
    pairSource R a a = 0 := by
  funext v
  simp [pairSource]

theorem pairSource_reverse (R : Type*) [Ring R] (a b : V) :
    pairSource R b a = -pairSource R a b := by
  funext v
  simp only [pairSource, Pi.neg_apply]
  abel

theorem pairSource_comp (R : Type*) [Ring R] (a b c : V) :
    pairSource R a b + pairSource R b c = pairSource R a c := by
  funext v
  simp only [pairSource, Pi.add_apply]
  abel

theorem groundedPairSource_self (R : Type*) [Ring R] (g a : V) :
    groundedPairSource R g a a = 0 := by
  funext i
  simp [groundedPairSource, pairSource]

theorem groundedPairSource_reverse (R : Type*) [Ring R] (g a b : V) :
    groundedPairSource R g b a = -groundedPairSource R g a b := by
  funext i
  simp only [groundedPairSource, pairSource, Pi.neg_apply]
  abel

theorem groundedPairSource_comp (R : Type*) [Ring R] (g a b c : V) :
    groundedPairSource R g a b + groundedPairSource R g b c =
      groundedPairSource R g a c := by
  funext i
  simp only [groundedPairSource, pairSource, Pi.add_apply]
  abel

theorem groundedPairSource_map {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (g a b : V) :
    f ∘ groundedPairSource R g a b = groundedPairSource S g a b := by
  funext i
  by_cases ha : i.val = a <;> by_cases hb : i.val = b <;>
    simp [groundedPairSource, pairSource, ha, hb]

variable [Fintype V]

theorem sum_pairSource (R : Type*) [Ring R] (a b : V) :
    ∑ v : V, pairSource R a b v = 0 := by
  simp [pairSource, Finset.sum_sub_distrib]

/-- Evaluating a grounded source on an interior vector recovers the
difference of its zero-extended potentials. -/
theorem groundedPairSource_dotProduct (R : Type*) [Ring R] (g a b : V)
    (u : {v : V // v ∉ ({g} : Finset V)} → R) :
    groundedPairSource R g a b ⬝ᵥ u =
      zeroExtend {g} u a - zeroExtend {g} u b := by
  let f : V → R := fun v => pairSource R a b v * zeroExtend {g} u v
  calc
    _ = ∑ i : {v : V // v ∉ ({g} : Finset V)}, f i.val := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      simp [groundedPairSource, f, zeroExtend_interior]
    _ = ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ ({g} : Finset V)), f v := by
      exact (Finset.sum_subtype _ (fun v => by simp) f).symm
    _ = ∑ v : V, f v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ ({g} : Finset V)
      · simp [hv, f, zeroExtend_boundary {g} u hv]
      · simp [hv]
    _ = _ := by
      simp [f, pairSource, sub_mul, Finset.sum_sub_distrib, ite_mul]

variable [Fintype E]

/-- The grounded inverse paired with an input and an output source. -/
noncomputable def Network.groundedTransfer (G : Network V E)
    (K : Type*) [Field K] (g a b c d : V) : K :=
  groundedPairSource K g c d ⬝ᵥ
    (G.reducedLaplacian {g} K)⁻¹ *ᵥ groundedPairSource K g a b

/-- The integral coefficient of Brooks–Smith–Stone–Tutte (before
identification with the tree count times the unit-current coefficient). -/
noncomputable def Network.groundedTranspedance (G : Network V E)
    (g a b c d : V) : ℤ :=
  groundedPairSource ℤ g c d ⬝ᵥ
    (G.reducedLaplacian {g} ℤ).adjugate *ᵥ groundedPairSource ℤ g a b

theorem Network.groundedTransfer_symm (G : Network V E) (K : Type*) [Field K]
    (g a b c d : V) :
    G.groundedTransfer K g a b c d = G.groundedTransfer K g c d a b := by
  have ht : ((G.reducedLaplacian {g} K)⁻¹)ᵀ =
      (G.reducedLaplacian {g} K)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, G.reducedLaplacian_transpose]
  unfold Network.groundedTransfer
  conv_lhs => rw [← ht]
  exact Matrix.dotProduct_transpose_mulVec _ _ _

theorem Network.groundedTransfer_self_left (G : Network V E) (K : Type*)
    [Field K] (g a c d : V) : G.groundedTransfer K g a a c d = 0 := by
  simp [Network.groundedTransfer, groundedPairSource_self]

theorem Network.groundedTransfer_self_right (G : Network V E) (K : Type*)
    [Field K] (g a b c : V) : G.groundedTransfer K g a b c c = 0 := by
  simp [Network.groundedTransfer, groundedPairSource_self]

theorem Network.groundedTransfer_reverse_left (G : Network V E) (K : Type*)
    [Field K] (g a b c d : V) :
    G.groundedTransfer K g b a c d = -G.groundedTransfer K g a b c d := by
  unfold Network.groundedTransfer
  rw [groundedPairSource_reverse K g a b, Matrix.mulVec_neg, dotProduct_neg]

theorem Network.groundedTransfer_reverse_right (G : Network V E) (K : Type*)
    [Field K] (g a b c d : V) :
    G.groundedTransfer K g a b d c = -G.groundedTransfer K g a b c d := by
  unfold Network.groundedTransfer
  rw [groundedPairSource_reverse K g c d, neg_dotProduct]

theorem Network.groundedTransfer_comp_left (G : Network V E) (K : Type*)
    [Field K] (g a b c u v : V) :
    G.groundedTransfer K g a b u v + G.groundedTransfer K g b c u v =
      G.groundedTransfer K g a c u v := by
  unfold Network.groundedTransfer
  rw [← dotProduct_add, ← Matrix.mulVec_add, groundedPairSource_comp]

theorem Network.groundedTransfer_comp_right (G : Network V E) (K : Type*)
    [Field K] (g a b c u v : V) :
    G.groundedTransfer K g u v a b + G.groundedTransfer K g u v b c =
      G.groundedTransfer K g u v a c := by
  unfold Network.groundedTransfer
  rw [← add_dotProduct, groundedPairSource_comp]

/-- The four-diagonal identity follows from reciprocity and the two
composition identities; no connectedness is needed for this algebra. -/
theorem Network.groundedTransfer_four_diagonal (G : Network V E) (K : Type*)
    [Field K] (g a b c d : V) :
    2 * G.groundedTransfer K g a b c d =
      G.groundedTransfer K g a d a d + G.groundedTransfer K g b c b c -
        G.groundedTransfer K g a c a c - G.groundedTransfer K g b d b d := by
  have h (x y : V) :
      G.groundedTransfer K g x y x y =
        G.groundedTransfer K g x g x g + G.groundedTransfer K g y g y g -
          2 * G.groundedTransfer K g x g y g := by
    have h₁ := G.groundedTransfer_comp_left K g x g y x y
    rw [G.groundedTransfer_reverse_left K g y g x y] at h₁
    have h₂ := G.groundedTransfer_comp_right K g x g y x g
    rw [G.groundedTransfer_reverse_right K g x g y g] at h₂
    have h₃ := G.groundedTransfer_comp_right K g x g y y g
    rw [G.groundedTransfer_reverse_right K g y g y g] at h₃
    have hs := G.groundedTransfer_symm K g x g y g
    linear_combination -h₁ - h₂ + h₃ + hs
  have h₁ := G.groundedTransfer_comp_left K g a g b c d
  rw [G.groundedTransfer_reverse_left K g b g c d] at h₁
  have h₂ := G.groundedTransfer_comp_right K g c g d a g
  rw [G.groundedTransfer_reverse_right K g a g d g] at h₂
  have h₃ := G.groundedTransfer_comp_right K g c g d b g
  rw [G.groundedTransfer_reverse_right K g b g d g] at h₃
  rw [h a d, h b c, h a c, h b d]
  linear_combination -2 * h₁ - 2 * h₂ + 2 * h₃

/-- Cramer's rule identifies the integral coefficient after change of
coefficients. The determinant must be a unit in the chosen field. -/
theorem Network.groundedTranspedance_cast (G : Network V E)
    (K : Type*) [Field K] (g a b c d : V)
    (h : IsUnit (G.reducedLaplacian {g} K).det) :
    (G.groundedTranspedance g a b c d : K) =
      (G.reducedLaplacian {g} K).det * G.groundedTransfer K g a b c d := by
  let f := Int.castRingHom K
  let L := G.reducedLaplacian {g} K
  let z := groundedPairSource K g a b
  let w := groundedPairSource K g c d
  change f (groundedPairSource ℤ g c d ⬝ᵥ
    (G.reducedLaplacian {g} ℤ).adjugate *ᵥ groundedPairSource ℤ g a b) =
    L.det * (w ⬝ᵥ L⁻¹ *ᵥ z)
  rw [f.map_dotProduct, groundedPairSource_map]
  have hm : f ∘ ((G.reducedLaplacian {g} ℤ).adjugate *ᵥ
      groundedPairSource ℤ g a b) = L.adjugate *ᵥ z := by
    funext i
    change f (((G.reducedLaplacian {g} ℤ).adjugate *ᵥ
      groundedPairSource ℤ g a b) i) = _
    rw [f.map_mulVec]
    have hadj : (G.reducedLaplacian {g} ℤ).adjugate.map f = L.adjugate := by
      change f.mapMatrix (G.reducedLaplacian {g} ℤ).adjugate = _
      rw [f.map_adjugate]
      change ((G.reducedLaplacian {g} ℤ).map f).adjugate = _
      rw [G.reducedLaplacian_map]
    rw [hadj, groundedPairSource_map]
  rw [hm]
  change w ⬝ᵥ L.adjugate *ᵥ z = L.det * (w ⬝ᵥ L⁻¹ *ᵥ z)
  have he := L.det_smul_inv_mulVec_eq_cramer z h
  rw [Matrix.cramer_eq_adjugate_mulVec] at he
  rw [← he, dotProduct_smul, smul_eq_mul]

/-- The real potential of a signed pair source, with an explicit ground. -/
noncomputable def Network.groundedTransferPotential (G : Network V E)
    (g a b : V) : V → ℝ :=
  zeroExtend {g} ((G.reducedLaplacian {g} ℝ)⁻¹ *ᵥ groundedPairSource ℝ g a b)

theorem Network.groundedTransferPotential_ground (G : Network V E) (g a b : V) :
    G.groundedTransferPotential g a b g = 0 := by
  exact zeroExtend_boundary _ _ (by simp)

theorem Network.groundedTransfer_eq_difference (G : Network V E) (g a b c d : V) :
    G.groundedTransfer ℝ g a b c d =
      G.groundedTransferPotential g a b c - G.groundedTransferPotential g a b d :=
  groundedPairSource_dotProduct _ _ _ _ _

/-- Kirchhoff's equation at every non-grounded vertex follows by
multiplying the inverse by the reduced Laplacian. -/
theorem Network.groundedTransferPotential_divergence_off_ground (G : Network V E)
    (g a b v : V) (hr : ∀ x, G.Reaches x g) (hv : v ≠ g) :
    G.divergence (G.groundedTransferPotential g a b) v = pairSource ℝ a b v := by
  let L := G.reducedLaplacian {g} ℝ
  let z := L⁻¹ *ᵥ groundedPairSource ℝ g a b
  have hu : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp
    (G.reducedLaplacian_isUnit {g} (fun x => ⟨g, by simp, hr x⟩))
  have hz : L *ᵥ z = groundedPairSource ℝ g a b := by
    change L *ᵥ L⁻¹ *ᵥ groundedPairSource ℝ g a b = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hu, Matrix.one_mulVec]
  let i : {x : V // x ∉ ({g} : Finset V)} := ⟨v, by simpa using hv⟩
  have he := congrFun hz i
  change (G.reducedLaplacian {g} ℝ *ᵥ z) i = groundedPairSource ℝ g a b i at he
  rw [G.reducedLaplacian_mulVec, G.laplacian_mulVec_divergence] at he
  exact he

/-- Conservation supplies the missing grounded equation for any source
pair, including coincident poles. -/
theorem Network.divergence_eq_pairSource_of_off_ground (G : Network V E)
    (g a b : V) (u : V → ℝ)
    (h : ∀ v, v ≠ g → G.divergence u v = pairSource ℝ a b v) :
    ∀ v, G.divergence u v = pairSource ℝ a b v := by
  have hs : ∑ v : V, (G.divergence u v - pairSource ℝ a b v) = 0 := by
    rw [Finset.sum_sub_distrib, G.sum_divergence_eq_zero, sum_pairSource, sub_self]
  have hg : G.divergence u g = pairSource ℝ a b g := by
    rw [Finset.sum_eq_single g] at hs
    · exact sub_eq_zero.mp hs
    · intro v _ hv
      rw [h v hv, sub_self]
    · simp
  intro v
  by_cases hv : v = g
  · subst v
    exact hg
  · exact h v hv

theorem Network.groundedTransferPotential_divergence (G : Network V E)
    (g a b : V) (hr : ∀ x, G.Reaches x g) (v : V) :
    G.divergence (G.groundedTransferPotential g a b) v = pairSource ℝ a b v :=
  G.divergence_eq_pairSource_of_off_ground g a b _ (fun x hx =>
    G.groundedTransferPotential_divergence_off_ground g a b x hr hx) v

omit [DecidableEq V] in
/-- Two potentials with the same divergence differ by a constant on a
connected network. State this directly in terms of all voltage differences. -/
theorem Network.potential_difference_eq_of_divergence_eq (G : Network V E)
    (g : V) (hr : ∀ v, G.Reaches v g) (u w : V → ℝ)
    (h : ∀ v, G.divergence u v = G.divergence w v) (c d : V) :
    u c - u d = w c - w d := by
  let z : V → ℝ := fun v => u v - w v
  have hz : ∀ v, G.divergence z v = 0 := by
    intro v
    change G.divergence (fun x => u x - w x) v = 0
    rw [G.divergence_sub, h v, sub_self]
  have he : G.energy z = 0 := by
    rw [G.energy_eq_sum_mul_divergence]
    simp [hz]
  have hc := (G.energy_eq_zero_iff z).mp he
  have h₁ := G.potential_eq_of_reaches z hc (hr c)
  have h₂ := G.potential_eq_of_reaches z hc (hr d)
  change u c - w c = u g - w g at h₁
  change u d - w d = u g - w g at h₂
  linarith

theorem Network.groundedTransfer_ground_independent (G : Network V E)
    (g k a b c d : V) (hg : ∀ v, G.Reaches v g) (hk : ∀ v, G.Reaches v k) :
    G.groundedTransfer ℝ g a b c d = G.groundedTransfer ℝ k a b c d := by
  rw [G.groundedTransfer_eq_difference, G.groundedTransfer_eq_difference]
  exact G.potential_difference_eq_of_divergence_eq g hg _ _
    (fun v => (G.groundedTransferPotential_divergence g a b hg v).trans
      (G.groundedTransferPotential_divergence k a b hk v).symm) c d

/-- The previously constructed unit-current potential solves the same
source equation. -/
theorem Network.unitCurrentPotential_divergence_pairSource (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) (v : V) :
    G.divergence (G.unitCurrentPotential a b hne hr) v = pairSource ℝ a b v := by
  apply G.divergence_eq_pairSource_of_off_ground b a b
  intro x hx
  have hu := G.unitCurrentPotential_spec a b hne hr
  by_cases ha : x = a
  · subst x
    simp [pairSource, hne, hu.2.1]
  · simp [pairSource, ha, hx, hu.2.2 x ha hx]

theorem Network.groundedTransfer_eq_unitCurrent_difference (G : Network V E)
    (g a b c d : V) (hne : a ≠ b) (hg : ∀ v, G.Reaches v g)
    (hb : ∀ v, G.Reaches v b) :
    G.groundedTransfer ℝ g a b c d =
      G.unitCurrentPotential a b hne hb c - G.unitCurrentPotential a b hne hb d := by
  rw [G.groundedTransfer_eq_difference]
  exact G.potential_difference_eq_of_divergence_eq g hg _ _
    (fun v => (G.groundedTransferPotential_divergence g a b hg v).trans
      (G.unitCurrentPotential_divergence_pairSource a b hne hb v).symm) c d

theorem Network.groundedTransfer_diagonal (G : Network V E)
    (g a b : V) (hne : a ≠ b) (hg : ∀ v, G.Reaches v g) (hb : ∀ v, G.Reaches v b) :
    G.groundedTransfer ℝ g a b a b =
      G.effectiveResistance a b hne (fun v => Or.inr (hb v)) (hb a) := by
  rw [G.groundedTransfer_eq_unitCurrent_difference g a b a b hne hg hb,
    (G.unitCurrentPotential_spec a b hne hb).1, sub_zero, G.unitCurrentPotential_top]

theorem Network.groundedTransfer_edge (G : Network V E)
    (g a b : V) (e : E) (hne : a ≠ b) (hg : ∀ v, G.Reaches v g)
    (hb : ∀ v, G.Reaches v b) :
    G.groundedTransfer ℝ g a b (G.tail e) (G.head e) =
      G.current (G.unitCurrentPotential a b hne hb) e := by
  exact G.groundedTransfer_eq_unitCurrent_difference g a b _ _ hne hg hb

/-- Real specialization of the integer coefficient, with the actual
spanning-tree number rather than an unspecified determinant multiplier. -/
theorem Network.groundedTranspedance_eq_treeCount_mul [DecidableEq E] (G : Network V E)
    (g a b c d : V) (hr : ∀ v, G.Reaches v g) :
    (G.groundedTranspedance g a b c d : ℝ) =
      ((G.spanningTrees g).card : ℝ) * G.groundedTransfer ℝ g a b c d := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp
    (G.reducedLaplacian_isUnit {g} (fun x => ⟨g, by simp, hr x⟩))
  rw [G.groundedTranspedance_cast ℝ g a b c d hd, ← G.cast_reducedLaplacian_det,
    G.reducedLaplacian_singleton_det_eq_card_spanningTrees, Int.cast_natCast]

/-- Compatibility between rational and real transfer, not a second
independently chosen potential. -/
theorem Network.groundedTransfer_rat_cast (G : Network V E)
    (g a b c d : V) (hr : ∀ v, G.Reaches v g) :
    (G.groundedTransfer ℚ g a b c d : ℝ) = G.groundedTransfer ℝ g a b c d := by
  have hQ := (Matrix.isUnit_iff_isUnit_det _).mp
    (G.reducedLaplacian_rat_isUnit {g} (fun x => ⟨g, by simp, hr x⟩))
  have hR := (Matrix.isUnit_iff_isUnit_det _).mp
    (G.reducedLaplacian_isUnit {g} (fun x => ⟨g, by simp, hr x⟩))
  have hq := G.groundedTranspedance_cast ℚ g a b c d hQ
  have hh := G.groundedTranspedance_cast ℝ g a b c d hR
  have hc := (Rat.castHom ℝ).map_det (G.reducedLaplacian {g} ℚ)
  change ((G.reducedLaplacian {g} ℚ).det : ℝ) =
    ((G.reducedLaplacian {g} ℚ).map (Rat.castHom ℝ)).det at hc
  rw [G.reducedLaplacian_map] at hc
  have he := congrArg (fun x : ℚ => (x : ℝ)) hq
  simp only [Rat.cast_mul, Rat.cast_intCast] at he
  rw [hc] at he
  exact mul_left_cancel₀ hR.ne_zero (he.symm.trans hh)

theorem Network.groundedTransfer_rat_ground_independent (G : Network V E)
    (g k a b c d : V) (hg : ∀ v, G.Reaches v g) (hk : ∀ v, G.Reaches v k) :
    G.groundedTransfer ℚ g a b c d = G.groundedTransfer ℚ k a b c d := by
  have h := G.groundedTransfer_ground_independent g k a b c d hg hk
  rw [← G.groundedTransfer_rat_cast g a b c d hg,
    ← G.groundedTransfer_rat_cast k a b c d hk] at h
  exact_mod_cast h

theorem Network.groundedTranspedance_ground_independent [DecidableEq E]
    (G : Network V E) (g k a b c d : V) (hg : ∀ v, G.Reaches v g)
    (hk : ∀ v, G.Reaches v k) :
    G.groundedTranspedance g a b c d = G.groundedTranspedance k a b c d := by
  have he := G.groundedTranspedance_eq_treeCount_mul g a b c d hg
  rw [G.spanningTrees_eq g k,
    G.groundedTransfer_ground_independent g k a b c d hg hk,
    ← G.groundedTranspedance_eq_treeCount_mul k a b c d hk] at he
  exact_mod_cast he

theorem Network.groundedTranspedance_diagonal [DecidableEq E] (G : Network V E)
    (g a b : V) (hne : a ≠ b) (hg : ∀ v, G.Reaches v g) (hb : ∀ v, G.Reaches v b) :
    G.groundedTranspedance g a b a b = (G.rootedSpanningForests {a,b}).card := by
  have he := G.groundedTranspedance_eq_treeCount_mul g a b a b hg
  rw [G.groundedTransfer_diagonal g a b hne hg hb, G.spanningTrees_eq g b,
    G.effectiveResistance_eq_forest_tree_ratio] at he
  have hp : (0 : ℝ) < (G.spanningTrees b).card := by
    exact_mod_cast G.treeCount_pos_of_access b hb
  have hh : (G.groundedTranspedance g a b a b : ℝ) =
      (G.rootedSpanningForests {a,b}).card := by
    calc
      _ = _ := he
      _ = _ := by field_simp [hp.ne']
  exact_mod_cast hh


theorem Network.groundedTranspedance_rat_eq_treeCount_mul [DecidableEq E] (G : Network V E)
    (g a b c d : V) (hr : ∀ v, G.Reaches v g) :
    (G.groundedTranspedance g a b c d : ℚ) =
      ((G.spanningTrees g).card : ℚ) * G.groundedTransfer ℚ g a b c d := by
  have h := G.groundedTranspedance_eq_treeCount_mul g a b c d hr
  rw [← G.groundedTransfer_rat_cast g a b c d hr] at h
  exact_mod_cast h

theorem Network.groundedTransfer_eq_transpedance_div_treeCount [DecidableEq E] (G : Network V E)
    (g a b c d : V) (hr : ∀ v, G.Reaches v g) :
    G.groundedTransfer ℚ g a b c d =
      (G.groundedTranspedance g a b c d : ℚ) / ((G.spanningTrees g).card : ℚ) := by
  have hn : ((G.spanningTrees g).card : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (G.treeCount_pos_of_access g hr))
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact (G.groundedTranspedance_rat_eq_treeCount_mul g a b c d hr).symm


#print axioms pairSource
#print axioms groundedPairSource
#print axioms pairSource_self
#print axioms pairSource_reverse
#print axioms pairSource_comp
#print axioms groundedPairSource_self
#print axioms groundedPairSource_reverse
#print axioms groundedPairSource_comp
#print axioms groundedPairSource_map
#print axioms sum_pairSource
#print axioms groundedPairSource_dotProduct
#print axioms Network.groundedTransfer
#print axioms Network.groundedTranspedance
#print axioms Network.groundedTransfer_symm
#print axioms Network.groundedTransfer_self_left
#print axioms Network.groundedTransfer_self_right
#print axioms Network.groundedTransfer_reverse_left
#print axioms Network.groundedTransfer_reverse_right
#print axioms Network.groundedTransfer_comp_left
#print axioms Network.groundedTransfer_comp_right
#print axioms Network.groundedTransfer_four_diagonal
#print axioms Network.groundedTranspedance_cast
#print axioms Network.groundedTransferPotential
#print axioms Network.groundedTransferPotential_ground
#print axioms Network.groundedTransfer_eq_difference
#print axioms Network.groundedTransferPotential_divergence_off_ground
#print axioms Network.divergence_eq_pairSource_of_off_ground
#print axioms Network.groundedTransferPotential_divergence
#print axioms Network.potential_difference_eq_of_divergence_eq
#print axioms Network.groundedTransfer_ground_independent
#print axioms Network.unitCurrentPotential_divergence_pairSource
#print axioms Network.groundedTransfer_eq_unitCurrent_difference
#print axioms Network.groundedTransfer_diagonal
#print axioms Network.groundedTransfer_edge
#print axioms Network.groundedTranspedance_eq_treeCount_mul
#print axioms Network.groundedTransfer_rat_cast
#print axioms Network.groundedTranspedance_rat_eq_treeCount_mul
#print axioms Network.groundedTransfer_eq_transpedance_div_treeCount
#print axioms Network.groundedTransfer_rat_ground_independent
#print axioms Network.groundedTranspedance_ground_independent
#print axioms Network.groundedTranspedance_diagonal

end Theorie.Reseaux
