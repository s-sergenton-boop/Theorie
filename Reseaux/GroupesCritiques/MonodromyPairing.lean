import Reseaux.GroupesCritiques.Jacobian
import Reseaux.TransferForms
import Reseaux.WeightedCurrent
import Fondations.RationalModInteger

/-! # IX.K.4 — Monodromy pairing -/

noncomputable section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]

/-- A positive integral multiple of every degree-zero divisor is principal. -/
theorem exists_positive_principal_multiple [DecidableEq V]
    (G : Network V E) (b : V) (hr : ∀ v, G.Reaches v b)
    (D : degreeZero (V := V)) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : Divisor V,
      G.laplacian ℤ *ᵥ f = m • D.val := by
  let := jacobian_finite G b hr
  let m := addOrderOf (jacobianClass G D)
  have hm : 0 < m := by
    dsimp [m]
    exact addOrderOf_pos (jacobianClass G D)
  have hz : jacobianClass G (m • D) = 0 := by
    rw [map_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨f, hf⟩ := (jacobianClass_zero_iff G (m • D)).mp hz
  exact ⟨m, hm, f, hf⟩

/-- The rational expression in Shokrieh's formula. -/
def monodromyFraction (D : degreeZero (V := V)) (m : ℕ)
    (f : Divisor V) : ℚ :=
  ((dotProduct D.val f : ℤ) : ℚ) / (m : ℚ)

/-- The corresponding value modulo the integers. -/
def monodromyFractionMod (D : degreeZero (V := V)) (m : ℕ)
    (f : Divisor V) : RationalModInteger :=
  (monodromyFraction D m f : RationalModInteger)

private theorem monodromy_cross_identity (G : Network V E)
    (D F : degreeZero (V := V)) (m n : ℕ) (f h : Divisor V)
    (hf : G.laplacian ℤ *ᵥ f = m • D.val)
    (hh : G.laplacian ℤ *ᵥ h = n • F.val) :
    (m : ℤ) * dotProduct D.val h = (n : ℤ) * dotProduct F.val f := by
  have he := G.laplacian_dot_symm h f
  rw [hf, hh, dotProduct_smul, dotProduct_smul,
    dotProduct_comm h D.val, dotProduct_comm f F.val] at he
  simpa [nsmul_eq_mul] using he

private theorem monodromyFraction_reciprocity (G : Network V E)
    (D F : degreeZero (V := V)) (m n : ℕ) (f h : Divisor V)
    (hm : 0 < m) (hn : 0 < n)
    (hf : G.laplacian ℤ *ᵥ f = m • D.val)
    (hh : G.laplacian ℤ *ᵥ h = n • F.val) :
    monodromyFraction D n h = monodromyFraction F m f := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold monodromyFraction
  apply (div_eq_div_iff hnQ hmQ).mpr
  have he := monodromy_cross_identity G D F m n f h hf hh
  have heQ := congrArg (fun x : ℤ => (x : ℚ)) he
  push_cast at heQ
  simpa only [mul_comm] using heQ

/-- Independence of the positive multiple and of the integral potential. -/
theorem monodromyFraction_independent [DecidableEq V]
    (G : Network V E) (b : V) (hr : ∀ v, G.Reaches v b)
    (D F : degreeZero (V := V)) (m n : ℕ) (f h : Divisor V)
    (hm : 0 < m) (hn : 0 < n)
    (hf : G.laplacian ℤ *ᵥ f = m • F.val)
    (hh : G.laplacian ℤ *ᵥ h = n • F.val) :
    monodromyFraction D m f = monodromyFraction D n h := by
  obtain ⟨k, hk, u, hu⟩ := exists_positive_principal_multiple G b hr D
  calc
    monodromyFraction D m f = monodromyFraction F k u :=
      monodromyFraction_reciprocity G D F k m u f hk hm hu hf
    _ = monodromyFraction D n h :=
      (monodromyFraction_reciprocity G D F k n u h hk hn hu hh).symm

private theorem monodromyFraction_add_principal_left (G : Network V E)
    (D F : degreeZero (V := V)) (m : ℕ) (f u : Divisor V)
    (hm : 0 < m) (hf : G.laplacian ℤ *ᵥ f = m • F.val) :
    monodromyFraction (D + principalMap G u) m f =
      monodromyFraction D m f + (dotProduct F.val u : ℤ) := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have he : dotProduct (G.laplacian ℤ *ᵥ u) f =
      (m : ℤ) * dotProduct F.val u := by
    rw [dotProduct_comm, Network.laplacian_dot_symm, hf, dotProduct_smul,
      dotProduct_comm u F.val]
    simp
  unfold monodromyFraction
  change ((dotProduct (D.val + G.laplacian ℤ *ᵥ u) f : ℤ) : ℚ) / (m : ℚ) = _
  rw [add_dotProduct, he]
  push_cast
  field_simp

private theorem monodromyFractionMod_add_principal_left (G : Network V E)
    (D F : degreeZero (V := V)) (m : ℕ) (f u : Divisor V)
    (hm : 0 < m) (hf : G.laplacian ℤ *ᵥ f = m • F.val) :
    monodromyFractionMod (D + principalMap G u) m f =
      monodromyFractionMod D m f := by
  unfold monodromyFractionMod
  rw [monodromyFraction_add_principal_left G D F m f u hm hf,
    AddCircle.coe_add, rationalModInteger_intCast, add_zero]

section Connected

variable [DecidableEq V]

def monodromyDivisor (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V)) :
    RationalModInteger :=
  let h := exists_positive_principal_multiple G b hr F
  monodromyFractionMod D (Classical.choose h)
    (Classical.choose (Classical.choose_spec h).2)

theorem monodromyDivisor_formula (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V))
    (m : ℕ) (f : Divisor V) (hm : 0 < m)
    (hf : G.laplacian ℤ *ᵥ f = m • F.val) :
    monodromyDivisor G b hr D F = monodromyFractionMod D m f := by
  unfold monodromyDivisor monodromyFractionMod
  apply congrArg (fun q : ℚ => (q : RationalModInteger))
  exact monodromyFraction_independent G b hr D F _ m _ f
    (Classical.choose_spec (exists_positive_principal_multiple G b hr F)).1 hm
    (Classical.choose_spec (Classical.choose_spec
      (exists_positive_principal_multiple G b hr F)).2) hf

theorem monodromyDivisor_symm (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V)) :
    monodromyDivisor G b hr D F = monodromyDivisor G b hr F D := by
  obtain ⟨m, hm, f, hf⟩ := exists_positive_principal_multiple G b hr D
  obtain ⟨n, hn, h, hh⟩ := exists_positive_principal_multiple G b hr F
  rw [monodromyDivisor_formula G b hr D F n h hn hh,
    monodromyDivisor_formula G b hr F D m f hm hf]
  unfold monodromyFractionMod
  rw [monodromyFraction_reciprocity G D F m n f h hm hn hf hh]

theorem monodromyDivisor_add_principal_left (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V)) (u : Divisor V) :
    monodromyDivisor G b hr (D + principalMap G u) F =
      monodromyDivisor G b hr D F := by
  obtain ⟨m, hm, f, hf⟩ := exists_positive_principal_multiple G b hr F
  rw [monodromyDivisor_formula G b hr _ F m f hm hf,
    monodromyDivisor_formula G b hr D F m f hm hf]
  exact monodromyFractionMod_add_principal_left G D F m f u hm hf

theorem monodromyDivisor_add_principal_right (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V)) (u : Divisor V) :
    monodromyDivisor G b hr D (F + principalMap G u) =
      monodromyDivisor G b hr D F := by
  rw [monodromyDivisor_symm G b hr D (F + principalMap G u),
    monodromyDivisor_add_principal_left,
    monodromyDivisor_symm G b hr F D]

theorem monodromyDivisor_changeGround (G : Network V E) (a b : V)
    (ha : ∀ v, G.Reaches v a) (hb : ∀ v, G.Reaches v b)
    (D F : degreeZero (V := V)) :
    monodromyDivisor G a ha D F = monodromyDivisor G b hb D F := by
  obtain ⟨m, hm, f, hf⟩ := exists_positive_principal_multiple G a ha F
  rw [monodromyDivisor_formula G a ha D F m f hm hf,
    monodromyDivisor_formula G b hb D F m f hm hf]

theorem monodromyDivisor_add_left (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F H : degreeZero (V := V)) :
    monodromyDivisor G b hr (D + F) H =
      monodromyDivisor G b hr D H + monodromyDivisor G b hr F H := by
  obtain ⟨m, hm, f, hf⟩ := exists_positive_principal_multiple G b hr H
  rw [monodromyDivisor_formula G b hr (D + F) H m f hm hf,
    monodromyDivisor_formula G b hr D H m f hm hf,
    monodromyDivisor_formula G b hr F H m f hm hf]
  unfold monodromyFractionMod monodromyFraction
  rw [← AddCircle.coe_add]
  congr 1
  change ((dotProduct (D.val + F.val) f : ℤ) : ℚ) / (m : ℚ) = _
  rw [add_dotProduct, Int.cast_add, add_div]

theorem monodromyDivisor_add_right (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F H : degreeZero (V := V)) :
    monodromyDivisor G b hr D (F + H) =
      monodromyDivisor G b hr D F + monodromyDivisor G b hr D H := by
  rw [monodromyDivisor_symm G b hr D (F + H),
    monodromyDivisor_add_left,
    monodromyDivisor_symm G b hr F D,
    monodromyDivisor_symm G b hr H D]

def monodromyDivisorLinearRight (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D : degreeZero (V := V)) :
    degreeZero (V := V) →ₗ[ℤ] RationalModInteger :=
  ({ toFun := monodromyDivisor G b hr D
     map_zero' := by
       have h := monodromyDivisor_add_right G b hr D 0 0
       rw [add_zero] at h
       exact (add_left_cancel (show monodromyDivisor G b hr D 0 + 0 = _ by simpa only [add_zero] using h)).symm
     map_add' := monodromyDivisor_add_right G b hr D } :
      degreeZero (V := V) →+ RationalModInteger).toIntLinearMap

def monodromyDivisorLinear (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    degreeZero (V := V) →ₗ[ℤ] degreeZero (V := V) →ₗ[ℤ] RationalModInteger :=
  ({ toFun := monodromyDivisorLinearRight G b hr
     map_zero' := by
       ext H
       change monodromyDivisor G b hr 0 H = 0
       have h := monodromyDivisor_add_left G b hr 0 0 H
       rw [add_zero] at h
       exact (add_left_cancel (show monodromyDivisor G b hr 0 H + 0 = _ by simpa only [add_zero] using h)).symm
     map_add' := by
       intro D F
       ext H
       exact monodromyDivisor_add_left G b hr D F H } :
      degreeZero (V := V) →+ (degreeZero (V := V) →ₗ[ℤ] RationalModInteger)).toIntLinearMap

private theorem monodromyDivisor_zero_principal_right (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V))
    (hF : F ∈ principalDivisors G) :
    monodromyDivisor G b hr D F = 0 := by
  obtain ⟨u, rfl⟩ := hF
  have h := monodromyDivisor_add_principal_right G b hr D 0 u
  rw [zero_add] at h
  change monodromyDivisorLinearRight G b hr D (principalMap G u) =
    monodromyDivisorLinearRight G b hr D 0 at h
  rw [map_zero] at h
  exact h

def monodromyQuotientRight (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    degreeZero (V := V) →ₗ[ℤ] Jacobian G →ₗ[ℤ] RationalModInteger where
  toFun D := (principalDivisors G).liftQ (monodromyDivisorLinear G b hr D) (by
    intro F hF
    exact monodromyDivisor_zero_principal_right G b hr D F hF)
  map_add' D F := by
    apply (principalDivisors G).quot_hom_ext
    intro H
    exact monodromyDivisor_add_left G b hr D F H
  map_smul' n D := by
    apply (principalDivisors G).quot_hom_ext
    intro F
    exact congrArg (fun l : degreeZero (V := V) →ₗ[ℤ] RationalModInteger => l F)
      ((monodromyDivisorLinear G b hr).map_smul n D)

/-- The monodromy pairing on the intrinsic graph Jacobian. -/
def monodromyPair (G : Network V E) (b : V) (hr : ∀ v, G.Reaches v b) :
    Jacobian G →ₗ[ℤ] Jacobian G →ₗ[ℤ] RationalModInteger :=
  (principalDivisors G).liftQ (monodromyQuotientRight G b hr) (by
    intro D hD
    change monodromyQuotientRight G b hr D = 0
    apply (principalDivisors G).quot_hom_ext
    intro F
    change monodromyDivisor G b hr D F = 0
    rw [monodromyDivisor_symm G b hr D F]
    exact monodromyDivisor_zero_principal_right G b hr F D hD)

theorem monodromyPair_class (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V)) :
    monodromyPair G b hr (jacobianClass G D) (jacobianClass G F) =
      monodromyDivisor G b hr D F := rfl

/-- Shokrieh formula on the intrinsic Jacobian. -/
theorem monodromyPair_formula (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V))
    (m : ℕ) (f : Divisor V) (hm : 0 < m)
    (hf : G.laplacian ℤ *ᵥ f = m • F.val) :
    monodromyPair G b hr (jacobianClass G D) (jacobianClass G F) =
      monodromyFractionMod D m f := by
  rw [monodromyPair_class, monodromyDivisor_formula G b hr D F m f hm hf]

theorem monodromyPair_symm (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (x y : Jacobian G) :
    monodromyPair G b hr x y = monodromyPair G b hr y x := by
  obtain ⟨D, rfl⟩ := (principalDivisors G).mkQ_surjective x
  obtain ⟨F, rfl⟩ := (principalDivisors G).mkQ_surjective y
  exact monodromyDivisor_symm G b hr D F

theorem monodromyPair_changeGround (G : Network V E) (a b : V)
    (ha : ∀ v, G.Reaches v a) (hb : ∀ v, G.Reaches v b) :
    monodromyPair G a ha = monodromyPair G b hb := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨D, rfl⟩ := (principalDivisors G).mkQ_surjective x
  obtain ⟨F, rfl⟩ := (principalDivisors G).mkQ_surjective y
  exact monodromyDivisor_changeGround G a b ha hb D F

def rationalDivisorRestriction (b : V) (D : degreeZero (V := V)) :
    {v : V // v ∉ ({b} : Finset V)} → ℚ :=
  fun v => (D.val v.val : ℚ)

private theorem normalizedPotential_equation (G : Network V E) (b : V)
    (F : degreeZero (V := V)) (m : ℕ) (f : Divisor V)
    (hf : G.laplacian ℤ *ᵥ f = m • F.val) :
    G.reducedLaplacian {b} ℤ *ᵥ normalizedPotential (R := ℤ) b f =
      m • divisorRestriction b F := by
  funext v
  rw [G.reducedLaplacian_mulVec, zeroExtend_normalizedPotential,
    Matrix.mulVec_sub, G.laplacian_mulVec_const, sub_zero, hf]
  rfl

private theorem normalizedPotential_rat_equation (G : Network V E) (b : V)
    (F : degreeZero (V := V)) (m : ℕ) (f : Divisor V)
    (hf : G.laplacian ℤ *ᵥ f = m • F.val) :
    G.reducedLaplacian {b} ℚ *ᵥ (fun v => (normalizedPotential (R := ℤ) b f v : ℚ)) =
      (m : ℚ) • rationalDivisorRestriction b F := by
  funext v
  have he := (Int.castRingHom ℚ).map_mulVec
    (G.reducedLaplacian {b} ℤ) (normalizedPotential (R := ℤ) b f) v
  rw [G.reducedLaplacian_map, normalizedPotential_equation G b F m f hf] at he
  simpa [rationalDivisorRestriction, divisorRestriction, Pi.smul_apply, nsmul_eq_mul, Function.comp_def] using he.symm

private theorem normalizedPotential_inverse (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (F : degreeZero (V := V))
    (m : ℕ) (f : Divisor V)
    (hf : G.laplacian ℤ *ᵥ f = m • F.val) :
    (fun v => (normalizedPotential (R := ℤ) b f v : ℚ)) =
      (m : ℚ) • ((G.reducedLaplacian {b} ℚ)⁻¹ *ᵥ rationalDivisorRestriction b F) := by
  have hu := G.reducedLaplacian_rat_isUnit {b}
    (fun v => ⟨b, by simp, hr v⟩)
  have hd : IsUnit (G.reducedLaplacian {b} ℚ).det :=
    (Matrix.isUnit_iff_isUnit_det (G.reducedLaplacian {b} ℚ)).mp hu
  have he := congrArg (fun z => (G.reducedLaplacian {b} ℚ)⁻¹ *ᵥ z)
    (normalizedPotential_rat_equation G b F m f hf)
  have hi : (G.reducedLaplacian {b} ℚ)⁻¹ * G.reducedLaplacian {b} ℚ = 1 :=
    Matrix.nonsing_inv_mul (G.reducedLaplacian {b} ℚ) hd
  rw [Matrix.mulVec_mulVec, hi,
    Matrix.one_mulVec, Matrix.mulVec_smul] at he
  exact he

omit [DecidableEq V] in
private theorem divisor_dot_const (D : degreeZero (V := V)) (c : ℤ) :
    dotProduct D.val (fun _ => c) = 0 := by
  change (∑ v : V, D.val v * c) = 0
  rw [← Finset.sum_mul, (mem_degreeZero_iff D.val).mp D.property, zero_mul]

private theorem divisor_dot_normalized (D : degreeZero (V := V))
    (b : V) (f : Divisor V) :
    dotProduct D.val f = dotProduct D.val (zeroExtend {b} (normalizedPotential (R := ℤ) b f)) := by
  rw [zeroExtend_normalizedPotential, dotProduct_sub, divisor_dot_const, sub_zero]

theorem divisor_dot_restricted (D : degreeZero (V := V))
    (b : V) (f : Divisor V) :
    dotProduct D.val f = dotProduct (divisorRestriction b D) (normalizedPotential (R := ℤ) b f) := by
  rw [divisor_dot_normalized D b f]
  exact (dotProduct_restrict_zeroExtend ℤ b D.val (normalizedPotential (R := ℤ) b f)).symm

theorem divisor_dot_restricted_rat (D : degreeZero (V := V))
    (b : V) (f : Divisor V) :
    ((dotProduct D.val f : ℤ) : ℚ) =
      dotProduct (rationalDivisorRestriction b D)
        (fun v => (normalizedPotential (R := ℤ) b f v : ℚ)) := by
  rw [divisor_dot_restricted D b f]
  unfold dotProduct rationalDivisorRestriction
  push_cast
  rfl

theorem monodromyFraction_reducedInverse (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V))
    (m : ℕ) (f : Divisor V) (hm : 0 < m)
    (hf : G.laplacian ℤ *ᵥ f = m • F.val) :
    monodromyFraction D m f =
      dotProduct (rationalDivisorRestriction b D)
        ((G.reducedLaplacian {b} ℚ)⁻¹ *ᵥ rationalDivisorRestriction b F) := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  unfold monodromyFraction
  rw [divisor_dot_restricted_rat D b f,
    normalizedPotential_inverse G b hr F m f hf, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp

theorem monodromyPair_reducedInverse (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D F : degreeZero (V := V)) :
    monodromyPair G b hr (jacobianClass G D) (jacobianClass G F) =
      ((dotProduct (rationalDivisorRestriction b D)
        ((G.reducedLaplacian {b} ℚ)⁻¹ *ᵥ rationalDivisorRestriction b F) : ℚ) : RationalModInteger) := by
  obtain ⟨m, hm, f, hf⟩ := exists_positive_principal_multiple G b hr F
  rw [monodromyPair_formula G b hr D F m f hm hf]
  unfold monodromyFractionMod
  rw [monodromyFraction_reducedInverse G b hr D F m f hm hf]

def rationalDivisor (D : degreeZero (V := V)) : V → ℚ :=
  fun v => (D.val v : ℚ)

def rationalPotential (f : Divisor V) : V → ℚ :=
  fun v => (f v : ℚ)

omit [DecidableEq V] in
private theorem principalMultiple_rat (G : Network V E)
    (D : degreeZero (V := V)) (m : ℕ) (f : Divisor V)
    (hf : G.laplacian ℤ *ᵥ f = m • D.val) :
    G.laplacian ℚ *ᵥ rationalPotential f = (m : ℚ) • rationalDivisor D := by
  funext v
  have he := (Int.castRingHom ℚ).map_mulVec (G.laplacian ℤ) f v
  rw [G.laplacian_map, hf] at he
  unfold rationalPotential rationalDivisor
  simpa [Pi.smul_apply,
    nsmul_eq_mul, Function.comp_def] using he.symm

omit [DecidableEq V] in
def IsRationalGeneralizedInverse (G : Network V E) (M : Matrix V V ℚ) : Prop :=
  G.laplacian ℚ * M * G.laplacian ℚ = G.laplacian ℚ

omit [DecidableEq V] in
theorem generalizedInverse_on_image (G : Network V E) (M : Matrix V V ℚ)
    (hM : IsRationalGeneralizedInverse G M) (f : V → ℚ) :
    G.laplacian ℚ *ᵥ (M *ᵥ (G.laplacian ℚ *ᵥ f)) = G.laplacian ℚ *ᵥ f := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]

theorem generalizedInverse_solves_divisor (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (M : Matrix V V ℚ)
    (hM : IsRationalGeneralizedInverse G M) (D : degreeZero (V := V)) :
    G.laplacian ℚ *ᵥ (M *ᵥ rationalDivisor D) = rationalDivisor D := by
  obtain ⟨m, hm, f, hf⟩ := exists_positive_principal_multiple G b hr D
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have he := generalizedInverse_on_image G M hM (rationalPotential f)
  rw [principalMultiple_rat G D m f hf, Matrix.mulVec_smul, Matrix.mulVec_smul] at he
  funext v
  have hv := congrFun he v
  simp only [Pi.smul_apply, smul_eq_mul] at hv
  exact mul_left_cancel₀ hmQ hv

omit [DecidableEq V] in
private theorem rationalDivisor_dot_potential (D : degreeZero (V := V)) (f : Divisor V) :
    dotProduct (rationalDivisor D) (rationalPotential f) =
      ((dotProduct D.val f : ℤ) : ℚ) := by
  unfold rationalDivisor rationalPotential dotProduct
  push_cast
  rfl

theorem monodromyFraction_generalizedInverse (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (M : Matrix V V ℚ)
    (hM : IsRationalGeneralizedInverse G M)
    (D F : degreeZero (V := V)) (m : ℕ) (f : Divisor V)
    (hm : 0 < m) (hf : G.laplacian ℤ *ᵥ f = m • D.val) :
    monodromyFraction F m f =
      dotProduct (rationalDivisor D) (M *ᵥ rationalDivisor F) := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have he := Network.laplacian_dot_symm G (M *ᵥ rationalDivisor F) (rationalPotential f)
  rw [principalMultiple_rat G D m f hf,
    generalizedInverse_solves_divisor G b hr M hM F,
    dotProduct_smul, dotProduct_comm (M *ᵥ rationalDivisor F) (rationalDivisor D),
    dotProduct_comm (rationalPotential f) (rationalDivisor F),
    rationalDivisor_dot_potential F f] at he
  simp only [smul_eq_mul] at he
  unfold monodromyFraction
  apply (div_eq_iff hmQ).mpr
  calc
    ((dotProduct F.val f : ℤ) : ℚ) = (m : ℚ) * dotProduct (rationalDivisor D) (M *ᵥ rationalDivisor F) := he.symm
    _ = _ := mul_comm _ _

theorem monodromyPair_generalizedInverse (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (M : Matrix V V ℚ)
    (hM : IsRationalGeneralizedInverse G M) (D F : degreeZero (V := V)) :
    monodromyPair G b hr (jacobianClass G D) (jacobianClass G F) =
      ((dotProduct (rationalDivisor D) (M *ᵥ rationalDivisor F) : ℚ) : RationalModInteger) := by
  obtain ⟨m, hm, f, hf⟩ := exists_positive_principal_multiple G b hr D
  rw [monodromyPair_symm G b hr (jacobianClass G D) (jacobianClass G F),
    monodromyPair_formula G b hr F D m f hm hf]
  unfold monodromyFractionMod
  rw [monodromyFraction_generalizedInverse G b hr M hM D F m f hm hf]

/-- Extension of the inverse grounded Laplacian by a zero row and column. -/
def groundedGeneralizedInverse (G : Network V E) (b : V) : Matrix V V ℚ :=
  fun v w =>
    if hv : v ∉ ({b} : Finset V) then
      if hw : w ∉ ({b} : Finset V) then
        (G.reducedLaplacian {b} ℚ)⁻¹ ⟨v, hv⟩ ⟨w, hw⟩
      else 0
    else 0

private theorem groundedGeneralizedInverse_mulVec (G : Network V E) (b : V)
    (x : V → ℚ) :
    groundedGeneralizedInverse G b *ᵥ x =
      zeroExtend {b} ((G.reducedLaplacian {b} ℚ)⁻¹ *ᵥ
        (fun v : {v : V // v ∉ ({b} : Finset V)} => x v.val)) := by
  funext v
  by_cases hv : v ∉ ({b} : Finset V)
  · let i : {w : V // w ∉ ({b} : Finset V)} := ⟨v, hv⟩
    let z : {w : V // w ∉ ({b} : Finset V)} → ℚ :=
      fun j => (G.reducedLaplacian {b} ℚ)⁻¹ i j
    have he : groundedGeneralizedInverse G b v = zeroExtend {b} z := by
      funext w
      by_cases hw : w ∉ ({b} : Finset V)
      · rw [show w = (⟨w, hw⟩ : {w : V // w ∉ ({b} : Finset V)}).val from rfl,
          zeroExtend_interior]
        simp only [groundedGeneralizedInverse, dite_eq_left hv, dite_eq_left hw, z, i]
      · rw [zeroExtend_boundary _ _ (not_not.mp hw)]
        simp only [groundedGeneralizedInverse, dite_eq_left hv, dite_eq_right hw]
    change dotProduct (groundedGeneralizedInverse G b v) x = _
    rw [he, dotProduct_comm]
    rw [show v = i.val from rfl, zeroExtend_interior]
    change dotProduct x (zeroExtend {b} z) = dotProduct z (fun j => x j.val)
    rw [dotProduct_comm z]
    exact (dotProduct_restrict_zeroExtend ℚ b x z).symm
  · rw [zeroExtend_boundary _ _ (not_not.mp hv)]
    change dotProduct (groundedGeneralizedInverse G b v) x = 0
    have he : groundedGeneralizedInverse G b v = 0 := by
      funext w
      simp only [groundedGeneralizedInverse, dite_eq_right hv, Pi.zero_apply]
    rw [he, zero_dotProduct]

omit [DecidableEq V] in
theorem laplacian_rat_sum_zero (G : Network V E) (x : V → ℚ) :
    ∑ v : V, (G.laplacian ℚ *ᵥ x) v = 0 := by
  rw [Network.laplacian, ← Matrix.mulVec_mulVec]
  exact G.sum_incidence_mulVec _

private theorem groundedGeneralizedInverse_solves_off_ground (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (x : V → ℚ) (v : V) (hv : v ≠ b) :
    (G.laplacian ℚ *ᵥ (groundedGeneralizedInverse G b *ᵥ (G.laplacian ℚ *ᵥ x))) v =
      (G.laplacian ℚ *ᵥ x) v := by
  let A := G.reducedLaplacian {b} ℚ
  let y : {w : V // w ∉ ({b} : Finset V)} → ℚ :=
    fun w => (G.laplacian ℚ *ᵥ x) w.val
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (G.reducedLaplacian_rat_isUnit {b} (fun w => ⟨b, by simp, hr w⟩))
  have he : A *ᵥ (A⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hd, Matrix.one_mulVec]
  let i : {w : V // w ∉ ({b} : Finset V)} := ⟨v, by simpa using hv⟩
  have hi := congrFun he i
  change (G.reducedLaplacian {b} ℚ *ᵥ (A⁻¹ *ᵥ y)) i = y i at hi
  rw [G.reducedLaplacian_mulVec] at hi
  rw [groundedGeneralizedInverse_mulVec]
  exact hi

private theorem groundedGeneralizedInverse_solves (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (x : V → ℚ) :
    G.laplacian ℚ *ᵥ (groundedGeneralizedInverse G b *ᵥ (G.laplacian ℚ *ᵥ x)) =
      G.laplacian ℚ *ᵥ x := by
  let u := groundedGeneralizedInverse G b *ᵥ (G.laplacian ℚ *ᵥ x)
  have hz : ∀ v : V, v ≠ b → (G.laplacian ℚ *ᵥ u) v - (G.laplacian ℚ *ᵥ x) v = 0 := by
    intro v hv
    exact sub_eq_zero.mpr (groundedGeneralizedInverse_solves_off_ground G b hr x v hv)
  have hs : ∑ v : V, ((G.laplacian ℚ *ᵥ u) v - (G.laplacian ℚ *ᵥ x) v) = 0 := by
    rw [Finset.sum_sub_distrib, laplacian_rat_sum_zero G u, laplacian_rat_sum_zero G x, sub_zero]
  rw [Finset.sum_eq_single b (fun v _ hv => hz v hv) (by simp)] at hs
  funext v
  by_cases hv : v = b
  · subst v
    exact sub_eq_zero.mp hs
  · exact sub_eq_zero.mp (hz v hv)

theorem groundedGeneralizedInverse_isGeneralizedInverse (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    IsRationalGeneralizedInverse G (groundedGeneralizedInverse G b) := by
  unfold IsRationalGeneralizedInverse
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact groundedGeneralizedInverse_solves G b hr x

theorem exists_rationalGeneralizedInverse (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    ∃ M : Matrix V V ℚ, IsRationalGeneralizedInverse G M :=
  ⟨groundedGeneralizedInverse G b, groundedGeneralizedInverse_isGeneralizedInverse G b hr⟩

end Connected

section Nondegeneracy

variable [DecidableEq V]

private theorem monodromy_integral_reducedPotential (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D : degreeZero (V := V))
    (h : ∀ y : Jacobian G, monodromyPair G b hr (jacobianClass G D) y = 0) :
    ∃ z : {v : V // v ∉ ({b} : Finset V)} → ℤ,
      ∀ i, (z i : ℚ) = ((G.reducedLaplacian {b} ℚ)⁻¹ *ᵥ rationalDivisorRestriction b D) i := by
  apply integral_coordinates_of_pairing_zero
  intro z
  obtain ⟨F, hF⟩ := divisorRestriction_surjective b z
  have he := h (jacobianClass G F)
  rw [monodromyPair_symm G b hr, monodromyPair_reducedInverse G b hr F D] at he
  have hc : rationalDivisorRestriction b F = fun i => (z i : ℚ) := by
    funext i
    change ((divisorRestriction b F i : ℤ) : ℚ) = (z i : ℚ)
    rw [hF]
  rw [hc] at he
  exact he

theorem monodromyPair_class_nondegenerate (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (D : degreeZero (V := V))
    (h : ∀ y : Jacobian G, monodromyPair G b hr (jacobianClass G D) y = 0) :
    jacobianClass G D = 0 := by
  obtain ⟨z, hz⟩ := monodromy_integral_reducedPotential G b hr D h
  let A := G.reducedLaplacian {b} ℚ
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (G.reducedLaplacian_rat_isUnit {b} (fun v => ⟨b, by simp, hr v⟩))
  have hc : (fun i => (z i : ℚ)) = A⁻¹ *ᵥ rationalDivisorRestriction b D := funext hz
  have he : A *ᵥ (fun i => (z i : ℚ)) = rationalDivisorRestriction b D := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hd, Matrix.one_mulVec]
  have hi : G.reducedLaplacian {b} ℤ *ᵥ z = divisorRestriction b D := by
    funext i
    have hm := (Int.castRingHom ℚ).map_mulVec (G.reducedLaplacian {b} ℤ) z i
    rw [G.reducedLaplacian_map] at hm
    have hq := congrFun he i
    change (A *ᵥ (fun j => (z j : ℚ))) i = ((divisorRestriction b D i : ℤ) : ℚ) at hq
    have hk : ((G.reducedLaplacian {b} ℤ *ᵥ z) i : ℚ) = (divisorRestriction b D i : ℚ) := by
      exact hm.trans hq
    exact_mod_cast hk
  have hp : D ∈ principalDivisors G := (principal_restriction_iff G b D).mpr ⟨z, hi⟩
  exact (jacobianClass_zero_iff G D).mpr ((mem_principalDivisors_iff G D).mp hp)

theorem monodromyPair_nondegenerate (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (x : Jacobian G)
    (h : ∀ y : Jacobian G, monodromyPair G b hr x y = 0) : x = 0 := by
  obtain ⟨D, rfl⟩ := (principalDivisors G).mkQ_surjective x
  exact monodromyPair_class_nondegenerate G b hr D h

end Nondegeneracy

section PerfectPairing

variable [DecidableEq V]

theorem monodromyPair_injective (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    Function.Injective (monodromyPair G b hr) := by
  intro x y h
  apply sub_eq_zero.mp
  apply monodromyPair_nondegenerate G b hr
  intro z
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

theorem monodromyPair_bijective (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    Function.Bijective (monodromyPair G b hr) := by
  classical
  let hf : Finite (Jacobian G) := jacobian_finite G b hr
  let fj : Fintype (Jacobian G) := Fintype.ofFinite _
  let hc : Finite (Jacobian G →ₗ[ℤ] RationalModInteger) :=
    Finite.of_injective rationalCharacterToComplex rationalCharacterToComplex_injective
  let fc : Fintype (Jacobian G →ₗ[ℤ] RationalModInteger) := Fintype.ofFinite _
  have hle := rationalCharacter_card_le (A := Jacobian G)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
  have hinj := monodromyPair_injective G b hr
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, Nat.le_antisymm (Fintype.card_le_of_injective _ hinj) hle⟩

/-- The canonical character duality induced by the monodromy pairing. -/
def monodromyCharacterEquiv (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    Jacobian G ≃ₗ[ℤ] (Jacobian G →ₗ[ℤ] RationalModInteger) :=
  LinearEquiv.ofBijective (monodromyPair G b hr) (monodromyPair_bijective G b hr)

theorem monodromyCharacterEquiv_apply (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (x y : Jacobian G) :
    monodromyCharacterEquiv G b hr x y = monodromyPair G b hr x y := rfl

end PerfectPairing

end Theorie.Reseaux
