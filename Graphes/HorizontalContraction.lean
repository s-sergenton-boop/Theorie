import Graphes.TrackLayouts

/-! # Local continuous horizontal contraction
An inner interval is sent to one point, while the two outer endpoints
and all points outside the support are fixed. Interpolating with the
identity gives strict monotonicity except at the full contraction. -/
open Set
namespace Theorie.Reseaux

noncomputable def unitClamp (x : ℝ) : ℝ := max 0 (min 1 x)

theorem unitClamp_nonneg (x : ℝ) : 0 ≤ unitClamp x := le_max_left _ _

theorem unitClamp_le_one (x : ℝ) : unitClamp x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem unitClamp_eq_zero {x : ℝ} (h : x ≤ 0) : unitClamp x = 0 := by
  unfold unitClamp
  rw [max_eq_left ((min_le_right _ _).trans h)]

theorem unitClamp_eq_one {x : ℝ} (h : 1 ≤ x) : unitClamp x = 1 := by
  unfold unitClamp
  rw [min_eq_left h,max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem unitClamp_mono : Monotone unitClamp := by
  intro x y h
  exact max_le_max le_rfl (min_le_min le_rfl h)

theorem continuous_unitClamp : Continuous unitClamp := by
  unfold unitClamp; fun_prop

structure HorizontalContraction where
  left : ℝ
  innerLeft : ℝ
  center : ℝ
  innerRight : ℝ
  right : ℝ
  left_lt_inner : left < innerLeft
  inner_le_center : innerLeft ≤ center
  center_le_inner : center ≤ innerRight
  inner_lt_right : innerRight < right

namespace HorizontalContraction
variable (K : HorizontalContraction)

theorem left_lt_center : K.left < K.center := K.left_lt_inner.trans_le K.inner_le_center
theorem center_lt_right : K.center < K.right := K.center_le_inner.trans_lt K.inner_lt_right
theorem inner_order : K.innerLeft ≤ K.innerRight := K.inner_le_center.trans K.center_le_inner
theorem left_lt_right : K.left < K.right := K.left_lt_center.trans K.center_lt_right

noncomputable def collapse (x : ℝ) : ℝ :=
  min x K.left + (K.center-K.left)*unitClamp ((x-K.left)/(K.innerLeft-K.left)) +
  (K.right-K.center)*unitClamp ((x-K.innerRight)/(K.right-K.innerRight)) + max 0 (x-K.right)

theorem collapse_mono : Monotone K.collapse := by
  intro x y h
  have h₁ := min_le_min h (le_refl K.left)
  have h₂ : (x-K.left)/(K.innerLeft-K.left) ≤ (y-K.left)/(K.innerLeft-K.left) :=
    div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.mpr K.left_lt_inner.le)
  have h₃ : (x-K.innerRight)/(K.right-K.innerRight) ≤ (y-K.innerRight)/(K.right-K.innerRight) :=
    div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.mpr K.inner_lt_right.le)
  have h₄ := mul_le_mul_of_nonneg_left (unitClamp_mono h₂) (sub_nonneg.mpr K.left_lt_center.le)
  have h₅ := mul_le_mul_of_nonneg_left (unitClamp_mono h₃) (sub_nonneg.mpr K.center_lt_right.le)
  have h₆ := max_le_max (le_refl (0 : ℝ)) (sub_le_sub_right h K.right)
  unfold collapse
  linarith

theorem collapse_continuous : Continuous K.collapse := by
  unfold collapse unitClamp
  fun_prop

theorem collapse_eq_left {x : ℝ} (h : x ≤ K.left) : K.collapse x = x := by
  have h₁ : (x-K.left)/(K.innerLeft-K.left) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr K.left_lt_inner.le)
  have h₂ : (x-K.innerRight)/(K.right-K.innerRight) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.trans (K.left_lt_inner.le.trans K.inner_order)))
      (sub_nonneg.mpr K.inner_lt_right.le)
  unfold collapse
  rw [min_eq_left h,unitClamp_eq_zero h₁,unitClamp_eq_zero h₂,
    max_eq_left (sub_nonpos.mpr (h.trans K.left_lt_right.le))]
  ring

theorem collapse_eq_right {x : ℝ} (h : K.right ≤ x) : K.collapse x = x := by
  have h₁ : 1 ≤ (x-K.left)/(K.innerLeft-K.left) := by
    apply (le_div_iff₀ (sub_pos.mpr K.left_lt_inner)).mpr
    linarith [K.inner_order,K.inner_lt_right]
  have h₂ : 1 ≤ (x-K.innerRight)/(K.right-K.innerRight) := by
    apply (le_div_iff₀ (sub_pos.mpr K.inner_lt_right)).mpr
    linarith
  unfold collapse
  rw [min_eq_right (K.left_lt_right.le.trans h),unitClamp_eq_one h₁,unitClamp_eq_one h₂,
    max_eq_right (sub_nonneg.mpr h)]
  ring

theorem collapse_eq_center {x : ℝ} (h : x ∈ Icc K.innerLeft K.innerRight) : K.collapse x = K.center := by
  have h₁ : 1 ≤ (x-K.left)/(K.innerLeft-K.left) := by
    apply (le_div_iff₀ (sub_pos.mpr K.left_lt_inner)).mpr
    linarith [h.1]
  have h₂ : (x-K.innerRight)/(K.right-K.innerRight) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (sub_nonneg.mpr K.inner_lt_right.le)
  unfold collapse
  rw [min_eq_right (K.left_lt_inner.le.trans h.1),unitClamp_eq_one h₁,unitClamp_eq_zero h₂,
    max_eq_left (sub_nonpos.mpr (h.2.trans K.inner_lt_right.le))]
  ring

theorem collapse_center : K.collapse K.center = K.center :=
  K.collapse_eq_center ⟨K.inner_le_center,K.center_le_inner⟩

noncomputable def mix (w x : ℝ) : ℝ := (1-w)*x+w*K.collapse x

theorem mix_zero (x : ℝ) : K.mix 0 x = x := by simp [mix]

theorem mix_one (x : ℝ) : K.mix 1 x = K.collapse x := by simp [mix]

theorem mix_eq_self {x : ℝ} (w : ℝ) (h : K.collapse x = x) : K.mix w x = x := by
  unfold mix; rw [h]; ring

theorem mix_strictMono {w : ℝ} (hw : 0 ≤ w) (h₁ : w < 1) : StrictMono (K.mix w) := by
  intro x y hxy
  have ha := mul_lt_mul_of_pos_left hxy (sub_pos.mpr h₁)
  have hb := mul_le_mul_of_nonneg_left (K.collapse_mono hxy.le) hw
  exact add_lt_add_of_lt_of_le ha hb

end HorizontalContraction

noncomputable def heightWeight (δ h y : ℝ) : ℝ := max 0 (1 - |y-h|/δ)

theorem heightWeight_nonneg (δ h y : ℝ) : 0 ≤ heightWeight δ h y := le_max_left _ _

theorem heightWeight_at (δ h : ℝ) : heightWeight δ h h = 1 := by
  norm_num [heightWeight]

theorem heightWeight_zero {δ h y : ℝ} (hd : 0 < δ) (hy : δ ≤ |y-h|) : heightWeight δ h y = 0 := by
  have hh : 1 ≤ |y-h|/δ := (le_div_iff₀ hd).mpr (by simpa using hy)
  unfold heightWeight
  rw [max_eq_left (sub_nonpos.mpr hh)]

theorem heightWeight_lt_one {δ h y : ℝ} (hd : 0 < δ) (hy : y ≠ h) : heightWeight δ h y < 1 := by
  have hh := div_pos (abs_pos.mpr (sub_ne_zero.mpr hy)) hd
  exact max_lt (by norm_num) (by linarith)

namespace HorizontalContraction
variable (K : HorizontalContraction)

noncomputable def motion (δ h y x : ℝ) : ℝ := K.mix (heightWeight δ h y) x

theorem motion_continuous (δ h : ℝ) : Continuous (fun p : ℝ × ℝ => K.motion δ h p.1 p.2) := by
  unfold motion mix heightWeight collapse unitClamp
  fun_prop

theorem motion_at (δ h x : ℝ) : K.motion δ h h x = K.collapse x := by
  unfold motion; rw [heightWeight_at,K.mix_one]

theorem motion_far {δ h y : ℝ} (hd : 0 < δ) (hy : δ ≤ |y-h|) (x : ℝ) :
    K.motion δ h y x = x := by
  unfold motion; rw [heightWeight_zero hd hy,K.mix_zero]

theorem motion_outside (δ h y : ℝ) {x : ℝ} (hx : x ≤ K.left ∨ K.right ≤ x) :
    K.motion δ h y x = x := by
  apply K.mix_eq_self
  exact hx.elim (fun h => K.collapse_eq_left h) (fun h => K.collapse_eq_right h)

theorem motion_strictMono {δ h y : ℝ} (hd : 0 < δ) (hy : y ≠ h) : StrictMono (K.motion δ h y) :=
  K.mix_strictMono (heightWeight_nonneg _ _ _) (heightWeight_lt_one hd hy)

theorem motion_mono {δ h y : ℝ} (hd : 0 < δ) : Monotone (K.motion δ h y) := by
  have hw : 0 ≤ heightWeight δ h y := heightWeight_nonneg _ _ _
  have h₁ : heightWeight δ h y ≤ 1 := by
    unfold heightWeight
    exact max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg (y-h)) hd.le])
  intro x z hx
  unfold motion mix
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h₁))
    (mul_le_mul_of_nonneg_left (K.collapse_mono hx) hw)

end HorizontalContraction
end Theorie.Reseaux

#print axioms Theorie.Reseaux.unitClamp
#print axioms Theorie.Reseaux.unitClamp_nonneg
#print axioms Theorie.Reseaux.unitClamp_le_one
#print axioms Theorie.Reseaux.unitClamp_eq_zero
#print axioms Theorie.Reseaux.unitClamp_eq_one
#print axioms Theorie.Reseaux.unitClamp_mono
#print axioms Theorie.Reseaux.continuous_unitClamp
#print axioms Theorie.Reseaux.HorizontalContraction
#print axioms Theorie.Reseaux.HorizontalContraction.left_lt_center
#print axioms Theorie.Reseaux.HorizontalContraction.center_lt_right
#print axioms Theorie.Reseaux.HorizontalContraction.inner_order
#print axioms Theorie.Reseaux.HorizontalContraction.left_lt_right
#print axioms Theorie.Reseaux.HorizontalContraction.collapse
#print axioms Theorie.Reseaux.HorizontalContraction.collapse_mono
#print axioms Theorie.Reseaux.HorizontalContraction.collapse_continuous
#print axioms Theorie.Reseaux.HorizontalContraction.collapse_eq_left
#print axioms Theorie.Reseaux.HorizontalContraction.collapse_eq_right
#print axioms Theorie.Reseaux.HorizontalContraction.collapse_eq_center
#print axioms Theorie.Reseaux.HorizontalContraction.collapse_center
#print axioms Theorie.Reseaux.HorizontalContraction.mix
#print axioms Theorie.Reseaux.HorizontalContraction.mix_zero
#print axioms Theorie.Reseaux.HorizontalContraction.mix_one
#print axioms Theorie.Reseaux.HorizontalContraction.mix_eq_self
#print axioms Theorie.Reseaux.HorizontalContraction.mix_strictMono
#print axioms Theorie.Reseaux.heightWeight
#print axioms Theorie.Reseaux.heightWeight_nonneg
#print axioms Theorie.Reseaux.heightWeight_at
#print axioms Theorie.Reseaux.heightWeight_zero
#print axioms Theorie.Reseaux.heightWeight_lt_one
#print axioms Theorie.Reseaux.HorizontalContraction.motion
#print axioms Theorie.Reseaux.HorizontalContraction.motion_continuous
#print axioms Theorie.Reseaux.HorizontalContraction.motion_at
#print axioms Theorie.Reseaux.HorizontalContraction.motion_far
#print axioms Theorie.Reseaux.HorizontalContraction.motion_outside
#print axioms Theorie.Reseaux.HorizontalContraction.motion_strictMono
#print axioms Theorie.Reseaux.HorizontalContraction.motion_mono
