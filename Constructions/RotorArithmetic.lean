import Constructions.RotorStencil
import Constructions.WideRectangleArithmetic

/-! # Separation of the sizes of the rotor-stator construction. -/
namespace Theorie.Pavages

def rotorAlpha (i : Fin 6) : ℤ := ![13,12,11,9,4,1] i

def rotorBeta (i : Fin 6) : ℤ := ![17,13,16,8,9,-3] i

theorem rotorMultiplier_coeff (t : ℝ) (i : Fin 6) :
    rotorMultiplier t i = (rotorAlpha i : ℝ)*t+(rotorBeta i : ℝ) := by
  fin_cases i <;> norm_num [rotorMultiplier,rotorAlpha,rotorBeta]
  ring

theorem rotorMultiplier_pos {t : ℝ} (ht : 180 < t) (i : Fin 6) :
    0 < rotorMultiplier t i := by
  fin_cases i <;> norm_num [rotorMultiplier] <;> linarith

theorem rotorMultiplier_le {t : ℝ} (ht : 180 < t) (i : Fin 6) :
    rotorMultiplier t i ≤ 13*t+17 := by
  fin_cases i <;> norm_num [rotorMultiplier] <;> linarith

theorem rotorBeta_bounds (i : Fin 6) : -3 ≤ rotorBeta i ∧ rotorBeta i ≤ 17 := by
  fin_cases i <;> norm_num [rotorBeta]

theorem rotorCoefficients_det_ne {i j : Fin 6} (h : i ≠ j) :
    rotorAlpha i * rotorBeta j - rotorAlpha j * rotorBeta i ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [rotorAlpha,rotorBeta] at *

theorem rotorFixedSide_pos {t : ℝ} (ht : 180 < t) (i : Fin 15) :
    0 < rotorFixedSide t i := by
  have h : 0 < t*(t-180) := mul_pos (by linarith) (by linarith)
  fin_cases i <;> norm_num [rotorFixedSide] <;> nlinarith [sq_nonneg t]

theorem rotorFixedSide_gt_insert {t : ℝ} (ht : 180 < t) (i : Fin 15) :
    13*t+17 < rotorFixedSide t i := by
  have h : 0 < t*(t-180) := mul_pos (by linarith) (by linarith)
  fin_cases i <;> norm_num [rotorFixedSide] <;> nlinarith [sq_nonneg t]

theorem rotorFixedSide_strictAnti {t : ℝ} (ht : 180 < t) :
    StrictAnti (rotorFixedSide t) := by
  apply (Fin.strictAnti_iff_succ_lt (n := 14)).2
  intro i
  have h : 0 < t*(t-180) := mul_pos (by linarith) (by linarith)
  fin_cases i
  · change (5*t^2 + 14*t + 11) < (14*t^2 + 21*t + 7)
    nlinarith [sq_nonneg t]
  · change (5*t^2 + 13*t + 7) < (5*t^2 + 14*t + 11)
    nlinarith [sq_nonneg t]
  · change (5*t^2 + 4*t - 1) < (5*t^2 + 13*t + 7)
    nlinarith [sq_nonneg t]
  · change (5*t^2 + 3*t - 5) < (5*t^2 + 4*t - 1)
    nlinarith [sq_nonneg t]
  · change (3*t^2 + 17*t + 20) < (5*t^2 + 3*t - 5)
    nlinarith [sq_nonneg t]
  · change (3*t^2 + 13*t + 11) < (3*t^2 + 17*t + 20)
    nlinarith [sq_nonneg t]
  · change (3*t^2 + 7*t + 1) < (3*t^2 + 13*t + 11)
    nlinarith [sq_nonneg t]
  · change (3*t^2 + 6*t + 4) < (3*t^2 + 7*t + 1)
    nlinarith [sq_nonneg t]
  · change (3*t^2 - 6) < (3*t^2 + 6*t + 4)
    nlinarith [sq_nonneg t]
  · change (2*t^2 + 9*t + 4) < (3*t^2 - 6)
    nlinarith [sq_nonneg t]
  · change (2*t^2 + 8*t + 7) < (2*t^2 + 9*t + 4)
    nlinarith [sq_nonneg t]
  · change (2*t^2 + 4*t + 5) < (2*t^2 + 8*t + 7)
    nlinarith [sq_nonneg t]
  · change (2*t^2 - 4) < (2*t^2 + 4*t + 5)
    nlinarith [sq_nonneg t]
  · change (2*t^2 - 4*t - 6) < (2*t^2 - 4)
    nlinarith [sq_nonneg t]

theorem rotorFixedSide_injective {t : ℝ} (ht : 180 < t) :
    Function.Injective (rotorFixedSide t) := (rotorFixedSide_strictAnti ht).injective

/-- The recurrence supplies an explicit integer linear combination of p and q equal to nine. -/
theorem wideWidthHeight_bezout9 (n : ℕ) :
    ∃ u v : ℤ, u*wideWidth n+v*wideHeight n=9 := by
  have ha : ((n : ℤ)+3)*wideHeight n-2*wideWidth n = 9*wideA n := by
    rw [wideTwiceWidth_eq]
    exact wideWidth_identityA n
  have hb : 10*wideWidth n-(5*((n : ℤ)+1)+1)*wideHeight n = 9*wideB n := by
    rw [show 10*wideWidth n = 5*wideTwiceWidth n by rw [← wideTwiceWidth_eq]; ring]
    exact wideWidth_identityB n
  refine ⟨-2*wideA n+10*(wideB n-4*wideA n),
    ((n : ℤ)+3)*wideA n-(5*((n : ℤ)+1)+1)*(wideB n-4*wideA n), ?_⟩
  calc
    _ = (((n : ℤ)+3)*wideHeight n-2*wideWidth n)*wideA n +
        (10*wideWidth n-(5*((n : ℤ)+1)+1)*wideHeight n)*(wideB n-4*wideA n) := by ring
    _ = 9*(wideA n*wideA n+wideB n*(wideB n-4*wideA n)) := by rw [ha,hb]; ring
    _ = 9 := by rw [widePair_bezout]; norm_num

theorem rotorBeta_mul_bounds {x q : ℤ} (hx : 0 < x) (hxq : x < q) (i : Fin 6) :
    -3*q < rotorBeta i*x ∧ rotorBeta i*x < 17*q := by
  obtain ⟨ha,hb⟩ := rotorBeta_bounds i
  have hl := mul_le_mul_of_nonneg_right ha hx.le
  have hu := mul_le_mul_of_nonneg_right hb hx.le
  constructor <;> linarith

/-- The six affine scale factors produce disjoint sets of integral sizes. -/
theorem rotorIntegral_insert_ne {p q x y : ℤ} (_hq : 0 < q) (hp : 180*q < p)
    (hbez : ∃ u v : ℤ, u*p+v*q=9)
    (hx : 0 < x) (hxq : x < q) (hy : 0 < y) (hyq : y < q)
    {i j : Fin 6} (hij : i ≠ j) :
    x*(rotorAlpha i*p+rotorBeta i*q) ≠ y*(rotorAlpha j*p+rotorBeta j*q) := by
  intro he
  let A := rotorAlpha i*x-rotorAlpha j*y
  let B := rotorBeta j*y-rotorBeta i*x
  have hab : p*A=q*B := by dsimp [A,B]; linear_combination he
  obtain ⟨u,v,huv⟩ := hbez
  have hd : 9*B=p*(u*B+v*A) := by
    calc
      9*B = (u*p+v*q)*B := by rw [huv]
      _ = u*p*B+v*(q*B) := by ring
      _ = _ := by rw [← hab]; ring
  obtain ⟨hlx,hux⟩ := rotorBeta_mul_bounds hx hxq i
  obtain ⟨hly,huy⟩ := rotorBeta_mul_bounds hy hyq j
  have hB : -20*q < B ∧ B < 20*q := by dsimp [B]; constructor <;> linarith
  have hs : -p < 9*B ∧ 9*B < p := by constructor <;> linarith [hB.1,hB.2]
  have hp0 : 0 < p := by linarith
  have hz : u*B+v*A=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : u*B+v*A ≤ -1 := by omega
      have hm := mul_le_mul_of_nonneg_left h' hp0.le
      linarith [hs.1]
    · have h' : 1 ≤ u*B+v*A := by omega
      have hm := mul_le_mul_of_nonneg_left h' hp0.le
      linarith [hs.2]
  rw [hz,mul_zero] at hd
  have hb : B=0 := by omega
  have ha : A=0 := by
    rw [hb,mul_zero] at hab
    exact (mul_eq_zero.mp hab).resolve_left hp0.ne'
  dsimp [A] at ha
  dsimp [B] at hb
  have hdet : (rotorAlpha i*rotorBeta j-rotorAlpha j*rotorBeta i)*x=0 := by
    linear_combination rotorBeta j*ha+rotorAlpha j*hb
  exact (rotorCoefficients_det_ne hij) ((mul_eq_zero.mp hdet).resolve_right hx.ne')

theorem rotorInsert_normalForm {p q : ℤ} (hq : q ≠ 0) (x : ℤ) (i : Fin 6) :
    (x : ℝ)*(rotorMultiplier ((p : ℝ)/(q : ℝ)) i/(q : ℝ)) =
      ((x*(rotorAlpha i*p+rotorBeta i*q) : ℤ) : ℝ)/(q : ℝ)^2 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [rotorMultiplier_coeff]
  push_cast
  field_simp [hqR]

theorem rotorReal_insert_ne {p q x y : ℤ} (hq : 0 < q) (hp : 180*q < p)
    (hbez : ∃ u v : ℤ, u*p+v*q=9)
    (hx : 0 < x) (hxq : x < q) (hy : 0 < y) (hyq : y < q)
    {i j : Fin 6} (hij : i ≠ j) :
    (x : ℝ)*(rotorMultiplier ((p : ℝ)/(q : ℝ)) i/(q : ℝ)) ≠
      (y : ℝ)*(rotorMultiplier ((p : ℝ)/(q : ℝ)) j/(q : ℝ)) := by
  intro he
  rw [rotorInsert_normalForm hq.ne',rotorInsert_normalForm hq.ne'] at he
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := congrArg (fun z : ℝ => z*(q : ℝ)^2) he
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hqR),div_mul_cancel₀ _ (pow_ne_zero 2 hqR)] at h
  apply rotorIntegral_insert_ne hq hp hbez hx hxq hy hyq hij
  exact_mod_cast h

#print axioms rotorAlpha
#print axioms rotorBeta
#print axioms rotorMultiplier_coeff
#print axioms rotorMultiplier_pos
#print axioms rotorMultiplier_le
#print axioms rotorBeta_bounds
#print axioms rotorCoefficients_det_ne
#print axioms rotorFixedSide_pos
#print axioms rotorFixedSide_gt_insert
#print axioms rotorFixedSide_strictAnti
#print axioms rotorFixedSide_injective
#print axioms wideWidthHeight_bezout9
#print axioms rotorBeta_mul_bounds
#print axioms rotorIntegral_insert_ne
#print axioms rotorInsert_normalForm
#print axioms rotorReal_insert_ne
end Theorie.Pavages
