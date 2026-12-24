import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The integer recurrence for the wide rectangles of B02 §9.2
The recurrence is represented by successive pairs, starting with (1,0). -/
namespace Theorie.Pavages

def widePair : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => (4*(widePair n).1-(widePair n).2,(widePair n).1)

def wideA (n : ℕ) : ℤ := (widePair n).1

def wideB (n : ℕ) : ℤ := (widePair n).2

@[simp] theorem wideA_zero : wideA 0 = 1 := rfl

@[simp] theorem wideB_zero : wideB 0 = 0 := rfl

theorem wideA_succ (n : ℕ) : wideA (n+1) = 4*wideA n-wideB n := rfl

theorem wideB_succ (n : ℕ) : wideB (n+1) = wideA n := rfl

theorem widePair_bounds (n : ℕ) : 0 ≤ wideB n ∧ wideB n < wideA n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [wideA_succ,wideB_succ]
    omega

theorem wideA_pos (n : ℕ) : 0 < wideA n := by
  obtain ⟨h,h'⟩ := widePair_bounds n
  omega

theorem wideB_nonneg (n : ℕ) : 0 ≤ wideB n := (widePair_bounds n).1

theorem wideB_lt_wideA (n : ℕ) : wideB n < wideA n := (widePair_bounds n).2

theorem wideA_growth (n : ℕ) : 3*wideA n < wideA (n+1) := by
  rw [wideA_succ]
  linarith [wideB_lt_wideA n]

theorem wideA_lt_succ (n : ℕ) : wideA n < wideA (n+1) := by
  linarith [wideA_growth n,wideA_pos n]

theorem wideB_lt_succ (n : ℕ) : wideB n < wideB (n+1) := by
  rw [wideB_succ]
  exact wideB_lt_wideA n

theorem wideDifference_lt_succ (n : ℕ) :
    wideA n-wideB n < wideA (n+1)-wideB (n+1) := by
  rw [wideA_succ,wideB_succ]
  linarith [wideA_pos n]

/-- A quadratic invariant supplies a Bezout identity for every successive pair. -/
theorem widePair_norm (n : ℕ) : wideA n ^ 2 + wideB n ^ 2 - 4*wideA n*wideB n = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [wideA_succ,wideB_succ]
    calc
      (4*wideA n-wideB n)^2 + wideA n^2 - 4*(4*wideA n-wideB n)*wideA n =
          wideA n^2+wideB n^2-4*wideA n*wideB n := by ring
      _ = 1 := ih

theorem widePair_bezout (n : ℕ) :
    wideA n * wideA n + wideB n * (wideB n-4*wideA n) = 1 := by
  calc
    _ = wideA n ^ 2 + wideB n ^ 2 - 4*wideA n*wideB n := by ring
    _ = 1 := widePair_norm n

theorem widePair_common_divisor (n : ℕ) (d : ℤ) (ha : d ∣ wideA n) (hb : d ∣ wideB n) : d ∣ 1 := by
  rw [← widePair_bezout n]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

/-- Integral height, and twice the width, of the proposed wide rectangle. -/
def wideHeight (n : ℕ) : ℤ := 5*wideA n+wideB n

def wideTwiceWidth (n : ℕ) : ℤ := ((n : ℤ)+1)*wideHeight n+wideA n+2*wideB n

theorem wideHeight_pos (n : ℕ) : 0 < wideHeight n := by
  unfold wideHeight
  linarith [wideA_pos n,wideB_nonneg n]

theorem wideWidth_identityA (n : ℕ) :
    ((n : ℤ)+3)*wideHeight n-wideTwiceWidth n = 9*wideA n := by
  unfold wideTwiceWidth wideHeight
  ring

theorem wideWidth_identityB (n : ℕ) :
    5*wideTwiceWidth n-(5*((n : ℤ)+1)+1)*wideHeight n = 9*wideB n := by
  unfold wideTwiceWidth wideHeight
  ring

theorem wideTwiceWidth_pos (n : ℕ) : 0 < wideTwiceWidth n := by
  unfold wideTwiceWidth
  have hn : (0 : ℤ) ≤ (n : ℤ) := by positivity
  have h := mul_pos (show 0 < (n : ℤ)+1 by omega) (wideHeight_pos n)
  linarith [wideA_pos n,wideB_nonneg n]

/-- A common divisor of an integral width and height divides nine. -/
theorem wideDimensions_common_divisor (n : ℕ) (p d : ℤ) (hp : 2*p = wideTwiceWidth n)
    (hdp : d ∣ p) (hdq : d ∣ wideHeight n) : d ∣ 9 := by
  have h2 : d ∣ wideTwiceWidth n := by rw [← hp]; exact dvd_mul_of_dvd_right hdp 2
  have ha : d ∣ 9*wideA n := by
    rw [← wideWidth_identityA n]
    exact dvd_sub (dvd_mul_of_dvd_right hdq _) h2
  have hb : d ∣ 9*wideB n := by
    rw [← wideWidth_identityB n]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right hdq _)
  have he : 9*wideA n*wideA n + 9*wideB n*(wideB n-4*wideA n) = 9 := by
    calc
      _ = 9*(wideA n*wideA n+wideB n*(wideB n-4*wideA n)) := by ring
      _ = 9 := by rw [widePair_bezout]; norm_num
  rw [← he]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

/-- The ratio of the proposed dimensions grows at least linearly. -/
theorem wideRatio_lower (n : ℕ) :
    ((n : ℝ)+1)/2 < (wideTwiceWidth n : ℝ)/(2*(wideHeight n : ℝ)) := by
  have hq : (0 : ℝ) < (wideHeight n : ℝ) := by exact_mod_cast wideHeight_pos n
  have ha : (0 : ℝ) < (wideA n : ℝ) := by exact_mod_cast wideA_pos n
  have hb : (0 : ℝ) ≤ (wideB n : ℝ) := by exact_mod_cast wideB_nonneg n
  have he : (wideTwiceWidth n : ℝ) = ((n : ℝ)+1)*(wideHeight n : ℝ)+(wideA n : ℝ)+2*(wideB n : ℝ) := by
    unfold wideTwiceWidth
    push_cast
    ring
  apply (lt_div_iff₀ (by positivity : 0 < 2*(wideHeight n : ℝ))).mpr
  rw [he]
  nlinarith

/-- Successive terms alternate in parity, with the index shifted by one. -/
theorem widePair_parity (n : ℕ) :
    wideA n % 2 = ((n : ℤ)+1)%2 ∧ wideB n % 2 = (n : ℤ)%2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [wideA_succ,wideB_succ]
    push_cast
    omega

theorem wideTwiceWidth_even (n : ℕ) : ∃ p : ℤ, 2*p = wideTwiceWidth n := by
  obtain ⟨hA,hB⟩ := widePair_parity n
  let k := (n : ℤ)/2
  let a := wideA n/2
  let b := wideB n/2
  by_cases hn : (n : ℤ)%2 = 0
  · have hn' : (n : ℤ) = 2*k := by dsimp [k]; omega
    have ha : wideA n = 2*a+1 := by dsimp [a]; omega
    have hb : wideB n = 2*b := by dsimp [b]; omega
    have hq : wideHeight n = 10*a+5+2*b := by rw [wideHeight,ha,hb]; ring
    refine ⟨k*wideHeight n+6*a+3+3*b,?_⟩
    rw [wideTwiceWidth,hn',ha,hb,hq]
    ring
  · have hn' : (n : ℤ) = 2*k+1 := by dsimp [k]; omega
    have ha : wideA n = 2*a := by dsimp [a]; omega
    have hb : wideB n = 2*b+1 := by dsimp [b]; omega
    refine ⟨(k+1)*wideHeight n+a+2*b+1,?_⟩
    rw [wideTwiceWidth,hn',ha,hb]
    ring

def wideWidth (n : ℕ) : ℤ := wideTwiceWidth n / 2

theorem wideTwiceWidth_eq (n : ℕ) : 2*wideWidth n = wideTwiceWidth n := by
  obtain ⟨p,hp⟩ := wideTwiceWidth_even n
  unfold wideWidth
  omega

theorem wideWidth_pos (n : ℕ) : 0 < wideWidth n := by
  linarith [wideTwiceWidth_eq n,wideTwiceWidth_pos n]

theorem wideWidthHeight_common_divisor (n : ℕ) (d : ℤ)
    (hp : d ∣ wideWidth n) (hq : d ∣ wideHeight n) : d ∣ 9 :=
  wideDimensions_common_divisor n (wideWidth n) d (wideTwiceWidth_eq n) hp hq

theorem wideWidth_ratio_lower (n : ℕ) :
    ((n : ℝ)+1)/2 < (wideWidth n : ℝ)/(wideHeight n : ℝ) := by
  have he : 2*(wideWidth n : ℝ) = (wideTwiceWidth n : ℝ) := by
    exact_mod_cast wideTwiceWidth_eq n
  have hq : (wideHeight n : ℝ) ≠ 0 := by exact_mod_cast (wideHeight_pos n).ne'
  calc
    ((n : ℝ)+1)/2 < (wideTwiceWidth n : ℝ)/(2*(wideHeight n : ℝ)) := wideRatio_lower n
    _ = (wideWidth n : ℝ)/(wideHeight n : ℝ) := by rw [← he]; field_simp [hq]

#print axioms widePair
#print axioms wideA
#print axioms wideB
#print axioms wideA_zero
#print axioms wideB_zero
#print axioms wideA_succ
#print axioms wideB_succ
#print axioms widePair_bounds
#print axioms wideA_pos
#print axioms wideB_nonneg
#print axioms wideB_lt_wideA
#print axioms wideA_growth
#print axioms wideA_lt_succ
#print axioms wideB_lt_succ
#print axioms wideDifference_lt_succ
#print axioms widePair_norm
#print axioms widePair_bezout
#print axioms widePair_common_divisor
#print axioms wideHeight
#print axioms wideTwiceWidth
#print axioms wideHeight_pos
#print axioms wideWidth_identityA
#print axioms wideWidth_identityB
#print axioms wideTwiceWidth_pos
#print axioms wideDimensions_common_divisor
#print axioms wideRatio_lower
#print axioms widePair_parity
#print axioms wideTwiceWidth_even
#print axioms wideWidth
#print axioms wideTwiceWidth_eq
#print axioms wideWidth_pos
#print axioms wideWidthHeight_common_divisor
#print axioms wideWidth_ratio_lower

end Theorie.Pavages
