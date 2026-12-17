import Constructions.RotorArithmetic
import Mathlib.Algebra.Polynomial.Roots

/-! # Finite avoidance for the normalized rotor-stator size model. -/
namespace Theorie.Pavages
open scoped BigOperators
open Polynomial

noncomputable def rotorFixedPolynomial (i : Fin 15) : Polynomial ℝ :=
  ![C 14*X^2+C 21*X+C 7,
    C 5*X^2+C 14*X+C 11,
    C 5*X^2+C 13*X+C 7,
    C 5*X^2+C 4*X-C 1,
    C 5*X^2+C 3*X-C 5,
    C 3*X^2+C 17*X+C 20,
    C 3*X^2+C 13*X+C 11,
    C 3*X^2+C 7*X+C 1,
    C 3*X^2+C 6*X+C 4,
    C 3*X^2-C 6,
    C 2*X^2+C 9*X+C 4,
    C 2*X^2+C 8*X+C 7,
    C 2*X^2+C 4*X+C 5,
    C 2*X^2-C 4,
    C 2*X^2-C 4*X-C 6] i

noncomputable def rotorDenPolynomial : Polynomial ℝ := C 19*X^2+C 47*X+C 31

theorem rotorFixedPolynomial_eval (t : ℝ) (i : Fin 15) :
    (rotorFixedPolynomial i).eval t = rotorFixedSide t i := by
  fin_cases i <;> simp [rotorFixedPolynomial,rotorFixedSide]

theorem rotorDenPolynomial_eval (t : ℝ) : rotorDenPolynomial.eval t = rotorSide t := by
  simp [rotorDenPolynomial,rotorSide]

/-- The fixed normalized lengths are nonconstant: the evaluations at 0 and 1 already separate them. -/
theorem rotorDifferencePolynomial_ne_zero (i : Fin 15) (r : ℝ) :
    rotorFixedPolynomial i-C r*rotorDenPolynomial ≠ 0 := by
  intro h
  have h0 := congrArg (fun P : Polynomial ℝ => P.eval 0) h
  have h1 := congrArg (fun P : Polynomial ℝ => P.eval 1) h
  change (rotorFixedPolynomial i-C r*rotorDenPolynomial).eval 0 = (0 : Polynomial ℝ).eval 0 at h0
  change (rotorFixedPolynomial i-C r*rotorDenPolynomial).eval 1 = (0 : Polynomial ℝ).eval 1 at h1
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,rotorFixedPolynomial_eval,
    rotorDenPolynomial_eval,Polynomial.eval_zero] at h0 h1
  fin_cases i <;> norm_num [rotorFixedSide,rotorSide] at h0 h1 <;> linarith

theorem rotorFixed_avoid_bound (i : Fin 15) (r : ℝ) :
    ∃ B : ℝ, ∀ t, B < t → rotorFixedSide t i / rotorSide t ≠ r := by
  let P := rotorFixedPolynomial i-C r*rotorDenPolynomial
  obtain ⟨B,hB⟩ := Polynomial.exists_max_root P (rotorDifferencePolynomial_ne_zero i r)
  refine ⟨max 180 B,?_⟩
  intro t ht he
  have ht' : 180 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hr : P.IsRoot t := by
    change (rotorFixedPolynomial i-C r*rotorDenPolynomial).eval t=0
    rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,rotorFixedPolynomial_eval,rotorDenPolynomial_eval]
    exact sub_eq_zero.mpr ((div_eq_iff (rotorSide_pos ht').ne').mp he)
  exact (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) ht)) (hB t hr)

theorem rotorFixed_avoid_all_indices (r : ℝ) :
    ∃ B : ℝ, ∀ t, B < t → ∀ i : Fin 15, rotorFixedSide t i / rotorSide t ≠ r := by
  classical
  choose b hb using fun i : Fin 15 => rotorFixed_avoid_bound i r
  let B := ∑ i : Fin 15, max 0 (b i)
  refine ⟨B,?_⟩
  intro t ht i
  have hi : max 0 (b i) ≤ B := Finset.single_le_sum (fun j _ => le_max_left 0 (b j)) (Finset.mem_univ i)
  exact hb i t (lt_of_le_of_lt (le_trans (le_max_right 0 (b i)) hi) ht)

/-- One threshold simultaneously handles the fixed sizes and every positive forbidden size. -/
theorem rotor_avoidance_threshold (F : Finset ℝ) :
    ∃ B : ℝ, 180 ≤ B ∧ ∀ t, B < t →
      (∀ r ∈ F, ∀ i : Fin 15, rotorFixedSide t i / rotorSide t ≠ r) ∧
      (∀ r ∈ F, 0 < r → 1/r < t) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨180,le_rfl,by simp⟩
  | @insert r F hr ih =>
    obtain ⟨B,hB,hF⟩ := ih
    obtain ⟨C,hC⟩ := rotorFixed_avoid_all_indices r
    let M := max B (max C (1/r))
    have hBM : B ≤ M := le_max_left _ _
    have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hrM : 1/r ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨M,le_trans hB hBM,?_⟩
    intro t ht
    obtain ⟨hf,hs⟩ := hF t (lt_of_le_of_lt hBM ht)
    constructor
    · intro z hz i
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hC t (lt_of_le_of_lt hCM ht) i
      · exact hf z hz i
    · intro z hz hzpos
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact lt_of_le_of_lt hrM ht
      · exact hs z hz hzpos

/-- A normalized inserted size is smaller than any prescribed positive length for sufficiently large t. -/
theorem rotor_normalized_insert_lt {t r s : ℝ} (ht : 180 < t) (hr : 0 < r)
    (htr : 1/r < t) (i : Fin 6) (hs : s < rotorMultiplier t i) : s/rotorSide t < r := by
  have hrt : 1 < t*r := (div_lt_iff₀ hr).mp htr
  have hD : 19*t^2 < rotorSide t := by unfold rotorSide; linarith
  have h1 := mul_lt_mul_of_pos_right hD hr
  have h2 := mul_lt_mul_of_pos_left hrt (show 0 < 19*t by linarith)
  have hm := rotorMultiplier_le ht i
  apply (div_lt_iff₀ (rotorSide_pos ht)).mpr
  nlinarith

#print axioms rotorFixedPolynomial
#print axioms rotorDenPolynomial
#print axioms rotorFixedPolynomial_eval
#print axioms rotorDenPolynomial_eval
#print axioms rotorDifferencePolynomial_ne_zero
#print axioms rotorFixed_avoid_bound
#print axioms rotorFixed_avoid_all_indices
#print axioms rotor_avoidance_threshold
#print axioms rotor_normalized_insert_lt
end Theorie.Pavages
