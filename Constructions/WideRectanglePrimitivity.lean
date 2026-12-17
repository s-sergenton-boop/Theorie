import Constructions.WideRectangleStructure
import Mathlib.Tactic.FinCases

/-! # Exact primitive criterion for the wide family -/

namespace Theorie.Pavages

theorem wideBottom_multiple_three (n i : ℕ) (h : (3 : ℤ) ∣ wideHeight n) :
    ∃ z : ℤ, wideBottom n i = 3 * (z : ℝ) := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨z,hz⟩ := wideBottom_integral n i
  have hQ : wideQ n = 3*(q : ℝ) := by exact_mod_cast hq
  have hr : 2*(z : ℝ) = 3*((q-wideA i+wideB i : ℤ) : ℝ) := by
    unfold wideBottom at hz
    rw [hQ] at hz
    push_cast
    linarith
  have hi : 2*z = 3*(q-wideA i+wideB i) := by exact_mod_cast hr
  refine ⟨z-(q-wideA i+wideB i), ?_⟩
  rw [hz]
  exact_mod_cast (show z = 3*(z-(q-wideA i+wideB i)) by omega)

theorem wideSquare_multiple_three (n : ℕ) (h : (3 : ℤ) ∣ wideA n-wideB n)
    (a : WidePiece n) : ∃ z : ℤ, (wideSquare n a).side = 3*(z : ℝ) := by
  obtain ⟨q,hq⟩ := h
  have hH : wideHeight n = 3*(2*wideA n-q) := by
    unfold wideHeight
    omega
  have hQ : wideQ n = 3*((2*wideA n-q : ℤ) : ℝ) := by exact_mod_cast hH
  have hj : (wideA n : ℝ)-(wideB n : ℝ) = 3*(q : ℝ) := by exact_mod_cast hq
  rcases a with ⟨i,j⟩ | j
  · fin_cases j
    · change ∃ z : ℤ, wideBottom n i = 3*(z : ℝ)
      exact wideBottom_multiple_three n i ⟨_,hH⟩
    · change ∃ z : ℤ, wideTop n i = 3*(z : ℝ)
      obtain ⟨b,hb⟩ := wideBottom_multiple_three n i ⟨_,hH⟩
      refine ⟨2*wideA n-q-b, ?_⟩
      unfold wideTop
      rw [hQ,hb]
      push_cast
      ring
    · exact ⟨wideA i, rfl⟩
  · fin_cases j
    · change ∃ z : ℤ, wideBottom n n = 3*(z : ℝ)
      exact wideBottom_multiple_three n n ⟨_,hH⟩
    · refine ⟨wideA n-q, ?_⟩
      change wideLastBottom n = _
      unfold wideLastBottom
      push_cast
      linarith
    · exact ⟨q,hj⟩
    · exact ⟨wideA n,rfl⟩

theorem wideTiling_not_primitive_of_join (n : ℕ) (h : (3 : ℤ) ∣ wideA n-wideB n) :
    ¬ (wideTiling n).IsPrimitive := by
  rintro ⟨a,ha,hg⟩
  have hd : 3 ∣ Finset.univ.gcd a := by
    apply Finset.dvd_gcd
    intro i _
    obtain ⟨z,hz⟩ := wideSquare_multiple_three n h (widePieceEquiv n i)
    have he : (a i : ℤ) = 3*z := by
      have hr : (a i : ℝ) = 3*(z : ℝ) := by
        rw [← ha i, wideTiling_tile]
        exact hz
      exact_mod_cast hr
    have hz0 : 0 ≤ z := by omega
    refine ⟨z.toNat, ?_⟩
    have hc : (a i : ℤ) = 3*((z.toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hz0]
      exact he
    exact_mod_cast hc
  rw [hg] at hd
  norm_num at hd

theorem wideTiling_primitive_iff_join (n : ℕ) (hn : 0 < n) :
    (wideTiling n).IsPrimitive ↔ ¬ (3 : ℤ) ∣ wideA n-wideB n := by
  exact ⟨fun hp hd => wideTiling_not_primitive_of_join n hd hp,
    wideTiling_primitive_of_join n hn⟩

/-- The third iterate of the recurrence matrix. -/
theorem wideA_three_succ (n : ℕ) : wideA (n+3) = 56*wideA n-15*wideB n := by
  change wideA ((n+1+1)+1) = _
  simp only [wideA_succ,wideB_succ]
  ring

theorem wideB_three_succ (n : ℕ) : wideB (n+3) = 15*wideA n-4*wideB n := by
  change wideB ((n+1+1)+1) = _
  simp only [wideA_succ,wideB_succ]
  ring

theorem wideJoin_three_period (n : ℕ) :
    ((3 : ℤ) ∣ wideA (n+3)-wideB (n+3)) ↔ (3 : ℤ) ∣ wideA n-wideB n := by
  rw [wideA_three_succ,wideB_three_succ]
  constructor <;> rintro ⟨q,hq⟩ <;>
    exact ⟨14*wideA n-4*wideB n-q, by omega⟩

theorem wideJoin_dvd_three_iff (n : ℕ) : (3 : ℤ) ∣ wideA n-wideB n ↔ n%3 = 1 := by
  have aux (m : ℕ) : ∀ r : Fin 3,
      ((3 : ℤ) ∣ wideA (3*m+r.val)-wideB (3*m+r.val)) ↔ r.val = 1 := by
    induction m with
    | zero =>
      intro r
      fin_cases r <;> decide
    | succ m ih =>
      intro r
      have h : 3*(m+1)+r.val = (3*m+r.val)+3 := by omega
      rw [h,wideJoin_three_period]
      exact ih r
  let r : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
  have h : 3*(n/3)+r.val = n := by dsimp [r]; omega
  have he := aux (n/3) r
  rw [h] at he
  exact he

theorem wideTiling_primitive_iff_index (n : ℕ) (hn : 0 < n) :
    (wideTiling n).IsPrimitive ↔ n%3 ≠ 1 := by
  rw [wideTiling_primitive_iff_join n hn,wideJoin_dvd_three_iff]

#print axioms Theorie.Pavages.wideBottom_multiple_three
#print axioms Theorie.Pavages.wideSquare_multiple_three
#print axioms Theorie.Pavages.wideTiling_not_primitive_of_join
#print axioms Theorie.Pavages.wideTiling_primitive_iff_join
#print axioms Theorie.Pavages.wideA_three_succ
#print axioms Theorie.Pavages.wideB_three_succ
#print axioms Theorie.Pavages.wideJoin_three_period
#print axioms Theorie.Pavages.wideJoin_dvd_three_iff
#print axioms Theorie.Pavages.wideTiling_primitive_iff_index

end Theorie.Pavages
