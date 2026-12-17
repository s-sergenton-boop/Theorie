import Constructions.WideRectangleArithmetic

/-! # Sides and width identities for the wide-rectangle family -/
open scoped BigOperators
namespace Theorie.Pavages

abbrev wideQ (n : ℕ) : ℝ := (wideHeight n : ℝ)
abbrev wideP (n : ℕ) : ℝ := (wideWidth n : ℝ)
noncomputable def wideBottom (n i : ℕ) : ℝ :=
  (wideQ n - 3*((wideA i : ℝ)-(wideB i : ℝ)))/2
noncomputable def wideTop (n i : ℕ) : ℝ := wideQ n - wideBottom n i
noncomputable def wideConnector (i : ℕ) : ℝ := 3*(wideA i : ℝ)
noncomputable def widePrevious (i : ℕ) : ℝ := 3*(wideB i : ℝ)
noncomputable def wideLastBottom (n : ℕ) : ℝ := 2*(wideA n : ℝ)+(wideB n : ℝ)
noncomputable def wideLastTop (n : ℕ) : ℝ := 3*(wideA n : ℝ)
noncomputable def wideJoin (n : ℕ) : ℝ := (wideA n : ℝ)-(wideB n : ℝ)
noncomputable def wideLeft (n k : ℕ) : ℝ := ∑ i ∈ Finset.range k, wideBottom n i
noncomputable def wideRight (n k : ℕ) : ℝ := wideLeft n k + widePrevious k

theorem wideA_real_succ (i : ℕ) : (wideA (i+1) : ℝ) = 4*(wideA i : ℝ)-(wideB i : ℝ) := by
  exact_mod_cast wideA_succ i

theorem wideB_real_succ (i : ℕ) : (wideB (i+1) : ℝ) = (wideA i : ℝ) := by
  exact_mod_cast wideB_succ i

theorem wideQ_eq (n : ℕ) : wideQ n = 5*(wideA n : ℝ)+(wideB n : ℝ) := by
  exact_mod_cast (show wideHeight n = 5*wideA n+wideB n from rfl)

theorem wideP_pos (n : ℕ) : 0 < wideP n := by
  change (0 : ℝ) < (wideWidth n : ℝ)
  exact_mod_cast wideWidth_pos n

theorem wideQ_pos (n : ℕ) : 0 < wideQ n := by
  change (0 : ℝ) < (wideHeight n : ℝ)
  exact_mod_cast wideHeight_pos n

theorem wideConnector_pos (i : ℕ) : 0 < wideConnector i := by
  unfold wideConnector
  have h : (0 : ℝ) < (wideA i : ℝ) := by exact_mod_cast wideA_pos i
  positivity

theorem wideJoin_pos (n : ℕ) : 0 < wideJoin n := by
  unfold wideJoin
  have h : (wideB n : ℝ) < (wideA n : ℝ) := by exact_mod_cast wideB_lt_wideA n
  linarith

theorem wideConnector_mono : StrictMono wideConnector := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold wideConnector
  have h : (wideA i : ℝ) < (wideA (i+1) : ℝ) := by exact_mod_cast wideA_lt_succ i
  linarith

theorem widePrevious_succ (i : ℕ) : widePrevious (i+1) = wideConnector i := by
  unfold widePrevious wideConnector
  rw [wideB_real_succ]

theorem widePrevious_zero : widePrevious 0 = 0 := by simp [widePrevious]

theorem wideBottom_sub_succ (n i : ℕ) :
    wideBottom n i - wideBottom n (i+1) = wideConnector i := by
  unfold wideBottom wideConnector
  rw [wideA_real_succ,wideB_real_succ]
  ring

theorem wideBottom_anti (n : ℕ) : StrictAnti (wideBottom n) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  linarith [wideBottom_sub_succ n i,wideConnector_pos i]

theorem wideTop_mono (n : ℕ) : StrictMono (wideTop n) := by
  intro i j hij
  unfold wideTop
  linarith [wideBottom_anti n hij]

theorem wideTop_width (n i : ℕ) :
    wideTop n i = wideBottom n i + wideConnector i - widePrevious i := by
  unfold wideTop wideBottom wideConnector widePrevious
  ring

theorem wideBottom_end (n : ℕ) : wideBottom n n = widePrevious n + wideJoin n := by
  unfold wideBottom widePrevious wideJoin
  rw [wideQ_eq]
  ring

theorem wideLastBottom_eq (n : ℕ) : wideLastBottom n = wideBottom n n + wideJoin n := by
  rw [wideBottom_end]
  unfold wideLastBottom widePrevious wideJoin
  ring

theorem wideLastTop_eq (n : ℕ) : wideLastTop n = wideLastBottom n + wideJoin n := by
  unfold wideLastTop wideLastBottom wideJoin
  ring

theorem wideLastTop_height (n : ℕ) : wideLastTop n + wideLastBottom n = wideQ n := by
  unfold wideLastTop wideLastBottom
  rw [wideQ_eq]
  ring

theorem wideBottom_end_pos (n : ℕ) : 0 < wideBottom n n := by
  rw [wideBottom_end]
  have hb : (0 : ℝ) ≤ (wideB n : ℝ) := by exact_mod_cast wideB_nonneg n
  unfold widePrevious
  linarith [wideJoin_pos n]

theorem wideBottom_pos (n i : ℕ) (h : i ≤ n) : 0 < wideBottom n i :=
  lt_of_lt_of_le (wideBottom_end_pos n) ((wideBottom_anti n).antitone h)

theorem wideTop_zero (n : ℕ) : wideTop n 0 = wideBottom n 0 + 3 := by
  rw [wideTop_width,widePrevious_zero]
  norm_num [wideConnector]

theorem wideTop_pos (n i : ℕ) : 0 < wideTop n i := by
  have h := (wideTop_mono n).monotone (Nat.zero_le i)
  linarith [wideTop_zero n,wideBottom_pos n 0 (Nat.zero_le n)]

theorem wideLastBottom_pos (n : ℕ) : 0 < wideLastBottom n := by
  rw [wideLastBottom_eq]
  linarith [wideBottom_end_pos n,wideJoin_pos n]

theorem wideLastTop_pos (n : ℕ) : 0 < wideLastTop n := by
  rw [wideLastTop_eq]
  linarith [wideLastBottom_pos n,wideJoin_pos n]

/-- The strict gaps between the groups of side lengths. n=k+2 corresponds to φ_{k+3}. -/
theorem wideBoundary_gaps (k : ℕ) :
    wideConnector k < wideJoin (k+2) ∧
    wideJoin (k+2) < wideConnector (k+1) ∧
    wideConnector (k+1) < wideBottom (k+2) (k+2) ∧
    wideBottom (k+2) (k+2) < wideLastBottom (k+2) ∧
    wideLastBottom (k+2) < wideBottom (k+2) (k+1) ∧
    wideTop (k+2) (k+1) < wideLastTop (k+2) ∧
    wideLastTop (k+2) < wideQ (k+2) := by
  have hA : (0 : ℝ) < (wideA k : ℝ) := by exact_mod_cast wideA_pos k
  have hB : 3*(wideA k : ℝ) < (wideA (k+1) : ℝ) := by exact_mod_cast wideA_growth k
  -- A direct expansion in the two preceding recurrence terms proves every gap.
  simp only [wideTop,wideBottom,wideConnector,wideJoin,wideLastTop,wideLastBottom,
    wideQ_eq,wideA_real_succ (k+1),wideB_real_succ (k+1),wideB_real_succ k]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem wideBottom_integral (n i : ℕ) : ∃ z : ℤ, wideBottom n i = (z : ℝ) := by
  obtain ⟨hA,hB⟩ := widePair_parity n
  obtain ⟨hC,hD⟩ := widePair_parity i
  let u : ℤ := wideHeight n - 3*(wideA i-wideB i)
  have hu : u % 2 = 0 := by
    dsimp [u,wideHeight]
    omega
  have hz : 2*(u/2) = u := by omega
  have hzR : 2*((u/2 : ℤ) : ℝ) = (u : ℝ) := by exact_mod_cast hz
  refine ⟨u/2,?_⟩
  unfold wideBottom
  have h : (u : ℝ) = wideQ n - 3*((wideA i : ℝ)-(wideB i : ℝ)) := by
    dsimp [u]
    push_cast
    rfl
  rw [← h]
  linarith

theorem wideTop_integral (n i : ℕ) : ∃ z : ℤ, wideTop n i = (z : ℝ) := by
  obtain ⟨z,hz⟩ := wideBottom_integral n i
  refine ⟨wideHeight n-z,?_⟩
  unfold wideTop
  rw [hz]
  push_cast
  rfl

theorem wideLeft_zero (n : ℕ) : wideLeft n 0 = 0 := by simp [wideLeft]

theorem wideLeft_succ (n i : ℕ) : wideLeft n (i+1) = wideLeft n i + wideBottom n i := by
  simp only [wideLeft,Finset.sum_range_succ]

theorem wideRight_zero (n : ℕ) : wideRight n 0 = 0 := by
  simp [wideRight,wideLeft_zero,widePrevious_zero]

theorem wideRight_succ (n i : ℕ) : wideRight n (i+1) = wideRight n i + wideTop n i := by
  unfold wideRight
  rw [wideLeft_succ,widePrevious_succ,wideTop_width]
  ring

theorem wideRight_end (n : ℕ) : wideRight n n + wideJoin n = wideLeft n (n+1) := by
  rw [wideLeft_succ,wideBottom_end]
  unfold wideRight
  ring

theorem wideLeft_twice (n k : ℕ) :
    2*wideLeft n k = (k : ℝ)*wideQ n - widePrevious k := by
  induction k with
  | zero => simp [wideLeft_zero,widePrevious_zero]
  | succ k ih =>
    rw [wideLeft_succ,widePrevious_succ,Nat.cast_succ]
    unfold wideBottom
    have h : wideConnector k - widePrevious k = 3*((wideA k : ℝ)-(wideB k : ℝ)) := by
      unfold wideConnector widePrevious
      ring
    linarith

theorem wideWidth_sum (n : ℕ) : wideLeft n (n+1) + wideLastBottom n = wideP n := by
  have h := wideLeft_twice n (n+1)
  rw [widePrevious_succ,Nat.cast_succ] at h
  have hp : 2*wideP n = ((n : ℝ)+1)*wideQ n + (wideA n : ℝ)+2*(wideB n : ℝ) := by
    change 2*(wideWidth n : ℝ) = ((n : ℝ)+1)*(wideHeight n : ℝ)+(wideA n : ℝ)+2*(wideB n : ℝ)
    have he : 2*(wideWidth n : ℝ) = (wideTwiceWidth n : ℝ) := by
      exact_mod_cast wideTwiceWidth_eq n
    rw [he]
    unfold wideTwiceWidth
    push_cast
    ring
  simp only [wideLastBottom,wideConnector] at h ⊢
  linarith

#print axioms wideQ
#print axioms wideP
#print axioms wideBottom
#print axioms wideTop
#print axioms wideConnector
#print axioms widePrevious
#print axioms wideLastBottom
#print axioms wideLastTop
#print axioms wideJoin
#print axioms wideLeft
#print axioms wideRight
#print axioms wideA_real_succ
#print axioms wideB_real_succ
#print axioms wideQ_eq
#print axioms wideP_pos
#print axioms wideQ_pos
#print axioms wideConnector_pos
#print axioms wideJoin_pos
#print axioms wideConnector_mono
#print axioms widePrevious_succ
#print axioms widePrevious_zero
#print axioms wideBottom_sub_succ
#print axioms wideBottom_anti
#print axioms wideTop_mono
#print axioms wideTop_width
#print axioms wideBottom_end
#print axioms wideLastBottom_eq
#print axioms wideLastTop_eq
#print axioms wideLastTop_height
#print axioms wideBottom_end_pos
#print axioms wideBottom_pos
#print axioms wideTop_zero
#print axioms wideTop_pos
#print axioms wideLastBottom_pos
#print axioms wideLastTop_pos
#print axioms wideBoundary_gaps
#print axioms wideBottom_integral
#print axioms wideTop_integral
#print axioms wideLeft_zero
#print axioms wideLeft_succ
#print axioms wideRight_zero
#print axioms wideRight_succ
#print axioms wideRight_end
#print axioms wideLeft_twice
#print axioms wideWidth_sum
end Theorie.Pavages
