import Constructions.WideRectangleLayout

/-! # Perfection and integrality of the wide family, for index n≥2. -/
namespace Theorie.Pavages

theorem wideGroup_bounds (k : ℕ) (i : Fin (k+2)) :
    wideConnector i < wideBottom (k+2) (k+2) ∧
    wideLastBottom (k+2) < wideBottom (k+2) i ∧
    wideBottom (k+2) i < wideTop (k+2) 0 ∧
    wideTop (k+2) i < wideLastTop (k+2) ∧
    wideTop (k+2) 0 ≤ wideTop (k+2) i := by
  obtain ⟨_,_,h₁,_,h₂,h₃,_⟩ := wideBoundary_gaps k
  have hi' := i.isLt
  have hi : i.val ≤ k+1 := by omega
  refine ⟨lt_of_le_of_lt (wideConnector_mono.monotone hi) h₁,
    lt_of_lt_of_le h₂ ((wideBottom_anti (k+2)).antitone hi),?_,
    lt_of_le_of_lt ((wideTop_mono (k+2)).monotone hi) h₃,
    (wideTop_mono (k+2)).monotone (Nat.zero_le _)⟩
  have h := (wideBottom_anti (k+2)).antitone (Nat.zero_le i.val)
  linarith [wideTop_zero (k+2)]

theorem wideConnector_ne_join (k : ℕ) (i : Fin (k+2)) :
    wideConnector i ≠ wideJoin (k+2) := by
  obtain ⟨h₁,h₂,_⟩ := wideBoundary_gaps k
  have hi' := i.isLt
  by_cases hi : i.val = k+1
  · change wideConnector i.val ≠ _
    rw [hi]
    exact ne_of_gt h₂
  · have h : i.val ≤ k := by omega
    exact ne_of_lt (lt_of_le_of_lt (wideConnector_mono.monotone h) h₁)

/-- The families of bottom, top and joining pieces have distinct sides. -/
theorem wideSquare_side_injective (k : ℕ) :
    Function.Injective (fun a : WidePiece (k+2) => (wideSquare (k+2) a).side) := by
  intro a b h
  obtain ⟨hg₁,hg₂,hg₃,hg₄,hg₅,hg₆,hg₇⟩ := wideBoundary_gaps k
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := wideGroup_bounds k (⟨k+1,by omega⟩ : Fin (k+2))
  rcases a with ⟨i,u⟩ | u <;> rcases b with ⟨j,v⟩ | v
  · obtain ⟨hi₁,hi₂,hi₃,hi₄,hi₅⟩ := wideGroup_bounds k i
    obtain ⟨hj₁,hj₂,hj₃,hj₄,hj₅⟩ := wideGroup_bounds k j
    fin_cases u <;> fin_cases v
    · change wideBottom (k+2) i = wideBottom (k+2) j at h
      have hij : i = j := Fin.ext ((wideBottom_anti (k+2)).injective h)
      subst j
      rfl
    · change wideBottom (k+2) i = wideTop (k+2) j at h
      exfalso
      linarith
    · change wideBottom (k+2) i = wideConnector j at h
      exfalso
      linarith
    · change wideTop (k+2) i = wideBottom (k+2) j at h
      exfalso
      linarith
    · change wideTop (k+2) i = wideTop (k+2) j at h
      have hij : i = j := Fin.ext ((wideTop_mono (k+2)).injective h)
      subst j
      rfl
    · change wideTop (k+2) i = wideConnector j at h
      exfalso
      linarith
    · change wideConnector i = wideBottom (k+2) j at h
      exfalso
      linarith
    · change wideConnector i = wideTop (k+2) j at h
      exfalso
      linarith
    · change wideConnector i = wideConnector j at h
      have hij : i = j := Fin.ext (wideConnector_mono.injective h)
      subst j
      rfl
  · obtain ⟨hi₁,hi₂,hi₃,hi₄,hi₅⟩ := wideGroup_bounds k i
    fin_cases u <;> fin_cases v
    · change wideBottom (k+2) i = wideBottom (k+2) (k+2) at h
      exfalso
      linarith
    · change wideBottom (k+2) i = wideLastBottom (k+2) at h
      exfalso
      linarith
    · change wideBottom (k+2) i = wideJoin (k+2) at h
      exfalso
      linarith
    · change wideBottom (k+2) i = wideLastTop (k+2) at h
      exfalso
      linarith
    · change wideTop (k+2) i = wideBottom (k+2) (k+2) at h
      exfalso
      linarith
    · change wideTop (k+2) i = wideLastBottom (k+2) at h
      exfalso
      linarith
    · change wideTop (k+2) i = wideJoin (k+2) at h
      exfalso
      linarith
    · change wideTop (k+2) i = wideLastTop (k+2) at h
      exfalso
      linarith
    · change wideConnector i = wideBottom (k+2) (k+2) at h
      exfalso
      linarith
    · change wideConnector i = wideLastBottom (k+2) at h
      exfalso
      linarith
    · change wideConnector i = wideJoin (k+2) at h
      exact False.elim (wideConnector_ne_join k i h)
    · change wideConnector i = wideLastTop (k+2) at h
      exfalso
      linarith
  · obtain ⟨hj₁,hj₂,hj₃,hj₄,hj₅⟩ := wideGroup_bounds k j
    fin_cases u <;> fin_cases v
    · change wideBottom (k+2) (k+2) = wideBottom (k+2) j at h
      exfalso
      linarith
    · change wideBottom (k+2) (k+2) = wideTop (k+2) j at h
      exfalso
      linarith
    · change wideBottom (k+2) (k+2) = wideConnector j at h
      exfalso
      linarith
    · change wideLastBottom (k+2) = wideBottom (k+2) j at h
      exfalso
      linarith
    · change wideLastBottom (k+2) = wideTop (k+2) j at h
      exfalso
      linarith
    · change wideLastBottom (k+2) = wideConnector j at h
      exfalso
      linarith
    · change wideJoin (k+2) = wideBottom (k+2) j at h
      exfalso
      linarith
    · change wideJoin (k+2) = wideTop (k+2) j at h
      exfalso
      linarith
    · change wideJoin (k+2) = wideConnector j at h
      exact False.elim (wideConnector_ne_join k j h.symm)
    · change wideLastTop (k+2) = wideBottom (k+2) j at h
      exfalso
      linarith
    · change wideLastTop (k+2) = wideTop (k+2) j at h
      exfalso
      linarith
    · change wideLastTop (k+2) = wideConnector j at h
      exfalso
      linarith
  · fin_cases u <;> fin_cases v
    · change wideBottom (k+2) (k+2) = wideBottom (k+2) (k+2) at h
      rfl
    · change wideBottom (k+2) (k+2) = wideLastBottom (k+2) at h
      exfalso
      linarith
    · change wideBottom (k+2) (k+2) = wideJoin (k+2) at h
      exfalso
      linarith
    · change wideBottom (k+2) (k+2) = wideLastTop (k+2) at h
      exfalso
      linarith
    · change wideLastBottom (k+2) = wideBottom (k+2) (k+2) at h
      exfalso
      linarith
    · change wideLastBottom (k+2) = wideLastBottom (k+2) at h
      rfl
    · change wideLastBottom (k+2) = wideJoin (k+2) at h
      exfalso
      linarith
    · change wideLastBottom (k+2) = wideLastTop (k+2) at h
      exfalso
      linarith
    · change wideJoin (k+2) = wideBottom (k+2) (k+2) at h
      exfalso
      linarith
    · change wideJoin (k+2) = wideLastBottom (k+2) at h
      exfalso
      linarith
    · change wideJoin (k+2) = wideJoin (k+2) at h
      rfl
    · change wideJoin (k+2) = wideLastTop (k+2) at h
      exfalso
      linarith
    · change wideLastTop (k+2) = wideBottom (k+2) (k+2) at h
      exfalso
      linarith
    · change wideLastTop (k+2) = wideLastBottom (k+2) at h
      exfalso
      linarith
    · change wideLastTop (k+2) = wideJoin (k+2) at h
      exfalso
      linarith
    · change wideLastTop (k+2) = wideLastTop (k+2) at h
      rfl

theorem wideSquare_side_lt_height (k : ℕ) (a : WidePiece (k+2)) :
    (wideSquare (k+2) a).side < wideQ (k+2) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := wideBoundary_gaps k
  obtain ⟨g₁,g₂,g₃,g₄,g₅⟩ := wideGroup_bounds k (⟨k+1,by omega⟩ : Fin (k+2))
  rcases a with ⟨i,u⟩ | u
  · obtain ⟨hi₁,hi₂,hi₃,hi₄,hi₅⟩ := wideGroup_bounds k i
    fin_cases u
    · change wideBottom (k+2) i < _
      linarith
    · change wideTop (k+2) i < _
      linarith
    · change wideConnector i < _
      linarith
  · fin_cases u
    · change wideBottom (k+2) (k+2) < _
      linarith
    · change wideLastBottom (k+2) < _
      linarith
    · change wideJoin (k+2) < _
      linarith
    · change wideLastTop (k+2) < _
      exact h₇

theorem wideSquare_side_integral (n : ℕ) (a : WidePiece n) :
    ∃ z : ℤ, (wideSquare n a).side = (z : ℝ) := by
  rcases a with ⟨i,u⟩ | u
  · fin_cases u
    · exact wideBottom_integral n i
    · exact wideTop_integral n i
    · refine ⟨3*wideA i,?_⟩
      change wideConnector i = _
      simp [wideConnector]
  · fin_cases u
    · exact wideBottom_integral n n
    · refine ⟨2*wideA n+wideB n,?_⟩
      change wideLastBottom n = _
      simp [wideLastBottom]
    · refine ⟨wideA n-wideB n,?_⟩
      change wideJoin n = _
      simp [wideJoin]
    · refine ⟨3*wideA n,?_⟩
      change wideLastTop n = _
      simp [wideLastTop]

theorem wideTiling_perfect (k : ℕ) : (wideTiling (k+2)).IsPerfect := by
  intro i j h
  apply (widePieceEquiv (k+2)).injective
  apply wideSquare_side_injective k
  exact h

theorem wideTiling_integral_sides (n : ℕ) (i : Fin (3*n+4)) :
    ∃ z : ℤ, ((wideTiling n).tile i).side = (z : ℝ) :=
  wideSquare_side_integral n (widePieceEquiv n i)

theorem wideTiling_sides_below_height (k : ℕ) (i : Fin (3*(k+2)+4)) :
    ((wideTiling (k+2)).tile i).side < wideQ (k+2) :=
  wideSquare_side_lt_height k (widePieceEquiv (k+2) i)

/-- A perfect wide rectangle with integral sides, arbitrarily large aspect, and small gcd. -/
theorem exists_integral_perfect_wide_rectangle (M : ℝ) :
    ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ M < (p : ℝ)/(q : ℝ) ∧
      (∀ d : ℤ, d ∣ p → d ∣ q → d ∣ 9) ∧
      ∃ N : ℕ, ∃ T : Tiling (p : ℝ) (q : ℝ) N,
        T.IsPerfect ∧ 1 < N ∧ ∀ i, ∃ z : ℤ, 0 < z ∧ z < q ∧ (T.tile i).side = (z : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*M)
  let n := k+2
  have hratio : M < wideP n / wideQ n := by
    have hl := wideWidth_ratio_lower n
    dsimp [n] at *
    push_cast at hl
    linarith
  refine ⟨wideWidth n,wideHeight n,wideWidth_pos n,wideHeight_pos n,hratio,
    fun d hp hq => wideWidthHeight_common_divisor n d hp hq,3*n+4,wideTiling n,wideTiling_perfect k,by omega,?_⟩
  intro i
  obtain ⟨z,hz⟩ := wideTiling_integral_sides n i
  refine ⟨z,?_,?_,hz⟩
  · have hp := ((wideTiling n).tile i).side_pos
    rw [hz] at hp
    exact_mod_cast hp
  · have h := wideTiling_sides_below_height k i
    change ((wideTiling n).tile i).side < (wideHeight n : ℝ) at h
    rw [hz] at h
    exact_mod_cast h

#print axioms wideGroup_bounds
#print axioms wideConnector_ne_join
#print axioms wideSquare_side_injective
#print axioms wideSquare_side_lt_height
#print axioms wideSquare_side_integral
#print axioms wideTiling_perfect
#print axioms wideTiling_integral_sides
#print axioms wideTiling_sides_below_height
#print axioms exists_integral_perfect_wide_rectangle
end Theorie.Pavages
