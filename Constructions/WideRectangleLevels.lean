import Constructions.WideRectangleStructure
import Interfaces.LevelPresentation
import Mathlib.Tactic.FinCases

/-! # Horizontal presentation of the wide family
The three special labels are bottom, top, and last bottom; the other labels are
the n+1 staircase heights.  No assertion about closed components is made. -/

namespace Theorie.Pavages

abbrev WideHVertex (n : ℕ) := Fin 3 ⊕ Fin (n+1)

noncomputable def wideHHeight (n : ℕ) : WideHVertex n → ℝ :=
  Sum.elim ![0, wideQ n, wideLastBottom n] (fun i => wideBottom n i)

def wideHTail (n : ℕ) : WidePiece n → WideHVertex n :=
  Sum.elim (fun a => if a.2 = 1 then Sum.inl 1 else Sum.inr a.1.castSucc)
    (fun j => if j = 0 then Sum.inr (Fin.last n) else if j = 3 then Sum.inl 1 else Sum.inl 2)

def wideHHead (n : ℕ) : WidePiece n → WideHVertex n :=
  Sum.elim (fun a => if a.2 = 0 then Sum.inl 0 else if a.2 = 1 then Sum.inr a.1.castSucc
    else Sum.inr a.1.succ)
    (fun j => if j = 2 then Sum.inr (Fin.last n) else if j = 3 then Sum.inl 2 else Sum.inl 0)

noncomputable def wideHNetwork (n : ℕ) : Theorie.Reseaux.Network (WideHVertex n) (Fin (3*n+4)) :=
  ⟨fun i => wideHTail n (widePieceEquiv n i), fun i => wideHHead n (widePieceEquiv n i)⟩

theorem wideHTail_height (n : ℕ) (a : WidePiece n) :
    wideHHeight n (wideHTail n a) = (wideSquare n a).y + (wideSquare n a).side := by
  rcases a with ⟨i,j⟩ | j
  · fin_cases j
    · change wideBottom n i = 0 + wideBottom n i
      ring
    · change wideQ n = wideBottom n i + wideTop n i
      unfold wideTop
      ring
    · change wideBottom n i = wideBottom n (i.val+1) + wideConnector i
      linarith [wideBottom_sub_succ n i]
  · fin_cases j
    · change wideBottom n n = 0 + wideBottom n n
      ring
    · change wideLastBottom n = 0 + wideLastBottom n
      ring
    · change wideLastBottom n = wideBottom n n + wideJoin n
      exact wideLastBottom_eq n
    · change wideQ n = wideLastBottom n + wideLastTop n
      linarith [wideLastTop_height n]

theorem wideHHead_height (n : ℕ) (a : WidePiece n) :
    wideHHeight n (wideHHead n a) = (wideSquare n a).y := by
  rcases a with ⟨i,j⟩ | j
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl

theorem wideHStep_pos (n : ℕ) (i : Fin (n+1)) : 0 < wideBottom n i :=
  wideBottom_pos n i (by have hi := i.isLt; omega)

theorem wideHStep_lt_height (n : ℕ) (i : Fin (n+1)) : wideBottom n i < wideQ n := by
  have h := wideTop_pos n i
  unfold wideTop at h
  linarith

theorem wideHLast_lt_height (n : ℕ) : wideLastBottom n < wideQ n := by
  linarith [wideLastTop_height n, wideLastTop_pos n]

theorem wideHStep_ne_last (k : ℕ) (i : Fin (k+2+1)) :
    wideBottom (k+2) i ≠ wideLastBottom (k+2) := by
  by_cases h : i.val = k+2
  · rw [h]
    exact ne_of_lt (wideBoundary_gaps k).2.2.2.1
  · have hi : i.val ≤ k+1 := by have hi := i.isLt; omega
    exact ne_of_gt (lt_of_lt_of_le (wideBoundary_gaps k).2.2.2.2.1
      ((wideBottom_anti (k+2)).antitone hi))

theorem wideHHeight_injective (k : ℕ) : Function.Injective (wideHHeight (k+2)) := by
  intro v w h
  rcases v with v | v <;> rcases w with w | w
  · fin_cases v <;> fin_cases w
    · rfl
    · change (0 : ℝ) = wideQ (k+2) at h
      exact False.elim ((wideQ_pos (k+2)).ne' h.symm)
    · change (0 : ℝ) = wideLastBottom (k+2) at h
      exact False.elim ((wideLastBottom_pos (k+2)).ne' h.symm)
    · change wideQ (k+2) = 0 at h
      exact False.elim ((wideQ_pos (k+2)).ne' h)
    · rfl
    · change wideQ (k+2) = wideLastBottom (k+2) at h
      exact False.elim ((wideHLast_lt_height (k+2)).ne h.symm)
    · change wideLastBottom (k+2) = 0 at h
      exact False.elim ((wideLastBottom_pos (k+2)).ne' h)
    · change wideLastBottom (k+2) = wideQ (k+2) at h
      exact False.elim ((wideHLast_lt_height (k+2)).ne h)
    · rfl
  · fin_cases v
    · change (0 : ℝ) = wideBottom (k+2) w at h
      exact False.elim ((wideHStep_pos (k+2) w).ne' h.symm)
    · change wideQ (k+2) = wideBottom (k+2) w at h
      exact False.elim ((wideHStep_lt_height (k+2) w).ne h.symm)
    · change wideLastBottom (k+2) = wideBottom (k+2) w at h
      exact False.elim (wideHStep_ne_last k w h.symm)
  · fin_cases w
    · change wideBottom (k+2) v = 0 at h
      exact False.elim ((wideHStep_pos (k+2) v).ne' h)
    · change wideBottom (k+2) v = wideQ (k+2) at h
      exact False.elim ((wideHStep_lt_height (k+2) v).ne h)
    · change wideBottom (k+2) v = wideLastBottom (k+2) at h
      exact False.elim (wideHStep_ne_last k v h)
  · change wideBottom (k+2) v.val = wideBottom (k+2) w.val at h
    exact congrArg Sum.inr (Fin.ext ((wideBottom_anti (k+2)).injective h))

theorem wideH_has_tail (n : ℕ) (v : WideHVertex n)
    (hb : v ≠ Sum.inl 0) (ht : v ≠ Sum.inl 1) : ∃ a : WidePiece n, wideHTail n a = v := by
  rcases v with v | v
  · fin_cases v
    · exact (hb rfl).elim
    · exact (ht rfl).elim
    · exact ⟨Sum.inr 1, rfl⟩
  · by_cases hi : v.val < n
    · let i : Fin n := ⟨v.val,hi⟩
      refine ⟨Sum.inl (i,0), ?_⟩
      change Sum.inr i.castSucc = Sum.inr v
      exact congrArg Sum.inr (Fin.ext rfl)
    · refine ⟨Sum.inr 0, ?_⟩
      change Sum.inr (Fin.last n) = Sum.inr v
      apply congrArg Sum.inr
      apply Fin.ext
      have hv := v.isLt
      change n = v.val
      omega

theorem wideH_covered (n : ℕ) (v : WideHVertex n) :
    v = Sum.inl 0 ∨ v = Sum.inl 1 ∨ (∃ i, (wideHNetwork n).tail i = v) ∨
      ∃ i, (wideHNetwork n).head i = v := by
  by_cases hb : v = Sum.inl 0
  · exact Or.inl hb
  by_cases ht : v = Sum.inl 1
  · exact Or.inr (Or.inl ht)
  obtain ⟨a,ha⟩ := wideH_has_tail n v hb ht
  refine Or.inr (Or.inr (Or.inl ⟨(widePieceEquiv n).symm a, ?_⟩))
  change wideHTail n (widePieceEquiv n ((widePieceEquiv n).symm a)) = v
  rw [Equiv.apply_symm_apply]
  exact ha

noncomputable def wideHPresentation (k : ℕ) : LevelPresentation (wideTiling (k+2)) (wideHNetwork (k+2)) where
  height := wideHHeight (k+2)
  bottom := Sum.inl 0
  top := Sum.inl 1
  bottom_height := rfl
  top_height := rfl
  tail_height i := by
    rw [wideTiling_tile]
    exact wideHTail_height (k+2) (widePieceEquiv (k+2) i)
  head_height i := by
    rw [wideTiling_tile]
    exact wideHHead_height (k+2) (widePieceEquiv (k+2) i)
  height_injective := wideHHeight_injective k
  covered := wideH_covered (k+2)

noncomputable def wideHLevelEquiv (k : ℕ) : WideHVertex (k+2) ≃ (wideTiling (k+2)).Level :=
  (wideHPresentation k).levelEquiv

/-- The number of horizontal levels is exactly n+4 for the perfect family. -/
theorem wideHLevel_card (k : ℕ) : Fintype.card (wideTiling (k+2)).Level = k+6 := by
  calc
    Fintype.card (wideTiling (k+2)).Level = Fintype.card (WideHVertex (k+2)) :=
      (Fintype.card_congr (wideHLevelEquiv k)).symm
    _ = k+6 := by
      change Fintype.card (Fin 3 ⊕ Fin (k+2+1)) = k+6
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega

theorem wideHCurrent (k : ℕ) (i : Fin (3*(k+2)+4)) :
    (wideHNetwork (k+2)).current (wideHHeight (k+2)) i = ((wideTiling (k+2)).tile i).side :=
  (wideHPresentation k).current_eq i

theorem wideHEnergy (k : ℕ) :
    (wideHNetwork (k+2)).energy (wideHHeight (k+2)) = wideQ (k+2) * wideP (k+2) :=
  (wideHPresentation k).energy_eq.trans (wideTiling_energy (k+2))

#print axioms Theorie.Pavages.WideHVertex
#print axioms Theorie.Pavages.wideHHeight
#print axioms Theorie.Pavages.wideHTail
#print axioms Theorie.Pavages.wideHHead
#print axioms Theorie.Pavages.wideHNetwork
#print axioms Theorie.Pavages.wideHTail_height
#print axioms Theorie.Pavages.wideHHead_height
#print axioms Theorie.Pavages.wideHStep_pos
#print axioms Theorie.Pavages.wideHStep_lt_height
#print axioms Theorie.Pavages.wideHLast_lt_height
#print axioms Theorie.Pavages.wideHStep_ne_last
#print axioms Theorie.Pavages.wideHHeight_injective
#print axioms Theorie.Pavages.wideH_has_tail
#print axioms Theorie.Pavages.wideH_covered
#print axioms Theorie.Pavages.wideHPresentation
#print axioms Theorie.Pavages.wideHLevelEquiv
#print axioms Theorie.Pavages.wideHLevel_card
#print axioms Theorie.Pavages.wideHCurrent
#print axioms Theorie.Pavages.wideHEnergy

end Theorie.Pavages
