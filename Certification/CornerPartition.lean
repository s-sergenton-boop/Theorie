import Certification.RectanglePartitionCertificate

/-! # Exact counting by corner differences for rectangular partitions. -/
open scoped BigOperators
namespace Theorie.Pavages

noncomputable def cornerStep (a x : ℝ) : ℝ := by
  classical
  exact if a ≤ x then 1 else 0

noncomputable def cornerBox (x₀ x₁ y₀ y₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (cornerStep x₀ p.1 - cornerStep x₁ p.1) * (cornerStep y₀ p.2 - cornerStep y₁ p.2)

theorem cornerStep_sub (a b x : ℝ) (h : a ≤ b) :
    cornerStep a x - cornerStep b x = (if a ≤ x ∧ x < b then (1 : ℝ) else 0) := by
  by_cases ha : a ≤ x
  · by_cases hb : b ≤ x
    · simp [cornerStep,ha,hb,not_lt_of_ge hb]
    · simp [cornerStep,ha,hb,lt_of_not_ge hb]
  · have hb : ¬ b ≤ x := fun hb => ha (h.trans hb)
    simp [cornerStep,ha,hb]

theorem cornerBox_eq (x₀ x₁ y₀ y₁ : ℝ) (p : ℝ × ℝ)
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    cornerBox x₀ x₁ y₀ y₁ p =
      @ite ℝ (x₀ ≤ p.1 ∧ p.1 < x₁ ∧ y₀ ≤ p.2 ∧ p.2 < y₁) (Classical.propDecidable _) 1 0 := by
  unfold cornerBox
  rw [cornerStep_sub _ _ _ hx,cornerStep_sub _ _ _ hy]
  by_cases h₁ : x₀ ≤ p.1 <;> by_cases h₂ : p.1 < x₁ <;>
    by_cases h₃ : y₀ ≤ p.2 <;> by_cases h₄ : p.2 < y₁ <;> simp [h₁,h₂,h₃,h₄]

noncomputable def RectangleCell.cornerCount (R : RectangleCell) (p : ℝ × ℝ) : ℝ :=
  cornerBox R.x (R.x+R.width) R.y (R.y+R.height) p

theorem RectangleCell.cornerCount_eq (R : RectangleCell) (p : ℝ × ℝ) :
    R.cornerCount p = @ite ℝ (p ∈ R.halfOpen) (Classical.propDecidable _) 1 0 := by
  classical
  exact cornerBox_eq _ _ _ _ _ (by linarith [R.width_pos]) (by linarith [R.height_pos])

/-- The exact count is an algebraic certificate for a finite rectangular partition. -/
noncomputable def RectanglePartition.ofCornerCount {W H : ℝ} {ι : Type*} [Fintype ι]
    (a : ι → RectangleCell) (hW : 0 < W) (hH : 0 < H)
    (hc : ∀ p, ∑ i, (a i).cornerCount p = cornerBox 0 W 0 H p) : RectanglePartition W H ι := by
  classical
  have hn (p : ℝ × ℝ) : (Finset.univ.filter (fun i => p ∈ (a i).halfOpen)).card =
      (if 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H then 1 else 0) := by
    have hs := hc p
    simp only [RectangleCell.cornerCount_eq] at hs
    rw [← Finset.sum_filter] at hs
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hs
    rw [cornerBox_eq _ _ _ _ _ hW.le hH.le] at hs
    by_cases hp : 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H
    · rw [ite_eq_left hp] at hs ⊢
      exact_mod_cast hs
    · rw [ite_eq_right hp] at hs ⊢
      exact_mod_cast hs
  have inside (p : ℝ × ℝ) (i : ι) (hi : p ∈ (a i).halfOpen) :
      0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H := by
    by_contra hp
    have h := hn p
    rw [ite_eq_right hp] at h
    have hm : i ∈ Finset.univ.filter (fun j => p ∈ (a j).halfOpen) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [Finset.card_eq_zero.mp h] at hm
    simp at hm
  have unique (p : ℝ × ℝ) (hp : 0 ≤ p.1 ∧ p.1 < W ∧ 0 ≤ p.2 ∧ p.2 < H) :
      ∃! i, p ∈ (a i).halfOpen := by
    have h := hn p
    rw [ite_eq_left hp] at h
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i,?_,?_⟩
    · have hm : i ∈ Finset.univ.filter (fun j => p ∈ (a j).halfOpen) := by rw [hi]; simp
      exact (Finset.mem_filter.mp hm).2
    · intro j hj
      have hm : j ∈ Finset.univ.filter (fun k => p ∈ (a k).halfOpen) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
      rw [hi] at hm
      simpa using hm
  apply RectanglePartition.ofHalfOpen a hW hH
  · intro p i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := inside p i hi
    exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  · intro p hp
    obtain ⟨i,hi,_⟩ := unique p ⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2⟩
    exact ⟨i,hi⟩
  · intro p i j hi hj
    obtain ⟨k,_,hk⟩ := unique p (inside p i hi)
    exact (hk i hi).trans (hk j hj).symm

/-- One step of the wide rectangle sweep. The algebraic identity needs no order assumptions. -/
theorem cornerBox_staircase_step (p : ℝ × ℝ) (l l' r r' b b' q : ℝ) :
    cornerBox 0 l 0 q p + cornerBox l r b q p +
      (cornerBox l l' 0 b p + cornerBox r r' b q p + cornerBox l' r' b' b p) =
    cornerBox 0 l' 0 q p + cornerBox l' r' b' q p := by
  unfold cornerBox
  ring

/-- The two last columns close the staircase. -/
theorem cornerBox_staircase_end (p : ℝ × ℝ) (l l' r w b b' q : ℝ) :
    cornerBox 0 l 0 q p + cornerBox l r b q p +
      (cornerBox l l' 0 b p + cornerBox l' w 0 b' p +
       cornerBox r l' b b' p + cornerBox r w b' q p) = cornerBox 0 w 0 q p := by
  unfold cornerBox
  ring

#print axioms cornerStep
#print axioms cornerBox
#print axioms cornerStep_sub
#print axioms cornerBox_eq
#print axioms RectangleCell.cornerCount
#print axioms RectangleCell.cornerCount_eq
#print axioms RectanglePartition.ofCornerCount
#print axioms cornerBox_staircase_step
#print axioms cornerBox_staircase_end
end Theorie.Pavages
