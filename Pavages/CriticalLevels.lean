import Pavages.Slices
import Pavages.Bounds

open scoped BigOperators

namespace Theorie.Pavages

/-- A finite family of positive reals has a common positive lower bound. -/
private theorem finite_pos_bound (n : ℕ) (f : Fin n → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ f i := by
  induction n with
  | zero =>
    exact ⟨1, by norm_num, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨d, hd, hdf⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    refine ⟨min (f 0) d, lt_min (hf 0) hd, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hdf j)

/-- Distance to a distinct level, with an arbitrary positive bound at equality. -/
private noncomputable def levelGap (h z : ℝ) : ℝ :=
  if z < h then h - z else if h < z then z - h else 1

private theorem levelGap_pos (h z : ℝ) : 0 < levelGap h z := by
  unfold levelGap
  split_ifs <;> linarith

/-- Order comparisons immediately below and above a level. -/
private theorem nearby_order (h z d : ℝ) (hd : 0 < d)
    (hb : d < levelGap h z) :
    (z < h - d ↔ z < h) ∧ (h - d < z ↔ h ≤ z) ∧
    (z < h + d ↔ z ≤ h) ∧ (h + d < z ↔ h < z) ∧
    h - d ≠ z ∧ h + d ≠ z := by
  rcases lt_trichotomy z h with hz | hz | hz
  · have hb' : d < h - z := by simpa [levelGap, hz] using hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (constructor <;> intro hx <;> linarith) | (intro hx; linarith)
  · subst z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (constructor <;> intro hx <;> linarith) | (intro hx; linarith)
  · have hb' : d < z - h := by
      simpa [levelGap, not_lt_of_ge hz.le, hz] using hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (constructor <;> intro hx <;> linarith) | (intro hx; linarith)

/-- Each interior level has nearby regular sections with the indicated active tiles. -/
theorem Tiling.exists_regular_neighbors {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (h0 : 0 < h) (hH : h < H) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < h ∧ h < b ∧ b ≤ H ∧
      T.IsRegularHeight a ∧ T.IsRegularHeight b ∧
      (∀ i : Fin n, T.HorizontalActive a i ↔
        (T.tile i).y < h ∧ h ≤ (T.tile i).y + (T.tile i).side) ∧
      (∀ i : Fin n, T.HorizontalActive b i ↔
        (T.tile i).y ≤ h ∧ h < (T.tile i).y + (T.tile i).side) := by
  let f : Fin n → ℝ := fun i => min (levelGap h (T.tile i).y)
    (levelGap h ((T.tile i).y + (T.tile i).side))
  have hf (i : Fin n) : 0 < f i :=
    lt_min (levelGap_pos _ _) (levelGap_pos _ _)
  obtain ⟨d, hd, hdf⟩ := finite_pos_bound n f hf
  let m := min d (min h (H - h))
  let e := m / 2
  have hm : 0 < m := lt_min hd (lt_min h0 (sub_pos.mpr hH))
  have he : 0 < e := by dsimp [e]; linarith
  have hem : e < m := by dsimp [e]; linarith
  have hed : e < d := hem.trans_le (min_le_left _ _)
  have heh : e < h := hem.trans_le ((min_le_right d _).trans (min_le_left h _))
  have heH : e < H - h := hem.trans_le ((min_le_right d _).trans (min_le_right h _))
  have hlo (i : Fin n) := nearby_order h (T.tile i).y e he
    (hed.trans_le ((hdf i).trans (min_le_left _ _)))
  have hhi (i : Fin n) := nearby_order h ((T.tile i).y + (T.tile i).side) e he
    (hed.trans_le ((hdf i).trans (min_le_right _ _)))
  refine ⟨h - e, h + e, by linarith, by linarith, by linarith, by linarith,
    ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨_, _, _, _, ha, _⟩ := hlo i
    obtain ⟨_, _, _, _, hb, _⟩ := hhi i
    exact ⟨ha, hb⟩
  · intro i
    obtain ⟨_, _, _, _, _, ha⟩ := hlo i
    obtain ⟨_, _, _, _, _, hb⟩ := hhi i
    exact ⟨ha, hb⟩
  · intro i
    obtain ⟨ha, _, _, _, _, _⟩ := hlo i
    obtain ⟨_, hb, _, _, _, _⟩ := hhi i
    change ((T.tile i).y < h - e ∧ h - e < (T.tile i).y + (T.tile i).side) ↔ _
    rw [ha, hb]
  · intro i
    obtain ⟨_, _, ha, _, _, _⟩ := hlo i
    obtain ⟨_, _, _, hb, _, _⟩ := hhi i
    change ((T.tile i).y < h + e ∧ h + e < (T.tile i).y + (T.tile i).side) ↔ _
    rw [ha, hb]

/-- Side length of a tile starting at a level, or zero. -/
noncomputable def Tiling.startingLength {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) : ℝ := by
  classical
  exact if (T.tile i).y = h then (T.tile i).side else 0

/-- Side length of a tile ending at a level, or zero. -/
noncomputable def Tiling.endingLength {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (i : Fin n) : ℝ := by
  classical
  exact if (T.tile i).y + (T.tile i).side = h then (T.tile i).side else 0

/-- The contribution identity for an interval with positive length. -/
private theorem balance_indicators (y z s h : ℝ) (hyz : y < z) :
    (if y < h ∧ h ≤ z then s else 0) + (if y = h then s else 0) =
    (if y ≤ h ∧ h < z then s else 0) + (if z = h then s else 0) := by
  rcases lt_trichotomy y h with hy | hy | hy
  · rcases lt_trichotomy h z with hz | hz | hz
    · have hyl := hy.le
      have hyn := hy.ne
      have hzl := hz.le
      have hzn := Ne.symm hz.ne
      simp [*]
    · subst z
      have hyl := hy.le
      have hyn := hy.ne
      simp [*]
    · have hyl := hy.le
      have hyn := hy.ne
      have hzl := not_le_of_gt hz
      have hzt := not_lt_of_ge hz.le
      have hzn := hz.ne
      simp [*]
  · subst y
    have hzl := hyz.le
    have hzn := Ne.symm hyz.ne
    simp [*]
  · have hyt := not_lt_of_ge hy.le
    have hyl := not_le_of_gt hy
    have hyn := Ne.symm hy.ne
    have hz : h < z := hy.trans hyz
    have hzn := Ne.symm hz.ne
    simp [*]

/-- Kirchhoff conservation at an interior height, aggregating all segments at that height. -/
theorem Tiling.level_balance {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) (h : ℝ) (h0 : 0 < h) (hH : h < H) :
    (∑ i : Fin n, T.endingLength h i) = ∑ i : Fin n, T.startingLength h i := by
  classical
  obtain ⟨a, b, ha0, hah, hhb, hbH, har, hbr, ha, hb⟩ :=
    T.exists_regular_neighbors h h0 hH
  have hsumA := T.horizontal_length_eq_sum a ha0 (hah.trans hH).le har
  have hsumB := T.horizontal_length_eq_sum b (h0.trans hhb).le hbH hbr
  have heq : (∑ i : Fin n, (T.horizontalLength a i + T.startingLength h i)) =
      ∑ i : Fin n, (T.horizontalLength b i + T.endingLength h i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Tiling.horizontalLength, ha i, hb i, Tiling.startingLength,
      Tiling.endingLength]
    exact balance_indicators _ _ _ _ (by linarith [(T.tile i).side_pos])
  simp only [Finset.sum_add_distrib, ← hsumA, ← hsumB] at heq
  linarith

#print axioms Tiling.exists_regular_neighbors
#print axioms Tiling.startingLength
#print axioms Tiling.endingLength
#print axioms Tiling.level_balance


/-- Regular sections immediately above the bottom and below the top. -/
theorem Tiling.boundary_regular_sections {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) :
    ∃ a b : ℝ, 0 < a ∧ a < H ∧ 0 < b ∧ b < H ∧
      T.IsRegularHeight a ∧ T.IsRegularHeight b ∧
      (∀ i : Fin n, T.HorizontalActive a i ↔ (T.tile i).y = 0) ∧
      (∀ i : Fin n, T.HorizontalActive b i ↔
        (T.tile i).y + (T.tile i).side = H) := by
  let f : Fin n → ℝ := fun i => min
    (min (levelGap 0 (T.tile i).y) (levelGap 0 ((T.tile i).y + (T.tile i).side)))
    (min (levelGap H (T.tile i).y) (levelGap H ((T.tile i).y + (T.tile i).side)))
  have hf (i : Fin n) : 0 < f i :=
    lt_min (lt_min (levelGap_pos _ _) (levelGap_pos _ _))
      (lt_min (levelGap_pos _ _) (levelGap_pos _ _))
  obtain ⟨d, hd, hdf⟩ := finite_pos_bound n f hf
  let m := min d H
  let e := m / 2
  have hm : 0 < m := lt_min hd T.height_pos
  have he : 0 < e := by dsimp [e]; linarith
  have hem : e < m := by dsimp [e]; linarith
  have hed : e < d := hem.trans_le (min_le_left _ _)
  have heH : e < H := hem.trans_le (min_le_right _ _)
  have hzero (i : Fin n) : e < min (levelGap 0 (T.tile i).y)
      (levelGap 0 ((T.tile i).y + (T.tile i).side)) :=
    hed.trans_le ((hdf i).trans (min_le_left _ _))
  have htop (i : Fin n) : e < min (levelGap H (T.tile i).y)
      (levelGap H ((T.tile i).y + (T.tile i).side)) :=
    hed.trans_le ((hdf i).trans (min_le_right _ _))
  have hzl (i : Fin n) := nearby_order 0 (T.tile i).y e he
    ((hzero i).trans_le (min_le_left _ _))
  have hzu (i : Fin n) := nearby_order 0 ((T.tile i).y + (T.tile i).side) e he
    ((hzero i).trans_le (min_le_right _ _))
  have htl (i : Fin n) := nearby_order H (T.tile i).y e he
    ((htop i).trans_le (min_le_left _ _))
  have htu (i : Fin n) := nearby_order H ((T.tile i).y + (T.tile i).side) e he
    ((htop i).trans_le (min_le_right _ _))
  refine ⟨0 + e, H - e, by linarith, by linarith, by linarith, by linarith,
    ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨_, _, _, _, _, hl⟩ := hzl i
    obtain ⟨_, _, _, _, _, hu⟩ := hzu i
    exact ⟨hl, hu⟩
  · intro i
    obtain ⟨_, _, _, _, hl, _⟩ := htl i
    obtain ⟨_, _, _, _, hu, _⟩ := htu i
    exact ⟨hl, hu⟩
  · intro i
    obtain ⟨_, _, hl, _, _, _⟩ := hzl i
    obtain ⟨_, _, _, hu, _, _⟩ := hzu i
    change ((T.tile i).y < 0 + e ∧ 0 + e < (T.tile i).y + (T.tile i).side) ↔ _
    rw [hl, hu]
    have hy := (T.coord_bounds i).2.1
    have hz : 0 < (T.tile i).y + (T.tile i).side := by
      linarith [(T.tile i).side_pos]
    constructor
    · intro h
      exact le_antisymm h.1 hy
    · intro h
      exact ⟨h.le, hz⟩
  · intro i
    obtain ⟨hl, _, _, _, _, _⟩ := htl i
    obtain ⟨_, hu, _, _, _, _⟩ := htu i
    change ((T.tile i).y < H - e ∧ H - e < (T.tile i).y + (T.tile i).side) ↔ _
    rw [hl, hu]
    have hz := (T.coord_bounds i).2.2.2
    have hy : (T.tile i).y < H := by linarith [(T.tile i).side_pos]
    constructor
    · intro h
      exact le_antisymm hz h.2
    · intro h
      exact ⟨hy, h.ge⟩

/-- The sum of the sides of tiles starting at the bottom is the width. -/
theorem Tiling.bottom_flux {W H : ℝ} {n : ℕ} (T : Tiling W H n) :
    (∑ i : Fin n, T.startingLength 0 i) = W := by
  classical
  obtain ⟨a, _, ha0, haH, _, _, har, _, ha, _⟩ := T.boundary_regular_sections
  have hs := T.horizontal_length_eq_sum a ha0.le haH.le har
  have heq : (∑ i : Fin n, T.horizontalLength a i) =
      ∑ i : Fin n, T.startingLength 0 i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Tiling.horizontalLength, Tiling.startingLength, ha i]
  exact heq.symm.trans hs.symm

/-- The sum of the sides of tiles ending at the top is the width. -/
theorem Tiling.top_flux {W H : ℝ} {n : ℕ} (T : Tiling W H n) :
    (∑ i : Fin n, T.endingLength H i) = W := by
  classical
  obtain ⟨_, b, _, _, hb0, hbH, _, hbr, _, hb⟩ := T.boundary_regular_sections
  have hs := T.horizontal_length_eq_sum b hb0.le hbH.le hbr
  have heq : (∑ i : Fin n, T.horizontalLength b i) =
      ∑ i : Fin n, T.endingLength H i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Tiling.horizontalLength, Tiling.endingLength, hb i]
  exact heq.symm.trans hs.symm

/-- No positive-length tile ends at the bottom. -/
theorem Tiling.bottom_ending_zero {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (i : Fin n) : T.endingLength 0 i = 0 := by
  have hy := (T.coord_bounds i).2.1
  have hz : (T.tile i).y + (T.tile i).side ≠ 0 := by
    intro h
    linarith [(T.tile i).side_pos]
  simp [Tiling.endingLength, hz]

/-- No positive-length tile starts at the top. -/
theorem Tiling.top_starting_zero {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (i : Fin n) : T.startingLength H i = 0 := by
  have hz := (T.coord_bounds i).2.2.2
  have hy : (T.tile i).y ≠ H := by
    intro h
    linarith [(T.tile i).side_pos]
  simp [Tiling.startingLength, hy]

#print axioms Tiling.boundary_regular_sections
#print axioms Tiling.bottom_flux
#print axioms Tiling.top_flux
#print axioms Tiling.bottom_ending_zero
#print axioms Tiling.top_starting_zero

end Theorie.Pavages
