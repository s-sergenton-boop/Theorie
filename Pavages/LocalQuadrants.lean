import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Basic
import Pavages.Bounds

/-! # Local quadrants of a finite square tiling

A sign is a Bool: false is the negative direction, true the positive
one. One-sided inequalities describe the germ of an interval without a
choice of radius. A common small displacement realizes all four germs.
See ETUDE-100.md, V.2a. -/

namespace Theorie.Pavages

/-- The two one-sided germs of a closed interval. -/
def axisGerm (l r x : ℝ) (d : Bool) : Prop :=
  match d with
  | false => l < x ∧ x ≤ r
  | true => l ≤ x ∧ x < r

/-- Signed displacement by a positive radius. -/
noncomputable def axisProbe (x δ : ℝ) (d : Bool) : ℝ :=
  match d with
  | false => x - δ
  | true => x + δ

/-- A finite family of critical coordinates admits a strictly positive gap. -/
theorem exists_finite_coordinate_gap (S : Finset ℝ) (x : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, z ≠ x → δ < |z - x| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert z S hz ih =>
    obtain ⟨δ, hd, hS⟩ := ih
    by_cases he : z = x
    · refine ⟨δ, hd, ?_⟩
      intro y hy hyn
      rcases Finset.mem_insert.mp hy with h | h
      · exact (hyn (h.trans he)).elim
      · exact hS y h hyn
    · have hp : 0 < |z - x| := abs_pos.mpr (sub_ne_zero.mpr he)
      refine ⟨min δ (|z - x| / 2), lt_min hd (by linarith), ?_⟩
      intro y hy hyn
      rcases Finset.mem_insert.mp hy with h | h
      · subst y
        exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (hS y h hyn)

/-- Comparisons on either side of a critical coordinate remain stable. -/
theorem nearby_coordinate_order (x z δ : ℝ) (hd : 0 < δ)
    (hg : z ≠ x → δ < |z - x|) :
    (z < x - δ ↔ z < x) ∧ (x - δ < z ↔ x ≤ z) ∧
    (z < x + δ ↔ z ≤ x) ∧ (x + δ < z ↔ x < z) ∧
    x - δ ≠ z ∧ x + δ ≠ z := by
  rcases lt_trichotomy z x with hz | hz | hz
  · have h := hg (ne_of_lt hz)
    rw [abs_of_neg (sub_neg.mpr hz)] at h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (constructor <;> intro hh <;> linarith) | (intro hh; linarith)
  · subst z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (constructor <;> intro hh <;> linarith) | (intro hh; linarith)
  · have h := hg (ne_of_gt hz)
    rw [abs_of_pos (sub_pos.mpr hz)] at h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (constructor <;> intro hh <;> linarith) | (intro hh; linarith)

/-- The germ is equivalent to membership of the probe in either the open
or the closed interval, if the probe avoids both endpoints. -/
theorem axisGerm_probe_iff (l r x δ : ℝ) (d : Bool) (hd : 0 < δ)
    (hl : l ≠ x → δ < |l - x|) (hr : r ≠ x → δ < |r - x|) :
    (axisGerm l r x d ↔ l < axisProbe x δ d ∧ axisProbe x δ d < r) ∧
    (axisGerm l r x d ↔ l ≤ axisProbe x δ d ∧ axisProbe x δ d ≤ r) := by
  obtain ⟨hl1, _, hl3, _, hl5, hl6⟩ := nearby_coordinate_order x l δ hd hl
  obtain ⟨_, hr2, _, hr4, hr5, hr6⟩ := nearby_coordinate_order x r δ hd hr
  cases d
  · change (l < x ∧ x ≤ r ↔ l < x - δ ∧ x - δ < r) ∧
      (l < x ∧ x ≤ r ↔ l ≤ x - δ ∧ x - δ ≤ r)
    have he := and_congr hl1.symm hr2.symm
    refine ⟨he, he.trans ?_⟩
    exact ⟨fun h => ⟨h.1.le, h.2.le⟩,
      fun h => ⟨lt_of_le_of_ne h.1 hl5.symm, lt_of_le_of_ne h.2 hr5⟩⟩
  · change (l ≤ x ∧ x < r ↔ l < x + δ ∧ x + δ < r) ∧
      (l ≤ x ∧ x < r ↔ l ≤ x + δ ∧ x + δ ≤ r)
    have he := and_congr hl3.symm hr4.symm
    refine ⟨he, he.trans ?_⟩
    exact ⟨fun h => ⟨h.1.le, h.2.le⟩,
      fun h => ⟨lt_of_le_of_ne h.1 hl6.symm, lt_of_le_of_ne h.2 hr6⟩⟩

/-- Local quadrant, with independent horizontal and vertical signs. -/
abbrev Quadrant := Bool × Bool

/-- Probe a quadrant at a common distance in each coordinate. -/
noncomputable def quadrantProbe (p : ℝ × ℝ) (δ : ℝ) (q : Quadrant) : ℝ × ℝ :=
  (axisProbe p.1 δ q.1, axisProbe p.2 δ q.2)

/-- The quadrant germ of a square is a product of interval germs. -/
def Square.OccupiesQuadrant (s : Square) (p : ℝ × ℝ) (q : Quadrant) : Prop :=
  axisGerm s.x (s.x + s.side) p.1 q.1 ∧
    axisGerm s.y (s.y + s.side) p.2 q.2

/-- The quadrant germ lies inside the outer rectangle. -/
def quadrantInside (W H : ℝ) (p : ℝ × ℝ) (q : Quadrant) : Prop :=
  axisGerm 0 W p.1 q.1 ∧ axisGerm 0 H p.2 q.2

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- All vertical-side abscissae, including the outer boundary. -/
noncomputable def Tiling.criticalX : Finset ℝ := by
  classical
  exact {0, W} ∪ (Finset.univ.image (fun i : Fin n => (T.tile i).x) ∪
    Finset.univ.image (fun i : Fin n => (T.tile i).x + (T.tile i).side))

/-- All horizontal-side ordinates, including the outer boundary. -/
noncomputable def Tiling.criticalY : Finset ℝ := by
  classical
  exact {0, H} ∪ (Finset.univ.image (fun i : Fin n => (T.tile i).y) ∪
    Finset.univ.image (fun i : Fin n => (T.tile i).y + (T.tile i).side))

/-- One positive radius realizes all rectangle and tile quadrant germs. -/
theorem Tiling.exists_quadrant_probe (p : ℝ × ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ q : Quadrant, quadrantInside W H p q ↔ quadrantProbe p δ q ∈ rectangle W H) ∧
      (∀ (i : Fin n) (q : Quadrant),
        ((T.tile i).OccupiesQuadrant p q ↔ quadrantProbe p δ q ∈ (T.tile i).interior) ∧
        ((T.tile i).OccupiesQuadrant p q ↔ quadrantProbe p δ q ∈ (T.tile i).carrier)) := by
  classical
  obtain ⟨dx, hdx, hx⟩ := exists_finite_coordinate_gap T.criticalX p.1
  obtain ⟨dy, hdy, hy⟩ := exists_finite_coordinate_gap T.criticalY p.2
  let δ := min dx dy
  have hd : 0 < δ := lt_min hdx hdy
  have gx (z : ℝ) (hz : z ∈ T.criticalX) (hne : z ≠ p.1) : δ < |z - p.1| :=
    (min_le_left _ _).trans_lt (hx z hz hne)
  have gy (z : ℝ) (hz : z ∈ T.criticalY) (hne : z ≠ p.2) : δ < |z - p.2| :=
    (min_le_right _ _).trans_lt (hy z hz hne)
  refine ⟨δ, hd, ?_, ?_⟩
  · intro q
    have ex := (axisGerm_probe_iff 0 W p.1 δ q.1 hd
      (gx 0 (by simp [Tiling.criticalX])) (gx W (by simp [Tiling.criticalX]))).2
    have ey := (axisGerm_probe_iff 0 H p.2 δ q.2 hd
      (gy 0 (by simp [Tiling.criticalY])) (gy H (by simp [Tiling.criticalY]))).2
    change (axisGerm 0 W p.1 q.1 ∧ axisGerm 0 H p.2 q.2) ↔
      (0 ≤ axisProbe p.1 δ q.1 ∧ axisProbe p.1 δ q.1 ≤ W ∧
        0 ≤ axisProbe p.2 δ q.2 ∧ axisProbe p.2 δ q.2 ≤ H)
    rw [ex, ey]
    tauto
  · intro i q
    let s := T.tile i
    have hx1 : s.x ∈ T.criticalX := by
      unfold Tiling.criticalX
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
    have hx2 : s.x + s.side ∈ T.criticalX := by
      unfold Tiling.criticalX
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
    have hy1 : s.y ∈ T.criticalY := by
      unfold Tiling.criticalY
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
    have hy2 : s.y + s.side ∈ T.criticalY := by
      unfold Tiling.criticalY
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
    obtain ⟨ex, ex'⟩ := axisGerm_probe_iff s.x (s.x + s.side) p.1 δ q.1 hd
      (gx _ hx1) (gx _ hx2)
    obtain ⟨ey, ey'⟩ := axisGerm_probe_iff s.y (s.y + s.side) p.2 δ q.2 hd
      (gy _ hy1) (gy _ hy2)
    constructor
    · change (axisGerm s.x (s.x + s.side) p.1 q.1 ∧
        axisGerm s.y (s.y + s.side) p.2 q.2) ↔
        s.x < axisProbe p.1 δ q.1 ∧ axisProbe p.1 δ q.1 < s.x + s.side ∧
        s.y < axisProbe p.2 δ q.2 ∧ axisProbe p.2 δ q.2 < s.y + s.side
      rw [ex, ey]
      tauto
    · change (axisGerm s.x (s.x + s.side) p.1 q.1 ∧
        axisGerm s.y (s.y + s.side) p.2 q.2) ↔
        s.x ≤ axisProbe p.1 δ q.1 ∧ axisProbe p.1 δ q.1 ≤ s.x + s.side ∧
        s.y ≤ axisProbe p.2 δ q.2 ∧ axisProbe p.2 δ q.2 ≤ s.y + s.side
      rw [ex', ey']
      tauto

/-- An occupied quadrant necessarily lies inside the rectangle. -/
theorem Tiling.occupied_quadrant_inside (p : ℝ × ℝ) (q : Quadrant) (i : Fin n)
    (hi : (T.tile i).OccupiesQuadrant p q) : quadrantInside W H p q := by
  obtain ⟨δ, _, hR, hT⟩ := T.exists_quadrant_probe p
  exact (hR q).mpr (T.tile_subset i ((hT i q).2.mp hi))

/-- Every admissible quadrant is occupied by exactly one indexed tile. -/
theorem Tiling.existsUnique_quadrant_tile (p : ℝ × ℝ) (q : Quadrant)
    (hq : quadrantInside W H p q) : ∃! i : Fin n, (T.tile i).OccupiesQuadrant p q := by
  obtain ⟨δ, _, hR, hT⟩ := T.exists_quadrant_probe p
  obtain ⟨i, hi⟩ := (T.cover _).mp ((hR q).mp hq)
  refine ⟨i, (hT i q).2.mpr hi, ?_⟩
  intro j hj
  by_contra hne
  exact Set.disjoint_left.mp (T.interiors_disjoint j i hne)
    ((hT j q).1.mp hj) ((hT i q).1.mp ((hT i q).2.mpr hi))

#print axioms axisGerm
#print axioms axisProbe
#print axioms exists_finite_coordinate_gap
#print axioms nearby_coordinate_order
#print axioms axisGerm_probe_iff
#print axioms Quadrant
#print axioms quadrantProbe
#print axioms Square.OccupiesQuadrant
#print axioms quadrantInside
#print axioms Tiling.criticalX
#print axioms Tiling.criticalY
#print axioms Tiling.exists_quadrant_probe
#print axioms Tiling.occupied_quadrant_inside
#print axioms Tiling.existsUnique_quadrant_tile

end Theorie.Pavages
