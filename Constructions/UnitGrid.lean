import Certification.HalfOpenCertificate

/-! # Unit grids, with a precise index set and half-open boundary convention -/
open Set
namespace Theorie.Pavages

/-- A point in a half-open interval of integer length belongs to one unit interval. -/
theorem exists_unit_interval (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hm : x < (m : ℝ)) :
    ∃ i : Fin m, (i.val : ℝ) ≤ x ∧ x < (i.val : ℝ) + 1 := by
  induction m with
  | zero => norm_num at hm; linarith
  | succ m ih =>
    by_cases h : x < (m : ℝ)
    · obtain ⟨i, hi, hi'⟩ := ih h
      exact ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩, hi, hi'⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, le_of_not_gt h, by simpa only [Nat.cast_succ] using hm⟩

theorem unit_interval_unique (i j : ℕ) (x : ℝ)
    (hi : (i : ℝ) ≤ x ∧ x < (i : ℝ) + 1)
    (hj : (j : ℝ) ≤ x ∧ x < (j : ℝ) + 1) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have h' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
    linarith [hi.2, hj.1]
  · exact h
  · have h' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show j + 1 ≤ i by omega)
    linarith [hj.2, hi.1]

def unitGridSquare {m k : ℕ} (a : Fin m × Fin k) : Square :=
  ⟨(a.1.val : ℝ), (a.2.val : ℝ), 1, by norm_num⟩

@[simp] theorem unitGridSquare_side {m k : ℕ} (a : Fin m × Fin k) :
    (unitGridSquare a).side = 1 := rfl

theorem unitGridSquare_inside {m k : ℕ} (a : Fin m × Fin k) (p : ℝ × ℝ)
    (hp : p ∈ (unitGridSquare a).halfOpen) :
    p ∈ Set.Ico (0 : ℝ) (m : ℝ) ×ˢ Set.Ico (0 : ℝ) (k : ℝ) := by
  have hi := a.1.isLt
  have hj := a.2.isLt
  have hm : (a.1.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show a.1.val + 1 ≤ m by omega)
  have hk : (a.2.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show a.2.val + 1 ≤ k by omega)
  change (a.1.val : ℝ) ≤ p.1 ∧ p.1 < (a.1.val : ℝ) + 1 ∧
    (a.2.val : ℝ) ≤ p.2 ∧ p.2 < (a.2.val : ℝ) + 1 at hp
  exact ⟨⟨le_trans (Nat.cast_nonneg _) hp.1, lt_of_lt_of_le hp.2.1 hm⟩,
    ⟨le_trans (Nat.cast_nonneg _) hp.2.2.1, lt_of_lt_of_le hp.2.2.2 hk⟩⟩

theorem unitGridSquare_cover {m k : ℕ} (p : ℝ × ℝ)
    (hp : p ∈ Set.Ico (0 : ℝ) (m : ℝ) ×ˢ Set.Ico (0 : ℝ) (k : ℝ)) :
    ∃ a : Fin m × Fin k, p ∈ (unitGridSquare a).halfOpen := by
  obtain ⟨i,hi,hi'⟩ := exists_unit_interval m p.1 hp.1.1 hp.1.2
  obtain ⟨j,hj,hj'⟩ := exists_unit_interval k p.2 hp.2.1 hp.2.2
  exact ⟨(i,j),hi,hi',hj,hj'⟩

theorem unitGridSquare_unique {m k : ℕ} (a b : Fin m × Fin k) (p : ℝ × ℝ)
    (ha : p ∈ (unitGridSquare a).halfOpen) (hb : p ∈ (unitGridSquare b).halfOpen) : a = b := by
  change (a.1.val : ℝ) ≤ p.1 ∧ p.1 < (a.1.val : ℝ) + 1 ∧
    (a.2.val : ℝ) ≤ p.2 ∧ p.2 < (a.2.val : ℝ) + 1 at ha
  change (b.1.val : ℝ) ≤ p.1 ∧ p.1 < (b.1.val : ℝ) + 1 ∧
    (b.2.val : ℝ) ≤ p.2 ∧ p.2 < (b.2.val : ℝ) + 1 at hb
  exact Prod.ext (Fin.ext (unit_interval_unique _ _ p.1 ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩))
    (Fin.ext (unit_interval_unique _ _ p.2 ha.2.2 hb.2.2))

noncomputable def unitGridEquiv (m k : ℕ) : Fin (m*k) ≃ Fin m × Fin k :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- A rectangle of positive integral dimensions is tiled by the unit grid. -/
noncomputable def unitGrid (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    Tiling (m : ℝ) (k : ℝ) (m*k) := by
  let e := unitGridEquiv m k
  apply Tiling.ofHalfOpen (fun i => unitGridSquare (e i)) (by exact_mod_cast hm) (by exact_mod_cast hk)
  · intro p i hi
    exact unitGridSquare_inside (e i) p hi
  · intro p hp
    obtain ⟨a,ha⟩ := unitGridSquare_cover p hp
    refine ⟨e.symm a, ?_⟩
    rw [e.apply_symm_apply]
    exact ha
  · intro p i j hi hj
    exact e.injective (unitGridSquare_unique (e i) (e j) p hi hj)

@[simp] theorem unitGrid_side (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (i : Fin (m*k)) :
    ((unitGrid m k hm hk).tile i).side = 1 := rfl

#print axioms exists_unit_interval
#print axioms unit_interval_unique
#print axioms unitGridSquare
#print axioms unitGridSquare_side
#print axioms unitGridSquare_inside
#print axioms unitGridSquare_cover
#print axioms unitGridSquare_unique
#print axioms unitGridEquiv
#print axioms unitGrid
#print axioms unitGrid_side

end Theorie.Pavages
