import Constructions.FiniteAvoidance
import Constructions.UnitGrid
import Pavages.Integer

/-! # Reduction of the rational aspect ratio problem to the unit square -/
namespace Theorie.Pavages

/-- A positive common cell size exists precisely for a positive rational aspect ratio. -/
theorem exists_common_cell_size {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hr : ∃ q : ℚ, W / H = (q : ℝ)) :
    ∃ m k : ℕ, ∃ c : ℝ, 0 < m ∧ 0 < k ∧ 0 < c ∧ W = (m : ℝ)*c ∧ H = (k : ℝ)*c := by
  obtain ⟨q,hq⟩ := hr
  obtain ⟨k,hk,hclear⟩ := exists_common_denominator {q}
  obtain ⟨z,hz⟩ := hclear q (by simp)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hzR : 0 < (z : ℝ) := by
    rw [← hz, ← hq]
    exact mul_pos (div_pos hW hH) hkR
  have hzpos : 0 < z := by exact_mod_cast hzR
  let m := z.toNat
  have hmZ : (m : ℤ) = z := Int.toNat_of_nonneg hzpos.le
  have hmR : (m : ℝ) = (z : ℝ) := by rw [← Int.cast_natCast, hmZ]
  have hm : 0 < m := by
    have hp : (0 : ℝ) < (m : ℝ) := hmR.symm ▸ hzR
    exact_mod_cast hp
  let c : ℝ := H / (k : ℝ)
  refine ⟨m,k,c,hm,hk,div_pos hH hkR,?_,?_⟩
  · rw [hmR, ← hz, ← hq]
    dsimp [c]
    field_simp [hH.ne',hkR.ne']
  · dsimp [c]
    rw [mul_comm (k : ℝ), div_mul_cancel₀ _ hkR.ne']

theorem Tiling.rational_aspect {W H : ℝ} {n : ℕ} (T : Tiling W H n) :
    ∃ q : ℚ, W / H = (q : ℝ) := by
  obtain ⟨q,hq,_⟩ := T.normalized_rational
  exact ⟨q,hq⟩

/-- In contrast to perfection, existence of an ordinary tiling follows from a grid. -/
theorem exists_tiling_iff_rational_aspect {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    (∃ n, Nonempty (Tiling W H n)) ↔ ∃ q : ℚ, W / H = (q : ℝ) := by
  constructor
  · rintro ⟨n,⟨T⟩⟩
    exact T.rational_aspect
  · intro h
    obtain ⟨m,k,c,hm,hk,hc,hw,hh⟩ := exists_common_cell_size hW hH h
    rw [hw,hh]
    exact ⟨m*k,⟨(unitGrid m k hm hk).scale c hc⟩⟩

/-- Avoidance is invariant in the forward direction under positive scaling. -/
theorem PerfectAvoidance.scale {W H : ℝ} (h : PerfectAvoidance W H) (c : ℝ) (hc : 0 < c) :
    PerfectAvoidance (W*c) (H*c) := by
  classical
  intro F
  obtain ⟨T,hT⟩ := h (F.image (fun z => z / c))
  let U := T.tiling.scale c hc
  refine ⟨⟨T.order,U,(T.tiling.scale_isPerfect_iff c hc).mpr T.perfect,T.nontrivial⟩,?_⟩
  apply Finset.disjoint_left.mpr
  intro z hz hzF
  obtain ⟨i,hi⟩ := (U.mem_sideLengths z).mp hz
  change (T.tiling.tile i).side * c = z at hi
  have hdiv : z / c = (T.tiling.tile i).side := by
    apply (div_eq_iff hc.ne').mpr
    exact hi.symm
  apply Finset.disjoint_left.mp hT (T.tiling.side_mem_sideLengths i)
  exact Finset.mem_image.mpr ⟨z,hzF,hdiv⟩

/-- The difficult part of T14 is entirely the unit-square avoidance problem. -/
theorem perfectAvoidance_of_rational_aspect {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (h : PerfectAvoidance 1 1) (hr : ∃ q : ℚ, W / H = (q : ℝ)) : PerfectAvoidance W H := by
  obtain ⟨m,k,c,hm,hk,hc,hw,hh⟩ := exists_common_cell_size hW hH hr
  have hg := (unitGrid m k hm hk).perfectAvoidance_of_unit_cells (unitGrid_side m k hm hk) h
  rw [hw,hh]
  exact hg.scale c hc

theorem PerfectAvoidance.rational_aspect {W H : ℝ} (h : PerfectAvoidance W H) :
    ∃ q : ℚ, W / H = (q : ℝ) := by
  obtain ⟨T,_⟩ := h ∅
  exact T.tiling.rational_aspect

theorem perfectAvoidance_iff_rational_aspect {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (h : PerfectAvoidance 1 1) : PerfectAvoidance W H ↔ ∃ q : ℚ, W / H = (q : ℝ) :=
  ⟨PerfectAvoidance.rational_aspect, perfectAvoidance_of_rational_aspect hW hH h⟩

theorem exists_nontrivial_perfect_iff_rational_aspect {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (h : PerfectAvoidance 1 1) :
    (∃ n, 1 < n ∧ ∃ T : Tiling W H n, T.IsPerfect) ↔ ∃ q : ℚ, W / H = (q : ℝ) := by
  constructor
  · rintro ⟨n,hn,T,hT⟩
    exact T.rational_aspect
  · intro hr
    exact (perfectAvoidance_of_rational_aspect hW hH h hr).exists_tiling

#print axioms exists_common_cell_size
#print axioms Tiling.rational_aspect
#print axioms exists_tiling_iff_rational_aspect
#print axioms PerfectAvoidance.scale
#print axioms perfectAvoidance_of_rational_aspect
#print axioms PerfectAvoidance.rational_aspect
#print axioms perfectAvoidance_iff_rational_aspect
#print axioms exists_nontrivial_perfect_iff_rational_aspect

end Theorie.Pavages
