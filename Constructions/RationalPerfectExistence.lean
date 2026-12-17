import Constructions.RotorPerfection
import Constructions.RotorAvoidanceBounds
import Constructions.RationalRectangleReduction
import Constructions.DisjointSizeSequence

/-! # T14: perfect tilings of every commensurable rectangle, with finite avoidance. -/
namespace Theorie.Pavages
open scoped BigOperators

/-- The unit square has a nontrivial perfect tiling avoiding every finite set of lengths. -/
theorem unitSquare_perfectAvoidance : PerfectAvoidance 1 1 := by
  classical
  intro F
  obtain ⟨M,hM,havoid⟩ := rotor_avoidance_threshold F
  obtain ⟨k,hk⟩ := exists_nat_gt (2*M)
  let n := k+2
  let p := wideWidth n
  let q := wideHeight n
  let t : ℝ := (p : ℝ)/(q : ℝ)
  have htM : M < t := by
    have hl := wideWidth_ratio_lower n
    change M < (wideWidth n : ℝ)/(wideHeight n : ℝ)
    dsimp only [n] at hl ⊢
    push_cast at hl
    linarith
  have ht : 180 < t := lt_of_le_of_lt hM htM
  obtain ⟨hfixed,hsmall⟩ := havoid t htM
  let T : Tiling (p : ℝ) (q : ℝ) (3*n+4) := wideTiling n
  have hT : T.IsPerfect := wideTiling_perfect k
  have hint : ∀ j, ∃ z : ℤ, 0 < z ∧ z < q ∧ (T.tile j).side=(z : ℝ) :=
    wideTiling_positive_integral_sides k
  obtain ⟨U,hU,hsize⟩ := exists_perfect_rotor_square T ht (wideWidthHeight_bezout9 n) hT hint
  let d := rotorSide t
  have hd : 0 < d := rotorSide_pos ht
  let c := 1/d
  have hc : 0 < c := div_pos one_pos hd
  have hdim : d*c=1 := by
    dsimp only [c]
    rw [mul_comm d,div_mul_cancel₀ _ hd.ne']
  let V := U.scale c hc
  obtain ⟨S,hS⟩ := V.exists_of_dimensions_eq hdim hdim
  have hp : S.IsPerfect := by
    intro a b hab
    change (S.tile a).side=(S.tile b).side at hab
    rw [hS a,hS b] at hab
    exact ((U.scale_isPerfect_iff c hc).mpr hU) hab
  have hn : 1 < ∑ i : RotorCellIndex, rotorLocalOrder (3*n+4) i := by
    rw [rotorLocalOrder_sum]
    omega
  refine ⟨⟨_,S,hp,hn⟩,?_⟩
  apply Finset.disjoint_left.mpr
  intro r hr hrF
  have hrpos := S.pos_of_mem_sideLengths hr
  obtain ⟨j,hj⟩ := (S.mem_sideLengths r).mp hr
  rw [hS j] at hj
  change (U.tile j).side*c=r at hj
  have he : (U.tile j).side/rotorSide t=r := by
    simpa [c,d,div_eq_mul_inv] using hj
  rcases hsize j with ⟨i,hi⟩ | ⟨i,l,hi⟩
  · rw [hi] at he
    exact hfixed r hrF i he
  · rw [hi] at he
    have hl : (T.tile l).side < (q : ℝ) := by
      obtain ⟨z,_,hz,hz'⟩ := hint l
      rw [hz']
      exact_mod_cast hz
    have hb := rotorInsertedSide_lt_multiplier T ht l hl i
    exact (ne_of_lt (rotor_normalized_insert_lt ht hrpos (hsmall r hrF hrpos) i hb)) he

/-- Strong commensurability characterization, without a conditional unit-square hypothesis. -/
theorem t14_perfectAvoidance_iff {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    PerfectAvoidance W H ↔ ∃ q : ℚ, W/H=(q : ℝ) :=
  perfectAvoidance_iff_rational_aspect hW hH unitSquare_perfectAvoidance

/-- T14 in the original existence form. -/
theorem t14_exists_nontrivial_perfect_iff {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    (∃ n, 1 < n ∧ ∃ T : Tiling W H n, T.IsPerfect) ↔ ∃ q : ℚ, W/H=(q : ℝ) :=
  exists_nontrivial_perfect_iff_rational_aspect hW hH unitSquare_perfectAvoidance

/-- The strong form of B02 (9.45), with indexed nontrivial tilings and pairwise disjoint size sets. -/
theorem t14_disjoint_sequence_iff {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    (∃ a : ℕ → NontrivialPerfectTiling W H, ∀ i j, i ≠ j →
      Disjoint (a i).tiling.sideLengths (a j).tiling.sideLengths) ↔ ∃ q : ℚ, W/H=(q : ℝ) :=
  perfectAvoidance_iff_disjoint_sequence.symm.trans (t14_perfectAvoidance_iff hW hH)

/-- In fact one can also require the entire sequence to avoid a prescribed finite set. -/
theorem t14_disjoint_sequence_avoiding {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hr : ∃ q : ℚ, W/H=(q : ℝ)) (F : Finset ℝ) :
    ∃ a : ℕ → NontrivialPerfectTiling W H,
      (∀ i, Disjoint (a i).tiling.sideLengths F) ∧
      (∀ i j, i ≠ j → Disjoint (a i).tiling.sideLengths (a j).tiling.sideLengths) :=
  exists_disjoint_sequence (fun T : NontrivialPerfectTiling W H => T.tiling.sideLengths)
    ((t14_perfectAvoidance_iff hW hH).mpr hr) F

#print axioms unitSquare_perfectAvoidance
#print axioms t14_perfectAvoidance_iff
#print axioms t14_exists_nontrivial_perfect_iff
#print axioms t14_disjoint_sequence_iff
#print axioms t14_disjoint_sequence_avoiding
end Theorie.Pavages
