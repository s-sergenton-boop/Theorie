import Reseaux.NineEdges
import Interfaces.LevelOrderBounds
import Exemples.Rectangle32x33.Example32x33
import Pavages.Bounds
import Pavages.Simple
import Pavages.Transpose

/-! # Exact order spectra of perfect squared rectangles with free dimensions -/
namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ}

theorem Tiling.nine_le_order_of_perfect (T : Tiling W H n)
    (h : T.IsPerfect) (hn : 1 < n) : 9 ≤ n := by
  simpa only [Fintype.card_fin] using T.levelNetwork.nine_le_card_of_one_lt
    T.bottomLevel T.topLevel (Tiling.levelPotential (T := T)) T.level_harmonic_off_poles
    (T.level_abs_current_injective h) T.level_current_ne_zero
    (by simpa only [Fintype.card_fin] using hn)

theorem Tiling.order_eq_one_or_nine_le (T : Tiling W H n) (h : T.IsPerfect) :
    n = 1 ∨ 9 ≤ n := by
  have hp := T.order_pos
  by_cases hn : 1 < n
  · exact Or.inr (T.nine_le_order_of_perfect h hn)
  exact Or.inl (by omega)

theorem least_nontrivial_perfect_order :
    IsLeast {k : ℕ | 1 < k ∧ ∃ w h : ℝ, ∃ T : Tiling w h k, T.IsPerfect} 9 := by
  refine ⟨⟨by decide, 32, 33, example32x33, example32x33_isPerfect⟩, ?_⟩
  rintro k ⟨hk, w, h, T, ht⟩
  exact T.nine_le_order_of_perfect ht hk

/-- Move a square with the origin of its containing rectangle. -/
noncomputable def Square.rebase (s : Square) (x y : ℝ) : Square :=
  ⟨s.x - x, s.y - y, s.side, s.side_pos⟩

theorem Square.rebase_carrier (s : Square) (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ (s.rebase x y).carrier ↔ (p.1 + x, p.2 + y) ∈ s.carrier := by
  simp only [Square.carrier, Square.rebase, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith⟩

theorem Square.rebase_interior (s : Square) (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ (s.rebase x y).interior ↔ (p.1 + x, p.2 + y) ∈ s.interior := by
  simp only [Square.interior, Square.rebase, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith⟩

/-- Extract a rectangular subfamily, retaining the indexed side lengths. -/
theorem Tiling.extract_rectangle (T : Tiling W H n) (s : Finset (Fin n))
    (x y w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (hc : (⋃ i ∈ s, (T.tile i).carrier) = translatedRectangle x y w h) :
    ∃ U : Tiling w h s.card, ∃ e : Fin s.card ≃ ↥s,
      ∀ i, (U.tile i).side = (T.tile (e i).val).side := by
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let tile (i : Fin s.card) := (T.tile (e i).val).rebase x y
  have dis : ∀ i j, i ≠ j → Disjoint (tile i).interior (tile j).interior := by
    intro i j hij
    have ne : (e i).val ≠ (e j).val := fun h' => hij (e.injective (Subtype.ext h'))
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact Set.disjoint_left.mp (T.interiors_disjoint _ _ ne)
      ((Square.rebase_interior _ x y p).mp hi) ((Square.rebase_interior _ x y p).mp hj)
  have cov (p : ℝ × ℝ) : p ∈ rectangle w h ↔ ∃ i, p ∈ (tile i).carrier := by
    have tr : p ∈ rectangle w h ↔
        (p.1 + x, p.2 + y) ∈ translatedRectangle x y w h := by
      simp only [rectangle, translatedRectangle, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith, by linarith,
        by linarith, by linarith⟩
    rw [tr, ← hc]
    simp only [Set.mem_iUnion, tile, Square.rebase_carrier]
    constructor
    · rintro ⟨j, hj, hp⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      exact ⟨i, by rw [hi]; exact hp⟩
    · rintro ⟨i, hi⟩
      exact ⟨(e i).val, (e i).property, hi⟩
  exact ⟨⟨hw, hh, tile, dis, cov⟩, e, fun _ => rfl⟩

theorem Tiling.ten_le_order_of_perfect_composite (T : Tiling W H n)
    (hp : T.IsPerfect) (hc : T.IsComposite) : 10 ≤ n := by
  obtain ⟨s, hs, hsub, x, y, w, h, hw, hh, he⟩ := hc
  obtain ⟨U, e, hu⟩ := T.extract_rectangle s x y w h hw hh he
  have hU : U.IsPerfect := by
    intro i j hij
    change (U.tile i).side = (U.tile j).side at hij
    rw [hu i, hu j] at hij
    exact e.injective (Subtype.ext (hp hij))
  have hl := U.nine_le_order_of_perfect hU hs
  have ht : s.card < n := by simpa using Finset.card_lt_card hsub
  omega

theorem Tiling.simple_of_perfect_order_nine (T : Tiling W H 9)
    (hp : T.IsPerfect) : T.IsSimple := by
  intro hc
  have := T.ten_le_order_of_perfect_composite hp hc
  omega

theorem example32x33_isSimple : example32x33.IsSimple :=
  example32x33.simple_of_perfect_order_nine example32x33_isPerfect

/-- Adjoin a square of side H along the entire right boundary. -/
noncomputable def Tiling.adjoinRight (T : Tiling W H n) : Tiling (W + H) H (n + 1) where
  width_pos := add_pos T.width_pos T.height_pos
  height_pos := T.height_pos
  tile := Fin.cons (α := fun _ : Fin (n + 1) => Square) (⟨W, 0, H, T.height_pos⟩ : Square) T.tile
  interiors_disjoint := by
    let q : Square := ⟨W, 0, H, T.height_pos⟩
    have sep (i : Fin n) : Disjoint q.interior (T.tile i).interior := by
      apply Set.disjoint_left.mpr
      intro p hp hi
      have h₁ : W < p.1 := hp.1
      have h₂ : p.1 ≤ W := (T.tile_subset i ((T.tile i).interior_subset_carrier hi)).2.1
      exact h₁.not_ge h₂
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · intro h
      exact (h rfl).elim
    · rename_i j
      intro _
      exact sep j
    · rename_i i
      intro _
      exact (sep i).symm
    · rename_i i j
      intro h
      exact T.interiors_disjoint i j (fun he => h (congrArg Fin.succ he))
  cover := by
    intro p
    have ht := T.height_pos
    have hw := T.width_pos
    constructor
    · intro hp
      change 0 ≤ p.1 ∧ p.1 ≤ W + H ∧ 0 ≤ p.2 ∧ p.2 ≤ H at hp
      by_cases h : p.1 ≤ W
      · obtain ⟨i, hi⟩ := (T.cover p).mp ⟨hp.1, h, hp.2.2⟩
        exact ⟨i.succ, hi⟩
      refine ⟨0, ?_⟩
      change W ≤ p.1 ∧ p.1 ≤ W + H ∧ 0 ≤ p.2 ∧ p.2 ≤ 0 + H
      exact ⟨by linarith, hp.2.1, hp.2.2.1, by simpa using hp.2.2.2⟩
    · rintro ⟨i, hi⟩
      change 0 ≤ p.1 ∧ p.1 ≤ W + H ∧ 0 ≤ p.2 ∧ p.2 ≤ H
      cases i using Fin.cases
      · change W ≤ p.1 ∧ p.1 ≤ W + H ∧ 0 ≤ p.2 ∧ p.2 ≤ 0 + H at hi
        exact ⟨hw.le.trans hi.1, hi.2.1, hi.2.2.1, by simpa using hi.2.2.2⟩
      · rename_i j
        have h := T.tile_subset j hi
        exact ⟨h.1, h.2.1.trans (le_add_of_nonneg_right ht.le), h.2.2⟩

theorem Tiling.adjoinRight_perfect (T : Tiling W H n) (hp : T.IsPerfect)
    (hlt : W < H) : T.adjoinRight.IsPerfect := by
  have small (i : Fin n) := (T.side_le_width i).trans_lt hlt
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun _ => rfl
  · rename_i k
    exact fun h => ((small k).ne h.symm).elim
  · rename_i k
    exact fun h => ((small k).ne h).elim
  · rename_i k l
    intro h
    change (T.tile k).side = (T.tile l).side at h
    exact congrArg Fin.succ (hp h)

theorem Tiling.adjoinRight_composite (T : Tiling W H n) (hn : 1 < n) :
    T.adjoinRight.IsComposite := by
  let s := (Finset.univ : Finset (Fin (n + 1))).erase 0
  have hs : s.card = n := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have sub : s ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _, fun h => ?_⟩
    have h0 : (0 : Fin (n + 1)) ∈ s := h (Finset.mem_univ 0)
    exact (Finset.mem_erase.mp h0).1 rfl
  refine ⟨s, by omega, sub, 0, 0, W, H, T.width_pos, T.height_pos, ?_⟩
  ext p
  simp only [Set.mem_iUnion]
  have tr : p ∈ translatedRectangle 0 0 W H ↔ p ∈ rectangle W H := by
    simp [translatedRectangle, rectangle]
  rw [tr, T.cover]
  constructor
  · rintro ⟨i, hi, h⟩
    cases i using Fin.cases
    · exact ((Finset.mem_erase.mp hi).1 rfl).elim
    · rename_i j
      exact ⟨j, h⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩, hj⟩

/-- Starting with the certified 32 by 33 example, keep a tall rectangle
by transposing after each extension. -/
theorem exists_tall_perfect (k : ℕ) :
    ∃ w h : ℝ, w < h ∧ ∃ T : Tiling w h (9 + k), T.IsPerfect := by
  induction k with
  | zero => exact ⟨32, 33, by norm_num, example32x33, example32x33_isPerfect⟩
  | succ k ih =>
    obtain ⟨w, h, lt, T, hp⟩ := ih
    exact ⟨h, w + h, lt_add_of_pos_left h T.width_pos, T.adjoinRight.transpose,
      T.adjoinRight_perfect hp lt⟩

theorem exists_perfect_iff_nine_le (n : ℕ) :
    (1 < n ∧ ∃ w h : ℝ, ∃ T : Tiling w h n, T.IsPerfect) ↔ 9 ≤ n := by
  constructor
  · rintro ⟨hn, w, h, T, hp⟩
    exact T.nine_le_order_of_perfect hp hn
  · intro hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨w, h, _, T, hp⟩ := exists_tall_perfect k
    exact ⟨by omega, w, h, T, hp⟩

theorem exists_perfect_composite_iff_ten_le (n : ℕ) :
    (∃ w h : ℝ, ∃ T : Tiling w h n, T.IsPerfect ∧ T.IsComposite) ↔ 10 ≤ n := by
  constructor
  · rintro ⟨w, h, T, hp, hc⟩
    exact T.ten_le_order_of_perfect_composite hp hc
  · intro hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨w, h, lt, T, hp⟩ := exists_tall_perfect k
    rw [show 10 + k = 9 + k + 1 by omega]
    exact ⟨w + h, h, T.adjoinRight, T.adjoinRight_perfect hp lt,
      T.adjoinRight_composite (by omega)⟩

end Theorie.Pavages

#print axioms Theorie.Pavages.Tiling.nine_le_order_of_perfect
#print axioms Theorie.Pavages.Tiling.order_eq_one_or_nine_le
#print axioms Theorie.Pavages.least_nontrivial_perfect_order
#print axioms Theorie.Pavages.Square.rebase
#print axioms Theorie.Pavages.Square.rebase_carrier
#print axioms Theorie.Pavages.Square.rebase_interior
#print axioms Theorie.Pavages.Tiling.extract_rectangle
#print axioms Theorie.Pavages.Tiling.ten_le_order_of_perfect_composite
#print axioms Theorie.Pavages.Tiling.simple_of_perfect_order_nine
#print axioms Theorie.Pavages.example32x33_isSimple
#print axioms Theorie.Pavages.Tiling.adjoinRight
#print axioms Theorie.Pavages.Tiling.adjoinRight_perfect
#print axioms Theorie.Pavages.Tiling.adjoinRight_composite
#print axioms Theorie.Pavages.exists_tall_perfect
#print axioms Theorie.Pavages.exists_perfect_iff_nine_le
#print axioms Theorie.Pavages.exists_perfect_composite_iff_ten_le
