import Pavages.Area

/-! # Certification of finite square tilings by area -/
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Theorie.Pavages

/-- A square is a closed subset of the plane. -/
theorem Square.carrier_isClosed (s : Square) : IsClosed s.carrier := by
  have he : s.carrier = Set.Icc s.x (s.x + s.side) ×ˢ
      Set.Icc s.y (s.y + s.side) := by
    ext p
    change (s.x ≤ p.1 ∧ p.1 ≤ s.x + s.side ∧ s.y ≤ p.2 ∧
      p.2 ≤ s.y + s.side) ↔ ((s.x ≤ p.1 ∧ p.1 ≤ s.x + s.side) ∧
      (s.y ≤ p.2 ∧ p.2 ≤ s.y + s.side))
    tauto
  rw [he]
  exact isClosed_Icc.prod isClosed_Icc

/-- The open rectangle is dense in the corresponding closed rectangle. -/
theorem closure_open_rectangle {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    closure (Set.Ioo (0 : ℝ) W ×ˢ Set.Ioo (0 : ℝ) H) = rectangle W H := by
  rw [closure_prod_eq, closure_Ioo hW.ne, closure_Ioo hH.ne]
  ext p
  change ((0 ≤ p.1 ∧ p.1 ≤ W) ∧ (0 ≤ p.2 ∧ p.2 ≤ H)) ↔
    (0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ H)
  tauto

/-- The union of finitely many squares with disjoint interiors has the sum of their areas. -/
theorem volume_square_union {n : ℕ} (a : Fin n → Square)
    (hd : ∀ i j, i ≠ j → Disjoint (a i).interior (a j).interior) :
    volume (⋃ i, (a i).carrier) = ENNReal.ofReal (∑ i, (a i).area) := by
  classical
  have he : volume (⋃ i, (a i).interior) = volume (⋃ i, (a i).carrier) := by
    apply measure_iUnion_congr_of_subset
    · intro i
      exact (a i).interior_subset_carrier
    · intro i
      exact le_of_eq (by rw [Square.volume_carrier, Square.volume_interior])
  have hp : Pairwise (fun i j : Fin n => Disjoint (a i).interior (a j).interior) := by
    intro i j hij
    exact hd i j hij
  rw [← he, measure_iUnion hp (fun i => (a i).measurableSet_interior), tsum_fintype]
  simp only [Square.volume_interior]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (a i).area_pos.le)]

/-- Area equality, containment and disjoint interiors imply exact coverage. -/
theorem rectangle_eq_iUnion_of_area {W H : ℝ} {n : ℕ}
    (a : Fin n → Square) (hW : 0 < W) (hH : 0 < H)
    (hs : ∀ i, (a i).carrier ⊆ rectangle W H)
    (hd : ∀ i j, i ≠ j → Disjoint (a i).interior (a j).interior)
    (ha : W * H = ∑ i, (a i).area) :
    rectangle W H = ⋃ i, (a i).carrier := by
  classical
  let C : Set (ℝ × ℝ) := ⋃ i, (a i).carrier
  let U : Set (ℝ × ℝ) := Set.Ioo 0 W ×ˢ Set.Ioo 0 H
  have hC : IsClosed C := by
    dsimp [C]
    exact isClosed_iUnion_of_finite (fun i => (a i).carrier_isClosed)
  have hsub : C ⊆ rectangle W H := by
    intro p hp
    change p ∈ ⋃ i, (a i).carrier at hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact hs i hi
  have hv : volume C = volume (rectangle W H) := by
    change volume (⋃ i, (a i).carrier) = volume (rectangle W H)
    rw [volume_square_union a hd, rectangle_volume W H hW.le, ha]
  have hfin : volume C ≠ ⊤ := by
    rw [hv, rectangle_volume W H hW.le]
    exact ENNReal.ofReal_ne_top
  have hnull : volume (rectangle W H \ C) = 0 := by
    rw [measure_sdiff hsub hC.measurableSet.nullMeasurableSet hfin, hv, tsub_self]
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUR : U ⊆ rectangle W H := by
    intro p hp
    change (0 < p.1 ∧ p.1 < W) ∧ (0 < p.2 ∧ p.2 < H) at hp
    change 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ H
    exact ⟨hp.1.1.le, hp.1.2.le, hp.2.1.le, hp.2.2.le⟩
  have hnullU : volume (U \ C) = 0 := by
    apply measure_mono_null _ hnull
    intro p hp
    exact ⟨hUR hp.1, hp.2⟩
  have hempty : U \ C = ∅ := (hU.sdiff hC).eq_empty_of_measure_zero hnullU
  have hUC : U ⊆ C := by
    intro p hp
    by_contra hn
    have hb : p ∈ U \ C := ⟨hp, hn⟩
    rw [hempty] at hb
    exact hb
  have hcl : closure U ⊆ C := closure_minimal hUC hC
  rw [show closure U = rectangle W H from closure_open_rectangle hW hH] at hcl
  exact le_antisymm hcl hsub

/-- Axis separation implies disjoint interiors. -/
theorem Square.disjoint_of_separated (a b : Square)
    (h : a.x + a.side ≤ b.x ∨ b.x + b.side ≤ a.x ∨
      a.y + a.side ≤ b.y ∨ b.y + b.side ≤ a.y) :
    Disjoint a.interior b.interior := by
  apply Set.disjoint_left.mpr
  intro p ha hb
  change a.x < p.1 ∧ p.1 < a.x + a.side ∧ a.y < p.2 ∧ p.2 < a.y + a.side at ha
  change b.x < p.1 ∧ p.1 < b.x + b.side ∧ b.y < p.2 ∧ p.2 < b.y + b.side at hb
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb1, hb2, hb3, hb4⟩
  rcases h with h | h | h | h <;> linarith

/-- Construct a tiling from coordinate inequalities, separation and area equality. -/
noncomputable def Tiling.ofCertificate {W H : ℝ} {n : ℕ}
    (a : Fin n → Square) (hW : 0 < W) (hH : 0 < H)
    (hb : ∀ i, 0 ≤ (a i).x ∧ 0 ≤ (a i).y ∧
      (a i).x + (a i).side ≤ W ∧ (a i).y + (a i).side ≤ H)
    (hs : ∀ i j, i ≠ j → (a i).x + (a i).side ≤ (a j).x ∨
      (a j).x + (a j).side ≤ (a i).x ∨
      (a i).y + (a i).side ≤ (a j).y ∨ (a j).y + (a j).side ≤ (a i).y)
    (ha : W * H = ∑ i, (a i).area) : Tiling W H n := by
  have hc : ∀ i, (a i).carrier ⊆ rectangle W H := by
    intro i p hp
    change (a i).x ≤ p.1 ∧ p.1 ≤ (a i).x + (a i).side ∧
      (a i).y ≤ p.2 ∧ p.2 ≤ (a i).y + (a i).side at hp
    change 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ H
    obtain ⟨hx, hy, hx', hy'⟩ := hb i
    exact ⟨hx.trans hp.1, hp.2.1.trans hx', hy.trans hp.2.2.1, hp.2.2.2.trans hy'⟩
  have hd : ∀ i j, i ≠ j → Disjoint (a i).interior (a j).interior := by
    intro i j hij
    exact Square.disjoint_of_separated (a i) (a j) (hs i j hij)
  refine ⟨hW, hH, a, hd, ?_⟩
  intro p
  rw [rectangle_eq_iUnion_of_area a hW hH hc hd ha, Set.mem_iUnion]

/-- Natural-number data used for decidable certificates. -/
structure NatSquare where
  x : ℕ
  y : ℕ
  side : ℕ

/-- Interpret the integer data as a real square. -/
noncomputable def NatSquare.toSquare (a : NatSquare) (h : 0 < a.side) : Square :=
  ⟨a.x, a.y, a.side, by exact_mod_cast h⟩

/-- Construct a real tiling using only a finite certificate on natural numbers. -/
noncomputable def Tiling.ofNatCertificate {W H n : ℕ}
    (a : Fin n → NatSquare) (hW : 0 < W) (hH : 0 < H)
    (hp : ∀ i, 0 < (a i).side)
    (hb : ∀ i, (a i).x + (a i).side ≤ W ∧ (a i).y + (a i).side ≤ H)
    (hs : ∀ i j, i ≠ j → (a i).x + (a i).side ≤ (a j).x ∨
      (a j).x + (a j).side ≤ (a i).x ∨
      (a i).y + (a i).side ≤ (a j).y ∨ (a j).y + (a j).side ≤ (a i).y)
    (ha : W * H = ∑ i, (a i).side ^ 2) : Tiling (W : ℝ) (H : ℝ) n := by
  let s : Fin n → Square := fun i => (a i).toSquare (hp i)
  refine Tiling.ofCertificate s (by exact_mod_cast hW) (by exact_mod_cast hH) ?_ ?_ ?_
  · intro i
    change 0 ≤ ((a i).x : ℝ) ∧ 0 ≤ ((a i).y : ℝ) ∧
      ((a i).x : ℝ) + ((a i).side : ℝ) ≤ (W : ℝ) ∧
      ((a i).y : ℝ) + ((a i).side : ℝ) ≤ (H : ℝ)
    exact ⟨by positivity, by positivity, by exact_mod_cast (hb i).1,
      by exact_mod_cast (hb i).2⟩
  · intro i j hij
    change ((a i).x : ℝ) + ((a i).side : ℝ) ≤ ((a j).x : ℝ) ∨
      ((a j).x : ℝ) + ((a j).side : ℝ) ≤ ((a i).x : ℝ) ∨
      ((a i).y : ℝ) + ((a i).side : ℝ) ≤ ((a j).y : ℝ) ∨
      ((a j).y : ℝ) + ((a j).side : ℝ) ≤ ((a i).y : ℝ)
    rcases hs i j hij with h | h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
  · change (W : ℝ) * (H : ℝ) = ∑ i, ((a i).side : ℝ) ^ 2
    have hr := congrArg (fun k : ℕ => (k : ℝ)) ha
    push_cast at hr
    exact hr

#print axioms Square.carrier_isClosed
#print axioms closure_open_rectangle
#print axioms volume_square_union
#print axioms rectangle_eq_iUnion_of_area
#print axioms Square.disjoint_of_separated
#print axioms Tiling.ofCertificate
#print axioms NatSquare.toSquare
#print axioms Tiling.ofNatCertificate

end Theorie.Pavages
