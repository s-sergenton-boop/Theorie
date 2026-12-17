import Pavages.Bounds

namespace Theorie.Pavages

/-- A square admits the tiling consisting of itself. -/
def Tiling.single (s : ℝ) (hs : 0 < s) : Tiling s s 1 where
  width_pos := hs
  height_pos := hs
  tile := fun _ => ⟨0, 0, s, hs⟩
  interiors_disjoint := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  cover := by
    intro p
    constructor
    · intro hp
      refine ⟨0, ?_⟩
      simpa [rectangle, Square.carrier] using hp
    · rintro ⟨i, hi⟩
      simpa [rectangle, Square.carrier] using hi

/-- Every tiling of order one is perfect. -/
theorem Tiling.order_one_isPerfect {W H : ℝ} (T : Tiling W H 1) :
    T.IsPerfect := by
  intro i j _
  exact Subsingleton.elim i j

/-- The sole tile of an order-one tiling covers the entire rectangle. -/
theorem Tiling.single_carrier_eq {W H : ℝ} (T : Tiling W H 1) :
    (T.tile 0).carrier = rectangle W H := by
  ext p
  constructor
  · intro hp
    exact T.tile_subset 0 hp
  · intro hp
    obtain ⟨i, hi⟩ := (T.cover p).mp hp
    have he : i = 0 := Subsingleton.elim i 0
    simpa only [he] using hi

/-- The lower-left corner of the sole tile is the origin. -/
theorem Tiling.order_one_origin {W H : ℝ} (T : Tiling W H 1) :
    (T.tile 0).x = 0 ∧ (T.tile 0).y = 0 := by
  have hp : ((0 : ℝ), (0 : ℝ)) ∈ rectangle W H :=
    ⟨le_rfl, T.width_pos.le, le_rfl, T.height_pos.le⟩
  have h : ((0 : ℝ), (0 : ℝ)) ∈ (T.tile 0).carrier := by
    rw [T.single_carrier_eq]
    exact hp
  change (T.tile 0).x ≤ 0 ∧ 0 ≤ (T.tile 0).x + (T.tile 0).side ∧
    (T.tile 0).y ≤ 0 ∧ 0 ≤ (T.tile 0).y + (T.tile 0).side at h
  obtain ⟨hx, hy, _, _⟩ := T.coord_bounds 0
  exact ⟨le_antisymm h.1 hx, le_antisymm h.2.2.1 hy⟩

/-- The width and height equal the side of the sole tile. -/
theorem Tiling.order_one_dimensions {W H : ℝ} (T : Tiling W H 1) :
    W = (T.tile 0).side ∧ H = (T.tile 0).side := by
  have hp : (W, H) ∈ rectangle W H :=
    ⟨T.width_pos.le, le_rfl, T.height_pos.le, le_rfl⟩
  have h : (W, H) ∈ (T.tile 0).carrier := by
    rw [T.single_carrier_eq]
    exact hp
  change (T.tile 0).x ≤ W ∧ W ≤ (T.tile 0).x + (T.tile 0).side ∧
    (T.tile 0).y ≤ H ∧ H ≤ (T.tile 0).y + (T.tile 0).side at h
  obtain ⟨hx, hy⟩ := T.order_one_origin
  constructor
  · exact le_antisymm (by linarith [h.2.1]) (T.side_le_width 0)
  · exact le_antisymm (by linarith [h.2.2.2]) (T.side_le_height 0)

/-- A rectangle of positive dimensions has a tiling of order one iff it is a square. -/
theorem nonempty_tiling_one_iff {W H : ℝ} (hW : 0 < W) :
    Nonempty (Tiling W H 1) ↔ W = H := by
  constructor
  · rintro ⟨T⟩
    exact T.order_one_dimensions.1.trans T.order_one_dimensions.2.symm
  · intro h
    subst H
    exact ⟨Tiling.single W hW⟩

#print axioms Tiling.single
#print axioms Tiling.order_one_isPerfect
#print axioms Tiling.single_carrier_eq
#print axioms Tiling.order_one_origin
#print axioms Tiling.order_one_dimensions
#print axioms nonempty_tiling_one_iff

end Theorie.Pavages
