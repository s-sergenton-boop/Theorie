import Pavages.CriticalLevels
import Reseaux.Basic

open scoped BigOperators

namespace Theorie.Pavages

open Theorie.Reseaux

/-- Finite set of horizontal levels, including the two boundary levels. -/
noncomputable def Tiling.levelSet {W H : ℝ} {n : ℕ} (T : Tiling W H n) : Finset ℝ := by
  classical
  exact insert 0 (insert H ((Finset.univ.image (fun i : Fin n => (T.tile i).y)) ∪
    (Finset.univ.image (fun i : Fin n => (T.tile i).y + (T.tile i).side))))

/-- Vertices of the level network. -/
abbrev Tiling.Level {W H : ℝ} {n : ℕ} (T : Tiling W H n) :=
  {h : ℝ // h ∈ T.levelSet}

/-- Bottom and top vertices. -/
noncomputable def Tiling.bottomLevel {W H : ℝ} {n : ℕ} (T : Tiling W H n) : T.Level :=
  ⟨0, by
    classical
    simp [Tiling.levelSet]⟩

noncomputable def Tiling.topLevel {W H : ℝ} {n : ℕ} (T : Tiling W H n) : T.Level :=
  ⟨H, by
    classical
    simp [Tiling.levelSet]⟩

/-- The lower endpoint of the edge corresponding to a tile. -/
noncomputable def Tiling.lowerLevel {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (i : Fin n) : T.Level := by
  classical
  refine ⟨(T.tile i).y, ?_⟩
  unfold Tiling.levelSet
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))

/-- The upper endpoint of the edge corresponding to a tile. -/
noncomputable def Tiling.upperLevel {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (i : Fin n) : T.Level := by
  classical
  refine ⟨(T.tile i).y + (T.tile i).side, ?_⟩
  unfold Tiling.levelSet
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))

/-- Network obtained by identifying all horizontal segments at equal heights. -/
noncomputable def Tiling.levelNetwork {W H : ℝ} {n : ℕ} (T : Tiling W H n) :
    Network T.Level (Fin n) :=
  ⟨T.upperLevel, T.lowerLevel⟩

/-- Geometric potential is the real height of a vertex. -/
def Tiling.levelPotential {W H : ℝ} {n : ℕ} {T : Tiling W H n} (v : T.Level) : ℝ := v.val

/-- All vertices lie between the two boundaries. -/
theorem Tiling.level_bounds {W H : ℝ} {n : ℕ} (T : Tiling W H n) (v : T.Level) :
    0 ≤ v.val ∧ v.val ≤ H := by
  classical
  have hv := v.property
  simp only [Tiling.levelSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hv
  rcases hv with h | h | ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [h]; exact ⟨le_rfl, T.height_pos.le⟩
  · rw [h]; exact ⟨T.height_pos.le, le_rfl⟩
  · rw [← hi]
    have hb := T.coord_bounds i
    exact ⟨hb.2.1, by linarith [hb.2.2.2, (T.tile i).side_pos]⟩
  · rw [← hi]
    have hb := T.coord_bounds i
    exact ⟨by linarith [hb.2.1, (T.tile i).side_pos], hb.2.2.2⟩

/-- The edge currents equal the positive side lengths of the tiles. -/
theorem Tiling.levelNetwork_current {W H : ℝ} {n : ℕ} (T : Tiling W H n) (i : Fin n) :
    T.levelNetwork.current (Tiling.levelPotential (T := T)) i = (T.tile i).side := by
  change (T.tile i).y + (T.tile i).side - (T.tile i).y = (T.tile i).side
  ring

/-- The level network has no loops. -/
theorem Tiling.levelNetwork_no_loop {W H : ℝ} {n : ℕ} (T : Tiling W H n) (i : Fin n) :
    T.levelNetwork.tail i ≠ T.levelNetwork.head i := by
  intro h
  have hv := congrArg Subtype.val h
  change (T.tile i).y + (T.tile i).side = (T.tile i).y at hv
  linarith [(T.tile i).side_pos]

/-- Divergence is ending length minus starting length at a given level. -/
theorem Tiling.levelNetwork_divergence {W H : ℝ} {n : ℕ} (T : Tiling W H n) (v : T.Level) :
    T.levelNetwork.divergence (Tiling.levelPotential (T := T)) v =
      (∑ i : Fin n, T.endingLength v.val i) - ∑ i : Fin n, T.startingLength v.val i := by
  classical
  have he (i : Fin n) : T.levelNetwork.tail i = v ↔
      (T.tile i).y + (T.tile i).side = v.val := by
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  have hs (i : Fin n) : T.levelNetwork.head i = v ↔ (T.tile i).y = v.val := by
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  simp only [Network.divergence, Tiling.levelNetwork_current, he, hs,
    Tiling.endingLength, Tiling.startingLength]

/-- Kirchhoff's current law at an interior vertex. -/
theorem Tiling.levelNetwork_kirchhoff {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (v : T.Level) (h0 : 0 < v.val) (hH : v.val < H) :
    T.levelNetwork.divergence (Tiling.levelPotential (T := T)) v = 0 := by
  rw [T.levelNetwork_divergence, T.level_balance _ h0 hH, sub_self]

/-- Current enters the level network at the top. -/
theorem Tiling.levelNetwork_top {W H : ℝ} {n : ℕ} (T : Tiling W H n) :
    T.levelNetwork.divergence (Tiling.levelPotential (T := T)) T.topLevel = W := by
  rw [T.levelNetwork_divergence]
  change (∑ i : Fin n, T.endingLength H i) - (∑ i : Fin n, T.startingLength H i) = W
  simp [T.top_flux, T.top_starting_zero]

/-- Current leaves the level network at the bottom. -/
theorem Tiling.levelNetwork_bottom {W H : ℝ} {n : ℕ} (T : Tiling W H n) :
    T.levelNetwork.divergence (Tiling.levelPotential (T := T)) T.bottomLevel = -W := by
  rw [T.levelNetwork_divergence]
  change (∑ i : Fin n, T.endingLength 0 i) - (∑ i : Fin n, T.startingLength 0 i) = -W
  simp [T.bottom_flux, T.bottom_ending_zero]

#print axioms Tiling.levelSet
#print axioms Tiling.levelNetwork
#print axioms Tiling.level_bounds
#print axioms Tiling.levelNetwork_current
#print axioms Tiling.levelNetwork_no_loop
#print axioms Tiling.levelNetwork_divergence
#print axioms Tiling.levelNetwork_kirchhoff
#print axioms Tiling.levelNetwork_top
#print axioms Tiling.levelNetwork_bottom

end Theorie.Pavages
