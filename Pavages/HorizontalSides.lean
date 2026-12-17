import Pavages.Bounds
import Fondations.HorizontalSegments

/-! # Horizontal sides of a square tiling

The intersection graph has one vertex per indexed side. Its components will be
the vertices of the electrical network. Point contacts count as intersections.
See THEOREMES.md, 034–037 and B02 §§1.1–1.2.
-/

open Set Theorie.Topologie
namespace Theorie.Pavages
namespace HorizontalSides

/-- The lower or upper edge of a tile. -/
inductive HorizontalSide where
  | lower
  | upper
  deriving DecidableEq

/-- Explicit enumeration of the two horizontal sides. -/
instance horizontalSideFintype : Fintype HorizontalSide where
  elems := {HorizontalSide.lower, HorizontalSide.upper}
  complete := by
    intro k
    cases k <;> simp

/-- Keep both occurrences of a shared side. -/
abbrev SideIndex (n : ℕ) := Fin n × HorizontalSide

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Vertical coordinate of an indexed side. -/
def sideHeight (j : SideIndex n) : ℝ :=
  match j.2 with
  | .lower => (T.tile j.1).y
  | .upper => (T.tile j.1).y + (T.tile j.1).side

/-- Closed horizontal segment, including both endpoints. -/
def sideSet (j : SideIndex n) : Set (ℝ × ℝ) :=
  Icc (T.tile j.1).x ((T.tile j.1).x + (T.tile j.1).side) ×ˢ
    ({sideHeight T j} : Set ℝ)

/-- A component of the intersection graph of the horizontal sides. -/
abbrev HComponent := (intersectionGraph (sideSet T)).ConnectedComponent

/-- Union of the sides in this component. -/
def support (c : HComponent T) := componentUnion (sideSet T) c

theorem side_closed (j : SideIndex n) : IsClosed (sideSet T j) :=
  isClosed_Icc.prod isClosed_singleton

theorem side_connected (j : SideIndex n) : IsConnected (sideSet T j) :=
  (isConnected_Icc (le_add_of_nonneg_right (T.tile j.1).side_pos.le)).prod
    isConnected_singleton

theorem side_subset_tile (j : SideIndex n) :
    sideSet T j ⊆ (T.tile j.1).carrier := by
  rcases j with ⟨i, k⟩
  intro p hp
  have hx : (T.tile i).x ≤ p.1 ∧ p.1 ≤ (T.tile i).x + (T.tile i).side := hp.1
  have hy : p.2 = sideHeight T (i, k) := hp.2
  refine ⟨hx.1, hx.2, ?_, ?_⟩ <;>
    cases k <;> simp only [sideHeight] at hy <;> linarith [(T.tile i).side_pos]

/-- The graph component represents the relative topological component. -/
theorem support_eq_component (c : HComponent T) {p : ℝ × ℝ}
    (hp : p ∈ support T c) :
    support T c = connectedComponentIn (⋃ j, sideSet T j) p :=
  componentUnion_eq_connectedComponentIn (sideSet T) (side_closed T)
    (side_connected T) c hp

/-- Every component contains a complete side of positive length. -/
theorem support_segment (c : HComponent T) :
    ∃ a b h : ℝ, a < b ∧ support T c = Icc a b ×ˢ ({h} : Set ℝ) := by
  obtain ⟨a, b, h, _, he⟩ := horizontal_component
    (fun j : SideIndex n => (T.tile j.1).x)
    (fun j => (T.tile j.1).x + (T.tile j.1).side)
    (sideHeight T) (fun j => le_add_of_nonneg_right (T.tile j.1).side_pos.le) c
  change support T c = Icc a b ×ˢ ({h} : Set ℝ) at he
  obtain ⟨j, hj⟩ := c.nonempty_supp
  let s := T.tile j.1
  have inside (x : ℝ) (hx : x ∈ Icc s.x (s.x + s.side)) : x ∈ Icc a b := by
    have hp : (x, sideHeight T j) ∈ support T c :=
      (mem_componentUnion (sideSet T) c _).mpr ⟨j, hj, hx, rfl⟩
    rw [he] at hp
    exact hp.1
  have hlt : s.x < s.x + s.side := lt_add_of_pos_right _ s.side_pos
  exact ⟨a, b, h, lt_of_le_of_lt (inside s.x ⟨le_rfl, hlt.le⟩).1
    (hlt.trans_le (inside _ ⟨hlt.le, le_rfl⟩).2), he⟩

/-- The second projection is constant with a unique value on the support. -/
theorem unique_height (c : HComponent T) :
    ∃! h : ℝ, ∀ p ∈ support T c, p.2 = h := by
  obtain ⟨a, b, h, hab, hs⟩ := support_segment T c
  rw [hs]
  refine ⟨h, fun p hp => hp.2, ?_⟩
  intro y hy
  exact (hy (a, h) ⟨⟨le_rfl, hab.le⟩, rfl⟩).symm

theorem boundary_subset {h : ℝ} (hh : h = 0 ∨ h = H) :
    Icc (0 : ℝ) W ×ˢ ({h} : Set ℝ) ⊆ ⋃ j, sideSet T j := by
  intro p hp
  have hx : 0 ≤ p.1 ∧ p.1 ≤ W := hp.1
  have hy : p.2 = h := hp.2
  have hb : 0 ≤ p.2 ∧ p.2 ≤ H := by
    rcases hh with h0 | hH <;> constructor <;> linarith [T.height_pos]
  obtain ⟨i, hi⟩ := (T.cover p).mp ⟨hx.1, hx.2, hb⟩
  change (T.tile i).x ≤ p.1 ∧ p.1 ≤ (T.tile i).x + (T.tile i).side ∧
    (T.tile i).y ≤ p.2 ∧ p.2 ≤ (T.tile i).y + (T.tile i).side at hi
  obtain ⟨_, hlo, _, hhi⟩ := T.coord_bounds i
  apply Set.mem_iUnion.mpr
  rcases hh with h0 | hH
  · refine ⟨(i, .lower), ⟨hi.1, hi.2.1⟩, ?_⟩
    change p.2 = (T.tile i).y
    linarith [hi.2.2.1]
  · refine ⟨(i, .upper), ⟨hi.1, hi.2.1⟩, ?_⟩
    change p.2 = (T.tile i).y + (T.tile i).side
    linarith [hi.2.2.2]

/-- Each horizontal boundary of the rectangle is the support of exactly one component. -/
theorem unique_boundary_component {h : ℝ} (hh : h = 0 ∨ h = H) :
    ∃! c : HComponent T, support T c = Icc (0 : ℝ) W ×ˢ ({h} : Set ℝ) := by
  let R := Icc (0 : ℝ) W ×ˢ ({h} : Set ℝ)
  have hp : ((0 : ℝ), h) ∈ R := ⟨⟨le_rfl, T.width_pos.le⟩, rfl⟩
  have hsub : R ⊆ ⋃ j, sideSet T j := boundary_subset T hh
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hsub hp)
  let c := (intersectionGraph (sideSet T)).connectedComponentMk j
  have hc : ((0 : ℝ), h) ∈ support T c :=
    (mem_componentUnion (sideSet T) c _).mpr ⟨j, rfl, hj⟩
  have he : support T c = R := by
    apply le_antisymm
    · obtain ⟨y, hy, _⟩ := unique_height T c
      intro q hq
      obtain ⟨k, _, hk⟩ := (mem_componentUnion (sideSet T) c q).mp hq
      have hb := T.tile_subset k.1 (side_subset_tile T k hk)
      exact ⟨⟨hb.1, hb.2.1⟩, (hy q hq).trans (hy _ hc).symm⟩
    · rw [support_eq_component T c hc]
      have hr : IsConnected R :=
        (isConnected_Icc T.width_pos.le).prod isConnected_singleton
      exact hr.isPreconnected.subset_connectedComponentIn hp hsub
  refine ⟨c, he, ?_⟩
  intro d hd
  exact componentUnion_injective (sideSet T) (side_connected T)
    (show support T d = support T c from hd.trans he.symm)

end HorizontalSides

#print axioms HorizontalSides.horizontalSideFintype
#print axioms HorizontalSides.side_closed
#print axioms HorizontalSides.side_connected
#print axioms HorizontalSides.side_subset_tile
#print axioms HorizontalSides.support_eq_component
#print axioms HorizontalSides.support_segment
#print axioms HorizontalSides.unique_height
#print axioms HorizontalSides.boundary_subset
#print axioms HorizontalSides.unique_boundary_component

end Theorie.Pavages
