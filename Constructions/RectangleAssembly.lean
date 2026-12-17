import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.CompletePartialOrder
import Pavages.Bounds

/-! # Finite assembly of rectangular regions
Auxiliary rectangular cells are not a change to the square tiling definition. -/
namespace Theorie.Pavages
open scoped BigOperators

/-- A positive axis-aligned rectangular cell. -/
structure RectangleCell where
  x : ℝ
  y : ℝ
  width : ℝ
  height : ℝ
  width_pos : 0 < width
  height_pos : 0 < height

def RectangleCell.carrier (R : RectangleCell) : Set (ℝ × ℝ) :=
  {p | R.x ≤ p.1 ∧ p.1 ≤ R.x + R.width ∧ R.y ≤ p.2 ∧ p.2 ≤ R.y + R.height}

def RectangleCell.interior (R : RectangleCell) : Set (ℝ × ℝ) :=
  {p | R.x < p.1 ∧ p.1 < R.x + R.width ∧ R.y < p.2 ∧ p.2 < R.y + R.height}

def Square.toCell (s : Square) : RectangleCell :=
  ⟨s.x, s.y, s.side, s.side, s.side_pos, s.side_pos⟩

@[simp] theorem Square.toCell_carrier (s : Square) : s.toCell.carrier = s.carrier := rfl

@[simp] theorem Square.toCell_interior (s : Square) : s.toCell.interior = s.interior := rfl

/-- Translate a square by a vector. -/
def Square.translateBy (s : Square) (x y : ℝ) : Square :=
  ⟨s.x + x, s.y + y, s.side, s.side_pos⟩

@[simp] theorem Square.translateBy_side (s : Square) (x y : ℝ) :
    (s.translateBy x y).side = s.side := rfl

theorem Square.mem_translateBy_carrier (s : Square) (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ (s.translateBy x y).carrier ↔ (p.1 - x, p.2 - y) ∈ s.carrier := by
  change (s.x + x ≤ p.1 ∧ p.1 ≤ s.x + x + s.side ∧ s.y + y ≤ p.2 ∧ p.2 ≤ s.y + y + s.side) ↔
    (s.x ≤ p.1 - x ∧ p.1 - x ≤ s.x + s.side ∧ s.y ≤ p.2 - y ∧ p.2 - y ≤ s.y + s.side)
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Square.mem_translateBy_interior (s : Square) (x y : ℝ) (p : ℝ × ℝ) :
    p ∈ (s.translateBy x y).interior ↔ (p.1 - x, p.2 - y) ∈ s.interior := by
  change (s.x + x < p.1 ∧ p.1 < s.x + x + s.side ∧ s.y + y < p.2 ∧ p.2 < s.y + y + s.side) ↔
    (s.x < p.1 - x ∧ p.1 - x < s.x + s.side ∧ s.y < p.2 - y ∧ p.2 - y < s.y + s.side)
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem RectangleCell.mem_carrier_iff (R : RectangleCell) (p : ℝ × ℝ) :
    p ∈ R.carrier ↔ (p.1 - R.x, p.2 - R.y) ∈ rectangle R.width R.height := by
  change (R.x ≤ p.1 ∧ p.1 ≤ R.x + R.width ∧ R.y ≤ p.2 ∧ p.2 ≤ R.y + R.height) ↔
    (0 ≤ p.1 - R.x ∧ p.1 - R.x ≤ R.width ∧ 0 ≤ p.2 - R.y ∧ p.2 - R.y ≤ R.height)
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem RectangleCell.tile_carrier_subset (R : RectangleCell) {n : ℕ}
    (T : Tiling R.width R.height n) (i : Fin n) :
    ((T.tile i).translateBy R.x R.y).carrier ⊆ R.carrier := by
  intro p hp
  exact (R.mem_carrier_iff p).mpr (T.tile_subset i (((T.tile i).mem_translateBy_carrier R.x R.y p).mp hp))

theorem RectangleCell.tile_interior_subset (R : RectangleCell) {n : ℕ}
    (T : Tiling R.width R.height n) (i : Fin n) :
    ((T.tile i).translateBy R.x R.y).interior ⊆ R.interior := by
  intro p hp
  have h := ((T.tile i).mem_translateBy_interior R.x R.y p).mp hp
  obtain ⟨hx,hy,hx',hy'⟩ := T.coord_bounds i
  change (T.tile i).x < p.1 - R.x ∧ p.1 - R.x < (T.tile i).x + (T.tile i).side ∧
    (T.tile i).y < p.2 - R.y ∧ p.2 - R.y < (T.tile i).y + (T.tile i).side at h
  change R.x < p.1 ∧ p.1 < R.x + R.width ∧ R.y < p.2 ∧ p.2 < R.y + R.height
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩

theorem RectangleCell.cover_tiles (R : RectangleCell) {n : ℕ}
    (T : Tiling R.width R.height n) (p : ℝ × ℝ) :
    p ∈ R.carrier ↔ ∃ i, p ∈ ((T.tile i).translateBy R.x R.y).carrier := by
  rw [R.mem_carrier_iff, T.cover]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i, ((T.tile i).mem_translateBy_carrier R.x R.y p).mpr hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i, ((T.tile i).mem_translateBy_carrier R.x R.y p).mp hi⟩

/-- An indexed covering by rectangular cells, whose open interiors are disjoint. -/
structure RectanglePartition (W H : ℝ) (ι : Type*) where
  width_pos : 0 < W
  height_pos : 0 < H
  cell : ι → RectangleCell
  interiors_disjoint : ∀ i j, i ≠ j → Disjoint (cell i).interior (cell j).interior
  cover : ∀ p : ℝ × ℝ, p ∈ rectangle W H ↔ ∃ i, p ∈ (cell i).carrier

variable {W H : ℝ} {ι : Type*} {n : ℕ}

def Tiling.toRectanglePartition (T : Tiling W H n) : RectanglePartition W H (Fin n) where
  width_pos := T.width_pos
  height_pos := T.height_pos
  cell := fun i => (T.tile i).toCell
  interiors_disjoint := T.interiors_disjoint
  cover := T.cover

/-- Assemble a family of square tilings of the cells. The equivalence fixes the indexing. -/
def RectanglePartition.assemble (R : RectanglePartition W H ι) (m : ι → ℕ)
    (S : ∀ i, Tiling (R.cell i).width (R.cell i).height (m i))
    (e : Fin n ≃ (Σ i, Fin (m i))) : Tiling W H n where
  width_pos := R.width_pos
  height_pos := R.height_pos
  tile := fun k => ((S (e k).1).tile (e k).2).translateBy (R.cell (e k).1).x (R.cell (e k).1).y
  interiors_disjoint := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro p ha hb
    have hneq : e a ≠ e b := fun h => hab (e.injective h)
    change p ∈ (((S (e a).1).tile (e a).2).translateBy (R.cell (e a).1).x (R.cell (e a).1).y).interior at ha
    change p ∈ (((S (e b).1).tile (e b).2).translateBy (R.cell (e b).1).x (R.cell (e b).1).y).interior at hb
    generalize e a = u at ha hneq
    generalize e b = v at hb hneq
    obtain ⟨i,j⟩ := u
    obtain ⟨k,l⟩ := v
    by_cases h : i = k
    · subst k
      have hjl : j ≠ l := fun he => hneq (by cases he; rfl)
      exact Set.disjoint_left.mp ((S i).interiors_disjoint j l hjl)
        ((((S i).tile j).mem_translateBy_interior _ _ p).mp ha)
        ((((S i).tile l).mem_translateBy_interior _ _ p).mp hb)
    · exact Set.disjoint_left.mp (R.interiors_disjoint i k h)
        ((R.cell i).tile_interior_subset (S i) j ha)
        ((R.cell k).tile_interior_subset (S k) l hb)
  cover := by
    intro p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := (R.cover p).mp hp
      obtain ⟨j,hj⟩ := ((R.cell i).cover_tiles (S i) p).mp hi
      refine ⟨e.symm ⟨i,j⟩, ?_⟩
      rw [e.apply_symm_apply]
      exact hj
    · rintro ⟨k,hk⟩
      exact (R.cover p).mpr ⟨(e k).1, (R.cell (e k).1).tile_carrier_subset (S (e k).1) (e k).2 hk⟩

@[simp] theorem RectanglePartition.assemble_side (R : RectanglePartition W H ι) (m : ι → ℕ)
    (S : ∀ i, Tiling (R.cell i).width (R.cell i).height (m i))
    (e : Fin n ≃ (Σ i, Fin (m i))) (k : Fin n) :
    ((R.assemble m S e).tile k).side = ((S (e k).1).tile (e k).2).side := rfl

theorem RectanglePartition.assemble_isPerfect_iff (R : RectanglePartition W H ι) (m : ι → ℕ)
    (S : ∀ i, Tiling (R.cell i).width (R.cell i).height (m i))
    (e : Fin n ≃ (Σ i, Fin (m i))) :
    (R.assemble m S e).IsPerfect ↔
      (∀ i, (S i).IsPerfect) ∧
      (∀ i k, i ≠ k → ∀ j l, ((S i).tile j).side ≠ ((S k).tile l).side) := by
  constructor
  · intro h
    have he : Function.Injective (fun u : Σ i, Fin (m i) => ((S u.1).tile u.2).side) := by
      intro a b hab
      let f : (Σ i, Fin (m i)) → ℝ := fun u => ((S u.1).tile u.2).side
      change f a = f b at hab
      have hs : ((R.assemble m S e).tile (e.symm a)).side =
          ((R.assemble m S e).tile (e.symm b)).side := by
        change f (e (e.symm a)) = f (e (e.symm b))
        exact (congrArg f (e.apply_symm_apply a)).trans
          (hab.trans (congrArg f (e.apply_symm_apply b)).symm)
      exact e.symm.injective (h hs)
    refine ⟨?_, ?_⟩
    · intro i j l hjl
      have hh : (⟨i,j⟩ : Σ i, Fin (m i)) = ⟨i,l⟩ := he hjl
      exact Fin.ext (congrArg (fun u : Σ i, Fin (m i) => u.2.val) hh)
    · intro i k hik j l hjl
      have hh : (⟨i,j⟩ : Σ i, Fin (m i)) = ⟨k,l⟩ := he hjl
      exact hik (congrArg Sigma.fst hh)
  · rintro ⟨hp,hd⟩ a b hab
    apply e.injective
    change ((S (e a).1).tile (e a).2).side = ((S (e b).1).tile (e b).2).side at hab
    generalize e a = u at hab ⊢
    generalize e b = v at hab ⊢
    obtain ⟨i,j⟩ := u
    obtain ⟨k,l⟩ := v
    by_cases hik : i = k
    · subst k
      have h := hp i hab
      cases h
      rfl
    · exact False.elim (hd i k hik j l hab)

/-- Canonical order of an assembly. -/
noncomputable def assemblyEquiv [Fintype ι] (m : ι → ℕ) :
    Fin (∑ i, m i) ≃ (Σ i, Fin (m i)) := by
  classical
  exact (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm

#print axioms RectangleCell
#print axioms RectangleCell.carrier
#print axioms RectangleCell.interior
#print axioms Square.toCell
#print axioms Square.toCell_carrier
#print axioms Square.toCell_interior
#print axioms Square.translateBy
#print axioms Square.translateBy_side
#print axioms Square.mem_translateBy_carrier
#print axioms Square.mem_translateBy_interior
#print axioms RectangleCell.mem_carrier_iff
#print axioms RectangleCell.tile_carrier_subset
#print axioms RectangleCell.tile_interior_subset
#print axioms RectangleCell.cover_tiles
#print axioms RectanglePartition
#print axioms Tiling.toRectanglePartition
#print axioms RectanglePartition.assemble
#print axioms RectanglePartition.assemble_side
#print axioms RectanglePartition.assemble_isPerfect_iff
#print axioms assemblyEquiv

end Theorie.Pavages
