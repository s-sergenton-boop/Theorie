import Constructions.RectangleAssembly
import Pavages.Scaling

/-! # Substitution of a unit-square tiling inside every tile -/
namespace Theorie.Pavages
open scoped BigOperators
variable {W H : ℝ} {n N : ℕ}

/-- The order-indexed family of unit-square tilings, scaled to the mother pieces. -/
def Tiling.substitutionCells (T : Tiling W H n) (m : Fin n → ℕ)
    (S : ∀ i, Tiling 1 1 (m i)) (i : Fin n) :
    Tiling (T.toRectanglePartition.cell i).width (T.toRectanglePartition.cell i).height (m i) where
  width_pos := (T.tile i).side_pos
  height_pos := (T.tile i).side_pos
  tile := fun j => ((S i).tile j).scale (T.tile i).side (T.tile i).side_pos
  interiors_disjoint := ((S i).scale (T.tile i).side (T.tile i).side_pos).interiors_disjoint
  cover := by
    intro p
    have h := ((S i).scale (T.tile i).side (T.tile i).side_pos).cover p
    change p ∈ rectangle (T.tile i).side (T.tile i).side ↔
      ∃ j, p ∈ (((S i).tile j).scale (T.tile i).side (T.tile i).side_pos).carrier
    change p ∈ rectangle (1 * (T.tile i).side) (1 * (T.tile i).side) ↔
      ∃ j : Fin (m i), p ∈ (((S i).tile j).scale (T.tile i).side (T.tile i).side_pos).carrier at h
    simpa only [one_mul] using h

/-- A scaled local tile has its normalized side multiplied by the mother side. -/
theorem Tiling.substitutionCells_side (T : Tiling W H n) (m : Fin n → ℕ)
    (S : ∀ i, Tiling 1 1 (m i)) (i : Fin n) (j : Fin (m i)) :
    ((T.substitutionCells m S i).tile j).side = ((S i).tile j).side * (T.tile i).side := rfl

/-- Substitute with an explicitly chosen enumeration. -/
def Tiling.substitute (T : Tiling W H n) (m : Fin n → ℕ)
    (S : ∀ i, Tiling 1 1 (m i)) (e : Fin N ≃ (Σ i, Fin (m i))) : Tiling W H N :=
  T.toRectanglePartition.assemble m (T.substitutionCells m S) e

/-- Substitute with order equal to the sum of the orders of the fillings. -/
noncomputable def Tiling.substituteAll (T : Tiling W H n) (m : Fin n → ℕ)
    (S : ∀ i, Tiling 1 1 (m i)) : Tiling W H (∑ i, m i) :=
  T.substitute m S (assemblyEquiv m)

theorem Tiling.substitute_side (T : Tiling W H n) (m : Fin n → ℕ)
    (S : ∀ i, Tiling 1 1 (m i)) (e : Fin N ≃ (Σ i, Fin (m i))) (k : Fin N) :
    ((T.substitute m S e).tile k).side = ((S (e k).1).tile (e k).2).side * (T.tile (e k).1).side := by
  exact T.substitutionCells_side m S (e k).1 (e k).2

theorem Tiling.substitute_isPerfect_iff (T : Tiling W H n) (m : Fin n → ℕ)
    (S : ∀ i, Tiling 1 1 (m i)) (e : Fin N ≃ (Σ i, Fin (m i))) :
    (T.substitute m S e).IsPerfect ↔ (∀ i, (S i).IsPerfect) ∧
      (∀ i k, i ≠ k → ∀ j l,
        ((S i).tile j).side * (T.tile i).side ≠ ((S k).tile l).side * (T.tile k).side) := by
  unfold Tiling.substitute
  rw [RectanglePartition.assemble_isPerfect_iff]
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨?_, ?_⟩
    · intro i j l h
      apply hp i
      change ((T.substitutionCells m S i).tile j).side = ((T.substitutionCells m S i).tile l).side
      change ((S i).tile j).side = ((S i).tile l).side at h
      calc
        ((T.substitutionCells m S i).tile j).side =
            ((S i).tile j).side * (T.tile i).side := T.substitutionCells_side m S i j
        _ = ((S i).tile l).side * (T.tile i).side := congrArg (fun x : ℝ => x * (T.tile i).side) h
        _ = ((T.substitutionCells m S i).tile l).side := (T.substitutionCells_side m S i l).symm
    · intro i k hik j l h
      apply hd i k hik j l
      rwa [T.substitutionCells_side, T.substitutionCells_side]
  · rintro ⟨hp,hd⟩
    refine ⟨?_, ?_⟩
    · intro i j l h
      apply hp i
      change ((T.substitutionCells m S i).tile j).side = ((T.substitutionCells m S i).tile l).side at h
      rw [T.substitutionCells_side, T.substitutionCells_side] at h
      exact mul_right_cancel₀ (T.tile i).side_pos.ne' h
    · intro i k hik j l
      rw [T.substitutionCells_side, T.substitutionCells_side]
      exact hd i k hik j l

#print axioms Tiling.substitutionCells
#print axioms Tiling.substitutionCells_side
#print axioms Tiling.substitute
#print axioms Tiling.substituteAll
#print axioms Tiling.substitute_side
#print axioms Tiling.substitute_isPerfect_iff

end Theorie.Pavages
