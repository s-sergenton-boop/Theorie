import Pavages.PartialComponents
import Graphes.EdgeSeparations

/-! # Network of selected horizontal cuts -/
open Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n) (S : Finset (ℝ × ℝ))

noncomputable def partialNetwork : Network (PartialComponent T S) (Fin n) where
  tail i := partialSide T S (i, .upper)
  head i := partialSide T S (i, .lower)

noncomputable def partialPotential (s : PartialComponent T S) : ℝ :=
  componentPotential T s.1

noncomputable def partialBottom : PartialComponent T S := partialFirst T S (bottomPole T)
noncomputable def partialTop : PartialComponent T S := partialFirst T S (topPole T)

theorem partial_projection_surjective : Function.Surjective (fun s : PartialComponent T S => s.1) := by
  intro c
  exact ⟨partialFirst T S c, rfl⟩

theorem partial_projection_edges (i : Fin n) :
    ((partialNetwork T S).tail i).1 = (componentNetwork T).tail i ∧
    ((partialNetwork T S).head i).1 = (componentNetwork T).head i :=
  ⟨(partialSide_spec T S (i, .upper)).1, (partialSide_spec T S (i, .lower)).1⟩

theorem partial_current (i : Fin n) :
    (partialNetwork T S).current (partialPotential T S) i = (T.tile i).side := by
  change componentPotential T ((partialNetwork T S).tail i).1 -
    componentPotential T ((partialNetwork T S).head i).1 = _
  rw [(partial_projection_edges T S i).1, (partial_projection_edges T S i).2]
  exact componentNetwork_current T i

theorem partial_current_pos (i : Fin n) :
    0 < (partialNetwork T S).current (partialPotential T S) i := by
  rw [partial_current T S i]
  exact (T.tile i).side_pos

theorem partial_no_loop (i : Fin n) : (partialNetwork T S).tail i ≠ (partialNetwork T S).head i :=
  (partialNetwork T S).loopless_of_current_ne_zero
    (fun j => (partial_current_pos T S j).ne') i

theorem partialPotential_bottom : partialPotential T S (partialBottom T S) = 0 := componentPotential_bottom T
theorem partialPotential_top : partialPotential T S (partialTop T S) = H := componentPotential_top T

theorem partialTop_ne_partialBottom : partialTop T S ≠ partialBottom T S := by
  intro h
  have hh := congrArg (partialPotential T S) h
  rw [partialPotential_top T S, partialPotential_bottom T S] at hh
  exact T.height_pos.ne' hh

theorem partial_edgePair_injective (hp : T.IsPerfect) :
    Function.Injective (partialNetwork T S).edgePair := by
  apply (partialNetwork T S).edgePair_injective_of_abs_current (u := partialPotential T S)
  intro i j hij
  change |(partialNetwork T S).current (partialPotential T S) i| =
    |(partialNetwork T S).current (partialPotential T S) j| at hij
  rw [partial_current T S i, partial_current T S j,
    abs_of_pos (T.tile i).side_pos, abs_of_pos (T.tile j).side_pos] at hij
  exact hp hij

noncomputable def partialCompletedNetwork : Network (PartialComponent T S) (Option (Fin n)) :=
  (partialNetwork T S).addPolarEdge (partialTop T S) (partialBottom T S)

theorem partialCompleted_no_loop (e : Option (Fin n)) :
    (partialCompletedNetwork T S).tail e ≠ (partialCompletedNetwork T S).head e := by
  cases e with
  | none => exact partialTop_ne_partialBottom T S
  | some i => exact partial_no_loop T S i

theorem partialCompleted_separation_iff :
    (partialCompletedNetwork T S).HasEdgeSeparation 2 ↔
    ∃ F : Set (Option (Fin n)), none ∉ F ∧ (partialCompletedNetwork T S).IsEdgeSeparation F 2 :=
  (partialCompletedNetwork T S).hasEdgeSeparation_iff_avoiding 2 none

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.partialNetwork
#print axioms Theorie.Pavages.HorizontalSides.partialPotential
#print axioms Theorie.Pavages.HorizontalSides.partialBottom
#print axioms Theorie.Pavages.HorizontalSides.partialTop
#print axioms Theorie.Pavages.HorizontalSides.partial_projection_surjective
#print axioms Theorie.Pavages.HorizontalSides.partial_projection_edges
#print axioms Theorie.Pavages.HorizontalSides.partial_current
#print axioms Theorie.Pavages.HorizontalSides.partial_current_pos
#print axioms Theorie.Pavages.HorizontalSides.partial_no_loop
#print axioms Theorie.Pavages.HorizontalSides.partialPotential_bottom
#print axioms Theorie.Pavages.HorizontalSides.partialPotential_top
#print axioms Theorie.Pavages.HorizontalSides.partialTop_ne_partialBottom
#print axioms Theorie.Pavages.HorizontalSides.partial_edgePair_injective
#print axioms Theorie.Pavages.HorizontalSides.partialCompletedNetwork
#print axioms Theorie.Pavages.HorizontalSides.partialCompleted_no_loop
#print axioms Theorie.Pavages.HorizontalSides.partialCompleted_separation_iff
