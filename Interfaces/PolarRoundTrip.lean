import Interfaces.PolarReconstruction
import Interfaces.SplitApplications

/-! # Recovery of the original indexed geometric tiling
The horizontal split network and the transposed closed component network
are the specific complementary pair constructed in V. This is not a
claim that arbitrary dual input networks are recovered from their tiling. -/
open Theorie.Reseaux
namespace Theorie.Pavages

/-- When all edges are active, their active subtype has the original indexing. -/
def allActiveEquiv {V E : Type*} (G : Network V E) (p : V → ℝ)
    (h : ∀ e : E, G.current p e ≠ 0) : E ≃ {e : E // G.current p e ≠ 0} where
  toFun e := ⟨e, h e⟩
  invFun e := e.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- A square is determined by its three numerical coordinates. -/
theorem square_eq_of_coordinates (s t : Square) (hx : s.x = t.x)
    (hy : s.y = t.y) (hs : s.side = t.side) : s = t := by
  cases s
  cases t
  simp_all

namespace HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- The lower endpoint of the split edge retains the original height. -/
theorem splitPotential_head_eq (i : Fin n) :
    splitPotential T ((splitNetwork T).head i) = (T.tile i).y := by
  change componentPotential T ((splitNetwork T).head i).1 = _
  rw [(split_projection_edges T i).2]
  exact componentPotential_side T (i, .lower)

/-- The upper endpoint retains the original upper height. -/
theorem splitPotential_tail_eq (i : Fin n) :
    splitPotential T ((splitNetwork T).tail i) = (T.tile i).y + (T.tile i).side := by
  change componentPotential T ((splitNetwork T).tail i).1 = _
  rw [(split_projection_edges T i).1]
  exact componentPotential_side T (i, .upper)

/-- The transposed component network provides the original left coordinate. -/
theorem verticalPotential_head_eq (i : Fin n) :
    componentPotential T.transpose ((componentNetwork T.transpose).head i) = (T.tile i).x := by
  exact componentPotential_side T.transpose (i, .lower)

/-- The transposed component network provides the original right coordinate. -/
theorem verticalPotential_tail_eq (i : Fin n) :
    componentPotential T.transpose ((componentNetwork T.transpose).tail i) =
      (T.tile i).x + (T.tile i).side := by
  exact componentPotential_side T.transpose (i, .upper)

/-- The two original geometric potentials have identical signed currents. -/
theorem geometric_common_currents :
    (componentNetwork T.transpose).current (componentPotential T.transpose) =
      (splitNetwork T).current (splitPotential T) := by
  funext i
  rw [componentNetwork_current T.transpose, split_current T]; rfl

/-- The original index labels identify all edges with the active edge subtype. -/
noncomputable def geometricActiveEquiv : Fin n ≃
    {e : Fin n // (splitNetwork T).current (splitPotential T) e ≠ 0} :=
  allActiveEquiv (splitNetwork T) (splitPotential T) (fun e => (split_current_pos T e).ne')

/-- Reconstruction at the geometric scale returns precisely each original square. -/
theorem reconstructedSquare_geometric (i : Fin n) :
    reconstructedSquare (splitNetwork T) (componentNetwork T.transpose)
      (splitPotential T) (componentPotential T.transpose) (geometricActiveEquiv T i) = T.tile i := by
  apply square_eq_of_coordinates
  · change min (componentPotential T.transpose ((componentNetwork T.transpose).tail i))
      (componentPotential T.transpose ((componentNetwork T.transpose).head i)) = _
    rw [verticalPotential_tail_eq T i, verticalPotential_head_eq T i, min_eq_right (show (T.tile i).x ≤ (T.tile i).x + (T.tile i).side by linarith [(T.tile i).side_pos])]
  · change min (splitPotential T ((splitNetwork T).tail i))
      (splitPotential T ((splitNetwork T).head i)) = _
    rw [splitPotential_tail_eq T i, splitPotential_head_eq T i, min_eq_right (show (T.tile i).y ≤ (T.tile i).y + (T.tile i).side by linarith [(T.tile i).side_pos])]
  · change |(splitNetwork T).current (splitPotential T) i| = _
    rw [split_current T, abs_of_pos (T.tile i).side_pos]

/-- Reconstruction of the closed tiling is an indexed left inverse on the geometric data. -/
theorem reconstructedTiling_geometric [Fintype (SplitComponent T)] [Fintype (HComponent T.transpose)] :
    ∀ i : Fin n,
      (reconstructedTiling (splitNetwork T) (componentNetwork T.transpose)
        (splitTop T) (splitBottom T) (topPole T.transpose) (bottomPole T.transpose)
        (completed_incidence_orthogonal T) (splitPotential T) (componentPotential T.transpose)
        (geometric_common_currents T) W H T.width_pos T.height_pos
        (splitPotential_top T) (splitPotential_bottom T)
        (componentPotential_top T.transpose) (componentPotential_bottom T.transpose)
        (geometricActiveEquiv T)).tile i = T.tile i := by
  intro i
  exact reconstructedSquare_geometric T i

end HorizontalSides
#print axioms allActiveEquiv
#print axioms square_eq_of_coordinates
#print axioms HorizontalSides.splitPotential_head_eq
#print axioms HorizontalSides.splitPotential_tail_eq
#print axioms HorizontalSides.verticalPotential_head_eq
#print axioms HorizontalSides.verticalPotential_tail_eq
#print axioms HorizontalSides.geometric_common_currents
#print axioms HorizontalSides.geometricActiveEquiv
#print axioms HorizontalSides.reconstructedSquare_geometric
#print axioms HorizontalSides.reconstructedTiling_geometric
end Theorie.Pavages
