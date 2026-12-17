import Interfaces.SplitDuality

/-! # Electrical consequences of geometric incidence duality
The vertical coordinate potential supplies the horizontal current, with the
oppositely directed exterior edge accounting for the boundary flux. -/
open scoped BigOperators Matrix Classical
open Set Theorie.Topologie Theorie.Reseaux
namespace Theorie.Pavages
namespace HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- The vertical completed current on a tile is the horizontal tile current. -/
theorem completedVertical_current_some (i : Fin n) :
    (completedVerticalNetwork T).current (componentPotential T.transpose) (some i) =
      (splitNetwork T).current (splitPotential T) i := by
  change (componentNetwork T.transpose).current (componentPotential T.transpose) i = _
  rw [componentNetwork_current T.transpose, split_current T]
  rfl

/-- The extra vertical edge carries the negative width. -/
theorem completedVertical_current_none :
    (completedVerticalNetwork T).current (componentPotential T.transpose) none = -W := by
  change componentPotential T.transpose (bottomPole T.transpose) -
    componentPotential T.transpose (topPole T.transpose) = -W
  rw [componentPotential_bottom, componentPotential_top, zero_sub]

/-- Orthogonality transfers the vertical potential to a circulation on the horizontal completion. -/
theorem completed_vertical_current_circulation :
    (completedSplitNetwork T).incidence ℝ *ᵥ
      (completedVerticalNetwork T).current (componentPotential T.transpose) = 0 := by
  let : Finite (HComponent T.transpose) := finite_components T.transpose
  let : Fintype (HComponent T.transpose) := Fintype.ofFinite _
  rw [← (completedVerticalNetwork T).transpose_incidence_current (componentPotential T.transpose),
    Matrix.mulVec_mulVec, (completed_incidence_orthogonal T).mul_eq_zero ℝ,
    Matrix.zero_mulVec]

/-- The entire horizontal divergence is recovered from the exterior column. -/
theorem split_divergence (s : SplitComponent T) :
    (splitNetwork T).divergence (splitPotential T) s =
      W * ((if splitTop T = s then (1 : ℝ) else 0) -
        (if splitBottom T = s then 1 else 0)) := by
  classical
  have hz := congrFun (completed_vertical_current_circulation T) s
  change (∑ e : Option (Fin n), (completedSplitNetwork T).incidence ℝ s e *
    (completedVerticalNetwork T).current (componentPotential T.transpose) e) = 0 at hz
  rw [Fintype.sum_option] at hz
  simp only [completedVertical_current_some, completedVertical_current_none,
    completedSplitNetwork, Network.incidence_addPolarEdge_some,
    Network.incidence_addPolarEdge_none] at hz
  rw [← (splitNetwork T).incidence_current_divergence (splitPotential T)]
  change (∑ i : Fin n, (splitNetwork T).incidence ℝ s i *
    (splitNetwork T).current (splitPotential T) i) = _
  by_cases ht : splitTop T = s <;> by_cases hb : splitBottom T = s
  all_goals simp only [ht, hb, if_true, if_false] at hz ⊢
  all_goals linarith only [hz]

/-- Kirchhoff's law holds at every nonpolar split cut. -/
theorem split_kirchhoff (s : SplitComponent T) (ht : s ≠ splitTop T)
    (hb : s ≠ splitBottom T) : (splitNetwork T).divergence (splitPotential T) s = 0 := by
  simp [split_divergence T, Ne.symm ht, Ne.symm hb]

/-- The upper terminal injects the width. -/
theorem split_top_flux :
    (splitNetwork T).divergence (splitPotential T) (splitTop T) = W := by
  simp [split_divergence T, (splitTop_ne_splitBottom T).symm]

/-- The lower terminal removes the width. -/
theorem split_bottom_flux :
    (splitNetwork T).divergence (splitPotential T) (splitBottom T) = -W := by
  simp [split_divergence T, splitTop_ne_splitBottom T]

/-- Scission does not change the energy of the geometrically given potential. -/
theorem split_energy_eq_closed : (splitNetwork T).energy (splitPotential T) =
    (componentNetwork T).energy (componentPotential T) := by
  unfold Network.energy
  simp only [split_current T, componentNetwork_current T]

/-- The geometric potential normalized by the height is a unit potential. -/
theorem split_unitPotential : (splitNetwork T).IsUnitPotential (splitTop T) (splitBottom T)
    (fun s => splitPotential T s / H) := by
  refine ⟨?_, ?_, ?_⟩
  · change splitPotential T (splitTop T) / H = 1
    rw [splitPotential_top, div_self T.height_pos.ne']
  · change splitPotential T (splitBottom T) / H = 0
    rw [splitPotential_bottom, zero_div]
  · intro s ht hb
    rw [Network.divergence_div, split_kirchhoff T s ht hb, zero_div]

/-- All split vertices reach the terminal set. -/
theorem split_reaches_poles (s : SplitComponent T) :
    (splitNetwork T).Reaches s (splitTop T) ∨ (splitNetwork T).Reaches s (splitBottom T) :=
  Or.inr (split_connected T s (splitBottom T))

/-- The normalized geometric potential gives the effective conductance W/H. -/
theorem split_conductance_eq [Fintype (SplitComponent T)] :
    (splitNetwork T).effectiveConductance (splitTop T) (splitBottom T)
      (splitTop_ne_splitBottom T) (split_reaches_poles T) = W / H := by
  classical
  let G := splitNetwork T
  have he : G.unitPotential (splitTop T) (splitBottom T)
      (splitTop_ne_splitBottom T) (split_reaches_poles T) =
        (fun s => splitPotential T s / H) := by
    have hu := split_unitPotential T
    have hc := G.unitPotential_spec (splitTop T) (splitBottom T)
      (splitTop_ne_splitBottom T) (split_reaches_poles T)
    apply G.unitPotential_unique <;>
      first | exact split_reaches_poles T | exact splitTop_ne_splitBottom T | exact hu | exact hc
  change G.divergence (G.unitPotential (splitTop T) (splitBottom T)
    (splitTop_ne_splitBottom T) (split_reaches_poles T)) (splitTop T) = _
  rw [he, Network.divergence_div]
  exact congrArg (fun x : ℝ => x / H) (split_top_flux T)

/-- The inverse effective conductance is H/W. -/
theorem split_resistance_eq [Fintype (SplitComponent T)] :
    (splitNetwork T).effectiveResistance (splitTop T) (splitBottom T)
      (splitTop_ne_splitBottom T) (split_reaches_poles T)
      (split_connected T (splitTop T) (splitBottom T)) = H / W := by
  change ((splitNetwork T).effectiveConductance (splitTop T) (splitBottom T)
    (splitTop_ne_splitBottom T) (split_reaches_poles T))⁻¹ = _
  rw [split_conductance_eq T, inv_div]

/-- Crossed equality of the actual finite tree and two-root forest counts. -/
theorem split_dual_tree_counts [Fintype (SplitComponent T)] [Fintype (HComponent T.transpose)] :
    ((splitNetwork T).spanningTrees (splitTop T)).card =
      ((componentNetwork T.transpose).rootedSpanningForests
        {bottomPole T.transpose, topPole T.transpose}).card ∧
    ((splitNetwork T).rootedSpanningForests {splitTop T, splitBottom T}).card =
      ((componentNetwork T.transpose).spanningTrees (bottomPole T.transpose)).card := by
  classical
  obtain ⟨h1,h2⟩ := split_dual_determinants T
  rw [(splitNetwork T).reducedLaplacian_singleton_det_eq_card_spanningTrees,
    (componentNetwork T.transpose).reducedLaplacian_det_eq_card_rootedSpanningForests] at h1
  rw [(componentNetwork T.transpose).reducedLaplacian_singleton_det_eq_card_spanningTrees,
    (splitNetwork T).reducedLaplacian_det_eq_card_rootedSpanningForests] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- In a perfect tiling the split network has no parallel directed tile edges. -/
theorem split_eq_of_same_endpoints (hT : T.IsPerfect) {i j : Fin n}
    (ht : (splitNetwork T).tail i = (splitNetwork T).tail j)
    (hb : (splitNetwork T).head i = (splitNetwork T).head j) : i = j := by
  apply eq_of_same_endpoints T hT
  · rw [← (split_projection_edges T i).1, ← (split_projection_edges T j).1, ht]
  · rw [← (split_projection_edges T i).2, ← (split_projection_edges T j).2, hb]

/-- Without crossings, projection of split vertices is injective. -/
theorem split_projection_injective_of_no_crossings (h : T.crossingPoints = ∅) :
    Function.Injective (fun s : SplitComponent T => s.1) := by
  intro s t he
  have hn (c : HComponent T) : crossingAbscissae T c = ∅ := by
    simp [crossingAbscissae, h]
  calc
    s = firstSplit T s.1 := eq_firstSplit_of_no_crossings T s (hn s.1)
    _ = firstSplit T t.1 := congrArg (firstSplit T) he
    _ = t := (eq_firstSplit_of_no_crossings T t (hn t.1)).symm

end HorizontalSides

#print axioms HorizontalSides.completedVertical_current_some
#print axioms HorizontalSides.completedVertical_current_none
#print axioms HorizontalSides.completed_vertical_current_circulation
#print axioms HorizontalSides.split_divergence
#print axioms HorizontalSides.split_kirchhoff
#print axioms HorizontalSides.split_top_flux
#print axioms HorizontalSides.split_bottom_flux
#print axioms HorizontalSides.split_energy_eq_closed
#print axioms HorizontalSides.split_unitPotential
#print axioms HorizontalSides.split_reaches_poles
#print axioms HorizontalSides.split_conductance_eq
#print axioms HorizontalSides.split_resistance_eq
#print axioms HorizontalSides.split_dual_tree_counts
#print axioms HorizontalSides.split_eq_of_same_endpoints
#print axioms HorizontalSides.split_projection_injective_of_no_crossings

end Theorie.Pavages
