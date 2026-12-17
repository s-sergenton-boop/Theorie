import Interfaces.SplitIncidence
import Reseaux.PolarTreeDuality

/-! # Completed geometric incidence duality and crossed determinants -/
open scoped BigOperators Matrix Classical
open Set Theorie.Topologie Theorie.Reseaux
namespace Theorie.Pavages
namespace HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- The exterior horizontal edge is oriented top to bottom. -/
noncomputable def completedSplitNetwork : Network (SplitComponent T) (Option (Fin n)) :=
  (splitNetwork T).addPolarEdge (splitTop T) (splitBottom T)

/-- The exterior vertical edge is oriented left to right, opposite to the tile columns. -/
noncomputable def completedVerticalNetwork : Network (HComponent T.transpose) (Option (Fin n)) :=
  (componentNetwork T.transpose).addPolarEdge (bottomPole T.transpose) (topPole T.transpose)

/-- Orthogonality after adding the two oppositely signed exterior columns. -/
theorem completed_incidence_orthogonal : (completedSplitNetwork T).IncidenceOrthogonal
    (completedVerticalNetwork T) := by
  classical
  change (completedSplitNetwork T).incidence ℤ * ((completedVerticalNetwork T).incidence ℤ)ᵀ = 0
  ext s c
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_option]
  change ((splitNetwork T).addPolarEdge _ _).incidence ℤ s none *
    (((componentNetwork T.transpose).addPolarEdge _ _).incidence ℤ) c none +
    (∑ i : Fin n, ((splitNetwork T).addPolarEdge _ _).incidence ℤ s (some i) *
      (((componentNetwork T.transpose).addPolarEdge _ _).incidence ℤ) c (some i)) = 0
  simp only [Network.incidence_addPolarEdge_some, Network.incidence_addPolarEdge_none]
  have h := split_incidence_boundary T s c
  rw [Matrix.mul_apply] at h
  change (∑ i : Fin n, (splitNetwork T).incidence ℤ s i *
    (componentNetwork T.transpose).incidence ℤ c i) = _ at h
  rw [h]
  unfold poleWeight
  ring

/-- Original connectivity implies connectivity after completion. -/
theorem completion_connected {V E : Type*} (G : Network V E) (a b : V)
    (hne : Nonempty V) (h : ∀ x y, G.Reaches x y) : (G.addPolarEdge a b).connectivityGraph.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, hne⟩
  intro x y
  apply ((G.addPolarEdge a b).connectivityGraph_reachable x y).mpr
  apply G.reaches_transfer_of_edgePaths (G.addPolarEdge a b) _ (h x y)
  intro e
  exact Relation.ReflTransGen.single (Or.inl ⟨some e,rfl,rfl⟩)

/-- The two geometrically constructed completed networks are incidence dual. -/
theorem completed_geometric_duality [Fintype (SplitComponent T)] [Fintype (HComponent T.transpose)] :
    (completedSplitNetwork T).IsIncidenceDual (completedVerticalNetwork T) := by
  refine ⟨completed_incidence_orthogonal T, ?_, ?_, ?_⟩
  · exact completion_connected (splitNetwork T) _ _ ⟨splitTop T⟩ (split_connected T)
  · exact completion_connected (componentNetwork T.transpose) _ _ ⟨topPole T.transpose⟩
      (componentNetwork_connected T.transpose)
  · have h := split_component_count T
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    simp only [Fintype.card_option, Fintype.card_fin]
    omega

/-- The crossed determinant identities, with the exterior edge orientations fixed above. -/
theorem split_dual_determinants [Fintype (SplitComponent T)] [Fintype (HComponent T.transpose)] :
    ((splitNetwork T).reducedLaplacian {splitTop T} ℤ).det =
      ((componentNetwork T.transpose).reducedLaplacian {bottomPole T.transpose, topPole T.transpose} ℤ).det ∧
    ((splitNetwork T).reducedLaplacian {splitTop T, splitBottom T} ℤ).det =
      ((componentNetwork T.transpose).reducedLaplacian {bottomPole T.transpose} ℤ).det :=
  (splitNetwork T).polarDual_reducedLaplacian_cross_eq (componentNetwork T.transpose)
    (splitTop T) (splitBottom T) (bottomPole T.transpose) (topPole T.transpose)
    (splitTop_ne_splitBottom T) (topPole_ne_bottomPole T.transpose).symm (completed_geometric_duality T)

end HorizontalSides

#print axioms HorizontalSides.completedSplitNetwork
#print axioms HorizontalSides.completedVerticalNetwork
#print axioms HorizontalSides.completed_incidence_orthogonal
#print axioms HorizontalSides.completion_connected
#print axioms HorizontalSides.completed_geometric_duality
#print axioms HorizontalSides.split_dual_determinants

end Theorie.Pavages
