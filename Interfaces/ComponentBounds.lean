import Interfaces.ComponentPaths
import Graphes.SimpleSupport
import Graphes.BoundaryExtrema

/-! # External boundary heights of a set of horizontal components -/
open Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Underlying simple graph, even when parallel tile edges exist. -/
noncomputable def componentSupportGraph : SimpleGraph (HComponent T) :=
  (componentNetwork T).simpleSupport (componentNetwork_no_loop T)

theorem componentSupportGraph_adj {u v : HComponent T} :
    (componentSupportGraph T).Adj u v ↔ (componentNetwork T).Adj u v := Iff.rfl

theorem component_exists_lower_neighbor (c : HComponent T) (hc : c ≠ bottomPole T) :
    ∃ d, (componentSupportGraph T).Adj c d ∧
      componentPotential T d < componentPotential T c := by
  obtain ⟨i, hi⟩ := componentNetwork_exists_tail T c hc
  refine ⟨(componentNetwork T).head i, ?_, ?_⟩
  · apply (componentSupportGraph_adj T).mpr
    exact Or.inl ⟨i, hi, rfl⟩
  · have hp := componentNetwork_current_pos T i
    unfold Network.current at hp
    rw [hi] at hp
    exact sub_pos.mp hp

theorem component_exists_upper_neighbor (c : HComponent T) (hc : c ≠ topPole T) :
    ∃ d, (componentSupportGraph T).Adj c d ∧
      componentPotential T c < componentPotential T d := by
  obtain ⟨i, hi⟩ := componentNetwork_exists_head T c hc
  refine ⟨(componentNetwork T).tail i, ?_, ?_⟩
  · apply (componentSupportGraph_adj T).mpr
    exact Or.inr ⟨i, rfl, hi⟩
  · have hp := componentNetwork_current_pos T i
    unfold Network.current at hp
    rw [hi] at hp
    exact sub_pos.mp hp

/-- A set of interior components with at most two permitted external
neighbors has precisely two boundary components at extreme heights. -/
theorem component_boundary_eq_pair (C : Set (HComponent T)) (hn : C.Nonempty)
    (ht : topPole T ∉ C) (hb : bottomPole T ∉ C)
    (S : Finset (HComponent T)) (hS : S.card ≤ 2)
    (hB : vertexBoundary (componentSupportGraph T) C ⊆ (S : Set (HComponent T))) :
    ∃ a b, componentPotential T a < componentPotential T b ∧
      vertexBoundary (componentSupportGraph T) C = ({a, b} : Set (HComponent T)) ∧
      (S : Set (HComponent T)) = ({a, b} : Set (HComponent T)) ∧
      (∀ c ∈ C, componentPotential T a < componentPotential T c ∧
        componentPotential T c < componentPotential T b) := by
  let : Finite (HComponent T) := finite_components T
  exact boundary_eq_pair_of_card_le_two (componentSupportGraph T) (componentPotential T)
    C (Set.toFinite C) hn
    (fun c hc => component_exists_lower_neighbor T c (fun he => hb (he ▸ hc)))
    (fun c hc => component_exists_upper_neighbor T c (fun he => ht (he ▸ hc)))
    S hS hB

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.componentSupportGraph
#print axioms Theorie.Pavages.HorizontalSides.componentSupportGraph_adj
#print axioms Theorie.Pavages.HorizontalSides.component_exists_lower_neighbor
#print axioms Theorie.Pavages.HorizontalSides.component_exists_upper_neighbor
#print axioms Theorie.Pavages.HorizontalSides.component_boundary_eq_pair
