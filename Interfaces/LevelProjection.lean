import Graphes.Projection
import Interfaces.ComponentPaths
import Interfaces.LevelDirichlet

/-! # Projection of horizontal components onto their levels -/
open Theorie.Reseaux
open scoped Classical
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

theorem componentPotential_mem_levelSet (c : HComponent T) :
    componentPotential T c ∈ T.levelSet := by
  by_cases hb : c = bottomPole T
  · rw [hb, componentPotential_bottom T]
    exact T.bottomLevel.property
  obtain ⟨i, hi⟩ := componentNetwork_exists_tail T c hb
  rw [← hi]
  change componentPotential T (sideComponent T (i, .upper)) ∈ T.levelSet
  rw [componentPotential_side]
  exact (T.upperLevel i).property

noncomputable def levelProjection (c : HComponent T) : T.Level :=
  ⟨componentPotential T c, componentPotential_mem_levelSet T c⟩

theorem levelProjection_bottom : levelProjection T (bottomPole T) = T.bottomLevel :=
  Subtype.ext (componentPotential_bottom T)

theorem levelProjection_top : levelProjection T (topPole T) = T.topLevel :=
  Subtype.ext (componentPotential_top T)

theorem levelProjection_tail (i : Fin n) :
    levelProjection T ((componentNetwork T).tail i) = T.levelNetwork.tail i := by
  apply Subtype.ext
  exact componentPotential_side T (i, .upper)

theorem levelProjection_head (i : Fin n) :
    levelProjection T ((componentNetwork T).head i) = T.levelNetwork.head i := by
  apply Subtype.ext
  exact componentPotential_side T (i, .lower)

theorem levelProjection_surjective : Function.Surjective (levelProjection T) := by
  intro v
  by_cases hv : v = T.bottomLevel
  · exact ⟨bottomPole T, (levelProjection_bottom T).trans hv.symm⟩
  obtain ⟨i, hi⟩ := T.levelNetwork_exists_tail v hv
  exact ⟨(componentNetwork T).tail i, (levelProjection_tail T i).trans hi⟩

theorem levelProjection_eq_iff (c d : HComponent T) :
    levelProjection T c = levelProjection T d ↔
      componentPotential T c = componentPotential T d :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem levelPotential_pullback :
    (Tiling.levelPotential (T := T)) ∘ levelProjection T = componentPotential T := rfl

theorem levelProjection_current (i : Fin n) :
    (componentNetwork T).current (componentPotential T) i =
      T.levelNetwork.current (Tiling.levelPotential (T := T)) i :=
  (componentNetwork T).current_pullback T.levelNetwork (levelProjection T)
    (levelProjection_tail T) (levelProjection_head T) (Tiling.levelPotential (T := T)) i

theorem levelProjection_energy :
    (componentNetwork T).energy (componentPotential T) =
      T.levelNetwork.energy (Tiling.levelPotential (T := T)) :=
  (componentNetwork T).energy_pullback T.levelNetwork (levelProjection T)
    (levelProjection_tail T) (levelProjection_head T) (Tiling.levelPotential (T := T))

theorem levelProjection_divergence [Fintype (HComponent T)] (v : T.Level) :
    T.levelNetwork.divergence (Tiling.levelPotential (T := T)) v =
      ∑ c : HComponent T, if levelProjection T c = v then
        (componentNetwork T).divergence (componentPotential T) c else 0 :=
  (componentNetwork T).divergence_eq_sum_fiber T.levelNetwork (levelProjection T)
    (levelProjection_tail T) (levelProjection_head T) (Tiling.levelPotential (T := T)) v

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.componentPotential_mem_levelSet
#print axioms Theorie.Pavages.HorizontalSides.levelProjection
#print axioms Theorie.Pavages.HorizontalSides.levelProjection_bottom
#print axioms Theorie.Pavages.HorizontalSides.levelProjection_top
#print axioms Theorie.Pavages.HorizontalSides.levelProjection_tail
#print axioms Theorie.Pavages.HorizontalSides.levelProjection_head
#print axioms Theorie.Pavages.HorizontalSides.levelProjection_surjective
#print axioms Theorie.Pavages.HorizontalSides.levelProjection_eq_iff
#print axioms Theorie.Pavages.HorizontalSides.levelPotential_pullback
#print axioms Theorie.Pavages.HorizontalSides.levelProjection_current
#print axioms Theorie.Pavages.HorizontalSides.levelProjection_energy
#print axioms Theorie.Pavages.HorizontalSides.levelProjection_divergence
