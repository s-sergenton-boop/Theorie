import Reseaux.DirectedPaths
import Interfaces.ComponentFlux

/-! # Directed paths between the poles through every horizontal component -/
open Theorie.Reseaux Theorie.Topologie Relation
open scoped Classical
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

theorem finite_components : Finite (HComponent T) := by
  apply Finite.of_surjective (sideComponent T)
  intro c
  obtain ⟨p, hp⟩ := (componentUnion_isConnected (sideSet T) (side_connected T) c).nonempty
  obtain ⟨j, hj, _⟩ := (mem_componentUnion (sideSet T) c p).mp hp
  exact ⟨j, hj⟩

theorem componentNetwork_exists_tail (c : HComponent T) (hb : c ≠ bottomPole T) :
    ∃ i, (componentNetwork T).tail i = c := by
  by_cases ht : c = topPole T
  · subst c
    have hd :
      0 < (componentNetwork T).divergence (componentPotential T) (topPole T) := by
        rw [componentNetwork_top T]
        exact T.width_pos
    exact (componentNetwork T).exists_tail_of_flux _ _ (componentNetwork_current_pos T)
      hd.le (Or.inr hd)
  obtain ⟨a, b, h, hab, hs⟩ := support_segment T c
  have hw := outgoing_eq_length T hs hb ht
  by_contra hn
  rw [not_exists] at hn
  simp [hn] at hw
  linarith

theorem componentNetwork_exists_head (c : HComponent T) (ht : c ≠ topPole T) :
    ∃ i, (componentNetwork T).head i = c := by
  by_contra hn
  rw [not_exists] at hn
  by_cases hb : c = bottomPole T
  · subst c
    have hd := componentNetwork_bottom T
    unfold Network.divergence at hd
    simp [hn] at hd
    have hp : 0 ≤ ∑ i : Fin n, if (componentNetwork T).tail i = bottomPole T then
        (componentNetwork T).current (componentPotential T) i else 0 := by
      apply Finset.sum_nonneg
      intro i _
      split
      · exact (componentNetwork_current_pos T i).le
      · exact le_rfl
    rw [hd] at hp
    linarith [T.width_pos]
  obtain ⟨a, b, h, hab, hs⟩ := support_segment T c
  have hw := incoming_eq_length T hs hb ht
  simp [hn] at hw
  linarith

theorem componentNetwork_directed_to_bottom (c : HComponent T) :
    ReflTransGen (componentNetwork T).Step c (bottomPole T) := by
  let _ : Finite (HComponent T) := finite_components T
  exact (componentNetwork T).directed_to_sink (componentPotential T) (bottomPole T)
    (componentNetwork_current_pos T) (componentNetwork_exists_tail T) c

theorem componentNetwork_directed_from_top (c : HComponent T) :
    ReflTransGen (componentNetwork T).Step (topPole T) c := by
  let _ : Finite (HComponent T) := finite_components T
  exact (componentNetwork T).directed_from_source (componentPotential T) (topPole T)
    (componentNetwork_current_pos T) (componentNetwork_exists_head T) c

theorem componentNetwork_connected (a b : HComponent T) :
    (componentNetwork T).Reaches a b :=
  (componentNetwork T).reaches_of_common_sink
    (componentNetwork_directed_to_bottom T a) (componentNetwork_directed_to_bottom T b)

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.finite_components
#print axioms Theorie.Pavages.HorizontalSides.componentNetwork_exists_tail
#print axioms Theorie.Pavages.HorizontalSides.componentNetwork_exists_head
#print axioms Theorie.Pavages.HorizontalSides.componentNetwork_directed_to_bottom
#print axioms Theorie.Pavages.HorizontalSides.componentNetwork_directed_from_top
#print axioms Theorie.Pavages.HorizontalSides.componentNetwork_connected
