import Interfaces.LevelNetwork
import Graphes.Projection

/-! # Certified finite presentations of level networks
Labels represent heights, not necessarily closed horizontal components. -/
open Theorie.Reseaux
namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ} {V : Type*}

structure LevelPresentation (T : Tiling W H n) (G : Network V (Fin n)) where
  height : V → ℝ
  bottom : V
  top : V
  bottom_height : height bottom = 0
  top_height : height top = H
  tail_height : ∀ i, height (G.tail i) = (T.tile i).y + (T.tile i).side
  head_height : ∀ i, height (G.head i) = (T.tile i).y
  height_injective : Function.Injective height
  covered : ∀ v, v = bottom ∨ v = top ∨ (∃ i, G.tail i = v) ∨ ∃ i, G.head i = v

namespace LevelPresentation
variable {T : Tiling W H n} {G : Network V (Fin n)} (P : LevelPresentation T G)

theorem height_mem (v : V) : P.height v ∈ T.levelSet := by
  rcases P.covered v with h | h | ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [h, P.bottom_height]; exact T.bottomLevel.property
  · rw [h, P.top_height]; exact T.topLevel.property
  · rw [← hi, P.tail_height]; exact (T.upperLevel i).property
  · rw [← hi, P.head_height]; exact (T.lowerLevel i).property

noncomputable def toLevel (v : V) : T.Level := ⟨P.height v, P.height_mem v⟩

theorem toLevel_bottom : P.toLevel P.bottom = T.bottomLevel := Subtype.ext P.bottom_height

theorem toLevel_top : P.toLevel P.top = T.topLevel := Subtype.ext P.top_height

theorem toLevel_tail (i : Fin n) : P.toLevel (G.tail i) = T.levelNetwork.tail i :=
  Subtype.ext (P.tail_height i)

theorem toLevel_head (i : Fin n) : P.toLevel (G.head i) = T.levelNetwork.head i :=
  Subtype.ext (P.head_height i)

theorem toLevel_injective : Function.Injective P.toLevel := by
  intro v w h
  exact P.height_injective (congrArg Subtype.val h)

theorem toLevel_surjective : Function.Surjective P.toLevel := by
  intro v
  have hv := v.property
  classical
  simp only [Tiling.levelSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hv
  rcases hv with h | h | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨P.bottom, P.toLevel_bottom.trans (Subtype.ext h.symm)⟩
  · exact ⟨P.top, P.toLevel_top.trans (Subtype.ext h.symm)⟩
  · exact ⟨G.head i, (P.toLevel_head i).trans (Subtype.ext hi)⟩
  · exact ⟨G.tail i, (P.toLevel_tail i).trans (Subtype.ext hi)⟩

noncomputable def levelEquiv : V ≃ T.Level :=
  Equiv.ofBijective P.toLevel ⟨P.toLevel_injective, P.toLevel_surjective⟩

theorem current_eq (i : Fin n) : G.current P.height i = (T.tile i).side := by
  change P.height (G.tail i) - P.height (G.head i) = _
  rw [P.tail_height, P.head_height]
  ring

theorem energy_eq : G.energy P.height = T.levelNetwork.energy (Tiling.levelPotential (T := T)) := by
  change G.energy (Tiling.levelPotential (T := T) ∘ P.toLevel) =
    T.levelNetwork.energy (Tiling.levelPotential (T := T))
  exact G.energy_pullback T.levelNetwork P.toLevel P.toLevel_tail P.toLevel_head
    (Tiling.levelPotential (T := T))

end LevelPresentation

#print axioms Theorie.Pavages.LevelPresentation
#print axioms Theorie.Pavages.LevelPresentation.height_mem
#print axioms Theorie.Pavages.LevelPresentation.toLevel
#print axioms Theorie.Pavages.LevelPresentation.toLevel_bottom
#print axioms Theorie.Pavages.LevelPresentation.toLevel_top
#print axioms Theorie.Pavages.LevelPresentation.toLevel_tail
#print axioms Theorie.Pavages.LevelPresentation.toLevel_head
#print axioms Theorie.Pavages.LevelPresentation.toLevel_injective
#print axioms Theorie.Pavages.LevelPresentation.toLevel_surjective
#print axioms Theorie.Pavages.LevelPresentation.levelEquiv
#print axioms Theorie.Pavages.LevelPresentation.current_eq
#print axioms Theorie.Pavages.LevelPresentation.energy_eq

end Theorie.Pavages
