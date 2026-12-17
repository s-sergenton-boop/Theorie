import Interfaces.PartialPlaneDrawings
import Graphes.ExteriorPolarArc

/-! # Planarity of indexed polar completions of all partial resolutions -/
open Set Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n) (S : Finset (ℝ × ℝ))

theorem partialCompletedNetwork_isPlaneDrawable : (partialCompletedNetwork T S).IsPlaneDrawable := by
  obtain ⟨D,hv,he⟩ := exists_partialPlaneDrawing_in_rectangle T S
  have hv' (v : PartialComponent T S) : D.vertex v ∈ Icc (0 : ℝ) W ×ˢ Icc (0 : ℝ) H := by
    rw [hv]
    have hp := partialSupport_mem_rectangle T S v (partial_midpoint_mem T S v)
    exact ⟨⟨hp.1,hp.2.1⟩,⟨hp.2.2.1,hp.2.2.2⟩⟩
  have he' (i : Fin n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      D.curve i t ∈ Icc (0 : ℝ) W ×ˢ Icc (0 : ℝ) H := by
    have hp := he i t ht
    exact ⟨⟨hp.1,hp.2.1⟩,⟨hp.2.2.1,hp.2.2.2⟩⟩
  have ht : (D.vertex (partialTop T S)).2 = H := by rw [hv]; exact partialPotential_top T S
  have hb : (D.vertex (partialBottom T S)).2 = 0 := by rw [hv]; exact partialPotential_bottom T S
  exact ⟨D.addExteriorPolarEdge (partialTop T S) (partialBottom T S) W H T.height_pos hv' he' ht hb⟩

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.partialCompletedNetwork_isPlaneDrawable
