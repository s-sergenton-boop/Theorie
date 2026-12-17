import Graphes.PlaneDrawings

/-! # Drawings parametrized by height
All arcs descend strictly. Horizontal positions are continuous functions of
height, and only the active height interval of each edge matters. -/
open Set
namespace Theorie.Reseaux
variable {V E : Type*}

structure Network.HeightDrawing (G : Network V E) where
  height : V → ℝ
  vertexX : V → ℝ
  edgeX : E → ℝ → ℝ
  descends : ∀ e, height (G.head e) < height (G.tail e)
  vertex_injective : Function.Injective (fun v => (vertexX v,height v))
  continuous_x : ∀ e, Continuous (edgeX e)
  tail_x : ∀ e, edgeX e (height (G.tail e)) = vertexX (G.tail e)
  head_x : ∀ e, edgeX e (height (G.head e)) = vertexX (G.head e)
  avoids_vertex : ∀ e v, height (G.head e) < height v → height v < height (G.tail e) →
    edgeX e (height v) ≠ vertexX v
  separates : ∀ e f, e ≠ f → ∀ y, height (G.head e) < y → y < height (G.tail e) →
    height (G.head f) < y → y < height (G.tail f) → edgeX e y ≠ edgeX f y

namespace Network.HeightDrawing
variable {G : Network V E} (D : G.HeightDrawing)

noncomputable def edgeHeight (e : E) (t : ℝ) : ℝ :=
  D.height (G.tail e) + t * (D.height (G.head e) - D.height (G.tail e))

theorem edgeHeight_zero (e : E) : D.edgeHeight e 0 = D.height (G.tail e) := by
  simp [edgeHeight]

theorem edgeHeight_one (e : E) : D.edgeHeight e 1 = D.height (G.head e) := by
  unfold edgeHeight; ring

theorem edgeHeight_strictAnti (e : E) : StrictAnti (D.edgeHeight e) := by
  intro s t hst
  unfold edgeHeight
  have h := mul_pos (sub_pos.mpr hst) (sub_pos.mpr (D.descends e))
  nlinarith

theorem edgeHeight_injective (e : E) : Function.Injective (D.edgeHeight e) :=
  (D.edgeHeight_strictAnti e).injective

theorem edgeHeight_continuous (e : E) : Continuous (D.edgeHeight e) := by
  unfold edgeHeight; fun_prop

theorem edgeHeight_mem_Ioo (e : E) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    D.edgeHeight e t ∈ Ioo (D.height (G.head e)) (D.height (G.tail e)) := by
  have h₁ := D.edgeHeight_strictAnti e ht.1
  have h₂ := D.edgeHeight_strictAnti e ht.2
  rw [D.edgeHeight_zero] at h₁
  rw [D.edgeHeight_one] at h₂
  exact ⟨h₂,h₁⟩

theorem edgeHeight_mem_Icc (e : E) {t : ℝ} (ht : t ∈ Icc 0 1) :
    D.edgeHeight e t ∈ Icc (D.height (G.head e)) (D.height (G.tail e)) := by
  have h₁ := (D.edgeHeight_strictAnti e).antitone ht.1
  have h₂ := (D.edgeHeight_strictAnti e).antitone ht.2
  rw [D.edgeHeight_zero] at h₁
  rw [D.edgeHeight_one] at h₂
  exact ⟨h₂,h₁⟩

noncomputable def edgeCurve (e : E) (t : ℝ) : ℝ × ℝ :=
  (D.edgeX e (D.edgeHeight e t),D.edgeHeight e t)

theorem edgeCurve_continuous (e : E) : Continuous (D.edgeCurve e) :=
  ((D.continuous_x e).comp (D.edgeHeight_continuous e)).prodMk (D.edgeHeight_continuous e)

theorem edgeCurve_injective (e : E) : Function.Injective (D.edgeCurve e) := by
  intro s t h
  exact D.edgeHeight_injective e (congrArg Prod.snd h)

noncomputable def toPlaneDrawing : G.PlaneDrawing where
  vertex v := (D.vertexX v,D.height v)
  curve := D.edgeCurve
  vertex_injective := D.vertex_injective
  curve_continuous e := (D.edgeCurve_continuous e).continuousOn
  curve_injective e := (D.edgeCurve_injective e).injOn
  at_tail e := by rw [edgeCurve,D.edgeHeight_zero,D.tail_x]
  at_head e := by rw [edgeCurve,D.edgeHeight_one,D.head_x]
  interior_avoids_vertex := by
    intro e t ht v h
    have hy : D.edgeHeight e t = D.height v := congrArg Prod.snd h
    have hx : D.edgeX e (D.edgeHeight e t) = D.vertexX v := congrArg Prod.fst h
    have hb := D.edgeHeight_mem_Ioo e ht
    rw [hy] at hb hx
    exact D.avoids_vertex e v hb.1 hb.2 hx
  interiors_disjoint := by
    intro e f h s t hs ht he
    have hy : D.edgeHeight e s = D.edgeHeight f t := congrArg Prod.snd he
    have hx : D.edgeX e (D.edgeHeight e s) = D.edgeX f (D.edgeHeight f t) := congrArg Prod.fst he
    have h₁ := D.edgeHeight_mem_Ioo e hs
    have h₂ := D.edgeHeight_mem_Ioo f ht
    rw [← hy] at h₂ hx
    exact D.separates e f h _ h₁.1 h₁.2 h₂.1 h₂.2 hx

include D in
theorem isPlaneDrawable : G.IsPlaneDrawable := ⟨D.toPlaneDrawing⟩

end Network.HeightDrawing
end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.HeightDrawing
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeHeight
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeHeight_zero
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeHeight_one
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeHeight_strictAnti
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeHeight_injective
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeHeight_continuous
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeHeight_mem_Ioo
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeHeight_mem_Icc
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeCurve
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeCurve_continuous
#print axioms Theorie.Reseaux.Network.HeightDrawing.edgeCurve_injective
#print axioms Theorie.Reseaux.Network.HeightDrawing.toPlaneDrawing
#print axioms Theorie.Reseaux.Network.HeightDrawing.isPlaneDrawable
