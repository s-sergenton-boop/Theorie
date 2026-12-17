import Graphes.HeightDrawings

/-! # Horizontal supports and vertical tracks
A layout is an intermediate geometric object, not yet a plane drawing.
Its intervals may touch at endpoints. A warp is a continuous horizontal
motion that collapses the ports of each vertex and leaves through tracks
fixed at vertex heights. -/
open Set
namespace Theorie.Reseaux
variable {V E : Type*}

structure Network.TrackLayout (G : Network V E) where
  height : V → ℝ
  left : V → ℝ
  right : V → ℝ
  track : E → ℝ
  nondegenerate : ∀ v, left v < right v
  descends : ∀ e, height (G.head e) < height (G.tail e)
  ports : ∀ e, track e ∈ Ioo (left (G.tail e)) (right (G.tail e)) ∧
    track e ∈ Ioo (left (G.head e)) (right (G.head e))
  separated : ∀ u v, u ≠ v → height u = height v → right u ≤ left v ∨ right v ≤ left u
  through_avoids : ∀ e v, height (G.head e) < height v → height v < height (G.tail e) →
    track e ≤ left v ∨ right v ≤ track e
  tracks_distinct : ∀ e f, e ≠ f → ∀ y, height (G.head e) < y → y < height (G.tail e) →
    height (G.head f) < y → y < height (G.tail f) → track e ≠ track f

namespace Network.TrackLayout
variable {G : Network V E} (L : G.TrackLayout)

noncomputable def center (v : V) : ℝ := (L.left v + L.right v)/2

theorem center_mem (v : V) : L.center v ∈ Ioo (L.left v) (L.right v) := by
  unfold center
  constructor <;> linarith [L.nondegenerate v]

theorem vertex_injective : Function.Injective (fun v => (L.center v,L.height v)) := by
  intro u v h
  by_contra hn
  have hy : L.height u = L.height v := congrArg Prod.snd h
  have hx : L.center u = L.center v := congrArg Prod.fst h
  have hu := L.center_mem u
  have hv := L.center_mem v
  rcases L.separated u v hn hy with h | h <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem track_ne_center (e : E) (v : V) (hl : L.height (G.head e) < L.height v)
    (hr : L.height v < L.height (G.tail e)) : L.track e ≠ L.center v := by
  intro h
  have hc := L.center_mem v
  rcases L.through_avoids e v hl hr with h' | h' <;> linarith [hc.1,hc.2]

structure Warp where
  move : ℝ → ℝ → ℝ
  continuous_at_track : ∀ x, Continuous (fun y => move y x)
  at_tail : ∀ e, move (L.height (G.tail e)) (L.track e) = L.center (G.tail e)
  at_head : ∀ e, move (L.height (G.head e)) (L.track e) = L.center (G.head e)
  fixes_through : ∀ e v, L.height (G.head e) < L.height v → L.height v < L.height (G.tail e) →
    move (L.height v) (L.track e) = L.track e
  strict_off_heights : ∀ y, (∀ v, y ≠ L.height v) → StrictMono (move y)

variable {L}

noncomputable def Warp.toHeightDrawing (D : L.Warp) : G.HeightDrawing where
  height := L.height
  vertexX := L.center
  edgeX e y := D.move y (L.track e)
  descends := L.descends
  vertex_injective := L.vertex_injective
  continuous_x e := D.continuous_at_track (L.track e)
  tail_x := D.at_tail
  head_x := D.at_head
  avoids_vertex := by
    intro e v hl hr
    rw [D.fixes_through e v hl hr]
    exact L.track_ne_center e v hl hr
  separates := by
    intro e f h y he₁ he₂ hf₁ hf₂
    have hne := L.tracks_distinct e f h y he₁ he₂ hf₁ hf₂
    by_cases hv : ∃ v, y = L.height v
    · obtain ⟨v,rfl⟩ := hv
      rw [D.fixes_through e v he₁ he₂,D.fixes_through f v hf₁ hf₂]
      exact hne
    · exact fun he => hne ((D.strict_off_heights y (fun v h' => hv ⟨v,h'⟩)).injective he)

theorem Warp.isPlaneDrawable (D : L.Warp) : G.IsPlaneDrawable := D.toHeightDrawing.isPlaneDrawable

end Network.TrackLayout
end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.TrackLayout
#print axioms Theorie.Reseaux.Network.TrackLayout.center
#print axioms Theorie.Reseaux.Network.TrackLayout.center_mem
#print axioms Theorie.Reseaux.Network.TrackLayout.vertex_injective
#print axioms Theorie.Reseaux.Network.TrackLayout.track_ne_center
#print axioms Theorie.Reseaux.Network.TrackLayout.Warp
#print axioms Theorie.Reseaux.Network.TrackLayout.Warp.toHeightDrawing
#print axioms Theorie.Reseaux.Network.TrackLayout.Warp.isPlaneDrawable
