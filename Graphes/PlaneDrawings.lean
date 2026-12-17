import Reseaux.PolarEdgeCompletion

/-! # Plane drawings of indexed networks
Edges are parametrized simple arcs. This definition concerns loopless networks;
parallel edges retain their indices. No assertion concerning faces is made. -/
open Set
namespace Theorie.Reseaux
variable {V E : Type*}

structure Network.PlaneDrawing (G : Network V E) where
  vertex : V → ℝ × ℝ
  curve : E → ℝ → ℝ × ℝ
  vertex_injective : Function.Injective vertex
  curve_continuous : ∀ e, ContinuousOn (curve e) (Icc 0 1)
  curve_injective : ∀ e, InjOn (curve e) (Icc 0 1)
  at_tail : ∀ e, curve e 0 = vertex (G.tail e)
  at_head : ∀ e, curve e 1 = vertex (G.head e)
  interior_avoids_vertex : ∀ e t, t ∈ Ioo (0 : ℝ) 1 → ∀ v, curve e t ≠ vertex v
  interiors_disjoint : ∀ e f, e ≠ f → ∀ s t, s ∈ Ioo (0 : ℝ) 1 →
    t ∈ Ioo (0 : ℝ) 1 → curve e s ≠ curve f t

def Network.IsPlaneDrawable (G : Network V E) : Prop := Nonempty G.PlaneDrawing

namespace Network.PlaneDrawing
variable {G : Network V E} (D : G.PlaneDrawing)

def edgeImage (e : E) : Set (ℝ × ℝ) := D.curve e '' Icc 0 1

def edgeInterior (e : E) : Set (ℝ × ℝ) := D.curve e '' Ioo 0 1

include D in
theorem no_loop (e : E) : G.tail e ≠ G.head e := by
  intro h
  have he : D.curve e 0 = D.curve e 1 := by rw [D.at_tail,D.at_head,h]
  have hz := D.curve_injective e (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) he
  norm_num at hz

theorem tail_mem_edgeImage (e : E) : D.vertex (G.tail e) ∈ D.edgeImage e :=
  ⟨0,by norm_num,D.at_tail e⟩

theorem head_mem_edgeImage (e : E) : D.vertex (G.head e) ∈ D.edgeImage e :=
  ⟨1,by norm_num,D.at_head e⟩

theorem vertex_not_mem_edgeInterior (e : E) (v : V) : D.vertex v ∉ D.edgeInterior e := by
  rintro ⟨t,ht,he⟩
  exact D.interior_avoids_vertex e t ht v he

theorem edgeInterior_disjoint (e f : E) (hne : e ≠ f) :
    Disjoint (D.edgeInterior e) (D.edgeInterior f) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨s,hs,he⟩ ⟨t,ht,hf⟩
  exact D.interiors_disjoint e f hne s t hs ht (he.trans hf.symm)

theorem edgeImage_eq (e : E) : D.edgeImage e =
    D.edgeInterior e ∪ {D.vertex (G.tail e),D.vertex (G.head e)} := by
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · right; rw [← h,D.at_tail]; simp
    · rcases lt_or_eq_of_le ht.2 with h' | h'
      · exact Or.inl ⟨t,⟨h,h'⟩,rfl⟩
      · right; rw [h',D.at_head]; simp
  · rintro (⟨t,ht,rfl⟩ | hp)
    · exact ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact D.tail_mem_edgeImage e
      · exact D.head_mem_edgeImage e

theorem vertex_mem_edgeImage_iff (e : E) (v : V) : D.vertex v ∈ D.edgeImage e ↔
    v = G.tail e ∨ v = G.head e := by
  rw [D.edgeImage_eq]
  constructor
  · rintro (h | h)
    · exact (D.vertex_not_mem_edgeInterior e v h).elim
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      exact h.elim (fun h => Or.inl (D.vertex_injective h)) (fun h => Or.inr (D.vertex_injective h))
  · rintro (rfl | rfl)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)

theorem interior_disjoint_image (e f : E) (hne : e ≠ f) :
    Disjoint (D.edgeInterior e) (D.edgeImage f) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  rw [D.edgeImage_eq] at hq
  rcases hq with hq | hq
  · exact Set.disjoint_left.mp (D.edgeInterior_disjoint e f hne) hp hq
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact D.vertex_not_mem_edgeInterior e _ hp
    · exact D.vertex_not_mem_edgeInterior e _ hp

theorem common_point_is_common_vertex {e f : E} (hne : e ≠ f) {p : ℝ × ℝ}
    (he : p ∈ D.edgeImage e) (hf : p ∈ D.edgeImage f) :
    ∃ v, p = D.vertex v ∧ (v = G.tail e ∨ v = G.head e) ∧
      (v = G.tail f ∨ v = G.head f) := by
  rw [D.edgeImage_eq] at he
  rcases he with he | he
  · exact (Set.disjoint_left.mp (D.interior_disjoint_image e f hne) he hf).elim
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact ⟨G.tail e,rfl,Or.inl rfl,(D.vertex_mem_edgeImage_iff f _).mp hf⟩
    · exact ⟨G.head e,rfl,Or.inr rfl,(D.vertex_mem_edgeImage_iff f _).mp hf⟩

theorem edgeImage_isCompact (e : E) : IsCompact (D.edgeImage e) :=
  isCompact_Icc.image_of_continuousOn (D.curve_continuous e)

/-- Retaining an arbitrary indexed subset of edges does not affect a drawing. -/
def restrictEdges (F : Finset E) : (G.restrictEdges F).PlaneDrawing where
  vertex := D.vertex
  curve e := D.curve e.val
  vertex_injective := D.vertex_injective
  curve_continuous e := D.curve_continuous e.val
  curve_injective e := D.curve_injective e.val
  at_tail e := D.at_tail e.val
  at_head e := D.at_head e.val
  interior_avoids_vertex e := D.interior_avoids_vertex e.val
  interiors_disjoint e f h := D.interiors_disjoint e.val f.val (fun he => h (Subtype.ext he))

/-- Add an indexed edge using an arc whose interior avoids all old vertices
and old edge interiors. This retains even a parallel polar edge. -/
def addEdge (a b : V) (c : ℝ → ℝ × ℝ)
    (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1))
    (ha : c 0 = D.vertex a) (hb : c 1 = D.vertex b)
    (hv : ∀ t, t ∈ Ioo (0 : ℝ) 1 → ∀ v, c t ≠ D.vertex v)
    (he : ∀ e s t, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → c s ≠ D.curve e t) :
    (G.addPolarEdge a b).PlaneDrawing where
  vertex := D.vertex
  curve := fun | none => c | some e => D.curve e
  vertex_injective := D.vertex_injective
  curve_continuous := fun | none => hc | some e => D.curve_continuous e
  curve_injective := fun | none => hi | some e => D.curve_injective e
  at_tail := fun | none => ha | some e => D.at_tail e
  at_head := fun | none => hb | some e => D.at_head e
  interior_avoids_vertex := fun | none => hv | some e => D.interior_avoids_vertex e
  interiors_disjoint := by
    intro e f h s t hs ht
    cases e with
    | none =>
      cases f with
      | none => exact (h rfl).elim
      | some f => exact he f s t hs ht
    | some e =>
      cases f with
      | none => exact fun hh => he e t s ht hs hh.symm
      | some f => exact D.interiors_disjoint e f (fun hh => h (congrArg some hh)) s t hs ht

end Network.PlaneDrawing
end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.PlaneDrawing
#print axioms Theorie.Reseaux.Network.IsPlaneDrawable
#print axioms Theorie.Reseaux.Network.PlaneDrawing.edgeImage
#print axioms Theorie.Reseaux.Network.PlaneDrawing.edgeInterior
#print axioms Theorie.Reseaux.Network.PlaneDrawing.no_loop
#print axioms Theorie.Reseaux.Network.PlaneDrawing.tail_mem_edgeImage
#print axioms Theorie.Reseaux.Network.PlaneDrawing.head_mem_edgeImage
#print axioms Theorie.Reseaux.Network.PlaneDrawing.vertex_not_mem_edgeInterior
#print axioms Theorie.Reseaux.Network.PlaneDrawing.edgeInterior_disjoint
#print axioms Theorie.Reseaux.Network.PlaneDrawing.edgeImage_eq
#print axioms Theorie.Reseaux.Network.PlaneDrawing.vertex_mem_edgeImage_iff
#print axioms Theorie.Reseaux.Network.PlaneDrawing.interior_disjoint_image
#print axioms Theorie.Reseaux.Network.PlaneDrawing.common_point_is_common_vertex
#print axioms Theorie.Reseaux.Network.PlaneDrawing.edgeImage_isCompact
#print axioms Theorie.Reseaux.Network.PlaneDrawing.restrictEdges
#print axioms Theorie.Reseaux.Network.PlaneDrawing.addEdge
