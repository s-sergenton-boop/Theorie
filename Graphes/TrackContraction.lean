import Graphes.HorizontalContraction

/-! # Simultaneous contraction of finite horizontal track layouts
Compose continuous local motions. At a vertex height all other heights
are inactive; equal-height disjoint supports do not interfere. Off all
vertex heights each local motion is strictly increasing. -/
open Set
namespace Theorie.Reseaux
variable {V E : Type*}

/-- A finite family of positive reals has a common positive lower bound,
including the empty family. -/
theorem exists_pos_lowerBound_finite {I : Type*} [Finite I] (f : I → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let A : Finset ℝ := insert 1 (Finset.univ.image f)
  have hA : A.Nonempty := ⟨1,by simp [A]⟩
  refine ⟨A.min' hA,?_,?_⟩
  · have hm := Finset.min'_mem A hA
    change A.min' hA ∈ insert 1 (Finset.univ.image f) at hm
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [hm]; norm_num
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
      rw [← hi]; exact hf i
  · intro i
    apply Finset.min'_le
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

namespace Network.TrackLayout
variable {G : Network V E} (L : G.TrackLayout)

/-- Choose a band width small enough that every distinct vertex height is
outside the band about any other height. -/
theorem exists_bandWidth [Finite V] : ∃ δ : ℝ, 0 < δ ∧
    ∀ u v, L.height u ≠ L.height v → δ ≤ |L.height u-L.height v| := by
  classical
  let f : V × V → ℝ := fun p => if L.height p.1 = L.height p.2 then 1
    else |L.height p.1-L.height p.2|
  have hf (p : V × V) : 0 < f p := by
    by_cases h : L.height p.1 = L.height p.2
    · simp [f,h]
    · simpa [f,h] using abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨δ,hδ,hh⟩ := exists_pos_lowerBound_finite f hf
  exact ⟨δ,hδ,fun u v huv => by simpa [f,huv] using hh (u,v)⟩

/-- For each vertex, the finitely many incident ports are strictly inside
its support. A closed inner interval containing all of them and the center
can therefore be contracted while the support endpoints remain fixed. -/
theorem exists_localContraction [Finite E] (v : V) : ∃ K : HorizontalContraction,
    K.left = L.left v ∧ K.right = L.right v ∧ K.center = L.center v ∧
    ∀ e, (G.tail e = v ∨ G.head e = v) → L.track e ∈ Icc K.innerLeft K.innerRight := by
  classical
  let f : E → ℝ := fun e => if G.tail e = v ∨ G.head e = v then
    min (L.track e-L.left v) (L.right v-L.track e) else 1
  have hf (e : E) : 0 < f e := by
    by_cases h : G.tail e = v ∨ G.head e = v
    · have hp : L.track e ∈ Ioo (L.left v) (L.right v) := by
        rcases h with he | he
        · simpa [he] using (L.ports e).1
        · simpa [he] using (L.ports e).2
      simpa [f,h] using lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2)
    · simp [f,h]
  obtain ⟨ε,hε,hmin⟩ := exists_pos_lowerBound_finite f hf
  let d := min ε ((L.right v-L.left v)/4)
  have hd : 0 < d := lt_min hε (by linarith [L.nondegenerate v])
  have hd₁ : d ≤ ε := min_le_left _ _
  have hd₂ : d ≤ (L.right v-L.left v)/4 := min_le_right _ _
  have hc₁ : L.left v+d ≤ L.center v := by
    unfold center; linarith [L.nondegenerate v]
  have hc₂ : L.center v ≤ L.right v-d := by
    unfold center; linarith [L.nondegenerate v]
  let K : HorizontalContraction := ⟨L.left v,L.left v+d,L.center v,L.right v-d,L.right v,
    by linarith,hc₁,hc₂,by linarith⟩
  refine ⟨K,rfl,rfl,rfl,?_⟩
  intro e he
  have hm : ε ≤ min (L.track e-L.left v) (L.right v-L.track e) := by
    simpa [f,he] using hmin e
  change L.left v+d ≤ L.track e ∧ L.track e ≤ L.right v-d
  constructor <;> linarith [hm.trans (min_le_left _ _),hm.trans (min_le_right _ _)]

/-- Auxiliary data for the simultaneous continuous motion. -/
structure ContractionData where
  δ : ℝ
  δ_pos : 0 < δ
  band : ∀ u v, L.height u ≠ L.height v → δ ≤ |L.height u-L.height v|
  localMap : V → HorizontalContraction
  left_eq : ∀ v, (localMap v).left = L.left v
  right_eq : ∀ v, (localMap v).right = L.right v
  center_eq : ∀ v, (localMap v).center = L.center v
  ports : ∀ e v, (G.tail e = v ∨ G.head e = v) →
    L.track e ∈ Icc (localMap v).innerLeft (localMap v).innerRight

noncomputable def contractionData [Finite V] [Finite E] : L.ContractionData := by
  classical
  let δ : ℝ := Classical.choose L.exists_bandWidth
  have hδ := Classical.choose_spec L.exists_bandWidth
  let K : V → HorizontalContraction := fun v => Classical.choose (L.exists_localContraction v)
  have hK (v : V) := Classical.choose_spec (L.exists_localContraction v)
  exact ⟨δ,hδ.1,hδ.2,K,fun v => (hK v).1,fun v => (hK v).2.1,
    fun v => (hK v).2.2.1,fun e v => (hK v).2.2.2 e⟩

namespace ContractionData
variable {L} (D : L.ContractionData)

noncomputable def localMotion (v : V) (y x : ℝ) : ℝ :=
  (D.localMap v).motion D.δ (L.height v) y x

theorem localMotion_continuous (v : V) : Continuous (fun p : ℝ × ℝ => D.localMotion v p.1 p.2) :=
  (D.localMap v).motion_continuous _ _

theorem localMotion_far (u v : V) (h : L.height u ≠ L.height v) (x : ℝ) :
    D.localMotion v (L.height u) x = x :=
  (D.localMap v).motion_far D.δ_pos (D.band u v h) x

theorem localMotion_outside (v : V) (y x : ℝ) (hx : x ≤ L.left v ∨ L.right v ≤ x) :
    D.localMotion v y x = x := by
  apply (D.localMap v).motion_outside
  rw [D.left_eq,D.right_eq]
  exact hx

theorem localMotion_port (e : E) (v : V) (he : G.tail e = v ∨ G.head e = v) :
    D.localMotion v (L.height v) (L.track e) = L.center v := by
  unfold localMotion
  rw [(D.localMap v).motion_at,(D.localMap v).collapse_eq_center (D.ports e v he),D.center_eq]

theorem localMotion_center (v : V) : D.localMotion v (L.height v) (L.center v) = L.center v := by
  unfold localMotion
  rw [(D.localMap v).motion_at,← D.center_eq v,(D.localMap v).collapse_center]

theorem localMotion_strict (v : V) (y : ℝ) (hy : y ≠ L.height v) : StrictMono (D.localMotion v y) :=
  (D.localMap v).motion_strictMono D.δ_pos hy

/-- A motion at one vertex leaves the open support of any other vertex
unchanged when evaluated at that other vertex's height. -/
theorem localMotion_other (u v : V) (hne : u ≠ v) {x : ℝ}
    (hx : x ∈ Ioo (L.left u) (L.right u)) : D.localMotion v (L.height u) x = x := by
  by_cases h : L.height u = L.height v
  · apply D.localMotion_outside
    rcases L.separated u v hne h with hh | hh
    · exact Or.inl (hx.2.le.trans hh)
    · exact Or.inr (hh.trans hx.1.le)
  · exact D.localMotion_far u v h x

theorem localMotion_through (e : E) (u v : V) (hl : L.height (G.head e) < L.height u)
    (hr : L.height u < L.height (G.tail e)) : D.localMotion v (L.height u) (L.track e) = L.track e := by
  by_cases h : L.height u = L.height v
  · apply D.localMotion_outside
    rw [h] at hl hr
    exact L.through_avoids e v hl hr
  · exact D.localMotion_far u v h _

noncomputable def moveList (vs : List V) (y x : ℝ) : ℝ :=
  vs.foldr (fun v z => D.localMotion v y z) x

theorem moveList_nil (y x : ℝ) : D.moveList [] y x = x := rfl
theorem moveList_cons (v : V) (vs : List V) (y x : ℝ) :
    D.moveList (v::vs) y x = D.localMotion v y (D.moveList vs y x) := rfl

theorem moveList_continuous (vs : List V) (x : ℝ) : Continuous (fun y => D.moveList vs y x) := by
  induction vs with
  | nil => exact continuous_const
  | cons v vs ih =>
    change Continuous (fun y => D.localMotion v y (D.moveList vs y x))
    exact (D.localMotion_continuous v).comp (continuous_id.prodMk ih)

theorem moveList_strict (vs : List V) (y : ℝ) (hy : ∀ v, y ≠ L.height v) :
    StrictMono (D.moveList vs y) := by
  induction vs with
  | nil => exact strictMono_id
  | cons v vs ih => exact (D.localMotion_strict v y (hy v)).comp ih

theorem moveList_fixed (vs : List V) (y x : ℝ)
    (h : ∀ v ∈ vs, D.localMotion v y x = x) : D.moveList vs y x = x := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [D.moveList_cons,ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    exact h v (by simp)

/-- All other motions fix both the starting port and its target. The order
of composition is immaterial for this statement (even repeated indices). -/
theorem moveList_one (vs : List V) (v : V) (hv : v ∈ vs) (y x z : ℝ)
    (hx : D.localMotion v y x = z) (hz : D.localMotion v y z = z)
    (ho : ∀ u, u ≠ v → D.localMotion u y x = x ∧ D.localMotion u y z = z) :
    D.moveList vs y x = z := by
  classical
  induction vs with
  | nil => simp at hv
  | cons u us ih =>
    rw [D.moveList_cons]
    by_cases hm : v ∈ us
    · rw [ih hm]
      by_cases he : u = v
      · simpa [he] using hz
      · exact (ho u he).2
    · have he : u = v := ((List.mem_cons.mp hv).resolve_right hm).symm
      have hf : D.moveList us y x = x := by
        apply D.moveList_fixed
        intro w hw
        exact (ho w (fun h => hm (h ▸ hw))).1
      rw [hf,he]
      exact hx

theorem moveList_port (vs : List V) (e : E) (v : V) (hv : v ∈ vs)
    (he : G.tail e = v ∨ G.head e = v) :
    D.moveList vs (L.height v) (L.track e) = L.center v := by
  apply D.moveList_one vs v hv _ _ _ (D.localMotion_port e v he) (D.localMotion_center v)
  intro u hu
  have hp : L.track e ∈ Ioo (L.left v) (L.right v) := by
    rcases he with h | h
    · simpa [h] using (L.ports e).1
    · simpa [h] using (L.ports e).2
  exact ⟨D.localMotion_other v u (Ne.symm hu) hp,D.localMotion_other v u (Ne.symm hu) (L.center_mem v)⟩

theorem moveList_through (vs : List V) (e : E) (v : V)
    (hl : L.height (G.head e) < L.height v) (hr : L.height v < L.height (G.tail e)) :
    D.moveList vs (L.height v) (L.track e) = L.track e :=
  D.moveList_fixed vs _ _ (fun u _ => D.localMotion_through e v u hl hr)

noncomputable def toWarp (vs : List V) (hall : ∀ v, v ∈ vs) : L.Warp where
  move := D.moveList vs
  continuous_at_track := D.moveList_continuous vs
  at_tail e := D.moveList_port vs e _ (hall _) (Or.inl rfl)
  at_head e := D.moveList_port vs e _ (hall _) (Or.inr rfl)
  fixes_through := D.moveList_through vs
  strict_off_heights := D.moveList_strict vs

theorem moveList_mono (vs : List V) (y : ℝ) : Monotone (D.moveList vs y) := by
  induction vs with
  | nil => exact monotone_id
  | cons v vs ih => exact ((D.localMap v).motion_mono D.δ_pos).comp ih

theorem moveList_preserves_Icc (vs : List V) (y : ℝ) {a b x : ℝ}
    (ha : ∀ v, a ≤ L.left v) (hb : ∀ v, L.right v ≤ b) (hx : x ∈ Icc a b) :
    D.moveList vs y x ∈ Icc a b := by
  have h₁ : D.moveList vs y a = a := D.moveList_fixed vs y a
    (fun v _ => D.localMotion_outside v y a (Or.inl (ha v)))
  have h₂ : D.moveList vs y b = b := D.moveList_fixed vs y b
    (fun v _ => D.localMotion_outside v y b (Or.inr (hb v)))
  have hl := D.moveList_mono vs y hx.1
  have hr := D.moveList_mono vs y hx.2
  rw [h₁] at hl
  rw [h₂] at hr
  exact ⟨hl,hr⟩

end ContractionData

/-- A finite horizontal track layout yields a planar drawing, with no
assumption of simplicity or absence of parallel edges. -/
noncomputable def planeDrawing [Finite V] [Finite E] : G.PlaneDrawing := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let vs := (Finset.univ : Finset V).toList
  have hv (v : V) : v ∈ vs := by simp [vs]
  exact ((L.contractionData.toWarp vs hv).toHeightDrawing).toPlaneDrawing

include L in
theorem isPlaneDrawable [Finite V] [Finite E] : G.IsPlaneDrawable := ⟨L.planeDrawing⟩

/-- The drawing may be kept inside the box containing all supports and
vertex heights. The construction fixes its two vertical boundaries. -/
theorem exists_planeDrawing_in_box [Finite V] [Finite E] (a b c d : ℝ)
    (hl : ∀ v, a ≤ L.left v) (hr : ∀ v, L.right v ≤ b)
    (hy : ∀ v, L.height v ∈ Icc c d) :
    ∃ P : G.PlaneDrawing, (∀ v, P.vertex v = (L.center v,L.height v)) ∧
      ∀ e t, t ∈ Icc (0 : ℝ) 1 → P.curve e t ∈ Icc a b ×ˢ Icc c d := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let vs := (Finset.univ : Finset V).toList
  have hv (v : V) : v ∈ vs := by simp [vs]
  let C := L.contractionData
  let D := (C.toWarp vs hv).toHeightDrawing
  refine ⟨D.toPlaneDrawing,fun _ => rfl,?_⟩
  intro e t ht
  have htrack : L.track e ∈ Icc a b := ⟨(hl (G.tail e)).trans (L.ports e).1.1.le,
    (L.ports e).1.2.le.trans (hr (G.tail e))⟩
  have hx := C.moveList_preserves_Icc vs (D.edgeHeight e t) hl hr htrack
  have hy' := D.edgeHeight_mem_Icc e ht
  exact ⟨hx,⟨(hy (G.head e)).1.trans hy'.1,hy'.2.trans (hy (G.tail e)).2⟩⟩

end Network.TrackLayout
end Theorie.Reseaux

#print axioms Theorie.Reseaux.exists_pos_lowerBound_finite
#print axioms Theorie.Reseaux.Network.TrackLayout.exists_bandWidth
#print axioms Theorie.Reseaux.Network.TrackLayout.exists_localContraction
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData
#print axioms Theorie.Reseaux.Network.TrackLayout.contractionData
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.localMotion
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.localMotion_continuous
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.localMotion_far
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.localMotion_outside
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.localMotion_port
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.localMotion_center
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.localMotion_strict
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.localMotion_other
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.localMotion_through
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_nil
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_cons
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_continuous
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_strict
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_fixed
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_one
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_port
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_through
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.toWarp
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_mono
#print axioms Theorie.Reseaux.Network.TrackLayout.ContractionData.moveList_preserves_Icc
#print axioms Theorie.Reseaux.Network.TrackLayout.planeDrawing
#print axioms Theorie.Reseaux.Network.TrackLayout.isPlaneDrawable
#print axioms Theorie.Reseaux.Network.TrackLayout.exists_planeDrawing_in_box
