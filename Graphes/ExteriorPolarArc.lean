import Graphes.HorizontalContraction

/-! # An explicit exterior arc for a rectangular drawing
The arc has three segments and joins (a,H) to (b,0), passing through
(-1,H+1) and (-1,-1). Its interior misses the entire closed rectangle. -/
open Set
namespace Theorie.Reseaux

noncomputable def exteriorArc (a b H u : ℝ) : ℝ × ℝ :=
  (a-(a+1)*unitClamp u+(b+1)*unitClamp (u-2),
    H+unitClamp u-(H+2)*unitClamp (u-1)+unitClamp (u-2))

theorem unitClamp_eq_self {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : unitClamp x = x := by
  unfold unitClamp
  rw [min_eq_right h.2,max_eq_right h.1]

theorem exteriorArc_continuous (a b H : ℝ) : Continuous (exteriorArc a b H) := by
  unfold exteriorArc unitClamp
  fun_prop

theorem exteriorArc_first (a b H : ℝ) {u : ℝ} (h : u ∈ Icc (0 : ℝ) 1) :
    exteriorArc a b H u = (a-(a+1)*u,H+u) := by
  unfold exteriorArc
  rw [unitClamp_eq_self h,unitClamp_eq_zero (by linarith [h.2] : u-1 ≤ 0),
    unitClamp_eq_zero (by linarith [h.2] : u-2 ≤ 0)]
  apply Prod.ext <;> ring

theorem exteriorArc_middle (a b H : ℝ) {u : ℝ} (h : u ∈ Icc (1 : ℝ) 2) :
    exteriorArc a b H u = (-1,H+1-(H+2)*(u-1)) := by
  unfold exteriorArc
  rw [unitClamp_eq_one h.1,unitClamp_eq_zero (by linarith [h.2] : u-2 ≤ 0),
    unitClamp_eq_self (x := u-1) ⟨by linarith [h.1],by linarith [h.2]⟩]
  apply Prod.ext <;> ring

theorem exteriorArc_last (a b H : ℝ) {u : ℝ} (h : u ∈ Icc (2 : ℝ) 3) :
    exteriorArc a b H u = (-1+(b+1)*(u-2),-1+(u-2)) := by
  unfold exteriorArc
  rw [unitClamp_eq_one (by linarith [h.1] : 1 ≤ u),
    unitClamp_eq_one (by linarith [h.1] : 1 ≤ u-1),
    unitClamp_eq_self (x := u-2) ⟨by linarith [h.1],by linarith [h.2]⟩]
  apply Prod.ext <;> ring

theorem exteriorArc_zero (a b H : ℝ) : exteriorArc a b H 0 = (a,H) := by
  rw [exteriorArc_first a b H (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
  simp

theorem exteriorArc_three (a b H : ℝ) : exteriorArc a b H 3 = (b,0) := by
  rw [exteriorArc_last a b H (by norm_num : (3 : ℝ) ∈ Icc 2 3)]
  apply Prod.ext <;> ring

theorem exteriorArc_injOn (a b H : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 < H) :
    InjOn (exteriorArc a b H) (Icc 0 3) := by
  intro u hu v hv he
  have cases' (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 3) :
      (0 ≤ x ∧ x < 1) ∨ (1 ≤ x ∧ x ≤ 2) ∨ (2 < x ∧ x ≤ 3) := by
    rcases lt_or_ge x 1 with h | h
    · exact Or.inl ⟨hx.1,h⟩
    · rcases le_or_gt x 2 with h' | h'
      · exact Or.inr (Or.inl ⟨h,h'⟩)
      · exact Or.inr (Or.inr ⟨h',hx.2⟩)
  have firstX (x : ℝ) (hx : x < 1) : -1 < a-(a+1)*x := by
    have h := mul_pos (show 0 < a+1 by linarith) (sub_pos.mpr hx)
    nlinarith
  have lastX (x : ℝ) (hx : 2 < x) : -1 < -1+(b+1)*(x-2) := by
    have h := mul_pos (show 0 < b+1 by linarith) (sub_pos.mpr hx)
    linarith
  rcases cases' u hu with h₁ | h₁ | h₁ <;> rcases cases' v hv with h₂ | h₂ | h₂
  · rw [exteriorArc_first a b H ⟨h₁.1,h₁.2.le⟩,exteriorArc_first a b H ⟨h₂.1,h₂.2.le⟩] at he
    have hh := congrArg Prod.snd he
    change H+u = H+v at hh
    linarith
  · rw [exteriorArc_first a b H ⟨h₁.1,h₁.2.le⟩,exteriorArc_middle a b H h₂] at he
    have hh := congrArg Prod.fst he
    change a-(a+1)*u = -1 at hh
    linarith [firstX u h₁.2]
  · rw [exteriorArc_first a b H ⟨h₁.1,h₁.2.le⟩,exteriorArc_last a b H ⟨h₂.1.le,h₂.2⟩] at he
    have hh := congrArg Prod.snd he
    change H+u = -1+(v-2) at hh
    linarith [h₁.1,h₂.2]
  · rw [exteriorArc_middle a b H h₁,exteriorArc_first a b H ⟨h₂.1,h₂.2.le⟩] at he
    have hh := congrArg Prod.fst he
    change -1 = a-(a+1)*v at hh
    linarith [firstX v h₂.2]
  · rw [exteriorArc_middle a b H h₁,exteriorArc_middle a b H h₂] at he
    have hh := congrArg Prod.snd he
    change H+1-(H+2)*(u-1) = H+1-(H+2)*(v-1) at hh
    have hz : (H+2)*(u-v) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by linarith))
  · rw [exteriorArc_middle a b H h₁,exteriorArc_last a b H ⟨h₂.1.le,h₂.2⟩] at he
    have hh := congrArg Prod.fst he
    change -1 = -1+(b+1)*(v-2) at hh
    linarith [lastX v h₂.1]
  · rw [exteriorArc_last a b H ⟨h₁.1.le,h₁.2⟩,exteriorArc_first a b H ⟨h₂.1,h₂.2.le⟩] at he
    have hh := congrArg Prod.snd he
    change -1+(u-2) = H+v at hh
    linarith [h₁.2,h₂.1]
  · rw [exteriorArc_last a b H ⟨h₁.1.le,h₁.2⟩,exteriorArc_middle a b H h₂] at he
    have hh := congrArg Prod.fst he
    change -1+(b+1)*(u-2) = -1 at hh
    linarith [lastX u h₁.1]
  · rw [exteriorArc_last a b H ⟨h₁.1.le,h₁.2⟩,exteriorArc_last a b H ⟨h₂.1.le,h₂.2⟩] at he
    have hh := congrArg Prod.snd he
    change -1+(u-2) = -1+(v-2) at hh
    linarith

theorem exteriorArc_outside (a b W H : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 3) :
    exteriorArc a b H u ∉ Icc (0 : ℝ) W ×ˢ Icc (0 : ℝ) H := by
  intro hp
  by_cases h : u ≤ 1
  · rw [exteriorArc_first a b H ⟨hu.1.le,h⟩] at hp
    have hh : H+u ≤ H := hp.2.2
    linarith [hu.1]
  · by_cases h' : u ≤ 2
    · rw [exteriorArc_middle a b H ⟨(lt_of_not_ge h).le,h'⟩] at hp
      have hh : (0 : ℝ) ≤ -1 := hp.1.1
      norm_num at hh
    · rw [exteriorArc_last a b H ⟨(lt_of_not_ge h').le,hu.2.le⟩] at hp
      have hh : 0 ≤ -1+(u-2) := hp.2.1
      linarith [hu.2]

namespace Network.PlaneDrawing
variable {V E : Type*} {G : Network V E} (D : G.PlaneDrawing)

/-- An exterior polar edge can be added to any drawing in a closed box
whose two distinguished vertices lie on its upper and lower boundaries. -/
noncomputable def addExteriorPolarEdge (top bot : V) (W H : ℝ) (hH : 0 < H)
    (hv : ∀ v, D.vertex v ∈ Icc (0 : ℝ) W ×ˢ Icc (0 : ℝ) H)
    (he : ∀ e t, t ∈ Icc (0 : ℝ) 1 → D.curve e t ∈ Icc (0 : ℝ) W ×ˢ Icc (0 : ℝ) H)
    (ht : (D.vertex top).2 = H) (hb : (D.vertex bot).2 = 0) :
    (G.addPolarEdge top bot).PlaneDrawing := by
  let a := (D.vertex top).1
  let b := (D.vertex bot).1
  let c : ℝ → ℝ × ℝ := fun t => exteriorArc a b H (3*t)
  have hc : Continuous c := (exteriorArc_continuous a b H).comp (by fun_prop)
  have hscaled (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : 3*t ∈ Icc (0 : ℝ) 3 :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have hscaled' (t : ℝ) (h : t ∈ Ioo (0 : ℝ) 1) : 3*t ∈ Ioo (0 : ℝ) 3 :=
    ⟨by linarith [h.1],by linarith [h.2]⟩
  have hi : InjOn c (Icc 0 1) := by
    intro s hs t h' hh
    have h := exteriorArc_injOn a b H (hv top).1.1 (hv bot).1.1 hH
      (hscaled s hs) (hscaled t h') hh
    linarith
  have hct : c 0 = D.vertex top := by
    dsimp [c]; rw [mul_zero,exteriorArc_zero]
    exact Prod.ext rfl ht.symm
  have hcb : c 1 = D.vertex bot := by
    dsimp [c]; rw [mul_one,exteriorArc_three]
    exact Prod.ext rfl hb.symm
  apply D.addEdge top bot c hc.continuousOn hi hct hcb
  · intro t h v hh
    apply exteriorArc_outside a b W H (hscaled' t h)
    change c t ∈ Icc (0 : ℝ) W ×ˢ Icc (0 : ℝ) H
    rw [hh]
    exact hv v
  · intro e s t hs h' hh
    apply exteriorArc_outside a b W H (hscaled' s hs)
    change c s ∈ Icc (0 : ℝ) W ×ˢ Icc (0 : ℝ) H
    rw [hh]
    exact he e t ⟨h'.1.le,h'.2.le⟩

end Network.PlaneDrawing
end Theorie.Reseaux

#print axioms Theorie.Reseaux.exteriorArc
#print axioms Theorie.Reseaux.unitClamp_eq_self
#print axioms Theorie.Reseaux.exteriorArc_continuous
#print axioms Theorie.Reseaux.exteriorArc_first
#print axioms Theorie.Reseaux.exteriorArc_middle
#print axioms Theorie.Reseaux.exteriorArc_last
#print axioms Theorie.Reseaux.exteriorArc_zero
#print axioms Theorie.Reseaux.exteriorArc_three
#print axioms Theorie.Reseaux.exteriorArc_injOn
#print axioms Theorie.Reseaux.exteriorArc_outside
#print axioms Theorie.Reseaux.Network.PlaneDrawing.addExteriorPolarEdge
