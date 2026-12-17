import Pavages.Transpose
import Interfaces.LevelDirichlet
import Reseaux.Rational

/-! # Rationality of normalized coordinates of squared rectangles -/
open scoped BigOperators
namespace Theorie.Pavages
open Theorie.Reseaux

variable {W H : ℝ} {n : ℕ}

/-- Division of all potentials by a scalar divides the divergence by it. -/
private theorem divergence_div_aux {V E : Type*} [Fintype E]
    (G : Network V E) (u : V → ℝ) (c : ℝ) (v : V) :
    G.divergence (fun a => u a / c) v = G.divergence u v / c := by
  classical
  have ht (e : E) :
      (if G.tail e = v then G.current (fun a => u a / c) e else 0) =
        (if G.tail e = v then G.current u e else 0) / c := by
    by_cases h : G.tail e = v <;> simp [h, Network.current, sub_div]
  have hh (e : E) :
      (if G.head e = v then G.current (fun a => u a / c) e else 0) =
        (if G.head e = v then G.current u e else 0) / c := by
    by_cases h : G.head e = v <;> simp [h, Network.current, sub_div]
  simp only [Network.divergence, ht, hh, sub_div, Finset.sum_div]

/-- All horizontal levels divided by the rectangle height are rational. -/
theorem Tiling.normalized_levels_rational (T : Tiling W H n) :
    ∃ r : T.Level → ℚ, ∀ v : T.Level, v.val / H = (r v : ℝ) := by
  classical
  let B : Finset T.Level := {T.bottomLevel, T.topLevel}
  let q : T.Level → ℚ := fun v => if v = T.bottomLevel then 0 else 1
  have hne : T.topLevel ≠ T.bottomLevel := by
    intro h
    have he := congrArg Subtype.val h
    change H = 0 at he
    exact T.height_pos.ne' he
  have hreach : ∀ a : T.Level, ∃ b : T.Level, b ∈ B ∧ T.levelNetwork.Reaches a b := by
    intro a
    exact ⟨T.bottomLevel, by simp [B], T.levelNetwork_reaches_bottom a⟩
  have hb : ∀ a ∈ B, a.val / H = (q a : ℝ) := by
    intro a ha
    have ha' : a = T.bottomLevel ∨ a = T.topLevel := by
      simpa only [B, Finset.mem_insert, Finset.mem_singleton] using ha
    rcases ha' with h | h
    · subst a
      change (0 : ℝ) / H = (q T.bottomLevel : ℝ)
      simp [q]
    · subst a
      change H / H = (q T.topLevel : ℝ)
      simp [q, hne, T.height_pos.ne']
  have hd : ∀ a : T.Level, a ∉ B →
      T.levelNetwork.divergence (fun v => v.val / H) a = 0 := by
    intro a ha
    have h0 : a.val ≠ 0 := by
      intro h
      have he : a = T.bottomLevel := Subtype.ext h
      exact ha (by simp [B, he])
    have hH : a.val ≠ H := by
      intro h
      have he : a = T.topLevel := Subtype.ext h
      exact ha (by simp [B, he])
    have hbound := T.level_bounds a
    change T.levelNetwork.divergence
      (fun v => Tiling.levelPotential (T := T) v / H) a = 0
    rw [divergence_div_aux, T.levelNetwork_kirchhoff a
      (lt_of_le_of_ne hbound.1 (Ne.symm h0)) (lt_of_le_of_ne hbound.2 hH), zero_div]
  exact T.levelNetwork.rat_of_real_dirichlet B q (fun v => v.val / H) hreach hb hd

/-- Width, lower y coordinates and side lengths, normalized by H, are rational. -/
theorem Tiling.normalized_vertical_rational (T : Tiling W H n) :
    ∃ qW : ℚ, W / H = (qW : ℝ) ∧
      ∀ i : Fin n, ∃ qy qs : ℚ,
        (T.tile i).y / H = (qy : ℝ) ∧ (T.tile i).side / H = (qs : ℝ) := by
  classical
  obtain ⟨r, hr⟩ := T.normalized_levels_rational
  let s : Fin n → ℚ := fun i => r (T.upperLevel i) - r (T.lowerLevel i)
  have hy (i : Fin n) : (T.tile i).y / H = (r (T.lowerLevel i) : ℝ) := hr (T.lowerLevel i)
  have hs (i : Fin n) : (T.tile i).side / H = (s i : ℝ) := by
    have hu := hr (T.upperLevel i)
    change ((T.tile i).y + (T.tile i).side) / H = (r (T.upperLevel i) : ℝ) at hu
    change (T.tile i).side / H = ((r (T.upperLevel i) - r (T.lowerLevel i) : ℚ) : ℝ)
    rw [Rat.cast_sub, ← hu, ← hy i, add_div]
    ring
  let f : Fin n → ℚ := fun i => if (T.tile i).y = 0 then s i else 0
  refine ⟨∑ i : Fin n, f i, ?_, fun i => ⟨r (T.lowerLevel i), s i, hy i, hs i⟩⟩
  calc
    W / H = (∑ i : Fin n, T.startingLength 0 i) / H :=
      congrArg (fun z : ℝ => z / H) T.bottom_flux.symm
    _ = ∑ i : Fin n, T.startingLength 0 i / H :=
      Finset.sum_div Finset.univ (fun i : Fin n => T.startingLength 0 i) H
    _ = ∑ i : Fin n, (f i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (T.tile i).y = 0
      · simpa [Tiling.startingLength, f, h] using hs i
      · simp [Tiling.startingLength, f, h]
    _ = ((∑ i : Fin n, f i : ℚ) : ℝ) := by rw [Rat.cast_sum]

/-- Every tile coordinate and side, and the width, normalized by H, is rational. -/
theorem Tiling.normalized_rational (T : Tiling W H n) :
    ∃ qW : ℚ, W / H = (qW : ℝ) ∧
      ∀ i : Fin n, ∃ qx qy qs : ℚ,
        (T.tile i).x / H = (qx : ℝ) ∧
        (T.tile i).y / H = (qy : ℝ) ∧ (T.tile i).side / H = (qs : ℝ) := by
  obtain ⟨qW, hW, hvert⟩ := T.normalized_vertical_rational
  obtain ⟨_, _, htrans⟩ := T.transpose.normalized_vertical_rational
  refine ⟨qW, hW, ?_⟩
  intro i
  obtain ⟨qy, qs, hy, hs⟩ := hvert i
  obtain ⟨qx, _, hx, _⟩ := htrans i
  change (T.tile i).x / W = (qx : ℝ) at hx
  refine ⟨qx * qW, qy, qs, ?_, hy, hs⟩
  rw [Rat.cast_mul, ← hx, ← hW]
  field_simp [T.width_pos.ne', T.height_pos.ne']

#print axioms Tiling.normalized_levels_rational
#print axioms Tiling.normalized_vertical_rational
#print axioms Tiling.normalized_rational

end Theorie.Pavages
