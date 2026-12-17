import Pavages.Integer
import Reseaux.Divisibility

/-! # Common divisors of tile sides and coordinates -/
namespace Theorie.Pavages
open Theorie.Reseaux

variable {W H : ℝ} {n : ℕ}

/-- Every horizontal level is an integer multiple of any common
    real divisor of all tile sides. -/
theorem Tiling.level_multiple_of_sides (T : Tiling W H n) (d : ℝ)
    (hs : ∀ i : Fin n, ∃ k : ℤ, (T.tile i).side = d * (k : ℝ))
    (v : T.Level) : ∃ k : ℤ, v.val = d * (k : ℝ) := by
  have he (i : Fin n) : ∃ k : ℤ,
      T.levelNetwork.current (Tiling.levelPotential (T := T)) i = d * (k : ℝ) := by
    rw [T.levelNetwork_current]
    exact hs i
  have hb : ∃ k : ℤ,
      Tiling.levelPotential (T := T) T.bottomLevel = d * (k : ℝ) := by
    refine ⟨0, ?_⟩
    change (0 : ℝ) = d * ((0 : ℤ) : ℝ)
    simp
  exact T.levelNetwork.potential_multiple_of_directed_path
    (Tiling.levelPotential (T := T)) d he (T.levelNetwork_directed_to_bottom v) hb

/-- A common divisor of the tile sides divides both rectangle dimensions
    and every lower-left coordinate, without an integrality hypothesis. -/
theorem Tiling.dimensions_multiples_of_sides (T : Tiling W H n) (d : ℝ)
    (hs : ∀ i : Fin n, ∃ k : ℤ, (T.tile i).side = d * (k : ℝ)) :
    (∃ a : ℤ, W = d * (a : ℝ)) ∧
    (∃ b : ℤ, H = d * (b : ℝ)) ∧
    ∀ i : Fin n, (∃ x : ℤ, (T.tile i).x = d * (x : ℝ)) ∧
      (∃ y : ℤ, (T.tile i).y = d * (y : ℝ)) := by
  have ht (i : Fin n) : ∃ k : ℤ,
      (T.transpose.tile i).side = d * (k : ℝ) := hs i
  refine ⟨?_, ?_, ?_⟩
  · exact T.transpose.level_multiple_of_sides d ht T.transpose.topLevel
  · exact T.level_multiple_of_sides d hs T.topLevel
  · intro i
    exact ⟨T.transpose.level_multiple_of_sides d ht (T.transpose.lowerLevel i),
      T.level_multiple_of_sides d hs (T.lowerLevel i)⟩

/-- The integrality of a tiling is equivalent to that of its tile sides. -/
theorem Tiling.isIntegral_iff_sides (T : Tiling W H n) :
    T.IsIntegral ↔ ∀ i : Fin n, ∃ s : ℤ, (T.tile i).side = (s : ℝ) := by
  constructor
  · rintro ⟨a, b, ha, hb, htiles⟩ i
    obtain ⟨x, y, s, hx, hy, hs⟩ := htiles i
    exact ⟨s, hs⟩
  · intro hs
    have hs' (i : Fin n) : ∃ k : ℤ,
        (T.tile i).side = (1 : ℝ) * (k : ℝ) := by
      simpa only [one_mul] using hs i
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, htiles⟩ := T.dimensions_multiples_of_sides 1 hs'
    refine ⟨a, b, ?_, ?_, ?_⟩
    · simpa only [one_mul] using ha
    · simpa only [one_mul] using hb
    · intro i
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := htiles i
      obtain ⟨s, hsi⟩ := hs i
      exact ⟨x, y, s, by simpa only [one_mul] using hx,
        by simpa only [one_mul] using hy, hsi⟩

/-- Dividing all lengths by a positive common divisor of the tile sides
    produces an integral tiling. -/
theorem Tiling.scale_integral_of_side_multiples (T : Tiling W H n)
    (d : ℝ) (hd : 0 < d)
    (hs : ∀ i : Fin n, ∃ k : ℤ, (T.tile i).side = d * (k : ℝ)) :
    (T.scale d⁻¹ (inv_pos.mpr hd)).IsIntegral := by
  apply (Tiling.isIntegral_iff_sides _).mpr
  intro i
  obtain ⟨k, hk⟩ := hs i
  refine ⟨k, ?_⟩
  rw [T.scale_side, hk]
  calc
    d * (k : ℝ) * d⁻¹ = (k : ℝ) * (d * d⁻¹) := by ring
    _ = (k : ℝ) := by rw [mul_inv_cancel₀ hd.ne', mul_one]

#print axioms Tiling.level_multiple_of_sides
#print axioms Tiling.dimensions_multiples_of_sides
#print axioms Tiling.isIntegral_iff_sides
#print axioms Tiling.scale_integral_of_side_multiples

end Theorie.Pavages
