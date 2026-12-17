import Interfaces.LevelNetwork
import Reseaux.Energy

open scoped BigOperators

namespace Theorie.Pavages

open Theorie.Reseaux

/-- Energy of the level network is the sum of squared side lengths. -/
theorem Tiling.levelNetwork_energy_eq_sum_area {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) :
    T.levelNetwork.energy (Tiling.levelPotential (T := T)) =
      ∑ i : Fin n, (T.tile i).area := by
  simp only [Network.energy, Tiling.levelNetwork_current, Square.area]

/-- The boundary fluxes give the energy of the level network. -/
theorem Tiling.levelNetwork_energy_eq_height_mul_width {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) :
    T.levelNetwork.energy (Tiling.levelPotential (T := T)) = H * W := by
  classical
  rw [Network.energy_eq_sum_mul_divergence]
  rw [Finset.sum_eq_single T.topLevel]
  · change H * T.levelNetwork.divergence (Tiling.levelPotential (T := T)) T.topLevel = H * W
    rw [T.levelNetwork_top]
  · intro v _ hv
    have hH : v.val ≠ H := by
      intro h
      apply hv
      exact Subtype.ext h
    have hb := T.level_bounds v
    by_cases h0 : v.val = 0
    · change v.val * _ = 0
      rw [h0, zero_mul]
    · have hp : 0 < v.val := lt_of_le_of_ne hb.1 (Ne.symm h0)
      have ht : v.val < H := lt_of_le_of_ne hb.2 hH
      rw [T.levelNetwork_kirchhoff v hp ht, mul_zero]
  · simp

/-- A second area proof, using conservation of current and network energy. -/
theorem Tiling.area_eq_sum_via_energy {W H : ℝ} {n : ℕ}
    (T : Tiling W H n) :
    W * H = ∑ i : Fin n, (T.tile i).area := by
  calc
    W * H = H * W := mul_comm _ _
    _ = T.levelNetwork.energy (Tiling.levelPotential (T := T)) :=
      T.levelNetwork_energy_eq_height_mul_width.symm
    _ = _ := T.levelNetwork_energy_eq_sum_area

#print axioms Tiling.levelNetwork_energy_eq_sum_area
#print axioms Tiling.levelNetwork_energy_eq_height_mul_width
#print axioms Tiling.area_eq_sum_via_energy

end Theorie.Pavages
