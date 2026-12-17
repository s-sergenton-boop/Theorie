import Constructions.WideRectanglePerfection
import Pavages.OrderSpectrum
import Pavages.Primitive
import Interfaces.EffectiveQuantities
import Interfaces.LevelEnergy
import Interfaces.PolarRoundTrip

/-! # Basic structural consequences for the original wide family -/

namespace Theorie.Pavages

theorem wideTiling_tile (n : ℕ) (i : Fin (3*n+4)) :
    (wideTiling n).tile i = wideSquare n (widePieceEquiv n i) :=
  square_eq_of_coordinates _ _ rfl rfl rfl

theorem wideTiling_isIntegral (n : ℕ) : (wideTiling n).IsIntegral :=
  ((wideTiling n).isIntegral_iff_sides).mpr (wideTiling_integral_sides n)

/-- The two small indices are excluded by the general minimum order theorem. -/
theorem wideTiling_perfect_iff (n : ℕ) : (wideTiling n).IsPerfect ↔ 2 ≤ n := by
  constructor
  · intro h
    have h9 := (wideTiling n).nine_le_order_of_perfect h (by omega)
    omega
  · intro hn
    let k := n-2
    have he : n = k+2 := by dsimp [k]; omega
    rw [he]
    exact wideTiling_perfect k

theorem wideTiling_conductance (n : ℕ) :
    (wideTiling n).levelEffectiveConductance = wideP n / wideQ n :=
  (wideTiling n).levelEffectiveConductance_eq

theorem wideTiling_resistance (n : ℕ) :
    (wideTiling n).levelEffectiveResistance = wideQ n / wideP n :=
  (wideTiling n).levelEffectiveResistance_eq

theorem wideTiling_energy (n : ℕ) :
    (wideTiling n).levelNetwork.energy (Tiling.levelPotential (T := wideTiling n)) =
      wideQ n * wideP n :=
  (wideTiling n).levelNetwork_energy_eq_height_mul_width

/-- The first connector has side three, for every nonzero index. -/
theorem wideTiling_has_side_three (n : ℕ) (hn : 0 < n) :
    ∃ i : Fin (3*n+4), ((wideTiling n).tile i).side = 3 := by
  let a : WidePiece n := Sum.inl (⟨0, hn⟩, 2)
  refine ⟨(widePieceEquiv n).symm a, ?_⟩
  rw [wideTiling_tile, Equiv.apply_symm_apply]
  change wideConnector 0 = 3
  norm_num [wideConnector]

/-- Any natural side-length family for a nonzero index has gcd dividing three. -/
theorem wideTiling_side_gcd_dvd_three (n : ℕ) (hn : 0 < n)
    (a : Fin (3*n+4) → ℕ) (ha : ∀ i, ((wideTiling n).tile i).side = (a i : ℝ)) :
    Finset.univ.gcd a ∣ 3 := by
  obtain ⟨i, hi⟩ := wideTiling_has_side_three n hn
  have he : a i = 3 := by
    rw [ha i] at hi
    exact_mod_cast hi
  have hd : Finset.univ.gcd a ∣ a i := Finset.gcd_dvd (Finset.mem_univ i)
  simpa only [he] using hd

theorem wideTiling_side_gcd_one_or_three (n : ℕ) (hn : 0 < n)
    (a : Fin (3*n+4) → ℕ) (ha : ∀ i, ((wideTiling n).tile i).side = (a i : ℝ)) :
    Finset.univ.gcd a = 1 ∨ Finset.univ.gcd a = 3 := by
  have hd := wideTiling_side_gcd_dvd_three n hn a ha
  have hl := Nat.le_of_dvd (by decide : 0 < 3) hd
  have h0 : Finset.univ.gcd a ≠ 0 := by
    intro h
    rw [h] at hd
    norm_num at hd
  have h2 : Finset.univ.gcd a ≠ 2 := by
    intro h
    rw [h] at hd
    norm_num at hd
  omega

/-- In particular, if the join is not divisible by three, the wide tiling is primitive. -/
theorem wideTiling_primitive_of_join (n : ℕ) (hn : 0 < n)
    (hjoin : ¬ (3 : ℤ) ∣ wideA n - wideB n) : (wideTiling n).IsPrimitive := by
  obtain ⟨a, ha⟩ := (wideTiling n).exists_nat_sides (wideTiling_isIntegral n)
  refine ⟨a, ha, ?_⟩
  rcases wideTiling_side_gcd_one_or_three n hn a ha with h | h
  · exact h
  · exfalso
    let i := (widePieceEquiv n).symm (Sum.inr 2)
    have hs := ha i
    rw [wideTiling_tile, Equiv.apply_symm_apply] at hs
    change wideJoin n = (a i : ℝ) at hs
    have he : (a i : ℤ) = wideA n - wideB n := by
      have hr : (a i : ℝ) = ((wideA n - wideB n : ℤ) : ℝ) := by
        push_cast
        exact hs.symm
      exact_mod_cast hr
    have hd : 3 ∣ a i := by
      have hd' : Finset.univ.gcd a ∣ a i := Finset.gcd_dvd (Finset.mem_univ i)
      rw [h] at hd'
      exact hd'
    obtain ⟨q, hq⟩ := hd
    apply hjoin
    refine ⟨(q : ℤ), ?_⟩
    rw [← he]
    exact_mod_cast hq

#print axioms Theorie.Pavages.wideTiling_tile
#print axioms Theorie.Pavages.wideTiling_isIntegral
#print axioms Theorie.Pavages.wideTiling_perfect_iff
#print axioms Theorie.Pavages.wideTiling_conductance
#print axioms Theorie.Pavages.wideTiling_resistance
#print axioms Theorie.Pavages.wideTiling_energy
#print axioms Theorie.Pavages.wideTiling_has_side_three
#print axioms Theorie.Pavages.wideTiling_side_gcd_dvd_three
#print axioms Theorie.Pavages.wideTiling_side_gcd_one_or_three
#print axioms Theorie.Pavages.wideTiling_primitive_of_join

end Theorie.Pavages
