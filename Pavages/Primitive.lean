import Interfaces.Divisibility
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Primitive representatives of squared rectangles -/
namespace Theorie.Pavages

variable {W H : ℝ} {n : ℕ}

/-- The sides are natural numbers with greatest common divisor one. -/
def Tiling.IsPrimitive (T : Tiling W H n) : Prop :=
  ∃ a : Fin n → ℕ, (∀ i, (T.tile i).side = (a i : ℝ)) ∧
    Finset.univ.gcd a = 1

/-- Integral tilings admit a natural-valued family of side lengths. -/
theorem Tiling.exists_nat_sides (T : Tiling W H n) (h : T.IsIntegral) :
    ∃ a : Fin n → ℕ, ∀ i, (T.tile i).side = (a i : ℝ) := by
  classical
  have hs := (T.isIntegral_iff_sides).mp h
  have hn (i : Fin n) : ∃ a : ℕ, (T.tile i).side = (a : ℝ) := by
    obtain ⟨z, hz⟩ := hs i
    have hzpos : (0 : ℝ) < (z : ℝ) := hz ▸ (T.tile i).side_pos
    have hz0 : 0 ≤ z := by exact_mod_cast hzpos.le
    refine ⟨z.toNat, ?_⟩
    calc
      (T.tile i).side = (z : ℝ) := hz
      _ = (z.toNat : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
  choose a ha using hn
  exact ⟨a, ha⟩

/-- Primitivity implies integrality of all coordinates and dimensions. -/
theorem Tiling.IsPrimitive.isIntegral {T : Tiling W H n} (h : T.IsPrimitive) :
    T.IsIntegral := by
  obtain ⟨a, ha, _⟩ := h
  apply T.isIntegral_iff_sides.mpr
  intro i
  exact ⟨(a i : ℤ), by simpa only [Int.cast_natCast] using ha i⟩

/-- Any tiling admits a primitive positive scaling. -/
theorem Tiling.exists_primitive_scale (T : Tiling W H n) :
    ∃ c : ℝ, ∃ hc : 0 < c, (T.scale c hc).IsPrimitive := by
  classical
  obtain ⟨c, hc, hInt⟩ := T.exists_integral_scale
  obtain ⟨a, ha⟩ := (T.scale c hc).exists_nat_sides hInt
  have ha' (i : Fin n) : (T.tile i).side * c = (a i : ℝ) := by
    simpa only [Tiling.scale_side] using ha i
  let j : Fin n := ⟨0, T.order_pos⟩
  have hj : a j ≠ 0 := by
    intro h
    have hp := mul_pos (T.tile j).side_pos hc
    rw [ha' j, h, Nat.cast_zero] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  let g : ℕ := Finset.univ.gcd a
  have hg : 0 < g := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr
    ⟨j, Finset.mem_univ j, hj⟩)
  obtain ⟨b, hb, hbg⟩ := Finset.extract_gcd a
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨j, Finset.mem_univ j⟩)
  have hgR : 0 < (g : ℝ) := by exact_mod_cast hg
  refine ⟨c / (g : ℝ), div_pos hc hgR, b, ?_, hbg⟩
  intro i
  have hab : (a i : ℝ) = (g : ℝ) * (b i : ℝ) := by
    exact_mod_cast (show a i = g * b i from hb i (Finset.mem_univ i))
  rw [T.scale_side]
  calc
    (T.tile i).side * (c / (g : ℝ)) = ((T.tile i).side * c) / (g : ℝ) := by ring
    _ = (b i : ℝ) := by
      apply (div_eq_iff hgR.ne').2
      rw [ha' i, hab]
      ring

/-- Two primitive scalings of a fixed indexed tiling have the same factor. -/
theorem Tiling.primitive_scale_unique (T : Tiling W H n)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hC : (T.scale c hc).IsPrimitive) (hD : (T.scale d hd).IsPrimitive) : c = d := by
  classical
  obtain ⟨a, ha, hga⟩ := hC
  obtain ⟨b, hb, hgb⟩ := hD
  have ha' (i : Fin n) : (T.tile i).side * c = (a i : ℝ) := by
    simpa only [Tiling.scale_side] using ha i
  have hb' (i : Fin n) : (T.tile i).side * d = (b i : ℝ) := by
    simpa only [Tiling.scale_side] using hb i
  let j : Fin n := ⟨0, T.order_pos⟩
  have hcross (i : Fin n) : a j * b i = b j * a i := by
    have hr : (a j : ℝ) * (b i : ℝ) = (b j : ℝ) * (a i : ℝ) := by
      rw [← ha' j, ← hb' i, ← hb' j, ← ha' i]
      ring
    exact_mod_cast hr
  have hG : Finset.univ.gcd (fun i => a j * b i) =
      Finset.univ.gcd (fun i => b j * a i) :=
    Finset.gcd_congr rfl (fun i _ => hcross i)
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, hga, hgb] at hG
  have hj : a j = b j := by simpa using hG
  have hcast : (a j : ℝ) = (b j : ℝ) := by exact_mod_cast hj
  have hm : (T.tile j).side * c = (T.tile j).side * d :=
    (ha' j).trans (hcast.trans (hb' j).symm)
  exact mul_left_cancel₀ (T.tile j).side_pos.ne' hm

/-- The positive factor producing a primitive tiling exists uniquely. -/
theorem Tiling.existsUnique_primitive_scale (T : Tiling W H n) :
    ∃! c : ℝ, ∃ hc : 0 < c, (T.scale c hc).IsPrimitive := by
  obtain ⟨c, hc, hC⟩ := T.exists_primitive_scale
  refine ⟨c, ⟨hc, hC⟩, ?_⟩
  rintro d ⟨hd, hD⟩
  exact T.primitive_scale_unique hd hc hD hC

/-- The primitive representative preserves perfection. -/
theorem Tiling.exists_primitive_scale_preserving_perfection (T : Tiling W H n) :
    ∃ c : ℝ, ∃ hc : 0 < c, (T.scale c hc).IsPrimitive ∧
      ((T.scale c hc).IsPerfect ↔ T.IsPerfect) := by
  obtain ⟨c, hc, h⟩ := T.exists_primitive_scale
  exact ⟨c, hc, h, T.scale_isPerfect_iff c hc⟩

#print axioms Tiling.IsPrimitive
#print axioms Tiling.exists_nat_sides
#print axioms Tiling.IsPrimitive.isIntegral
#print axioms Tiling.exists_primitive_scale
#print axioms Tiling.primitive_scale_unique
#print axioms Tiling.existsUnique_primitive_scale
#print axioms Tiling.exists_primitive_scale_preserving_perfection

end Theorie.Pavages
