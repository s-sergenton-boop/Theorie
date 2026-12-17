import Pavages.Primitive
import Reseaux.DeterminantDirichlet

/-! # Determinants and primitive squared rectangles

A primitive family of natural lengths has gcd one. If an integer
multiplier clears every length divided by a positive natural height,
that height divides the absolute value of the multiplier.
Apply this first to an arbitrary compatible network and then to the
horizontal level network. No perfection or planarity is required.
-/

open scoped BigOperators Matrix

namespace Theorie.Pavages

open Theorie.Reseaux

/-- A common denominator of a normalized primitive family is a multiple
    of the normalizing positive integer. The multiplier may be signed. -/
theorem dvd_natAbs_of_primitive_ratios {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (h : ℕ) (D : ℤ) (hh : 0 < h)
    (hg : Finset.univ.gcd a = 1)
    (hint : ∀ i, ∃ k : ℤ, (D : ℝ) * ((a i : ℝ) / (h : ℝ)) = (k : ℝ)) :
    h ∣ D.natAbs := by
  classical
  choose k hk using hint
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have he (i : ι) : D.natAbs * a i = h * (k i).natAbs := by
    have hr : (D : ℝ) * (a i : ℝ) = (h : ℝ) * (k i : ℝ) := by
      calc
        (D : ℝ) * (a i : ℝ) =
            (D : ℝ) * ((a i : ℝ) / (h : ℝ)) * (h : ℝ) := by
              field_simp [hhR]
        _ = _ := by rw [hk i]; ring
    have hz : D * (a i : ℤ) = (h : ℤ) * k i := by exact_mod_cast hr
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hz
  have hG : Finset.univ.gcd (fun i => D.natAbs * a i) =
      Finset.univ.gcd (fun i => h * (k i).natAbs) :=
    Finset.gcd_congr rfl (fun i _ => he i)
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, hg, mul_one] at hG
  exact ⟨_, by simpa using hG⟩

variable {W H : ℝ} {n : ℕ}

/-- In any unit network representing the vertical currents and boundary
    potentials of a primitive tiling, the natural height divides the
    absolute reduced integer determinant. No reachability is needed for
    divisibility itself (in the singular case the determinant is zero). -/
theorem Tiling.height_dvd_det_of_network (T : Tiling W H n)
    (hprim : T.IsPrimitive) {h : ℕ} (hh : H = (h : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Network V (Fin n)) (bot top : V) (p : V → ℝ)
    (hbot : p bot = 0) (htop : p top = H)
    (hkir : ∀ v, v ≠ bot → v ≠ top → G.divergence p v = 0)
    (hcur : ∀ i, G.current p i = (T.tile i).side) :
    h ∣ (G.reducedLaplacian ({bot, top} : Finset V) ℤ).det.natAbs := by
  classical
  let B : Finset V := {bot, top}
  let q : V → ℤ := fun v => if v = bot then 0 else 1
  let u : V → ℝ := fun v => p v / H
  have hne : top ≠ bot := by
    intro he
    rw [he, hbot] at htop
    exact T.height_pos.ne' htop.symm
  have hq : ∀ v ∈ B, u v = (q v : ℝ) := by
    intro v hv
    have hv' : v = bot ∨ v = top := by
      simpa only [B, Finset.mem_insert, Finset.mem_singleton] using hv
    rcases hv' with hv' | hv'
    · subst v
      simp [u, q, hbot]
    · subst v
      simp [u, q, htop, hne, T.height_pos.ne']
  have hdiv (v : V) : G.divergence u v = G.divergence p v / H := by
    unfold Network.divergence
    rw [sub_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      by_cases he : G.tail i = v <;> simp [he, u, Network.current, sub_div]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases he : G.head i = v <;> simp [he, u, Network.current, sub_div]
  have hj : ∀ v : V, v ∉ B → G.divergence u v = ((0 : ℤ) : ℝ) := by
    intro v hv
    have hb : v ≠ bot := fun he => hv (by simp [B, he])
    have ht : v ≠ top := fun he => hv (by simp [B, he])
    rw [hdiv, hkir v hb ht, zero_div, Int.cast_zero]
  have hpot := G.det_mul_potential_integral B q (fun _ => 0) u hq hj
  have hc := G.current_integral_of_potential_integral u
    (G.reducedLaplacian B ℤ).det hpot
  obtain ⟨a, ha, hg⟩ := hprim
  have hhpos : 0 < h := by
    have hr := T.height_pos
    rw [hh] at hr
    exact_mod_cast hr
  change h ∣ (G.reducedLaplacian B ℤ).det.natAbs
  apply dvd_natAbs_of_primitive_ratios a h _ hhpos hg
  intro i
  have he : G.current u i = (T.tile i).side / H := by
    rw [← hcur i]
    simp only [u, Network.current, sub_div]
  obtain ⟨k, hk⟩ := hc i
  rw [he, ha i, hh] at hk
  exact ⟨k, hk⟩

/-- Signed determinant of the integer level Laplacian with both poles removed. -/
noncomputable def Tiling.levelReducedDet (T : Tiling W H n) : ℤ := by
  classical
  exact (T.levelNetwork.reducedLaplacian
    ({T.bottomLevel, T.topLevel} : Finset T.Level) ℤ).det

/-- The level determinant is nonzero, including when there are no interior levels. -/
theorem Tiling.levelReducedDet_ne_zero (T : Tiling W H n) :
    T.levelReducedDet ≠ 0 := by
  classical
  unfold Tiling.levelReducedDet
  apply T.levelNetwork.reducedLaplacian_int_det_ne_zero
  intro v
  exact ⟨T.bottomLevel, by simp, T.levelNetwork_reaches_bottom v⟩

/-- The height of a primitive tiling divides the absolute level determinant. -/
theorem Tiling.height_dvd_levelReducedDet (T : Tiling W H n)
    (hprim : T.IsPrimitive) {h : ℕ} (hh : H = (h : ℝ)) :
    h ∣ T.levelReducedDet.natAbs := by
  classical
  unfold Tiling.levelReducedDet
  refine T.height_dvd_det_of_network hprim hh T.levelNetwork
    T.bottomLevel T.topLevel (Tiling.levelPotential (T := T)) rfl rfl ?_ ?_
  · intro v hvb hvt
    have h0 : v.val ≠ 0 := fun he => hvb (Subtype.ext he)
    have hH : v.val ≠ H := fun he => hvt (Subtype.ext he)
    have hb := T.level_bounds v
    exact T.levelNetwork_kirchhoff v
      (lt_of_le_of_ne hb.1 (Ne.symm h0)) (lt_of_le_of_ne hb.2 hH)
  · intro i
    exact T.levelNetwork_current i

/-- The width satisfies the same divisibility for the transposed tiling. -/
theorem Tiling.width_dvd_transpose_levelReducedDet (T : Tiling W H n)
    (hprim : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ)) :
    w ∣ T.transpose.levelReducedDet.natAbs := by
  apply T.transpose.height_dvd_levelReducedDet _ hw
  obtain ⟨a, ha, hg⟩ := hprim
  exact ⟨a, fun i => ha i, hg⟩

#print axioms dvd_natAbs_of_primitive_ratios
#print axioms Tiling.height_dvd_det_of_network
#print axioms Tiling.levelReducedDet
#print axioms Tiling.levelReducedDet_ne_zero
#print axioms Tiling.height_dvd_levelReducedDet
#print axioms Tiling.width_dvd_transpose_levelReducedDet

end Theorie.Pavages
