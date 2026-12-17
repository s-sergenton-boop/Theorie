import Constructions.RotorAssembly
import Constructions.RotorArithmetic
import Constructions.WideRectanglePerfection

/-! # Perfection of the assembled rotor-stator square. -/
namespace Theorie.Pavages
open scoped BigOperators

theorem rotorInsertedSide_lt_multiplier {P Q : ℝ} {N : ℕ} (T : Tiling P Q N)
    (ht : 180 < P/Q) (j : Fin N) (hj : (T.tile j).side < Q) (i : Fin 6) :
    (T.tile j).side*(rotorMultiplier (P/Q) i/Q) < rotorMultiplier (P/Q) i := by
  have hc := div_pos (rotorMultiplier_pos ht i) T.height_pos
  calc
    _ < Q*(rotorMultiplier (P/Q) i/Q) := mul_lt_mul_of_pos_right hj hc
    _ = _ := by rw [mul_comm Q,div_mul_cancel₀ _ T.height_pos.ne']

theorem rotorModelSide_injective {p q : ℤ} {N : ℕ} (T : Tiling (p : ℝ) (q : ℝ) N)
    (ht : 180 < (p : ℝ)/(q : ℝ)) (hbez : ∃ u v : ℤ, u*p+v*q=9)
    (hT : T.IsPerfect) (hint : ∀ j, ∃ z : ℤ, 0 < z ∧ z < q ∧ (T.tile j).side=(z : ℝ)) :
    Function.Injective (fun a : Σ i : RotorCellIndex, Fin (rotorLocalOrder N i) => rotorModelSide T a.1 a.2) := by
  have hqR := T.height_pos
  have hq : 0 < q := by exact_mod_cast hqR
  have hpR := (lt_div_iff₀ hqR).mp ht
  have hp : 180*q < p := by exact_mod_cast hpR
  have hbelow (j : Fin N) : (T.tile j).side < (q : ℝ) := by
    obtain ⟨z,_,hz,hside⟩ := hint j
    rw [hside]
    exact_mod_cast hz
  have hcross (i : Fin 15) (j : Fin 6) (k : Fin N) :
      (T.tile k).side*(rotorMultiplier ((p : ℝ)/(q : ℝ)) j/(q : ℝ)) <
      rotorFixedSide ((p : ℝ)/(q : ℝ)) i :=
    lt_trans (rotorInsertedSide_lt_multiplier T ht k (hbelow k) j)
      (lt_of_le_of_lt (rotorMultiplier_le ht j) (rotorFixedSide_gt_insert ht i))
  rintro ⟨a,u⟩ ⟨b,v⟩ he
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change rotorFixedSide ((p : ℝ)/(q : ℝ)) i = rotorFixedSide ((p : ℝ)/(q : ℝ)) j at he
      have hij := rotorFixedSide_injective ht he
      subst j
      have huv : u=v := by
        apply Fin.ext
        have hu : u.val < 1 := u.isLt
        have hv : v.val < 1 := v.isLt
        omega
      cases huv
      rfl
    | inr j =>
      change rotorFixedSide ((p : ℝ)/(q : ℝ)) i = (T.tile v).side*(rotorMultiplier ((p : ℝ)/(q : ℝ)) j/(q : ℝ)) at he
      exact False.elim ((ne_of_lt (hcross i j v)) he.symm)
  | inr i =>
    cases b with
    | inl j =>
      change (T.tile u).side*(rotorMultiplier ((p : ℝ)/(q : ℝ)) i/(q : ℝ)) = rotorFixedSide ((p : ℝ)/(q : ℝ)) j at he
      exact False.elim ((ne_of_lt (hcross j i u)) he)
    | inr j =>
      change (T.tile u).side*(rotorMultiplier ((p : ℝ)/(q : ℝ)) i/(q : ℝ)) =
        (T.tile v).side*(rotorMultiplier ((p : ℝ)/(q : ℝ)) j/(q : ℝ)) at he
      by_cases hij : i=j
      · subst j
        have hc := div_pos (rotorMultiplier_pos ht i) hqR
        have huv : u=v := hT (mul_right_cancel₀ hc.ne' he)
        cases huv
        rfl
      · obtain ⟨x,hx,hxq,hxu⟩ := hint u
        obtain ⟨y,hy,hyq,hyv⟩ := hint v
        rw [hxu,hyv] at he
        exact False.elim (rotorReal_insert_ne hq hp hbez hx hxq hy hyq hij he)

/-- An integral wide perfect rectangle yields a perfect square, with both classes of sizes retained. -/
theorem exists_perfect_rotor_square {p q : ℤ} {N : ℕ} (T : Tiling (p : ℝ) (q : ℝ) N)
    (ht : 180 < (p : ℝ)/(q : ℝ)) (hbez : ∃ u v : ℤ, u*p+v*q=9)
    (hT : T.IsPerfect) (hint : ∀ j, ∃ z : ℤ, 0 < z ∧ z < q ∧ (T.tile j).side=(z : ℝ)) :
    ∃ U : Tiling (rotorSide ((p : ℝ)/(q : ℝ))) (rotorSide ((p : ℝ)/(q : ℝ)))
      (∑ i : RotorCellIndex, rotorLocalOrder N i), U.IsPerfect ∧ ∀ k,
      (∃ i : Fin 15, (U.tile k).side=rotorFixedSide ((p : ℝ)/(q : ℝ)) i) ∨
      (∃ i : Fin 6, ∃ j : Fin N, (U.tile k).side=(T.tile j).side*(rotorMultiplier ((p : ℝ)/(q : ℝ)) i/(q : ℝ))) := by
  obtain ⟨U,hU⟩ := exists_rotor_assembly T ht
  let e := assemblyEquiv (rotorLocalOrder N)
  have hinj := rotorModelSide_injective T ht hbez hT hint
  refine ⟨U,?_,?_⟩
  · intro a b h
    apply e.injective
    apply hinj
    exact (hU a).symm.trans (h.trans (hU b))
  · intro k
    have h := hU k
    change (U.tile k).side = rotorModelSide T (e k).1 (e k).2 at h
    generalize e k = v at h
    obtain ⟨a,j⟩ := v
    cases a with
    | inl i => exact Or.inl ⟨i,h⟩
    | inr i => exact Or.inr ⟨i,j,h⟩

/-- The explicit wide family satisfies the integral-side hypotheses for the rotor. -/
theorem wideTiling_positive_integral_sides (k : ℕ) (j : Fin (3*(k+2)+4)) :
    ∃ z : ℤ, 0 < z ∧ z < wideHeight (k+2) ∧ ((wideTiling (k+2)).tile j).side=(z : ℝ) := by
  obtain ⟨z,hz⟩ := wideTiling_integral_sides (k+2) j
  refine ⟨z,?_,?_,hz⟩
  · have h := ((wideTiling (k+2)).tile j).side_pos
    rw [hz] at h
    exact_mod_cast h
  · have h := wideTiling_sides_below_height k j
    change ((wideTiling (k+2)).tile j).side < (wideHeight (k+2) : ℝ) at h
    rw [hz] at h
    exact_mod_cast h

#print axioms rotorInsertedSide_lt_multiplier
#print axioms rotorModelSide_injective
#print axioms exists_perfect_rotor_square
#print axioms wideTiling_positive_integral_sides
end Theorie.Pavages
