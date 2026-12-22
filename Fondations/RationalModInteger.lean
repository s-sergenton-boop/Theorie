import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Rational numbers modulo integers

Arithmetic and character embeddings for the rational circle.
-/

noncomputable section

namespace Theorie.Reseaux

open scoped BigOperators Matrix

abbrev RationalModInteger := AddCircle (1 : ℚ)

theorem rationalModInteger_intCast (n : ℤ) :
    ((n : ℚ) : RationalModInteger) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

section IntegralDetection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rationalModInteger_zero_iff (q : ℚ) :
    (q : RationalModInteger) = 0 ↔ ∃ n : ℤ, (n : ℚ) = q := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

theorem integral_coordinates_of_pairing_zero (u : ι → ℚ)
    (h : ∀ z : ι → ℤ, ((dotProduct (fun i => (z i : ℚ)) u : ℚ) : RationalModInteger) = 0) :
    ∃ z : ι → ℤ, ∀ i, (z i : ℚ) = u i := by
  have hi : ∀ i : ι, ∃ n : ℤ, (n : ℚ) = u i := by
    intro i
    have he := h (Pi.single i (1 : ℤ) : ι → ℤ)
    have hc : (fun j => ((Pi.single i (1 : ℤ) : ι → ℤ) j : ℚ)) = (Pi.single i (1 : ℚ) : ι → ℚ) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne hj]
    rw [hc, single_dotProduct, one_mul] at he
    exact (rationalModInteger_zero_iff (u i)).mp he
  exact ⟨fun i => Classical.choose (hi i), fun i => Classical.choose_spec (hi i)⟩

end IntegralDetection

section CharacterDuality

def rationalToRealCircle : ℚ →+ AddCircle (1 : ℝ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
    (Rat.castHom ℝ).toAddMonoidHom

theorem rationalToRealCircle_ker :
    AddSubgroup.zmultiples (1 : ℚ) = rationalToRealCircle.ker := by
  ext q
  rw [AddSubgroup.mem_zmultiples_iff, AddMonoidHom.mem_ker]
  change (∃ n : ℤ, n • (1 : ℚ) = q) ↔ ((q : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn ⊢
    exact_mod_cast hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn ⊢
    exact_mod_cast hn

def rationalCircleEmbedding : RationalModInteger →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    rationalToRealCircle rationalToRealCircle_ker.le

theorem rationalCircleEmbedding_injective :
    Function.Injective rationalCircleEmbedding := by
  unfold rationalCircleEmbedding
  exact (QuotientAddGroup.injective_lift_iff _ _ _).mpr rationalToRealCircle_ker

theorem rationalCircleEmbedding_coe (q : ℚ) :
    rationalCircleEmbedding (q : RationalModInteger) = ((q : ℝ) : AddCircle (1 : ℝ)) := rfl

variable {A : Type*} [AddCommGroup A]

def rationalCharacterToCircle (χ : A →ₗ[ℤ] RationalModInteger) : AddChar A Circle where
  toFun x := AddCircle.toCircle (rationalCircleEmbedding (χ x))
  map_zero_eq_one' := by rw [map_zero, map_zero, AddCircle.toCircle_zero]
  map_add_eq_mul' x y := by rw [map_add, map_add, AddCircle.toCircle_add]

theorem rationalCharacterToCircle_injective :
    Function.Injective (rationalCharacterToCircle (A := A)) := by
  intro χ ψ h
  apply LinearMap.ext
  intro x
  apply rationalCircleEmbedding_injective
  apply AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  exact DFunLike.congr_fun h x

def rationalCharacterToComplex [Finite A]
    (χ : A →ₗ[ℤ] RationalModInteger) : AddChar A ℂ :=
  AddChar.circleEquivComplex (rationalCharacterToCircle χ)

theorem rationalCharacterToComplex_injective [Finite A] :
    Function.Injective (rationalCharacterToComplex (A := A)) :=
  AddChar.circleEquivComplex.injective.comp rationalCharacterToCircle_injective

theorem rationalCharacter_card_le [Finite A] :
    Nat.card (A →ₗ[ℤ] RationalModInteger) ≤ Nat.card A := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Finite (A →ₗ[ℤ] RationalModInteger) :=
    Finite.of_injective rationalCharacterToComplex rationalCharacterToComplex_injective
  let : Fintype (A →ₗ[ℤ] RationalModInteger) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← AddChar.card_eq (α := A)]
  exact Fintype.card_le_of_injective rationalCharacterToComplex rationalCharacterToComplex_injective

end CharacterDuality

theorem rationalModInteger_order (q : ℚ) :
    addOrderOf (q : RationalModInteger) = q.den := by
  simpa [RationalModInteger] using (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q))

end Theorie.Reseaux
