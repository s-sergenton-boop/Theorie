import Fondations.IntegralLatticeCoordinateGeometry
import Fondations.IntegralLatticeMetric

/-!
# Parity classes of integral lattices

Quadratic and intrinsic parity minima, coordinate parity characters, multiplicities and transport under lattice isometries.
-/

noncomputable section

namespace Theorie

section ParityCoordinateMetric

/-- The parity remainder of an integer is bounded by its square. -/
theorem parityCoordinate_le_sq (n : ℤ) : n % 2 ≤ n ^ 2 := by
  have h := Int.sq_emod_two n
  have hn : 0 ≤ n ^ 2 := sq_nonneg n
  omega

/-- A unit coefficient attains the quadratic lower bound determined by parity. -/
theorem parityCoordinate_sq_eq_of_unit (n : ℤ)
    (hn : n = -1 ∨ n = 0 ∨ n = 1) : n ^ 2 = n % 2 := by
  rcases hn with h | h | h <;> rw [h] <;> norm_num

end ParityCoordinateMetric

end Theorie

namespace Theorie

open scoped BigOperators

section ParitySumMetric

variable {E : Type*} [Fintype E]

/-- The sum of parity remainders bounds the quadratic sum of every representative. -/
theorem paritySum_le_quadraticSum (x z : E → ℤ) :
    (∑ e : E, x e % 2) ≤ ∑ e : E, (x e - 2 * z e) ^ 2 := by
  apply Finset.sum_le_sum
  intro e _
  have hp : (x e - 2 * z e) % 2 = x e % 2 := by omega
  rw [← hp]
  exact parityCoordinate_le_sq (x e - 2 * z e)

/-- A representative with unit coefficients attains the parity lower bound. -/
theorem paritySum_eq_quadraticSum_of_unit (x z : E → ℤ)
    (h : UnitCoefficients (x - (2 : ℤ) • z)) :
    (∑ e : E, x e % 2) = ∑ e : E, (x e - 2 * z e) ^ 2 := by
  apply Finset.sum_congr rfl
  intro e _
  have hp : (x e - 2 * z e) % 2 = x e % 2 := by omega
  have hu := h e
  change x e - 2 * z e = -1 ∨ x e - 2 * z e = 0 ∨ x e - 2 * z e = 1 at hu
  rw [parityCoordinate_sq_eq_of_unit _ hu, hp]

end ParitySumMetric

end Theorie
namespace Theorie

open scoped BigOperators

section IntrinsicQuadraticMetric

variable {E : Type*} [Fintype E]

/-- The squared norm of an intrinsic integral vector equals its integer quadratic sum. -/
theorem integralIntrinsicEquiv_norm_sq (L : Submodule ℤ (E → ℤ))
    (x : L) :
    ‖(integralIntrinsicEquiv L x).val‖ ^ 2 =
      ((∑ e : E, (x.val e) ^ 2 : ℤ) : ℝ) := by
  change ‖integralEmbedding x.val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, integralEmbedding_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [pow_two]

end IntrinsicQuadraticMetric

end Theorie
namespace Theorie

section IntegralParityQuadraticMinimum

variable {E : Type*} [Fintype E]

/-- Unit representatives attain the quadratic minimum of integral parity classes. -/
theorem integralParity_quadraticMinimum (L : Submodule ℤ (E → ℤ))
    (x : L) (hx : ∃ z : L, UnitCoefficients (x - (2 : ℤ) • z).val) :
    IsLeast
      (Set.range (fun z : L => ∑ e : E, (x.val e - 2 * z.val e) ^ 2))
      (∑ e : E, x.val e % 2) := by
  constructor
  · obtain ⟨z, hz⟩ := hx
    exact ⟨z, (paritySum_eq_quadraticSum_of_unit x.val z.val hz).symm⟩
  · rintro q ⟨z, rfl⟩
    exact paritySum_le_quadraticSum x.val z.val

end IntegralParityQuadraticMinimum

end Theorie

namespace Theorie

section IntegralParityIntrinsicMinimum

variable {E : Type*} [Fintype E]

/-- The intrinsic squared metric minimum of a parity class with a unit representative equals its
coordinate parity sum. -/
theorem integralParity_intrinsicMinimum (L : Submodule ℤ (E → ℤ))
    (x : L) (hx : ∃ z : L, UnitCoefficients (x - (2 : ℤ) • z).val) :
    IsLeast
      (Set.range (fun w : intrinsicLattice L =>
        ‖(integralIntrinsicEquiv L x).val - (2 : ℝ) • w.val‖ ^ 2))
      ((∑ e : E, x.val e % 2 : ℤ) : ℝ) := by
  let i := integralIntrinsicEquiv L
  have hmetric (z : L) :
      ‖(i x).val - (2 : ℝ) • (i z).val‖ ^ 2 =
        ((∑ e : E, (x.val e - 2 * z.val e) ^ 2 : ℤ) : ℝ) := by
    have hvec : (i (x - (2 : ℤ) • z)).val =
        (i x).val - (2 : ℝ) • (i z).val := by
      rw [map_sub, map_smul]
      change (i x).val - (2 : ℤ) • (i z).val = _
      rw [two_zsmul, two_smul]
    rw [← hvec]
    exact integralIntrinsicEquiv_norm_sq L (x - (2 : ℤ) • z)
  have hmin := integralParity_quadraticMinimum L x hx
  constructor
  · obtain ⟨z, hz⟩ := hmin.1
    refine ⟨i z, ?_⟩
    change ‖(i x).val - (2 : ℝ) • (i z).val‖ ^ 2 = _
    rw [hmetric z]
    exact_mod_cast hz
  · rintro q ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := i.surjective w
    change _ ≤ ‖(i x).val - (2 : ℝ) • (i z).val‖ ^ 2
    rw [hmetric z]
    have hz := hmin.2 (Set.mem_range_self z)
    exact_mod_cast hz

end IntegralParityIntrinsicMinimum

end Theorie
namespace Theorie

section ParityMetricTransport

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- A lattice-preserving real linear isometry preserves all squared metric values of a parity
class. -/
theorem parityMetric_range_transport (L : Submodule ℤ H) (M : Submodule ℤ K)
    (T : H ≃ₗᵢ[ℝ] K) (hm : ∀ z : H, T z ∈ M ↔ z ∈ L)
    (v : H) :
    Set.range (fun w : L => ‖v - (2 : ℝ) • w.val‖ ^ 2) =
      Set.range (fun u : M => ‖T v - (2 : ℝ) • u.val‖ ^ 2) := by
  have hnorm (w : H) :
      ‖T v - (2 : ℝ) • T w‖ ^ 2 = ‖v - (2 : ℝ) • w‖ ^ 2 := by
    rw [← T.map_smul, ← T.map_sub, T.norm_map]
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨T w.val, (hm w.val).mpr w.property⟩, ?_⟩
    exact hnorm w.val
  · rintro ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := T.surjective u.val
    have hwL : w ∈ L := (hm w).mp (hw.symm ▸ u.property)
    refine ⟨⟨w, hwL⟩, ?_⟩
    change ‖v - (2 : ℝ) • w‖ ^ 2 = ‖T v - (2 : ℝ) • u.val‖ ^ 2
    rw [← hw, hnorm]

end ParityMetricTransport

end Theorie
namespace Theorie

section IntegralParityCharacters

variable {E : Type*}

/-- The multiplicative parity character associated with an integral coordinate. -/
def integralCoordinateParityCharacter (L : Submodule ℤ (E → ℤ)) (e : E) :
    Multiplicative L →* ℝ where
  toFun x := (-1 : ℝ) ^ (Multiplicative.toAdd x).val e
  map_one' := by
    change (-1 : ℝ) ^ (0 : ℤ) = 1
    exact zpow_zero _
  map_mul' x y := by
    change (-1 : ℝ) ^ ((Multiplicative.toAdd x).val e +
      (Multiplicative.toAdd y).val e) =
      (-1 : ℝ) ^ (Multiplicative.toAdd x).val e *
      (-1 : ℝ) ^ (Multiplicative.toAdd y).val e
    exact zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) _ _

@[simp]
theorem integralCoordinateParityCharacter_apply
    (L : Submodule ℤ (E → ℤ)) (e : E) (x : L) :
    integralCoordinateParityCharacter L e (Multiplicative.ofAdd x) =
      (-1 : ℝ) ^ x.val e := rfl

end IntegralParityCharacters

end Theorie

namespace Theorie

section IntegralParityCharacterValues

variable {E : Type*}

/-- A coordinate parity character is determined by the remainder modulo two. -/
theorem integralCoordinateParityCharacter_eq_one_sub
    (L : Submodule ℤ (E → ℤ)) (e : E) (x : L) :
    integralCoordinateParityCharacter L e (Multiplicative.ofAdd x) =
      1 - 2 * ((x.val e % 2 : ℤ) : ℝ) := by
  rw [integralCoordinateParityCharacter_apply, neg_one_zpow_eq_ite]
  split_ifs with h
  · have hz : x.val e % 2 = 0 := by
      obtain ⟨k, hk⟩ := h
      omega
    rw [hz]
    norm_num
  · have hz : x.val e % 2 = 1 := by
      by_contra hn
      apply h
      refine ⟨x.val e / 2, ?_⟩
      omega
    rw [hz]
    norm_num

end IntegralParityCharacterValues

end Theorie

namespace Theorie

section IntegralParityCharacterEquality

variable {E : Type*}

/-- Equality of coordinate parity characters is equivalent to equality of all coordinate
remainders. -/
theorem integralCoordinateParityCharacter_eq_iff
    (L : Submodule ℤ (E → ℤ)) (e f : E) :
    integralCoordinateParityCharacter L e = integralCoordinateParityCharacter L f ↔
      ∀ x : L, x.val e % 2 = x.val f % 2 := by
  constructor
  · intro h x
    have hx := congrArg (fun c : Multiplicative L →* ℝ => c (Multiplicative.ofAdd x)) h
    rw [integralCoordinateParityCharacter_eq_one_sub,
      integralCoordinateParityCharacter_eq_one_sub] at hx
    have hr : ((x.val e % 2 : ℤ) : ℝ) = ((x.val f % 2 : ℤ) : ℝ) := by linarith
    exact_mod_cast hr
  · intro h
    ext x
    change integralCoordinateParityCharacter L e (Multiplicative.ofAdd (Multiplicative.toAdd x)) =
      integralCoordinateParityCharacter L f (Multiplicative.ofAdd (Multiplicative.toAdd x))
    rw [integralCoordinateParityCharacter_eq_one_sub,
      integralCoordinateParityCharacter_eq_one_sub, h]

/-- A coordinate parity character is trivial exactly when its coordinate is always even. -/
theorem integralCoordinateParityCharacter_eq_one_iff
    (L : Submodule ℤ (E → ℤ)) (e : E) :
    integralCoordinateParityCharacter L e = 1 ↔
      ∀ x : L, x.val e % 2 = 0 := by
  constructor
  · intro h x
    have hx := congrArg (fun c : Multiplicative L →* ℝ => c (Multiplicative.ofAdd x)) h
    rw [integralCoordinateParityCharacter_eq_one_sub] at hx
    change 1 - 2 * ((x.val e % 2 : ℤ) : ℝ) = 1 at hx
    have hr : ((x.val e % 2 : ℤ) : ℝ) = 0 := by linarith
    exact_mod_cast hr
  · intro h
    ext x
    change integralCoordinateParityCharacter L e (Multiplicative.ofAdd (Multiplicative.toAdd x)) = 1
    rw [integralCoordinateParityCharacter_eq_one_sub, h]
    norm_num

end IntegralParityCharacterEquality

end Theorie
namespace Theorie

section IntegralParityCharacterSum

variable {E : Type*} [Fintype E]

/-- The normalized sum of coordinate characters is twice the integral parity sum. -/
theorem integralParityCharacter_normalized_sum
    (L : Submodule ℤ (E → ℤ)) (x : L) :
    (∑ e : E, (1 - integralCoordinateParityCharacter L e (Multiplicative.ofAdd x))) =
      2 * ((∑ e : E, x.val e % 2 : ℤ) : ℝ) := by
  calc
    (∑ e : E, (1 - integralCoordinateParityCharacter L e (Multiplicative.ofAdd x))) =
        ∑ e : E, 2 * ((x.val e % 2 : ℤ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [integralCoordinateParityCharacter_eq_one_sub]
          ring
    _ = 2 * ((∑ e : E, x.val e % 2 : ℤ) : ℝ) := by
          rw [← Finset.mul_sum, Int.cast_sum]

end IntegralParityCharacterSum

end Theorie
namespace Theorie

section CharacterMultiplicity

variable {A I J : Type*} [MulOneClass A] [Fintype I] [Fintype J]

/-- Equality of normalized character sums implies equality of their formal coefficient
combinations. -/
theorem normalizedCharacterCombination_eq
    (c : I → (A →* ℝ)) (d : J → (A →* ℝ))
    (h : ∀ x : A, (∑ i : I, (1 - c i x)) = ∑ j : J, (1 - d j x)) :
    (∑ i : I, (Finsupp.single (1 : A →* ℝ) (1 : ℝ) - Finsupp.single (c i) (1 : ℝ))) =
      ∑ j : J, (Finsupp.single (1 : A →* ℝ) (1 : ℝ) - Finsupp.single (d j) (1 : ℝ)) := by
  classical
  apply (linearIndependent_monoidHom A ℝ).finsuppLinearCombination_injective
  simp only [map_sum, map_sub, Finsupp.linearCombination_single, one_smul]
  funext x
  simpa using h x

end CharacterMultiplicity

end Theorie

namespace Theorie

section CharacterMultiplicityExtraction

variable {A I J : Type*} [MulOneClass A] [Fintype I] [Fintype J]

/-- Normalized character sums determine the multiplicity of every nontrivial character. -/
theorem normalizedCharacterSum_eq_multiplicity
    (c : I → (A →* ℝ)) (d : J → (A →* ℝ))
    (h : ∀ x : A, (∑ i : I, (1 - c i x)) = ∑ j : J, (1 - d j x))
    (η : A →* ℝ) (hη : η ≠ 1) :
    Nat.card {i : I // c i = η} = Nat.card {j : J // d j = η} := by
  classical
  have hc := normalizedCharacterCombination_eq c d h
  let ev : ((A →* ℝ) →₀ ℝ) →+ ℝ :=
    { toFun := fun a => a η
      map_zero' := by simp
      map_add' := by intros; simp }
  have hv := congrArg ev hc
  simp only [map_sum, map_sub] at hv
  change (∑ i : I, ((Finsupp.single (1 : A →* ℝ) (1 : ℝ)) η - (Finsupp.single (c i) (1 : ℝ)) η)) =
    ∑ j : J, ((Finsupp.single (1 : A →* ℝ) (1 : ℝ)) η - (Finsupp.single (d j) (1 : ℝ)) η) at hv
  simp only [Finsupp.single_apply, ite_eq_right hη, zero_sub, Finset.sum_neg_distrib, neg_inj] at hv
  have hv₂ : (∑ i : I, if c i = η then (1 : ℝ) else 0) =
      ∑ j : J, if d j = η then (1 : ℝ) else 0 := by
    simpa only [eq_comm] using hv
  rw [Finset.sum_boole, Finset.sum_boole] at hv₂
  have hn : (Finset.univ.filter (fun i : I => c i = η)).card =
      (Finset.univ.filter (fun j : J => d j = η)).card := by
    exact_mod_cast hv₂
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [← Finset.card_univ (α := {i : I // c i = η}), ← Finset.card_univ (α := {j : J // d j = η})]
  rw [← Finset.card_subtype, ← Finset.card_subtype] at hn
  simpa using hn

end CharacterMultiplicityExtraction

end Theorie

namespace Theorie

section ParityCharacterPullback

variable {E F : Type*}

/-- Pullback of an integral coordinate parity character along an integral linear equivalence. -/
def transportedIntegralCoordinateParityCharacter
    {L : Submodule ℤ (E → ℤ)} {M : Submodule ℤ (F → ℤ)}
    (f : L ≃ₗ[ℤ] M) (e : F) : Multiplicative L →* ℝ where
  toFun x := integralCoordinateParityCharacter M e (Multiplicative.ofAdd (f (Multiplicative.toAdd x)))
  map_one' := by
    change integralCoordinateParityCharacter M e (Multiplicative.ofAdd (f 0)) = 1
    rw [map_zero]
    exact map_one _
  map_mul' x y := by
    change integralCoordinateParityCharacter M e (Multiplicative.ofAdd (f (Multiplicative.toAdd x + Multiplicative.toAdd y))) = _
    rw [map_add]
    exact map_mul (integralCoordinateParityCharacter M e) _ _

@[simp] theorem transportedIntegralCoordinateParityCharacter_apply
    {L : Submodule ℤ (E → ℤ)} {M : Submodule ℤ (F → ℤ)}
    (f : L ≃ₗ[ℤ] M) (e : F) (x : L) :
    transportedIntegralCoordinateParityCharacter f e (Multiplicative.ofAdd x) =
      integralCoordinateParityCharacter M e (Multiplicative.ofAdd (f x)) := rfl

end ParityCharacterPullback

end Theorie

namespace Theorie

section IntegralParityMultiplicityTransport

variable {E F : Type*} [Fintype E] [Fintype F]

/-- An integral equivalence preserving parity sums preserves every nontrivial coordinate
character multiplicity. -/
theorem integralParityCharacter_multiplicity_transport
    {L : Submodule ℤ (E → ℤ)} {M : Submodule ℤ (F → ℤ)}
    (f : L ≃ₗ[ℤ] M)
    (h : ∀ x : L, (∑ e : E, x.val e % 2) = ∑ j : F, (f x).val j % 2)
    (η : Multiplicative L →* ℝ) (hη : η ≠ 1) :
    Nat.card {e : E // integralCoordinateParityCharacter L e = η} =
      Nat.card {j : F // transportedIntegralCoordinateParityCharacter f j = η} := by
  apply normalizedCharacterSum_eq_multiplicity _ _ _ η hη
  intro x
  let y : L := Multiplicative.toAdd x
  change (∑ e : E, (1 - integralCoordinateParityCharacter L e (Multiplicative.ofAdd y))) =
    ∑ j : F, (1 - integralCoordinateParityCharacter M j (Multiplicative.ofAdd (f y)))
  rw [integralParityCharacter_normalized_sum, integralParityCharacter_normalized_sum, h y]

end IntegralParityMultiplicityTransport

end Theorie
namespace Theorie

section ParityCharacterPullbackTriviality

variable {E F : Type*}

/-- Pullback along an integral equivalence preserves and reflects trivial coordinate characters. -/
theorem transportedIntegralCoordinateParityCharacter_eq_one_iff
    {L : Submodule ℤ (E → ℤ)} {M : Submodule ℤ (F → ℤ)}
    (f : L ≃ₗ[ℤ] M) (e : F) :
    transportedIntegralCoordinateParityCharacter f e = 1 ↔
      integralCoordinateParityCharacter M e = 1 := by
  constructor
  · intro h
    ext y
    obtain ⟨x, hx⟩ := f.surjective (Multiplicative.toAdd y)
    have he := congrArg (fun c : Multiplicative L →* ℝ => c (Multiplicative.ofAdd x)) h
    change integralCoordinateParityCharacter M e (Multiplicative.ofAdd (f x)) = 1 at he
    rw [hx] at he
    exact he
  · intro h
    ext x
    change integralCoordinateParityCharacter M e (Multiplicative.ofAdd (f (Multiplicative.toAdd x))) = 1
    rw [h]
    rfl

end ParityCharacterPullbackTriviality

end Theorie

namespace Theorie

section NontrivialCharacterFibers

variable {A I : Type*} [MulOneClass A]

/-- Restricting to nontrivial characters does not change the fiber of a nontrivial character. -/
def nontrivialCharacterFiberEquiv
    (c : I → (A →* ℝ)) (η : {χ : A →* ℝ // χ ≠ 1}) :
    {i : {i : I // c i ≠ 1} // (⟨c i.val, i.property⟩ : {χ : A →* ℝ // χ ≠ 1}) = η} ≃
      {i : I // c i = η.val} where
  toFun i := ⟨i.val.val, congrArg Subtype.val i.property⟩
  invFun i := ⟨⟨i.val, fun h => η.property (i.property.symm.trans h)⟩,
    Subtype.ext i.property⟩
  left_inv i := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv i := by
    apply Subtype.ext
    rfl

end NontrivialCharacterFibers

end Theorie

namespace Theorie

section NontrivialCharacterEquivalence

variable {A I J : Type*} [MulOneClass A] [Fintype I] [Fintype J]

/-- Equal nontrivial character multiplicities give a character-preserving equivalence of their
indices. -/
theorem exists_nontrivialCharacterEquiv_of_multiplicity_eq
    (c : I → (A →* ℝ)) (d : J → (A →* ℝ))
    (h : ∀ η : A →* ℝ, η ≠ 1 →
      Nat.card {i : I // c i = η} = Nat.card {j : J // d j = η}) :
    ∃ p : {i : I // c i ≠ 1} ≃ {j : J // d j ≠ 1},
      ∀ i, d (p i).val = c i.val := by
  classical
  let c₀ : {i : I // c i ≠ 1} → {χ : A →* ℝ // χ ≠ 1} :=
    fun i => ⟨c i.val, i.property⟩
  let d₀ : {j : J // d j ≠ 1} → {χ : A →* ℝ // χ ≠ 1} :=
    fun j => ⟨d j.val, j.property⟩
  let q : ∀ η, {i // c₀ i = η} ≃ {j // d₀ j = η} := fun η =>
    (nontrivialCharacterFiberEquiv c η).trans
      ((Fintype.equivOfCardEq (by
        simpa only [Nat.card_eq_fintype_card] using h η.val η.property)).trans
        (nontrivialCharacterFiberEquiv d η).symm)
  refine ⟨Equiv.ofFiberEquiv q, ?_⟩
  intro i
  exact congrArg Subtype.val (Equiv.ofFiberEquiv_map q i)

end NontrivialCharacterEquivalence

end Theorie
namespace Theorie

section TransportedParityCharacterIdentification

variable {E F : Type*}

/-- Equality of transported coordinate characters is equivalent to pointwise equality of
integral coordinate parities. -/
theorem transportedIntegralCoordinateParityCharacter_eq_iff
    {L : Submodule ℤ (E → ℤ)} {M : Submodule ℤ (F → ℤ)}
    (f : L ≃ₗ[ℤ] M) (e : E) (j : F) :
    transportedIntegralCoordinateParityCharacter f j = integralCoordinateParityCharacter L e ↔
      ∀ x : L, (f x).val j % 2 = x.val e % 2 := by
  constructor
  · intro h x
    have hx := congrArg (fun c : Multiplicative L →* ℝ => c (Multiplicative.ofAdd x)) h
    rw [transportedIntegralCoordinateParityCharacter_apply,
      integralCoordinateParityCharacter_eq_one_sub,
      integralCoordinateParityCharacter_eq_one_sub] at hx
    have hr : (((f x).val j % 2 : ℤ) : ℝ) = ((x.val e % 2 : ℤ) : ℝ) := by
      linarith
    exact_mod_cast hr
  · intro h
    ext x
    let y : L := Multiplicative.toAdd x
    change integralCoordinateParityCharacter M j (Multiplicative.ofAdd (f y)) =
      integralCoordinateParityCharacter L e (Multiplicative.ofAdd y)
    rw [integralCoordinateParityCharacter_eq_one_sub,
      integralCoordinateParityCharacter_eq_one_sub, h y]

end TransportedParityCharacterIdentification

end Theorie

namespace Theorie

section IntegralParitySumTransport

variable {E F : Type*} [Fintype E] [Fintype F]

/-- The sum of coordinate parities is preserved by an intrinsic lattice isometry when both
parity classes admit unit representatives. -/
theorem integralParity_sum_transport (L : Submodule ℤ (E → ℤ))
    (M : Submodule ℤ (F → ℤ))
    (T : euclideanSpan L ≃ₗᵢ[ℝ] euclideanSpan M)
    (hm : ∀ z : euclideanSpan L, T z ∈ intrinsicLattice M ↔ z ∈ intrinsicLattice L)
    (x : L) (y : M)
    (hx : ∃ z : L, UnitCoefficients (x - (2 : ℤ) • z).val)
    (hy : ∃ z : M, UnitCoefficients (y - (2 : ℤ) • z).val)
    (hxy : T (integralIntrinsicEquiv L x).val = (integralIntrinsicEquiv M y).val) :
    (∑ e : E, x.val e % 2) = ∑ f : F, y.val f % 2 := by
  have hminx := integralParity_intrinsicMinimum L x hx
  have hminy := integralParity_intrinsicMinimum M y hy
  have hr := parityMetric_range_transport (intrinsicLattice L) (intrinsicLattice M)
    T hm (integralIntrinsicEquiv L x).val
  rw [hxy] at hr
  rw [hr] at hminx
  have heq := hminx.unique hminy
  exact_mod_cast heq

end IntegralParitySumTransport

end Theorie

namespace Theorie

section RestrictedIntegralSums

variable {E : Type*} [Fintype E]

/-- Restricting an integral sum to a finite subset containing its support preserves the sum. -/
theorem integralSum_restrict_of_zero_outside
    (S : Finset E) (a : E → ℤ)
    (ha : ∀ e : E, e ∉ S → a e = 0) :
    (∑ e : ↥S, a e.val) = ∑ e : E, a e := by
  classical
  calc
    (∑ e : ↥S, a e.val) = ∑ e ∈ S, a e :=
      (Finset.sum_subtype S (p := fun e => e ∈ S) (fun _ => Iff.rfl) a).symm
    _ = ∑ e : E, a e := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro e _ he
      exact ha e he

end RestrictedIntegralSums

end Theorie
namespace Theorie

section IntrinsicMetricBridge

variable {E : Type*} [Fintype E]

/-- The canonical integral equivalence to the intrinsic realization preserves the Euclidean
metric. -/
theorem integralIntrinsicEquiv_preserves_inner
    (L : Submodule ℤ (E → ℤ)) (x y : L) :
    inner ℝ (integralIntrinsicEquiv L x).val (integralIntrinsicEquiv L y).val =
      inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  change inner ℝ (intrinsicVector L x) (intrinsicVector L y) =
    inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)
  rw [intrinsicVector_inner, integralEmbedding_inner]

end IntrinsicMetricBridge

end Theorie

namespace Theorie

section IntrinsicIsometryTransport

variable {E F : Type*} [Fintype E] [Fintype F]

/-- An integral lattice equivalence induces an equivalence of intrinsic realizations. -/
def integralEquiv_toIntrinsic
    {L : Submodule ℤ (E → ℤ)} {M : Submodule ℤ (F → ℤ)}
    (f : L ≃ₗ[ℤ] M) : intrinsicLattice L ≃ₗ[ℤ] intrinsicLattice M :=
  (integralIntrinsicEquiv L).symm.trans (f.trans (integralIntrinsicEquiv M))

/-- An integral metric equivalence induces an intrinsic metric equivalence. -/
theorem integralEquiv_toIntrinsic_inner
    {L : Submodule ℤ (E → ℤ)} {M : Submodule ℤ (F → ℤ)}
    (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (integralEmbedding (f x).val)
      (integralEmbedding (f y).val) = inner ℝ (integralEmbedding x.val) (integralEmbedding y.val))
    (x y : intrinsicLattice L) :
    inner ℝ (integralEquiv_toIntrinsic f x).val (integralEquiv_toIntrinsic f y).val =
      inner ℝ x.val y.val := by
  obtain ⟨a, rfl⟩ := (integralIntrinsicEquiv L).surjective x
  obtain ⟨b, rfl⟩ := (integralIntrinsicEquiv L).surjective y
  simp only [integralEquiv_toIntrinsic, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [integralIntrinsicEquiv_preserves_inner, integralIntrinsicEquiv_preserves_inner]
  exact hf a b

end IntrinsicIsometryTransport

end Theorie
