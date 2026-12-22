import Graphes.IntegralLatticeDiscriminant
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Intrinsic discriminant pairings

Rational pairings modulo integers, descent, basis independence and nondegeneracy.
-/

noncomputable section

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators Matrix

variable {E : Type*} [Fintype E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

abbrev RationalModInteger := AddCircle (1 : ℚ)

theorem rationalModInteger_intCast (n : ℤ) :
    ((n : ℚ) : RationalModInteger) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

def intrinsicDualRatCoordinates (p : Module.Basis ι ℤ L)
    (x : intrinsicDualLattice L) : ι → ℚ :=
  (intrinsicRatGram p)⁻¹ *ᵥ (fun i => (intrinsicDualCoordinates p x i : ℚ))

theorem intrinsicDualRatCoordinates_cast (p : Module.Basis ι ℤ L)
    (x : intrinsicDualLattice L) (i : ι) :
    (intrinsicDualRatCoordinates p x i : ℝ) =
      (intrinsicRealBasis p).repr x.val i := by
  have hr : intrinsicRealGram p *ᵥ (fun j => (intrinsicDualRatCoordinates p x j : ℝ))
      = fun j => (intrinsicDualCoordinates p x j : ℝ) :=
    intrinsicRatGram_inverse_mulVec_cast p (intrinsicDualCoordinates p x)
  apply congrFun (intrinsicRealGram_mulVec_injective p ?_) i
  change intrinsicRealGram p *ᵥ (fun j => (intrinsicDualRatCoordinates p x j : ℝ))
    = intrinsicRealGram p *ᵥ (fun j => (intrinsicRealBasis p).repr x.val j)
  rw [hr, ← intrinsicDualBasis_repr_mulVec]
  exact funext (intrinsicDualCoordinates_cast p x)

def intrinsicDualRatPair (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) : ℚ :=
  dotProduct (fun i => (intrinsicDualCoordinates p x i : ℚ))
    (intrinsicDualRatCoordinates p y)

def intrinsicDualModPair (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) : RationalModInteger :=
  (intrinsicDualRatPair p x y : RationalModInteger)

theorem intrinsicDualRatPair_cast (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) :
    (intrinsicDualRatPair p x y : ℝ) = inner ℝ x.val y.val := by
  unfold intrinsicDualRatPair dotProduct
  push_cast
  simp only [intrinsicDualCoordinates_cast, intrinsicDualRatCoordinates_cast,
    intrinsicDualBasis_repr]
  have hy := (intrinsicRealBasis p).sum_repr y.val
  conv_rhs => rw [← hy]
  simp only [inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem intrinsicDualRatPair_symm (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) :
    intrinsicDualRatPair p x y = intrinsicDualRatPair p y x := by
  apply Rat.cast_injective (α := ℝ)
  rw [intrinsicDualRatPair_cast, intrinsicDualRatPair_cast]
  exact real_inner_comm _ _

theorem intrinsicDualRatPair_add_left (p : Module.Basis ι ℤ L)
    (x y z : intrinsicDualLattice L) :
    intrinsicDualRatPair p (x + y) z = intrinsicDualRatPair p x z + intrinsicDualRatPair p y z := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  simp only [intrinsicDualRatPair_cast, Submodule.coe_add, inner_add_left]

theorem intrinsicDualRatPair_zsmul_left (p : Module.Basis ι ℤ L)
    (n : ℤ) (x y : intrinsicDualLattice L) :
    intrinsicDualRatPair p (n • x) y = n • intrinsicDualRatPair p x y := by
  apply Rat.cast_injective (α := ℝ)
  simp only [Submodule.coe_smul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast,
    intrinsicDualRatPair_cast]
  rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left]

theorem intrinsicDualModPair_zero_right (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) (hy : y ∈ intrinsicLatticeInDual L) :
    intrinsicDualModPair p x y = 0 := by
  obtain ⟨n, hn⟩ := (mem_intrinsicDualLattice_iff L x.val).mp x.property y.val hy
  have hq : intrinsicDualRatPair p x y = (n : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    rw [intrinsicDualRatPair_cast, Rat.cast_intCast]
    exact hn
  rw [intrinsicDualModPair, hq]
  exact rationalModInteger_intCast n

theorem intrinsicDualModPair_symm (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) :
    intrinsicDualModPair p x y = intrinsicDualModPair p y x := by
  unfold intrinsicDualModPair
  rw [intrinsicDualRatPair_symm p x y]

theorem intrinsicDualModPair_zero_left (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) (hx : x ∈ intrinsicLatticeInDual L) :
    intrinsicDualModPair p x y = 0 := by
  rw [intrinsicDualModPair_symm p x y]
  exact intrinsicDualModPair_zero_right p y x hx

theorem intrinsicDualModPair_add_left (p : Module.Basis ι ℤ L)
    (x y z : intrinsicDualLattice L) :
    intrinsicDualModPair p (x + y) z =
      intrinsicDualModPair p x z + intrinsicDualModPair p y z := by
  unfold intrinsicDualModPair
  rw [intrinsicDualRatPair_add_left, AddCircle.coe_add]

theorem intrinsicDualModPair_add_right (p : Module.Basis ι ℤ L)
    (x y z : intrinsicDualLattice L) :
    intrinsicDualModPair p x (y + z) =
      intrinsicDualModPair p x y + intrinsicDualModPair p x z := by
  rw [intrinsicDualModPair_symm p x (y + z), intrinsicDualModPair_add_left]
  rw [intrinsicDualModPair_symm p y x, intrinsicDualModPair_symm p z x]

theorem intrinsicDualModPair_zsmul_left (p : Module.Basis ι ℤ L)
    (n : ℤ) (x y : intrinsicDualLattice L) :
    intrinsicDualModPair p (n • x) y = n • intrinsicDualModPair p x y := by
  unfold intrinsicDualModPair
  rw [intrinsicDualRatPair_zsmul_left, AddCircle.coe_zsmul]

theorem intrinsicDualModPair_zsmul_right (p : Module.Basis ι ℤ L)
    (n : ℤ) (x y : intrinsicDualLattice L) :
    intrinsicDualModPair p x (n • y) = n • intrinsicDualModPair p x y := by
  rw [intrinsicDualModPair_symm p x (n • y), intrinsicDualModPair_zsmul_left]
  rw [intrinsicDualModPair_symm p y x]

private def intrinsicDualModPairLinear (p : Module.Basis ι ℤ L) :
    intrinsicDualLattice L →ₗ[ℤ] intrinsicDualLattice L →ₗ[ℤ] RationalModInteger where
  toFun x := {
    toFun := intrinsicDualModPair p x
    map_add' := intrinsicDualModPair_add_right p x
    map_smul' := fun n y => intrinsicDualModPair_zsmul_right p n x y }
  map_add' x y := by
    ext z
    exact intrinsicDualModPair_add_left p x y z
  map_smul' n x := by
    ext y
    exact intrinsicDualModPair_zsmul_left p n x y

private def intrinsicDiscriminantPairRight (p : Module.Basis ι ℤ L) :
    intrinsicDualLattice L →ₗ[ℤ] IntrinsicDiscriminant L →ₗ[ℤ] RationalModInteger where
  toFun x := (intrinsicLatticeInDual L).liftQ (intrinsicDualModPairLinear p x) (by
    intro y hy
    change intrinsicDualModPair p x y = 0
    exact intrinsicDualModPair_zero_right p x y hy)
  map_add' x y := by
    apply (intrinsicLatticeInDual L).quot_hom_ext
    intro z
    exact intrinsicDualModPair_add_left p x y z
  map_smul' n x := by
    apply (intrinsicLatticeInDual L).quot_hom_ext
    intro y
    exact intrinsicDualModPair_zsmul_left p n x y

def intrinsicDiscriminantPairOfBasis (p : Module.Basis ι ℤ L) :
    IntrinsicDiscriminant L →ₗ[ℤ] IntrinsicDiscriminant L →ₗ[ℤ] RationalModInteger :=
  (intrinsicLatticeInDual L).liftQ (intrinsicDiscriminantPairRight p) (by
    intro x hx
    change intrinsicDiscriminantPairRight p x = 0
    apply (intrinsicLatticeInDual L).quot_hom_ext
    intro y
    exact intrinsicDualModPair_zero_left p x y hx)

theorem intrinsicDiscriminantPairOfBasis_mk (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) :
    intrinsicDiscriminantPairOfBasis p ((intrinsicLatticeInDual L).mkQ x)
      ((intrinsicLatticeInDual L).mkQ y) = intrinsicDualModPair p x y := by
  rfl

theorem intrinsicDiscriminantPairOfBasis_symm (p : Module.Basis ι ℤ L)
    (a b : IntrinsicDiscriminant L) :
    intrinsicDiscriminantPairOfBasis p a b = intrinsicDiscriminantPairOfBasis p b a := by
  obtain ⟨x, rfl⟩ := (intrinsicLatticeInDual L).mkQ_surjective a
  obtain ⟨y, rfl⟩ := (intrinsicLatticeInDual L).mkQ_surjective b
  rw [intrinsicDiscriminantPairOfBasis_mk, intrinsicDiscriminantPairOfBasis_mk]
  exact intrinsicDualModPair_symm p x y

theorem intrinsicDiscriminantPairOfBasis_inverseGram (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) :
    intrinsicDiscriminantPairOfBasis p ((intrinsicLatticeInDual L).mkQ x)
      ((intrinsicLatticeInDual L).mkQ y) =
      ((dotProduct (fun i => (intrinsicDualCoordinates p x i : ℚ))
        ((intrinsicRatGram p)⁻¹ *ᵥ (fun i => (intrinsicDualCoordinates p y i : ℚ))) : ℚ) :
          RationalModInteger) := by
  rfl

theorem intrinsicDiscriminantPair_basis_independent
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : Module.Basis ι ℤ L) (q : Module.Basis κ ℤ L)
    (a b : IntrinsicDiscriminant L) :
    intrinsicDiscriminantPairOfBasis p a b = intrinsicDiscriminantPairOfBasis q a b := by
  obtain ⟨x, rfl⟩ := (intrinsicLatticeInDual L).mkQ_surjective a
  obtain ⟨y, rfl⟩ := (intrinsicLatticeInDual L).mkQ_surjective b
  rw [intrinsicDiscriminantPairOfBasis_mk, intrinsicDiscriminantPairOfBasis_mk]
  unfold intrinsicDualModPair
  have h : intrinsicDualRatPair p x y = intrinsicDualRatPair q x y := by
    apply Rat.cast_injective (α := ℝ)
    rw [intrinsicDualRatPair_cast, intrinsicDualRatPair_cast]
  rw [h]

theorem intrinsicDiscriminantPairOfBasis_nondegenerate (p : Module.Basis ι ℤ L)
    (a : IntrinsicDiscriminant L)
    (ha : ∀ b : IntrinsicDiscriminant L, intrinsicDiscriminantPairOfBasis p a b = 0) :
    a = 0 := by
  obtain ⟨x, rfl⟩ := (intrinsicLatticeInDual L).mkQ_surjective a
  have hx : x.val ∈ LinearMap.BilinForm.dualSubmodule
      (innerₗ (euclideanSpan L)) (intrinsicDualLattice L) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    have h := ha ((intrinsicLatticeInDual L).mkQ ⟨y, hy⟩)
    rw [intrinsicDiscriminantPairOfBasis_mk] at h
    unfold intrinsicDualModPair at h
    rw [AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    have hq : (n : ℚ) = intrinsicDualRatPair p x ⟨y, hy⟩ := by
      simpa using hn
    have hr := congrArg (Rat.castHom ℝ) hq
    change ((n : ℚ) : ℝ) = (intrinsicDualRatPair p x ⟨y, hy⟩ : ℝ) at hr
    rw [Rat.cast_intCast, intrinsicDualRatPair_cast] at hr
    rw [Submodule.mem_one]
    exact ⟨n, hr⟩
  rw [intrinsicDualLattice_bidual p] at hx
  change x ∈ LinearMap.ker (intrinsicLatticeInDual L).mkQ
  rw [Submodule.ker_mkQ]
  exact hx

/-- The canonical discriminant pairing, independent of any supplied integral basis. -/
def intrinsicDiscriminantPair (L : Submodule ℤ (E → ℤ)) :
    IntrinsicDiscriminant L →ₗ[ℤ] IntrinsicDiscriminant L →ₗ[ℤ] RationalModInteger := by
  classical
  let p := Module.Free.chooseBasis ℤ L
  letI : Fintype (Module.Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
  exact intrinsicDiscriminantPairOfBasis p

theorem intrinsicDiscriminantPair_eq_ofBasis (p : Module.Basis ι ℤ L)
    (a b : IntrinsicDiscriminant L) :
    intrinsicDiscriminantPair L a b = intrinsicDiscriminantPairOfBasis p a b := by
  classical
  unfold intrinsicDiscriminantPair
  apply intrinsicDiscriminantPair_basis_independent

theorem intrinsicDiscriminantPair_mk (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) :
    intrinsicDiscriminantPair L ((intrinsicLatticeInDual L).mkQ x)
      ((intrinsicLatticeInDual L).mkQ y) = intrinsicDualModPair p x y := by
  rw [intrinsicDiscriminantPair_eq_ofBasis p, intrinsicDiscriminantPairOfBasis_mk]

theorem intrinsicDiscriminantPair_symm (L : Submodule ℤ (E → ℤ))
    (a b : IntrinsicDiscriminant L) :
    intrinsicDiscriminantPair L a b = intrinsicDiscriminantPair L b a := by
  classical
  unfold intrinsicDiscriminantPair
  apply intrinsicDiscriminantPairOfBasis_symm

theorem intrinsicDiscriminantPair_nondegenerate (L : Submodule ℤ (E → ℤ))
    (a : IntrinsicDiscriminant L)
    (ha : ∀ b : IntrinsicDiscriminant L, intrinsicDiscriminantPair L a b = 0) :
    a = 0 := by
  classical
  unfold intrinsicDiscriminantPair at ha
  exact intrinsicDiscriminantPairOfBasis_nondegenerate _ a ha

/-- Computation of the canonical discriminant pairing using any integral basis. -/
theorem intrinsicDiscriminantPair_inverseGram (p : Module.Basis ι ℤ L)
    (x y : intrinsicDualLattice L) :
    intrinsicDiscriminantPair L ((intrinsicLatticeInDual L).mkQ x)
      ((intrinsicLatticeInDual L).mkQ y) =
      ((dotProduct (fun i => (intrinsicDualCoordinates p x i : ℚ))
        ((intrinsicRatGram p)⁻¹ *ᵥ (fun i => (intrinsicDualCoordinates p y i : ℚ))) : ℚ) :
          RationalModInteger) := by
  rw [intrinsicDiscriminantPair_eq_ofBasis p]
  exact intrinsicDiscriminantPairOfBasis_inverseGram p x y

end Theorie.Reseaux
