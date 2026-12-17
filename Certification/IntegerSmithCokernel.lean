import Certification.IntegerSmithCertificate
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.Basic

/-! # Certified diagonalization gives a product of cyclic groups -/

open scoped Matrix

namespace Theorie.Reseaux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℤ} {d : ι → ℕ}

/-- The residue of the transformed integer vector, one modulus per coordinate. -/
def IntegerSmithCertificate.residueMap (C : IntegerSmithCertificate A d) :
    (ι → ℤ) →ₗ[ℤ] (∀ i, ZMod (d i)) :=
  ({ toFun := fun x i => ((C.left *ᵥ x) i : ZMod (d i))
     map_zero' := by
       funext i
       simp
     map_add' := by
       intro x y
       funext i
       change ((C.left *ᵥ (x+y)) i : ZMod (d i)) =
         ((C.left *ᵥ x) i : ZMod (d i)) + ((C.left *ᵥ y) i : ZMod (d i))
       simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add] } :
     (ι → ℤ) →+ (∀ i, ZMod (d i))).toIntLinearMap

theorem IntegerSmithCertificate.residueMap_surjective (C : IntegerSmithCertificate A d) :
    Function.Surjective C.residueMap := by
  intro y
  have h (i : ι) : ∃ t : ℤ, (t : ZMod (d i)) = y i :=
    ZMod.intCast_surjective (y i)
  choose x hx using h
  refine ⟨C.leftInv *ᵥ x, ?_⟩
  funext i
  change ((C.left *ᵥ (C.leftInv *ᵥ x)) i : ZMod (d i)) = y i
  rw [Matrix.mulVec_mulVec, C.left_leftInv, Matrix.one_mulVec]
  exact hx i

theorem IntegerSmithCertificate.range_eq_ker (C : IntegerSmithCertificate A d) :
    LinearMap.range A.mulVecLin = LinearMap.ker C.residueMap := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change C.residueMap (A *ᵥ z) = 0
    have hz : C.right *ᵥ (C.rightInv *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, C.right_rightInv, Matrix.one_mulVec]
    have h := C.diagonal_mulVec (C.rightInv *ᵥ z)
    rw [hz] at h
    funext i
    change ((C.left *ᵥ (A *ᵥ z)) i : ZMod (d i)) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨_, congrFun h i⟩
  · intro hx
    change C.residueMap x = 0 at hx
    have h (i : ι) : (d i : ℤ) ∣ (C.left *ᵥ x) i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hx i)
    choose z hz using h
    have he : C.left *ᵥ x = C.left *ᵥ (A *ᵥ (C.right *ᵥ z)) := by
      rw [C.diagonal_mulVec]
      exact funext hz
    have hinv (y : ι → ℤ) : C.leftInv *ᵥ (C.left *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, C.leftInv_left, Matrix.one_mulVec]
    have hh := congrArg (fun y => C.leftInv *ᵥ y) he
    change C.leftInv *ᵥ (C.left *ᵥ x) =
      C.leftInv *ᵥ (C.left *ᵥ (A *ᵥ (C.right *ᵥ z))) at hh
    rw [hinv, hinv] at hh
    exact ⟨C.right *ᵥ z, hh.symm⟩

/-- A certificate yields the full group structure, not merely its cardinal. -/
noncomputable def IntegerSmithCertificate.cokernelEquiv (C : IntegerSmithCertificate A d) :
    IntegerMatrixCokernel A ≃ₗ[ℤ] (∀ i, ZMod (d i)) :=
  ((LinearMap.range A.mulVecLin).quotEquivOfEq _ C.range_eq_ker).trans
    (C.residueMap.quotKerEquivOfSurjective C.residueMap_surjective)

/-- Rebase on an equal matrix, retaining the numerical transformations
definitionally. This lets class coordinates be computed after transport. -/
def IntegerSmithCertificate.ofEq {B : Matrix ι ι ℤ}
    (C : IntegerSmithCertificate A d) (h : A = B) : IntegerSmithCertificate B d where
  left := C.left
  right := C.right
  leftInv := C.leftInv
  rightInv := C.rightInv
  left_leftInv := C.left_leftInv
  leftInv_left := C.leftInv_left
  right_rightInv := C.right_rightInv
  rightInv_right := C.rightInv_right
  diagonal_eq := by rw [← h]; exact C.diagonal_eq

#print axioms IntegerSmithCertificate.ofEq
#print axioms IntegerSmithCertificate.residueMap
#print axioms IntegerSmithCertificate.residueMap_surjective
#print axioms IntegerSmithCertificate.range_eq_ker
#print axioms IntegerSmithCertificate.cokernelEquiv

end Theorie.Reseaux
