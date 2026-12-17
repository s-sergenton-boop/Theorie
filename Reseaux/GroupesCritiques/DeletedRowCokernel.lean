import Fondations.IntegerPolarQuotient
import Reseaux.GroupesCritiques.CriticalEdgeClasses

/-! # A marked coordinate can be deleted from the rows of a matrix -/

open scoped Matrix

namespace Theorie.Reseaux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Delete one output coordinate. -/
def deleteCoordinate (a : ι) : (ι → ℤ) →ₗ[ℤ] ({i : ι // i ≠ a} → ℤ) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem deleteCoordinate_surjective (a : ι) :
    Function.Surjective (deleteCoordinate a) := by
  classical
  intro x
  refine ⟨fun i => if h : i ≠ a then x ⟨i,h⟩ else 0,?_⟩
  funext i
  simp [deleteCoordinate, i.property]

omit [Fintype ι] in
theorem deleteCoordinate_ker (a : ι) :
    LinearMap.ker (deleteCoordinate a) = Submodule.span ℤ {(Pi.single a 1 : ι → ℤ)} := by
  ext x
  constructor
  · intro hx
    change deleteCoordinate a x = 0 at hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨x a,?_⟩
    funext i
    by_cases h : i = a
    · subst i
      simp
    · have hzero : x i = 0 := congrFun hx ⟨i,h⟩
      simp [h,hzero]
  · intro hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
    change deleteCoordinate a (t • (Pi.single a 1 : ι → ℤ)) = 0
    funext i
    simp [deleteCoordinate, i.property]

/-- Rectangular cokernel obtained by deleting a row only, not a column. -/
abbrev IntegerDeletedRowCokernel (A : Matrix ι ι ℤ) (a : ι) :=
  ({i : ι // i ≠ a} → ℤ) ⧸
    LinearMap.range (A.submatrix Subtype.val id : Matrix {i : ι // i ≠ a} ι ℤ).mulVecLin

omit [DecidableEq ι] in
theorem deleteCoordinate_mulVec (A : Matrix ι ι ℤ) (a : ι) (z : ι → ℤ) :
    deleteCoordinate a (A *ᵥ z) =
      (A.submatrix (Subtype.val : {i : ι // i ≠ a} → ι) id) *ᵥ z := by
  rfl

theorem deletedRowCokernel_ker (A : Matrix ι ι ℤ) (a : ι) :
    LinearMap.ker ((LinearMap.range
      (A.submatrix (Subtype.val : {i : ι // i ≠ a} → ι) id).mulVecLin).mkQ
        ∘ₗ deleteCoordinate a) =
      LinearMap.range A.mulVecLin ⊔ Submodule.span ℤ {(Pi.single a 1 : ι → ℤ)} := by
  let N := LinearMap.range (A.submatrix (Subtype.val : {i : ι // i ≠ a} → ι) id).mulVecLin
  let P := LinearMap.range A.mulVecLin
  let S := Submodule.span ℤ {(Pi.single a 1 : ι → ℤ)}
  ext x
  change N.mkQ (deleteCoordinate a x) = 0 ↔ x ∈ P ⊔ S
  rw [show N.mkQ (deleteCoordinate a x) = 0 ↔ deleteCoordinate a x ∈ N from
    Submodule.Quotient.mk_eq_zero _]
  constructor
  · rintro ⟨z,hz⟩
    change (A.submatrix (Subtype.val : {i : ι // i ≠ a} → ι) id) *ᵥ z = deleteCoordinate a x at hz
    have hz' : deleteCoordinate a (A *ᵥ z) = deleteCoordinate a x :=
      (deleteCoordinate_mulVec A a z).trans hz
    have hy : x - A *ᵥ z ∈ S := by
      change x - A *ᵥ z ∈ Submodule.span ℤ {(Pi.single a 1 : ι → ℤ)}
      rw [← deleteCoordinate_ker]
      change deleteCoordinate a (x - A *ᵥ z) = 0
      rw [map_sub, hz', sub_self]
    exact Submodule.mem_sup.mpr ⟨A *ᵥ z,⟨z,rfl⟩,x - A *ᵥ z,hy,by abel⟩
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨z,rfl⟩ := hu
    have hv' : deleteCoordinate a v = 0 := by
      have hh : v ∈ LinearMap.ker (deleteCoordinate a) := by
        rw [deleteCoordinate_ker]
        exact hv
      exact hh
    refine ⟨z,?_⟩
    change (A.submatrix (Subtype.val : {i : ι // i ≠ a} → ι) id) *ᵥ z =
      deleteCoordinate a x
    have he' : A *ᵥ z + v = x := he
    rw [← he', map_add, hv', add_zero, deleteCoordinate_mulVec]

/-- Killing the class of a coordinate vector in the square cokernel deletes
that row from the presentation, retaining all original columns. -/
noncomputable def integerPolarQuotientDeletedRowEquiv (A : Matrix ι ι ℤ) (a : ι) :
    IntegerPolarQuotient A (Pi.single a 1) ≃ₗ[ℤ] IntegerDeletedRowCokernel A a := by
  let N := LinearMap.range (A.submatrix (Subtype.val : {i : ι // i ≠ a} → ι) id).mulVecLin
  let f := N.mkQ ∘ₗ deleteCoordinate a
  exact (integerPolarQuotientEquiv A (Pi.single a 1)).trans
    (((LinearMap.range A.mulVecLin ⊔ Submodule.span ℤ {(Pi.single a 1 : ι → ℤ)}).quotEquivOfEq _
      (deletedRowCokernel_ker A a).symm).trans
      (f.quotKerEquivOfSurjective (N.mkQ_surjective.comp (deleteCoordinate_surjective a))))

#print axioms deleteCoordinate
#print axioms deleteCoordinate_surjective
#print axioms deleteCoordinate_ker
#print axioms IntegerDeletedRowCokernel
#print axioms deleteCoordinate_mulVec
#print axioms deletedRowCokernel_ker
#print axioms integerPolarQuotientDeletedRowEquiv

end Theorie.Reseaux
