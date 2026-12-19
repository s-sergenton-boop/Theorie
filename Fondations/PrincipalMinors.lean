import Fondations.DiagonalDeterminant
import Mathlib.Tactic

/-! # Principal minors and diagonal determinant expansions -/

open scoped BigOperators Matrix

namespace Theorie

section BasicMinors

variable {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

/-- Principal minor indexed by a finite subset. -/
def transferPrincipalMinor (M : Matrix E E R) (A : Finset E) : R :=
  (M.submatrix (Subtype.val : ↥A → E) (Subtype.val : ↥A → E)).det

/-- I1. Multiplicative diagonal perturbation expands into principal minors. -/
theorem det_one_add_diagonal_mul_eq_sum_principalMinors
    (M : Matrix E E R) (x : E → R) :
    (1 + Matrix.diagonal x * M).det =
      ∑ A : Finset E, transferPrincipalMinor M A * (∏ e ∈ A, x e) := by
  classical
  let D := (Matrix.detRowAlternating : (E → R) [⋀^E]→ₗ[R] R)
  calc
    _ = ∑ A : Finset E, D (A.piecewise (Matrix.diagonal x * M).row (1 : Matrix E E R).row) := by
      change D ((1 + Matrix.diagonal x * M : Matrix E E R).row) = _
      change D ((1 : Matrix E E R).row + (Matrix.diagonal x * M).row) = _
      rw [add_comm]
      exact D.map_add_univ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      have hs : A.piecewise (Matrix.diagonal x * M).row (1 : Matrix E E R).row =
          fun i => (if i ∈ A then x i else 1) •
            A.piecewise M.row (1 : Matrix E E R).row i := by
        funext i j
        by_cases hi : i ∈ A
        · simp [Finset.piecewise, hi, Matrix.diagonal_mul, Matrix.row]
        · simp [Finset.piecewise, hi, Matrix.row]
      rw [hs, D.map_smul_univ]
      simp only [Finset.prod_ite_mem, Finset.univ_inter, smul_eq_mul]
      rw [mul_comm]
      congr 1
      unfold transferPrincipalMinor
      change (Matrix.of (A.piecewise M.row (1 : Matrix E E R).row)).det = _
      exact Matrix.det_piecewise_one_eq_submatrix_det M A

omit [Fintype E] in
/-- I1. The empty principal minor is one. -/
theorem transferPrincipalMinor_empty (M : Matrix E E R) :
    transferPrincipalMinor M ∅ = 1 := by
  unfold transferPrincipalMinor
  simp

end BasicMinors

section DiagonalMinors

variable {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

/-- J3. Principal minors under left diagonal multiplication. -/
theorem transferPrincipalMinor_diagonal_mul
    (M : Matrix E E R) (c : E → R) (A : Finset E) :
    transferPrincipalMinor (Matrix.diagonal c * M) A =
      (∏ e ∈ A, c e) * transferPrincipalMinor M A := by
  classical
  unfold transferPrincipalMinor
  have he : (Matrix.diagonal c * M).submatrix
      (Subtype.val : ↥A → E) (Subtype.val : ↥A → E) =
      Matrix.diagonal (fun e : ↥A => c e.val) *
        M.submatrix (Subtype.val : ↥A → E) (Subtype.val : ↥A → E) := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [he, Matrix.det_mul, Matrix.det_diagonal]
  have hp : (∏ i : ↥A, c i.val) = ∏ e ∈ A, c e := by
    change (∏ i ∈ A.attach, c i.val) = ∏ e ∈ A, c e
    exact Finset.prod_attach A c
  rw [hp]

/-- J4. Principal minors under right diagonal multiplication. -/
theorem transferPrincipalMinor_mul_diagonal
    (M : Matrix E E R) (c : E → R) (A : Finset E) :
    transferPrincipalMinor (M * Matrix.diagonal c) A =
      transferPrincipalMinor M A * (∏ e ∈ A, c e) := by
  classical
  unfold transferPrincipalMinor
  have he : (M * Matrix.diagonal c).submatrix
      (Subtype.val : ↥A → E) (Subtype.val : ↥A → E) =
      M.submatrix (Subtype.val : ↥A → E) (Subtype.val : ↥A → E) *
        Matrix.diagonal (fun e : ↥A => c e.val) := by
    ext i j
    simp [Matrix.mul_diagonal]
  rw [he, Matrix.det_mul, Matrix.det_diagonal]
  have hp : (∏ i : ↥A, c i.val) = ∏ e ∈ A, c e := by
    change (∏ i ∈ A.attach, c i.val) = ∏ e ∈ A, c e
    exact Finset.prod_attach A c
  rw [hp]

end DiagonalMinors

section SingletonMinor

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- J6. A singleton principal minor is the corresponding diagonal entry. -/
theorem transferPrincipalMinor_singleton (M : Matrix E E R) (e : E) :
    transferPrincipalMinor M {e} = M e e := by
  classical
  unfold transferPrincipalMinor
  let i : ↥({e} : Finset E) := ⟨e, Finset.mem_singleton_self e⟩
  let : Subsingleton ↥({e} : Finset E) := ⟨fun a b => by
    apply Subtype.ext
    exact (Finset.mem_singleton.mp a.property).trans
      (Finset.mem_singleton.mp b.property).symm⟩
  exact Matrix.det_eq_elem_of_subsingleton _ i

end SingletonMinor

section MinorInvariance

variable {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

/-- J7. Principal minors are invariant under signed diagonal conjugation. -/
theorem transferPrincipalMinor_signed_conjugation
    (M : Matrix E E R) (s : E → R) (A : Finset E)
    (hs : ∀ e, s e * s e = 1) :
    transferPrincipalMinor (Matrix.diagonal s * M * Matrix.diagonal s) A =
      transferPrincipalMinor M A := by
  rw [transferPrincipalMinor_mul_diagonal, transferPrincipalMinor_diagonal_mul]
  have hp : (∏ e ∈ A, s e) * (∏ e ∈ A, s e) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [hs]
  calc
    _ = ((∏ e ∈ A, s e) * (∏ e ∈ A, s e)) * transferPrincipalMinor M A := by ring
    _ = _ := by rw [hp, one_mul]

end MinorInvariance

section MinorReindexing

variable {E F R : Type*} [DecidableEq E] [DecidableEq F] [CommRing R]

/-- J7. Simultaneous relabeling of the prescribed rows and columns preserves the minor. -/
theorem transferPrincipalMinor_reindex
    (M : Matrix E E R) (N : Matrix F F R)
    (A : Finset E) (D : Finset F) (e : ↥D ≃ ↥A)
    (h : ∀ i j : ↥D, N i.val j.val = M (e i).val (e j).val) :
    transferPrincipalMinor N D = transferPrincipalMinor M A := by
  unfold transferPrincipalMinor
  have he : N.submatrix (Subtype.val : ↥D → F) (Subtype.val : ↥D → F) =
      (M.submatrix (Subtype.val : ↥A → E) (Subtype.val : ↥A → E)).submatrix e e := by
    ext i j
    exact h i j
  rw [he, Matrix.det_submatrix_equiv_self]

end MinorReindexing

section MinorScaling

variable {E R S : Type*} [DecidableEq E] [CommRing R] [CommRing S]

/-- J5. Scalar multiplication of a principal minor. -/
theorem transferPrincipalMinor_smul (M : Matrix E E R) (t : R) (A : Finset E) :
    transferPrincipalMinor (t • M) A = t ^ A.card * transferPrincipalMinor M A := by
  classical
  unfold transferPrincipalMinor
  change (t • M.submatrix (Subtype.val : ↥A → E) (Subtype.val : ↥A → E)).det = _
  rw [Matrix.det_smul]
  simp

/-- J5. Principal minors commute with change of coefficient ring. -/
theorem transferPrincipalMinor_map (M : Matrix E E R) (f : R →+* S) (A : Finset E) :
    transferPrincipalMinor (M.map f) A = f (transferPrincipalMinor M A) := by
  unfold transferPrincipalMinor
  exact (f.map_det (M.submatrix (Subtype.val : ↥A → E) (Subtype.val : ↥A → E))).symm

end MinorScaling

section PairMinor

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- K7. The principal minor of two distinct indices is a two-by-two determinant. -/
theorem transferPrincipalMinor_pair (M : Matrix E E R)
    (e f : E) (hef : e ≠ f) :
    transferPrincipalMinor M {e, f} = M e e * M f f - M e f * M f e := by
  classical
  let a : ↥({e, f} : Finset E) := ⟨e, by simp⟩
  let b : ↥({e, f} : Finset E) := ⟨f, by simp⟩
  let q : Fin 2 → ↥({e, f} : Finset E) := ![a, b]
  have hq : Function.Bijective q := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        exact hef (congrArg Subtype.val hij)
      · exfalso
        exact hef (congrArg Subtype.val hij).symm
      · rfl
    · intro x
      have hx := x.property
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · exact ⟨0, Subtype.ext hx.symm⟩
      · exact ⟨1, Subtype.ext hx.symm⟩
  let u := Equiv.ofBijective q hq
  unfold transferPrincipalMinor
  rw [← Matrix.det_submatrix_equiv_self u, Matrix.det_fin_two]
  rfl

end PairMinor

#print axioms Theorie.transferPrincipalMinor
#print axioms Theorie.det_one_add_diagonal_mul_eq_sum_principalMinors
#print axioms Theorie.transferPrincipalMinor_empty
#print axioms Theorie.transferPrincipalMinor_diagonal_mul
#print axioms Theorie.transferPrincipalMinor_mul_diagonal
#print axioms Theorie.transferPrincipalMinor_singleton
#print axioms Theorie.transferPrincipalMinor_signed_conjugation
#print axioms Theorie.transferPrincipalMinor_reindex
#print axioms Theorie.transferPrincipalMinor_smul
#print axioms Theorie.transferPrincipalMinor_map
#print axioms Theorie.transferPrincipalMinor_pair

end Theorie
