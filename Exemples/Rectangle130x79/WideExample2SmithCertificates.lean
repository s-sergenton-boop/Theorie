import Exemples.Rectangle130x79.WideExample2Determinants
import Certification.IntegerSmithCertificate

/-! # Exact Smith certificates for the reduced Laplacians -/

open Theorie.Reseaux
open scoped Matrix

namespace Theorie.Pavages.WideExample2

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def hSmithFactors : Fin 5 → ℕ := ![1, 1, 1, 1, 130]

theorem hSmithFactors_positive : PositiveSmithFactors hSmithFactors := by
  unfold PositiveSmithFactors
  decide

def hSmithCertificate :
    IntegerSmithCertificate (hLaplacian.submatrix Fin.succ Fin.succ) hSmithFactors where
  left := Matrix.of ![![-1, 0, 0, 0, 0],
    ![-3, -1, 0, 0, 0],
    ![3, 1, -1, 0, 0],
    ![26, 12, 11, 7, 10],
    ![61, 28, 25, 16, 23]]
  right := Matrix.of ![![0, 0, 0, 0, 1],
    ![1, 0, 0, -1, 58],
    ![0, 0, 0, 1, -55],
    ![0, 0, 1, 7, -394],
    ![0, 1, 0, -3, 173]]
  leftInv := Matrix.of ![![-1, 0, 0, 0, 0],
    ![3, -1, 0, 0, 0],
    ![0, -1, -1, 0, 0],
    ![0, -1, 3, 23, -10],
    ![-1, 3, -1, -16, 7]]
  rightInv := Matrix.of ![![-3, 1, 1, 0, 0],
    ![-8, 0, 3, 0, 1],
    ![9, 0, -7, 1, 0],
    ![55, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0]]
  left_leftInv := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  leftInv_left := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_rightInv := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rightInv_right := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal_eq := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

def vSmithFactors : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 79]

theorem vSmithFactors_positive : PositiveSmithFactors vSmithFactors := by
  unfold PositiveSmithFactors
  decide

def vSmithCertificate :
    IntegerSmithCertificate (vLaplacian.submatrix Fin.succ Fin.succ) vSmithFactors where
  left := Matrix.of ![![-1, 0, 0, 0, 0, 0],
    ![-3, -1, 0, 0, 0, 0],
    ![3, 1, -1, 0, 0, 0],
    ![-14, -5, 1, -1, 0, 0],
    ![-2, -1, -1, -1, -1, -1],
    ![50, 29, 42, 37, 39, 38]]
  right := Matrix.of ![![0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 0, -1, -1],
    ![0, 0, 0, 0, 1, 4],
    ![0, 1, 0, 0, -3, -4],
    ![0, 0, 1, 0, 6, 15],
    ![0, 0, 0, 1, -18, -34]]
  leftInv := Matrix.of ![![-1, 0, 0, 0, 0, 0],
    ![3, -1, 0, 0, 0, 0],
    ![0, -1, -1, 0, 0, 0],
    ![-1, 4, -1, -1, 0, 0],
    ![0, -1, 3, -1, 38, 1],
    ![0, -1, -1, 2, -39, -1]]
  rightInv := Matrix.of ![![-3, 1, 1, 0, 0, 0],
    ![-8, 0, 3, 1, 0, 0],
    ![9, 0, -6, 0, 1, 0],
    ![-38, 0, 18, 0, 0, 1],
    ![-4, 0, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0]]
  left_leftInv := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  leftInv_left := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_rightInv := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rightInv_right := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal_eq := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

#print axioms Theorie.Pavages.WideExample2.hSmithFactors
#print axioms Theorie.Pavages.WideExample2.hSmithFactors_positive
#print axioms Theorie.Pavages.WideExample2.hSmithCertificate
#print axioms Theorie.Pavages.WideExample2.vSmithFactors
#print axioms Theorie.Pavages.WideExample2.vSmithFactors_positive
#print axioms Theorie.Pavages.WideExample2.vSmithCertificate

end Theorie.Pavages.WideExample2
