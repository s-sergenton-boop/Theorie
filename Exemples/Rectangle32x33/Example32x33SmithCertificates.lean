import Exemples.Rectangle32x33.Example32x33Determinants
import Certification.IntegerSmithCertificate

/-! # Exact Smith certificates for the reduced Laplacians -/

open Theorie.Reseaux
open scoped Matrix

namespace Theorie.Pavages.Example32x33

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

def hSmithFactors : Fin 5 → ℕ := ![1, 1, 1, 2, 32]

theorem hSmithFactors_positive : PositiveSmithFactors hSmithFactors := by
  unfold PositiveSmithFactors
  decide

def hSmithCertificate :
    IntegerSmithCertificate (hLaplacian.submatrix Fin.succ Fin.succ) hSmithFactors where
  left := Matrix.of ![![-1, 0, 0, 0, 0],
    ![-4, -1, 0, 0, 0],
    ![-81, -22, 1, -7, 0],
    ![-2327, -633, 26, -203, -2],
    ![8982, 2442, -104, 781, 5]]
  right := Matrix.of ![![0, 0, -45, -7, -42],
    ![1, 0, -136, -19, -118],
    ![0, 0, 1, -2, -8],
    ![0, 1, -139, -20, -123],
    ![0, 0, -360, -49, -307]]
  leftInv := Matrix.of ![![-1, 0, 0, 0, 0],
    ![4, -1, 0, 0, 0],
    ![0, -1, 547, 35, 14],
    ![-1, 3, 78, 5, 2],
    ![-1, -1, -806, -53, -21]]
  rightInv := Matrix.of ![![-3, 1, 1, 0, 0],
    ![-11, 0, 4, 1, 1],
    ![-222, 0, 91, 0, 28],
    ![-3187, 0, 1305, 0, 402],
    ![769, 0, -315, 0, -97]]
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

def vSmithFactors : Fin 5 → ℕ := ![1, 1, 1, 1, 66]

theorem vSmithFactors_positive : PositiveSmithFactors vSmithFactors := by
  unfold PositiveSmithFactors
  decide

def vSmithCertificate :
    IntegerSmithCertificate (vLaplacian.submatrix Fin.succ Fin.succ) vSmithFactors where
  left := Matrix.of ![![-1, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0],
    ![1, 0, 0, 0, -1],
    ![0, 1, 1, 1, 2],
    ![-15, 15, 11, 10, 34]]
  right := Matrix.of ![![0, 0, 0, 1, -3],
    ![0, 0, 1, 0, 3],
    ![1, -1, 3, -1, 11],
    ![0, 1, -3, 4, -20],
    ![0, 0, 0, 1, -2]]
  leftInv := Matrix.of ![![-1, 0, 0, 0, 0],
    ![-1, 1, 0, 0, 0],
    ![4, -5, 14, -10, 1],
    ![-1, 4, -12, 11, -1],
    ![-1, 0, -1, 0, 0]]
  rightInv := Matrix.of ![![-3, 0, 1, 1, 0],
    ![-3, 3, 0, 1, -1],
    ![3, 1, 0, 0, -3],
    ![-2, 0, 0, 0, 3],
    ![-1, 0, 0, 0, 1]]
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

#print axioms Theorie.Pavages.Example32x33.hSmithFactors
#print axioms Theorie.Pavages.Example32x33.hSmithFactors_positive
#print axioms Theorie.Pavages.Example32x33.hSmithCertificate
#print axioms Theorie.Pavages.Example32x33.vSmithFactors
#print axioms Theorie.Pavages.Example32x33.vSmithFactors_positive
#print axioms Theorie.Pavages.Example32x33.vSmithCertificate

end Theorie.Pavages.Example32x33
