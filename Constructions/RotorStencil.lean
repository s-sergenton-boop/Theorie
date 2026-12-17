import Certification.CornerPartition

/-! # The finite rotor-stator stencil of B02 §§8–9, without weighted networks.
The 21 cells are indexed with the 15 fixed squares first, then the six inserts. -/
namespace Theorie.Pavages
open scoped BigOperators

noncomputable def rotorSide (t : ℝ) : ℝ := 19*t^2+47*t+31

noncomputable def rotorLoX (t : ℝ) (i : Fin 21) : ℝ :=
  ![
    0,
    14*t^2 + 33*t + 20,
    0,
    5*t^2 + 13*t + 7,
    14*t^2 + 33*t + 20,
    16*t^2 + 30*t + 11,
    13*t^2 + 17*t,
    16*t^2 + 29*t + 14,
    16*t^2 + 30*t + 11,
    10*t^2 + 17*t + 6,
    14*t^2 + 21*t + 7,
    14*t^2 + 21*t + 7,
    10*t^2 + 17*t + 6,
    12*t^2 + 21*t + 11,
    14*t^2 + 33*t + 20,
    0,
    14*t^2 + 21*t + 7,
    19*t^2 + 36*t + 15,
    5*t^2 + 13*t + 7,
    12*t^2 + 21*t + 11,
    16*t^2 + 29*t + 14] i

noncomputable def rotorHiX (t : ℝ) (i : Fin 21) : ℝ :=
  ![
    14*t^2 + 21*t + 7,
    19*t^2 + 47*t + 31,
    5*t^2 + 13*t + 7,
    10*t^2 + 17*t + 6,
    19*t^2 + 36*t + 15,
    19*t^2 + 47*t + 31,
    16*t^2 + 30*t + 11,
    19*t^2 + 36*t + 15,
    19*t^2 + 36*t + 15,
    13*t^2 + 17*t,
    16*t^2 + 30*t + 11,
    16*t^2 + 29*t + 14,
    12*t^2 + 21*t + 11,
    14*t^2 + 21*t + 7,
    16*t^2 + 29*t + 14,
    13*t^2 + 17*t,
    14*t^2 + 33*t + 20,
    19*t^2 + 47*t + 31,
    14*t^2 + 21*t + 7,
    16*t^2 + 30*t + 11,
    16*t^2 + 30*t + 11] i

noncomputable def rotorLoY (t : ℝ) (i : Fin 21) : ℝ :=
  ![
    5*t^2 + 26*t + 24,
    14*t^2 + 33*t + 20,
    13*t + 17,
    13*t + 17,
    9*t^2 + 30*t + 25,
    0,
    0,
    6*t^2 + 23*t + 24,
    3*t^2 + 17*t + 20,
    13*t + 17,
    3*t^2 + 17*t + 20,
    5*t^2 + 26*t + 24,
    3*t^2 + 13*t + 11,
    3*t^2 + 17*t + 20,
    7*t^2 + 34*t + 31,
    0,
    7*t^2 + 34*t + 31,
    3*t^2 + 17*t + 20,
    5*t^2 + 17*t + 16,
    3*t^2 + 13*t + 11,
    5*t^2 + 26*t + 24] i

noncomputable def rotorHiY (t : ℝ) (i : Fin 21) : ℝ :=
  ![
    19*t^2 + 47*t + 31,
    19*t^2 + 47*t + 31,
    5*t^2 + 26*t + 24,
    5*t^2 + 17*t + 16,
    14*t^2 + 33*t + 20,
    3*t^2 + 17*t + 20,
    3*t^2 + 13*t + 11,
    9*t^2 + 30*t + 25,
    6*t^2 + 23*t + 24,
    3*t^2 + 13*t + 11,
    5*t^2 + 26*t + 24,
    7*t^2 + 34*t + 31,
    5*t^2 + 17*t + 16,
    5*t^2 + 17*t + 16,
    9*t^2 + 30*t + 25,
    13*t + 17,
    19*t^2 + 47*t + 31,
    14*t^2 + 33*t + 20,
    5*t^2 + 26*t + 24,
    3*t^2 + 17*t + 20,
    6*t^2 + 23*t + 24] i

noncomputable def rotorFixedSide (t : ℝ) (i : Fin 15) : ℝ :=
  ![
    14*t^2 + 21*t + 7,
    5*t^2 + 14*t + 11,
    5*t^2 + 13*t + 7,
    5*t^2 + 4*t - 1,
    5*t^2 + 3*t - 5,
    3*t^2 + 17*t + 20,
    3*t^2 + 13*t + 11,
    3*t^2 + 7*t + 1,
    3*t^2 + 6*t + 4,
    3*t^2 - 6,
    2*t^2 + 9*t + 4,
    2*t^2 + 8*t + 7,
    2*t^2 + 4*t + 5,
    2*t^2 - 4,
    2*t^2 - 4*t - 6] i

noncomputable def rotorMultiplier (t : ℝ) (i : Fin 6) : ℝ :=
  ![
    13*t + 17,
    12*t + 13,
    11*t + 16,
    9*t + 8,
    4*t + 9,
    t - 3] i

theorem rotorSide_pos {t : ℝ} (ht : 180 < t) : 0 < rotorSide t := by
  unfold rotorSide
  nlinarith [sq_nonneg t]

theorem rotorWidth_pos {t : ℝ} (ht : 180 < t) (i : Fin 21) :
    0 < rotorHiX t i - rotorLoX t i := by
  have h : 0 < t*(t-180) := mul_pos (by linarith) (by linarith)
  fin_cases i <;> norm_num [rotorHiX,rotorLoX] <;> nlinarith [sq_nonneg t]

theorem rotorHeight_pos {t : ℝ} (ht : 180 < t) (i : Fin 21) :
    0 < rotorHiY t i - rotorLoY t i := by
  have h : 0 < t*(t-180) := mul_pos (by linarith) (by linarith)
  fin_cases i <;> norm_num [rotorHiY,rotorLoY] <;> nlinarith [sq_nonneg t]

noncomputable def rotorCell (t : ℝ) (ht : 180 < t) (i : Fin 21) : RectangleCell :=
  ⟨rotorLoX t i,rotorLoY t i,rotorHiX t i-rotorLoX t i,rotorHiY t i-rotorLoY t i,
    rotorWidth_pos ht i,rotorHeight_pos ht i⟩

theorem rotorCell_count (t : ℝ) (ht : 180 < t) (i : Fin 21) (p : ℝ × ℝ) :
    (rotorCell t ht i).cornerCount p = cornerBox (rotorLoX t i) (rotorHiX t i)
      (rotorLoY t i) (rotorHiY t i) p := by
  change cornerBox (rotorLoX t i) (rotorLoX t i + (rotorHiX t i-rotorLoX t i))
    (rotorLoY t i) (rotorLoY t i + (rotorHiY t i-rotorLoY t i)) p = _
  rw [show rotorLoX t i + (rotorHiX t i-rotorLoX t i) = rotorHiX t i by ring,
    show rotorLoY t i + (rotorHiY t i-rotorLoY t i) = rotorHiY t i by ring]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The signed corner coefficients cancel exactly as polynomial expressions. -/
theorem rotorStencil_count (t : ℝ) (p : ℝ × ℝ) :
    (∑ i : Fin 21, cornerBox (rotorLoX t i) (rotorHiX t i) (rotorLoY t i) (rotorHiY t i) p) =
      cornerBox 0 (rotorSide t) 0 (rotorSide t) p := by
  simp [Fin.sum_univ_succ,rotorLoX,rotorHiX,rotorLoY,rotorHiY,cornerBox,rotorSide]
  ring

noncomputable def rotorPartition (t : ℝ) (ht : 180 < t) : RectanglePartition (rotorSide t) (rotorSide t) (Fin 21) :=
  RectanglePartition.ofCornerCount (rotorCell t ht) (rotorSide_pos ht) (rotorSide_pos ht) (by
    intro p
    simp only [rotorCell_count]
    exact rotorStencil_count t p)

def rotorFixedIndex (i : Fin 15) : Fin 21 := ⟨i.val,by have h := i.isLt; omega⟩
def rotorLongIndex (i : Fin 6) : Fin 21 := ⟨15+i.val,by have h := i.isLt; omega⟩

theorem rotorFixed_dimensions (t : ℝ) (ht : 180 < t) (i : Fin 15) :
    (rotorCell t ht (rotorFixedIndex i)).width = rotorFixedSide t i ∧
    (rotorCell t ht (rotorFixedIndex i)).height = rotorFixedSide t i := by
  fin_cases i <;> constructor <;>
    norm_num [rotorCell,rotorFixedIndex,rotorHiX,rotorLoX,rotorHiY,rotorLoY,rotorFixedSide] <;> ring

theorem rotorLong_dimensions (t : ℝ) (ht : 180 < t) (i : Fin 6) :
    ((rotorCell t ht (rotorLongIndex i)).width = t*rotorMultiplier t i ∧
      (rotorCell t ht (rotorLongIndex i)).height = rotorMultiplier t i) ∨
    ((rotorCell t ht (rotorLongIndex i)).width = rotorMultiplier t i ∧
      (rotorCell t ht (rotorLongIndex i)).height = t*rotorMultiplier t i) := by
  fin_cases i
  · left
    constructor
    · norm_num [rotorCell,rotorLongIndex,rotorHiX,rotorLoX,rotorHiY,rotorLoY,rotorMultiplier]
      ring
    · norm_num [rotorCell,rotorLongIndex,rotorHiX,rotorLoX,rotorHiY,rotorLoY,rotorMultiplier]
  · right
    constructor <;> norm_num [rotorCell,rotorLongIndex,rotorHiX,rotorLoX,rotorHiY,rotorLoY,rotorMultiplier] <;> ring
  · right
    constructor <;> norm_num [rotorCell,rotorLongIndex,rotorHiX,rotorLoX,rotorHiY,rotorLoY,rotorMultiplier] <;> ring
  · left
    constructor <;> norm_num [rotorCell,rotorLongIndex,rotorHiX,rotorLoX,rotorHiY,rotorLoY,rotorMultiplier] <;> ring
  · left
    constructor <;> norm_num [rotorCell,rotorLongIndex,rotorHiX,rotorLoX,rotorHiY,rotorLoY,rotorMultiplier] <;> ring
  · right
    constructor <;> norm_num [rotorCell,rotorLongIndex,rotorHiX,rotorLoX,rotorHiY,rotorLoY,rotorMultiplier] <;> ring
#print axioms rotorSide
#print axioms rotorLoX
#print axioms rotorHiX
#print axioms rotorLoY
#print axioms rotorHiY
#print axioms rotorFixedSide
#print axioms rotorMultiplier
#print axioms rotorSide_pos
#print axioms rotorWidth_pos
#print axioms rotorHeight_pos
#print axioms rotorCell
#print axioms rotorCell_count
#print axioms rotorStencil_count
#print axioms rotorPartition
#print axioms rotorFixedIndex
#print axioms rotorLongIndex
#print axioms rotorFixed_dimensions
#print axioms rotorLong_dimensions
end Theorie.Pavages
