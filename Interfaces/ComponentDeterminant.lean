import Interfaces.DeterminantDivisibility
import Interfaces.ComponentPaths
import Interfaces.ComponentKirchhoff

/-! # Determinants of the horizontal component network

The general arithmetic theorem for compatible networks applies to the
component network as well as to the level network. No embedding or
perfection assumption is needed. The gcd combines necessary divisibility
conditions without asserting a relation between the two determinants.
-/

open scoped BigOperators Matrix

namespace Theorie.Pavages

open Theorie.Reseaux HorizontalSides

variable {W H : ℝ} {n : ℕ}

/-- Signed determinant of the integer component Laplacian with both poles removed. -/
noncomputable def Tiling.componentReducedDet (T : Tiling W H n) : ℤ := by
  classical
  letI : Finite (HComponent T) := finite_components T
  letI : Fintype (HComponent T) := Fintype.ofFinite _
  exact ((componentNetwork T).reducedLaplacian
    ({bottomPole T, topPole T} : Finset (HComponent T)) ℤ).det

/-- The component determinant is nonzero, including an empty interior. -/
theorem Tiling.componentReducedDet_ne_zero (T : Tiling W H n) :
    T.componentReducedDet ≠ 0 := by
  classical
  let : Finite (HComponent T) := finite_components T
  let : Fintype (HComponent T) := Fintype.ofFinite _
  change ((componentNetwork T).reducedLaplacian
    ({bottomPole T, topPole T} : Finset (HComponent T)) ℤ).det ≠ 0
  apply (componentNetwork T).reducedLaplacian_int_det_ne_zero
  intro v
  exact ⟨bottomPole T, by simp, componentNetwork_connected T v (bottomPole T)⟩

/-- The primitive height divides the absolute component determinant. -/
theorem Tiling.height_dvd_componentReducedDet (T : Tiling W H n)
    (hprim : T.IsPrimitive) {h : ℕ} (hh : H = (h : ℝ)) :
    h ∣ T.componentReducedDet.natAbs := by
  classical
  let : Finite (HComponent T) := finite_components T
  let : Fintype (HComponent T) := Fintype.ofFinite _
  change h ∣ ((componentNetwork T).reducedLaplacian
    ({bottomPole T, topPole T} : Finset (HComponent T)) ℤ).det.natAbs
  exact T.height_dvd_det_of_network hprim hh (componentNetwork T)
    (bottomPole T) (topPole T) (componentPotential T)
    (componentPotential_bottom T) (componentPotential_top T)
    (componentNetwork_kirchhoff T) (componentNetwork_current T)

/-- The primitive width divides the corresponding determinant after transposition. -/
theorem Tiling.width_dvd_transpose_componentReducedDet (T : Tiling W H n)
    (hprim : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ)) :
    w ∣ T.transpose.componentReducedDet.natAbs := by
  apply T.transpose.height_dvd_componentReducedDet _ hw
  obtain ⟨a, ha, hg⟩ := hprim
  exact ⟨a, fun i => ha i, hg⟩

/-- Both horizontal determinants give a common divisibility constraint. -/
theorem Tiling.height_dvd_gcd_reducedDets (T : Tiling W H n)
    (hprim : T.IsPrimitive) {h : ℕ} (hh : H = (h : ℝ)) :
    h ∣ Nat.gcd T.levelReducedDet.natAbs T.componentReducedDet.natAbs :=
  Nat.dvd_gcd (T.height_dvd_levelReducedDet hprim hh)
    (T.height_dvd_componentReducedDet hprim hh)

/-- The analogous common constraint on the width uses the transposed tiling. -/
theorem Tiling.width_dvd_transpose_gcd_reducedDets (T : Tiling W H n)
    (hprim : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ)) :
    w ∣ Nat.gcd T.transpose.levelReducedDet.natAbs
      T.transpose.componentReducedDet.natAbs :=
  Nat.dvd_gcd (T.width_dvd_transpose_levelReducedDet hprim hw)
    (T.width_dvd_transpose_componentReducedDet hprim hw)

#print axioms Tiling.componentReducedDet
#print axioms Tiling.componentReducedDet_ne_zero
#print axioms Tiling.height_dvd_componentReducedDet
#print axioms Tiling.width_dvd_transpose_componentReducedDet
#print axioms Tiling.height_dvd_gcd_reducedDets
#print axioms Tiling.width_dvd_transpose_gcd_reducedDets

end Theorie.Pavages
