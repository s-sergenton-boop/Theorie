import Graphes.IncidenceLatticeGram
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators Matrix

section IntrinsicCovolume

variable {E : Type*} [Fintype E]

/-- Transport of an integral lattice basis to its intrinsic Euclidean lattice. -/
def intrinsicIntegralBasis {ι : Type*}
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    Module.Basis ι ℤ (intrinsicLattice L) :=
  p.map (integralIntrinsicEquiv L)

/-- The corresponding real basis of the intrinsic Euclidean span. -/
def intrinsicRealBasis {ι : Type*}
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    Module.Basis ι ℝ (euclideanSpan L) :=
  (intrinsicIntegralBasis p).ofZLatticeBasis ℝ (intrinsicLattice L)

/-- The geometric covolume uses the canonical Euclidean volume of the intrinsic span. -/
def geometricCovolume (L : Submodule ℤ (E → ℤ)) : ℝ :=
  ZLattice.covolume (intrinsicLattice L) (MeasureTheory.volume : MeasureTheory.Measure (euclideanSpan L))

/-- The algebraic covolume is the square root of the integral Gram determinant. -/
def algebraicCovolume {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) : ℝ :=
  Real.sqrt ((integralGram p).det : ℝ)

/-- The geometric covolume is strictly positive, including in dimension zero. -/
theorem geometricCovolume_pos (L : Submodule ℤ (E → ℤ)) :
    0 < geometricCovolume L := by
  unfold geometricCovolume
  exact ZLattice.covolume_pos _ _

end IntrinsicCovolume


section IntrinsicGramIdentification

variable {E : Type*} [Fintype E]

/-- The intrinsic real basis realizes the original integral basis in Euclidean edge space. -/
theorem intrinsicRealBasis_coe {ι : Type*}
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) (i : ι) :
    (intrinsicRealBasis p i).val = integralEmbedding (p i).val := by
  rw [intrinsicRealBasis, Module.Basis.ofZLatticeBasis_apply]
  change ((intrinsicIntegralBasis p i).val).val = _
  rw [intrinsicIntegralBasis, Module.Basis.map_apply]
  rfl

/-- The intrinsic real Gram matrix is the real cast of the integral Gram matrix. -/
theorem intrinsicRealGram_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    Matrix.gram ℝ (fun i => intrinsicRealBasis p i) =
      (integralGram p).map (Int.castRingHom ℝ) := by
  ext i j
  change inner ℝ (intrinsicRealBasis p i).val (intrinsicRealBasis p j).val =
    (integralGram p i j : ℝ)
  rw [intrinsicRealBasis_coe, intrinsicRealBasis_coe]
  exact (integralGram_real_apply p i j).symm

/-- An orthonormal basis indexed by the indices of the integral lattice basis. -/
def intrinsicOrthonormalBasis {ι : Type*} [Fintype ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    OrthonormalBasis ι ℝ (euclideanSpan L) := by
  classical
  have h : Module.finrank ℝ (euclideanSpan L) = Fintype.card ι :=
    Module.finrank_eq_card_basis (intrinsicRealBasis p)
  exact (stdOrthonormalBasis ℝ (euclideanSpan L)).reindex
    ((Fintype.equivFinOfCardEq h.symm).symm)

end IntrinsicGramIdentification


section OrthonormalCovolumeCoordinates

variable {E : Type*} [Fintype E]

/-- The fundamental domain of the intrinsic orthonormal basis has unit Euclidean volume. -/
theorem orthonormalFundamentalDomain_volume {ι : Type*} [Fintype ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    MeasureTheory.volume (ZSpan.fundamentalDomain (intrinsicOrthonormalBasis p).toBasis) = 1 := by
  classical
  rw [MeasureTheory.measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped
    (intrinsicOrthonormalBasis p).toBasis MeasureTheory.volume)]
  exact (intrinsicOrthonormalBasis p).volume_parallelepiped

/-- The real volume of the orthonormal fundamental domain is one. -/
theorem orthonormalFundamentalDomain_measureReal {ι : Type*} [Fintype ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    MeasureTheory.volume.real (ZSpan.fundamentalDomain (intrinsicOrthonormalBasis p).toBasis) = 1 := by
  simp [MeasureTheory.measureReal_def, orthonormalFundamentalDomain_volume p]

/-- Coordinates of the intrinsic real lattice basis in the orthonormal basis. -/
def intrinsicCoordinateMatrix {ι : Type*} [Fintype ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) : Matrix ι ι ℝ :=
  (intrinsicOrthonormalBasis p).toBasis.toMatrix (intrinsicRealBasis p)

end OrthonormalCovolumeCoordinates


section GeometricCovolumeBridge

variable {E : Type*} [Fintype E]

/-- The actual geometric covolume is the absolute determinant in orthonormal coordinates. -/
theorem geometricCovolume_eq_abs_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    geometricCovolume L = |(intrinsicCoordinateMatrix p).det| := by
  unfold geometricCovolume
  rw [ZLattice.covolume_eq_det_mul_measureReal (intrinsicLattice L)
    MeasureTheory.volume (intrinsicIntegralBasis p) (intrinsicOrthonormalBasis p).toBasis]
  rw [orthonormalFundamentalDomain_measureReal p, mul_one, Module.Basis.det_apply]
  unfold intrinsicCoordinateMatrix
  congr 2
  ext i j
  rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply]
  rw [intrinsicRealBasis, Module.Basis.ofZLatticeBasis_apply]
  rfl

/-- The intrinsic real Gram matrix is the transpose product of orthonormal coordinates. -/
theorem intrinsicRealGram_eq_coordinateProduct {ι : Type*} [Fintype ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    Matrix.gram ℝ (fun i => intrinsicRealBasis p i) =
      (intrinsicCoordinateMatrix p)ᵀ * intrinsicCoordinateMatrix p := by
  rw [Matrix.gram_eq_conjTranspose_mul (intrinsicOrthonormalBasis p)]
  have hm : (Matrix.of fun i j => (intrinsicOrthonormalBasis p).repr
      (intrinsicRealBasis p j) i) = intrinsicCoordinateMatrix p := by
    ext i j
    rfl
  rw [hm]
  congr 1

end GeometricCovolumeBridge


section CovolumeGramCorrespondence

variable {E : Type*} [Fintype E]

/-- The square of the actual geometric covolume equals the integral Gram determinant. -/
theorem geometricCovolume_sq_eq_gram_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    geometricCovolume L ^ 2 = ((integralGram p).det : ℝ) := by
  calc
    geometricCovolume L ^ 2 = |(intrinsicCoordinateMatrix p).det| ^ 2 := by
      rw [geometricCovolume_eq_abs_det p]
    _ = (intrinsicCoordinateMatrix p).det ^ 2 := sq_abs _
    _ = ((intrinsicCoordinateMatrix p)ᵀ * intrinsicCoordinateMatrix p).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
    _ = (Matrix.gram ℝ (fun i => intrinsicRealBasis p i)).det := by
      rw [intrinsicRealGram_eq_coordinateProduct p]
    _ = ((integralGram p).det : ℝ) := by
      rw [intrinsicRealGram_eq p]
      exact ((Int.castRingHom ℝ).map_det (integralGram p)).symm

/-- Every integral lattice Gram determinant is strictly positive, also in rank zero. -/
theorem integralGram_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    0 < (integralGram p).det := by
  have h : (0 : ℝ) < ((integralGram p).det : ℝ) := by
    rw [← geometricCovolume_sq_eq_gram_det p]
    exact pow_pos (geometricCovolume_pos L) 2
  exact_mod_cast h

/-- The independently defined algebraic and geometric covolumes coincide. -/
theorem algebraicCovolume_eq_geometricCovolume {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    algebraicCovolume p = geometricCovolume L := by
  unfold algebraicCovolume
  rw [← geometricCovolume_sq_eq_gram_det p]
  exact Real.sqrt_sq (le_of_lt (geometricCovolume_pos L))

/-- The algebraic covolume is independent of every finite integral basis. -/
theorem algebraicCovolume_basis_independent {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : Submodule ℤ (E → ℤ)}
    (p : Module.Basis ι ℤ L) (q : Module.Basis κ ℤ L) :
    algebraicCovolume p = algebraicCovolume q := by
  rw [algebraicCovolume_eq_geometricCovolume p, algebraicCovolume_eq_geometricCovolume q]

end CovolumeGramCorrespondence


section GraphicGeometricCovolume

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The square of the geometric cycle lattice covolume equals the spanning tree count. -/
theorem geometricCycleCovolume_sq_eq_spanningTrees (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    geometricCovolume G.intCycleLattice ^ 2 = ((G.spanningTrees b).card : ℝ) := by
  rw [geometricCovolume_sq_eq_gram_det (fundamentalCycleBasis G b T hT),
    fundamentalCycleGram_det_eq_spanningTrees G b T hT]
  norm_cast

/-- The square of the geometric cut lattice covolume equals the spanning tree count. -/
theorem geometricCutCovolume_sq_eq_spanningTrees (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    geometricCovolume G.intCutLattice ^ 2 = ((G.spanningTrees b).card : ℝ) := by
  rw [geometricCovolume_sq_eq_gram_det (fundamentalCutBasis G b T hT),
    fundamentalCutGram_det_eq_spanningTrees G b T hT]
  norm_cast

/-- The geometric cycle lattice covolume is the square root of the spanning tree count. -/
theorem geometricCycleCovolume_eq_sqrt_spanningTrees (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    geometricCovolume G.intCycleLattice = Real.sqrt ((G.spanningTrees b).card : ℝ) := by
  rw [← geometricCycleCovolume_sq_eq_spanningTrees G b T hT]
  exact (Real.sqrt_sq (le_of_lt (geometricCovolume_pos G.intCycleLattice))).symm

/-- The geometric cut lattice covolume is the square root of the spanning tree count. -/
theorem geometricCutCovolume_eq_sqrt_spanningTrees (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    geometricCovolume G.intCutLattice = Real.sqrt ((G.spanningTrees b).card : ℝ) := by
  rw [← geometricCutCovolume_sq_eq_spanningTrees G b T hT]
  exact (Real.sqrt_sq (le_of_lt (geometricCovolume_pos G.intCutLattice))).symm

/-- The cycle and cut lattices have equal actual geometric covolumes. -/
theorem geometricCycleCutCovolume_eq (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    geometricCovolume G.intCycleLattice = geometricCovolume G.intCutLattice := by
  rw [geometricCycleCovolume_eq_sqrt_spanningTrees G b T hT,
    geometricCutCovolume_eq_sqrt_spanningTrees G b T hT]

end GraphicGeometricCovolume

section ZeroRankCovolume

variable {E : Type*} [Fintype E]


/-- The actual geometric covolume in rank zero is one. -/
theorem geometricCovolume_eq_one_of_empty_basis {ι : Type*}
    [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    geometricCovolume L = 1 := by
  rw [← algebraicCovolume_eq_geometricCovolume p, algebraicCovolume,
    integralGram_det_empty p]
  simp

end ZeroRankCovolume

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {E : Type*} [Fintype E]

/-- The geometric covolume of the zero lattice in its real span is one. -/
theorem zeroIntegralLattice_geometricCovolume :
    geometricCovolume (⊥ : Submodule ℤ (E → ℤ)) = 1 :=
  geometricCovolume_eq_one_of_empty_basis (Module.Basis.empty (⊥ : Submodule ℤ (E → ℤ)) : Module.Basis (Fin 0) ℤ (⊥ : Submodule ℤ (E → ℤ)))

end
end
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The geometric cycle covolume of a tree is one. -/
theorem treeGeometricCycleCovolume (G : Network V E) (b : V)
    (hT : Finset.univ ∈ G.spanningTrees b) :
    geometricCovolume G.intCycleLattice = 1 := by
  rw [treeIntegralCycleLattice_eq_bot G b hT]
  exact zeroIntegralLattice_geometricCovolume

/-- The geometric cut covolume of a tree is one. -/
theorem treeGeometricCutCovolume (G : Network V E) (b : V)
    (hT : Finset.univ ∈ G.spanningTrees b) :
    geometricCovolume G.intCutLattice = 1 := by
  rw [← algebraicCovolume_eq_geometricCovolume (fundamentalCutBasis G b Finset.univ hT), algebraicCovolume, treeIntegralCutGram_det]
  simp

end
end
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Subsingleton V] [Fintype E] [DecidableEq E]

/-- The geometric cycle covolume of a single-vertex network is one. -/
theorem singleVertex_cycleCovolume (G : Network V E) (b : V) :
    geometricCovolume G.intCycleLattice = 1 := by
  rw [← algebraicCovolume_eq_geometricCovolume (fundamentalCycleBasis G b ∅ (singleVertex_empty_mem_spanningTrees G b)), algebraicCovolume, singleVertex_cycleGram_det]
  simp

omit [DecidableEq V] [DecidableEq E] in
/-- The geometric cut covolume of a single-vertex network is one. -/
theorem singleVertex_cutCovolume (G : Network V E) :
    geometricCovolume G.intCutLattice = 1 := by
  rw [singleVertex_intCutLattice_eq_bot G]
  exact zeroIntegralLattice_geometricCovolume

end
end
end Theorie.Reseaux
