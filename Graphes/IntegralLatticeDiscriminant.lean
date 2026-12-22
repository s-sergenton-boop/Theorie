import Fondations.IntegralLatticeDual
import Graphes.IncidenceLatticeCovolume
import Fondations.IntegerMatrixCokernelCard

/-!
# Integral lattice discriminants

Dual coordinates, Gram matrices, biduality and the integral Gram cokernel.
-/

noncomputable section

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators Matrix

variable {E : Type*} [Fintype E]
def intrinsicDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    Module.Basis ι ℝ (euclideanSpan L) :=
  LinearMap.BilinForm.dualBasis (innerₗ (euclideanSpan L))
    (intrinsicInner_nondegenerate L) (intrinsicRealBasis p)

theorem intrinsicRealBasis_span {ι : Type*}
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    Submodule.span ℤ (Set.range (intrinsicRealBasis p)) = intrinsicLattice L := by
  exact Module.Basis.ofZLatticeBasis_span ℝ _ _

theorem intrinsicDualLattice_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    intrinsicDualLattice L = Submodule.span ℤ (Set.range (intrinsicDualBasis p)) := by
  unfold intrinsicDualLattice intrinsicDualBasis
  rw [← intrinsicRealBasis_span p]
  exact LinearMap.BilinForm.dualSubmodule_span_of_basis _ _ _

theorem intrinsicDualLattice_bidual {ι : Type*} [Fintype ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (euclideanSpan L)) (intrinsicDualLattice L) =
      intrinsicLattice L := by
  unfold intrinsicDualLattice
  rw [← intrinsicRealBasis_span p]
  apply LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _
    (intrinsicInner_nondegenerate L) _ (intrinsicRealBasis p)
  constructor
  intro x y
  exact real_inner_comm (y : euclideanSpan L) (x : euclideanSpan L)

section GramCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

theorem intrinsicDualBasis_repr (p : Module.Basis ι ℤ L)
    (x : euclideanSpan L) (i : ι) :
    (intrinsicDualBasis p).repr x i = inner ℝ x (intrinsicRealBasis p i) := by
  exact LinearMap.BilinForm.dualBasis_repr_apply (intrinsicInner_nondegenerate L)
    (intrinsicRealBasis p) x i

theorem intrinsicRealBasis_inner (p : Module.Basis ι ℤ L) (i j : ι) :
    inner ℝ (intrinsicRealBasis p i) (intrinsicRealBasis p j) =
      (integralGram p i j : ℝ) := by
  rw [integralGram_real_apply]
  simp only [intrinsicRealBasis, Module.Basis.ofZLatticeBasis_apply]
  rfl

theorem intrinsicDualBasis_repr_realBasis (p : Module.Basis ι ℤ L) (i j : ι) :
    (intrinsicDualBasis p).repr (intrinsicRealBasis p j) i =
      (integralGram p i j : ℝ) := by
  rw [intrinsicDualBasis_repr, intrinsicRealBasis_inner]
  have h := congrArg (fun A : Matrix ι ι ℤ => A i j) (integralGram_transpose p)
  exact congrArg (fun n : ℤ => (n : ℝ)) h

end GramCoordinates

section DualCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

theorem mem_intrinsicDualLattice_iff_repr (p : Module.Basis ι ℤ L)
    (x : euclideanSpan L) :
    x ∈ intrinsicDualLattice L ↔
      ∀ i, ∃ n : ℤ, (intrinsicDualBasis p).repr x i = (n : ℝ) := by
  constructor
  · intro hx i
    rw [intrinsicDualBasis_repr]
    apply (mem_intrinsicDualLattice_iff L x).mp hx
    rw [← intrinsicRealBasis_span p]
    exact Submodule.subset_span (Set.mem_range_self i)
  · intro hx
    classical
    choose n hn using hx
    have he : x = ∑ i, n i • intrinsicDualBasis p i := by
      apply (intrinsicDualBasis p).repr.injective
      ext i
      simp [hn, Module.Basis.repr_self, Finsupp.single_apply]
    rw [he, intrinsicDualLattice_span p]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))

end DualCoordinates

section GramMatrixCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

def intrinsicRealGram (p : Module.Basis ι ℤ L) : Matrix ι ι ℝ :=
  (integralGram p).map (fun n : ℤ => (n : ℝ))

theorem intrinsicDualBasis_repr_mulVec (p : Module.Basis ι ℤ L)
    (x : euclideanSpan L) :
    (fun i => (intrinsicDualBasis p).repr x i) =
      intrinsicRealGram p *ᵥ (fun i => (intrinsicRealBasis p).repr x i) := by
  have hx := (intrinsicRealBasis p).sum_repr x
  funext i
  conv_lhs => rw [← hx]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    intrinsicDualBasis_repr_realBasis, intrinsicRealGram,
    Matrix.mulVec, dotProduct, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem intrinsicRealGram_isUnit_det (p : Module.Basis ι ℤ L) :

    IsUnit (intrinsicRealGram p).det := by

  apply isUnit_iff_ne_zero.mpr

  unfold intrinsicRealGram
  rw [← Int.cast_det]

  exact_mod_cast (ne_of_gt (integralGram_det_pos p))

theorem intrinsicRealGram_mulVec_injective (p : Module.Basis ι ℤ L) :

    Function.Injective (fun c : ι → ℝ => intrinsicRealGram p *ᵥ c) :=

  Matrix.mulVec_injective_iff_isUnit.mpr

    ((Matrix.isUnit_iff_isUnit_det _).mpr (intrinsicRealGram_isUnit_det p))
end GramMatrixCoordinates

section InverseGram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

theorem intrinsicRealBasis_repr_inverseGram (p : Module.Basis ι ℤ L)
    (x : euclideanSpan L) :
    (fun i => (intrinsicRealBasis p).repr x i) =
      (intrinsicRealGram p)⁻¹ *ᵥ (fun i => (intrinsicDualBasis p).repr x i) := by
  rw [intrinsicDualBasis_repr_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (intrinsicRealGram_isUnit_det p), Matrix.one_mulVec]

theorem mem_intrinsicDualLattice_iff_inverseGram (p : Module.Basis ι ℤ L)
    (x : euclideanSpan L) :
    x ∈ intrinsicDualLattice L ↔ ∃ z : ι → ℤ,
      (fun i => (intrinsicRealBasis p).repr x i) =
        (intrinsicRealGram p)⁻¹ *ᵥ (fun i => (z i : ℝ)) := by
  constructor
  · intro hx
    classical
    choose z hz using (mem_intrinsicDualLattice_iff_repr p x).mp hx
    exact ⟨z, (intrinsicRealBasis_repr_inverseGram p x).trans
      (congrArg (fun v => (intrinsicRealGram p)⁻¹ *ᵥ v) (funext hz))⟩
  · rintro ⟨z, hz⟩
    apply (mem_intrinsicDualLattice_iff_repr p x).mpr
    have hd := intrinsicDualBasis_repr_mulVec p x
    rw [hz, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (intrinsicRealGram_isUnit_det p), Matrix.one_mulVec] at hd
    exact fun i => ⟨z i, congrFun hd i⟩

end InverseGram

section RationalCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

def intrinsicRatGram (p : Module.Basis ι ℤ L) : Matrix ι ι ℚ :=
  (integralGram p).map (fun n : ℤ => (n : ℚ))

theorem intrinsicRatGram_cast (p : Module.Basis ι ℤ L) :
    (intrinsicRatGram p).map (Rat.castHom ℝ) = intrinsicRealGram p := by
  ext i j
  simp [intrinsicRatGram, intrinsicRealGram]

theorem intrinsicRatGram_isUnit_det (p : Module.Basis ι ℤ L) :

    IsUnit (intrinsicRatGram p).det := by

  apply isUnit_iff_ne_zero.mpr

  unfold intrinsicRatGram
  rw [← Int.cast_det]

  exact_mod_cast (ne_of_gt (integralGram_det_pos p))
theorem intrinsicRatGram_inverse_mulVec_cast (p : Module.Basis ι ℤ L)
    (z : ι → ℤ) :
    intrinsicRealGram p *ᵥ (fun j => (((intrinsicRatGram p)⁻¹ *ᵥ (fun k => (z k : ℚ))) j : ℝ)) =
      fun j => (z j : ℝ) := by
  have hq : intrinsicRatGram p *ᵥ ((intrinsicRatGram p)⁻¹ *ᵥ (fun j => (z j : ℚ)))
      = fun j => (z j : ℚ) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (intrinsicRatGram_isUnit_det p), Matrix.one_mulVec]
  funext i
  have hi := congrArg (Rat.castHom ℝ) (congrFun hq i)
  rw [RingHom.map_mulVec, intrinsicRatGram_cast] at hi
  simpa [Function.comp_def] using hi

theorem intrinsicDualLattice_rational_repr (p : Module.Basis ι ℤ L)
    (x : euclideanSpan L) (hx : x ∈ intrinsicDualLattice L) :
    ∃ z : ι → ℤ, ∀ i,
      (intrinsicRealBasis p).repr x i =
        (((intrinsicRatGram p)⁻¹ *ᵥ (fun j => (z j : ℚ))) i : ℝ) := by
  classical
  choose z hz using (mem_intrinsicDualLattice_iff_repr p x).mp hx
  let q : ι → ℚ := (intrinsicRatGram p)⁻¹ *ᵥ (fun j => (z j : ℚ))
  have hr : intrinsicRealGram p *ᵥ (fun j => (q j : ℝ)) = fun j => (z j : ℝ) :=
    intrinsicRatGram_inverse_mulVec_cast p z
  refine ⟨z, congrFun (intrinsicRealGram_mulVec_injective p ?_)⟩
  change intrinsicRealGram p *ᵥ (fun i => (intrinsicRealBasis p).repr x i)
    = intrinsicRealGram p *ᵥ (fun i => (q i : ℝ))
  rw [← intrinsicDualBasis_repr_mulVec, hr]
  exact funext hz

end RationalCoordinates

section DiscriminantCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

def intrinsicLatticeInDual (L : Submodule ℤ (E → ℤ)) :
    Submodule ℤ (intrinsicDualLattice L) :=
  (intrinsicLattice L).comap (intrinsicDualLattice L).subtype

abbrev IntrinsicDiscriminant (L : Submodule ℤ (E → ℤ)) :=
  (intrinsicDualLattice L) ⧸ intrinsicLatticeInDual L

def intrinsicBasisInLattice (p : Module.Basis ι ℤ L) (i : ι) :
    intrinsicLattice L := integralIntrinsicEquiv L (p i)

def intrinsicDualCoordinates (p : Module.Basis ι ℤ L) :
    intrinsicDualLattice L →ₗ[ℤ] (ι → ℤ) :=
  (LinearMap.pi fun i => ({
    toFun := fun φ : Module.Dual ℤ (intrinsicLattice L) => φ (intrinsicBasisInLattice p i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    } : Module.Dual ℤ (intrinsicLattice L) →ₗ[ℤ] ℤ)).comp
    (LinearMap.BilinForm.dualSubmoduleToDual (innerₗ (euclideanSpan L)) (intrinsicLattice L))

theorem intrinsicDualCoordinates_cast (p : Module.Basis ι ℤ L)
    (x : intrinsicDualLattice L) (i : ι) :
    (intrinsicDualCoordinates p x i : ℝ) =
      (intrinsicDualBasis p).repr x.val i := by
  rw [intrinsicDualBasis_repr]
  change ((LinearMap.BilinForm.dualSubmoduleParing (innerₗ (euclideanSpan L))
    x (intrinsicBasisInLattice p i) : ℤ) : ℝ) = _
  simpa [intrinsicRealBasis, intrinsicIntegralBasis, Module.Basis.map_apply,
    intrinsicBasisInLattice] using
    LinearMap.BilinForm.dualSubmoduleParing_spec (innerₗ (euclideanSpan L))
      x (intrinsicBasisInLattice p i)

end DiscriminantCoordinates

section DualCoordinateEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

omit [Fintype ι] [DecidableEq ι] in
theorem intrinsicDualCoordinates_injective (p : Module.Basis ι ℤ L) :
    Function.Injective (intrinsicDualCoordinates p) := by
  intro x y h
  apply LinearMap.BilinForm.dualSubmoduleToDual_injective _
    (intrinsicInner_nondegenerate L) (intrinsicLattice L)
    IsZLattice.span_top
  apply (intrinsicIntegralBasis p).ext
  intro i
  exact congrFun h i

theorem intrinsicDualCoordinates_surjective (p : Module.Basis ι ℤ L) :
    Function.Surjective (intrinsicDualCoordinates p) := by
  intro z
  let x : euclideanSpan L := ∑ i, z i • intrinsicDualBasis p i
  have hx : x ∈ intrinsicDualLattice L := by
    rw [intrinsicDualLattice_span p]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨⟨x, hx⟩, ?_⟩
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [intrinsicDualCoordinates_cast]
  simp [x, Module.Basis.repr_self, Finsupp.single_apply]

def intrinsicDualCoordinateEquiv (p : Module.Basis ι ℤ L) :
    intrinsicDualLattice L ≃ₗ[ℤ] (ι → ℤ) :=
  LinearEquiv.ofBijective (intrinsicDualCoordinates p)
    ⟨intrinsicDualCoordinates_injective p, intrinsicDualCoordinates_surjective p⟩

end DualCoordinateEquivalence

section GramImage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

def intrinsicLatticeToDual (L : Submodule ℤ (E → ℤ)) :
    intrinsicLattice L →ₗ[ℤ] intrinsicDualLattice L :=
  Submodule.inclusion (intrinsicLattice_le_dual L)

theorem intrinsicDualCoordinates_lattice (p : Module.Basis ι ℤ L)
    (x : L) :
    intrinsicDualCoordinates p (intrinsicLatticeToDual L (integralIntrinsicEquiv L x)) =
      integralGram p *ᵥ (fun i => p.repr x i) := by
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [intrinsicDualCoordinates_cast]
  have hr : (fun j => (intrinsicRealBasis p).repr (integralIntrinsicEquiv L x).val j) =
      fun j => (p.repr x j : ℝ) := by
    funext j
    simp [intrinsicRealBasis, intrinsicIntegralBasis]
  have h := intrinsicDualBasis_repr_mulVec p (integralIntrinsicEquiv L x).val
  rw [hr] at h
  change (intrinsicDualBasis p).repr (integralIntrinsicEquiv L x).val i = _
  rw [congrFun h i]
  have hc := RingHom.map_mulVec (Int.castRingHom ℝ) (integralGram p) (fun j => p.repr x j) i
  exact hc.symm

theorem intrinsicLatticeInDual_map (p : Module.Basis ι ℤ L) :
    (intrinsicLatticeInDual L).map (intrinsicDualCoordinateEquiv p).toLinearMap =
      LinearMap.range (integralGram p).mulVecLin := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    let y : intrinsicLattice L := ⟨x.val, hx⟩
    let u : L := (integralIntrinsicEquiv L).symm y
    have hu : intrinsicLatticeToDual L (integralIntrinsicEquiv L u) = x := by
      apply Subtype.ext
      simp [u, y, intrinsicLatticeToDual]
    refine ⟨fun i => p.repr u i, ?_⟩
    change integralGram p *ᵥ (fun i => p.repr u i) = intrinsicDualCoordinates p x
    rw [← intrinsicDualCoordinates_lattice, hu]
  · rintro ⟨v, rfl⟩
    let u : L := ∑ i, v i • p i
    refine ⟨intrinsicLatticeToDual L (integralIntrinsicEquiv L u), ?_, ?_⟩
    · exact (integralIntrinsicEquiv L u).property
    · change intrinsicDualCoordinates p (intrinsicLatticeToDual L (integralIntrinsicEquiv L u))
        = integralGram p *ᵥ v
      rw [intrinsicDualCoordinates_lattice]
      congr 1
      funext i
      simp [u, Module.Basis.repr_self, Finsupp.single_apply]

end GramImage

section DiscriminantCokernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}

def intrinsicDiscriminantEquiv (p : Module.Basis ι ℤ L) :
    IntrinsicDiscriminant L ≃ₗ[ℤ] IntegerMatrixCokernel (integralGram p) := by
  let e := intrinsicDualCoordinateEquiv p
  have h := intrinsicLatticeInDual_map p
  exact Submodule.Quotient.equiv (intrinsicLatticeInDual L) (integralGram p).mulVecLin.range
    (intrinsicDualCoordinateEquiv p) h

theorem intrinsicDiscriminant_card (p : Module.Basis ι ℤ L) :
    Nat.card (IntrinsicDiscriminant L) = (integralGram p).det.natAbs := by
  calc
    Nat.card (IntrinsicDiscriminant L) =
        Nat.card (IntegerMatrixCokernel (integralGram p)) :=
      Nat.card_congr (intrinsicDiscriminantEquiv p).toEquiv
    _ = (integralGram p).det.natAbs :=
      integerMatrixCokernel_card _ (ne_of_gt (integralGram_det_pos p))

theorem intrinsicDiscriminant_finite (p : Module.Basis ι ℤ L) :
    Finite (IntrinsicDiscriminant L) := by
  apply Nat.finite_of_card_ne_zero
  rw [intrinsicDiscriminant_card p]
  exact (Int.natAbs_pos.mpr (ne_of_gt (integralGram_det_pos p))).ne'

end DiscriminantCokernel

end Theorie.Reseaux
