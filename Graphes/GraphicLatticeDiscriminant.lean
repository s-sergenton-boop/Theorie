import Graphes.IntegralDiscriminantPairing
import Graphes.GraphicTreePrescriptions
import Reseaux.SymmetricTransferProjection

/-!
# Graphic lattice discriminants

Integral projections, surjectivity, common kernels and canonical discriminant equivalences.
-/

noncomputable section

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators Matrix

variable {E : Type*} [Fintype E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Submodule ℤ (E → ℤ)}
section IntegralProjection

theorem intrinsicProjection_mem_dual (L : Submodule ℤ (E → ℤ))
    (z : E → ℤ) :
    (euclideanSpan L).orthogonalProjectionOnto (integralEmbedding z) ∈
      intrinsicDualLattice L := by
  apply (mem_intrinsicDualLattice_iff L _).mpr
  intro y hy
  change y.val ∈ euclideanLattice L at hy
  obtain ⟨w, hw, he⟩ := (mem_euclideanLattice_iff L y.val).mp hy
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ∃ n : ℤ, inner ℝ (integralEmbedding z) y.val = (n : ℝ)
  rw [← he, integralEmbedding_inner]
  exact ⟨_, rfl⟩

def intrinsicIntegralProjection (L : Submodule ℤ (E → ℤ)) :
    (E → ℤ) →ₗ[ℤ] intrinsicDualLattice L :=
  (((euclideanSpan L).orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ).comp
    integralEmbedding).codRestrict (intrinsicDualLattice L)
      (intrinsicProjection_mem_dual L)

theorem intrinsicIntegralProjection_inner (L : Submodule ℤ (E → ℤ))
    (z : E → ℤ) (y : euclideanSpan L) :
    inner ℝ (intrinsicIntegralProjection L z).val y =
      inner ℝ (integralEmbedding z) y.val := by
  change inner ℝ ((euclideanSpan L).orthogonalProjectionOnto (integralEmbedding z)) y = _
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y _

end IntegralProjection

section ProjectionSurjectivity

theorem intrinsicIntegralProjection_coordinates (p : Module.Basis ι ℤ L)
    (z : E → ℤ) (i : ι) :
    intrinsicDualCoordinates p (intrinsicIntegralProjection L z) i =
      ∑ e : E, z e * (p i).val e := by
  apply Int.cast_injective (α := ℝ)
  rw [intrinsicDualCoordinates_cast, intrinsicDualBasis_repr,
    intrinsicIntegralProjection_inner]
  have h : (intrinsicRealBasis p i).val = integralEmbedding (p i).val := by
    simp only [intrinsicRealBasis, Module.Basis.ofZLatticeBasis_apply]
    rfl
  rw [h, integralEmbedding_inner]

theorem intrinsicIntegralProjection_surjective_of_identityBlock
    (p : Module.Basis ι ℤ L) (s : ι → E)
    (hs : ∀ i j, (p i).val (s j) = if i = j then 1 else 0) :
    Function.Surjective (intrinsicIntegralProjection L) := by
  classical
  intro x
  let z : E → ℤ := ∑ j, intrinsicDualCoordinates p x j • (Pi.single (s j) (1 : ℤ) : E → ℤ)
  refine ⟨z, intrinsicDualCoordinates_injective p ?_⟩
  funext i
  rw [intrinsicIntegralProjection_coordinates]
  have h (j : ι) : (∑ e : E, ((Pi.single (s j) (1 : ℤ) : E → ℤ)) e * (p i).val e)
      = (p i).val (s j) := by
    rw [Finset.sum_eq_single (s j)]
    · simp
    · intro e _ he
      simp [Pi.single_eq_of_ne he]
    · simp
  calc
    (∑ e : E, z e * (p i).val e) =
        ∑ e : E, ∑ j : ι, intrinsicDualCoordinates p x j
          * ((Pi.single (s j) (1 : ℤ) : E → ℤ)) e * (p i).val e := by
      simp [z, Finset.sum_mul]
    _ = ∑ j : ι, intrinsicDualCoordinates p x j * (p i).val (s j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [mul_assoc, ← Finset.mul_sum, h]
    _ = intrinsicDualCoordinates p x i := by
      simp [hs]

end ProjectionSurjectivity

section GraphicProjectionSurjectivity

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

theorem intrinsicCycleProjection_surjective (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Function.Surjective (intrinsicIntegralProjection G.intCycleLattice) := by
  apply intrinsicIntegralProjection_surjective_of_identityBlock
    (fundamentalCycleBasis G b T hT) (fun j => j.val)
  intro i j
  rw [fundamentalCycleBasis_apply, fundamentalCycleVector_cotree]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem intrinsicCutProjection_surjective (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Function.Surjective (intrinsicIntegralProjection G.intCutLattice) := by
  apply intrinsicIntegralProjection_surjective_of_identityBlock
    (fundamentalCutBasis G b T hT) (fun j => (treeIndexEquiv G b T hT j).val)
  intro i j
  rw [fundamentalCutBasis_apply, fundamentalCutVector_tree]
  by_cases h : i = j <;> simp [h, eq_comm]

end GraphicProjectionSurjectivity

section HistoricalProjection

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

theorem intrinsicCutProjection_eq_transfer (G : Network V E) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : ℝ))).det)
    (x : EuclideanSpace ℝ E) :
    (euclideanSpan G.intCutLattice).starProjection x =
      realEdgeCoordinates.symm (G.symmetricTransferMatrix (fun _ => 1) g
        *ᵥ realEdgeCoordinates x) := by
  let y : EuclideanSpace ℝ E := realEdgeCoordinates.symm
    (G.symmetricTransferMatrix (fun _ => 1) g *ᵥ realEdgeCoordinates x)
  have hy : y ∈ euclideanCutSpan G := by
    rw [euclideanCutSpan_eq_historical G]
    change realEdgeCoordinates y ∈ G.cutSpace ℝ
    rw [← G.symmetricTransferMatrix_unit_range_eq_cutSpace g h]
    exact ⟨realEdgeCoordinates x, by simp [y]⟩
  have hz : x - y ∈ euclideanCycleSpan G := by
    rw [euclideanCycleSpan_eq_historical G]
    change realEdgeCoordinates (x - y) ∈ G.cycleSpace ℝ
    rw [← G.currentTransferMatrix_complement_range_eq_cycleSpace _ g h]
    refine ⟨realEdgeCoordinates x, ?_⟩
    change (1 - G.currentTransferMatrix (fun _ => 1) g) *ᵥ realEdgeCoordinates x
      = realEdgeCoordinates (x - y)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
    simp [y, G.symmetricTransferMatrix_unit_eq_currentTransferMatrix]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy
  intro w hw
  rw [real_inner_comm]
  exact euclideanSpans_orthogonal G w (x - y) hw hz

end HistoricalProjection

section ComplementaryProjection

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem intrinsicCycleProjection_eq_complement (G : Network V E)
    (x : EuclideanSpace ℝ E) :
    (euclideanSpan G.intCycleLattice).starProjection x =
      x - (euclideanSpan G.intCutLattice).starProjection x := by
  have hle : euclideanCycleSpan G ≤ (euclideanCutSpan G)ᗮ := by
    intro y hy x hx
    exact euclideanSpans_orthogonal G x y hx hy
  have heq : euclideanCycleSpan G = (euclideanCutSpan G)ᗮ := by
    apply le_antisymm hle
    intro z hz
    have hs : z ∈ euclideanCycleSpan G ⊔ euclideanCutSpan G := by
      rw [(euclideanSpans_isCompl G).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hs
    have hbo : b ∈ (euclideanCutSpan G)ᗮ := by
      have h := Submodule.sub_mem _ hz (hle ha)
      have he : z - a = b := by rw [← hab]; abel
      rwa [he] at h
    have hbz : b = 0 := by
      have h := (Submodule.isCompl_orthogonal (euclideanCutSpan G)).disjoint
      exact Submodule.disjoint_def.mp h b hb hbo
    rw [← hab, hbz, add_zero]
    exact ha
  change (euclideanCycleSpan G).starProjection x =
    x - (euclideanCutSpan G).starProjection x
  rw [heq]
  exact Submodule.starProjection_orthogonal_val _

end ComplementaryProjection

section ConnectedProjections

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

private theorem intrinsic_exists_spanningTree (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) : ∃ T, T ∈ G.spanningTrees g := by
  obtain ⟨T, hT, _⟩ :=
    (G.isEdgeIndependent_iff_exists_spanningTree_containing g ∅ hg).mp G.isEdgeIndependent_empty
  exact ⟨T, hT⟩

omit [DecidableEq E] in
private theorem intrinsicUnitTransfer_det_isUnit (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) :
    IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : ℝ))).det := by
  apply isUnit_iff_ne_zero.mpr
  apply G.weightedReducedLaplacian_det_ne_zero
  · intro e
    norm_num
  · intro v
    exact ⟨g, Finset.mem_singleton_self g, hg v⟩

theorem intrinsicCycleProjection_surjective_connected (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) :
    Function.Surjective (intrinsicIntegralProjection G.intCycleLattice) := by
  obtain ⟨T, hT⟩ := intrinsic_exists_spanningTree G g hg
  exact intrinsicCycleProjection_surjective G g T hT

theorem intrinsicCutProjection_surjective_connected (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) :
    Function.Surjective (intrinsicIntegralProjection G.intCutLattice) := by
  obtain ⟨T, hT⟩ := intrinsic_exists_spanningTree G g hg
  exact intrinsicCutProjection_surjective G g T hT

theorem intrinsicCutProjection_eq_transfer_connected (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) (x : EuclideanSpace ℝ E) :
    (euclideanSpan G.intCutLattice).starProjection x =
      realEdgeCoordinates.symm (G.symmetricTransferMatrix (fun _ => 1) g
        *ᵥ realEdgeCoordinates x) :=
  intrinsicCutProjection_eq_transfer G g (intrinsicUnitTransfer_det_isUnit G g hg) x

end ConnectedProjections

section GraphicSaturation

variable {V : Type*} [Fintype V]

theorem intrinsicCycleSpan_integral_iff (G : Network V E) (z : E → ℤ) :
    integralEmbedding z ∈ euclideanSpan G.intCycleLattice ↔ z ∈ G.intCycleLattice := by
  change integralEmbedding z ∈ euclideanCycleSpan G ↔ _
  rw [euclideanCycleSpan_eq_historical G]
  change realEdgeCoordinates (integralEmbedding z) ∈ G.cycleSpace ℝ ↔ _
  rw [realEdgeCoordinates_integralEmbedding]
  exact (intCycleLattice_iff_realCycle G z).symm

theorem intrinsicCutSpan_integral_iff (G : Network V E) (z : E → ℤ) :
    integralEmbedding z ∈ euclideanSpan G.intCutLattice ↔ z ∈ G.intCutLattice := by
  change integralEmbedding z ∈ euclideanCutSpan G ↔ _
  rw [euclideanCutSpan_eq_historical G]
  change realEdgeCoordinates (integralEmbedding z) ∈ G.cutSpace ℝ ↔ _
  rw [realEdgeCoordinates_integralEmbedding]
  exact (intCutLattice_iff_realCut G z).symm

end GraphicSaturation

section DiscriminantProjection

def intrinsicDiscriminantProjection (L : Submodule ℤ (E → ℤ)) :
    (E → ℤ) →ₗ[ℤ] IntrinsicDiscriminant L :=
  (intrinsicLatticeInDual L).mkQ.comp (intrinsicIntegralProjection L)

theorem intrinsicDiscriminantProjection_surjective (L : Submodule ℤ (E → ℤ))
    (h : Function.Surjective (intrinsicIntegralProjection L)) :
    Function.Surjective (intrinsicDiscriminantProjection L) :=
  (Submodule.mkQ_surjective _).comp h

theorem intrinsicIntegralProjection_eq_self (L : Submodule ℤ (E → ℤ))
    (z : E → ℤ) (hz : z ∈ L) :
    (intrinsicIntegralProjection L z).val =
      (integralIntrinsicEquiv L ⟨z, hz⟩).val := by
  let w := integralIntrinsicEquiv L ⟨z, hz⟩
  change (euclideanSpan L).orthogonalProjectionOnto (integralEmbedding z) = w.val
  have hw : w.val.val = integralEmbedding z := rfl
  rw [← hw]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w.val

theorem intrinsicDiscriminantProjection_lattice_le_ker
    (L : Submodule ℤ (E → ℤ)) :
    L ≤ LinearMap.ker (intrinsicDiscriminantProjection L) := by
  intro z hz
  change intrinsicIntegralProjection L z ∈ LinearMap.ker (intrinsicLatticeInDual L).mkQ
  rw [Submodule.ker_mkQ]
  change (intrinsicIntegralProjection L z).val ∈ intrinsicLattice L
  rw [intrinsicIntegralProjection_eq_self L z hz]
  exact (integralIntrinsicEquiv L ⟨z, hz⟩).property

end DiscriminantProjection

section OrthogonalDiscriminantKernel

theorem intrinsicIntegralProjection_eq_zero_of_orthogonal
    (L : Submodule ℤ (E → ℤ)) (z : E → ℤ)
    (h : ∀ w ∈ euclideanSpan L, inner ℝ (integralEmbedding z) w = 0) :
    intrinsicIntegralProjection L z = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change (euclideanSpan L).starProjection (integralEmbedding z) = 0
  apply (Submodule.starProjection_apply_eq_zero_iff (euclideanSpan L)).mpr
  intro w hw
  rw [real_inner_comm]
  exact h w hw

variable {V : Type*} [Fintype V]

theorem intrinsicCycleProjection_zero_on_cut (G : Network V E)
    (z : E → ℤ) (hz : z ∈ G.intCutLattice) :
    intrinsicIntegralProjection G.intCycleLattice z = 0 := by
  apply intrinsicIntegralProjection_eq_zero_of_orthogonal
  intro w hw
  exact euclideanSpans_orthogonal G (integralEmbedding z) w
    ((intrinsicCutSpan_integral_iff G z).mpr hz) hw

theorem intrinsicCutProjection_zero_on_cycle (G : Network V E)
    (z : E → ℤ) (hz : z ∈ G.intCycleLattice) :
    intrinsicIntegralProjection G.intCutLattice z = 0 := by
  apply intrinsicIntegralProjection_eq_zero_of_orthogonal
  intro w hw
  rw [real_inner_comm]
  exact euclideanSpans_orthogonal G w (integralEmbedding z) hw
    ((intrinsicCycleSpan_integral_iff G z).mpr hz)

end OrthogonalDiscriminantKernel

section DiscriminantKernelInclusions

variable {V : Type*} [Fintype V]

theorem intrinsicCycleDiscriminant_sup_le_ker (G : Network V E) :
    G.intCycleLattice ⊔ G.intCutLattice ≤
      LinearMap.ker (intrinsicDiscriminantProjection G.intCycleLattice) := by
  apply sup_le
  · exact intrinsicDiscriminantProjection_lattice_le_ker G.intCycleLattice
  · intro z hz
    change (intrinsicLatticeInDual G.intCycleLattice).mkQ
      (intrinsicIntegralProjection G.intCycleLattice z) = 0
    rw [intrinsicCycleProjection_zero_on_cut G z hz, map_zero]

theorem intrinsicCutDiscriminant_sup_le_ker (G : Network V E) :
    G.intCycleLattice ⊔ G.intCutLattice ≤
      LinearMap.ker (intrinsicDiscriminantProjection G.intCutLattice) := by
  apply sup_le
  · intro z hz
    change (intrinsicLatticeInDual G.intCutLattice).mkQ
      (intrinsicIntegralProjection G.intCutLattice z) = 0
    rw [intrinsicCutProjection_zero_on_cycle G z hz, map_zero]
  · exact intrinsicDiscriminantProjection_lattice_le_ker G.intCutLattice

end DiscriminantKernelInclusions

section DiscriminantKernelEquality

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem intrinsicCycleDiscriminant_ker_eq (G : Network V E) :
    LinearMap.ker (intrinsicDiscriminantProjection G.intCycleLattice) =
      G.intCycleLattice ⊔ G.intCutLattice := by
  apply le_antisymm _ (intrinsicCycleDiscriminant_sup_le_ker G)
  intro z hz
  change intrinsicIntegralProjection G.intCycleLattice z ∈
    LinearMap.ker (intrinsicLatticeInDual G.intCycleLattice).mkQ at hz
  rw [Submodule.ker_mkQ] at hz
  change (intrinsicIntegralProjection G.intCycleLattice z).val.val ∈
    euclideanLattice G.intCycleLattice at hz
  obtain ⟨w, hw, he⟩ := (mem_euclideanLattice_iff G.intCycleLattice _).mp hz
  change integralEmbedding w
    = (euclideanSpan G.intCycleLattice).starProjection (integralEmbedding z) at he
  have hr : z - w ∈ G.intCutLattice := by
    apply (intrinsicCutSpan_integral_iff G (z - w)).mp
    rw [map_sub, he, intrinsicCycleProjection_eq_complement G, sub_sub_cancel]
    exact Submodule.starProjection_apply_mem _ _
  exact Submodule.mem_sup.mpr ⟨w, hw, z - w, hr, by abel⟩

end DiscriminantKernelEquality

section CutDiscriminantKernelEquality

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem intrinsicCutDiscriminant_ker_eq (G : Network V E) :
    LinearMap.ker (intrinsicDiscriminantProjection G.intCutLattice) =
      G.intCycleLattice ⊔ G.intCutLattice := by
  apply le_antisymm _ (intrinsicCutDiscriminant_sup_le_ker G)
  intro z hz
  change intrinsicIntegralProjection G.intCutLattice z ∈
    LinearMap.ker (intrinsicLatticeInDual G.intCutLattice).mkQ at hz
  rw [Submodule.ker_mkQ] at hz
  change (intrinsicIntegralProjection G.intCutLattice z).val.val ∈
    euclideanLattice G.intCutLattice at hz
  obtain ⟨w, hw, he⟩ := (mem_euclideanLattice_iff G.intCutLattice _).mp hz
  change integralEmbedding w
    = (euclideanSpan G.intCutLattice).starProjection (integralEmbedding z) at he
  have hr : z - w ∈ G.intCycleLattice := by
    apply (intrinsicCycleSpan_integral_iff G (z - w)).mp
    rw [map_sub, he, ← intrinsicCycleProjection_eq_complement G]
    exact Submodule.starProjection_apply_mem _ _
  exact Submodule.mem_sup.mpr ⟨z - w, hr, w, hw, by abel⟩

end CutDiscriminantKernelEquality

section CanonicalDiscriminantEquivalences

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

def intrinsicEdgeCycleDiscriminantEquiv (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) :
    ((E → ℤ) ⧸ (G.intCycleLattice ⊔ G.intCutLattice)) ≃ₗ[ℤ]
      IntrinsicDiscriminant G.intCycleLattice :=
  (Submodule.quotEquivOfEq _ _ (intrinsicCycleDiscriminant_ker_eq G).symm).trans
    ((intrinsicDiscriminantProjection G.intCycleLattice).quotKerEquivOfSurjective
      (intrinsicDiscriminantProjection_surjective _
        (intrinsicCycleProjection_surjective_connected G g hg)))

def intrinsicEdgeCutDiscriminantEquiv (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) :
    ((E → ℤ) ⧸ (G.intCycleLattice ⊔ G.intCutLattice)) ≃ₗ[ℤ]
      IntrinsicDiscriminant G.intCutLattice :=
  (Submodule.quotEquivOfEq _ _ (intrinsicCutDiscriminant_ker_eq G).symm).trans
    ((intrinsicDiscriminantProjection G.intCutLattice).quotKerEquivOfSurjective
      (intrinsicDiscriminantProjection_surjective _
        (intrinsicCutProjection_surjective_connected G g hg)))

def intrinsicCycleCutDiscriminantEquiv (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) :
    IntrinsicDiscriminant G.intCycleLattice ≃ₗ[ℤ]
      IntrinsicDiscriminant G.intCutLattice :=
  (intrinsicEdgeCycleDiscriminantEquiv G g hg).symm.trans
    (intrinsicEdgeCutDiscriminantEquiv G g hg)

end CanonicalDiscriminantEquivalences

section CanonicalDiscriminantClasses

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

theorem intrinsicEdgeCycleDiscriminantEquiv_class (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) (z : E → ℤ) :
    intrinsicEdgeCycleDiscriminantEquiv G g hg
      ((G.intCycleLattice ⊔ G.intCutLattice).mkQ z) =
        intrinsicDiscriminantProjection G.intCycleLattice z := by
  rfl

theorem intrinsicEdgeCutDiscriminantEquiv_class (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) (z : E → ℤ) :
    intrinsicEdgeCutDiscriminantEquiv G g hg
      ((G.intCycleLattice ⊔ G.intCutLattice).mkQ z) =
        intrinsicDiscriminantProjection G.intCutLattice z := by
  rfl

theorem intrinsicCycleCutDiscriminantEquiv_class (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) (z : E → ℤ) :
    intrinsicCycleCutDiscriminantEquiv G g hg
      (intrinsicDiscriminantProjection G.intCycleLattice z) =
        intrinsicDiscriminantProjection G.intCutLattice z := by
  rw [← intrinsicEdgeCycleDiscriminantEquiv_class G g hg z,
    ← intrinsicEdgeCutDiscriminantEquiv_class G g hg z]
  simp [intrinsicCycleCutDiscriminantEquiv]

theorem intrinsicCycleCutDiscriminantEquiv_ground_independent
    (G : Network V E) (g h : V)
    (hg : ∀ v, G.Reaches v g) (hh : ∀ v, G.Reaches v h) :
    intrinsicCycleCutDiscriminantEquiv G g hg =
      intrinsicCycleCutDiscriminantEquiv G h hh := by
  ext a
  obtain ⟨z, rfl⟩ := intrinsicDiscriminantProjection_surjective G.intCycleLattice
    (intrinsicCycleProjection_surjective_connected G g hg) a
  rw [intrinsicCycleCutDiscriminantEquiv_class, intrinsicCycleCutDiscriminantEquiv_class]

end CanonicalDiscriminantClasses

end Theorie.Reseaux
