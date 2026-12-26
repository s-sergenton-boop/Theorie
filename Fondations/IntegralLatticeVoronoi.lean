import Fondations.IntegralLatticeMetric
import Fondations.EuclideanIntegralLattices
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Analysis.Convex.Basic

/-! # Voronoi geometry of integral Euclidean lattices -/

noncomputable section

namespace Theorie

section Voronoi

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Voronoi cell of the origin in the intrinsic Euclidean space. -/
def voronoiCell (L : Submodule ℤ H) : Set H :=
  {x | ∀ v ∈ L, ‖x‖ ≤ ‖x - v‖}

/-- The closed half-space associated with a lattice vector. -/
def voronoiHalfspace (v : H) : Set H :=
  {x | 2 * inner ℝ x v ≤ ‖v‖ ^ 2}

theorem norm_le_norm_sub_iff (x v : H) :
    ‖x‖ ≤ ‖x - v‖ ↔ 2 * inner ℝ x v ≤ ‖v‖ ^ 2 := by
  have h := norm_sub_sq_real x v
  constructor
  · intro hx
    nlinarith [norm_nonneg x, norm_nonneg (x - v)]
  · intro hx
    by_contra! hn
    nlinarith [norm_nonneg x, norm_nonneg (x - v)]

theorem mem_voronoiCell_iff (L : Submodule ℤ H) (x : H) :
    x ∈ voronoiCell L ↔ ∀ v ∈ L, x ∈ voronoiHalfspace v := by
  change (∀ v ∈ L, ‖x‖ ≤ ‖x - v‖) ↔
    ∀ v ∈ L, 2 * inner ℝ x v ≤ ‖v‖ ^ 2
  constructor
  · intro h v hv
    exact (norm_le_norm_sub_iff x v).mp (h v hv)
  · intro h v hv
    exact (norm_le_norm_sub_iff x v).mpr (h v hv)

theorem voronoiCell_eq_iInter (L : Submodule ℤ H) :
    voronoiCell L = ⋂ v : L, voronoiHalfspace (v : H) := by
  ext x
  rw [mem_voronoiCell_iff, Set.mem_iInter]
  exact ⟨fun h v => h v v.property, fun h v hv => h ⟨v, hv⟩⟩

omit [InnerProductSpace ℝ H] in
theorem zero_mem_voronoiCell (L : Submodule ℤ H) :
    0 ∈ voronoiCell L := by
  intro v hv
  simpa only [norm_zero] using norm_nonneg ((0 : H) - v)

omit [InnerProductSpace ℝ H] in
theorem neg_mem_voronoiCell_iff (L : Submodule ℤ H) (x : H) :
    -x ∈ voronoiCell L ↔ x ∈ voronoiCell L := by
  constructor
  · intro hx v hv
    have h := hx (-v) (L.neg_mem hv)
    rw [show -x - -v = -(x - v) by abel, norm_neg, norm_neg] at h
    exact h
  · intro hx v hv
    have h := hx (-v) (L.neg_mem hv)
    rw [show -x - v = -(x - -v) by abel, norm_neg, norm_neg]
    exact h

theorem convex_voronoiHalfspace (v : H) :
    Convex ℝ (voronoiHalfspace v) := by
  let f : H →ₗ[ℝ] ℝ := (2 : ℝ) • innerₗ H v
  have hf : ∀ x : H, f x = 2 * inner ℝ x v := by
    intro x
    change 2 * inner ℝ v x = 2 * inner ℝ x v
    rw [real_inner_comm v x]
  simpa only [voronoiHalfspace, hf] using convex_halfSpace_le f.isLinear (‖v‖ ^ 2)

theorem convex_voronoiCell (L : Submodule ℤ H) :
    Convex ℝ (voronoiCell L) := by
  rw [voronoiCell_eq_iInter]
  exact convex_iInter fun v => convex_voronoiHalfspace (v : H)

end Voronoi


section VoronoiGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
theorem isClosed_voronoiCell (L : Submodule ℤ H) :
    IsClosed (voronoiCell L) := by
  have h : voronoiCell L = ⋂ v : L, {x : H | ‖x‖ ≤ ‖x - (v : H)‖} := by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun hx v => hx v v.property, fun hx v hv => hx ⟨v, hv⟩⟩
  rw [h]
  exact isClosed_iInter fun v => isClosed_le continuous_norm (continuous_id.sub continuous_const).norm

variable [FiniteDimensional ℝ H]

theorem lattice_finite_inter_bounded (L : Submodule ℤ H)
    [DiscreteTopology L] {s : Set H} (hs : Bornology.IsBounded s) :
    (s ∩ (L : Set H)).Finite := by
  change (s ∩ (L.toAddSubgroup : Set H)).Finite
  have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs inferInstance

theorem voronoiCell_exists_norm_bound (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ voronoiCell L, ‖x‖ ≤ R := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  let c := b.ofZLatticeBasis ℝ L
  have hc : Submodule.span ℤ (Set.range c) = L := b.ofZLatticeBasis_span ℝ
  refine ⟨∑ i, ‖c i‖, Finset.sum_nonneg (fun i _ => norm_nonneg (c i)), ?_⟩
  intro x hx
  have hm : (ZSpan.floor c x : H) ∈ L := by
    exact hc.le (ZSpan.floor c x).property
  exact (hx _ hm).trans (ZSpan.norm_fract_le c x)

theorem isBounded_voronoiCell (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    Bornology.IsBounded (voronoiCell L) := by
  obtain ⟨R, _, hR⟩ := voronoiCell_exists_norm_bound L
  exact isBounded_iff_forall_norm_le.mpr ⟨R, hR⟩

end VoronoiGeometry


section VoronoiFiniteConstraints

variable {H : Type*} [NormedAddCommGroup H]

theorem norm_lt_norm_sub_of_far {x v : H} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hv : 2 * R < ‖v‖) :
    ‖x‖ < ‖x - v‖ := by
  have h := norm_sub_le x (x - v)
  rw [show x - (x - v) = v by abel] at h
  linarith

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem finite_short_lattice_vectors (L : Submodule ℤ H)
    [DiscreteTopology L] (R : ℝ) :
    {v : H | v ∈ L ∧ ‖v‖ ≤ 2 * R}.Finite := by
  have h := lattice_finite_inter_bounded L
    (s := Metric.closedBall (0 : H) (2 * R)) Metric.isBounded_closedBall
  apply h.subset
  intro v hv
  refine ⟨?_, hv.1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hv.2

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
theorem mem_voronoiCell_iff_short_constraints (L : Submodule ℤ H)
    {x : H} {R : ℝ} (hx : ‖x‖ ≤ R) :
    x ∈ voronoiCell L ↔
      ∀ v ∈ L, ‖v‖ ≤ 2 * R → ‖x‖ ≤ ‖x - v‖ := by
  constructor
  · intro h v hv _
    exact h v hv
  · intro h v hv
    by_cases hs : ‖v‖ ≤ 2 * R
    · exact h v hv hs
    · exact le_of_lt (norm_lt_norm_sub_of_far hx (lt_of_not_ge hs))

end VoronoiFiniteConstraints


section VoronoiPolyhedrality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def shortConstraintCell (L : Submodule ℤ H) (S : ℝ) : Set H :=
  ⋂ v : {v : H // v ∈ L ∧ ‖v‖ ≤ 2 * S}, voronoiHalfspace (v : H)

theorem mem_shortConstraintCell_iff (L : Submodule ℤ H) (S : ℝ) (x : H) :
    x ∈ shortConstraintCell L S ↔
      ∀ v ∈ L, ‖v‖ ≤ 2 * S → ‖x‖ ≤ ‖x - v‖ := by
  unfold shortConstraintCell
  rw [Set.mem_iInter]
  constructor
  · intro h v hv hs
    exact (norm_le_norm_sub_iff x v).mpr (h ⟨v, hv, hs⟩)
  · intro h v
    exact (norm_le_norm_sub_iff x v).mp (h v v.property.1 v.property.2)

theorem convex_shortConstraintCell (L : Submodule ℤ H) (S : ℝ) :
    Convex ℝ (shortConstraintCell L S) := by
  unfold shortConstraintCell
  exact convex_iInter fun v => convex_voronoiHalfspace (v : H)

theorem voronoiCell_subset_shortConstraintCell (L : Submodule ℤ H) (S : ℝ) :
    voronoiCell L ⊆ shortConstraintCell L S := by
  intro x hx
  exact (mem_shortConstraintCell_iff L S x).mpr fun v hv _ => hx v hv

theorem shortConstraintCell_eq_of_bound (L : Submodule ℤ H)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ x ∈ voronoiCell L, ‖x‖ ≤ R) :
    shortConstraintCell L (R + 1) = voronoiCell L := by
  apply Set.Subset.antisymm _ (voronoiCell_subset_shortConstraintCell L (R + 1))
  intro x hx
  have hs : ‖x‖ ≤ R + 1 := by
    by_contra! hn
    have hp : 0 < ‖x‖ := by linarith
    let t : ℝ := (R + 1) / ‖x‖
    have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have hz : (0 : H) ∈ shortConstraintCell L (R + 1) :=
      voronoiCell_subset_shortConstraintCell L (R + 1) (zero_mem_voronoiCell L)
    have hy := convex_shortConstraintCell L (R + 1) hz hx (sub_nonneg.mpr ht1) ht (by ring : 1 - t + t = 1)
    simp only [smul_zero, zero_add] at hy
    have hyn : ‖t • x‖ = R + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      exact div_mul_cancel₀ (R + 1) hp.ne.symm
    have hym : t • x ∈ voronoiCell L :=
      (mem_voronoiCell_iff_short_constraints L hyn.le).mpr
        ((mem_shortConstraintCell_iff L (R + 1) (t • x)).mp hy)
    have hh := hb _ hym
    linarith
  exact (mem_voronoiCell_iff_short_constraints L hs).mpr
    ((mem_shortConstraintCell_iff L (R + 1) x).mp hx)

variable [FiniteDimensional ℝ H]

theorem voronoiCell_finite_halfspaces (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ A : Set H, A.Finite ∧ A ⊆ (L : Set H) ∧
      voronoiCell L = ⋂ v : A, voronoiHalfspace (v : H) := by
  obtain ⟨R, hR, hb⟩ := voronoiCell_exists_norm_bound L
  refine ⟨{v | v ∈ L ∧ ‖v‖ ≤ 2 * (R + 1)},
    finite_short_lattice_vectors L (R + 1), fun v hv => hv.1, ?_⟩
  exact (shortConstraintCell_eq_of_bound L hR hb).symm

end VoronoiPolyhedrality


section VoronoiZeroRank

variable {H : Type*} [NormedAddCommGroup H]

theorem voronoiCell_bot :
    voronoiCell (⊥ : Submodule ℤ H) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _ v hv
    have hv0 : v = 0 := by simpa using hv
    rw [hv0, sub_zero]

theorem voronoiCell_eq_singleton_of_subsingleton
    [Subsingleton H] (L : Submodule ℤ H) :
    voronoiCell L = {0} := by
  ext x
  have hx : x = 0 := Subsingleton.elim x 0
  subst x
  exact ⟨fun _ => Set.mem_singleton 0, fun _ => zero_mem_voronoiCell L⟩

theorem no_nonzero_vector_bot :
    ¬ ∃ v : H, v ∈ (⊥ : Submodule ℤ H) ∧ v ≠ 0 := by
  rintro ⟨v, hv, hn⟩
  apply hn
  simpa using hv

end VoronoiZeroRank


section VoronoiParity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem parity_norm_sq_identity (v w : H) :
    ‖v - (2 : ℝ) • w‖ ^ 2 - ‖v‖ ^ 2 =
      4 * (‖w‖ ^ 2 - inner ℝ v w) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem parity_norm_le_iff (v w : H) :
    ‖v‖ ≤ ‖v - (2 : ℝ) • w‖ ↔ inner ℝ v w ≤ ‖w‖ ^ 2 := by
  have h := parity_norm_sq_identity v w
  constructor
  · intro hn
    nlinarith [norm_nonneg v, norm_nonneg (v - (2 : ℝ) • w)]
  · intro hi
    by_contra! hn
    nlinarith [norm_nonneg v, norm_nonneg (v - (2 : ℝ) • w)]

theorem midpoint_mem_voronoiCell_iff (L : Submodule ℤ H) (v : H) :
    (1 / 2 : ℝ) • v ∈ voronoiCell L ↔
      ∀ w ∈ L, ‖v‖ ≤ ‖v - (2 : ℝ) • w‖ := by
  rw [mem_voronoiCell_iff]
  constructor
  · intro h w hw
    apply (parity_norm_le_iff v w).mpr
    have hi := h w hw
    change 2 * inner ℝ ((1 / 2 : ℝ) • v) w ≤ ‖w‖ ^ 2 at hi
    rw [real_inner_smul_left] at hi
    linarith
  · intro h w hw
    change 2 * inner ℝ ((1 / 2 : ℝ) • v) w ≤ ‖w‖ ^ 2
    rw [real_inner_smul_left]
    have hi := (parity_norm_le_iff v w).mp (h w hw)
    linarith

end VoronoiParity


section VoronoiStrictParity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def uniqueParityMinimum (L : Submodule ℤ H) (v : H) : Prop :=
  v ∈ L ∧ v ≠ 0 ∧
    ∀ w ∈ L, w ≠ 0 → w ≠ v → ‖v‖ < ‖v - (2 : ℝ) • w‖

def strictMidpointConstraints (L : Submodule ℤ H) (v : H) : Prop :=
  v ∈ L ∧ v ≠ 0 ∧
    ∀ w ∈ L, w ≠ 0 → w ≠ v →
      2 * inner ℝ ((1 / 2 : ℝ) • v) w < ‖w‖ ^ 2

theorem parity_norm_lt_iff (v w : H) :
    ‖v‖ < ‖v - (2 : ℝ) • w‖ ↔ inner ℝ v w < ‖w‖ ^ 2 := by
  have h := parity_norm_sq_identity v w
  constructor
  · intro hn
    by_contra! hi
    nlinarith [norm_nonneg v, norm_nonneg (v - (2 : ℝ) • w)]
  · intro hi
    by_contra! hn
    nlinarith [norm_nonneg v, norm_nonneg (v - (2 : ℝ) • w)]

theorem uniqueParityMinimum_iff_strictMidpointConstraints
    (L : Submodule ℤ H) (v : H) :
    uniqueParityMinimum L v ↔ strictMidpointConstraints L v := by
  constructor
  · rintro ⟨hv, hn, h⟩
    refine ⟨hv, hn, ?_⟩
    intro w hw hw0 hwv
    have hi := (parity_norm_lt_iff v w).mp (h w hw hw0 hwv)
    rw [real_inner_smul_left]
    linarith
  · rintro ⟨hv, hn, h⟩
    refine ⟨hv, hn, ?_⟩
    intro w hw hw0 hwv
    apply (parity_norm_lt_iff v w).mpr
    have hi := h w hw hw0 hwv
    rw [real_inner_smul_left] at hi
    linarith

theorem uniqueParityMinimum_midpoint_mem (L : Submodule ℤ H) (v : H)
    (h : uniqueParityMinimum L v) :
    (1 / 2 : ℝ) • v ∈ voronoiCell L := by
  apply (midpoint_mem_voronoiCell_iff L v).mpr
  intro w hw
  by_cases hw0 : w = 0
  · subst w
    simp
  by_cases hwv : w = v
  · subst w
    rw [show v - (2 : ℝ) • v = -v by module, norm_neg]
  · exact (h.2.2 w hw hw0 hwv).le

end VoronoiStrictParity


section VoronoiParityClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def parityClass (L : Submodule ℤ H) (v : H) : Set H :=
  {u | ∃ w ∈ L, u = v + (2 : ℝ) • w}

theorem mem_parityClass_iff_sub (L : Submodule ℤ H) (v u : H) :
    u ∈ parityClass L v ↔ ∃ w ∈ L, u = v - (2 : ℝ) • w := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨-w, L.neg_mem hw, by rw [smul_neg, sub_neg_eq_add]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨-w, L.neg_mem hw, by rw [smul_neg, sub_eq_add_neg]⟩

theorem self_mem_parityClass (L : Submodule ℤ H) (v : H) :
    v ∈ parityClass L v := by
  exact ⟨0, L.zero_mem, by simp⟩

theorem neg_mem_parityClass (L : Submodule ℤ H) (v : H) (hv : v ∈ L) :
    -v ∈ parityClass L v := by
  apply (mem_parityClass_iff_sub L v (-v)).mpr
  exact ⟨v, hv, by module⟩

theorem uniqueParityMinimum_iff_class_minima (L : Submodule ℤ H) (v : H) :
    uniqueParityMinimum L v ↔
      v ∈ L ∧ v ≠ 0 ∧
        ∀ u ∈ parityClass L v,
          ‖v‖ ≤ ‖u‖ ∧ (‖u‖ = ‖v‖ ↔ u = v ∨ u = -v) := by
  constructor
  · rintro ⟨hv, hn, h⟩
    refine ⟨hv, hn, ?_⟩
    intro u hu
    obtain ⟨w, hw, rfl⟩ := (mem_parityClass_iff_sub L v u).mp hu
    by_cases hw0 : w = 0
    · subst w
      simp
    by_cases hwv : w = v
    · subst w
      rw [show v - (2 : ℝ) • v = -v by module]
      simp
    have hs := h w hw hw0 hwv
    refine ⟨hs.le, ?_⟩
    constructor
    · intro he
      exact (hs.ne he.symm).elim
    · rintro (he | he)
      · rw [he]
      · rw [he, norm_neg]
  · rintro ⟨hv, hn, h⟩
    refine ⟨hv, hn, ?_⟩
    intro w hw hw0 hwv
    have hu := (mem_parityClass_iff_sub L v (v - (2 : ℝ) • w)).mpr ⟨w, hw, rfl⟩
    obtain ⟨hle, heq⟩ := h _ hu
    apply lt_of_le_of_ne hle
    intro he
    rcases heq.mp he.symm with he | he
    · apply hw0
      calc
        w = (1 / 2 : ℝ) • (v - (v - (2 : ℝ) • w)) := by module
        _ = 0 := by rw [he, sub_self, smul_zero]
    · apply hwv
      calc
        w = (1 / 2 : ℝ) • (v - (v - (2 : ℝ) • w)) := by module
        _ = (1 / 2 : ℝ) • (v - -v) := by rw [he]
        _ = v := by module

end VoronoiParityClass


section VoronoiFaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def voronoiBisector (v : H) : Set H :=
  {x | 2 * inner ℝ x v = ‖v‖ ^ 2}

def voronoiFace (L : Submodule ℤ H) (v : H) : Set H :=
  voronoiCell L ∩ voronoiBisector v

theorem midpoint_mem_voronoiBisector (v : H) :
    (1 / 2 : ℝ) • v ∈ voronoiBisector v := by
  change 2 * inner ℝ ((1 / 2 : ℝ) • v) v = ‖v‖ ^ 2
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

theorem convex_voronoiBisector (v : H) :
    Convex ℝ (voronoiBisector v) := by
  let f : H →ₗ[ℝ] ℝ := (2 : ℝ) • innerₗ H v
  have hf : ∀ x : H, f x = 2 * inner ℝ x v := by
    intro x
    change 2 * inner ℝ v x = 2 * inner ℝ x v
    rw [real_inner_comm v x]
  simpa only [voronoiBisector, hf] using convex_hyperplane f.isLinear (‖v‖ ^ 2)

theorem convex_voronoiFace (L : Submodule ℤ H) (v : H) :
    Convex ℝ (voronoiFace L v) :=
  (convex_voronoiCell L).inter (convex_voronoiBisector v)

theorem uniqueParityMinimum_midpoint_mem_face (L : Submodule ℤ H) (v : H)
    (h : uniqueParityMinimum L v) :
    (1 / 2 : ℝ) • v ∈ voronoiFace L v :=
  ⟨uniqueParityMinimum_midpoint_mem L v h, midpoint_mem_voronoiBisector v⟩

theorem uniqueParityMinimum_face_nonempty (L : Submodule ℤ H) (v : H)
    (h : uniqueParityMinimum L v) :
    (voronoiFace L v).Nonempty :=
  ⟨(1 / 2 : ℝ) • v, uniqueParityMinimum_midpoint_mem_face L v h⟩

theorem zero_not_mem_voronoiBisector {v : H} (hv : v ≠ 0) :
    (0 : H) ∉ voronoiBisector v := by
  intro h
  change 2 * inner ℝ (0 : H) v = ‖v‖ ^ 2 at h
  rw [inner_zero_left, mul_zero] at h
  have hp := norm_pos_iff.mpr hv
  nlinarith

theorem voronoiFace_ssubset_cell (L : Submodule ℤ H) {v : H} (hv : v ≠ 0) :
    voronoiFace L v ⊂ voronoiCell L := by
  apply lt_of_le_of_ne Set.inter_subset_left
  intro he
  have hz : (0 : H) ∈ voronoiFace L v := he.symm.le (zero_mem_voronoiCell L)
  exact zero_not_mem_voronoiBisector hv hz.2

end VoronoiFaces


section VoronoiRelativeNeighborhood

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
theorem isOpen_strict_metric_constraint (w : H) :
    IsOpen {x : H | ‖x‖ < ‖x - w‖} :=
  isOpen_lt continuous_norm (continuous_id.sub continuous_const).norm

theorem strictMidpoint_metric (L : Submodule ℤ H) (v : H)
    (h : uniqueParityMinimum L v) {w : H}
    (hw : w ∈ L) (hw0 : w ≠ 0) (hwv : w ≠ v) :
    ‖(1 / 2 : ℝ) • v‖ < ‖(1 / 2 : ℝ) • v - w‖ := by
  have hi := (uniqueParityMinimum_iff_strictMidpointConstraints L v).mp h
  by_contra! hn
  have hs := norm_sub_sq_real ((1 / 2 : ℝ) • v) w
  have hh := hi.2.2 w hw hw0 hwv
  nlinarith [norm_nonneg ((1 / 2 : ℝ) • v), norm_nonneg ((1 / 2 : ℝ) • v - w)]

variable [FiniteDimensional ℝ H]

theorem uniqueParityMinimum_relative_ball (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] (v : H)
    (h : uniqueParityMinimum L v) :
    ∃ ε : ℝ, 0 < ε ∧
      Metric.ball ((1 / 2 : ℝ) • v) ε ∩ voronoiBisector v ⊆ voronoiFace L v := by
  classical
  obtain ⟨A, hAf, hAL, hA⟩ := voronoiCell_finite_halfspaces L
  let B : Set H := {w | w ∈ A ∧ w ≠ 0 ∧ w ≠ v}
  have hBf : B.Finite := hAf.subset fun w hw => hw.1
  let U : Set H := ⋂ w ∈ B, {x : H | ‖x‖ < ‖x - w‖}
  have hU : IsOpen U := hBf.isOpen_biInter fun w _ => isOpen_strict_metric_constraint w
  have hm : (1 / 2 : ℝ) • v ∈ U := by
    dsimp only [U]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro w hw
    exact strictMidpoint_metric L v h (hAL hw.1) hw.2.1 hw.2.2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hm)
  refine ⟨ε, hε, ?_⟩
  intro x hx
  refine ⟨?_, hx.2⟩
  rw [hA, Set.mem_iInter]
  intro w
  change 2 * inner ℝ x (w : H) ≤ ‖(w : H)‖ ^ 2
  by_cases hw0 : (w : H) = 0
  · rw [hw0, inner_zero_right, norm_zero]; norm_num
  by_cases hwv : (w : H) = v
  · rw [hwv]
    exact le_of_eq hx.2
  have hwB : (w : H) ∈ B := ⟨w.property, hw0, hwv⟩
  have hxU := hball hx.1
  change x ∈ ⋂ w ∈ B, {x : H | ‖x‖ < ‖x - w‖} at hxU
  have hs := Set.mem_iInter.mp (Set.mem_iInter.mp hxU (w : H)) hwB
  exact (norm_le_norm_sub_iff x (w : H)).mp (le_of_lt hs)

end VoronoiRelativeNeighborhood


section VoronoiHyperplaneDirection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def bisectorDirection (v : H) : Submodule ℝ H :=
  LinearMap.ker (innerₗ H v)

theorem mem_bisectorDirection_iff (v z : H) :
    z ∈ bisectorDirection v ↔ inner ℝ v z = 0 := by
  rfl

theorem inner_linear_ne_zero {v : H} (hv : v ≠ 0) :
    innerₗ H v ≠ 0 := by
  intro h
  have he := congrArg (fun f : H →ₗ[ℝ] ℝ => f v) h
  change inner ℝ v v = 0 at he
  exact (inner_self_ne_zero.mpr hv) he

theorem mem_voronoiBisector_iff_sub_mem_direction (v x : H) :
    x ∈ voronoiBisector v ↔
      x - (1 / 2 : ℝ) • v ∈ bisectorDirection v := by
  change 2 * inner ℝ x v = ‖v‖ ^ 2 ↔
    inner ℝ v (x - (1 / 2 : ℝ) • v) = 0
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm x v]
  constructor <;> intro h <;> linarith

theorem midpoint_add_mem_voronoiBisector (v z : H)
    (hz : z ∈ bisectorDirection v) :
    (1 / 2 : ℝ) • v + z ∈ voronoiBisector v := by
  apply (mem_voronoiBisector_iff_sub_mem_direction v _).mpr
  rw [show (1 / 2 : ℝ) • v + z - (1 / 2 : ℝ) • v = z by abel]
  exact hz

theorem bisectorDirection_finrank_add_one [FiniteDimensional ℝ H]
    {v : H} (hv : v ≠ 0) :
    Module.finrank ℝ (bisectorDirection v) + 1 = Module.finrank ℝ H := by
  exact Module.Dual.finrank_ker_add_one_of_ne_zero (inner_linear_ne_zero hv)

end VoronoiHyperplaneDirection


section VoronoiFaceDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem face_direction_le_bisectorDirection (L : Submodule ℤ H) (v : H)
    (hm : (1 / 2 : ℝ) • v ∈ voronoiFace L v) :
    (affineSpan ℝ (voronoiFace L v)).direction ≤ bisectorDirection v := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hm]
  apply Submodule.span_le.mpr
  rintro z ⟨x, hx, rfl⟩
  exact (mem_voronoiBisector_iff_sub_mem_direction v x).mp hx.2

variable [FiniteDimensional ℝ H]

theorem uniqueParityMinimum_face_direction (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] (v : H)
    (h : uniqueParityMinimum L v) :
    (affineSpan ℝ (voronoiFace L v)).direction = bisectorDirection v := by
  have hm := uniqueParityMinimum_midpoint_mem_face L v h
  apply le_antisymm (face_direction_le_bisectorDirection L v hm)
  intro z hz
  obtain ⟨ε, hε, hb⟩ := uniqueParityMinimum_relative_ball L v h
  let t : ℝ := ε / (‖z‖ + 1)
  have hd : 0 < ‖z‖ + 1 := by linarith [norm_nonneg z]
  have ht : 0 < t := div_pos hε hd
  have htbound : t * ‖z‖ < ε := by
    have he : t * (‖z‖ + 1) = ε := div_mul_cancel₀ ε hd.ne.symm
    linarith
  have hy : (1 / 2 : ℝ) • v + t • z ∈ voronoiFace L v := by
    apply hb
    refine ⟨?_, midpoint_add_mem_voronoiBisector v _ ((bisectorDirection v).smul_mem t hz)⟩
    rw [Metric.mem_ball, dist_eq_norm]
    rw [show (1 / 2 : ℝ) • v + t • z - (1 / 2 : ℝ) • v = t • z by abel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htbound
  have ha := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ (voronoiFace L v) hy)
    (subset_affineSpan ℝ (voronoiFace L v) hm)
  change (1 / 2 : ℝ) • v + t • z - (1 / 2 : ℝ) • v ∈
    (affineSpan ℝ (voronoiFace L v)).direction at ha
  rw [show (1 / 2 : ℝ) • v + t • z - (1 / 2 : ℝ) • v = t • z by abel] at ha
  have hzdir := (affineSpan ℝ (voronoiFace L v)).direction.smul_mem t⁻¹ ha
  rwa [smul_smul, inv_mul_cancel₀ ht.ne.symm, one_smul] at hzdir

theorem uniqueParityMinimum_face_finrank_add_one (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] (v : H)
    (h : uniqueParityMinimum L v) :
    Module.finrank ℝ (affineSpan ℝ (voronoiFace L v)).direction + 1 =
      Module.finrank ℝ H := by
  rw [uniqueParityMinimum_face_direction L v h]
  exact bisectorDirection_finrank_add_one h.2.1

end VoronoiFaceDimension


section VoronoiFaceSymmetry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem mem_voronoiBisector_iff_norm_eq (v x : H) :
    x ∈ voronoiBisector v ↔ ‖x‖ = ‖x - v‖ := by
  change 2 * inner ℝ x v = ‖v‖ ^ 2 ↔ ‖x‖ = ‖x - v‖
  have hs := norm_sub_sq_real x v
  constructor
  · intro h
    apply le_antisymm
    · exact (norm_le_norm_sub_iff x v).mpr h.le
    · by_contra! hn
      nlinarith [norm_nonneg x, norm_nonneg (x - v)]
  · intro h
    rw [← h] at hs
    linarith

theorem voronoiFace_reflection (L : Submodule ℤ H) (v : H)
    (hv : v ∈ L) {x : H} (hx : x ∈ voronoiFace L v) :
    v - x ∈ voronoiFace L v := by
  have he := (mem_voronoiBisector_iff_norm_eq v x).mp hx.2
  have hn : ‖v - x‖ = ‖x‖ := by
    rw [show v - x = -(x - v) by abel, norm_neg]
    exact he.symm
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [hn, show v - x - w = -(x - (v - w)) by abel, norm_neg]
    exact hx.1 (v - w) (L.sub_mem hv hw)
  · apply (mem_voronoiBisector_iff_norm_eq v (v - x)).mpr
    rw [hn, show v - x - v = -x by abel, norm_neg]

theorem midpoint_mem_face_of_nonempty (L : Submodule ℤ H) (v : H)
    (hv : v ∈ L) (hne : (voronoiFace L v).Nonempty) :
    (1 / 2 : ℝ) • v ∈ voronoiFace L v := by
  obtain ⟨x, hx⟩ := hne
  have hy := voronoiFace_reflection L v hv hx
  have hm := convex_voronoiFace L v hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (v - x) = (1 / 2 : ℝ) • v by module] at hm
  exact hm

theorem parity_minimum_of_face_nonempty (L : Submodule ℤ H) (v : H)
    (hv : v ∈ L) (hne : (voronoiFace L v).Nonempty) :
    ∀ w ∈ L, ‖v‖ ≤ ‖v - (2 : ℝ) • w‖ :=
  (midpoint_mem_voronoiCell_iff L v).mp (midpoint_mem_face_of_nonempty L v hv hne).1

end VoronoiFaceSymmetry


section VoronoiActiveConstraints

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem face_subset_bisector_of_active (L : Submodule ℤ H)
    {v w : H} (hv : v ∈ L) (hw : w ∈ L)
    (he : inner ℝ v w = ‖w‖ ^ 2) :
    voronoiFace L v ⊆ voronoiBisector w := by
  intro x hx
  have hy := voronoiFace_reflection L v hv hx
  have h₁ := (mem_voronoiCell_iff L x).mp hx.1 w hw
  have h₂ := (mem_voronoiCell_iff L (v - x)).mp hy.1 w hw
  change 2 * inner ℝ x w ≤ ‖w‖ ^ 2 at h₁
  change 2 * inner ℝ (v - x) w ≤ ‖w‖ ^ 2 at h₂
  rw [inner_sub_left] at h₂
  change 2 * inner ℝ x w = ‖w‖ ^ 2
  linarith

theorem face_direction_le_of_active (L : Submodule ℤ H)
    {v w : H} (hv : v ∈ L) (hw : w ∈ L)
    (hm : (1 / 2 : ℝ) • v ∈ voronoiFace L v)
    (he : inner ℝ v w = ‖w‖ ^ 2) :
    (affineSpan ℝ (voronoiFace L v)).direction ≤ bisectorDirection w := by
  have hs := face_subset_bisector_of_active L hv hw he
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hm]
  apply Submodule.span_le.mpr
  rintro z ⟨x, hx, rfl⟩
  have h₁ := hs hx
  have h₂ := hs hm
  change 2 * inner ℝ x w = ‖w‖ ^ 2 at h₁
  change 2 * inner ℝ ((1 / 2 : ℝ) • v) w = ‖w‖ ^ 2 at h₂
  change inner ℝ w (x - (1 / 2 : ℝ) • v) = 0
  rw [inner_sub_right, real_inner_comm x w, real_inner_comm ((1 / 2 : ℝ) • v) w] at *
  linarith

end VoronoiActiveConstraints


section VoronoiGeometricRelevance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem active_eq_zero_or_self {v w : H}
    (he : inner ℝ v w = ‖w‖ ^ 2)
    (hk : bisectorDirection v ≤ bisectorDirection w) :
    w = 0 ∨ w = v := by
  by_cases hw : w = 0
  · exact Or.inl hw
  right
  let z : H := v - w
  have hv : v = w + z := by dsimp [z]; abel
  have ho : inner ℝ w z = 0 := by
    dsimp [z]
    rw [inner_sub_right, real_inner_comm v w, real_inner_self_eq_norm_sq, he, sub_self]
  have ho₂ : inner ℝ z w = 0 := by rw [real_inner_comm w z, ho]
  let d : H := ‖z‖ ^ 2 • w - ‖w‖ ^ 2 • z
  have hd : d ∈ bisectorDirection v := by
    rw [mem_bisectorDirection_iff, hv]
    dsimp only [d]
    rw [inner_add_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, ho, ho₂]
    ring
  have hdw := (mem_bisectorDirection_iff w d).mp (hk hd)
  dsimp only [d] at hdw
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ho, mul_zero, sub_zero] at hdw
  have hz : z = 0 := by
    rcases mul_eq_zero.mp hdw with h | h
    · exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    · exact (hw (norm_eq_zero.mp (by nlinarith [norm_nonneg z]))).elim
  exact (sub_eq_zero.mp hz).symm

variable [FiniteDimensional ℝ H]

def IsVoronoiRelevant (L : Submodule ℤ H) (v : H) : Prop :=
  v ∈ L ∧ v ≠ 0 ∧ (voronoiFace L v).Nonempty ∧
    Module.finrank ℝ (affineSpan ℝ (voronoiFace L v)).direction + 1 = Module.finrank ℝ H

theorem uniqueParityMinimum_of_isVoronoiRelevant (L : Submodule ℤ H)
    (v : H) (h : IsVoronoiRelevant L v) : uniqueParityMinimum L v := by
  obtain ⟨hv, hv0, hne, hdim⟩ := h
  have hm := midpoint_mem_face_of_nonempty L v hv hne
  have hle := face_direction_le_bisectorDirection L v hm
  have hdir : (affineSpan ℝ (voronoiFace L v)).direction = bisectorDirection v := by
    apply Submodule.eq_of_le_of_finrank_le hle
    have hk := bisectorDirection_finrank_add_one hv0
    omega
  refine ⟨hv, hv0, ?_⟩
  intro w hw hw0 hwv
  apply (parity_norm_lt_iff v w).mpr
  have hweak := (parity_norm_le_iff v w).mp (parity_minimum_of_face_nonempty L v hv hne w hw)
  apply lt_of_le_of_ne hweak
  intro he
  have hk := face_direction_le_of_active L hv hw hm he
  rw [hdir] at hk
  exact (active_eq_zero_or_self he hk).elim hw0 hwv

theorem isVoronoiRelevant_iff_uniqueParityMinimum (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] (v : H) :
    IsVoronoiRelevant L v ↔ uniqueParityMinimum L v := by
  refine ⟨uniqueParityMinimum_of_isVoronoiRelevant L v, ?_⟩
  intro h
  exact ⟨h.1, h.2.1, uniqueParityMinimum_face_nonempty L v h,
    uniqueParityMinimum_face_finrank_add_one L v h⟩

end VoronoiGeometricRelevance


section VoronoiParityCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [FiniteDimensional ℝ H]

theorem isVoronoiRelevant_iff_class_minima (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] (v : H) :
    IsVoronoiRelevant L v ↔
      v ∈ L ∧ v ≠ 0 ∧ ∀ u ∈ parityClass L v,
        ‖v‖ ≤ ‖u‖ ∧ (‖u‖ = ‖v‖ ↔ u = v ∨ u = -v) :=
  (isVoronoiRelevant_iff_uniqueParityMinimum L v).trans
    (uniqueParityMinimum_iff_class_minima L v)

end VoronoiParityCharacterization


section IntrinsicVoronoi

variable {E : Type*} [Fintype E]

def intrinsicVoronoiCell (L : Submodule ℤ (E → ℤ)) :
    Set (Theorie.euclideanSpan L) :=
  voronoiCell (Theorie.intrinsicLattice L)

theorem intrinsicVoronoiCell_convex (L : Submodule ℤ (E → ℤ)) :
    Convex ℝ (intrinsicVoronoiCell L) :=
  convex_voronoiCell (Theorie.intrinsicLattice L)

theorem intrinsicVoronoiCell_closed (L : Submodule ℤ (E → ℤ)) :
    IsClosed (intrinsicVoronoiCell L) :=
  isClosed_voronoiCell (Theorie.intrinsicLattice L)

theorem intrinsicVoronoiCell_neg_mem_iff (L : Submodule ℤ (E → ℤ))
    (x : Theorie.euclideanSpan L) :
    -x ∈ intrinsicVoronoiCell L ↔ x ∈ intrinsicVoronoiCell L :=
  neg_mem_voronoiCell_iff (Theorie.intrinsicLattice L) x

theorem intrinsicVoronoiCell_bounded (L : Submodule ℤ (E → ℤ)) :
    Bornology.IsBounded (intrinsicVoronoiCell L) :=
  isBounded_voronoiCell (Theorie.intrinsicLattice L)

theorem intrinsicVoronoiCell_finite_halfspaces (L : Submodule ℤ (E → ℤ)) :
    ∃ A : Set (Theorie.euclideanSpan L), A.Finite ∧
      A ⊆ (Theorie.intrinsicLattice L : Set (Theorie.euclideanSpan L)) ∧
      intrinsicVoronoiCell L = ⋂ v : A, voronoiHalfspace (v : Theorie.euclideanSpan L) :=
  voronoiCell_finite_halfspaces (Theorie.intrinsicLattice L)

theorem intrinsicVoronoiRelevant_iff_class_minima
    (L : Submodule ℤ (E → ℤ)) (v : Theorie.euclideanSpan L) :
    IsVoronoiRelevant (Theorie.intrinsicLattice L) v ↔
      v ∈ Theorie.intrinsicLattice L ∧ v ≠ 0 ∧
      ∀ u ∈ parityClass (Theorie.intrinsicLattice L) v,
        ‖v‖ ≤ ‖u‖ ∧ (‖u‖ = ‖v‖ ↔ u = v ∨ u = -v) :=
  isVoronoiRelevant_iff_class_minima (Theorie.intrinsicLattice L) v

end IntrinsicVoronoi

section IntrinsicVoronoiRank

variable {E : Type*} [Fintype E]

theorem intrinsicVoronoiCell_eq_iInter (L : Submodule ℤ (E → ℤ)) :
    intrinsicVoronoiCell L = ⋂ v : Theorie.intrinsicLattice L,
      voronoiHalfspace (v : Theorie.euclideanSpan L) :=
  voronoiCell_eq_iInter (Theorie.intrinsicLattice L)

theorem intrinsicVoronoiCell_rank_zero (L : Submodule ℤ (E → ℤ))
    (h : Module.finrank ℝ (Theorie.euclideanSpan L) = 0) :
    intrinsicVoronoiCell L = {0} := by
  let : Subsingleton (Theorie.euclideanSpan L) := Module.finrank_zero_iff.mp h
  exact voronoiCell_eq_singleton_of_subsingleton (Theorie.intrinsicLattice L)

theorem intrinsicVoronoi_no_relevant_rank_zero (L : Submodule ℤ (E → ℤ))
    (h : Module.finrank ℝ (Theorie.euclideanSpan L) = 0) :
    ¬ ∃ v : Theorie.euclideanSpan L, IsVoronoiRelevant (Theorie.intrinsicLattice L) v := by
  let : Subsingleton (Theorie.euclideanSpan L) := Module.finrank_zero_iff.mp h
  rintro ⟨v, hv⟩
  exact hv.2.1 (Subsingleton.elim v 0)


end IntrinsicVoronoiRank

section VoronoiFullDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [FiniteDimensional ℝ H]

theorem zero_mem_interior_voronoiCell (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (0 : H) ∈ interior (voronoiCell L) := by
  classical
  obtain ⟨A, hAf, _, hA⟩ := voronoiCell_finite_halfspaces L
  let B : Set H := {v | v ∈ A ∧ v ≠ 0}
  have hBf : B.Finite := hAf.subset (fun _ hv => hv.1)
  let : Finite B := hBf.to_subtype
  let U : Set H := ⋂ v : B, {x : H | ‖x‖ < ‖x - (v : H)‖}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro v
    exact isOpen_strict_metric_constraint (v : H)
  have h0 : (0 : H) ∈ U := by
    apply Set.mem_iInter.mpr
    intro v
    change ‖(0 : H)‖ < ‖0 - (v : H)‖
    simpa using norm_pos_iff.mpr v.property.2
  have hsub : U ⊆ voronoiCell L := by
    intro x hx
    rw [hA]
    apply Set.mem_iInter.mpr
    intro v
    change 2 * inner ℝ x (v : H) ≤ ‖(v : H)‖ ^ 2
    by_cases hv : (v : H) = 0
    · simp [hv]
    · let w : B := ⟨v.val, v.property, hv⟩
      have hs := Set.mem_iInter.mp hx w
      change ‖x‖ < ‖x - (v : H)‖ at hs
      exact (norm_le_norm_sub_iff x (v : H)).mp hs.le
  exact interior_maximal hsub hU h0

theorem voronoiCell_interior_nonempty (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (interior (voronoiCell L)).Nonempty :=
  ⟨0, zero_mem_interior_voronoiCell L⟩

theorem voronoiCell_affineSpan_eq_top (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    affineSpan ℝ (voronoiCell L) = ⊤ :=
  (convex_voronoiCell L).interior_nonempty_iff_affineSpan_eq_top.mp
    (voronoiCell_interior_nonempty L)

end VoronoiFullDimension


section VoronoiActiveConstraint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [FiniteDimensional ℝ H]

theorem exists_active_constraint_of_not_mem_interior
    (L : Submodule ℤ H) [DiscreteTopology L] [IsZLattice ℝ L]
    (x : H) (hx : x ∈ voronoiCell L)
    (hi : x ∉ interior (voronoiCell L)) :
    ∃ v : H, v ∈ L ∧ v ≠ 0 ∧ x ∈ voronoiBisector v := by
  classical
  by_contra hn
  obtain ⟨A, hAf, hAL, hA⟩ := voronoiCell_finite_halfspaces L
  let B : Set H := {v | v ∈ A ∧ v ≠ 0}
  have hBf : B.Finite := hAf.subset (fun _ hv => hv.1)
  let : Finite B := hBf.to_subtype
  let U : Set H := ⋂ v : B, {y : H | ‖y‖ < ‖y - (v : H)‖}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro v
    exact isOpen_strict_metric_constraint (v : H)
  have hxU : x ∈ U := by
    apply Set.mem_iInter.mpr
    intro v
    change ‖x‖ < ‖x - (v : H)‖
    have hvL : (v : H) ∈ L := hAL v.property.1
    have hle : ‖x‖ ≤ ‖x - (v : H)‖ := hx (v : H) hvL
    apply lt_of_le_of_ne hle
    intro he
    apply hn
    exact ⟨v.val, hvL, v.property.2,
      (mem_voronoiBisector_iff_norm_eq v.val x).mpr he⟩
  have hsub : U ⊆ voronoiCell L := by
    intro y hy
    rw [hA]
    apply Set.mem_iInter.mpr
    intro v
    change 2 * inner ℝ y (v : H) ≤ ‖(v : H)‖ ^ 2
    by_cases hv : (v : H) = 0
    · simp [hv]
    · let w : B := ⟨v.val, v.property, hv⟩
      have hs := Set.mem_iInter.mp hy w
      change ‖y‖ < ‖y - (v : H)‖ at hs
      exact (norm_le_norm_sub_iff y (v : H)).mp hs.le
  exact hi (interior_maximal hsub hU hxU)

end VoronoiActiveConstraint


section VoronoiExtremeFaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem voronoiFace_isExtreme (L : Submodule ℤ H)
    (v : H) (hv : v ∈ L) :
    IsExtreme ℝ (voronoiCell L) (voronoiFace L v) := by
  apply IsExposed.isExtreme
  rintro ⟨z, hz⟩
  refine ⟨innerSL ℝ v, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro y hy
    have hle := (norm_le_norm_sub_iff y v).mp (hy v hv)
    have he : 2 * inner ℝ x v = ‖v‖ ^ 2 := hx.2
    change inner ℝ v y ≤ inner ℝ v x
    rw [real_inner_comm y v, real_inner_comm x v]
    linarith
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    have hle := (norm_le_norm_sub_iff x v).mp (hx v hv)
    have he : 2 * inner ℝ z v = ‖v‖ ^ 2 := hz.2
    have hm := hmax z hz.1
    change inner ℝ v z ≤ inner ℝ v x at hm
    rw [real_inner_comm z v, real_inner_comm x v] at hm
    change 2 * inner ℝ x v = ‖v‖ ^ 2
    linarith

end VoronoiExtremeFaces


section RelativeInteriorExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_openSegment_of_mem_intrinsicInterior
    {S : Set H} {x y : H}
    (hx : x ∈ intrinsicInterior ℝ S) (hy : y ∈ affineSpan ℝ S) :
    ∃ z ∈ S, x ∈ openSegment ℝ y z := by
  obtain ⟨p, hp, rfl⟩ := mem_intrinsicInterior.mp hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let t : ℝ := ε / (2 * (‖(p : H) - y‖ + 1))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hd : (p : H) - y ∈ (affineSpan ℝ S).direction :=
    AffineSubspace.vsub_mem_direction p.property hy
  let z : H := t • ((p : H) - y) + (p : H)
  have hzA : z ∈ affineSpan ℝ S := by
    exact AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ S).direction.smul_mem t hd) p.property
  let q : affineSpan ℝ S := ⟨z, hzA⟩
  have hdist : dist q p = t * ‖(p : H) - y‖ := by
    change dist z (p : H) = _
    rw [dist_eq_norm]
    dsimp [z]
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hsmall : t * ‖(p : H) - y‖ < ε := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [norm_nonneg ((p : H) - y)]
  have hq : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, hdist]
    exact hsmall
  have hzS : z ∈ S := hball hq
  refine ⟨z, hzS, t / (1 + t), 1 / (1 + t), ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · field_simp; ring
  · have hden : 1 + t ≠ 0 := by positivity
    have ha : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp; ring
    have hb : (1 / (1 + t)) * t = t / (1 + t) := by ring
    change (t / (1 + t)) • y + (1 / (1 + t)) • (t • ((p : H) - y) + (p : H)) = (p : H)
    rw [smul_add, smul_smul, hb, smul_sub]
    calc
      _ = (t / (1 + t)) • (p : H) + (1 / (1 + t)) • (p : H) := by abel
      _ = (t / (1 + t) + 1 / (1 + t)) • (p : H) := (add_smul _ _ _).symm
      _ = (p : H) := by rw [ha, one_smul]

end RelativeInteriorExtension


section ExtremeFaceAffineCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem subset_of_intrinsicInterior_mem_extreme
    {A B S : Set H} (hB : IsExtreme ℝ A B)
    (hS : S ⊆ A) {x : H}
    (hx : x ∈ intrinsicInterior ℝ S) (hxB : x ∈ B) :
    S ⊆ B := by
  intro y hy
  obtain ⟨z, hz, hseg⟩ := exists_openSegment_of_mem_intrinsicInterior
    hx (subset_affineSpan ℝ S hy)
  exact hB.left_mem_of_mem_openSegment (hS hy) (hS hz) hxB hseg

theorem extreme_eq_inter_affineSpan_of_intrinsicInterior
    {A B : Set H} (hB : IsExtreme ℝ A B)
    (hne : (intrinsicInterior ℝ B).Nonempty) :
    B = A ∩ (affineSpan ℝ B : Set H) := by
  apply Set.Subset.antisymm
  · intro y hy
    exact ⟨hB.subset hy, subset_affineSpan ℝ B hy⟩
  · intro y hy
    obtain ⟨x, hx⟩ := hne
    have hxB : x ∈ B := intrinsicInterior_subset hx
    obtain ⟨z, hz, hseg⟩ := exists_openSegment_of_mem_intrinsicInterior hx hy.2
    exact hB.left_mem_of_mem_openSegment hy.1 (hB.subset hz) hxB hseg

theorem extreme_eq_inter_affineSpan
    [FiniteDimensional ℝ H] {A B : Set H}
    (hB : IsExtreme ℝ A B) (hc : Convex ℝ B) (hne : B.Nonempty) :
    B = A ∩ (affineSpan ℝ B : Set H) :=
  extreme_eq_inter_affineSpan_of_intrinsicInterior hB
    ((intrinsicInterior_nonempty hc).mpr hne)

end ExtremeFaceAffineCharacterization


section VoronoiFacetExhaustivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

def IsVoronoiFacet (L : Submodule ℤ H) (F : Set H) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ (voronoiCell L) F ∧ F.Nonempty ∧
    Module.finrank ℝ (affineSpan ℝ F).direction + 1 = Module.finrank ℝ H

omit [FiniteDimensional ℝ H] in
theorem isVoronoiFacet_of_relevant (L : Submodule ℤ H)
    (v : H) (hv : IsVoronoiRelevant L v) :
    IsVoronoiFacet L (voronoiFace L v) :=
  ⟨convex_voronoiFace L v, voronoiFace_isExtreme L v hv.1,
    hv.2.2.1, hv.2.2.2⟩

theorem voronoiFacet_ne_cell (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {F : Set H} (hF : IsVoronoiFacet L F) :
    F ≠ voronoiCell L := by
  intro he
  have hd := hF.2.2.2
  rw [he, voronoiCell_affineSpan_eq_top L] at hd
  rw [AffineSubspace.direction_top, finrank_top] at hd
  omega

theorem voronoiFacet_disjoint_interior (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {F : Set H} (hF : IsVoronoiFacet L F) {x : H} (hx : x ∈ F) :
    x ∉ interior (voronoiCell L) := by
  intro hi
  apply voronoiFacet_ne_cell L hF
  exact Set.Subset.antisymm hF.2.1.subset
    (subset_of_intrinsicInterior_mem_extreme hF.2.1
      (fun _ h => h) (interior_subset_intrinsicInterior hi) hx)

theorem voronoiFacet_subset_active_face (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {F : Set H} (hF : IsVoronoiFacet L F) :
    ∃ v : H, v ∈ L ∧ v ≠ 0 ∧ F ⊆ voronoiFace L v := by
  obtain ⟨x, hx⟩ := (intrinsicInterior_nonempty hF.1).mpr hF.2.2.1
  have hxF : x ∈ F := intrinsicInterior_subset hx
  have hxC := hF.2.1.subset hxF
  obtain ⟨v, hv, hv0, hxb⟩ := exists_active_constraint_of_not_mem_interior
    L x hxC (voronoiFacet_disjoint_interior L hF hxF)
  refine ⟨v, hv, hv0, ?_⟩
  exact subset_of_intrinsicInterior_mem_extreme
    (voronoiFace_isExtreme L v hv) hF.2.1.subset hx ⟨hxC, hxb⟩

end VoronoiFacetExhaustivity


section VoronoiFacetComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

theorem voronoiFacet_exists_relevant (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L]
    {F : Set H} (hF : IsVoronoiFacet L F) :
    ∃ v : H, IsVoronoiRelevant L v ∧ F = voronoiFace L v := by
  obtain ⟨v, hv, hv0, hsub⟩ := voronoiFacet_subset_active_face L hF
  have hne : (voronoiFace L v).Nonempty := hF.2.2.1.mono hsub
  have hm := midpoint_mem_face_of_nonempty L v hv hne
  have hle : affineSpan ℝ F ≤ affineSpan ℝ (voronoiFace L v) :=
    affineSpan_mono ℝ hsub
  have hdir := AffineSubspace.direction_le hle
  have hupper := face_direction_le_bisectorDirection L v hm
  have hdF := hF.2.2.2
  have hdB := bisectorDirection_finrank_add_one hv0
  have hdimle := Submodule.finrank_mono hdir
  have hdimupper := Submodule.finrank_mono hupper
  have hdim : Module.finrank ℝ (affineSpan ℝ (voronoiFace L v)).direction + 1 =
      Module.finrank ℝ H := by omega
  have hdeq : (affineSpan ℝ F).direction =
      (affineSpan ℝ (voronoiFace L v)).direction := by
    apply Submodule.eq_of_le_of_finrank_le hdir
    omega
  have hAne : (affineSpan ℝ F : Set H).Nonempty :=
    hF.2.2.1.mono (subset_affineSpan ℝ F)
  have hAeq : affineSpan ℝ F = affineSpan ℝ (voronoiFace L v) :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdeq hAne hle
  refine ⟨v, ⟨hv, hv0, hne, hdim⟩, ?_⟩
  calc
    F = voronoiCell L ∩ (affineSpan ℝ F : Set H) :=
      extreme_eq_inter_affineSpan hF.2.1 hF.1 hF.2.2.1
    _ = voronoiCell L ∩ (affineSpan ℝ (voronoiFace L v) : Set H) := by rw [hAeq]
    _ = voronoiFace L v :=
      (extreme_eq_inter_affineSpan (voronoiFace_isExtreme L v hv)
        (convex_voronoiFace L v) hne).symm

theorem isVoronoiFacet_iff_exists_relevant (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] (F : Set H) :
    IsVoronoiFacet L F ↔
      ∃ v : H, IsVoronoiRelevant L v ∧ F = voronoiFace L v := by
  constructor
  · exact voronoiFacet_exists_relevant L
  · rintro ⟨v, hv, rfl⟩
    exact isVoronoiFacet_of_relevant L v hv

end VoronoiFacetComplete


section IntegralVoronoiTransport

variable {E : Type*} [Fintype E]
open scoped BigOperators

def intrinsicVector (L : Submodule ℤ (E → ℤ)) (x : L) :
    Theorie.euclideanSpan L :=
  (Theorie.integralIntrinsicEquiv L x).val

omit [Fintype E] in
theorem intrinsicVector_mem (L : Submodule ℤ (E → ℤ)) (x : L) :
    intrinsicVector L x ∈ Theorie.intrinsicLattice L :=
  (Theorie.integralIntrinsicEquiv L x).property

omit [Fintype E] in
theorem intrinsicVector_injective (L : Submodule ℤ (E → ℤ)) :
    Function.Injective (intrinsicVector L) := by
  intro x y h
  apply (Theorie.integralIntrinsicEquiv L).injective
  exact Subtype.ext h

omit [Fintype E] in
theorem intrinsicVector_zero (L : Submodule ℤ (E → ℤ)) :
    intrinsicVector L 0 = 0 := by
  unfold intrinsicVector
  rw [map_zero]
  rfl

theorem intrinsicVector_inner (L : Submodule ℤ (E → ℤ)) (x y : L) :
    inner ℝ (intrinsicVector L x) (intrinsicVector L y) =
      ((∑ e, x.val e * y.val e : ℤ) : ℝ) := by
  change inner ℝ (Theorie.integralEmbedding x.val) (Theorie.integralEmbedding y.val) = _
  exact Theorie.integralEmbedding_inner x.val y.val

theorem intrinsicVector_gap (L : Submodule ℤ (E → ℤ)) (x y : L) :
    ‖intrinsicVector L y‖ ^ 2 - inner ℝ (intrinsicVector L x) (intrinsicVector L y) =
      ((∑ e, y.val e * (y.val e - x.val e) : ℤ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, intrinsicVector_inner, intrinsicVector_inner]
  have he : (∑ e, y.val e * (y.val e - x.val e) : ℤ) =
      (∑ e, y.val e * y.val e) - ∑ e, x.val e * y.val e := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [he, Int.cast_sub]

end IntegralVoronoiTransport


section IntegralRelevanceCriterion

variable {E : Type*} [Fintype E]
open scoped BigOperators

omit [Fintype E] in
theorem intrinsicVector_surjective_on_lattice (L : Submodule ℤ (E → ℤ))
    (w : Theorie.euclideanSpan L) (hw : w ∈ Theorie.intrinsicLattice L) :
    ∃ y : L, intrinsicVector L y = w := by
  obtain ⟨y, hy⟩ := (Theorie.integralIntrinsicEquiv L).surjective ⟨w, hw⟩
  exact ⟨y, congrArg Subtype.val hy⟩

omit [Fintype E] in
theorem intrinsicVector_eq_zero_iff (L : Submodule ℤ (E → ℤ)) (x : L) :
    intrinsicVector L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply intrinsicVector_injective L
    rw [h, intrinsicVector_zero]
  · rintro rfl
    exact intrinsicVector_zero L

theorem intrinsicVector_relevant_iff_integral_gap
    (L : Submodule ℤ (E → ℤ)) (x : L) :
    IsVoronoiRelevant (Theorie.intrinsicLattice L) (intrinsicVector L x) ↔
      x ≠ 0 ∧ ∀ y : L, y ≠ 0 → y ≠ x →
        0 < ∑ e, y.val e * (y.val e - x.val e) := by
  rw [isVoronoiRelevant_iff_uniqueParityMinimum]
  constructor
  · intro h
    refine ⟨fun hx => h.2.1 ((intrinsicVector_eq_zero_iff L x).mpr hx), ?_⟩
    intro y hy hyx
    have hy0 : intrinsicVector L y ≠ 0 :=
      fun he => hy ((intrinsicVector_eq_zero_iff L y).mp he)
    have hne : intrinsicVector L y ≠ intrinsicVector L x :=
      fun he => hyx (intrinsicVector_injective L he)
    have hp := h.2.2 (intrinsicVector L y) (intrinsicVector_mem L y) hy0 hne
    have hi := (parity_norm_lt_iff (intrinsicVector L x) (intrinsicVector L y)).mp hp
    have hg : 0 < ‖intrinsicVector L y‖ ^ 2 - inner ℝ (intrinsicVector L x) (intrinsicVector L y) := sub_pos.mpr hi
    rw [intrinsicVector_gap] at hg
    exact_mod_cast hg
  · rintro ⟨hx, hgap⟩
    refine ⟨intrinsicVector_mem L x, fun he => hx ((intrinsicVector_eq_zero_iff L x).mp he), ?_⟩
    intro w hw hw0 hwx
    obtain ⟨y, rfl⟩ := intrinsicVector_surjective_on_lattice L w hw
    have hy : y ≠ 0 := fun he => hw0 ((intrinsicVector_eq_zero_iff L y).mpr he)
    have hyx : y ≠ x := fun he => hwx (congrArg (intrinsicVector L) he)
    have hg : (0 : ℝ) < ((∑ e, y.val e * (y.val e - x.val e) : ℤ) : ℝ) := by
      exact_mod_cast hgap y hy hyx
    rw [← intrinsicVector_gap] at hg
    exact (parity_norm_lt_iff (intrinsicVector L x) (intrinsicVector L y)).mpr (sub_pos.mp hg)

end IntegralRelevanceCriterion


section IntegralRelevanceSupport

variable {E : Type*} [Fintype E]
open scoped BigOperators

theorem relevant_of_unit_minimal_support
    (L : Submodule ℤ (E → ℤ)) (x : L)
    (hx : x ≠ 0) (hu : Theorie.UnitCoefficients x.val)
    (hm : ∀ y : L, y ≠ 0 →
      (∀ e, y.val e ≠ 0 → x.val e ≠ 0) →
      ∀ e, x.val e ≠ 0 → y.val e ≠ 0) :
    IsVoronoiRelevant (Theorie.intrinsicLattice L) (intrinsicVector L x) := by
  apply (intrinsicVector_relevant_iff_integral_gap L x).mpr
  refine ⟨hx, ?_⟩
  intro y hy hyx
  have hn := unit_integral_gap_nonneg x.val y.val hu
  apply lt_of_le_of_ne hn
  intro he
  have hc := (unit_integral_gap_eq_zero_iff x.val y.val hu).mp he.symm
  have hs : ∀ e, y.val e ≠ 0 → x.val e ≠ 0 := by
    intro e hne
    rcases hc e with hz | heq
    · exact (hne hz).elim
    · exact fun hz => hne (heq.trans hz)
  have hf := hm y hy hs
  apply hyx
  apply Subtype.ext
  funext e
  rcases hc e with hz | heq
  · have hxz : x.val e = 0 := by
      by_contra hne
      exact hf e hne hz
    exact hz.trans hxz.symm
  · exact heq

theorem conformal_unit_eq_of_relevant
    (L : Submodule ℤ (E → ℤ)) (x y : L)
    (hx : IsVoronoiRelevant (Theorie.intrinsicLattice L) (intrinsicVector L x))
    (hy : y ≠ 0) (hu : Theorie.UnitCoefficients y.val)
    (hc : Theorie.Conformal y.val x.val) : y = x := by
  by_contra hne
  have hp := ((intrinsicVector_relevant_iff_integral_gap L x).mp hx).2 y hy hne
  have hn := conformal_unit_integral_gap_nonneg x.val y.val hu hc
  have he : (∑ e, y.val e * (y.val e - x.val e) : ℤ) =
      -(∑ e, y.val e * (x.val e - y.val e) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [he] at hp
  omega

end IntegralRelevanceSupport

end Theorie
