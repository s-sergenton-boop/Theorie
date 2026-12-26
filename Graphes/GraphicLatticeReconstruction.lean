import Graphes.GraphicLatticeDelaunay
import Fondations.IntegralLatticeParity
import Graphes.GraphicLatticeVoronoi
import Matroides.GraphicMatroidTransport

/-!
# Intrinsic reconstruction of graphic lattices

Primitive coordinate forms, parity characters, coordinate multiplicities and intrinsic reconstruction of circuit supports.
-/

noncomputable section

namespace Theorie.Reseaux

section PrimitiveCoordinates

variable {V E : Type*} [Fintype E]

/-- The intrinsic coordinate forms take integral values on the integral cycle lattice. -/
theorem cycleIntrinsicCoordinate_integral (G : Network V E) (e : E)
    (x : euclideanSpan G.intCycleLattice)
    (hx : x ∈ intrinsicLattice G.intCycleLattice) :
    ∃ n : ℤ, cycleIntrinsicCoordinate G e x = (n : ℝ) := by
  have hxL : (x : EuclideanSpace ℝ E) ∈ euclideanLattice G.intCycleLattice := hx
  obtain ⟨y, _, hy⟩ := (mem_euclideanLattice_iff G.intCycleLattice _).mp hxL
  refine ⟨y e, ?_⟩
  rw [cycleIntrinsicCoordinate_apply, ← hy]
  exact integralEmbedding_apply y e

end PrimitiveCoordinates

end Theorie.Reseaux

namespace Theorie.Reseaux

section NonzeroCoordinates

variable {V E : Type*} [Fintype E]

/-- A coordinate form is nonzero exactly when it is nonzero on some integral cycle. -/
theorem cycleIntrinsicCoordinate_ne_zero_iff_exists_lattice (G : Network V E)
    (e : E) :
    cycleIntrinsicCoordinate G e ≠ 0 ↔
      ∃ x : euclideanSpan G.intCycleLattice,
        x ∈ intrinsicLattice G.intCycleLattice ∧
          cycleIntrinsicCoordinate G e x ≠ 0 := by
  classical
  have hspan : Submodule.span ℝ
      (intrinsicLattice G.intCycleLattice : Set (euclideanSpan G.intCycleLattice)) = ⊤ :=
    IsZLattice.span_top
  constructor
  · intro he
    by_contra hn
    apply he
    apply (Submodule.linearMap_eq_zero_iff_of_span_eq_top
      (cycleIntrinsicCoordinate G e) hspan).mpr
    intro x
    by_contra hx
    exact hn ⟨x.val, x.property, hx⟩
  · rintro ⟨x, _, hx⟩ he
    apply hx
    rw [he]
    rfl

end NonzeroCoordinates

end Theorie.Reseaux

namespace Theorie.Reseaux

section CoordinateCircuits

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every nonzero intrinsic coordinate belongs to the support of a graphic circuit. -/
theorem cycleIntrinsicCoordinate_ne_zero_exists_circuit (G : Network V E)
    (e : E) (he : cycleIntrinsicCoordinate G e ≠ 0) :
    ∃ C : Finset E, IsCircuit G C ∧ e ∈ C := by
  classical
  obtain ⟨x, hx, hxe⟩ :=
    (cycleIntrinsicCoordinate_ne_zero_iff_exists_lattice G e).mp he
  have hxL : (x : EuclideanSpace ℝ E) ∈ euclideanLattice G.intCycleLattice := hx
  obtain ⟨y, hy, hyx⟩ := (mem_euclideanLattice_iff G.intCycleLattice _).mp hxL
  have hye : y e ≠ 0 := by
    intro hz
    apply hxe
    rw [cycleIntrinsicCoordinate_apply, ← hyx, integralEmbedding_apply, hz, Int.cast_zero]
  obtain ⟨ys, hsum, hys⟩ := D5_conformal_circuit_decomposition G y hy
  have hnonzero : ∃ u ∈ ys, u e ≠ 0 := by
    by_contra hn
    have hall : ∀ u ∈ ys, u e = 0 := by
      intro u hu
      by_contra hne
      exact hn ⟨u, hu, hne⟩
    have hz : ∀ zs : List (E → ℤ), (∀ u ∈ zs, u e = 0) → zs.sum e = 0 := by
      intro zs
      induction zs with
      | nil => simp
      | cons u us ih =>
        intro hs
        rw [List.sum_cons]
        change u e + us.sum e = 0
        rw [hs u (List.mem_cons_self), ih (fun v hv => hs v (List.mem_cons_of_mem u hv)), add_zero]
    exact hye (hsum ▸ hz ys hall)
  obtain ⟨u, hu, hue⟩ := hnonzero
  obtain ⟨C, hC, hsupp⟩ := (hys u hu).2.1.2.2
  exact ⟨C, hC, (hsupp e).mp hue⟩

end CoordinateCircuits

end Theorie.Reseaux

namespace Theorie.Reseaux

section PrimitiveCoordinateNormalization

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every nonzero intrinsic cycle coordinate is primitive on the integral lattice. -/
theorem cycleIntrinsicCoordinate_ne_zero_iff_exists_unit (G : Network V E)
    (e : E) :
    cycleIntrinsicCoordinate G e ≠ 0 ↔
      ∃ x : euclideanSpan G.intCycleLattice,
        x ∈ intrinsicLattice G.intCycleLattice ∧
          cycleIntrinsicCoordinate G e x = 1 := by
  constructor
  · intro he
    obtain ⟨C, hC, heC⟩ := cycleIntrinsicCoordinate_ne_zero_exists_circuit G e he
    obtain ⟨u, hu, hue, _⟩ := D3_exists_signed_circuit G hC heC
    let z : G.intCycleLattice := ⟨u, hu.1⟩
    let x := integralIntrinsicEquiv G.intCycleLattice z
    refine ⟨x.val, x.property, ?_⟩
    change (u e : ℝ) = 1
    rw [hue, Int.cast_one]
  · rintro ⟨x, _, hx⟩ he
    rw [he] at hx
    change (0 : ℝ) = 1 at hx
    exact zero_ne_one hx

end PrimitiveCoordinateNormalization

end Theorie.Reseaux

namespace Theorie.Reseaux

section CoordinateCircuitCharacterization

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The nonzero intrinsic cycle coordinates are exactly the edges contained in graphic circuits. -/
theorem cycleIntrinsicCoordinate_ne_zero_iff_exists_circuit (G : Network V E)
    (e : E) :
    cycleIntrinsicCoordinate G e ≠ 0 ↔
      ∃ C : Finset E, IsCircuit G C ∧ e ∈ C := by
  constructor
  · exact cycleIntrinsicCoordinate_ne_zero_exists_circuit G e
  · rintro ⟨C, hC, heC⟩
    apply (cycleIntrinsicCoordinate_ne_zero_iff_exists_unit G e).mpr
    obtain ⟨u, hu, hue, _⟩ := D3_exists_signed_circuit G hC heC
    let z : G.intCycleLattice := ⟨u, hu.1⟩
    let x := integralIntrinsicEquiv G.intCycleLattice z
    refine ⟨x.val, x.property, ?_⟩
    change (u e : ℝ) = 1
    rw [hue, Int.cast_one]

end CoordinateCircuitCharacterization

end Theorie.Reseaux

namespace Theorie.Reseaux

section ZeroCoordinates

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The zero intrinsic cycle coordinates are exactly the coloops of the graphic matroid. -/
theorem cycleIntrinsicCoordinate_eq_zero_iff_isColoop (G : Network V E)
    (e : E) :
    cycleIntrinsicCoordinate G e = 0 ↔ G.graphicMatroid.IsColoop e := by
  classical
  have heE : e ∈ G.graphicMatroid.E := by
    rw [G.graphicMatroid_ground]
    exact Set.mem_univ e
  constructor
  · intro hz
    by_contra hn
    obtain ⟨C, hC, heC⟩ := Matroid.exists_mem_isCircuit_of_not_isColoop heE hn
    let D : Finset E := C.toFinset
    have hDC : (D : Set E) = C := Set.coe_toFinset C
    have hD : IsCircuit G D := by
      apply (G.graphicMatroid_isCircuit_iff D).mp
      rw [hDC]
      exact hC
    have heD : e ∈ D := by
      change e ∈ (D : Set E)
      rw [hDC]
      exact heC
    exact (cycleIntrinsicCoordinate_ne_zero_iff_exists_circuit G e).mpr ⟨D, hD, heD⟩ hz
  · intro he
    by_contra hn
    obtain ⟨C, hC, heC⟩ := (cycleIntrinsicCoordinate_ne_zero_iff_exists_circuit G e).mp hn
    exact he.notMem_isCircuit ((G.graphicMatroid_isCircuit_iff C).mpr hC) heC

/-- The zero intrinsic cycle coordinates are exactly the bridges of the network. -/
theorem cycleIntrinsicCoordinate_eq_zero_iff_bridge (G : Network V E)
    (e : E) :
    cycleIntrinsicCoordinate G e = 0 ↔
      ¬ (G.restrictEdges (Finset.univ.erase e)).Reaches (G.tail e) (G.head e) :=
  (cycleIntrinsicCoordinate_eq_zero_iff_isColoop G e).trans
    (G.graphicMatroid_isColoop_iff e)

end ZeroCoordinates

end Theorie.Reseaux
namespace Theorie.Reseaux

section CoordinateKernelReconstruction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Nonzero intrinsic cycle coordinates have the same kernel exactly when they coincide up to
sign. -/
theorem cycleIntrinsicCoordinate_ker_eq_iff_eq_or_eq_neg (G : Network V E)
    (e f : E) (he : cycleIntrinsicCoordinate G e ≠ 0)
    (hf : cycleIntrinsicCoordinate G f ≠ 0) :
    LinearMap.ker (cycleIntrinsicCoordinate G e) =
      LinearMap.ker (cycleIntrinsicCoordinate G f) ↔
    cycleIntrinsicCoordinate G f = cycleIntrinsicCoordinate G e ∨
      cycleIntrinsicCoordinate G f = -cycleIntrinsicCoordinate G e := by
  constructor
  · intro hk
    exact primitiveIntegralForms_eq_or_eq_neg_of_ker_eq
      (intrinsicLattice G.intCycleLattice)
      (cycleIntrinsicCoordinate G e) (cycleIntrinsicCoordinate G f)
      (cycleIntrinsicCoordinate_integral G e)
      (cycleIntrinsicCoordinate_integral G f)
      ((cycleIntrinsicCoordinate_ne_zero_iff_exists_unit G e).mp he)
      ((cycleIntrinsicCoordinate_ne_zero_iff_exists_unit G f).mp hf) hk
  · rintro (h | h)
    · rw [h]
    · rw [h]
      ext x
      simp [LinearMap.mem_ker]

end CoordinateKernelReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section CoordinateKernels

variable {V E : Type*} [Fintype E]

/-- The generating hyperplanes through the origin are precisely the kernels of nonzero
coordinate forms. -/
theorem cycleGeneratingHyperplane_contains_zero_iff (G : Network V E)
    (A : Set (euclideanSpan G.intCycleLattice)) :
    A ∈ cycleIntrinsicGeneratingHyperplanes G ∧ (0 : euclideanSpan G.intCycleLattice) ∈ A ↔
      ∃ e : E, cycleIntrinsicCoordinate G e ≠ 0 ∧
        A = (LinearMap.ker (cycleIntrinsicCoordinate G e) : Set (euclideanSpan G.intCycleLattice)) := by
  constructor
  · rintro ⟨⟨e, he, k, rfl⟩, hzero⟩
    change cycleIntrinsicCoordinate G e 0 = (k : ℝ) at hzero
    rw [map_zero] at hzero
    have hk : k = 0 := by exact_mod_cast hzero.symm
    subst k
    refine ⟨e, he, ?_⟩
    ext x
    change (cycleIntrinsicCoordinate G e x = ((0 : ℤ) : ℝ)) ↔
      x ∈ LinearMap.ker (cycleIntrinsicCoordinate G e)
    simp [LinearMap.mem_ker]
  · rintro ⟨e, he, rfl⟩
    constructor
    · refine ⟨e, he, 0, ?_⟩
      ext x
      change x ∈ LinearMap.ker (cycleIntrinsicCoordinate G e) ↔
        cycleIntrinsicCoordinate G e x = ((0 : ℤ) : ℝ)
      simp [LinearMap.mem_ker]
    · exact Submodule.zero_mem _

end CoordinateKernels

end Theorie.Reseaux

namespace Theorie.Reseaux

section CoordinateKernelTransport

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- An intrinsic lattice isometry transports each nonzero coordinate kernel to a nonzero
coordinate kernel. -/
theorem cycleIntrinsicCoordinate_ker_transport_exists
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ] euclideanSpan G₂.intCycleLattice)
    (hm : ∀ x : euclideanSpan G.intCycleLattice,
      T x ∈ intrinsicLattice G₂.intCycleLattice ↔ x ∈ intrinsicLattice G.intCycleLattice)
    (e : E) (he : cycleIntrinsicCoordinate G e ≠ 0) :
    ∃ f : F, cycleIntrinsicCoordinate G₂ f ≠ 0 ∧
      Set.image T (LinearMap.ker (cycleIntrinsicCoordinate G e) : Set (euclideanSpan G.intCycleLattice)) =
        (LinearMap.ker (cycleIntrinsicCoordinate G₂ f) : Set (euclideanSpan G₂.intCycleLattice)) := by
  let A : Set (euclideanSpan G.intCycleLattice) := LinearMap.ker (cycleIntrinsicCoordinate G e)
  have hA := (cycleGeneratingHyperplane_contains_zero_iff G A).mpr ⟨e, he, rfl⟩
  have hB : Set.image T A ∈ cycleIntrinsicGeneratingHyperplanes G₂ := by
    rw [← cycleGeneratingHyperplanes_transport_image G G₂ T hm]
    exact ⟨A, hA.1, rfl⟩
  have hz : (0 : euclideanSpan G₂.intCycleLattice) ∈ Set.image T A :=
    ⟨0, hA.2, map_zero T⟩
  exact (cycleGeneratingHyperplane_contains_zero_iff G₂ (Set.image T A)).mp ⟨hB, hz⟩

end CoordinateKernelTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CoordinateFormTransport

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- An intrinsic lattice isometry transports nonzero primitive coordinate forms up to sign. -/
theorem cycleIntrinsicCoordinate_transport_exists_eq_or_eq_neg
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ] euclideanSpan G₂.intCycleLattice)
    (hm : ∀ x : euclideanSpan G.intCycleLattice,
      T x ∈ intrinsicLattice G₂.intCycleLattice ↔ x ∈ intrinsicLattice G.intCycleLattice)
    (e : E) (he : cycleIntrinsicCoordinate G e ≠ 0) :
    ∃ f : F, cycleIntrinsicCoordinate G₂ f ≠ 0 ∧
      ((cycleIntrinsicCoordinate G₂ f).comp T.toLinearEquiv.toLinearMap = cycleIntrinsicCoordinate G e ∨
        (cycleIntrinsicCoordinate G₂ f).comp T.toLinearEquiv.toLinearMap = -cycleIntrinsicCoordinate G e) := by
  obtain ⟨f, hf, hk⟩ := cycleIntrinsicCoordinate_ker_transport_exists G G₂ T hm e he
  let m := (cycleIntrinsicCoordinate G₂ f).comp T.toLinearEquiv.toLinearMap
  have hker : LinearMap.ker (cycleIntrinsicCoordinate G e) = LinearMap.ker m := by
    ext x
    constructor
    · intro hx
      have hy : T x ∈ (LinearMap.ker (cycleIntrinsicCoordinate G₂ f) : Set (euclideanSpan G₂.intCycleLattice)) := by
        rw [← hk]
        exact ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hy)
    · intro hx
      have hy : T x ∈ (LinearMap.ker (cycleIntrinsicCoordinate G₂ f) : Set (euclideanSpan G₂.intCycleLattice)) :=
        LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)
      rw [← hk] at hy
      obtain ⟨z, hz, hzx⟩ := hy
      have h : z = x := T.injective hzx
      change z ∈ LinearMap.ker (cycleIntrinsicCoordinate G e) at hz
      exact h ▸ hz
  have hint : ∀ x ∈ intrinsicLattice G.intCycleLattice, ∃ n : ℤ, m x = (n : ℝ) := by
    intro x hx
    exact cycleIntrinsicCoordinate_integral G₂ f (T x) ((hm x).mpr hx)
  have hprim : ∃ x ∈ intrinsicLattice G.intCycleLattice, m x = 1 := by
    obtain ⟨y, hy, hyf⟩ := (cycleIntrinsicCoordinate_ne_zero_iff_exists_unit G₂ f).mp hf
    refine ⟨T.symm y, (hm (T.symm y)).mp (by simpa only [T.apply_symm_apply] using hy), ?_⟩
    change cycleIntrinsicCoordinate G₂ f (T (T.symm y)) = 1
    rw [T.apply_symm_apply]
    exact hyf
  refine ⟨f, hf, ?_⟩
  exact primitiveIntegralForms_eq_or_eq_neg_of_ker_eq
    (intrinsicLattice G.intCycleLattice) (cycleIntrinsicCoordinate G e) m
    (cycleIntrinsicCoordinate_integral G e) hint
    ((cycleIntrinsicCoordinate_ne_zero_iff_exists_unit G e).mp he) hprim hker

end CoordinateFormTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CoordinateFormTransportReverse

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- Every nonzero target coordinate form comes from a nonzero source coordinate form up to sign. -/
theorem cycleIntrinsicCoordinate_transport_exists_eq_or_eq_neg_reverse
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ] euclideanSpan G₂.intCycleLattice)
    (hm : ∀ x : euclideanSpan G.intCycleLattice,
      T x ∈ intrinsicLattice G₂.intCycleLattice ↔ x ∈ intrinsicLattice G.intCycleLattice)
    (f : F) (hf : cycleIntrinsicCoordinate G₂ f ≠ 0) :
    ∃ e : E, cycleIntrinsicCoordinate G e ≠ 0 ∧
      ((cycleIntrinsicCoordinate G₂ f).comp T.toLinearEquiv.toLinearMap = cycleIntrinsicCoordinate G e ∨
        (cycleIntrinsicCoordinate G₂ f).comp T.toLinearEquiv.toLinearMap = -cycleIntrinsicCoordinate G e) := by
  have hmInv : ∀ y : euclideanSpan G₂.intCycleLattice,
      T.symm y ∈ intrinsicLattice G.intCycleLattice ↔ y ∈ intrinsicLattice G₂.intCycleLattice := by
    intro y
    simpa only [T.apply_symm_apply] using (hm (T.symm y)).symm
  obtain ⟨e, he, h⟩ := cycleIntrinsicCoordinate_transport_exists_eq_or_eq_neg G₂ G T.symm hmInv f hf
  refine ⟨e, he, ?_⟩
  rcases h with h | h
  · left
    ext x
    have hx := congrArg (fun l : euclideanSpan G₂.intCycleLattice →ₗ[ℝ] ℝ => l (T x)) h
    change cycleIntrinsicCoordinate G e (T.symm (T x)) = cycleIntrinsicCoordinate G₂ f (T x) at hx
    rw [T.symm_apply_apply] at hx
    exact hx.symm
  · right
    ext x
    have hx := congrArg (fun l : euclideanSpan G₂.intCycleLattice →ₗ[ℝ] ℝ => l (T x)) h
    change cycleIntrinsicCoordinate G e (T.symm (T x)) = -(cycleIntrinsicCoordinate G₂ f (T x)) at hx
    rw [T.symm_apply_apply] at hx
    change cycleIntrinsicCoordinate G₂ f (T x) = -(cycleIntrinsicCoordinate G e x)
    linarith

end CoordinateFormTransportReverse

end Theorie.Reseaux

namespace Theorie.Reseaux


end Theorie.Reseaux

namespace Theorie.Reseaux

open scoped BigOperators

section SimultaneousLowerFace

variable {V E : Type*} [Fintype E]

/-- Simultaneously active lower coordinate constraints define an exposed face. -/
theorem cycleCubeSection_simultaneousLowerFace_isExposed (G : Network V E)
    (a : E → ℤ) (I : Finset E) :
    IsExposed ℝ (cycleCubeSection G a)
      {x ∈ cycleCubeSection G a | ∀ e ∈ I, x e = (a e : ℝ)} := by
  rintro ⟨p, hp⟩
  let l : EuclideanSpace ℝ E →L[ℝ] ℝ :=
    -(∑ e ∈ I, PiLp.proj 2 (fun _ : E => ℝ) e)
  have hl (x : EuclideanSpace ℝ E) : l x = -(∑ e ∈ I, x e) := by
    simp [l]
  refine ⟨l, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro y hy
    rw [hl, hl]
    apply neg_le_neg
    apply Finset.sum_le_sum
    intro e he
    rw [hx.2 e he]
    exact (hy.2 e).1
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hh := hx.2 p hp.1
    rw [hl, hl] at hh
    have hpSum : (∑ e ∈ I, p e) = ∑ e ∈ I, (a e : ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      exact hp.2 e he
    rw [hpSum] at hh
    have hle : (∑ e ∈ I, (a e : ℝ)) ≤ ∑ e ∈ I, x e :=
      Finset.sum_le_sum (fun e _ => (hx.1.2 e).1)
    have hsum : (∑ e ∈ I, x e) = ∑ e ∈ I, (a e : ℝ) := by
      apply le_antisymm _ hle
      linarith
    have hz : (∑ e ∈ I, (x e - (a e : ℝ))) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    intro e he
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (hx.1.2 i).1)).mp hz e he)

end SimultaneousLowerFace

end Theorie.Reseaux

namespace Theorie.Reseaux

section ParityActiveRepresentatives

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Half an integral cycle admits an integral cube representative respecting its active lower
constraints. -/
theorem cycle_exists_integral_half_cube_active (G : Network V E)
    (x : G.intCycleLattice) :
    ∃ z : G.intCycleLattice, ∀ e : E,
      (⌊(x.val e : ℝ) / 2⌋ : ℝ) ≤ (z.val e : ℝ) ∧
      (z.val e : ℝ) ≤ (⌊(x.val e : ℝ) / 2⌋ : ℝ) + 1 ∧
      ((x.val e : ℝ) / 2 = (⌊(x.val e : ℝ) / 2⌋ : ℝ) →
        (z.val e : ℝ) = (x.val e : ℝ) / 2) := by
  classical
  let a : E → ℤ := fun e => ⌊(x.val e : ℝ) / 2⌋
  let I : Finset E := Finset.univ.filter (fun e => (x.val e : ℝ) / 2 = (a e : ℝ))
  let p : euclideanSpan G.intCycleLattice := (integralIntrinsicEquiv G.intCycleLattice x).val
  let q : EuclideanSpace ℝ E := (1 / 2 : ℝ) • (p : EuclideanSpace ℝ E)
  let F : Set (EuclideanSpace ℝ E) :=
    {v ∈ cycleCubeSection G a | ∀ e ∈ I, v e = (a e : ℝ)}
  have hq : q ∈ cycleCubeSection G a := by
    refine ⟨(euclideanCycleSpan G).smul_mem _ p.property, ?_⟩
    intro e
    change (a e : ℝ) ≤ (1 / 2 : ℝ) * (x.val e : ℝ) ∧
      (1 / 2 : ℝ) * (x.val e : ℝ) ≤ (a e : ℝ) + 1
    have hl := Int.floor_le ((x.val e : ℝ) / 2)
    have hu := Int.lt_floor_add_one ((x.val e : ℝ) / 2)
    change (a e : ℝ) ≤ (x.val e : ℝ) / 2 at hl
    change (x.val e : ℝ) / 2 < (a e : ℝ) + 1 at hu
    constructor <;> linarith
  have hqF : q ∈ F := by
    refine ⟨hq, ?_⟩
    intro e he
    have heq := (Finset.mem_filter.mp he).2
    change (1 / 2 : ℝ) * (x.val e : ℝ) = (a e : ℝ)
    linarith
  have hF : IsExposed ℝ (cycleCubeSection G a) F :=
    cycleCubeSection_simultaneousLowerFace_isExposed G a I
  obtain ⟨v, hvF, hvL⟩ := cycleCubeSection_exposed_exists_latticePoint G a F hF ⟨q, hqF⟩
  obtain ⟨z, hz, hzv⟩ := (mem_euclideanLattice_iff G.intCycleLattice v).mp hvL
  refine ⟨⟨z, hz⟩, ?_⟩
  intro e
  have hb := hvF.1.2 e
  rw [← hzv, integralEmbedding_apply] at hb
  refine ⟨hb.1, hb.2, ?_⟩
  intro he
  have heI : e ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
  have hv := hvF.2 e heI
  rw [← hzv, integralEmbedding_apply] at hv
  exact hv.trans he.symm

end ParityActiveRepresentatives

end Theorie.Reseaux

namespace Theorie.Reseaux

section UnitParityRepresentatives

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Every integral cycle has a representative modulo twice the cycle lattice with unit
coefficients. -/
theorem cycle_exists_unit_parity_representative (G : Network V E)
    (x : G.intCycleLattice) :
    ∃ z : G.intCycleLattice, UnitCoefficients (x - (2 : ℤ) • z).val := by
  obtain ⟨z, hz⟩ := cycle_exists_integral_half_cube_active G x
  refine ⟨z, ?_⟩
  intro e
  obtain ⟨hl, hu, ha⟩ := hz e
  have hf := Int.floor_le ((x.val e : ℝ) / 2)
  have hg := Int.lt_floor_add_one ((x.val e : ℝ) / 2)
  change x.val e - 2 * z.val e = -1 ∨
    x.val e - 2 * z.val e = 0 ∨ x.val e - 2 * z.val e = 1
  by_cases he : (x.val e : ℝ) / 2 = (⌊(x.val e : ℝ) / 2⌋ : ℝ)
  · have hze := ha he
    have hzero : (x.val e : ℝ) - 2 * (z.val e : ℝ) = 0 := by linarith
    have hi : x.val e - 2 * z.val e = 0 := by exact_mod_cast hzero
    exact Or.inr (Or.inl hi)
  · have hs : (⌊(x.val e : ℝ) / 2⌋ : ℝ) < (x.val e : ℝ) / 2 :=
      lt_of_le_of_ne hf (Ne.symm he)
    have hlo : (-2 : ℝ) < (x.val e : ℝ) - 2 * (z.val e : ℝ) := by linarith
    have hhi : (x.val e : ℝ) - 2 * (z.val e : ℝ) < 2 := by linarith
    have hilo : (-2 : ℤ) < x.val e - 2 * z.val e := by exact_mod_cast hlo
    have hihi : x.val e - 2 * z.val e < (2 : ℤ) := by exact_mod_cast hhi
    omega

end UnitParityRepresentatives

end Theorie.Reseaux
namespace Theorie.Reseaux

open scoped BigOperators

section CycleParitySumTransport

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    [Fintype W] [Fintype F] [DecidableEq F]

/-- Corresponding integral cycles under a lattice isometry have equal coordinate parity sums. -/
theorem cycleParity_sum_transport (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ] euclideanSpan G₂.intCycleLattice)
    (hm : ∀ z : euclideanSpan G.intCycleLattice,
      T z ∈ intrinsicLattice G₂.intCycleLattice ↔ z ∈ intrinsicLattice G.intCycleLattice)
    (x : G.intCycleLattice) (y : G₂.intCycleLattice)
    (hxy : T (integralIntrinsicEquiv G.intCycleLattice x).val =
      (integralIntrinsicEquiv G₂.intCycleLattice y).val) :
    (∑ e : E, x.val e % 2) = ∑ f : F, y.val f % 2 := by
  exact integralParity_sum_transport G.intCycleLattice G₂.intCycleLattice T hm x y
    (cycle_exists_unit_parity_representative G x)
    (cycle_exists_unit_parity_representative G₂ y) hxy

end CycleParitySumTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleParitySignedCircuit

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Equal coordinate parities on integral cycles imply equal coordinate vanishing on signed
circuits. -/
theorem cycleCoordinate_zero_iff_of_parity_eq_on_signedCircuit
    (G : Network V E) (e f : E)
    (hp : ∀ x : G.intCycleLattice, x.val e % 2 = x.val f % 2)
    (u : E → ℤ) (hu : IsSignedCircuit G u) :
    u e = 0 ↔ u f = 0 := by
  have h := hp ⟨u, hu.1⟩
  change u e % 2 = u f % 2 at h
  have he := parityCoordinate_sq_eq_of_unit (u e) (hu.2.1 e)
  have hf := parityCoordinate_sq_eq_of_unit (u f) (hu.2.1 f)
  have hs : (u e) ^ 2 = (u f) ^ 2 := he.trans (h.trans hf.symm)
  constructor
  · intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    nlinarith [sq_nonneg (u f - 1), sq_nonneg (u f + 1)]
  · intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    nlinarith [sq_nonneg (u e - 1), sq_nonneg (u e + 1)]

end CycleParitySignedCircuit

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleParityVanishing

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Equal coordinate parities imply equal coordinate vanishing on all integral cycles. -/
theorem cycleCoordinate_zero_iff_of_parity_eq (G : Network V E) (e f : E)
    (hp : ∀ x : G.intCycleLattice, x.val e % 2 = x.val f % 2)
    (x : G.intCycleLattice) : x.val e = 0 ↔ x.val f = 0 := by
  have himp (a b : E)
      (hab : ∀ z : G.intCycleLattice, z.val a % 2 = z.val b % 2)
      (ha : x.val a = 0) : x.val b = 0 := by
    obtain ⟨ys, hs, hy⟩ := D5_conformal_circuit_decomposition G x.val x.property
    have hb : ∀ u ∈ ys, u b = 0 := by
      intro u hu
      obtain ⟨_, hc, hconf⟩ := hy u hu
      have hua : u a = 0 := by
        obtain ⟨hpos, hneg⟩ := hconf a
        by_contra hn
        rcases lt_or_gt_of_ne hn with h | h
        · have hh := hneg h
          omega
        · have hh := hpos h
          omega
      exact (cycleCoordinate_zero_iff_of_parity_eq_on_signedCircuit G a b hab u hc).mp hua
    have hsum : ∀ zs : List (E → ℤ), (∀ u ∈ zs, u b = 0) → zs.sum b = 0 := by
      intro zs
      induction zs with
      | nil => simp
      | cons u us ih =>
        intro hz
        have hu : u b = 0 := hz u (by simp)
        have ht : ∀ v ∈ us, v b = 0 := by
          intro v hv
          exact hz v (by simp [hv])
        rw [List.sum_cons]
        change u b + us.sum b = 0
        rw [hu, ih ht, add_zero]
    rw [← hs]
    exact hsum ys hb
  exact ⟨himp e f hp, himp f e (fun z => (hp z).symm)⟩

end CycleParityVanishing

end Theorie.Reseaux
namespace Theorie.Reseaux

section CycleParityCoordinateIdentification

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Nonzero cycle coordinate forms with identical integral parities agree up to sign. -/
theorem cycleIntrinsicCoordinate_eq_or_eq_neg_of_parity_eq
    (G : Network V E) (e f : E)
    (he : cycleIntrinsicCoordinate G e ≠ 0)
    (hf : cycleIntrinsicCoordinate G f ≠ 0)
    (hp : ∀ x : G.intCycleLattice, x.val e % 2 = x.val f % 2) :
    cycleIntrinsicCoordinate G f = cycleIntrinsicCoordinate G e ∨
      cycleIntrinsicCoordinate G f = -cycleIntrinsicCoordinate G e := by
  obtain ⟨u, hu, hue⟩ :=
    (cycleIntrinsicCoordinate_ne_zero_iff_exists_unit G e).mp he
  have hk : ∀ x ∈ intrinsicLattice G.intCycleLattice,
      cycleIntrinsicCoordinate G e x = 0 →
        cycleIntrinsicCoordinate G f x = 0 := by
    intro x hx hxe
    let z := (integralIntrinsicEquiv G.intCycleLattice).symm ⟨x, hx⟩
    have hz : integralIntrinsicEquiv G.intCycleLattice z = ⟨x, hx⟩ :=
      (integralIntrinsicEquiv G.intCycleLattice).apply_symm_apply _
    have hcoord (a : E) : cycleIntrinsicCoordinate G a x = (z.val a : ℝ) := by
      rw [← show (integralIntrinsicEquiv G.intCycleLattice z).val = x from congrArg Subtype.val hz]
      rfl
    rw [hcoord e] at hxe
    have hze : z.val e = 0 := by exact_mod_cast hxe
    have hzf := (cycleCoordinate_zero_iff_of_parity_eq G e f hp z).mp hze
    rw [hcoord f, hzf, Int.cast_zero]
  have hm := integralForm_eq_smul_of_lattice_ker_le
    (intrinsicLattice G.intCycleLattice)
    (cycleIntrinsicCoordinate G e) (cycleIntrinsicCoordinate G f)
    (cycleIntrinsicCoordinate_integral G e) u hu hue hk
  have hc : cycleIntrinsicCoordinate G f u ≠ 0 := by
    intro h
    apply hf
    rw [hm, h, zero_smul]
  apply (cycleIntrinsicCoordinate_ker_eq_iff_eq_or_eq_neg G e f he hf).mp
  ext x
  simp only [LinearMap.mem_ker]
  rw [hm]
  change cycleIntrinsicCoordinate G e x = 0 ↔
    cycleIntrinsicCoordinate G f u * cycleIntrinsicCoordinate G e x = 0
  simp [hc]

end CycleParityCoordinateIdentification

end Theorie.Reseaux
namespace Theorie.Reseaux

section CycleParityCharacterTriviality

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A cycle coordinate parity character is trivial exactly when its real coordinate form
vanishes. -/
theorem cycleParityCharacter_eq_one_iff_coordinate_eq_zero
    (G : Network V E) (e : E) :
    integralCoordinateParityCharacter G.intCycleLattice e = 1 ↔
      cycleIntrinsicCoordinate G e = 0 := by
  rw [integralCoordinateParityCharacter_eq_one_iff]
  constructor
  · intro h
    by_contra he
    obtain ⟨u, hu, hue⟩ :=
      (cycleIntrinsicCoordinate_ne_zero_iff_exists_unit G e).mp he
    let z := (integralIntrinsicEquiv G.intCycleLattice).symm ⟨u, hu⟩
    have hz : integralIntrinsicEquiv G.intCycleLattice z = ⟨u, hu⟩ :=
      (integralIntrinsicEquiv G.intCycleLattice).apply_symm_apply _
    have hc : cycleIntrinsicCoordinate G e u = (z.val e : ℝ) := by
      rw [← show (integralIntrinsicEquiv G.intCycleLattice z).val = u from congrArg Subtype.val hz]
      rfl
    have hze : z.val e = 1 := by
      exact_mod_cast hc.symm.trans hue
    have hh := h z
    rw [hze] at hh
    norm_num at hh
  · intro he x
    have hx : cycleIntrinsicCoordinate G e (integralIntrinsicEquiv G.intCycleLattice x).val = 0 := by
      rw [he]
      rfl
    change (x.val e : ℝ) = 0 at hx
    have hz : x.val e = 0 := by exact_mod_cast hx
    simp [hz]

/-- Trivial cycle parity characters correspond precisely to graphic coloops. -/
theorem cycleParityCharacter_eq_one_iff_isColoop
    (G : Network V E) (e : E) :
    integralCoordinateParityCharacter G.intCycleLattice e = 1 ↔
      G.graphicMatroid.IsColoop e :=
  (cycleParityCharacter_eq_one_iff_coordinate_eq_zero G e).trans
    (cycleIntrinsicCoordinate_eq_zero_iff_isColoop G e)

end CycleParityCharacterTriviality

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleParityCharacterIdentification

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Cycle coordinate parity characters classify real coordinate forms up to sign, including zero
forms. -/
theorem cycleParityCharacter_eq_iff_coordinate_eq_or_eq_neg
    (G : Network V E) (e f : E) :
    integralCoordinateParityCharacter G.intCycleLattice e =
      integralCoordinateParityCharacter G.intCycleLattice f ↔
    cycleIntrinsicCoordinate G f = cycleIntrinsicCoordinate G e ∨
      cycleIntrinsicCoordinate G f = -cycleIntrinsicCoordinate G e := by
  constructor
  · intro h
    by_cases he : cycleIntrinsicCoordinate G e = 0
    · have hce := (cycleParityCharacter_eq_one_iff_coordinate_eq_zero G e).mpr he
      have hcf := h.symm.trans hce
      have hf := (cycleParityCharacter_eq_one_iff_coordinate_eq_zero G f).mp hcf
      exact Or.inl (hf.trans he.symm)
    · have hf : cycleIntrinsicCoordinate G f ≠ 0 := by
        intro hf
        apply he
        apply (cycleParityCharacter_eq_one_iff_coordinate_eq_zero G e).mp
        exact h.trans ((cycleParityCharacter_eq_one_iff_coordinate_eq_zero G f).mpr hf)
      exact cycleIntrinsicCoordinate_eq_or_eq_neg_of_parity_eq G e f he hf
        ((integralCoordinateParityCharacter_eq_iff G.intCycleLattice e f).mp h)
  · intro h
    apply (integralCoordinateParityCharacter_eq_iff G.intCycleLattice e f).mpr
    intro x
    rcases h with h | h
    · have hx := congrArg (fun l : euclideanSpan G.intCycleLattice →ₗ[ℝ] ℝ =>
        l (integralIntrinsicEquiv G.intCycleLattice x).val) h
      change (x.val f : ℝ) = (x.val e : ℝ) at hx
      have hz : x.val f = x.val e := by exact_mod_cast hx
      rw [hz]
    · have hx := congrArg (fun l : euclideanSpan G.intCycleLattice →ₗ[ℝ] ℝ =>
        l (integralIntrinsicEquiv G.intCycleLattice x).val) h
      change (x.val f : ℝ) = -(x.val e : ℝ) at hx
      have hz : x.val f = -x.val e := by exact_mod_cast hx
      omega

end CycleParityCharacterIdentification

end Theorie.Reseaux
namespace Theorie.Reseaux

section CycleParityCharacterSumTransport

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- The normalized sum of cycle coordinate parity characters is invariant under intrinsic
lattice isometries. -/
theorem cycleParityCharacter_normalized_sum_transport
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ]
      euclideanSpan G₂.intCycleLattice)
    (hm : ∀ z : euclideanSpan G.intCycleLattice,
      T z ∈ intrinsicLattice G₂.intCycleLattice ↔ z ∈ intrinsicLattice G.intCycleLattice)
    (x : G.intCycleLattice) (y : G₂.intCycleLattice)
    (hxy : T (integralIntrinsicEquiv G.intCycleLattice x).val =
      (integralIntrinsicEquiv G₂.intCycleLattice y).val) :
    (∑ e : E, (1 - integralCoordinateParityCharacter G.intCycleLattice e (Multiplicative.ofAdd x))) =
      ∑ f : F, (1 - integralCoordinateParityCharacter G₂.intCycleLattice f (Multiplicative.ofAdd y)) := by
  rw [integralParityCharacter_normalized_sum, integralParityCharacter_normalized_sum,
    cycleParity_sum_transport G G₂ T hm x y hxy]

end CycleParityCharacterSumTransport

end Theorie.Reseaux
namespace Theorie.Reseaux

section CycleParityMultiplicityTransport

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- Intrinsic cycle lattice isometries preserve the multiplicities of nontrivial coordinate
parity characters. -/
theorem cycleParityCharacter_multiplicity_transport
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ]
      euclideanSpan G₂.intCycleLattice)
    (hm : ∀ z : euclideanSpan G.intCycleLattice,
      T z ∈ intrinsicLattice G₂.intCycleLattice ↔ z ∈ intrinsicLattice G.intCycleLattice)
    (f : G.intCycleLattice ≃ₗ[ℤ] G₂.intCycleLattice)
    (hf : ∀ x : G.intCycleLattice,
      T (integralIntrinsicEquiv G.intCycleLattice x).val =
        (integralIntrinsicEquiv G₂.intCycleLattice (f x)).val)
    (η : Multiplicative G.intCycleLattice →* ℝ) (hη : η ≠ 1) :
    Nat.card {e : E // integralCoordinateParityCharacter G.intCycleLattice e = η} =
      Nat.card {j : F // transportedIntegralCoordinateParityCharacter f j = η} := by
  apply integralParityCharacter_multiplicity_transport f _ η hη
  intro x
  exact cycleParity_sum_transport G G₂ T hm x (f x) (hf x)

end CycleParityMultiplicityTransport

end Theorie.Reseaux
namespace Theorie.Reseaux

section CycleNonColoopEquivalence

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- Intrinsic cycle lattice isometries induce a parity-character-preserving equivalence of
non-coloop edges. -/
theorem cycleParityCharacter_exists_nonColoopEquiv
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ]
      euclideanSpan G₂.intCycleLattice)
    (hm : ∀ z : euclideanSpan G.intCycleLattice,
      T z ∈ intrinsicLattice G₂.intCycleLattice ↔ z ∈ intrinsicLattice G.intCycleLattice)
    (f : G.intCycleLattice ≃ₗ[ℤ] G₂.intCycleLattice)
    (hf : ∀ x : G.intCycleLattice,
      T (integralIntrinsicEquiv G.intCycleLattice x).val =
        (integralIntrinsicEquiv G₂.intCycleLattice (f x)).val) :
    ∃ p : {e : E // ¬ G.graphicMatroid.IsColoop e} ≃
        {j : F // ¬ G₂.graphicMatroid.IsColoop j},
      ∀ e, transportedIntegralCoordinateParityCharacter f (p e).val =
        integralCoordinateParityCharacter G.intCycleLattice e.val := by
  obtain ⟨q, hq⟩ := exists_nontrivialCharacterEquiv_of_multiplicity_eq
    (integralCoordinateParityCharacter G.intCycleLattice)
    (transportedIntegralCoordinateParityCharacter f)
    (cycleParityCharacter_multiplicity_transport G G₂ T hm f hf)
  let a : {e : E // ¬ G.graphicMatroid.IsColoop e} ≃
      {e : E // integralCoordinateParityCharacter G.intCycleLattice e ≠ 1} :=
    Equiv.subtypeEquivRight (fun e => not_congr
      (cycleParityCharacter_eq_one_iff_isColoop G e).symm)
  let b : {j : F // transportedIntegralCoordinateParityCharacter f j ≠ 1} ≃
      {j : F // ¬ G₂.graphicMatroid.IsColoop j} :=
    Equiv.subtypeEquivRight (fun j => not_congr
      ((transportedIntegralCoordinateParityCharacter_eq_one_iff f j).trans
        (cycleParityCharacter_eq_one_iff_isColoop G₂ j)))
  refine ⟨a.trans (q.trans b), ?_⟩
  intro e
  exact hq (a e)

end CycleNonColoopEquivalence

end Theorie.Reseaux
namespace Theorie.Reseaux

section CycleCoordinateCharacterCompatibility

variable {V E W F : Type*} [Fintype E] [Fintype F]

/-- Transported coordinate forms agreeing up to sign have equal transported parity characters. -/
theorem cycleParityCharacter_transport_eq_of_coordinate_eq_or_eq_neg
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ]
      euclideanSpan G₂.intCycleLattice)
    (f : G.intCycleLattice ≃ₗ[ℤ] G₂.intCycleLattice)
    (hf : ∀ x : G.intCycleLattice,
      T (integralIntrinsicEquiv G.intCycleLattice x).val =
        (integralIntrinsicEquiv G₂.intCycleLattice (f x)).val)
    (e : E) (j : F)
    (h : (cycleIntrinsicCoordinate G₂ j).comp T.toLinearEquiv.toLinearMap =
        cycleIntrinsicCoordinate G e ∨
      (cycleIntrinsicCoordinate G₂ j).comp T.toLinearEquiv.toLinearMap =
        -cycleIntrinsicCoordinate G e) :
    transportedIntegralCoordinateParityCharacter f j =
      integralCoordinateParityCharacter G.intCycleLattice e := by
  apply (transportedIntegralCoordinateParityCharacter_eq_iff f e j).mpr
  intro x
  rcases h with h | h
  · have hx := congrArg (fun l : euclideanSpan G.intCycleLattice →ₗ[ℝ] ℝ =>
        l (integralIntrinsicEquiv G.intCycleLattice x).val) h
    change cycleIntrinsicCoordinate G₂ j (T (integralIntrinsicEquiv G.intCycleLattice x).val) =
      (x.val e : ℝ) at hx
    rw [hf x] at hx
    change ((f x).val j : ℝ) = (x.val e : ℝ) at hx
    have hz : (f x).val j = x.val e := by exact_mod_cast hx
    rw [hz]
  · have hx := congrArg (fun l : euclideanSpan G.intCycleLattice →ₗ[ℝ] ℝ =>
        l (integralIntrinsicEquiv G.intCycleLattice x).val) h
    change cycleIntrinsicCoordinate G₂ j (T (integralIntrinsicEquiv G.intCycleLattice x).val) =
      -(x.val e : ℝ) at hx
    rw [hf x] at hx
    change ((f x).val j : ℝ) = -(x.val e : ℝ) at hx
    have hz : (f x).val j = -x.val e := by exact_mod_cast hx
    omega

end CycleCoordinateCharacterCompatibility

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleCoordinateCharacterReconstruction

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- Nonzero coordinate forms with matching transported parity characters agree up to sign. -/
theorem cycleIntrinsicCoordinate_transport_eq_or_eq_neg_of_character_eq
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ]
      euclideanSpan G₂.intCycleLattice)
    (hm : ∀ z : euclideanSpan G.intCycleLattice,
      T z ∈ intrinsicLattice G₂.intCycleLattice ↔ z ∈ intrinsicLattice G.intCycleLattice)
    (f : G.intCycleLattice ≃ₗ[ℤ] G₂.intCycleLattice)
    (hf : ∀ x : G.intCycleLattice,
      T (integralIntrinsicEquiv G.intCycleLattice x).val =
        (integralIntrinsicEquiv G₂.intCycleLattice (f x)).val)
    (e : E) (j : F)
    (he : cycleIntrinsicCoordinate G e ≠ 0)
    (hj : cycleIntrinsicCoordinate G₂ j ≠ 0)
    (h : transportedIntegralCoordinateParityCharacter f j =
      integralCoordinateParityCharacter G.intCycleLattice e) :
    (cycleIntrinsicCoordinate G₂ j).comp T.toLinearEquiv.toLinearMap =
        cycleIntrinsicCoordinate G e ∨
      (cycleIntrinsicCoordinate G₂ j).comp T.toLinearEquiv.toLinearMap =
        -cycleIntrinsicCoordinate G e := by
  obtain ⟨k, hk, hform⟩ :=
    cycleIntrinsicCoordinate_transport_exists_eq_or_eq_neg G G₂ T hm e he
  have hc := cycleParityCharacter_transport_eq_of_coordinate_eq_or_eq_neg
    G G₂ T f hf e k hform
  have hpj := (transportedIntegralCoordinateParityCharacter_eq_iff f e j).mp h
  have hpk := (transportedIntegralCoordinateParityCharacter_eq_iff f e k).mp hc
  have hp : ∀ y : G₂.intCycleLattice, y.val k % 2 = y.val j % 2 := by
    intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    exact (hpk x).trans (hpj x).symm
  have hkj := cycleIntrinsicCoordinate_eq_or_eq_neg_of_parity_eq G₂ k j hk hj hp
  rcases hkj with hkj | hkj
  · rw [hkj]
    exact hform
  · have hn : (-cycleIntrinsicCoordinate G₂ k).comp T.toLinearEquiv.toLinearMap =
        -((cycleIntrinsicCoordinate G₂ k).comp T.toLinearEquiv.toLinearMap) := by
      ext x
      rfl
    rw [hkj, hn]
    rcases hform with hform | hform
    · exact Or.inr (congrArg Neg.neg hform)
    · left
      rw [hform, neg_neg]

end CycleCoordinateCharacterReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleCoordinateReconstructionSynthesis

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- Intrinsic cycle lattice isometries reconstruct all nonzero coordinate forms up to sign,
including their multiplicities. -/
theorem cycleIntrinsicCoordinate_exists_nonColoopEquiv
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ]
      euclideanSpan G₂.intCycleLattice)
    (hm : ∀ z : euclideanSpan G.intCycleLattice,
      T z ∈ intrinsicLattice G₂.intCycleLattice ↔ z ∈ intrinsicLattice G.intCycleLattice)
    (f : G.intCycleLattice ≃ₗ[ℤ] G₂.intCycleLattice)
    (hf : ∀ x : G.intCycleLattice,
      T (integralIntrinsicEquiv G.intCycleLattice x).val =
        (integralIntrinsicEquiv G₂.intCycleLattice (f x)).val) :
    ∃ p : {e : E // ¬ G.graphicMatroid.IsColoop e} ≃
        {j : F // ¬ G₂.graphicMatroid.IsColoop j},
      ∀ e, (cycleIntrinsicCoordinate G₂ (p e).val).comp T.toLinearEquiv.toLinearMap =
          cycleIntrinsicCoordinate G e.val ∨
        (cycleIntrinsicCoordinate G₂ (p e).val).comp T.toLinearEquiv.toLinearMap =
          -cycleIntrinsicCoordinate G e.val := by
  obtain ⟨p, hp⟩ := cycleParityCharacter_exists_nonColoopEquiv G G₂ T hm f hf
  refine ⟨p, ?_⟩
  intro e
  apply cycleIntrinsicCoordinate_transport_eq_or_eq_neg_of_character_eq G G₂ T hm f hf
  · exact fun h => e.property ((cycleIntrinsicCoordinate_eq_zero_iff_isColoop G e.val).mp h)
  · exact fun h => (p e).property ((cycleIntrinsicCoordinate_eq_zero_iff_isColoop G₂ (p e).val).mp h)
  · exact hp e

end CycleCoordinateReconstructionSynthesis

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleSignedCircuitTransport

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- Transport of Voronoi relevance preserves and reflects signed circuits. -/
theorem cycleSignedCircuit_transport_iff
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ]
      euclideanSpan G₂.intCycleLattice)
    (f : G.intCycleLattice ≃ₗ[ℤ] G₂.intCycleLattice)
    (hf : ∀ x : G.intCycleLattice,
      T (integralIntrinsicEquiv G.intCycleLattice x).val =
        (integralIntrinsicEquiv G₂.intCycleLattice (f x)).val)
    (hr : ∀ v : euclideanSpan G.intCycleLattice,
      IsVoronoiRelevant (intrinsicLattice G₂.intCycleLattice) (T v) ↔
        IsVoronoiRelevant (intrinsicLattice G.intCycleLattice) v)
    (x : G.intCycleLattice) :
    IsSignedCircuit G₂ (f x).val ↔ IsSignedCircuit G x.val := by
  have h := hr (integralIntrinsicEquiv G.intCycleLattice x).val
  rw [hf x] at h
  change IsVoronoiRelevant (intrinsicLattice G₂.intCycleLattice)
      (intrinsicVector G₂.intCycleLattice (f x)) ↔
    IsVoronoiRelevant (intrinsicLattice G.intCycleLattice)
      (intrinsicVector G.intCycleLattice x) at h
  exact (cycle_relevant_iff_signedCircuit G₂ (f x)).symm.trans
    (h.trans (cycle_relevant_iff_signedCircuit G x))

end CycleSignedCircuitTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleCoordinateSupportTransport

variable {V E W F : Type*} [Fintype E] [Fintype F]

/-- Coordinate forms transported up to sign preserve the support of every integral cycle. -/
theorem cycleCoordinate_support_transport_iff
    (G : Network V E) (G₂ : Network W F)
    (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ]
      euclideanSpan G₂.intCycleLattice)
    (f : G.intCycleLattice ≃ₗ[ℤ] G₂.intCycleLattice)
    (hf : ∀ x : G.intCycleLattice,
      T (integralIntrinsicEquiv G.intCycleLattice x).val =
        (integralIntrinsicEquiv G₂.intCycleLattice (f x)).val)
    (e : E) (j : F)
    (h : (cycleIntrinsicCoordinate G₂ j).comp T.toLinearEquiv.toLinearMap =
        cycleIntrinsicCoordinate G e ∨
      (cycleIntrinsicCoordinate G₂ j).comp T.toLinearEquiv.toLinearMap =
        -cycleIntrinsicCoordinate G e)
    (x : G.intCycleLattice) :
    (f x).val j ≠ 0 ↔ x.val e ≠ 0 := by
  rcases h with h | h
  · have hx := congrArg (fun l : euclideanSpan G.intCycleLattice →ₗ[ℝ] ℝ =>
        l (integralIntrinsicEquiv G.intCycleLattice x).val) h
    change cycleIntrinsicCoordinate G₂ j (T (integralIntrinsicEquiv G.intCycleLattice x).val) =
      (x.val e : ℝ) at hx
    rw [hf x] at hx
    change ((f x).val j : ℝ) = (x.val e : ℝ) at hx
    have hz : (f x).val j = x.val e := by exact_mod_cast hx
    rw [hz]
  · have hx := congrArg (fun l : euclideanSpan G.intCycleLattice →ₗ[ℝ] ℝ =>
        l (integralIntrinsicEquiv G.intCycleLattice x).val) h
    change cycleIntrinsicCoordinate G₂ j (T (integralIntrinsicEquiv G.intCycleLattice x).val) =
      -(x.val e : ℝ) at hx
    rw [hf x] at hx
    change ((f x).val j : ℝ) = -(x.val e : ℝ) at hx
    have hz : (f x).val j = -x.val e := by exact_mod_cast hx
    rw [hz, neg_ne_zero]

end CycleCoordinateSupportTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleIntrinsicReconstruction

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

/-- An intrinsic integral cycle lattice isometry reconstructs the nonzero coordinate forms with
multiplicities and preserves signed circuits and supports. -/
theorem cycleIntrinsicLattice_reconstruction
    (G : Network V E) (G₂ : Network W F)
    (g : intrinsicLattice G.intCycleLattice ≃ₗ[ℤ] intrinsicLattice G₂.intCycleLattice)
    (hg : ∀ x y : intrinsicLattice G.intCycleLattice,
      inner ℝ (g x).val (g y).val = inner ℝ x.val y.val) :
    ∃ (T : euclideanSpan G.intCycleLattice ≃ₗᵢ[ℝ] euclideanSpan G₂.intCycleLattice)
      (f : G.intCycleLattice ≃ₗ[ℤ] G₂.intCycleLattice)
      (p : {e : E // ¬ G.graphicMatroid.IsColoop e} ≃ {j : F // ¬ G₂.graphicMatroid.IsColoop j}),
      (∀ x : intrinsicLattice G.intCycleLattice, T x.val = (g x).val) ∧
      (∀ x : G.intCycleLattice, integralIntrinsicEquiv G₂.intCycleLattice (f x) =
        g (integralIntrinsicEquiv G.intCycleLattice x)) ∧
      (∀ e, (cycleIntrinsicCoordinate G₂ (p e).val).comp T.toLinearEquiv.toLinearMap =
          cycleIntrinsicCoordinate G e.val ∨
        (cycleIntrinsicCoordinate G₂ (p e).val).comp T.toLinearEquiv.toLinearMap =
          -cycleIntrinsicCoordinate G e.val) ∧
      (∀ x : G.intCycleLattice, IsSignedCircuit G₂ (f x).val ↔ IsSignedCircuit G x.val) ∧
      (∀ (x : G.intCycleLattice) e, (f x).val (p e).val ≠ 0 ↔ x.val e.val ≠ 0) := by
  obtain ⟨T, hT, _, _, hm, _, _, hr, _⟩ :=
    latticeIsometry_voronoi_transport (intrinsicLattice G.intCycleLattice)
      (intrinsicLattice G₂.intCycleLattice) g hg
  let f := (integralIntrinsicEquiv G.intCycleLattice).trans
    (g.trans (integralIntrinsicEquiv G₂.intCycleLattice).symm)
  have hfg (x : G.intCycleLattice) :
      integralIntrinsicEquiv G₂.intCycleLattice (f x) =
        g (integralIntrinsicEquiv G.intCycleLattice x) := by
    simp [f]
  have hf (x : G.intCycleLattice) :
      T (integralIntrinsicEquiv G.intCycleLattice x).val =
        (integralIntrinsicEquiv G₂.intCycleLattice (f x)).val := by
    rw [hfg]
    exact hT _
  obtain ⟨p, hp⟩ := cycleIntrinsicCoordinate_exists_nonColoopEquiv G G₂ T hm f hf
  refine ⟨T, f, p, hT, hfg, hp, ?_, ?_⟩
  · exact cycleSignedCircuit_transport_iff G G₂ T f hf hr
  · intro x e
    exact cycleCoordinate_support_transport_iff G G₂ T f hf e.val (p e).val (hp e) x

end CycleIntrinsicReconstruction

end Theorie.Reseaux
