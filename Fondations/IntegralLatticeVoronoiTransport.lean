import Fondations.IntegralLatticeVoronoi
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Isometric transport of lattice Voronoi geometry -/

noncomputable section

namespace Theorie

section RealLatticeExtension

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (L : Submodule ℤ H) (M : Submodule ℤ K)
  [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

def realLatticeExtensionOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M) : H ≃ₗ[ℝ] K :=
  (b.ofZLatticeBasis ℝ L).equiv
    ((b.map f).ofZLatticeBasis ℝ M) (Equiv.refl ι)

theorem realLatticeExtensionOfBasis_apply_basis {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M) (i : ι) :
    realLatticeExtensionOfBasis L M b f (b i : H) = (f (b i) : K) := by
  unfold realLatticeExtensionOfBasis
  rw [← b.ofZLatticeBasis_apply ℝ L i, Module.Basis.equiv_apply]
  simp

theorem realLatticeExtensionOfBasis_apply_lattice {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M) (x : L) :
    realLatticeExtensionOfBasis L M b f (x : H) = (f x : K) := by
  let g : L →ₗ[ℤ] K :=
    ((realLatticeExtensionOfBasis L M b f).toLinearMap.restrictScalars ℤ).comp L.subtype
  let h : L →ₗ[ℤ] K := M.subtype.comp f.toLinearMap
  have he : g = h := by
    apply b.ext
    intro i
    exact realLatticeExtensionOfBasis_apply_basis L M b f i
  exact LinearMap.congr_fun he x

end RealLatticeExtension


section RealLatticeExtensionMetric

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (L : Submodule ℤ H) (M : Submodule ℤ K)
  [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

theorem realLatticeExtensionOfBasis_inner {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H))
    (x y : H) :
    inner ℝ (realLatticeExtensionOfBasis L M b f x)
      (realLatticeExtensionOfBasis L M b f y) = inner ℝ x y := by
  let B := b.ofZLatticeBasis ℝ L
  let T := realLatticeExtensionOfBasis L M b f
  have hB (i : ι) : B i = (b i : H) := b.ofZLatticeBasis_apply ℝ L i
  have hT (i : ι) : T (B i) = (f (b i) : K) := by
    rw [hB i]
    exact realLatticeExtensionOfBasis_apply_basis L M b f i
  have hfirst (i : ι) (z : H) : inner ℝ (T (B i)) (T z) = inner ℝ (B i) z := by
    let g : H →ₗ[ℝ] ℝ := (innerₗ K (T (B i))).comp T.toLinearMap
    let h : H →ₗ[ℝ] ℝ := innerₗ H (B i)
    have he : g = h := by
      apply B.ext
      intro j
      change inner ℝ (T (B i)) (T (B j)) = inner ℝ (B i) (B j)
      rw [hT i, hT j, hB i, hB j]
      exact hf (b i) (b j)
    exact LinearMap.congr_fun he z
  let g : H →ₗ[ℝ] ℝ := (innerₗ K (T y)).comp T.toLinearMap
  let h : H →ₗ[ℝ] ℝ := innerₗ H y
  have he : g = h := by
    apply B.ext
    intro i
    change inner ℝ (T y) (T (B i)) = inner ℝ y (B i)
    rw [← real_inner_comm (T y) (T (B i)), ← real_inner_comm y (B i)]
    exact hfirst i y
  have hh : inner ℝ (T y) (T x) = inner ℝ y x := LinearMap.congr_fun he x
  change inner ℝ (T x) (T y) = inner ℝ x y
  rw [← real_inner_comm (T x) (T y), ← real_inner_comm x y]
  exact hh

theorem realLatticeExtensionOfBasis_norm {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H))
    (x : H) :
    ‖realLatticeExtensionOfBasis L M b f x‖ = ‖x‖ := by
  exact ((realLatticeExtensionOfBasis L M b f).isometryOfInner
    (realLatticeExtensionOfBasis_inner L M b f hf)).norm_map x

end RealLatticeExtensionMetric


section RealLatticeExtensionTransport

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (L : Submodule ℤ H) (M : Submodule ℤ K)
  [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

theorem realLatticeExtensionOfBasis_mem_iff {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M) (x : H) :
    realLatticeExtensionOfBasis L M b f x ∈ M ↔ x ∈ L := by
  constructor
  · intro hx
    let y : M := ⟨realLatticeExtensionOfBasis L M b f x, hx⟩
    let z : L := f.symm y
    have he : realLatticeExtensionOfBasis L M b f (z : H) =
        realLatticeExtensionOfBasis L M b f x := by
      rw [realLatticeExtensionOfBasis_apply_lattice L M b f z]
      change (f (f.symm y) : K) = (y : K)
      rw [f.apply_symm_apply]
    have hz := (realLatticeExtensionOfBasis L M b f).injective he
    rw [← hz]
    exact z.property
  · intro hx
    let z : L := ⟨x, hx⟩
    change realLatticeExtensionOfBasis L M b f (z : H) ∈ M
    rw [realLatticeExtensionOfBasis_apply_lattice L M b f z]
    exact (f z).property

theorem realLatticeExtensionOfBasis_cell_mem_iff {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H))
    (x : H) :
    realLatticeExtensionOfBasis L M b f x ∈ voronoiCell M ↔ x ∈ voronoiCell L := by
  let T := realLatticeExtensionOfBasis L M b f
  have hn (z : H) : ‖T z‖ = ‖z‖ :=
    realLatticeExtensionOfBasis_norm L M b f hf z
  have hm (z : H) : T z ∈ M ↔ z ∈ L :=
    realLatticeExtensionOfBasis_mem_iff L M b f z
  change T x ∈ voronoiCell M ↔ x ∈ voronoiCell L
  constructor
  · intro hx v hv
    have he := hx (T v) ((hm v).mpr hv)
    rw [← map_sub, hn x, hn (x - v)] at he
    exact he
  · intro hx w hw
    obtain ⟨v, rfl⟩ := T.surjective w
    have he := hx v ((hm v).mp hw)
    rw [← map_sub, hn x, hn (x - v)]
    exact he

theorem realLatticeExtensionOfBasis_cell_image {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H)) :
    Set.image (realLatticeExtensionOfBasis L M b f) (voronoiCell L) = voronoiCell M := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact (realLatticeExtensionOfBasis_cell_mem_iff L M b f hf x).mpr hx
  · intro y hy
    obtain ⟨x, rfl⟩ := (realLatticeExtensionOfBasis L M b f).surjective y
    exact ⟨x, (realLatticeExtensionOfBasis_cell_mem_iff L M b f hf x).mp hy, rfl⟩

end RealLatticeExtensionTransport


section RealLatticeExtensionFaces

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (L : Submodule ℤ H) (M : Submodule ℤ K)
  [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

theorem realLatticeExtensionOfBasis_face_mem_iff {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H))
    (v x : H) :
    realLatticeExtensionOfBasis L M b f x ∈
      voronoiFace M (realLatticeExtensionOfBasis L M b f v) ↔
      x ∈ voronoiFace L v := by
  let T := realLatticeExtensionOfBasis L M b f
  change (T x ∈ voronoiCell M ∧ 2 * inner ℝ (T x) (T v) = ‖T v‖ ^ 2) ↔
    (x ∈ voronoiCell L ∧ 2 * inner ℝ x v = ‖v‖ ^ 2)
  rw [realLatticeExtensionOfBasis_cell_mem_iff L M b f hf x,
    realLatticeExtensionOfBasis_inner L M b f hf x v,
    realLatticeExtensionOfBasis_norm L M b f hf v]

theorem realLatticeExtensionOfBasis_face_image {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H))
    (v : H) :
    Set.image (realLatticeExtensionOfBasis L M b f) (voronoiFace L v) =
      voronoiFace M (realLatticeExtensionOfBasis L M b f v) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact (realLatticeExtensionOfBasis_face_mem_iff L M b f hf v x).mpr hx
  · intro y hy
    obtain ⟨x, rfl⟩ := (realLatticeExtensionOfBasis L M b f).surjective y
    exact ⟨x, (realLatticeExtensionOfBasis_face_mem_iff L M b f hf v x).mp hy, rfl⟩

theorem realLatticeExtensionOfBasis_relevant_iff {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H))
    (v : H) :
    IsVoronoiRelevant M (realLatticeExtensionOfBasis L M b f v) ↔
      IsVoronoiRelevant L v := by
  rw [isVoronoiRelevant_iff_uniqueParityMinimum, isVoronoiRelevant_iff_uniqueParityMinimum]
  let T := realLatticeExtensionOfBasis L M b f
  have hn (z : H) : ‖T z‖ = ‖z‖ :=
    realLatticeExtensionOfBasis_norm L M b f hf z
  have hm (z : H) : T z ∈ M ↔ z ∈ L :=
    realLatticeExtensionOfBasis_mem_iff L M b f z
  change uniqueParityMinimum M (T v) ↔ uniqueParityMinimum L v
  constructor
  · rintro ⟨hv, hv0, hp⟩
    refine ⟨(hm v).mp hv, ?_, ?_⟩
    · intro he
      apply hv0
      rw [he, map_zero]
    · intro w hw hw0 hwv
      have hTw0 : T w ≠ 0 := by
        intro he
        apply hw0
        apply T.injective
        simpa using he
      have hTwv : T w ≠ T v := fun he => hwv (T.injective he)
      have he := hp (T w) ((hm w).mpr hw) hTw0 hTwv
      rw [← map_smul, ← map_sub, hn v, hn (v - (2 : ℝ) • w)] at he
      exact he
  · rintro ⟨hv, hv0, hp⟩
    refine ⟨(hm v).mpr hv, ?_, ?_⟩
    · intro he
      apply hv0
      apply T.injective
      simpa using he
    · intro w hw hw0 hwv
      obtain ⟨z, rfl⟩ := T.surjective w
      have hz0 : z ≠ 0 := by
        intro he
        apply hw0
        rw [he, map_zero]
      have hzv : z ≠ v := by
        intro he
        exact hwv (congrArg T he)
      have he := hp z ((hm z).mp hw) hz0 hzv
      rw [← map_smul, ← map_sub, hn v, hn (v - (2 : ℝ) • z)]
      exact he

end RealLatticeExtensionFaces


section RealLatticeExtensionFacets

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (L : Submodule ℤ H) (M : Submodule ℤ K)
  [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

theorem realLatticeExtensionOfBasis_facet_iff {ι : Type*}
    (b : Module.Basis ι ℤ L) (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H))
    (F : Set H) :
    IsVoronoiFacet M (Set.image (realLatticeExtensionOfBasis L M b f) F) ↔
      IsVoronoiFacet L F := by
  let T := realLatticeExtensionOfBasis L M b f
  constructor
  · intro hF
    obtain ⟨w, hw, he⟩ := voronoiFacet_exists_relevant M hF
    obtain ⟨v, rfl⟩ := T.surjective w
    have hv : IsVoronoiRelevant L v :=
      (realLatticeExtensionOfBasis_relevant_iff L M b f hf v).mp hw
    have hface := realLatticeExtensionOfBasis_face_image L M b f hf v
    have himage : Set.image T F = Set.image T (voronoiFace L v) :=
      he.trans hface.symm
    have hEq : F = voronoiFace L v := by
      ext x
      constructor
      · intro hx
        have hxT : T x ∈ Set.image T F := ⟨x, hx, rfl⟩
        rw [himage] at hxT
        obtain ⟨y, hy, hyx⟩ := hxT
        have heq := T.injective hyx
        simpa [← heq] using hy
      · intro hx
        have hxT : T x ∈ Set.image T (voronoiFace L v) := ⟨x, hx, rfl⟩
        rw [← himage] at hxT
        obtain ⟨y, hy, hyx⟩ := hxT
        have heq := T.injective hyx
        simpa [← heq] using hy
    rw [hEq]
    exact isVoronoiFacet_of_relevant L v hv
  · intro hF
    obtain ⟨v, hv, rfl⟩ := voronoiFacet_exists_relevant L hF
    rw [realLatticeExtensionOfBasis_face_image L M b f hf v]
    exact isVoronoiFacet_of_relevant M (T v)
      ((realLatticeExtensionOfBasis_relevant_iff L M b f hf v).mpr hv)

end RealLatticeExtensionFacets


section RealLatticeIsometryTransport

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

theorem latticeIsometry_voronoi_transport
    (L : Submodule ℤ H) (M : Submodule ℤ K)
    [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology M] [IsZLattice ℝ M]
    (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H)) :
    ∃ T : H ≃ₗᵢ[ℝ] K,
      (∀ x : L, T (x : H) = (f x : K)) ∧
      (∀ x y : H, inner ℝ (T x) (T y) = inner ℝ x y) ∧
      (∀ x : H, ‖T x‖ = ‖x‖) ∧
      (∀ x : H, T x ∈ M ↔ x ∈ L) ∧
      Set.image T (voronoiCell L) = voronoiCell M ∧
      (∀ v : H, Set.image T (voronoiFace L v) = voronoiFace M (T v)) ∧
      (∀ v : H, IsVoronoiRelevant M (T v) ↔ IsVoronoiRelevant L v) ∧
      (∀ F : Set H, IsVoronoiFacet M (Set.image T F) ↔ IsVoronoiFacet L F) := by
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  refine ⟨(realLatticeExtensionOfBasis L M b f).isometryOfInner (realLatticeExtensionOfBasis_inner L M b f hf), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact realLatticeExtensionOfBasis_apply_lattice L M b f
  · exact realLatticeExtensionOfBasis_inner L M b f hf
  · exact realLatticeExtensionOfBasis_norm L M b f hf
  · exact realLatticeExtensionOfBasis_mem_iff L M b f
  · exact realLatticeExtensionOfBasis_cell_image L M b f hf
  · exact realLatticeExtensionOfBasis_face_image L M b f hf
  · exact realLatticeExtensionOfBasis_relevant_iff L M b f hf
  · exact realLatticeExtensionOfBasis_facet_iff L M b f hf

end RealLatticeIsometryTransport

end Theorie
