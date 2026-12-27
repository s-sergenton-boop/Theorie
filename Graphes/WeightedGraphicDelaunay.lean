import Graphes.WeightedGraphicAlbanese
import Graphes.GraphicLatticeDelaunay

/-! # Weighted Delaunay decompositions of graphic lattices -/

noncomputable section

open Theorie
open scoped BigOperators

namespace Theorie.Reseaux

section WeightedDelaunay

variable {E : Type*} [Fintype E]

/-- Weighted lower bound for the adapted face center. -/
theorem weighted_faceMinimum_le
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a u : E → ℤ) (p : EuclideanSpace ℝ E) :
    (∑ e : E, ell e * integralFaceCoordinateMinimum (a e) (p e)) ≤
      ∑ e : E, ell e * ((u e : ℝ) - integralFaceCenterCoordinate (a e) (p e)) ^ 2 := by
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_left
    (integralFaceCoordinateMinimum_le (a e) (u e) (p e)) (hell e).le

end WeightedDelaunay

section WeightedFaceEquality

variable {E : Type*} [Fintype E]

/-- The weighted face minimum is attained exactly at the unweighted minimum. -/
theorem weighted_faceMinimum_eq_iff
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a u : E → ℤ) (p : EuclideanSpace ℝ E) :
    (∑ e : E, ell e * ((u e : ℝ) - integralFaceCenterCoordinate (a e) (p e)) ^ 2) =
      (∑ e : E, ell e * integralFaceCoordinateMinimum (a e) (p e)) ↔
    ‖integralEmbedding u - integralFaceCenter a p‖ ^ 2 = integralFaceMinimum a p := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change _ ↔ (∑ e : E, ((u e : ℝ) - integralFaceCenterCoordinate (a e) (p e)) ^ 2) =
    ∑ e : E, integralFaceCoordinateMinimum (a e) (p e)
  rw [weighted_sum_eq_iff ell _ _ hell (fun e => integralFaceCoordinateMinimum_le (a e) (u e) (p e))]
  simpa only [one_mul] using (weighted_sum_eq_iff (fun _ : E => (1 : ℝ)) _ _ (fun _ => by norm_num) (fun e => integralFaceCoordinateMinimum_le (a e) (u e) (p e))).symm

end WeightedFaceEquality

section WeightedExchange

variable {E : Type*} [Fintype E]

/-- Strict conformal exchange in the weighted Euclidean realization. -/
theorem weighted_conformal_embedding_inner_lt
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (d s : E → ℤ) (hu : UnitCoefficients s) (hc : Conformal s d)
    (e : E) (hs : s e ≠ 0) (hd : 1 < |d e|) :
    ‖weightedDiagonal ell (integralEmbedding s)‖ ^ 2 <
      inner ℝ (weightedDiagonal ell (integralEmbedding d))
        (weightedDiagonal ell (integralEmbedding s)) := by
  rw [weightedDiagonal_norm_sq ell hell]
  rw [PiLp.inner_apply]
  unfold weightedPairing
  have h := weighted_conformal_sum_mul_lt ell hell d s hu hc e hs hd
  calc
    (∑ f : E, ell f * integralEmbedding s f * integralEmbedding s f) =
        ∑ f : E, ell f * ((s f : ℝ) * (s f : ℝ)) := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [integralEmbedding_apply]
      ring
    _ < ∑ f : E, ell f * ((d f : ℝ) * (s f : ℝ)) := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [real_inner_comm]
      simp only [Real.inner_apply, weightedDiagonal_apply, integralEmbedding_apply]
      calc
        ell f * ((d f : ℝ) * (s f : ℝ)) =
            (Real.sqrt (ell f)) ^ 2 * (d f : ℝ) * (s f : ℝ) := by
          rw [Real.sq_sqrt (hell f).le]
          ring
        _ = _ := by ring

end WeightedExchange

section WeightedCoordinateGap

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Ambient realization of the weighted integral cycle lattice. -/
def weightedAmbientLattice (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    Submodule ℤ (EuclideanSpace ℝ E) :=
  (euclideanCycleLattice G).map
    ((weightedDiagonalEquiv ell hell).toLinearMap.restrictScalars ℤ)

omit [Fintype V] [DecidableEq E] in
/-- Membership in the weighted ambient lattice is transported by the diagonal equivalence. -/
theorem weightedAmbientLattice_mem_iff (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (x : EuclideanSpace ℝ E) :
    weightedDiagonalEquiv ell hell x ∈ weightedAmbientLattice G ell hell ↔
      x ∈ euclideanCycleLattice G := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hxy : y = x := (weightedDiagonalEquiv ell hell).injective he
    rwa [hxy] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Nearest weighted cycle lattice points have coordinate gaps at most one. -/
theorem weightedNearestPoints_integral_coordinate_gap_le_one
    (G : Network V E) (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (c : EuclideanSpace ℝ E) (u v : E → ℤ)
    (hu : weightedDiagonalEquiv ell hell (integralEmbedding u) ∈
      delaunayNearestPoints (weightedAmbientLattice G ell hell) c)
    (hv : weightedDiagonalEquiv ell hell (integralEmbedding v) ∈
      delaunayNearestPoints (weightedAmbientLattice G ell hell) c)
    (e : E) : |v e - u e| ≤ 1 := by
  have huL := (weightedAmbientLattice_mem_iff G ell hell _).mp hu.1
  have hvL := (weightedAmbientLattice_mem_iff G ell hell _).mp hv.1
  have hui : u ∈ G.intCycleLattice :=
    (intCycleLattice_iff_realCycle G u).mpr ((integralEmbedding_mem_cycleLattice_iff G u).mp huL)
  have hvi : v ∈ G.intCycleLattice :=
    (intCycleLattice_iff_realCycle G v).mpr ((integralEmbedding_mem_cycleLattice_iff G v).mp hvL)
  let d : E → ℤ := v - u
  have hdL : d ∈ G.intCycleLattice := G.intCycleLattice.sub_mem hvi hui
  by_contra hn
  have hd : 1 < |d e| := lt_of_not_ge hn
  have hne : d e ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hd
    omega
  obtain ⟨s, hs, hc, hse⟩ := cycle_exists_conformal_circuit_at_coordinate G d hdL e hne
  have hsL : integralEmbedding s ∈ euclideanCycleLattice G :=
    (integralEmbedding_mem_cycleLattice_iff G s).mpr ((intCycleLattice_iff_realCycle G s).mp hs.1)
  have hsw := (weightedAmbientLattice_mem_iff G ell hell _).mpr hsL
  have hlt := weighted_conformal_embedding_inner_lt ell hell d s hs.2.1 hc e hse hd
  have hle := delaunayNearestPoints_exchange_inner_le
    (weightedAmbientLattice G ell hell) c
    (weightedDiagonalEquiv ell hell (integralEmbedding u))
    (weightedDiagonalEquiv ell hell (integralEmbedding v))
    (weightedDiagonalEquiv ell hell (integralEmbedding s)) hu hv hsw
  have hemb : integralEmbedding d = integralEmbedding v - integralEmbedding u := by
    ext f
    simp [d, integralEmbedding_apply]
  change ‖weightedDiagonalEquiv ell hell (integralEmbedding s)‖ ^ 2 <
    inner ℝ (weightedDiagonalEquiv ell hell (integralEmbedding d))
      (weightedDiagonalEquiv ell hell (integralEmbedding s)) at hlt
  rw [hemb, map_sub] at hlt
  exact (not_lt_of_ge hle) hlt

end WeightedCoordinateGap

section WeightedContainingCube

variable {V E : Type*} [Fintype E]

theorem weightedAmbientLattice_eq_comap (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    weightedAmbientLattice G ell hell =
      ZLattice.comap ℝ (euclideanCycleLattice G)
        (weightedDiagonalEquiv ell hell).symm.toLinearMap := by
  ext y
  obtain ⟨x, rfl⟩ := (weightedDiagonalEquiv ell hell).surjective y
  rw [weightedAmbientLattice_mem_iff]
  change x ∈ euclideanCycleLattice G ↔
    (weightedDiagonalEquiv ell hell).symm (weightedDiagonalEquiv ell hell x)
      ∈ euclideanCycleLattice G
  rw [LinearEquiv.symm_apply_apply]

instance weightedAmbientLattice_discrete (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    DiscreteTopology (weightedAmbientLattice G ell hell) := by
  let : DiscreteTopology (euclideanCycleLattice G) := euclideanLattice_discrete G.intCycleLattice
  let e := (weightedDiagonalEquiv ell hell).symm.toContinuousLinearEquiv
  rw [weightedAmbientLattice_eq_comap]
  change DiscreteTopology (ZLattice.comap ℝ (euclideanCycleLattice G) e.toLinearMap)
  exact ZLattice.comap_discreteTopology ℝ (euclideanCycleLattice G) e.continuous e.injective

end WeightedContainingCube

section WeightedCubeInclusion

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Nearest weighted points lie in the diagonal image of a common integral cube. -/
theorem weightedNearestPoints_exists_cubeSection (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (c : EuclideanSpace ℝ E) :
    ∃ a : E → ℤ, ∀ x ∈ delaunayNearestPoints (weightedAmbientLattice G ell hell) c,
      (weightedDiagonalEquiv ell hell).symm x ∈ cycleCubeSection G a := by
  classical
  let D := weightedDiagonalEquiv ell hell
  let L := weightedAmbientLattice G ell hell
  let N := delaunayNearestPoints L c
  let : DiscreteTopology L := weightedAmbientLattice_discrete G ell hell
  have hf : N.Finite := delaunayNearestPoints_finite L c
  have hn : N.Nonempty := delaunayNearestPoints_nonempty L c
  have hrep : ∀ x ∈ N, ∃ u : E → ℤ, u ∈ G.intCycleLattice ∧ D (integralEmbedding u) = x := by
    intro x hx
    have hm : D (D.symm x) ∈ L := by simpa only [LinearEquiv.apply_symm_apply] using hx.1
    have hL := (weightedAmbientLattice_mem_iff G ell hell (D.symm x)).mp hm
    obtain ⟨u, hu, he⟩ := (mem_euclideanLattice_iff G.intCycleLattice _).mp hL
    exact ⟨u, hu, by rw [he, LinearEquiv.apply_symm_apply]⟩
  have hmin : ∀ e : E, ∃ n : ℤ, ∀ x ∈ N,
      (n : ℝ) ≤ D.symm x e ∧ D.symm x e ≤ (n : ℝ) + 1 := by
    intro e
    obtain ⟨p, hp, hpe⟩ := Set.exists_min_image N (fun x => D.symm x e) hf hn
    obtain ⟨u, hu, he⟩ := hrep p hp
    refine ⟨u e, ?_⟩
    intro x hx
    obtain ⟨v, hv, hve⟩ := hrep x hx
    have hlo := hpe x hx
    have hpu : D (integralEmbedding u) ∈ N := he.symm ▸ hp
    have hxv : D (integralEmbedding v) ∈ N := hve.symm ▸ hx
    have hg := weightedNearestPoints_integral_coordinate_gap_le_one G ell hell c u v hpu hxv e
    have hup : (v e : ℝ) - (u e : ℝ) ≤ 1 := by exact_mod_cast (abs_le.mp hg).2
    rw [← he, ← hve, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hlo
    simp only [integralEmbedding_apply] at hlo
    rw [← hve, LinearEquiv.symm_apply_apply, integralEmbedding_apply]
    exact ⟨hlo, by linarith⟩
  choose a ha using hmin
  refine ⟨a, ?_⟩
  intro x hx
  have hm : D (D.symm x) ∈ L := by simpa only [LinearEquiv.apply_symm_apply] using hx.1
  have hL := (weightedAmbientLattice_mem_iff G ell hell (D.symm x)).mp hm
  exact ⟨Submodule.subset_span hL, fun e => ha e x hx⟩

end WeightedCubeInclusion

section WeightedCubeComparison

variable {V E : Type*} [Fintype E]

theorem weightedCubeCenter_norm_sq (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a : E → ℤ) (x : EuclideanSpace ℝ E)
    (hx : x ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))) :
    ‖weightedDiagonalEquiv ell hell (integralCubeCenter a) - weightedDiagonalEquiv ell hell x‖ ^ 2 =
      ∑ e : E, ell e / 4 := by
  obtain ⟨u, hu, he⟩ := (mem_euclideanLattice_iff G.intCycleLattice x).mp hx.2
  rw [← map_sub]
  change ‖weightedDiagonal ell (integralCubeCenter a - x)‖ ^ 2 = _
  rw [weightedDiagonal_norm_sq ell hell]
  unfold weightedPairing
  apply Finset.sum_congr rfl
  intro e _
  have hb := hx.1.2 e
  rw [← he, integralEmbedding_apply] at hb
  have hlo : a e ≤ u e := by exact_mod_cast hb.1
  have hhi : u e ≤ a e + 1 := by exact_mod_cast hb.2
  have hd : u e = a e ∨ u e = a e + 1 := by omega
  change ell e * ((a e : ℝ) + 1 / 2 - x e) * ((a e : ℝ) + 1 / 2 - x e) = ell e / 4
  rw [← he, integralEmbedding_apply]
  rcases hd with hd | hd
  · rw [hd]
    ring
  · rw [hd, Int.cast_add, Int.cast_one]
    ring

theorem weightedCubeSection_norm_le_iff_inner_le (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a : E → ℤ) (c x y : EuclideanSpace ℝ E)
    (hx : x ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)))
    (hy : y ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))) :
    ‖c - weightedDiagonalEquiv ell hell x‖ ≤ ‖c - weightedDiagonalEquiv ell hell y‖ ↔
      inner ℝ (weightedDiagonalEquiv ell hell (integralCubeCenter a) - c)
        (weightedDiagonalEquiv ell hell x) ≤
      inner ℝ (weightedDiagonalEquiv ell hell (integralCubeCenter a) - c)
        (weightedDiagonalEquiv ell hell y) := by
  apply delaunay_equidistant_norm_le_iff_inner_le
  exact (weightedCubeCenter_norm_sq G ell hell a x hx).trans
    (weightedCubeCenter_norm_sq G ell hell a y hy).symm

end WeightedCubeComparison

section WeightedCubeMinimizers

variable {V E : Type*} [Fintype E]

theorem weightedNearestPoints_eq_cubeLinearMinimizers (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a : E → ℤ) (c : EuclideanSpace ℝ E)
    (ha : ∀ x ∈ delaunayNearestPoints (weightedAmbientLattice G ell hell) c,
      (weightedDiagonalEquiv ell hell).symm x ∈ cycleCubeSection G a) :
    {x | weightedDiagonalEquiv ell hell x ∈
      delaunayNearestPoints (weightedAmbientLattice G ell hell) c} =
      {x | x ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) ∧
        ∀ y ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)),
          inner ℝ (weightedDiagonalEquiv ell hell (integralCubeCenter a) - c)
            (weightedDiagonalEquiv ell hell x) ≤
          inner ℝ (weightedDiagonalEquiv ell hell (integralCubeCenter a) - c)
            (weightedDiagonalEquiv ell hell y)} := by
  let D := weightedDiagonalEquiv ell hell
  let L := weightedAmbientLattice G ell hell
  let : DiscreteTopology L := weightedAmbientLattice_discrete G ell hell
  ext x
  constructor
  · intro hx
    change D x ∈ delaunayNearestPoints L c at hx
    have hxC : x ∈ cycleCubeSection G a := by
      simpa only [D, LinearEquiv.symm_apply_apply] using ha (D x) hx
    have hxL := (weightedAmbientLattice_mem_iff G ell hell x).mp hx.1
    refine ⟨⟨hxC, hxL⟩, ?_⟩
    intro y hy
    have hyL := (weightedAmbientLattice_mem_iff G ell hell y).mpr hy.2
    exact (weightedCubeSection_norm_le_iff_inner_le G ell hell a c x y ⟨hxC, hxL⟩ hy).mp (hx.2 (D y) hyL)
  · intro hx
    obtain ⟨p, hp⟩ := delaunayNearestPoints_nonempty L c
    let z := D.symm p
    have hz : D z = p := D.apply_symm_apply p
    have hzL : D z ∈ L := by rw [hz]; exact hp.1
    have hzC : z ∈ cycleCubeSection G a ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) :=
      ⟨ha p hp, (weightedAmbientLattice_mem_iff G ell hell z).mp hzL⟩
    have hxp := (weightedCubeSection_norm_le_iff_inner_le G ell hell a c x z hx.1 hzC).mpr (hx.2 z hzC)
    change ‖c - D x‖ ≤ ‖c - D z‖ at hxp
    rw [hz] at hxp
    change D x ∈ delaunayNearestPoints L c
    refine ⟨(weightedAmbientLattice_mem_iff G ell hell x).mpr hx.1.2, ?_⟩
    intro y hy
    exact hxp.trans (hp.2 y hy)

end WeightedCubeMinimizers

section WeightedExposedFaces

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem weightedDelaunayCell_isExposed_of_subset (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a : E → ℤ) (c : EuclideanSpace ℝ E)
    (ha : ∀ x ∈ delaunayNearestPoints (weightedAmbientLattice G ell hell) c,
      (weightedDiagonalEquiv ell hell).symm x ∈ cycleCubeSection G a) :
    IsExposed ℝ (cycleCubeSection G a)
      (convexHull ℝ {x | weightedDiagonalEquiv ell hell x ∈
        delaunayNearestPoints (weightedAmbientLattice G ell hell) c}) := by
  let D := weightedDiagonalEquiv ell hell
  let P := cycleCubeSection G a
  let N := {x | D x ∈ delaunayNearestPoints (weightedAmbientLattice G ell hell) c}
  let l := (innerSL ℝ (c - D (integralCubeCenter a))).comp D.toContinuousLinearEquiv.toContinuousLinearMap
  let F := l.toExposed P
  have hF : IsExposed ℝ P F := ContinuousLinearMap.toExposed.isExposed
  have hP : Convex ℝ P := convex_cycleCubeSection G a
  have hFc : Convex ℝ F := hF.convex hP
  have hFk : IsCompact F := hF.isCompact (isCompact_cycleCubeSection G a)
  have hlin := weightedNearestPoints_eq_cubeLinearMinimizers G ell hell a c ha
  have hsign (x : EuclideanSpace ℝ E) :
      l x = -inner ℝ (D (integralCubeCenter a) - c) (D x) := by
    change inner ℝ (c - D (integralCubeCenter a)) (D x) = _
    rw [inner_sub_left, inner_sub_left]
    ring
  have hNF : N ⊆ F := by
    intro x hx
    change x ∈ {z | weightedDiagonalEquiv ell hell z ∈ delaunayNearestPoints (weightedAmbientLattice G ell hell) c} at hx
    have hxlin := hlin ▸ hx
    refine ⟨hxlin.1.1, ?_⟩
    intro y hy
    have hhalf : Convex ℝ {z : EuclideanSpace ℝ E | l z ≤ l x} :=
      convex_halfSpace_le l.toLinearMap.isLinear (l x)
    have hsub : P ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) ⊆
        {z : EuclideanSpace ℝ E | l z ≤ l x} := by
      intro z hz
      have hh := hxlin.2 z hz
      change l z ≤ l x
      rw [hsign, hsign]
      change inner ℝ (D (integralCubeCenter a) - c) (D x) ≤ inner ℝ (D (integralCubeCenter a) - c) (D z) at hh
      linarith
    have hHull := convexHull_min hsub hhalf
    have hyHull : y ∈ convexHull ℝ (P ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E))) := by
      rw [← cycleCubeSection_eq_convexHull_latticePoints G a]
      exact hy
    exact hHull hyHull
  have hExt : F.extremePoints ℝ ⊆ N := by
    intro x hx
    have hxP := hF.isExtreme.extremePoints_subset_extremePoints hx
    have hxL := cycleCubeSection_extreme_mem_lattice G a x hxP
    change x ∈ {z | weightedDiagonalEquiv ell hell z ∈ delaunayNearestPoints (weightedAmbientLattice G ell hell) c}
    rw [hlin]
    refine ⟨⟨hxP.1, hxL⟩, ?_⟩
    intro y hy
    have hh := hx.1.2 y hy.1
    rw [hsign, hsign] at hh
    change inner ℝ (D (integralCubeCenter a) - c) (D x) ≤ inner ℝ (D (integralCubeCenter a) - c) (D y)
    linarith
  have hfinite : (F.extremePoints ℝ).Finite :=
    (cycleCubeSection_extremePoints_finite G a).subset hF.isExtreme.extremePoints_subset_extremePoints
  have hHullF : convexHull ℝ (F.extremePoints ℝ) = F := by
    calc
      convexHull ℝ (F.extremePoints ℝ) = closure (convexHull ℝ (F.extremePoints ℝ)) :=
        (hfinite.isClosed_convexHull ℝ).closure_eq.symm
      _ = F := closure_convexHull_extremePoints hFk hFc
  have heq : convexHull ℝ N = F := by
    apply Set.Subset.antisymm (convexHull_min hNF hFc)
    rw [← hHullF]
    exact convexHull_mono hExt
  change IsExposed ℝ P (convexHull ℝ N)
  rw [heq]
  exact hF

end WeightedExposedFaces

section WeightedFaceCenter

variable {V E : Type*} [Fintype E]

theorem weightedFaceCenter_norm_sq_formula
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a u : E → ℤ) (p : EuclideanSpace ℝ E) :
    ‖weightedDiagonalEquiv ell hell (integralEmbedding u) -
      weightedDiagonalEquiv ell hell (integralFaceCenter a p)‖ ^ 2 =
      ∑ e : E, ell e * ((u e : ℝ) - integralFaceCenterCoordinate (a e) (p e)) ^ 2 := by
  rw [← map_sub]
  change ‖weightedDiagonal ell (integralEmbedding u - integralFaceCenter a p)‖ ^ 2 = _
  rw [weightedDiagonal_norm_sq ell hell]
  unfold weightedPairing
  apply Finset.sum_congr rfl
  intro e _
  change ell e * ((u e : ℝ) - integralFaceCenterCoordinate (a e) (p e)) *
    ((u e : ℝ) - integralFaceCenterCoordinate (a e) (p e)) = _
  ring

theorem weightedFaceCenter_norm_sq_ge (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a : E → ℤ) (p x : EuclideanSpace ℝ E)
    (hx : x ∈ euclideanCycleLattice G) :
    (∑ e : E, ell e * integralFaceCoordinateMinimum (a e) (p e)) ≤
      ‖weightedDiagonalEquiv ell hell x -
        weightedDiagonalEquiv ell hell (integralFaceCenter a p)‖ ^ 2 := by
  obtain ⟨u, hu, he⟩ := (mem_euclideanLattice_iff G.intCycleLattice x).mp hx
  rw [← he, weightedFaceCenter_norm_sq_formula]
  exact weighted_faceMinimum_le ell hell a u p

theorem weightedFaceCenter_norm_sq_eq_iff (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a : E → ℤ) (p x : EuclideanSpace ℝ E)
    (hx : x ∈ euclideanCycleLattice G) :
    ‖weightedDiagonalEquiv ell hell x -
      weightedDiagonalEquiv ell hell (integralFaceCenter a p)‖ ^ 2 =
      (∑ e : E, ell e * integralFaceCoordinateMinimum (a e) (p e)) ↔
      x ∈ cycleCubeActiveFace G a p := by
  have h := cycleLattice_faceCenter_norm_sq_eq_iff G a p x hx
  obtain ⟨u, hu, he⟩ := (mem_euclideanLattice_iff G.intCycleLattice x).mp hx
  rw [← he] at h ⊢
  rw [weightedFaceCenter_norm_sq_formula, weighted_faceMinimum_eq_iff ell hell a u p]
  exact h

end WeightedFaceCenter

section WeightedExposedFaceIdentification

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem weightedCubeSection_exposed_eq_delaunayCell (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (a : E → ℤ) (F : Set (EuclideanSpace ℝ E))
    (hF : IsExposed ℝ (cycleCubeSection G a) F) (hne : F.Nonempty) :
    ∃ c : EuclideanSpace ℝ E, F =
      convexHull ℝ {x | weightedDiagonalEquiv ell hell x ∈
        delaunayNearestPoints (weightedAmbientLattice G ell hell) c} := by
  have hc := hF.convex (convex_cycleCubeSection G a)
  obtain ⟨p, hp⟩ := (intrinsicInterior_nonempty hc).mpr hne
  have hactive : F = cycleCubeActiveFace G a p :=
    cycleCubeSection_extreme_eq_active_coordinates G a F hF.isExtreme p hp
  obtain ⟨y, hyF, hyL⟩ := cycleCubeSection_exposed_exists_latticePoint G a F hF hne
  let D := weightedDiagonalEquiv ell hell
  let c := D (integralFaceCenter a p)
  let m := ∑ e : E, ell e * integralFaceCoordinateMinimum (a e) (p e)
  let L := weightedAmbientLattice G ell hell
  have hy : ‖D y - c‖ ^ 2 = m :=
    (weightedFaceCenter_norm_sq_eq_iff G ell hell a p y hyL).mpr (hactive ▸ hyF)
  have hyw : D y ∈ L := (weightedAmbientLattice_mem_iff G ell hell y).mpr hyL
  have hN : {x | D x ∈ delaunayNearestPoints L c} =
      F ∩ (euclideanCycleLattice G : Set (EuclideanSpace ℝ E)) := by
    ext x
    constructor
    · intro hx
      change D x ∈ delaunayNearestPoints L c at hx
      have hxL := (weightedAmbientLattice_mem_iff G ell hell x).mp hx.1
      have hxy := hx.2 (D y) hyw
      rw [norm_sub_rev c (D x), norm_sub_rev c (D y)] at hxy
      have hsq := (sq_le_sq₀ (norm_nonneg (D x - c)) (norm_nonneg (D y - c))).mpr hxy
      have hl := weightedFaceCenter_norm_sq_ge G ell hell a p x hxL
      change m ≤ ‖D x - c‖ ^ 2 at hl
      have he : ‖D x - c‖ ^ 2 = m := by linarith only [hsq, hl, hy]
      refine ⟨?_, hxL⟩
      rw [hactive]
      exact (weightedFaceCenter_norm_sq_eq_iff G ell hell a p x hxL).mp he
    · rintro ⟨hxF, hxL⟩
      change D x ∈ delaunayNearestPoints L c
      refine ⟨(weightedAmbientLattice_mem_iff G ell hell x).mpr hxL, ?_⟩
      intro w hw
      obtain ⟨z, rfl⟩ := D.surjective w
      have hzL := (weightedAmbientLattice_mem_iff G ell hell z).mp hw
      have he : ‖D x - c‖ ^ 2 = m :=
        (weightedFaceCenter_norm_sq_eq_iff G ell hell a p x hxL).mpr (hactive ▸ hxF)
      have hl := weightedFaceCenter_norm_sq_ge G ell hell a p z hzL
      change m ≤ ‖D z - c‖ ^ 2 at hl
      rw [norm_sub_rev c (D x), norm_sub_rev c (D z)]
      apply (sq_le_sq₀ (norm_nonneg (D x - c)) (norm_nonneg (D z - c))).mp
      linarith only [he, hl]
  refine ⟨c, ?_⟩
  change F = convexHull ℝ {x | D x ∈ delaunayNearestPoints L c}
  rw [hN]
  exact cycleCubeSection_exposed_eq_convexHull_latticePoints G a F hF

end WeightedExposedFaceIdentification

section WeightedDelaunayInvariance

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem weightedDelaunayCell_iff_exposed_cubeSection (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (F : Set (EuclideanSpace ℝ E)) :
    (∃ c : EuclideanSpace ℝ E, F =
      convexHull ℝ {x | weightedDiagonalEquiv ell hell x ∈
        delaunayNearestPoints (weightedAmbientLattice G ell hell) c}) ↔
    F.Nonempty ∧ ∃ a : E → ℤ, IsExposed ℝ (cycleCubeSection G a) F := by
  constructor
  · rintro ⟨c, rfl⟩
    let L := weightedAmbientLattice G ell hell
    let : DiscreteTopology L := weightedAmbientLattice_discrete G ell hell
    obtain ⟨p, hp⟩ := delaunayNearestPoints_nonempty L c
    obtain ⟨x, hx⟩ := (weightedDiagonalEquiv ell hell).surjective p
    have hxN : x ∈ {z | weightedDiagonalEquiv ell hell z ∈
        delaunayNearestPoints L c} := by
      change weightedDiagonalEquiv ell hell x ∈ delaunayNearestPoints L c
      rw [hx]
      exact hp
    refine ⟨⟨x, subset_convexHull ℝ _ hxN⟩, ?_⟩
    obtain ⟨a, ha⟩ := weightedNearestPoints_exists_cubeSection G ell hell c
    exact ⟨a, weightedDelaunayCell_isExposed_of_subset G ell hell a c ha⟩
  · rintro ⟨hne, a, ha⟩
    exact weightedCubeSection_exposed_eq_delaunayCell G ell hell a F ha hne

/-- Positive edge weights preserve the Delaunay decomposition in unscaled cycle coordinates. -/
theorem weightedDelaunayCell_iff_unweighted (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (F : Set (EuclideanSpace ℝ E)) :
    (∃ c : EuclideanSpace ℝ E, F =
      convexHull ℝ {x | weightedDiagonalEquiv ell hell x ∈
        delaunayNearestPoints (weightedAmbientLattice G ell hell) c}) ↔
    ∃ c : EuclideanSpace ℝ E, F = delaunayCell (euclideanCycleLattice G) c := by
  rw [weightedDelaunayCell_iff_exposed_cubeSection G ell hell F]
  constructor
  · rintro ⟨hne, a, ha⟩
    exact cycleCubeSection_exposed_eq_delaunayCell G a F ha hne
  · rintro ⟨c, rfl⟩
    let : DiscreteTopology (euclideanCycleLattice G) := euclideanLattice_discrete G.intCycleLattice
    obtain ⟨p, hp⟩ := delaunayNearestPoints_nonempty (euclideanCycleLattice G) c
    refine ⟨⟨p, subset_convexHull ℝ _ hp⟩, ?_⟩
    exact cycleDelaunayCell_exists_exposed_cubeSection G c

end WeightedDelaunayInvariance

section WeightedIntrinsicTransport

variable {V E : Type*} [Fintype E]

theorem weightedAmbientLattice_subset_span (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (x : EuclideanSpace ℝ E) (hx : x ∈ weightedAmbientLattice G ell hell) :
    x ∈ weightedCycleSpan G ell hell := by
  obtain ⟨y, rfl⟩ := (weightedDiagonalEquiv ell hell).surjective x
  apply (weightedCycleSpan_mem_iff G ell hell y).mpr
  exact Submodule.subset_span ((weightedAmbientLattice_mem_iff G ell hell y).mp hx)

theorem weightedIntrinsic_mem_iff_ambient (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (x : weightedCycleSpan G ell hell) :
    x ∈ weightedIntegralLattice G ell hell ↔
      x.val ∈ weightedAmbientLattice G ell hell := by
  obtain ⟨y, rfl⟩ := (weightedCycleEquiv G ell hell).surjective x
  rw [weightedIntegral_mem_iff]
  change y.val ∈ euclideanCycleLattice G ↔
    weightedDiagonalEquiv ell hell y.val ∈ weightedAmbientLattice G ell hell
  exact (weightedAmbientLattice_mem_iff G ell hell y.val).symm

theorem weightedIntrinsic_delaunayNearestPoints_image (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (c : weightedCycleSpan G ell hell) :
    Set.image (fun v : weightedCycleSpan G ell hell => v.val)
      (delaunayNearestPoints (weightedIntegralLattice G ell hell) c) =
        delaunayNearestPoints (weightedAmbientLattice G ell hell) c.val := by
  exact submodule_delaunayNearestPoints_image (weightedCycleSpan G ell hell)
    (weightedAmbientLattice G ell hell) (weightedIntegralLattice G ell hell)
    (weightedAmbientLattice_subset_span G ell hell)
    (weightedIntrinsic_mem_iff_ambient G ell hell) c

theorem weightedIntrinsic_delaunayCell_image (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (c : weightedCycleSpan G ell hell) :
    Set.image (fun v : weightedCycleSpan G ell hell => v.val)
      (delaunayCell (weightedIntegralLattice G ell hell) c) =
        delaunayCell (weightedAmbientLattice G ell hell) c.val := by
  exact submodule_delaunayCell_image (weightedCycleSpan G ell hell)
    (weightedAmbientLattice G ell hell) (weightedIntegralLattice G ell hell)
    (weightedAmbientLattice_subset_span G ell hell)
    (weightedIntrinsic_mem_iff_ambient G ell hell) c

end WeightedIntrinsicTransport

section WeightedIntrinsicInvariance

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
theorem weightedAmbient_delaunayCell_preimage (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (c : EuclideanSpace ℝ E) :
    Set.preimage (weightedDiagonalEquiv ell hell)
      (delaunayCell (weightedAmbientLattice G ell hell) c) =
      convexHull ℝ {x | weightedDiagonalEquiv ell hell x ∈
        delaunayNearestPoints (weightedAmbientLattice G ell hell) c} := by
  let D := weightedDiagonalEquiv ell hell
  let N := delaunayNearestPoints (weightedAmbientLattice G ell hell) c
  have hN : Set.image D.symm N = {x | D x ∈ N} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change D (D.symm y) ∈ N
      rwa [LinearEquiv.apply_symm_apply]
    · intro hx
      exact ⟨D x, hx, D.symm_apply_apply x⟩
  have hpre : Set.preimage D (convexHull ℝ N) =
      Set.image D.symm (convexHull ℝ N) := by
    ext x
    constructor
    · intro hx
      exact ⟨D x, hx, D.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change D (D.symm y) ∈ convexHull ℝ N
      rwa [LinearEquiv.apply_symm_apply]
  change Set.preimage D (convexHull ℝ N) = convexHull ℝ {x | D x ∈ N}
  rw [hpre]
  change Set.image D.symm.toLinearMap (convexHull ℝ N) = _
  rw [LinearMap.image_convexHull]
  exact congrArg (convexHull ℝ) hN

theorem weightedIntrinsicDelaunayCell_iff_exposed_cubeSection (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (F : Set (EuclideanSpace ℝ E)) :
    (∃ c : weightedCycleSpan G ell hell,
      F = Set.preimage (weightedDiagonalEquiv ell hell)
        (Set.image (fun v : weightedCycleSpan G ell hell => v.val)
          (delaunayCell (weightedIntegralLattice G ell hell) c))) ↔
    F.Nonempty ∧ ∃ a : E → ℤ, IsExposed ℝ (cycleCubeSection G a) F := by
  rw [← weightedDelaunayCell_iff_exposed_cubeSection G ell hell F]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.val, ?_⟩
    rw [weightedIntrinsic_delaunayCell_image, weightedAmbient_delaunayCell_preimage] at hc
    exact hc
  · rintro ⟨c, hc⟩
    let S := weightedCycleSpan G ell hell
    let p : S := S.orthogonalProjectionOnto c
    refine ⟨p, ?_⟩
    rw [weightedIntrinsic_delaunayCell_image]
    have hp := delaunayCell_projection_eq (weightedAmbientLattice G ell hell) S
      (weightedAmbientLattice_subset_span G ell hell) c
    change delaunayCell (weightedAmbientLattice G ell hell) c =
      delaunayCell (weightedAmbientLattice G ell hell) p.val at hp
    rw [← hp, weightedAmbient_delaunayCell_preimage]
    exact hc

end WeightedIntrinsicInvariance

section WeightedIntrinsicCellTransport

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem weightedIntrinsicDelaunayCell_transport_iff (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (A : Set (CycleEuclidean G)) :
    (∃ c : CycleEuclidean G, A = delaunayCell (intrinsicLattice G.intCycleLattice) c) ↔
    (∃ c : weightedCycleSpan G ell hell,
      Set.image (weightedCycleEquiv G ell hell) A =
        delaunayCell (weightedIntegralLattice G ell hell) c) := by
  let D := weightedDiagonalEquiv ell hell
  let T := weightedCycleEquiv G ell hell
  let F : Set (EuclideanSpace ℝ E) := Set.image (fun v : CycleEuclidean G => v.val) A
  have hpre (B : Set (weightedCycleSpan G ell hell)) :
      F = Set.preimage D (Set.image (fun v : weightedCycleSpan G ell hell => v.val) B) ↔
      Set.image T A = B := by
    constructor
    · intro h
      ext y
      obtain ⟨x, rfl⟩ := T.surjective y
      have hx : x.val ∈ F ↔ x ∈ A := by
        constructor
        · rintro ⟨z, hz, he⟩
          exact (Subtype.ext he : z = x) ▸ hz
        · intro hx
          exact ⟨x, hx, rfl⟩
      have hy : x.val ∈ Set.preimage D (Set.image (fun v : weightedCycleSpan G ell hell => v.val) B) ↔ T x ∈ B := by
        constructor
        · rintro ⟨z, hz, he⟩
          exact (Subtype.ext he : z = T x) ▸ hz
        · intro hx
          exact ⟨T x, hx, rfl⟩
      rw [← hy, ← h, hx]
      constructor
      · rintro ⟨z, hz, he⟩
        exact (T.injective he) ▸ hz
      · intro hx
        exact ⟨x, hx, rfl⟩
    · intro h
      rw [← h]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨T z, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨z, hz, rfl⟩, he⟩
        exact ⟨z, hz, D.injective he⟩
  have hleft :
      (∃ c : CycleEuclidean G, A = delaunayCell (intrinsicLattice G.intCycleLattice) c) ↔
      (∃ c : CycleEuclidean G, F = Set.image (fun v : CycleEuclidean G => v.val)
        (delaunayCell (intrinsicLattice G.intCycleLattice) c)) := by
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, congrArg (Set.image (fun v : CycleEuclidean G => v.val)) hc⟩
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      ext x
      constructor
      · intro hx
        have hh : x.val ∈ F := ⟨x, hx, rfl⟩
        rw [hc] at hh
        obtain ⟨z, hz, he⟩ := hh
        exact (Subtype.ext he : z = x) ▸ hz
      · intro hx
        have hh : x.val ∈ F := by
          rw [hc]
          exact ⟨x, hx, rfl⟩
        obtain ⟨z, hz, he⟩ := hh
        exact (Subtype.ext he : z = x) ▸ hz
  rw [hleft, cycleIntrinsicDelaunayCell_iff_exposed_cubeSection G F,
    ← weightedIntrinsicDelaunayCell_iff_exposed_cubeSection G ell hell F]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (hpre _).mp hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (hpre _).mpr hc⟩

end WeightedIntrinsicCellTransport

section WeightedGeneratingHyperplanes

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    [Fintype W] [Fintype F] [DecidableEq F]

theorem weightedDelaunayHyperplanes_eq_image (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e) :
    Set.image (fun A : Set (CycleEuclidean G) =>
      Set.image (weightedCycleEquiv G ell hell) A)
      (cycleIntrinsicGeneratingHyperplanes G) =
        delaunayCodimensionOneHyperplanes (weightedIntegralLattice G ell hell) := by
  rw [← cycleDelaunayHyperplanes_eq_generatingHyperplanes G]
  exact delaunayHyperplanes_linear_transport_image
    (intrinsicLattice G.intCycleLattice) (weightedIntegralLattice G ell hell)
    (weightedCycleEquiv G ell hell)
    (weightedIntrinsicDelaunayCell_transport_iff G ell hell)

theorem weightedIsometry_generatingHyperplanes_transport
    (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (T : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm)
    (hT : ∀ x : weightedCycleSpan G ell hell,
      T x ∈ weightedIntegralLattice H m hm ↔ x ∈ weightedIntegralLattice G ell hell) :
    let U := ((weightedCycleEquiv G ell hell).trans T.toLinearEquiv).trans
      (weightedCycleEquiv H m hm).symm
    Set.image (fun A : Set (CycleEuclidean G) => Set.image U A)
      (cycleIntrinsicGeneratingHyperplanes G) = cycleIntrinsicGeneratingHyperplanes H := by
  dsimp only
  have h := delaunayCodimensionOneHyperplanes_transport_image
    (weightedIntegralLattice G ell hell) (weightedIntegralLattice H m hm) T hT
  rw [← weightedDelaunayHyperplanes_eq_image G ell hell,
    ← weightedDelaunayHyperplanes_eq_image H m hm] at h
  rw [Set.image_image] at h
  have h2 := congrArg (Set.image (fun A : Set (weightedCycleSpan H m hm) =>
    Set.image (weightedCycleEquiv H m hm).symm A)) h
  simp only [Set.image_image] at h2
  have hid : (fun a : Set (CycleEuclidean H) => (fun x : CycleEuclidean H => x) '' a) = id := by
    funext a
    exact Set.image_id a
  simp only [LinearEquiv.symm_apply_apply] at h2
  rw [hid, Set.image_id] at h2
  exact h2

end WeightedGeneratingHyperplanes

end Theorie.Reseaux
