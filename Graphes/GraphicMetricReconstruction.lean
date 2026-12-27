import Graphes.ResidualCycleFlows
import Graphes.WeightedGraphicDelaunay
import Graphes.GraphicAlbaneseReduction

/-! # Reconstruction of graphic coordinates and metric edge lengths -/

noncomputable section

open Theorie
open scoped BigOperators

namespace Theorie.Reseaux

section LinearCoordinateReconstruction

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    [Fintype W] [Fintype F] [DecidableEq F]

theorem cycleCoordinate_linear_transport
    (G : Network V E) (H : Network W F)
    (U : CycleEuclidean G ≃ₗ[ℝ] CycleEuclidean H)
    (hU : ∀ x : CycleEuclidean G,
      U x ∈ intrinsicLattice H.intCycleLattice ↔ x ∈ intrinsicLattice G.intCycleLattice)
    (hA : Set.image (fun A : Set (CycleEuclidean G) => Set.image U A)
      (cycleIntrinsicGeneratingHyperplanes G) = cycleIntrinsicGeneratingHyperplanes H)
    (e : E) (he : cycleIntrinsicCoordinate G e ≠ 0) :
    ∃ f : F, cycleIntrinsicCoordinate H f ≠ 0 ∧
      ((cycleIntrinsicCoordinate H f).comp U.toLinearMap = cycleIntrinsicCoordinate G e ∨
        (cycleIntrinsicCoordinate H f).comp U.toLinearMap = -cycleIntrinsicCoordinate G e) := by
  let A : Set (CycleEuclidean G) := LinearMap.ker (cycleIntrinsicCoordinate G e)
  have hAG := (cycleGeneratingHyperplane_contains_zero_iff G A).mpr ⟨e, he, rfl⟩
  have hB : Set.image U A ∈ cycleIntrinsicGeneratingHyperplanes H := by
    rw [← hA]
    exact ⟨A, hAG.1, rfl⟩
  have hz : (0 : CycleEuclidean H) ∈ Set.image U A := ⟨0, hAG.2, map_zero U⟩
  obtain ⟨f, hf, hk⟩ := (cycleGeneratingHyperplane_contains_zero_iff H (Set.image U A)).mp ⟨hB, hz⟩
  let m := (cycleIntrinsicCoordinate H f).comp U.toLinearMap
  have hker : LinearMap.ker (cycleIntrinsicCoordinate G e) = LinearMap.ker m := by
    ext x
    constructor
    · intro hx
      have hy : U x ∈ (LinearMap.ker (cycleIntrinsicCoordinate H f) : Set (CycleEuclidean H)) := by
        rw [← hk]
        exact ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hy)
    · intro hx
      have hy : U x ∈ (LinearMap.ker (cycleIntrinsicCoordinate H f) : Set (CycleEuclidean H)) :=
        LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)
      rw [← hk] at hy
      obtain ⟨z, hz, hzx⟩ := hy
      have h : z = x := U.injective hzx
      change z ∈ LinearMap.ker (cycleIntrinsicCoordinate G e) at hz
      exact h ▸ hz
  have hint : ∀ x ∈ intrinsicLattice G.intCycleLattice, ∃ n : ℤ, m x = (n : ℝ) := by
    intro x hx
    exact cycleIntrinsicCoordinate_integral H f (U x) ((hU x).mpr hx)
  have hprim : ∃ x ∈ intrinsicLattice G.intCycleLattice, m x = 1 := by
    obtain ⟨y, hy, hyf⟩ := (cycleIntrinsicCoordinate_ne_zero_iff_exists_unit H f).mp hf
    refine ⟨U.symm y, (hU (U.symm y)).mp (by simpa only [U.apply_symm_apply] using hy), ?_⟩
    change cycleIntrinsicCoordinate H f (U (U.symm y)) = 1
    rw [U.apply_symm_apply]
    exact hyf
  refine ⟨f, hf, ?_⟩
  exact primitiveIntegralForms_eq_or_eq_neg_of_ker_eq
    (intrinsicLattice G.intCycleLattice) (cycleIntrinsicCoordinate G e) m
    (cycleIntrinsicCoordinate_integral G e) hint
    ((cycleIntrinsicCoordinate_ne_zero_iff_exists_unit G e).mp he) hprim hker

end LinearCoordinateReconstruction

section EdgeLengthReconstruction

variable {E : Type*} [Fintype E]

theorem weightedPairing_eq_edgeLength_of_single_intersection
    (ell : E → ℝ) (u v : E → ℤ) (e : E)
    (hu : u e = 1) (hv : v e = 1)
    (hinter : ∀ f : E, f ≠ e → u f = 0 ∨ v f = 0) :
    weightedPairing ell (integralEmbedding u) (integralEmbedding v) = ell e := by
  classical
  unfold weightedPairing
  simp only [integralEmbedding_apply]
  rw [Finset.sum_eq_single e]
  · rw [hu, hv, Int.cast_one]
    ring
  · intro f _ hne
    rcases hinter f hne with h | h <;> simp [h]
  · simp

end EdgeLengthReconstruction

section ReductionCutBound

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

theorem reduction_cut_card_ge_three (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (S : Set W) (hS : (H.cutEdges S).Nonempty) :
    3 ≤ (H.cutEdges S).card := by
  classical
  by_contra hn
  have hd : (H.cutEdges S).card ≤ 2 := by omega
  obtain ⟨a, b, hab, hnot⟩ : ∃ a b : W, H.Reaches a b ∧
      ¬ (H.restrictEdges (Finset.univ \ H.cutEdges S)).Reaches a b :=
    (cut_reachability_loss_iff H (H.cutEdges S)).mpr ⟨S, hS, fun _ h => h⟩
  exact hnot ((graphic_reduction_preserves_reaches_le_two G r H j hH
    (H.cutEdges S) hd a b).mp hab)

theorem reduction_no_two_edge_cut (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r) :
    ∀ S : Set W, (H.cutEdges S).card ≠ 2 := by
  intro S hs
  have hne : (H.cutEdges S).Nonempty := Finset.card_pos.mp (by omega)
  have hb := reduction_cut_card_ge_three G r H j hH S hne
  omega

end ReductionCutBound

section ReductionLengthReconstruction

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

theorem reduction_edgeLength_of_signedCircuits (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (ell : F → ℝ) (u : F → ℤ) (hu : IsSignedCircuit H u)
    (e : F) (he : u e = 1) :
    ∃ a b : F → ℤ, IsSignedCircuit H a ∧ IsSignedCircuit H b ∧
      a e = 1 ∧ b e = 1 ∧
      (∀ f : F, f ≠ e → a f = 0 ∨ b f = 0) ∧
      weightedPairing ell (integralEmbedding a) (integralEmbedding b) = ell e := by
  obtain ⟨a, b, ha, hb, hae, hbe, hi⟩ :=
    signedCircuits_single_intersection_of_no_two_edge_cut H
      (reduction_no_two_edge_cut G r H j hH) u hu e he
  exact ⟨a, b, ha, hb, hae, hbe, hi,
    weightedPairing_eq_edgeLength_of_single_intersection ell a b e hae hbe hi⟩

end ReductionLengthReconstruction

section ReductionLengthEveryEdge

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

theorem reduction_edgeLength_reconstruction (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (ell : F → ℝ) (e : F) :
    ∃ a b : F → ℤ, IsSignedCircuit H a ∧ IsSignedCircuit H b ∧
      a e = 1 ∧ b e = 1 ∧
      (∀ f : F, f ≠ e → a f = 0 ∨ b f = 0) ∧
      weightedPairing ell (integralEmbedding a) (integralEmbedding b) = ell e := by
  have hn : cycleIntrinsicCoordinate H e ≠ 0 := by
    intro hz
    exact graphic_reduction_no_coloop G r H j hH e
      ((cycleIntrinsicCoordinate_eq_zero_iff_isColoop H e).mp hz)
  obtain ⟨C, hC, heC⟩ := cycleIntrinsicCoordinate_ne_zero_exists_circuit H e hn
  obtain ⟨u, hu, hue, _⟩ := D3_exists_signed_circuit H hC heC
  exact reduction_edgeLength_of_signedCircuits G r H j hH ell u hu e hue

end ReductionLengthEveryEdge

section ReductionCoordinateSeparation

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

theorem reduction_coordinate_separating_vector (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (e f : F) (hne : e ≠ f) :
    ∃ x : CycleEuclidean H, x ∈ intrinsicLattice H.intCycleLattice ∧
      cycleIntrinsicCoordinate H e x = 1 ∧
      cycleIntrinsicCoordinate H f x = 0 := by
  obtain ⟨a, b, ha, hb, hae, hbe, hi, _⟩ :=
    reduction_edgeLength_reconstruction G r H j hH (fun _ => 1) e
  rcases hi f hne.symm with haf | hbf
  · let x := integralIntrinsicEquiv H.intCycleLattice ⟨a, ha.1⟩
    refine ⟨x.val, x.property, ?_, ?_⟩
    · change (a e : ℝ) = 1
      exact_mod_cast hae
    · change (a f : ℝ) = 0
      exact_mod_cast haf
  · let x := integralIntrinsicEquiv H.intCycleLattice ⟨b, hb.1⟩
    refine ⟨x.val, x.property, ?_, ?_⟩
    · change (b e : ℝ) = 1
      exact_mod_cast hbe
    · change (b f : ℝ) = 0
      exact_mod_cast hbf

theorem reduction_coordinate_eq_of_eq_or_eq_neg (G : Network V E)
    (r : C1RepresentativeSystem G) (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (e f : F)
    (h : cycleIntrinsicCoordinate H f = cycleIntrinsicCoordinate H e ∨
      cycleIntrinsicCoordinate H f = -cycleIntrinsicCoordinate H e) : e = f := by
  by_contra hn
  obtain ⟨x, _, he, hf⟩ := reduction_coordinate_separating_vector G r H j hH e f hn
  rcases h with h | h
  · rw [h, he] at hf
    norm_num at hf
  · rw [h, LinearMap.neg_apply, he] at hf
    norm_num at hf

end ReductionCoordinateSeparation

end Theorie.Reseaux
