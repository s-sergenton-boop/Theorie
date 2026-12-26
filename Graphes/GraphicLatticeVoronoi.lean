import Fondations.IntegralLatticeVoronoi
import Graphes.EuclideanIncidenceLattices
import Graphes.SignedCircuitsCocircuits

/-! # Voronoi geometry of graphic cycle and cut lattices -/

noncomputable section

namespace Theorie.Reseaux

section IntrinsicGraphVoronoi

variable {E : Type*} [Fintype E]

variable {V : Type*} [Fintype V]

def cycleVoronoiCell (G : Network V E) : Set (Theorie.euclideanSpan G.intCycleLattice) :=
  intrinsicVoronoiCell G.intCycleLattice

def cutVoronoiCell (G : Network V E) : Set (Theorie.euclideanSpan G.intCutLattice) :=
  intrinsicVoronoiCell G.intCutLattice

end IntrinsicGraphVoronoi

section CycleVoronoiRelevance

open Theorie.Reseaux
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem cycle_relevant_iff_signedCircuit (G : Network V E)
    (x : G.intCycleLattice) :
    IsVoronoiRelevant (Theorie.intrinsicLattice G.intCycleLattice)
      (intrinsicVector G.intCycleLattice x) ↔ IsSignedCircuit G x.val := by
  constructor
  · intro hx
    have hn := ((intrinsicVector_relevant_iff_integral_gap G.intCycleLattice x).mp hx).1
    have hnval : x.val ≠ 0 := fun h => hn (Subtype.ext h)
    obtain ⟨ys, hne, _, hall⟩ :=
      D5_nonzero_conformal_circuit_decomposition G x.val x.property hnval
    cases ys with
    | nil => exact (hne rfl).elim
    | cons y ys =>
      obtain ⟨hym, hyc, hyconf⟩ := hall y List.mem_cons_self
      let z : G.intCycleLattice := ⟨y, hym⟩
      have hz : z ≠ 0 := by
        intro he
        exact (signedCircuit_ne_zero G hyc) (congrArg Subtype.val he)
      have heq := conformal_unit_eq_of_relevant G.intCycleLattice x z hx hz hyc.2.1 hyconf
      have hv : y = x.val := congrArg Subtype.val heq
      rw [← hv]
      exact hyc
  · intro hx
    have hn : x ≠ 0 := by
      intro he
      exact (signedCircuit_ne_zero G hx) (congrArg Subtype.val he)
    obtain ⟨_, hu, C, hC, hs⟩ := hx
    apply relevant_of_unit_minimal_support G.intCycleLattice x hn hu
    intro y hy hsub
    have hyn : y.val ≠ 0 := fun he => hy (Subtype.ext he)
    have hys : ∀ e ∉ C, y.val e = 0 := by
      intro e he
      by_contra hnz
      exact he ((hs e).mp (hsub e hnz))
    have hm := D3_circuit_support_minimal G hC y.val y.property hyn hys
    intro e he
    exact (hm e).mpr ((hs e).mp he)

theorem cycle_relevant_iff_realized_signedCircuit (G : Network V E)
    (v : Theorie.euclideanSpan G.intCycleLattice) :
    IsVoronoiRelevant (Theorie.intrinsicLattice G.intCycleLattice) v ↔
      ∃ x : G.intCycleLattice, IsSignedCircuit G x.val ∧
        intrinsicVector G.intCycleLattice x = v := by
  constructor
  · intro hv
    obtain ⟨x, rfl⟩ := intrinsicVector_surjective_on_lattice G.intCycleLattice v hv.1
    exact ⟨x, (cycle_relevant_iff_signedCircuit G x).mp hv, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (cycle_relevant_iff_signedCircuit G x).mpr hx

end CycleVoronoiRelevance


section CutVoronoiRelevance

open Theorie.Reseaux
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem cut_relevant_iff_signedBond (G : Network V E)
    (x : G.intCutLattice) :
    IsVoronoiRelevant (Theorie.intrinsicLattice G.intCutLattice)
      (intrinsicVector G.intCutLattice x) ↔ IsSignedBond G x.val := by
  constructor
  · intro hx
    have hn := ((intrinsicVector_relevant_iff_integral_gap G.intCutLattice x).mp hx).1
    have hnval : x.val ≠ 0 := fun h => hn (Subtype.ext h)
    obtain ⟨ys, hne, _, hall⟩ :=
      D6_nonzero_conformal_bond_decomposition G x.val x.property hnval
    cases ys with
    | nil => exact (hne rfl).elim
    | cons y ys =>
      obtain ⟨hym, hyb, hyconf⟩ := hall y List.mem_cons_self
      obtain ⟨S, hS, hye⟩ := hyb
      let z : G.intCutLattice := ⟨y, hym⟩
      have hz : z ≠ 0 := by
        intro he
        obtain ⟨e, heS⟩ := hS.1
        have hyzero : y = 0 := congrArg Subtype.val he
        have hszero : signedCut G S = 0 := hye.symm.trans hyzero
        exact (signedCut_ne_zero_iff G S e).mpr heS (congrFun hszero e)
      have hu : Theorie.UnitCoefficients y := by
        rw [hye]
        exact signedCut_values G S
      have heq := conformal_unit_eq_of_relevant G.intCutLattice x z hx hz hu hyconf
      have hv : y = x.val := congrArg Subtype.val heq
      exact ⟨S, hS, hv.symm.trans hye⟩
  · rintro ⟨S, hS, hxe⟩
    have hn : x ≠ 0 := by
      intro he
      obtain ⟨e, heS⟩ := hS.1
      have hxzero : x.val = 0 := congrArg Subtype.val he
      have hszero : signedCut G S = 0 := hxe.symm.trans hxzero
      exact (signedCut_ne_zero_iff G S e).mpr heS (congrFun hszero e)
    have hu : Theorie.UnitCoefficients x.val := by
      rw [hxe]
      exact signedCut_values G S
    apply relevant_of_unit_minimal_support G.intCutLattice x hn hu
    intro y hy hsub
    have hyn : y.val ≠ 0 := fun he => hy (Subtype.ext he)
    have hys : ∀ e, y.val e ≠ 0 → e ∈ G.cutEdges S := by
      intro e he
      apply (signedCut_ne_zero_iff G S e).mp
      rw [← hxe]
      exact hsub e he
    have hm := D4_bond_support_minimal G hS y.val y.property hyn hys
    intro e he
    apply (hm e).mpr
    apply (signedCut_ne_zero_iff G S e).mp
    rw [← hxe]
    exact he

theorem cut_relevant_iff_realized_signedBond (G : Network V E)
    (v : Theorie.euclideanSpan G.intCutLattice) :
    IsVoronoiRelevant (Theorie.intrinsicLattice G.intCutLattice) v ↔
      ∃ x : G.intCutLattice, IsSignedBond G x.val ∧
        intrinsicVector G.intCutLattice x = v := by
  constructor
  · intro hv
    obtain ⟨x, rfl⟩ := intrinsicVector_surjective_on_lattice G.intCutLattice v hv.1
    exact ⟨x, (cut_relevant_iff_signedBond G x).mp hv, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (cut_relevant_iff_signedBond G x).mpr hx

end CutVoronoiRelevance

end Theorie.Reseaux
