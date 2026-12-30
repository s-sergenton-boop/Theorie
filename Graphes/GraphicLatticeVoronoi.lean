import Fondations.IntegralLatticeVoronoi
import Graphes.GraphicLatticeIndecomposability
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
  refine relevant_iff_of_conformal_extraction G.intCycleLattice (IsSignedCircuit G) ?_ ?_ x
  · intro y _ hy
    exact ⟨hy.2.1, F3_signedCircuit_indecomposable G y hy⟩
  · intro z hz hn
    obtain ⟨u, hu, hc⟩ := intCycle_exists_conformal_circuit G z hz hn
    exact ⟨u, hu.1, hu, hc⟩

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
  refine relevant_iff_of_conformal_extraction G.intCutLattice (IsSignedBond G) ?_ ?_ x
  · intro y _ hy
    refine ⟨?_, F3_signedBond_indecomposable G y hy⟩
    obtain ⟨S, _, rfl⟩ := hy
    exact signedCut_values G S
  · intro z hz hn
    obtain ⟨S, hS, hc⟩ := intCut_exists_conformal_bond G z hz hn
    exact ⟨signedCut G S, signedCut_mem_intCutLattice G S, ⟨S, hS, rfl⟩, hc⟩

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
