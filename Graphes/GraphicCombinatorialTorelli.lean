import Graphes.GraphicCycleContraction
import Fondations.MetricIsometryNormalization

/-! # Combinatorial Torelli theorem for graphic Albanese tori -/

noncomputable section

open scoped Matroid

namespace Theorie.Reseaux


section CombinatorialTorelli

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- H1: cyclic equivalence induces an origin-preserving Albanese isometry. -/
theorem albanese_of_graphicMatroid_iso
    (G : Network V E) (H : Network W F) (q : E ≃ F)
    (hq : G.graphicMatroid.mapEquiv q = H.graphicMatroid) :
    ∃ f : Albanese G ≃ᵢ Albanese H, f 0 = 0 := by
  exact (albanese_isometry_iff_cycle_lattice_isometry G H).mpr
    (graphicMatroid_iso_implies_cycleLattice_isometry G H q hq)

/-- H1: Whitney two-isomorphism induces an Albanese isometry. -/
theorem albanese_of_whitneyTwoIsomorphic
    (G : Network V E) (H : Network W F) (q : E ≃ F)
    (hq : WhitneyTwoIsomorphic G H q) :
    ∃ f : Albanese G ≃ᵢ Albanese H, f 0 = 0 := by
  exact albanese_of_graphicMatroid_iso G H q
    (whitneyTwoIsomorphic_matroid hq)

/-- H1: cyclic equivalence after coloop reduction suffices. -/
theorem albanese_of_reducedMatroid_iso
    (G : Network V E) (H : Network W F)
    (q : ↥(cycleNonColoopEdges G) ≃ ↥(cycleNonColoopEdges H))
    (hq : (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEquiv q =
      (H.restrictEdges (cycleNonColoopEdges H)).graphicMatroid) :
    ∃ f : Albanese G ≃ᵢ Albanese H, f 0 = 0 := by
  exact (albanese_isometry_iff_cycle_lattice_isometry G H).mpr
    (cycleReducedMatroid_iso_implies_lattice_isometry G H q hq)

/-- H3: combinatorial Torelli, including networks with bridges. -/
theorem combinatorial_torelli
    (G : Network V E) (H : Network W F) :
    (∃ f : Albanese G ≃ᵢ Albanese H, f 0 = 0) ↔
    (∃ q : ↥(cycleNonColoopEdges G) ≃ ↥(cycleNonColoopEdges H),
      (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEquiv q =
        (H.restrictEdges (cycleNonColoopEdges H)).graphicMatroid) :=
  (albanese_isometry_iff_cycle_lattice_isometry G H).trans
    (cycleLattice_isometry_iff_reducedMatroid_iso G H)

/-- H3: for bridgeless networks, the full graphic matroid is recovered. -/
theorem combinatorial_torelli_bridgeless
    (G : Network V E) (H : Network W F)
    (hbG : ∀ e : E, ¬ IsBridge G e)
    (hbH : ∀ e : F, ¬ IsBridge H e) :
    (∃ f : Albanese G ≃ᵢ Albanese H, f 0 = 0) ↔
    (∃ q : E ≃ F, G.graphicMatroid.mapEquiv q = H.graphicMatroid) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (albanese_isometry_iff_cycle_lattice_isometry G H).mp h
    exact cycleLattice_isometry_implies_bridgelessMatroid_iso G H
      (fun e he => hbG e ((bridge_iff_coloop G e).mpr he))
      (fun e he => hbH e ((bridge_iff_coloop H e).mpr he)) f hf
  · rintro ⟨q, hq⟩
    exact albanese_of_graphicMatroid_iso G H q hq

end CombinatorialTorelli



end Theorie.Reseaux

namespace Theorie.Reseaux

section CombinatorialFinalForms

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- H1: direct formulation by preservation of graphical circuits. -/
theorem albanese_of_cyclic_equivalence
    (G : Network V E) (H : Network W F) (q : E ≃ F)
    (hq : ∀ C : Finset E, IsCircuit G C ↔ IsCircuit H (C.map q.toEmbedding)) :
    ∃ f : Albanese G ≃ᵢ Albanese H, f 0 = 0 := by
  apply albanese_of_graphicMatroid_iso G H q
  exact (G.graphicMatroid_map_eq_iff_historical_circuit H q).mpr hq

omit [Fintype V] [DecidableEq E] [Fintype W] [DecidableEq F] in
/-- Translation removes the origin constraint without changing the metric. -/
theorem albanese_isometry_exists_zero_iff
    (G : Network V E) (H : Network W F) :
    Nonempty (Albanese G ≃ᵢ Albanese H) ↔
      ∃ f : Albanese G ≃ᵢ Albanese H, f 0 = 0 :=
  Theorie.isometryEquiv_exists_zero_iff

/-- H3: unpointed combinatorial Torelli, including bridges. -/
theorem combinatorial_torelli_unpointed
    (G : Network V E) (H : Network W F) :
    Nonempty (Albanese G ≃ᵢ Albanese H) ↔
    (∃ q : ↥(cycleNonColoopEdges G) ≃ ↥(cycleNonColoopEdges H),
      (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEquiv q =
        (H.restrictEdges (cycleNonColoopEdges H)).graphicMatroid) :=
  (albanese_isometry_exists_zero_iff G H).trans (combinatorial_torelli G H)

end CombinatorialFinalForms

end Theorie.Reseaux
