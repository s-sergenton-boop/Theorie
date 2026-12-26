import Graphes.GraphicLatticeReconstruction
import Graphes.WhitneyLatticeMetric
import Matroides.WhitneyTheorem
import Matroides.GraphicMatroidWhitney

/-!
# Metric characterization of graphic lattices

Coloop contraction, reduced graphic matroid isomorphisms and reconstruction of bridgeless and three-connected networks.
-/

noncomputable section

open scoped Matrix BigOperators Matroid


namespace Theorie.Reseaux

section RestrictedCycleLattice

variable {V E : Type*} [Fintype E]

/-- Restricting to edges containing the support preserves the incidence equations. -/
theorem incidence_mulVec_restrict_of_zero_outside
    (G : Network V E) (S : Finset E) (x : E → ℤ)
    (hx : ∀ e : E, e ∉ S → x e = 0) :
    (G.restrictEdges S).incidence ℤ *ᵥ (fun e : ↥S => x e.val) =
      G.incidence ℤ *ᵥ x := by
  funext v
  rw [G.incidence_restrictEdges S ℤ]
  change (∑ e : ↥S, G.incidence ℤ v e.val * x e.val) =
    ∑ e : E, G.incidence ℤ v e * x e
  apply integralSum_restrict_of_zero_outside S (fun e : E => G.incidence ℤ v e * x e)
  intro e he
  rw [hx e he, mul_zero]

/-- Restriction to a set containing the support preserves and reflects integral cycle membership. -/
theorem cycleLattice_restrict_mem_iff
    (G : Network V E) (S : Finset E) (x : E → ℤ)
    (hx : ∀ e : E, e ∉ S → x e = 0) :
    (fun e : ↥S => x e.val) ∈ (G.restrictEdges S).intCycleLattice ↔
      x ∈ G.intCycleLattice := by
  change (G.restrictEdges S).incidence ℤ *ᵥ (fun e : ↥S => x e.val) = 0 ↔
    G.incidence ℤ *ᵥ x = 0
  rw [incidence_mulVec_restrict_of_zero_outside G S x hx]

end RestrictedCycleLattice

end Theorie.Reseaux

namespace Theorie.Reseaux

section RestrictedCycleEquivalence

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Restriction to edges containing the support of every integral cycle is an integral linear
equivalence. -/
def cycleLattice_restrictEquiv
    (G : Network V E) (S : Finset E)
    (hS : ∀ (x : G.intCycleLattice) (e : E), e ∉ S → x.val e = 0) :
    G.intCycleLattice ≃ₗ[ℤ] (G.restrictEdges S).intCycleLattice where
  toFun x := ⟨fun e => x.val e.val,
    (cycleLattice_restrict_mem_iff G S x.val (hS x)).mpr x.property⟩
  invFun y := by
    let z : E → ℤ := fun e => if he : e ∈ S then y.val ⟨e, he⟩ else 0
    have hz : ∀ e : E, e ∉ S → z e = 0 := by
      intro e he
      simp [z, he]
    have hr : (fun e : ↥S => z e.val) = y.val := by
      funext e
      simp [z, e.property]
    refine ⟨z, (cycleLattice_restrict_mem_iff G S z hz).mp ?_⟩
    rw [hr]
    exact y.property
  left_inv x := by
    apply Subtype.ext
    funext e
    by_cases he : e ∈ S
    · simp [he]
    · simp [he, hS x e he]
  right_inv y := by
    apply Subtype.ext
    funext e
    simp [e.property]
  map_add' x y := by
    apply Subtype.ext
    rfl
  map_smul' k x := by
    apply Subtype.ext
    rfl

/-- The forward equivalence acts by coordinate restriction. -/
theorem cycleLattice_restrictEquiv_apply
    (G : Network V E) (S : Finset E)
    (hS : ∀ (x : G.intCycleLattice) (e : E), e ∉ S → x.val e = 0)
    (x : G.intCycleLattice) (e : ↥S) :
    (cycleLattice_restrictEquiv G S hS x).val e = x.val e.val := rfl

end RestrictedCycleEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux

section RestrictedCycleMetric

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Restriction to edges containing all integral cycle supports preserves the Euclidean inner
product. -/
theorem cycleLattice_restrictEquiv_inner
    (G : Network V E) (S : Finset E)
    (hS : ∀ (x : G.intCycleLattice) (e : E), e ∉ S → x.val e = 0)
    (x y : G.intCycleLattice) :
    inner ℝ (integralEmbedding (cycleLattice_restrictEquiv G S hS x).val)
      (integralEmbedding (cycleLattice_restrictEquiv G S hS y).val) =
      inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  rw [integralEmbedding_inner, integralEmbedding_inner]
  simp only [cycleLattice_restrictEquiv_apply]
  have hs : (∑ e : ↥S, x.val e.val * y.val e.val) =
      ∑ e : E, x.val e * y.val e := by
    apply integralSum_restrict_of_zero_outside S (fun e : E => x.val e * y.val e)
    intro e he
    rw [hS x e he, zero_mul]
  rw [hs]

end RestrictedCycleMetric

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleNonColoopReduction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The finite set of edge indices that are not coloops of the graphic matroid. -/
def cycleNonColoopEdges (G : Network V E) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => ¬ G.graphicMatroid.IsColoop e)

/-- Membership in the retained edge set is precisely the non-coloop condition. -/
theorem mem_cycleNonColoopEdges_iff (G : Network V E) (e : E) :
    e ∈ cycleNonColoopEdges G ↔ ¬ G.graphicMatroid.IsColoop e := by
  classical
  simp [cycleNonColoopEdges]

/-- Every integral cycle vanishes on the omitted coloop coordinates. -/
theorem cycle_zero_outside_nonColoopEdges
    (G : Network V E) (x : G.intCycleLattice) (e : E)
    (he : e ∉ cycleNonColoopEdges G) : x.val e = 0 := by
  classical
  have hc : G.graphicMatroid.IsColoop e := by
    by_contra hn
    exact he ((mem_cycleNonColoopEdges_iff G e).mpr hn)
  have hz := (cycleIntrinsicCoordinate_eq_zero_iff_isColoop G e).mpr hc
  have hv := congrArg (fun l : euclideanSpan G.intCycleLattice →ₗ[ℝ] ℝ =>
    l (integralIntrinsicEquiv G.intCycleLattice x).val) hz
  change (x.val e : ℝ) = 0 at hv
  exact_mod_cast hv

end CycleNonColoopReduction

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleNonColoopMetric

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Removing every coloop preserves the integral cycle lattice. -/
def cycleNonColoopEquiv (G : Network V E) :
    G.intCycleLattice ≃ₗ[ℤ] (G.restrictEdges (cycleNonColoopEdges G)).intCycleLattice :=
  cycleLattice_restrictEquiv G (cycleNonColoopEdges G)
    (cycle_zero_outside_nonColoopEdges G)

/-- Removing every coloop preserves the full unit Euclidean metric on integral cycles. -/
theorem cycleNonColoopEquiv_inner (G : Network V E)
    (x y : G.intCycleLattice) :
    inner ℝ (integralEmbedding (cycleNonColoopEquiv G x).val)
      (integralEmbedding (cycleNonColoopEquiv G y).val) =
      inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) :=
  cycleLattice_restrictEquiv_inner G (cycleNonColoopEdges G)
    (cycle_zero_outside_nonColoopEdges G) x y

end CycleNonColoopMetric

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleNonColoopMatroid

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The retained edge set is the complement of the graphic matroid coloops. -/
theorem coe_cycleNonColoopEdges (G : Network V E) :
    (cycleNonColoopEdges G : Set E) = Set.univ \ G.graphicMatroid.coloops := by
  ext e
  change e ∈ cycleNonColoopEdges G ↔ e ∈ Set.univ \ G.graphicMatroid.coloops
  rw [mem_cycleNonColoopEdges_iff]
  simp only [Set.mem_sdiff, Set.mem_univ, true_and]
  rfl

/-- Deleting all bridges gives a graphic representative of contraction by all coloops. -/
theorem cycleNonColoop_graphicMatroid_map (G : Network V E) :
    (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEmbedding
      (Function.Embedding.subtype _) = G.graphicMatroid ／ G.graphicMatroid.coloops := by
  rw [G.restrictEdges_graphicMatroid_map, coe_cycleNonColoopEdges]
  rw [Matroid.contract_eq_delete_of_subset_coloops (show G.graphicMatroid.coloops ⊆ G.graphicMatroid.coloops from Set.Subset.rfl)]
  rw [Matroid.delete_eq_restrict, G.graphicMatroid_ground]

end CycleNonColoopMatroid

end Theorie.Reseaux


namespace Theorie.Reseaux

section RestrictedGraphicCircuits

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Circuits of an edge-restricted network are exactly the original graphic circuits on retained
edges. -/
theorem restrictEdges_graphicCircuit_iff
    (G : Network V E) (S : Finset E) (C : Set ↥S) :
    (G.restrictEdges S).graphicMatroid.IsCircuit C ↔
      G.graphicMatroid.IsCircuit ((fun e : ↥S => e.val) '' C) := by
  classical
  have hC : C ⊆ (G.restrictEdges S).graphicMatroid.E := by
    rw [(G.restrictEdges S).graphicMatroid_ground]
    exact Set.subset_univ _
  have h := Theorie.Matroides.matroid_mapEmbedding_image_isCircuit_iff
    (G.restrictEdges S).graphicMatroid (Function.Embedding.subtype _) C hC
  rw [G.restrictEdges_graphicMatroid_map] at h
  have hS : (S : Set E) ⊆ G.graphicMatroid.E := by
    rw [G.graphicMatroid_ground]
    exact Set.subset_univ _
  rw [Matroid.restrict_isCircuit_iff hS] at h
  have hi : ((fun e : ↥S => e.val) '' C) ⊆ (S : Set E) := by
    rintro e ⟨j, _, rfl⟩
    exact j.property
  change (G.graphicMatroid.IsCircuit ((fun e : ↥S => e.val) '' C) ∧
    ((fun e : ↥S => e.val) '' C) ⊆ (S : Set E)) ↔
    (G.restrictEdges S).graphicMatroid.IsCircuit C at h
  exact h.symm.trans ⟨And.left, fun hc => ⟨hc, hi⟩⟩

end RestrictedGraphicCircuits

end Theorie.Reseaux

namespace Theorie.Reseaux

section NonColoopEdgeTypes

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The retained finite edge type is canonically equivalent to the subtype of non-coloops. -/
def cycleNonColoopEdgeEquiv (G : Network V E) :
    ↥(cycleNonColoopEdges G) ≃ {e : E // ¬ G.graphicMatroid.IsColoop e} where
  toFun e := ⟨e.val, (mem_cycleNonColoopEdges_iff G e.val).mp e.property⟩
  invFun e := ⟨e.val, (mem_cycleNonColoopEdges_iff G e.val).mpr e.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The canonical edge equivalence preserves the original edge index. -/
theorem cycleNonColoopEdgeEquiv_val (G : Network V E)
    (e : ↥(cycleNonColoopEdges G)) :
    (cycleNonColoopEdgeEquiv G e).val = e.val := rfl

/-- The inverse canonical edge equivalence preserves the original edge index. -/
theorem cycleNonColoopEdgeEquiv_symm_val (G : Network V E)
    (e : {e : E // ¬ G.graphicMatroid.IsColoop e}) :
    ((cycleNonColoopEdgeEquiv G).symm e).val = e.val := rfl

end NonColoopEdgeTypes

end Theorie.Reseaux

namespace Theorie.Reseaux

section ReducedEdgeTransport

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- A bijection of non-coloops induces a bijection of the retained finite edge types. -/
def cycleReducedEdgeEquiv (G : Network V E) (H : Network W F)
    (p : {e : E // ¬ G.graphicMatroid.IsColoop e} ≃
      {j : F // ¬ H.graphicMatroid.IsColoop j}) :
    ↥(cycleNonColoopEdges G) ≃ ↥(cycleNonColoopEdges H) :=
  (cycleNonColoopEdgeEquiv G).trans (p.trans (cycleNonColoopEdgeEquiv H).symm)

/-- The induced bijection preserves the edge correspondence supplied by reconstruction. -/
theorem cycleReducedEdgeEquiv_val (G : Network V E) (H : Network W F)
    (p : {e : E // ¬ G.graphicMatroid.IsColoop e} ≃
      {j : F // ¬ H.graphicMatroid.IsColoop j})
    (e : ↥(cycleNonColoopEdges G)) :
    (cycleReducedEdgeEquiv G H p e).val = (p (cycleNonColoopEdgeEquiv G e)).val := rfl

end ReducedEdgeTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section GraphicCircuitSupports

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Graphic matroid circuits are exactly the supports of integral signed circuits. -/
theorem graphicCircuit_iff_signedCircuitSupport
    (G : Network V E) (C : Set E) :
    G.graphicMatroid.IsCircuit C ↔
      ∃ x : G.intCycleLattice, IsSignedCircuit G x.val ∧
        ∀ e : E, x.val e ≠ 0 ↔ e ∈ C := by
  classical
  constructor
  · intro hc
    let D := C.toFinite.toFinset
    have hDset : (D : Set E) = C := Set.Finite.coe_toFinset _
    have hD : IsCircuit G D := by
      apply (G.graphicMatroid_isCircuit_iff D).mp
      rw [hDset]
      exact hc
    obtain ⟨e, he⟩ := hc.nonempty
    have heD : e ∈ D := by
      change e ∈ (D : Set E)
      rw [hDset]
      exact he
    obtain ⟨u, hu, _, hs⟩ := D3_exists_signed_circuit G hD heD
    refine ⟨⟨u, hu.1⟩, hu, ?_⟩
    intro j
    exact (hs j).trans (show j ∈ D ↔ j ∈ C by change j ∈ (D : Set E) ↔ j ∈ C; rw [hDset])
  · rintro ⟨x, hx, hs⟩
    obtain ⟨D, hD, hsupport⟩ := hx.2.2
    have hDC : (D : Set E) = C := by
      ext e
      exact (hsupport e).symm.trans (hs e)
    rw [← hDC]
    exact (G.graphicMatroid_isCircuit_iff D).mpr hD

end GraphicCircuitSupports

end Theorie.Reseaux

namespace Theorie.Reseaux

section ReducedCircuitSupports

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Circuits of the coloop-reduced network are the retained supports of original signed circuits. -/
theorem cycleReducedCircuit_iff_signedCircuitSupport
    (G : Network V E) (C : Set ↥(cycleNonColoopEdges G)) :
    (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.IsCircuit C ↔
      ∃ x : G.intCycleLattice, IsSignedCircuit G x.val ∧
        ∀ e : ↥(cycleNonColoopEdges G), x.val e.val ≠ 0 ↔ e ∈ C := by
  classical
  rw [restrictEdges_graphicCircuit_iff, graphicCircuit_iff_signedCircuitSupport]
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨x, hx, fun e => (hs e.val).trans ?_⟩
    constructor
    · rintro ⟨j, hj, hje⟩
      have he : j = e := Subtype.ext hje
      simpa only [he] using hj
    · intro he
      exact ⟨e, he, rfl⟩
  · rintro ⟨x, hx, hs⟩
    refine ⟨x, hx, ?_⟩
    intro e
    constructor
    · intro he
      have hm : e ∈ cycleNonColoopEdges G := by
        by_contra hn
        exact he (cycle_zero_outside_nonColoopEdges G x e hn)
      exact ⟨⟨e, hm⟩, (hs ⟨e, hm⟩).mp he, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hs j).mpr hj

end ReducedCircuitSupports

end Theorie.Reseaux

namespace Theorie.Reseaux

section ReducedMatroidTransport

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Preservation of signed circuits and their supports induces an isomorphism of the
coloop-reduced graphic matroids. -/
theorem cycleReducedMatroid_map_eq_of_signedSupport
    (G : Network V E) (H : Network W F)
    (f : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (p : {e : E // ¬ G.graphicMatroid.IsColoop e} ≃
      {j : F // ¬ H.graphicMatroid.IsColoop j})
    (hc : ∀ x : G.intCycleLattice, IsSignedCircuit H (f x).val ↔ IsSignedCircuit G x.val)
    (hs : ∀ (x : G.intCycleLattice) e, (f x).val (p e).val ≠ 0 ↔ x.val e.val ≠ 0) :
    (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEquiv
      (cycleReducedEdgeEquiv G H p) =
      (H.restrictEdges (cycleNonColoopEdges H)).graphicMatroid := by
  classical
  let q := cycleReducedEdgeEquiv G H p
  have hq (x : G.intCycleLattice) (e : ↥(cycleNonColoopEdges G)) :
      (f x).val (q e).val ≠ 0 ↔ x.val e.val ≠ 0 := by
    exact hs x (cycleNonColoopEdgeEquiv G e)
  change (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEquiv q = _
  apply ((G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid_map_eq_iff_circuit
    (H.restrictEdges (cycleNonColoopEdges H)) q).mpr
  intro C
  rw [cycleReducedCircuit_iff_signedCircuitSupport, cycleReducedCircuit_iff_signedCircuitSupport]
  constructor
  · rintro ⟨x, hx, hxS⟩
    refine ⟨f x, (hc x).mpr hx, ?_⟩
    intro j
    obtain ⟨e, rfl⟩ := q.surjective j
    refine (hq x e).trans ((hxS e).trans ?_)
    constructor
    · intro he
      exact ⟨e, he, rfl⟩
    · rintro ⟨i, hi, hie⟩
      have h := q.injective hie
      simpa only [h] using hi
  · rintro ⟨y, hy, hyS⟩
    obtain ⟨x, rfl⟩ := f.surjective y
    refine ⟨x, (hc x).mp hy, ?_⟩
    intro e
    refine (hq x e).symm.trans ((hyS (q e)).trans ?_)
    constructor
    · rintro ⟨i, hi, hie⟩
      have h := q.injective hie
      simpa only [h] using hi
    · intro he
      exact ⟨e, he, rfl⟩

end ReducedMatroidTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleMetricReconstruction

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- An integral cycle lattice isometry determines the graphic matroid after removal of all
coloops. -/
theorem cycleLattice_isometry_implies_reducedMatroid_iso
    (G : Network V E) (H : Network W F)
    (f : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hf : ∀ x y : G.intCycleLattice,
      inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
        inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) :
    ∃ q : ↥(cycleNonColoopEdges G) ≃ ↥(cycleNonColoopEdges H),
      (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEquiv q =
        (H.restrictEdges (cycleNonColoopEdges H)).graphicMatroid := by
  obtain ⟨_, g, p, _, _, _, hc, hs⟩ :=
    cycleIntrinsicLattice_reconstruction G H (integralEquiv_toIntrinsic f)
      (integralEquiv_toIntrinsic_inner f hf)
  exact ⟨cycleReducedEdgeEquiv G H p,
    cycleReducedMatroid_map_eq_of_signedSupport G H g p hc hs⟩

end CycleMetricReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyVertexReduction

variable {V E : Type*}

/-- After removal of isolated vertices, every remaining vertex is incident to an edge. -/
theorem whitneyRemoveIsolated_everyVertex_incident (G : Network V E)
    (v : {a : V // ¬ whitneyIsolated G a}) :
    ∃ e : E, (whitneyRemoveIsolated G).tail e = v ∨
      (whitneyRemoveIsolated G).head e = v := by
  classical
  by_contra h
  apply whitneyRemoveIsolated_not_isolated G v
  intro e
  constructor
  · intro he
    exact h ⟨e, Or.inl he⟩
  · intro he
    exact h ⟨e, Or.inr he⟩

end WhitneyVertexReduction

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyCycleMetricConsequence

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Graphic matroid isomorphism implies integral cycle lattice isometry, including networks with
isolated vertices. -/
theorem graphicMatroid_iso_implies_cycleLattice_isometry
    (G : Network V E) (H : Network W F) (q : E ≃ F)
    (hq : G.graphicMatroid.mapEquiv q = H.graphicMatroid) :
    ∃ f : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice,
      ∀ x y : G.intCycleLattice,
        inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  classical
  have hm : (whitneyRemoveIsolated G).graphicMatroid.mapEquiv q =
      (whitneyRemoveIsolated H).graphicMatroid := by
    rw [whitneyRemoveIsolated_matroid, whitneyRemoveIsolated_matroid]
    exact hq
  have hw := (whitney_twoIsomorphism_theorem
    (whitneyRemoveIsolated G) (whitneyRemoveIsolated H) q
    (whitneyRemoveIsolated_everyVertex_incident G)
    (whitneyRemoveIsolated_everyVertex_incident H)).mp hm
  obtain ⟨C, _, hC, _⟩ := whitneyTwoIsomorphic_lattice_isometries
    (whitneyRemoveIsolated G) (whitneyRemoveIsolated H) q hw
  have hex : ∃ f : (whitneyRemoveIsolated G).intCycleLattice ≃ₗ[ℤ]
      (whitneyRemoveIsolated H).intCycleLattice,
      ∀ x y : (whitneyRemoveIsolated G).intCycleLattice,
        inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := ⟨C, hC⟩
  rw [whitneyRemoveIsolated_cycleLattice_eq G,
    whitneyRemoveIsolated_cycleLattice_eq H] at hex
  exact hex

end WhitneyCycleMetricConsequence

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleMetricConverse

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Isomorphic coloop-reduced graphic matroids induce isometric integral cycle lattices. -/
theorem cycleReducedMatroid_iso_implies_lattice_isometry
    (G : Network V E) (H : Network W F)
    (q : ↥(cycleNonColoopEdges G) ≃ ↥(cycleNonColoopEdges H))
    (hq : (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEquiv q =
      (H.restrictEdges (cycleNonColoopEdges H)).graphicMatroid) :
    ∃ f : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice,
      ∀ x y : G.intCycleLattice,
        inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  obtain ⟨g, hg⟩ := graphicMatroid_iso_implies_cycleLattice_isometry
    (G.restrictEdges (cycleNonColoopEdges G))
    (H.restrictEdges (cycleNonColoopEdges H)) q hq
  let a := cycleNonColoopEquiv G
  let b := cycleNonColoopEquiv H
  refine ⟨a.trans (g.trans b.symm), ?_⟩
  intro x y
  simp only [LinearEquiv.trans_apply]
  calc
    inner ℝ (integralEmbedding (b.symm (g (a x))).val)
        (integralEmbedding (b.symm (g (a y))).val) =
      inner ℝ (integralEmbedding (g (a x)).val)
        (integralEmbedding (g (a y)).val) := by
          have hb := cycleNonColoopEquiv_inner H
            (b.symm (g (a x))) (b.symm (g (a y)))
          change inner ℝ (integralEmbedding (b (b.symm (g (a x)))).val)
            (integralEmbedding (b (b.symm (g (a y)))).val) = _ at hb
          simpa only [LinearEquiv.apply_symm_apply] using hb.symm
    _ = inner ℝ (integralEmbedding (a x).val)
          (integralEmbedding (a y).val) := hg (a x) (a y)
    _ = inner ℝ (integralEmbedding x.val)
          (integralEmbedding y.val) := cycleNonColoopEquiv_inner G x y

end CycleMetricConverse

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleMetricEquivalence

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Integral cycle lattices are isometric exactly when the coloop-reduced graphic matroids are
isomorphic. -/
theorem cycleLattice_isometry_iff_reducedMatroid_iso
    (G : Network V E) (H : Network W F) :
    (∃ f : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice,
      ∀ x y : G.intCycleLattice,
        inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) ↔
    (∃ q : ↥(cycleNonColoopEdges G) ≃ ↥(cycleNonColoopEdges H),
      (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEquiv q =
        (H.restrictEdges (cycleNonColoopEdges H)).graphicMatroid) := by
  constructor
  · rintro ⟨f, hf⟩
    exact cycleLattice_isometry_implies_reducedMatroid_iso G H f hf
  · rintro ⟨q, hq⟩
    exact cycleReducedMatroid_iso_implies_lattice_isometry G H q hq

/-- The reduced graphic matroids used in the metric equivalence realize the contractions of all
coloops. -/
theorem cycleLattice_reducedMatroid_contraction_identification
    (G : Network V E) (H : Network W F) :
    ((G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEmbedding
      (Function.Embedding.subtype _) = G.graphicMatroid ／ G.graphicMatroid.coloops) ∧
    ((H.restrictEdges (cycleNonColoopEdges H)).graphicMatroid.mapEmbedding
      (Function.Embedding.subtype _) = H.graphicMatroid ／ H.graphicMatroid.coloops) :=
  ⟨cycleNonColoop_graphicMatroid_map G, cycleNonColoop_graphicMatroid_map H⟩

end CycleMetricEquivalence

end Theorie.Reseaux
namespace Theorie.Reseaux

section BridgelessCycleReconstruction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- In a network without coloops every edge belongs to the retained edge set. -/
def cycleNonColoopEdges_equiv_of_noColoops (G : Network V E)
    (hb : ∀ e : E, ¬ G.graphicMatroid.IsColoop e) : ↥(cycleNonColoopEdges G) ≃ E where
  toFun := Subtype.val
  invFun e := ⟨e, by
    classical
    simp [cycleNonColoopEdges, hb e]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- The reduced graphic matroid of a network without coloops maps back to its full graphic
matroid. -/
theorem cycleNonColoopEdges_equiv_matroid (G : Network V E)
    (hb : ∀ e : E, ¬ G.graphicMatroid.IsColoop e) :
    (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEquiv
      (cycleNonColoopEdges_equiv_of_noColoops G hb) = G.graphicMatroid := by
  classical
  change (G.restrictEdges (cycleNonColoopEdges G)).graphicMatroid.mapEmbedding
    (Function.Embedding.subtype _) = G.graphicMatroid
  rw [cycleNonColoop_graphicMatroid_map]
  have he : G.graphicMatroid.coloops = ∅ := by
    ext e
    change G.graphicMatroid.IsColoop e ↔ e ∈ (∅ : Set E)
    simp only [Set.mem_empty_iff_false, iff_false]
    exact hb e
  rw [he, Matroid.contract_empty]

end BridgelessCycleReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section BridgelessCycleMatroidReconstruction

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Isometric integral cycle lattices of networks without coloops determine their full graphic
matroids. -/
theorem cycleLattice_isometry_implies_bridgelessMatroid_iso
    (G : Network V E) (H : Network W F)
    (hbG : ∀ e : E, ¬ G.graphicMatroid.IsColoop e)
    (hbH : ∀ j : F, ¬ H.graphicMatroid.IsColoop j)
    (f : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hf : ∀ x y : G.intCycleLattice,
      inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
        inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) :
    ∃ q : E ≃ F, G.graphicMatroid.mapEquiv q = H.graphicMatroid := by
  classical
  obtain ⟨p, hp⟩ := (cycleLattice_isometry_iff_reducedMatroid_iso G H).mp ⟨f, hf⟩
  let a := cycleNonColoopEdges_equiv_of_noColoops G hbG
  let b := cycleNonColoopEdges_equiv_of_noColoops H hbH
  let q := a.symm.trans (p.trans b)
  have ha := cycleNonColoopEdges_equiv_matroid G hbG
  have hb := cycleNonColoopEdges_equiv_matroid H hbH
  refine ⟨q, ?_⟩
  apply (G.graphicMatroid_map_eq_iff_circuit H q).mpr
  intro C
  let D := a.symm '' C
  have hD : a '' D = C := by simp [D, Set.image_image]
  have hqD : b '' (p '' D) = q '' C := by
    simp only [D, Set.image_image]
    rfl
  have h1 := (Network.graphicMatroid_map_eq_iff_circuit
    (G.restrictEdges (cycleNonColoopEdges G)) G a).mp ha D
  have h2 := (Network.graphicMatroid_map_eq_iff_circuit
    (G.restrictEdges (cycleNonColoopEdges G)) (H.restrictEdges (cycleNonColoopEdges H)) p).mp hp D
  have h3 := (Network.graphicMatroid_map_eq_iff_circuit
    (H.restrictEdges (cycleNonColoopEdges H)) H b).mp hb (p '' D)
  rw [hD] at h1
  rw [hqD] at h3
  exact h1.symm.trans (h2.trans h3)

end BridgelessCycleMatroidReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section ThreeConnectedNoColoops

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A loopless network with three-connected simple support has no coloops. -/
theorem threeConnected_noColoops (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3) :
    ∀ e : E, ¬ G.graphicMatroid.IsColoop e := by
  classical
  intro e he
  have hs : G.graphicMatroid.IsCocircuit ({e} : Set E) :=
    Matroid.singleton_isCocircuit.mpr he
  have hstar (v : V) (hv : e ∈ whitneyVertexStar G v) :
      whitneyVertexStar G v = {e} := by
    have hC := whitney_threeConnected_vertexStar_isCocircuit G hl hc v
    have hsub : ({e} : Set E) ⊆ (whitneyVertexStar G v : Set E) :=
      Set.singleton_subset_iff.mpr hv
    have h1 : G.graphicMatroid✶.IsCircuit ({e} : Set E) := hs
    have h2 : G.graphicMatroid✶.IsCircuit (whitneyVertexStar G v : Set E) := hC
    have heq := h1.eq_of_subset_isCircuit h2 hsub
    ext j
    have hj := Set.ext_iff.mp heq j
    simpa using hj.symm
  have ht := hstar (G.tail e)
    ((whitney_mem_vertexStar_iff G hl (G.tail e) e).mpr (Or.inl rfl))
  have hh := hstar (G.head e)
    ((whitney_mem_vertexStar_iff G hl (G.head e) e).mpr (Or.inr rfl))
  exact hl e (whitney_threeConnected_vertexStar_injective G hl hc (ht.trans hh.symm))

end ThreeConnectedNoColoops

end Theorie.Reseaux

namespace Theorie.Reseaux

section CycleThreeConnectedReconstruction

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Integral cycle lattice isometry reconstructs unoriented indexed edge incidences under
unilateral three-connectivity and absence of target coloops. -/
theorem cycleLattice_isometry_threeConnected_reconstruction
    (G : Network V E) (H : Network W F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hbH : ∀ j : F, ¬ H.graphicMatroid.IsColoop j)
    (hiH : ∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (f : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hf : ∀ x y : G.intCycleLattice,
      inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
        inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) :
    ∃ (q : E ≃ F) (p : V ≃ W), ∀ e : E,
      (p (G.tail e) = H.tail (q e) ∧ p (G.head e) = H.head (q e)) ∨
      (p (G.tail e) = H.head (q e) ∧ p (G.head e) = H.tail (q e)) := by
  have hbG := threeConnected_noColoops G hlG hcG
  obtain ⟨q, hq⟩ := cycleLattice_isometry_implies_bridgelessMatroid_iso G H hbG hbH f hf
  obtain ⟨p, hp⟩ := (whitney_threeConnected_unilateral_specialization
    G H q hlG hiH hcG).mp hq
  exact ⟨q, p, hp⟩

end CycleThreeConnectedReconstruction

end Theorie.Reseaux
