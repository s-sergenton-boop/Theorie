import Graphes.CographicLatticeReconstruction
import Matroides.GraphicLatticeMetric

/-!
# Metric characterization of cographic lattices

Loop deletion, reduced dual matroid isomorphisms and reconstruction of loopless and three-connected networks.
-/

noncomputable section

open scoped Matrix BigOperators Matroid

namespace Theorie.Reseaux

section CutNonLoopReduction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The retained edges of the cut lattice reconstruction are the non-loop edges. -/
def cutNonLoopEdges (G : Network V E) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => ¬ G.graphicMatroid.IsLoop e)

theorem mem_cutNonLoopEdges_iff (G : Network V E) (e : E) :
    e ∈ cutNonLoopEdges G ↔ ¬ G.graphicMatroid.IsLoop e := by
  classical
  simp [cutNonLoopEdges]

theorem coe_cutNonLoopEdges (G : Network V E) :
    (cutNonLoopEdges G : Set E) = Set.univ \ G.graphicMatroid.loops := by
  ext e
  change e ∈ cutNonLoopEdges G ↔ e ∈ Set.univ \ G.graphicMatroid.loops
  rw [mem_cutNonLoopEdges_iff]
  change (¬ G.graphicMatroid.IsLoop e) ↔ (e ∈ Set.univ ∧ ¬ G.graphicMatroid.IsLoop e)
  simp

/-- Restricting the graph to its non-loop edges realizes deletion of all matroid loops. -/
theorem cutNonLoop_graphicMatroid_map (G : Network V E) :
    (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid.mapEmbedding
      (Function.Embedding.subtype _) = G.graphicMatroid ＼ G.graphicMatroid.loops := by
  rw [G.restrictEdges_graphicMatroid_map, coe_cutNonLoopEdges]
  rw [Matroid.delete_eq_restrict, G.graphicMatroid_ground]

omit [Fintype E] in
/-- The dual of loop deletion is deletion of the corresponding dual coloops. -/
theorem cutNonLoop_dual_reduction (G : Network V E) :
    (G.graphicMatroid ＼ G.graphicMatroid.loops)✶ =
      G.graphicMatroid✶ ＼ G.graphicMatroid.loops := by
  rw [Matroid.dual_delete]
  apply Matroid.contract_eq_delete_of_subset_coloops
  intro e he
  change G.graphicMatroid✶.IsColoop e
  exact Matroid.dual_isColoop_iff_isLoop.mpr he

end CutNonLoopReduction

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutReducedDualCircuits

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Dual circuits of the loop-deleted network are precisely the original dual circuits on
retained edges. -/
theorem cutNonLoop_dualCircuit_iff
    (G : Network V E) (C : Set ↥(cutNonLoopEdges G)) :
    (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid✶.IsCircuit C ↔
      G.graphicMatroid✶.IsCircuit ((fun e : ↥(cutNonLoopEdges G) => e.val) '' C) := by
  classical
  let N := (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid
  let i : ↥(cutNonLoopEdges G) ↪ E := Function.Embedding.subtype _
  have hC : C ⊆ N✶.E := by
    rw [Matroid.dual_ground]
    change C ⊆ (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid.E
    rw [(G.restrictEdges (cutNonLoopEdges G)).graphicMatroid_ground]
    exact Set.subset_univ _
  have hd : N✶.mapEmbedding i = G.graphicMatroid✶ ＼ G.graphicMatroid.loops := by
    calc
      N✶.mapEmbedding i = (N.mapEmbedding i)✶ := by
        simp only [Matroid.mapEmbedding, Matroid.map_dual]
      _ = (G.graphicMatroid ＼ G.graphicMatroid.loops)✶ := by
        rw [show N.mapEmbedding i = G.graphicMatroid ＼ G.graphicMatroid.loops from cutNonLoop_graphicMatroid_map G]
      _ = G.graphicMatroid✶ ＼ G.graphicMatroid.loops := cutNonLoop_dual_reduction G
  have h := Theorie.Matroides.matroid_mapEmbedding_image_isCircuit_iff N✶ i C hC
  rw [hd, Matroid.delete_isCircuit_iff] at h
  have hi : Disjoint (Set.image i C) G.graphicMatroid.loops := by
    apply Set.disjoint_left.mpr
    rintro e ⟨j, _, rfl⟩ he
    exact (mem_cutNonLoopEdges_iff G j.val).mp j.property he
  exact h.symm.trans ⟨And.left, fun hc => ⟨hc, hi⟩⟩

end CutReducedDualCircuits

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutDualCircuitSupport

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Circuits of the graphic dual are exactly the supports of integral signed bonds. -/
theorem cutDualCircuit_iff_signedBondSupport
    (G : Network V E) (C : Set E) :
    G.graphicMatroid✶.IsCircuit C ↔
      ∃ x : G.intCutLattice, IsSignedBond G x.val ∧
        (∀ e : E, x.val e ≠ 0 ↔ e ∈ C) := by
  classical
  let B : Finset E := C.toFinset
  have hB : (B : Set E) = C := by
    simp [B]
  rw [← hB, G.graphicMatroid_dual_isCircuit_iff]
  exact cutBond_iff_signedBondSupport G B

end CutDualCircuitSupport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutReducedDualSupport

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Integral cuts vanish on all omitted loop coordinates. -/
theorem cut_zero_outside_nonLoopEdges
    (G : Network V E) (x : G.intCutLattice) (e : E)
    (he : e ∉ cutNonLoopEdges G) : x.val e = 0 := by
  classical
  have hl : G.graphicMatroid.IsLoop e := by
    by_contra hn
    exact he ((mem_cutNonLoopEdges_iff G e).mpr hn)
  have hv := (G.graphicMatroid_isLoop_iff e).mp hl
  obtain ⟨p, hp⟩ := x.property
  change (G.incidence ℤ)ᵀ *ᵥ p = x.val at hp
  rw [← hp, G.transpose_incidence_mulVec, hv, sub_self]

/-- Reduced dual circuits are precisely the restricted supports of original signed bonds. -/
theorem cutReducedDualCircuit_iff_signedBondSupport
    (G : Network V E) (C : Set ↥(cutNonLoopEdges G)) :
    (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid✶.IsCircuit C ↔
      ∃ x : G.intCutLattice, IsSignedBond G x.val ∧
        (∀ e : ↥(cutNonLoopEdges G), x.val e.val ≠ 0 ↔ e ∈ C) := by
  classical
  rw [cutNonLoop_dualCircuit_iff, cutDualCircuit_iff_signedBondSupport]
  constructor
  · rintro ⟨x, hx, hs⟩
    refine ⟨x, hx, ?_⟩
    intro e
    rw [hs]
    constructor
    · rintro ⟨j, hj, he⟩
      have hje : j = e := Subtype.ext he
      simpa only [hje] using hj
    · intro he
      exact ⟨e, he, rfl⟩
  · rintro ⟨x, hx, hs⟩
    refine ⟨x, hx, ?_⟩
    intro e
    constructor
    · intro hn
      have he : e ∈ cutNonLoopEdges G := by
        by_contra h
        exact hn (cut_zero_outside_nonLoopEdges G x e h)
      exact ⟨⟨e, he⟩, (hs ⟨e, he⟩).mp hn, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hs j).mpr hj

end CutReducedDualSupport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutReducedDualCircuitTransport

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Signed bond support transport induces circuit transport between the reduced graphic duals. -/
theorem cutReducedDualCircuit_transport_iff
    (G : Network V E) (H : Network W F)
    (f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice)
    (q : ↥(cutNonLoopEdges G) ≃ ↥(cutNonLoopEdges H))
    (hc : ∀ x : G.intCutLattice, IsSignedBond H (f x).val ↔ IsSignedBond G x.val)
    (hs : ∀ x : G.intCutLattice, IsSignedBond G x.val →
      ∀ e : ↥(cutNonLoopEdges G), (f x).val (q e).val ≠ 0 ↔ x.val e.val ≠ 0)
    (C : Set ↥(cutNonLoopEdges G)) :
    (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid✶.IsCircuit C ↔
      (H.restrictEdges (cutNonLoopEdges H)).graphicMatroid✶.IsCircuit (q '' C) := by
  rw [cutReducedDualCircuit_iff_signedBondSupport, cutReducedDualCircuit_iff_signedBondSupport]
  constructor
  · rintro ⟨x, hx, hC⟩
    refine ⟨f x, (hc x).mpr hx, ?_⟩
    intro j
    obtain ⟨e, rfl⟩ := q.surjective j
    rw [hs x hx e, hC e]
    constructor
    · intro he
      exact ⟨e, he, rfl⟩
    · rintro ⟨i, hi, he⟩
      have hie : i = e := q.injective he
      simpa only [hie] using hi
  · rintro ⟨y, hy, hC⟩
    obtain ⟨x, rfl⟩ := f.surjective y
    have hx := (hc x).mp hy
    refine ⟨x, hx, ?_⟩
    intro e
    rw [← hs x hx e, hC (q e)]
    constructor
    · rintro ⟨i, hi, he⟩
      have hie : i = e := q.injective he
      simpa only [hie] using hi
    · intro he
      exact ⟨e, he, rfl⟩

end CutReducedDualCircuitTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutReducedMatroidReconstruction

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Transport of reduced dual circuits determines the reduced graphic matroid. -/
theorem cutReducedMatroid_iso_of_dualCircuit_transport
    (G : Network V E) (H : Network W F)
    (q : ↥(cutNonLoopEdges G) ≃ ↥(cutNonLoopEdges H))
    (hc : ∀ C : Set ↥(cutNonLoopEdges G),
      (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid✶.IsCircuit C ↔
        (H.restrictEdges (cutNonLoopEdges H)).graphicMatroid✶.IsCircuit (q '' C)) :
    (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid.mapEquiv q =
      (H.restrictEdges (cutNonLoopEdges H)).graphicMatroid := by
  classical
  let M := (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid
  let N := (H.restrictEdges (cutNonLoopEdges H)).graphicMatroid
  have hM : M✶.E = Set.univ := by
    rw [Matroid.dual_ground]
    exact (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid_ground
  have hN : N✶.E = Set.univ := by
    rw [Matroid.dual_ground]
    exact (H.restrictEdges (cutNonLoopEdges H)).graphicMatroid_ground
  have hd : M✶.mapEquiv q = N✶ := by
    apply Matroid.ext_isCircuit
    · rw [Matroid.mapEquiv_ground_eq, hM, hN, Set.image_univ]
      exact q.surjective.range_eq
    · intro C hC
      let D := q.symm '' C
      have hD : D ⊆ M✶.E := by
        rw [hM]
        exact Set.subset_univ _
      have hDC : q '' D = C := by
        simp [D, Set.image_image]
      have ht := Theorie.Matroides.matroid_mapEmbedding_image_isCircuit_iff M✶ q.toEmbedding D hD
      change (M✶.mapEquiv q).IsCircuit (q '' D) ↔ M✶.IsCircuit D at ht
      have hh := ht.trans (hc D)
      rw [hDC] at hh
      exact hh
  change M.mapEquiv q = N
  have h := congrArg Matroid.dual hd
  simpa only [Matroid.mapEquiv_eq_map, Matroid.map_dual, Matroid.dual_dual] using h

end CutReducedMatroidReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutLatticeDirectReconstruction

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- An integral cut lattice isometry determines the graphic matroid after loop deletion. -/
theorem cutLattice_isometry_implies_reducedMatroid_iso
    (G : Network V E) (H : Network W F)
    (g : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice)
    (hg : ∀ x y : G.intCutLattice,
      inner ℝ (integralEmbedding (g x).val) (integralEmbedding (g y).val) =
        inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) :
    ∃ q : ↥(cutNonLoopEdges G) ≃ ↥(cutNonLoopEdges H),
      (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid.mapEquiv q =
        (H.restrictEdges (cutNonLoopEdges H)).graphicMatroid := by
  classical
  obtain ⟨T, f, p, hT, hf, hp, hc, hs⟩ :=
    cutIntrinsicLattice_reconstruction G H (integralEquiv_toIntrinsic g)
      (integralEquiv_toIntrinsic_inner g hg)
  let a : ↥(cutNonLoopEdges G) ≃ {e : E // ¬ G.graphicMatroid.IsLoop e} :=
    { toFun := fun e => ⟨e.val, (mem_cutNonLoopEdges_iff G e.val).mp e.property⟩
      invFun := fun e => ⟨e.val, (mem_cutNonLoopEdges_iff G e.val).mpr e.property⟩
      left_inv := fun e => Subtype.ext rfl
      right_inv := fun e => Subtype.ext rfl }
  let b : ↥(cutNonLoopEdges H) ≃ {j : F // ¬ H.graphicMatroid.IsLoop j} :=
    { toFun := fun j => ⟨j.val, (mem_cutNonLoopEdges_iff H j.val).mp j.property⟩
      invFun := fun j => ⟨j.val, (mem_cutNonLoopEdges_iff H j.val).mpr j.property⟩
      left_inv := fun j => Subtype.ext rfl
      right_inv := fun j => Subtype.ext rfl }
  let q := a.trans (p.trans b.symm)
  refine ⟨q, cutReducedMatroid_iso_of_dualCircuit_transport G H q ?_⟩
  apply cutReducedDualCircuit_transport_iff G H f q hc
  intro x hx e
  change (f x).val (p (a e)).val ≠ 0 ↔ x.val e.val ≠ 0
  exact hs x hx (a e)

end CutLatticeDirectReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutLatticeRestriction

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Restricting the edge coordinates of an integral cut gives an integral cut. -/
def cutLattice_restrictLinearMap (G : Network V E) (S : Finset E) :
    G.intCutLattice →ₗ[ℤ] (G.restrictEdges S).intCutLattice where
  toFun x := ⟨fun e => x.val e.val, by
    obtain ⟨p, hp⟩ := x.property
    refine ⟨p, ?_⟩
    change ((G.restrictEdges S).incidence ℤ)ᵀ *ᵥ p = _
    change (G.incidence ℤ)ᵀ *ᵥ p = x.val at hp
    funext e
    rw [(G.restrictEdges S).transpose_incidence_mulVec]
    rw [← hp, G.transpose_incidence_mulVec]
    rfl⟩
  map_add' x y := by
    apply Subtype.ext
    rfl
  map_smul' r x := by
    apply Subtype.ext
    rfl

omit [Fintype E] in
/-- Every integral cut of an edge restriction extends using the same vertex potential. -/
theorem cutLattice_restrictLinearMap_surjective (G : Network V E) (S : Finset E) :
    Function.Surjective (cutLattice_restrictLinearMap G S) := by
  intro y
  obtain ⟨p, hp⟩ := y.property
  let x : G.intCutLattice := ⟨(G.incidence ℤ)ᵀ *ᵥ p, ⟨p, rfl⟩⟩
  refine ⟨x, ?_⟩
  apply Subtype.ext
  funext e
  change ((G.incidence ℤ)ᵀ *ᵥ p) e.val = y.val e
  change ((G.restrictEdges S).incidence ℤ)ᵀ *ᵥ p = y.val at hp
  rw [← hp, G.transpose_incidence_mulVec, (G.restrictEdges S).transpose_incidence_mulVec]
  rfl

end CutLatticeRestriction

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutLatticeRestrictionEquiv

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in
/-- Restriction is injective when all omitted coordinates vanish. -/
theorem cutLattice_restrictLinearMap_injective (G : Network V E) (S : Finset E)
    (hz : ∀ (x : G.intCutLattice) (e : E), e ∉ S → x.val e = 0) :
    Function.Injective (cutLattice_restrictLinearMap G S) := by
  classical
  intro x y hxy
  apply Subtype.ext
  funext e
  by_cases he : e ∈ S
  · have h := congrArg (fun z : (G.restrictEdges S).intCutLattice => z.val ⟨e, he⟩) hxy
    exact h
  · rw [hz x e he, hz y e he]

/-- Restriction is an integral linear equivalence when omitted coordinates vanish. -/
def cutLattice_restrictEquiv (G : Network V E) (S : Finset E)
    (hz : ∀ (x : G.intCutLattice) (e : E), e ∉ S → x.val e = 0) :
    G.intCutLattice ≃ₗ[ℤ] (G.restrictEdges S).intCutLattice :=
  LinearEquiv.ofBijective (cutLattice_restrictLinearMap G S)
    ⟨cutLattice_restrictLinearMap_injective G S hz,
      cutLattice_restrictLinearMap_surjective G S⟩

end CutLatticeRestrictionEquiv

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutLatticeRestrictionMetric

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Restriction preserves the unit Euclidean metric when omitted coordinates vanish. -/
theorem cutLattice_restrictEquiv_inner (G : Network V E) (S : Finset E)
    (hz : ∀ (x : G.intCutLattice) (e : E), e ∉ S → x.val e = 0)
    (x y : G.intCutLattice) :
    inner ℝ (integralEmbedding (cutLattice_restrictEquiv G S hz x).val)
      (integralEmbedding (cutLattice_restrictEquiv G S hz y).val) =
      inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  rw [integralEmbedding_inner, integralEmbedding_inner]
  change ((∑ e : ↥S, x.val e.val * y.val e.val : ℤ) : ℝ) =
    ((∑ e : E, x.val e * y.val e : ℤ) : ℝ)
  exact congrArg (fun n : ℤ => (n : ℝ))
    (integralSum_restrict_of_zero_outside S (fun e => x.val e * y.val e)
      (fun e he => by rw [hz x e he, zero_mul]))

variable [DecidableEq E]

/-- Deleting all loops preserves the integral cut lattice. -/
def cutNonLoopEquiv (G : Network V E) :
    G.intCutLattice ≃ₗ[ℤ] (G.restrictEdges (cutNonLoopEdges G)).intCutLattice :=
  cutLattice_restrictEquiv G (cutNonLoopEdges G) (cut_zero_outside_nonLoopEdges G)

/-- Deleting all loops preserves the full unit Euclidean metric on integral cuts. -/
theorem cutNonLoopEquiv_inner (G : Network V E) (x y : G.intCutLattice) :
    inner ℝ (integralEmbedding (cutNonLoopEquiv G x).val)
      (integralEmbedding (cutNonLoopEquiv G y).val) =
      inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) :=
  cutLattice_restrictEquiv_inner G (cutNonLoopEdges G)
    (cut_zero_outside_nonLoopEdges G) x y

end CutLatticeRestrictionMetric

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyIsolatedCutMetric

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Removing isolated vertices leaves the integral cut lattice unchanged. -/
theorem whitneyRemoveIsolated_cutLattice_eq (G : Network V E) :
    (whitneyRemoveIsolated G).intCutLattice = G.intCutLattice := by
  classical
  ext x
  rw [intCutLattice_iff_orthogonal_intCycles,
    intCutLattice_iff_orthogonal_intCycles,
    whitneyRemoveIsolated_cycleLattice_eq G]

end WhitneyIsolatedCutMetric

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyCutMetricConsequence

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Isomorphic graphic matroids induce isometric integral cut lattices, including isolated
vertices. -/
theorem graphicMatroid_iso_implies_cutLattice_isometry
    (G : Network V E) (H : Network W F) (q : E ≃ F)
    (hq : G.graphicMatroid.mapEquiv q = H.graphicMatroid) :
    ∃ f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice,
      ∀ x y : G.intCutLattice,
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
  obtain ⟨_, D, _, hD⟩ := whitneyTwoIsomorphic_lattice_isometries
    (whitneyRemoveIsolated G) (whitneyRemoveIsolated H) q hw
  have hex : ∃ f : (whitneyRemoveIsolated G).intCutLattice ≃ₗ[ℤ]
      (whitneyRemoveIsolated H).intCutLattice,
      ∀ x y : (whitneyRemoveIsolated G).intCutLattice,
        inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := ⟨D, hD⟩
  rw [whitneyRemoveIsolated_cutLattice_eq G,
    whitneyRemoveIsolated_cutLattice_eq H] at hex
  exact hex

end WhitneyCutMetricConsequence

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutMetricConverse

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Isomorphic loop-deleted graphic matroids induce isometric integral cut lattices. -/
theorem cutReducedMatroid_iso_implies_lattice_isometry
    (G : Network V E) (H : Network W F)
    (q : ↥(cutNonLoopEdges G) ≃ ↥(cutNonLoopEdges H))
    (hq : (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid.mapEquiv q =
      (H.restrictEdges (cutNonLoopEdges H)).graphicMatroid) :
    ∃ f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice,
      ∀ x y : G.intCutLattice,
        inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  obtain ⟨g, hg⟩ := graphicMatroid_iso_implies_cutLattice_isometry
    (G.restrictEdges (cutNonLoopEdges G))
    (H.restrictEdges (cutNonLoopEdges H)) q hq
  let a := cutNonLoopEquiv G
  let b := cutNonLoopEquiv H
  refine ⟨a.trans (g.trans b.symm), ?_⟩
  intro x y
  simp only [LinearEquiv.trans_apply]
  calc
    inner ℝ (integralEmbedding (b.symm (g (a x))).val)
        (integralEmbedding (b.symm (g (a y))).val) =
      inner ℝ (integralEmbedding (g (a x)).val)
        (integralEmbedding (g (a y)).val) := by
          have hb := cutNonLoopEquiv_inner H
            (b.symm (g (a x))) (b.symm (g (a y)))
          change inner ℝ (integralEmbedding (b (b.symm (g (a x)))).val)
            (integralEmbedding (b (b.symm (g (a y)))).val) = _ at hb
          simpa only [LinearEquiv.apply_symm_apply] using hb.symm
    _ = inner ℝ (integralEmbedding (a x).val)
          (integralEmbedding (a y).val) := hg (a x) (a y)
    _ = inner ℝ (integralEmbedding x.val)
          (integralEmbedding y.val) := cutNonLoopEquiv_inner G x y

end CutMetricConverse

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutMetricEquivalence

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Integral cut lattices are isometric exactly when the loop-deleted graphic matroids are
isomorphic. -/
theorem cutLattice_isometry_iff_reducedMatroid_iso
    (G : Network V E) (H : Network W F) :
    (∃ f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice,
      ∀ x y : G.intCutLattice,
        inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
          inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) ↔
    (∃ q : ↥(cutNonLoopEdges G) ≃ ↥(cutNonLoopEdges H),
      (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid.mapEquiv q =
        (H.restrictEdges (cutNonLoopEdges H)).graphicMatroid) := by
  constructor
  · rintro ⟨f, hf⟩
    exact cutLattice_isometry_implies_reducedMatroid_iso G H f hf
  · rintro ⟨q, hq⟩
    exact cutReducedMatroid_iso_implies_lattice_isometry G H q hq

end CutMetricEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux

section LooplessCutReconstruction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- In a loopless network every edge belongs to the retained edge set. -/
def cutNonLoopEdges_equiv_of_loopless (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) : ↥(cutNonLoopEdges G) ≃ E where
  toFun := Subtype.val
  invFun e := ⟨e, (mem_cutNonLoopEdges_iff G e).mpr
    (fun h => hl e ((G.graphicMatroid_isLoop_iff e).mp h))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- The reduced graphic matroid of a loopless network maps back to its full graphic matroid. -/
theorem cutNonLoopEdges_equiv_matroid (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) :
    (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid.mapEquiv
      (cutNonLoopEdges_equiv_of_loopless G hl) = G.graphicMatroid := by
  classical
  change (G.restrictEdges (cutNonLoopEdges G)).graphicMatroid.mapEmbedding
    (Function.Embedding.subtype _) = G.graphicMatroid
  rw [cutNonLoop_graphicMatroid_map]
  have he : G.graphicMatroid.loops = ∅ := by
    ext e
    change G.graphicMatroid.IsLoop e ↔ e ∈ (∅ : Set E)
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun h => hl e ((G.graphicMatroid_isLoop_iff e).mp h)
  rw [he, Matroid.delete_empty]

end LooplessCutReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section LooplessCutMatroidReconstruction

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Isometric integral cut lattices of loopless networks determine their full graphic matroids. -/
theorem cutLattice_isometry_implies_looplessMatroid_iso
    (G : Network V E) (H : Network W F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ j : F, H.tail j ≠ H.head j)
    (f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice)
    (hf : ∀ x y : G.intCutLattice,
      inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
        inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) :
    ∃ q : E ≃ F, G.graphicMatroid.mapEquiv q = H.graphicMatroid := by
  classical
  obtain ⟨p, hp⟩ := cutLattice_isometry_implies_reducedMatroid_iso G H f hf
  let a := cutNonLoopEdges_equiv_of_loopless G hlG
  let b := cutNonLoopEdges_equiv_of_loopless H hlH
  let q := a.symm.trans (p.trans b)
  have ha := cutNonLoopEdges_equiv_matroid G hlG
  have hb := cutNonLoopEdges_equiv_matroid H hlH
  refine ⟨q, ?_⟩
  apply (G.graphicMatroid_map_eq_iff_circuit H q).mpr
  intro C
  let D := a.symm '' C
  have hD : a '' D = C := by simp [D, Set.image_image]
  have hqD : b '' (p '' D) = q '' C := by
    simp only [D, Set.image_image]
    rfl
  have h1 := (Network.graphicMatroid_map_eq_iff_circuit
    (G.restrictEdges (cutNonLoopEdges G)) G a).mp ha D
  have h2 := (Network.graphicMatroid_map_eq_iff_circuit
    (G.restrictEdges (cutNonLoopEdges G)) (H.restrictEdges (cutNonLoopEdges H)) p).mp hp D
  have h3 := (Network.graphicMatroid_map_eq_iff_circuit
    (H.restrictEdges (cutNonLoopEdges H)) H b).mp hb (p '' D)
  rw [hD] at h1
  rw [hqD] at h3
  exact h1.symm.trans (h2.trans h3)

end LooplessCutMatroidReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutThreeConnectedReconstruction

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Integral cut lattice isometry reconstructs unoriented indexed edge incidences under
unilateral three-connectivity and looplessness. -/
theorem cutLattice_isometry_threeConnected_reconstruction
    (G : Network V E) (H : Network W F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ j : F, H.tail j ≠ H.head j)
    (hiH : ∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice)
    (hf : ∀ x y : G.intCutLattice,
      inner ℝ (integralEmbedding (f x).val) (integralEmbedding (f y).val) =
        inner ℝ (integralEmbedding x.val) (integralEmbedding y.val)) :
    ∃ (q : E ≃ F) (p : V ≃ W), ∀ e : E,
      (p (G.tail e) = H.tail (q e) ∧ p (G.head e) = H.head (q e)) ∨
      (p (G.tail e) = H.head (q e) ∧ p (G.head e) = H.tail (q e)) := by
  obtain ⟨q, hq⟩ := cutLattice_isometry_implies_looplessMatroid_iso G H hlG hlH f hf
  obtain ⟨p, hp⟩ := (whitney_threeConnected_unilateral_specialization
    G H q hlG hiH hcG).mp hq
  exact ⟨q, p, hp⟩

end CutThreeConnectedReconstruction

end Theorie.Reseaux
