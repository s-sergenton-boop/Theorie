import Reseaux.WeightedMatrixTree

/-! # Weighted forest positivity — IX.J.2 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

section Positivity

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- C5. Weighted rooted forest sums are nonnegative for nonnegative weights. -/
theorem Network.weightedRootedForestSum_nonneg
    (G : Network V E) (B : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 ≤ G.weightedRootedForestSum B c := by
  unfold Network.weightedRootedForestSum
  exact Finset.sum_nonneg (fun A _ => edgeSetWeight_nonneg c A (fun e _ => hc e))

/-- C5. Weighted spanning tree sums are nonnegative for nonnegative weights. -/
theorem Network.weightedSpanningTreeSum_nonneg
    (G : Network V E) (b : V) (c : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 ≤ G.weightedSpanningTreeSum b c := by
  rw [G.weightedSpanningTreeSum_eq_rootedForestSum]
  exact G.weightedRootedForestSum_nonneg {b} c hc

/-- Positivity is equivalent to the existence of a forest with positive edge weights. -/
theorem Network.weightedRootedForestSum_pos_iff_exists
    (G : Network V E) (B : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 < G.weightedRootedForestSum B c ↔
      ∃ A ∈ G.rootedSpanningForests B, ∀ e ∈ A, 0 < c e := by
  classical
  unfold Network.weightedRootedForestSum
  constructor
  · intro hp
    by_contra hn
    have hz : (∑ A ∈ G.rootedSpanningForests B, edgeSetWeight c A) = 0 := by
      apply Finset.sum_eq_zero
      intro A hA
      have hnn := edgeSetWeight_nonneg c A (fun e _ => hc e)
      apply le_antisymm _ hnn
      apply le_of_not_gt
      intro hpos
      exact hn ⟨A, hA, (edgeSetWeight_pos_iff c A (fun e _ => hc e)).mp hpos⟩
    rw [hz] at hp
    exact (lt_irrefl 0) hp
  · rintro ⟨A, hA, hp⟩
    have hpos := edgeSetWeight_pos c A hp
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun T _ => edgeSetWeight_nonneg c T (fun e _ => hc e)) hA)


end Positivity

section PositiveSupport

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- The finite set of strictly positive edge weights. -/
noncomputable def positiveEdgeSupport (c : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => 0 < c e)

omit [DecidableEq E] in
@[simp] theorem mem_positiveEdgeSupport (c : E → ℝ) (e : E) :
    e ∈ positiveEdgeSupport c ↔ 0 < c e := by
  classical
  simp [positiveEdgeSupport]

variable [Fintype V] [DecidableEq V]

/-- C7. Positivity is exactly boundary access in the positive-edge restriction. -/
theorem Network.weightedRootedForestSum_pos_iff_positiveSupport
    (G : Network V E) (B : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 < G.weightedRootedForestSum B c ↔
      (G.restrictEdges (positiveEdgeSupport c)).ReachesBoundary B := by
  classical
  rw [G.weightedRootedForestSum_pos_iff_exists B c hc]
  constructor
  · rintro ⟨A, hA, hp⟩
    have hf := (G.mem_rootedSpanningForests B A).mp hA
    have hsub : A ⊆ positiveEdgeSupport c := by
      intro e he
      exact (mem_positiveEdgeSupport c e).mpr (hp e he)
    intro v
    obtain ⟨b, hb, hvb⟩ := hf.1 v
    exact ⟨b, hb, G.reaches_restrictEdges_mono hsub hvb⟩
  · intro hr
    let P := positiveEdgeSupport c
    obtain ⟨S, hS, hs⟩ := (G.restrictEdges P).exists_rooted_edge_selection B hr
    let A : Finset E := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : A.card = Fintype.card {v : V // v ∉ B} := by
      simpa [A] using hS
    have ha : (G.restrictEdges A).ReachesBoundary B := by
      intro v
      obtain ⟨b, hb, hvb⟩ := hs v
      refine ⟨b, hb, ?_⟩
      apply ((G.restrictEdges P).restrictEdges S).reaches_transfer_of_edgePaths
        (G.restrictEdges A) _ hvb
      intro e
      have he : e.val.val ∈ A := by
        exact Finset.mem_map.mpr ⟨e.val, e.property, rfl⟩
      exact Relation.ReflTransGen.single (Or.inl ⟨⟨e.val.val, he⟩, rfl, rfl⟩)
    refine ⟨A, (G.mem_rootedSpanningForests B A).mpr ?_, ?_⟩
    · apply ((G.restrictEdges A).isRootedForest_iff_reachesBoundary_card B).mpr
      exact ⟨ha, by rw [Fintype.card_coe]; exact hcard⟩
    · intro e he
      obtain ⟨f, _, hf⟩ := Finset.mem_map.mp he
      exact (mem_positiveEdgeSupport c e).mp (hf ▸ f.property)

/-- C6. With strictly positive weights, positivity is exactly boundary access. -/
theorem Network.weightedRootedForestSum_pos_iff_reachesBoundary
    (G : Network V E) (B : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    0 < G.weightedRootedForestSum B c ↔ G.ReachesBoundary B := by
  classical
  rw [G.weightedRootedForestSum_pos_iff_exists B c (fun e => le_of_lt (hc e))]
  constructor
  · rintro ⟨A, hA, _⟩
    have hf := (G.mem_rootedSpanningForests B A).mp hA
    intro v
    obtain ⟨b, hb, hvb⟩ := hf.1 v
    exact ⟨b, hb, G.reaches_of_restrictEdges A hvb⟩
  · intro hr
    obtain ⟨A, hA, ha⟩ := G.exists_rooted_edge_selection B hr
    refine ⟨A, (G.mem_rootedSpanningForests B A).mpr ?_, fun e _ => hc e⟩
    apply ((G.restrictEdges A).isRootedForest_iff_reachesBoundary_card B).mpr
    exact ⟨ha, by rw [Fintype.card_coe]; exact hA⟩

/-- C6. Strictly positive spanning tree sum is equivalent to connectivity. -/
theorem Network.weightedSpanningTreeSum_pos_iff_reaches
    (G : Network V E) (b : V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    0 < G.weightedSpanningTreeSum b c ↔ ∀ v : V, G.Reaches v b := by
  rw [G.weightedSpanningTreeSum_eq_rootedForestSum,
    G.weightedRootedForestSum_pos_iff_reachesBoundary {b} c hc]
  simp [Network.ReachesBoundary]

/-- C7. Spanning tree positivity is connectivity of the positive support. -/
theorem Network.weightedSpanningTreeSum_pos_iff_positiveSupport
    (G : Network V E) (b : V) (c : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 < G.weightedSpanningTreeSum b c ↔
      ∀ v : V, (G.restrictEdges (positiveEdgeSupport c)).Reaches v b := by
  rw [G.weightedSpanningTreeSum_eq_rootedForestSum,
    G.weightedRootedForestSum_pos_iff_positiveSupport {b} c hc]
  simp [Network.ReachesBoundary]

end PositiveSupport

section DeterminantPositivity

variable {V E : Type*} [Fintype V] [DecidableEq V]
variable [Fintype E] [DecidableEq E]

/-- C5. Nonnegative conductances give nonnegative principal determinants. -/
theorem Network.weightedReducedLaplacian_det_nonneg
    (G : Network V E) (B : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 ≤ (G.weightedReducedLaplacian B c).det := by
  rw [G.weightedReducedLaplacian_det_eq_rootedForestSum]
  exact G.weightedRootedForestSum_nonneg B c hc

/-- C6. Strictly positive conductances give positive principal determinants exactly under boundary access. -/
theorem Network.weightedReducedLaplacian_det_pos_iff_reachesBoundary
    (G : Network V E) (B : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    0 < (G.weightedReducedLaplacian B c).det ↔ G.ReachesBoundary B := by
  rw [G.weightedReducedLaplacian_det_eq_rootedForestSum]
  exact G.weightedRootedForestSum_pos_iff_reachesBoundary B c hc

/-- C6. Positive weighted cofactors characterize connectivity. -/
theorem Network.weightedReducedLaplacian_singleton_det_pos_iff_reaches
    (G : Network V E) (b : V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    0 < (G.weightedReducedLaplacian {b} c).det ↔ ∀ v : V, G.Reaches v b := by
  rw [G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
  exact G.weightedSpanningTreeSum_pos_iff_reaches b c hc

/-- C7. Principal determinant positivity is boundary access in the positive support. -/
theorem Network.weightedReducedLaplacian_det_pos_iff_positiveSupport
    (G : Network V E) (B : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 < (G.weightedReducedLaplacian B c).det ↔
      (G.restrictEdges (positiveEdgeSupport c)).ReachesBoundary B := by
  rw [G.weightedReducedLaplacian_det_eq_rootedForestSum]
  exact G.weightedRootedForestSum_pos_iff_positiveSupport B c hc

/-- C7. Positive weighted cofactors characterize connectivity of the positive support. -/
theorem Network.weightedReducedLaplacian_singleton_det_pos_iff_positiveSupport
    (G : Network V E) (b : V) (c : E → ℝ)
    (hc : ∀ e : E, 0 ≤ c e) :
    0 < (G.weightedReducedLaplacian {b} c).det ↔
      ∀ v : V, (G.restrictEdges (positiveEdgeSupport c)).Reaches v b := by
  rw [G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
  exact G.weightedSpanningTreeSum_pos_iff_positiveSupport b c hc

end DeterminantPositivity

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedRootedForestSum_nonneg
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeSum_nonneg
#print axioms Theorie.Reseaux.Network.weightedRootedForestSum_pos_iff_exists
#print axioms Theorie.Reseaux.positiveEdgeSupport
#print axioms Theorie.Reseaux.mem_positiveEdgeSupport
#print axioms Theorie.Reseaux.Network.weightedRootedForestSum_pos_iff_positiveSupport
#print axioms Theorie.Reseaux.Network.weightedRootedForestSum_pos_iff_reachesBoundary
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeSum_pos_iff_reaches
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeSum_pos_iff_positiveSupport
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_det_nonneg
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_det_pos_iff_reachesBoundary
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_singleton_det_pos_iff_reaches
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_det_pos_iff_positiveSupport
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_singleton_det_pos_iff_positiveSupport
