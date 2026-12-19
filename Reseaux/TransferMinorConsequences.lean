import Reseaux.TransferMinorSpecializations
import Graphes.GraphicTreePrescriptions
import Fondations.FiniteEdgeWeights
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Structural consequences of the Burton-Pemantle transfer-current theorem -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

section LoopAndTrace

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- K5. A loop has zero diagonal current transfer. -/
theorem Network.currentTransferMatrix_diagonal_loop
    (G : Network V E) (c : E → ℝ) (g : V) (e : E)
    (he : G.tail e = G.head e) :
    G.currentTransferMatrix c g e e = 0 := by
  rw [G.currentTransferMatrix_eq_weightedCurrentTransfer]
  exact G.weightedCurrentTransfer_loop_source c g e e he

/-- K8. Foster identity in trace form. -/
theorem Network.currentTransferMatrix_trace
    {R : Type*} [Field R] (G : Network V E) (c : E → R) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    (G.currentTransferMatrix c g).trace =
      (Fintype.card {v : V // v ∉ ({g} : Finset V)} : R) := by
  unfold Network.currentTransferMatrix Network.potentialTransferMatrix
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [← G.weightedReducedLaplacian_eq_gram,
    Matrix.mul_nonsing_inv _ h, Matrix.trace_one]

/-- K8. Foster identity as the sum of diagonal transfer coefficients. -/
theorem Network.sum_currentTransferMatrix_diagonal
    {R : Type*} [Field R] (G : Network V E) (c : E → R) (g : V)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    (∑ e : E, G.currentTransferMatrix c g e e) =
      ((Fintype.card V - 1 : ℕ) : R) := by
  change (G.currentTransferMatrix c g).trace = _
  rw [G.currentTransferMatrix_trace c g h]
  congr 1
  simp [Fintype.card_subtype_compl]


end LoopAndTrace

section WeightedBounds

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- K6. The prescribed-tree weight sum is nonnegative. -/
theorem Network.weightedSpanningTreeContainingSum_nonneg
    (G : Network V E) (g : V) (c : E → ℝ) (A : Finset E)
    (hc : ∀ e, 0 ≤ c e) :
    0 ≤ G.weightedSpanningTreeContainingSum g c A := by
  unfold Network.weightedSpanningTreeContainingSum
  exact Finset.sum_nonneg (fun T _ => edgeSetWeight_nonneg c T (fun e _ => hc e))

/-- K6. Prescribing edges cannot increase the total tree weight. -/
theorem Network.weightedSpanningTreeContainingSum_le_total
    (G : Network V E) (g : V) (c : E → ℝ) (A : Finset E)
    (hc : ∀ e, 0 ≤ c e) :
    G.weightedSpanningTreeContainingSum g c A ≤ G.weightedSpanningTreeSum g c := by
  classical
  unfold Network.weightedSpanningTreeContainingSum Network.weightedSpanningTreeSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro T _ _
  exact edgeSetWeight_nonneg c T (fun e _ => hc e)

/-- K4. A prescribed family contained in a spanning tree has positive total weight. -/
theorem Network.weightedSpanningTreeContainingSum_pos_of_exists
    (G : Network V E) (g : V) (c : E → ℝ) (A : Finset E)
    (hc : ∀ e, 0 < c e)
    (hA : ∃ T ∈ G.spanningTrees g, A ⊆ T) :
    0 < G.weightedSpanningTreeContainingSum g c A := by
  classical
  obtain ⟨T, hT, hAT⟩ := hA
  unfold Network.weightedSpanningTreeContainingSum
  apply Finset.sum_pos
  · intro U _
    exact edgeSetWeight_pos c U (fun e _ => hc e)
  · exact ⟨T, Finset.mem_filter.mpr ⟨hT, hAT⟩⟩

end WeightedBounds

section PhysicalBounds

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- K6. Every principal transfer minor lies between zero and one. -/
theorem Network.currentTransferMatrix_principalMinor_bounds
    (G : Network V E) (c : E → ℝ) (g : V) (A : Finset E)
    (hc : ∀ e, 0 < c e) (hg : ∀ v, G.Reaches v g) :
    0 ≤ transferPrincipalMinor (G.currentTransferMatrix c g) A ∧
      transferPrincipalMinor (G.currentTransferMatrix c g) A ≤ 1 := by
  rw [← G.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos g c A hc hg]
  have ht : 0 < G.weightedSpanningTreeSum g c := by
    rw [← G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
    exact G.weightedReducedLaplacian_det_pos {g} c hc
      (fun v => ⟨g, Finset.mem_singleton_self g, hg v⟩)
  constructor
  · exact div_nonneg (G.weightedSpanningTreeContainingSum_nonneg g c A
      (fun e => (hc e).le)) ht.le
  · apply (div_le_iff₀ ht).2
    rw [one_mul]
    exact G.weightedSpanningTreeContainingSum_le_total g c A (fun e => (hc e).le)

/-- K6. Diagonal current transfer coefficients lie between zero and one. -/
theorem Network.currentTransferMatrix_diagonal_bounds
    (G : Network V E) (c : E → ℝ) (g : V) (e : E)
    (hc : ∀ f, 0 < c f) (hg : ∀ v, G.Reaches v g) :
    0 ≤ G.currentTransferMatrix c g e e ∧
      G.currentTransferMatrix c g e e ≤ 1 := by
  simpa only [transferPrincipalMinor_singleton] using
    G.currentTransferMatrix_principalMinor_bounds c g {e} hc hg

end PhysicalBounds


section GraphicConsequences

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- K3. A dependent prescription has zero total tree weight. -/
theorem Network.weightedSpanningTreeContainingSum_eq_zero_of_dependent
    {R : Type*} [CommRing R] (G : Network V E) (g : V)
    (c : E → R) (A : Finset E)
    (hg : ∀ v, G.Reaches v g) (hA : ¬ G.IsEdgeIndependent A) :
    G.weightedSpanningTreeContainingSum g c A = 0 := by
  classical
  have he : (G.spanningTrees g).filter (fun T => A ⊆ T) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨ht, ha⟩ := Finset.mem_filter.mp hT
    exact hA ((G.isEdgeIndependent_iff_exists_spanningTree_containing g A hg).mpr
      ⟨T, ht, ha⟩)
  unfold Network.weightedSpanningTreeContainingSum
  rw [he, Finset.sum_empty]

/-- K3. A dependent edge family has zero principal transfer minor. -/
theorem Network.currentTransferMatrix_principalMinor_eq_zero_of_dependent
    (G : Network V E) (c : E → ℝ) (g : V) (A : Finset E)
    (hc : ∀ e, 0 < c e) (hg : ∀ v, G.Reaches v g)
    (hA : ¬ G.IsEdgeIndependent A) :
    transferPrincipalMinor (G.currentTransferMatrix c g) A = 0 := by
  rw [← G.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos g c A hc hg,
    G.weightedSpanningTreeContainingSum_eq_zero_of_dependent g c A hg hA, zero_div]

/-- K4. An independent edge family has a strictly positive principal transfer minor. -/
theorem Network.currentTransferMatrix_principalMinor_pos_of_independent
    (G : Network V E) (c : E → ℝ) (g : V) (A : Finset E)
    (hc : ∀ e, 0 < c e) (hg : ∀ v, G.Reaches v g)
    (hA : G.IsEdgeIndependent A) :
    0 < transferPrincipalMinor (G.currentTransferMatrix c g) A := by
  rw [← G.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos g c A hc hg]
  apply div_pos
  · exact G.weightedSpanningTreeContainingSum_pos_of_exists g c A hc
      ((G.isEdgeIndependent_iff_exists_spanningTree_containing g A hg).mp hA)
  · rw [← G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
    exact G.weightedReducedLaplacian_det_pos {g} c hc
      (fun v => ⟨g, Finset.mem_singleton_self g, hg v⟩)

/-- K3-K4. Strict positivity of a principal transfer minor characterizes independence. -/
theorem Network.currentTransferMatrix_principalMinor_pos_iff_independent
    (G : Network V E) (c : E → ℝ) (g : V) (A : Finset E)
    (hc : ∀ e, 0 < c e) (hg : ∀ v, G.Reaches v g) :
    0 < transferPrincipalMinor (G.currentTransferMatrix c g) A ↔
      G.IsEdgeIndependent A := by
  constructor
  · intro hp
    by_contra hn
    rw [G.currentTransferMatrix_principalMinor_eq_zero_of_dependent c g A hc hg hn] at hp
    exact (lt_irrefl 0) hp
  · exact G.currentTransferMatrix_principalMinor_pos_of_independent c g A hc hg

/-- K5. The diagonal current transfer coefficient of a bridge is one. -/
theorem Network.currentTransferMatrix_diagonal_bridge
    (G : Network V E) (c : E → ℝ) (g : V) (e : E)
    (hc : ∀ f, 0 < c f) (hg : ∀ v, G.Reaches v g)
    (he : ¬ (G.deleteEdge e).Reaches (G.tail e) (G.head e)) :
    G.currentTransferMatrix c g e e = 1 := by
  classical
  have hf : (G.spanningTrees g).filter (fun T => {e} ⊆ T) = G.spanningTrees g := by
    apply Finset.filter_true_of_mem
    intro T hT
    exact Finset.singleton_subset_iff.mpr (G.mem_spanningTree_of_bridge g e T hg hT he)
  have ht : 0 < G.weightedSpanningTreeSum g c := by
    rw [← G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
    exact G.weightedReducedLaplacian_det_pos {g} c hc
      (fun v => ⟨g, Finset.mem_singleton_self g, hg v⟩)
  rw [← transferPrincipalMinor_singleton (G.currentTransferMatrix c g) e,
    ← G.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos g c {e} hc hg]
  unfold Network.weightedSpanningTreeContainingSum Network.weightedSpanningTreeSum
  rw [hf]
  exact div_self (ne_of_gt ht)


end GraphicConsequences

section PairCorrelation


variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- K7. Algebraic identity for the product of reciprocal current-transfer coefficients; this product is nonnegative when the conductances have nonnegative product. -/
theorem Network.currentTransferMatrix_offDiagonal_product
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E) :
    G.currentTransferMatrix c g e f * G.currentTransferMatrix c g f e =
      c e * c f * (G.potentialTransferMatrix c g e f) ^ 2 := by
  have hz : G.potentialTransferMatrix c g f e = G.potentialTransferMatrix c g e f := by
    exact congrFun (congrFun (G.potentialTransferMatrix_transpose c g) e) f
  rw [G.currentTransferMatrix_apply, G.currentTransferMatrix_apply, hz]
  ring

/-- K7. Exact two-edge transfer-current correlation identity. -/
theorem Network.weightedSpanningTreeContainingSum_pair_div
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E)
    (hef : e ≠ f) (hc : ∀ i, 0 < c i) (hg : ∀ v, G.Reaches v g) :
    G.weightedSpanningTreeContainingSum g c {e, f} / G.weightedSpanningTreeSum g c =
      (G.weightedSpanningTreeContainingSum g c {e} / G.weightedSpanningTreeSum g c) *
      (G.weightedSpanningTreeContainingSum g c {f} / G.weightedSpanningTreeSum g c) -
      c e * c f * (G.potentialTransferMatrix c g e f) ^ 2 := by
  rw [G.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos g c {e, f} hc hg,
    transferPrincipalMinor_pair _ e f hef,
    G.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos g c {e} hc hg,
    G.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos g c {f} hc hg,
    transferPrincipalMinor_singleton, transferPrincipalMinor_singleton,
    G.currentTransferMatrix_offDiagonal_product c g e f]

/-- K7. Distinct edges satisfy the negative pair-correlation inequality. -/
theorem Network.weightedSpanningTreeContainingSum_pair_div_le
    (G : Network V E) (c : E → ℝ) (g : V) (e f : E)
    (hef : e ≠ f) (hc : ∀ i, 0 < c i) (hg : ∀ v, G.Reaches v g) :
    G.weightedSpanningTreeContainingSum g c {e, f} / G.weightedSpanningTreeSum g c ≤
      (G.weightedSpanningTreeContainingSum g c {e} / G.weightedSpanningTreeSum g c) *
      (G.weightedSpanningTreeContainingSum g c {f} / G.weightedSpanningTreeSum g c) := by
  rw [G.weightedSpanningTreeContainingSum_pair_div c g e f hef hc hg]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (hc e).le (hc f).le) (sq_nonneg _))


end PairCorrelation

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.currentTransferMatrix_diagonal_loop
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_trace
#print axioms Theorie.Reseaux.Network.sum_currentTransferMatrix_diagonal
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_nonneg
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_le_total
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_pos_of_exists
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_bounds
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_diagonal_bounds
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_eq_zero_of_dependent
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_eq_zero_of_dependent
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_pos_of_independent
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_pos_iff_independent
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_diagonal_bridge
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_offDiagonal_product
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_pair_div
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_pair_div_le
