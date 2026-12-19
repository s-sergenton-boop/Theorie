import Reseaux.MixedTransferMinors
import Reseaux.TransferRegression
import Graphes.TreeDuality

/-! # Exact unit, weighted and mixed transfer-current certificates for the historical triangle -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux.Elementary

/-- Historical triangle obtained by completing the two-edge series path. -/
def transferTriangleNetwork : Network (Fin 3) (Option (Fin 1 ⊕ Fin 1)) :=
  (seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2

/-- The three edges of the historical triangle. -/
def transferTriangleLeft : Option (Fin 1 ⊕ Fin 1) := some (Sum.inl 0)
def transferTriangleRight : Option (Fin 1 ⊕ Fin 1) := some (Sum.inr 0)
def transferTrianglePolar : Option (Fin 1 ⊕ Fin 1) := none

/-- The historical triangle has exactly three spanning trees. -/
theorem transferTriangle_tree_count :
    (transferTriangleNetwork.spanningTrees 0).card = 3 :=
  triangle_completion_trivial_imperfection.1

/-- The three distinct edges exhaust the edge type. -/
theorem transferTriangle_edges :
    (Finset.univ : Finset (Option (Fin 1 ⊕ Fin 1))) =
      {transferTriangleLeft, transferTriangleRight, transferTrianglePolar} := by
  decide

/-- Each pair of distinct triangle edges connects every vertex to the root. -/
theorem transferTriangle_pair_reaches
    (e f : Option (Fin 1 ⊕ Fin 1)) (hef : e ≠ f) :
    ∀ v : Fin 3, (transferTriangleNetwork.restrictEdges {e, f}).Reaches v 0 := by
  intro v
  fin_cases e <;> fin_cases f <;> fin_cases v <;>
    first
    | exact (hef rfl).elim
    | exact Relation.ReflTransGen.refl
    | exact Relation.ReflTransGen.single (Or.inl ⟨⟨transferTriangleLeft, by decide⟩, rfl, rfl⟩)
    | exact Relation.ReflTransGen.single (Or.inr ⟨⟨transferTriangleLeft, by decide⟩, rfl, rfl⟩)
    | exact Relation.ReflTransGen.single (Or.inl ⟨⟨transferTrianglePolar, by decide⟩, rfl, rfl⟩)
    | exact Relation.ReflTransGen.single (Or.inr ⟨⟨transferTrianglePolar, by decide⟩, rfl, rfl⟩)
    | apply Relation.ReflTransGen.tail (b := (1 : Fin 3)) <;>
        first
        | exact Relation.ReflTransGen.single (Or.inl ⟨⟨transferTriangleRight, by decide⟩, rfl, rfl⟩)
        | exact Relation.ReflTransGen.single (Or.inr ⟨⟨transferTriangleRight, by decide⟩, rfl, rfl⟩)
        | exact Or.inr ⟨⟨transferTriangleLeft, by decide⟩, rfl, rfl⟩
    | apply Relation.ReflTransGen.tail (b := (2 : Fin 3)) <;>
        first
        | exact Relation.ReflTransGen.single (Or.inl ⟨⟨transferTriangleRight, by decide⟩, rfl, rfl⟩)
        | exact Or.inr ⟨⟨transferTrianglePolar, by decide⟩, rfl, rfl⟩


/-- Every pair of distinct triangle edges is a spanning tree. -/
theorem transferTriangle_pair_mem_spanningTrees
    (e f : Option (Fin 1 ⊕ Fin 1)) (hef : e ≠ f) :
    {e, f} ∈ transferTriangleNetwork.spanningTrees 0 := by
  apply (transferTriangleNetwork.mem_spanningTrees_iff_reaches_card 0 {e, f}).mpr
  refine ⟨transferTriangle_pair_reaches e f hef, ?_⟩
  rw [Finset.card_insert_of_notMem (by simpa using hef)]
  simp

/-- Exhaustive enumeration of the three historical triangle spanning trees. -/
theorem transferTriangle_spanningTrees_eq :
    transferTriangleNetwork.spanningTrees 0 =
      {{transferTriangleLeft, transferTriangleRight},
       {transferTriangleLeft, transferTrianglePolar},
       {transferTriangleRight, transferTrianglePolar}} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact transferTriangle_pair_mem_spanningTrees _ _ (by decide)
    · exact transferTriangle_pair_mem_spanningTrees _ _ (by decide)
    · exact transferTriangle_pair_mem_spanningTrees _ _ (by decide)
  · rw [transferTriangle_tree_count]
    decide


local notation "a" => transferTriangleLeft
local notation "b" => transferTriangleRight
local notation "d" => transferTrianglePolar
local notation "Gt" => transferTriangleNetwork

section WeightedTreeSums

variable {R : Type*} [CommRing R]

/-- L5. Symbolic weighted spanning-tree sum of the historical triangle. -/
theorem transferTriangle_weightedSpanningTreeSum
    (c : Option (Fin 1 ⊕ Fin 1) → R) :
    (Gt).weightedSpanningTreeSum 0 c =
      c a * c b + c a * c d + c b * c d := by
  have hab : a ≠ b := by decide
  have had : a ≠ d := by decide
  have hbd : b ≠ d := by decide
  have h1 : ({a, b} : Finset _) ∉ ({ {a, d}, {b, d} } : Finset (Finset _)) := by decide
  have h2 : ({a, d} : Finset _) ∉ ({ {b, d} } : Finset (Finset _)) := by decide
  unfold Network.weightedSpanningTreeSum
  rw [transferTriangle_spanningTrees_eq, Finset.sum_insert h1, Finset.sum_insert h2]
  simp [edgeSetWeight, Finset.prod_insert, hab, had, hbd]
  ring

/-- L5. A prescribed pair of triangle edges determines a unique spanning tree. -/
theorem transferTriangle_containing_pair
    (c : Option (Fin 1 ⊕ Fin 1) → R)
    (e f : Option (Fin 1 ⊕ Fin 1)) (hef : e ≠ f) :
    (Gt).weightedSpanningTreeContainingSum 0 c {e, f} = c e * c f := by
  have hfilter : ((Gt).spanningTrees 0).filter (fun T => {e, f} ⊆ T) = {{e, f}} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, hs⟩
      have hc := ((Gt).mem_spanningTrees_iff_reaches_card 0 T).mp hT |>.2
      have hp : ({e, f} : Finset _).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simpa using hef)]
        simp
      have heq : ({e, f} : Finset _) = T := by
        apply Finset.eq_of_subset_of_card_le hs
        rw [hp, hc]
        decide
      exact heq.symm
    · rintro rfl
      exact ⟨transferTriangle_pair_mem_spanningTrees e f hef, Finset.Subset.rfl⟩
  unfold Network.weightedSpanningTreeContainingSum
  rw [hfilter, Finset.sum_singleton]
  simp [edgeSetWeight, Finset.prod_insert, hef]


end WeightedTreeSums

/-- Every vertex of the historical triangle reaches its root. -/
theorem transferTriangle_reaches : ∀ v : Fin 3, (Gt).Reaches v 0 := by
  intro v
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inr ⟨a, rfl, rfl⟩)
  · exact Relation.ReflTransGen.single (Or.inr ⟨d, rfl, rfl⟩)

/-- The symbolic weighted tree sum is strictly positive. -/
theorem transferTriangle_weightedSpanningTreeSum_pos
    (c : Option (Fin 1 ⊕ Fin 1) → ℝ) (hc : ∀ e, 0 < c e) :
    0 < (Gt).weightedSpanningTreeSum 0 c := by
  rw [transferTriangle_weightedSpanningTreeSum]
  exact add_pos (add_pos (mul_pos (hc a) (hc b)) (mul_pos (hc a) (hc d)))
    (mul_pos (hc b) (hc d))

/-- L5. Exact principal minor for every prescribed pair of weighted triangle edges. -/
theorem transferTriangle_weighted_pair_minor
    (c : Option (Fin 1 ⊕ Fin 1) → ℝ) (hc : ∀ e, 0 < c e)
    (e f : Option (Fin 1 ⊕ Fin 1)) (hef : e ≠ f) :
    transferPrincipalMinor ((Gt).currentTransferMatrix c 0) {e, f} =
      c e * c f / (c a * c b + c a * c d + c b * c d) := by
  have h := (Gt).weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos
    0 c {e, f} hc transferTriangle_reaches
  rw [transferTriangle_containing_pair c e f hef,
    transferTriangle_weightedSpanningTreeSum] at h
  exact h.symm

/-- L5. The same symbolic pair proportion is a symmetric transfer minor. -/
theorem transferTriangle_weighted_pair_symmetric_minor
    (c : Option (Fin 1 ⊕ Fin 1) → ℝ) (hc : ∀ e, 0 < c e)
    (e f : Option (Fin 1 ⊕ Fin 1)) (hef : e ≠ f) :
    transferPrincipalMinor ((Gt).symmetricTransferMatrix c 0) {e, f} =
      c e * c f / (c a * c b + c a * c d + c b * c d) := by
  rw [(Gt).symmetricTransferMatrix_principalMinor c 0 _ (fun i => le_of_lt (hc i))]
  exact transferTriangle_weighted_pair_minor c hc e f hef


local notation "cu" => (fun _ : Option (Fin 1 ⊕ Fin 1) => (1 : ℝ))

/-- L4. The unit triangle has total spanning-tree weight three. -/
theorem transferTriangle_unit_total :
    (Gt).weightedSpanningTreeSum 0 cu = 3 := by
  rw [transferTriangle_weightedSpanningTreeSum]
  norm_num

/-- L4. Each edge belongs to exactly two unit-weight spanning trees. -/
theorem transferTriangle_unit_singleton_sum
    (e : Option (Fin 1 ⊕ Fin 1)) :
    (Gt).weightedSpanningTreeContainingSum 0 cu {e} = 2 := by
  unfold Network.weightedSpanningTreeContainingSum
  rw [transferTriangle_spanningTrees_eq]
  have he : e = a ∨ e = b ∨ e = d := by
    have hm : e ∈ (Finset.univ : Finset (Option (Fin 1 ⊕ Fin 1))) := Finset.mem_univ e
    rw [transferTriangle_edges] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases he with rfl | rfl | rfl <;>
    norm_num [edgeSetWeight, transferTriangleLeft, transferTriangleRight, transferTrianglePolar]
  all_goals exact_mod_cast (show _ = (2 : ℕ) from by decide)

/-- L4. Each singleton principal minor of the unit triangle is two thirds. -/
theorem transferTriangle_unit_singleton_minor
    (e : Option (Fin 1 ⊕ Fin 1)) :
    transferPrincipalMinor ((Gt).currentTransferMatrix cu 0) {e} = 2 / 3 := by
  have h := (Gt).weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos
    0 cu {e} (fun _ => by norm_num) transferTriangle_reaches
  rw [transferTriangle_unit_singleton_sum, transferTriangle_unit_total] at h
  exact h.symm

/-- L4. Every distinct pair has unit-triangle principal minor one third. -/
theorem transferTriangle_unit_pair_minor
    (e f : Option (Fin 1 ⊕ Fin 1)) (hef : e ≠ f) :
    transferPrincipalMinor ((Gt).currentTransferMatrix cu 0) {e, f} = 1 / 3 := by
  rw [transferTriangle_weighted_pair_minor cu (fun _ => by norm_num) e f hef]
  norm_num

/-- L4. No spanning tree contains all three triangle edges. -/
theorem transferTriangle_unit_full_sum :
    (Gt).weightedSpanningTreeContainingSum 0 cu Finset.univ = 0 := by
  unfold Network.weightedSpanningTreeContainingSum
  rw [transferTriangle_spanningTrees_eq, transferTriangle_edges]
  norm_num [transferTriangleLeft, transferTriangleRight, transferTrianglePolar]
  decide

/-- L4. The full principal minor of the unit triangle vanishes. -/
theorem transferTriangle_unit_full_minor :
    transferPrincipalMinor ((Gt).currentTransferMatrix cu 0) Finset.univ = 0 := by
  have h := (Gt).weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos
    0 cu Finset.univ (fun _ => by norm_num) transferTriangle_reaches
  rw [transferTriangle_unit_full_sum, transferTriangle_unit_total, zero_div] at h
  exact h.symm

/-- L4. The empty principal minor equals one. -/
theorem transferTriangle_unit_empty_minor :
    transferPrincipalMinor ((Gt).currentTransferMatrix cu 0) ∅ = 1 :=
  transferPrincipalMinor_empty _


/-- L6. Exactly one triangle spanning tree contains the left edge and excludes the polar edge. -/
theorem transferTriangle_mixed_filter :
    ((Gt).spanningTrees 0).filter
      (fun T => ({a} : Finset _) ⊆ T ∧ Disjoint ({d} : Finset _) T) =
        {{a, b}} := by
  rw [transferTriangle_spanningTrees_eq]
  decide

/-- L6. Symbolic weight of the mixed prescribed family. -/
theorem transferTriangle_mixed_sum {R : Type*} [CommRing R]
    (c : Option (Fin 1 ⊕ Fin 1) → R) :
    (Gt).weightedSpanningTreeMixedSum 0 c {a} {d} = c a * c b := by
  unfold Network.weightedSpanningTreeMixedSum
  rw [transferTriangle_mixed_filter, Finset.sum_singleton]
  have hab : a ≠ b := by decide
  simp [edgeSetWeight, Finset.prod_insert, hab]

/-- L6. Exact normalized mixed proportion for symbolic real conductances. -/
theorem transferTriangle_mixed_proportion
    (c : Option (Fin 1 ⊕ Fin 1) → ℝ) :
    (Gt).weightedSpanningTreeMixedSum 0 c {a} {d} /
      (Gt).weightedSpanningTreeSum 0 c =
        c a * c b / (c a * c b + c a * c d + c b * c d) := by
  rw [transferTriangle_mixed_sum, transferTriangle_weightedSpanningTreeSum]

/-- L6. The unit triangle mixed proportion is one third. -/
theorem transferTriangle_unit_mixed_proportion :
    (Gt).weightedSpanningTreeMixedSum 0 cu {a} {d} /
      (Gt).weightedSpanningTreeSum 0 cu = 1 / 3 := by
  rw [transferTriangle_mixed_proportion]
  norm_num

/-- L6. The signed mixed determinant agrees with the symbolic combinatorial proportion. -/
theorem transferTriangle_mixed_determinant
    (c : Option (Fin 1 ⊕ Fin 1) → ℝ) (hc : ∀ e, 0 < c e) :
    let A : Finset (Option (Fin 1 ⊕ Fin 1)) := {a}
    let D : Finset (Option (Fin 1 ⊕ Fin 1)) := {d}
    let U := A ∪ D
    (-1 : ℝ)^D.card *
      (((Gt).currentTransferMatrix c 0).submatrix
        (Subtype.val : ↥U → _) (Subtype.val : ↥U → _) -
          Matrix.diagonal (fun e : ↥U => if e.val ∈ D then (1 : ℝ) else 0)).det =
      c a * c b / (c a * c b + c a * c d + c b * c d) := by
  dsimp only
  have hd := (Gt).transferGroundedDet_isUnit c 0 hc transferTriangle_reaches
  have hAD : Disjoint ({a} : Finset _) {d} := by decide
  have h := (Gt).weightedSpanningTreeMixedSum_div_eq_mixedDet 0 c {a} {d} hAD hd
  rw [transferTriangle_mixed_proportion] at h
  exact h.symm


#print axioms Theorie.Reseaux.Elementary.transferTriangleNetwork
#print axioms Theorie.Reseaux.Elementary.transferTriangleLeft
#print axioms Theorie.Reseaux.Elementary.transferTriangleRight
#print axioms Theorie.Reseaux.Elementary.transferTrianglePolar
#print axioms Theorie.Reseaux.Elementary.transferTriangle_tree_count
#print axioms Theorie.Reseaux.Elementary.transferTriangle_edges
#print axioms Theorie.Reseaux.Elementary.transferTriangle_pair_reaches
#print axioms Theorie.Reseaux.Elementary.transferTriangle_pair_mem_spanningTrees
#print axioms Theorie.Reseaux.Elementary.transferTriangle_spanningTrees_eq
#print axioms Theorie.Reseaux.Elementary.transferTriangle_weightedSpanningTreeSum
#print axioms Theorie.Reseaux.Elementary.transferTriangle_containing_pair
#print axioms Theorie.Reseaux.Elementary.transferTriangle_reaches
#print axioms Theorie.Reseaux.Elementary.transferTriangle_weightedSpanningTreeSum_pos
#print axioms Theorie.Reseaux.Elementary.transferTriangle_weighted_pair_minor
#print axioms Theorie.Reseaux.Elementary.transferTriangle_weighted_pair_symmetric_minor
#print axioms Theorie.Reseaux.Elementary.transferTriangle_unit_total
#print axioms Theorie.Reseaux.Elementary.transferTriangle_unit_singleton_sum
#print axioms Theorie.Reseaux.Elementary.transferTriangle_unit_singleton_minor
#print axioms Theorie.Reseaux.Elementary.transferTriangle_unit_pair_minor
#print axioms Theorie.Reseaux.Elementary.transferTriangle_unit_full_sum
#print axioms Theorie.Reseaux.Elementary.transferTriangle_unit_full_minor
#print axioms Theorie.Reseaux.Elementary.transferTriangle_unit_empty_minor
#print axioms Theorie.Reseaux.Elementary.transferTriangle_mixed_filter
#print axioms Theorie.Reseaux.Elementary.transferTriangle_mixed_sum
#print axioms Theorie.Reseaux.Elementary.transferTriangle_mixed_proportion
#print axioms Theorie.Reseaux.Elementary.transferTriangle_unit_mixed_proportion
#print axioms Theorie.Reseaux.Elementary.transferTriangle_mixed_determinant

end Theorie.Reseaux.Elementary
