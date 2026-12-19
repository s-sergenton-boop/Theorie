import Fondations.FiniteEdgeWeights

/-! # Transport of retained edge indices — IX.J.2 -/

namespace Theorie.Reseaux

variable {E : Type*}

/-- The canonical inclusion of the retained edge indices. -/
def retainedEdgeEmbedding (A : Finset E) : ↥A ↪ E :=
  Function.Embedding.subtype (fun e => e ∈ A)

theorem retainedEdgeEmbedding_map_subset (A : Finset E)
    (T : Finset ↥A) : T.map (retainedEdgeEmbedding A) ⊆ A := by
  intro e he
  obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp he
  exact f.property

theorem exists_retainedEdgeEmbedding_map (A T : Finset E)
    (hT : T ⊆ A) :
    ∃ U : Finset ↥A, U.map (retainedEdgeEmbedding A) = T := by
  classical
  refine ⟨Finset.univ.filter (fun e : ↥A => e.val ∈ T), ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    exact (Finset.mem_filter.mp hf).2
  · intro he
    exact Finset.mem_map.mpr
      ⟨⟨e, hT he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

section DeletedEdge

variable [Fintype E] [DecidableEq E]

theorem retainedEdgeEmbedding_map_notMem (e : E)
    (T : Finset ↥(Finset.univ.erase e : Finset E)) :
    e ∉ T.map (retainedEdgeEmbedding (Finset.univ.erase e)) := by
  intro he
  have hm := retainedEdgeEmbedding_map_subset _ T he
  exact (Finset.mem_erase.mp hm).1 rfl

end DeletedEdge

end Theorie.Reseaux

#print axioms Theorie.Reseaux.retainedEdgeEmbedding
#print axioms Theorie.Reseaux.retainedEdgeEmbedding_map_subset
#print axioms Theorie.Reseaux.exists_retainedEdgeEmbedding_map
#print axioms Theorie.Reseaux.retainedEdgeEmbedding_map_notMem
