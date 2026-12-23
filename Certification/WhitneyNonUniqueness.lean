import Matroides.GraphicMatroidWhitney

namespace Theorie.Reseaux

open Theorie.Matroides
open scoped Matroid

/-- The five-cycle with the additional chord joining vertices 0 and 2. -/
def whitneyExamplePiece : Network (Fin 5) (Fin 6) where
  tail e := if e.val = 5 then 0 else ⟨e.val % 5, Nat.mod_lt _ (by decide)⟩
  head e := if e.val = 5 then 2 else ⟨(e.val + 1) % 5, Nat.mod_lt _ (by decide)⟩

abbrev WhitneyExampleVertices : Type :=
  WhitneyGluedVertices (A := Fin 5) (0 : Fin 5) 3

abbrev WhitneyExampleEdges : Type := Fin 6 ⊕ Fin 6

def whitneyExampleDirect : Network WhitneyExampleVertices WhitneyExampleEdges :=
  whitneyDirect whitneyExamplePiece whitneyExamplePiece 0 3 0 3

def whitneyExampleCrossed : Network WhitneyExampleVertices WhitneyExampleEdges :=
  whitneyCrossed whitneyExamplePiece whitneyExamplePiece 0 3 0 3

def whitneyExampleEdgeEquiv : WhitneyExampleEdges ≃ WhitneyExampleEdges :=
  Equiv.refl _

#print axioms whitneyExamplePiece
#print axioms whitneyExampleDirect
#print axioms whitneyExampleCrossed
#print axioms whitneyExampleEdgeEquiv


/-- The explicit Whitney twist preserves every circuit. -/
theorem whitneyExample_circuit_iff (C : Finset WhitneyExampleEdges) :
    IsCircuit whitneyExampleDirect C ↔ IsCircuit whitneyExampleCrossed C := by
  exact whitneyTwist_circuit_iff whitneyExamplePiece whitneyExamplePiece
    0 3 0 3 (by decide) (by decide) C

/-- Equality of the graphic matroids follows from the general twist theorem. -/
theorem whitneyExample_matroid_eq :
    whitneyExampleDirect.graphicMatroid = whitneyExampleCrossed.graphicMatroid := by
  exact whitneyTwist_matroid whitneyExamplePiece whitneyExamplePiece
    0 3 0 3 (by decide) (by decide)

/-- The explicit twist realizes Whitney two-isomorphism with the identity edge correspondence. -/
theorem whitneyExample_twoIsomorphic :
    WhitneyTwoIsomorphic whitneyExampleDirect whitneyExampleCrossed
      whitneyExampleEdgeEquiv := by
  unfold WhitneyTwoIsomorphic whitneyExampleDirect whitneyExampleCrossed
    whitneyExampleEdgeEquiv
  simp only [whitneyReindex_refl]
  simpa only [whitneyReindex_refl] using
    (whitneyEquivalent_representativeTwist.{0, 0, 0, 0}
      whitneyExamplePiece whitneyExamplePiece 0 3 0 3
      (by decide) (by decide) (Equiv.refl WhitneyExampleEdges))

#print axioms whitneyExample_twoIsomorphic

theorem whitneyExample_matroid_iso :
    whitneyExampleDirect.graphicMatroid.mapEquiv whitneyExampleEdgeEquiv =
      whitneyExampleCrossed.graphicMatroid := by
  exact whitneyTwoIsomorphic_matroid whitneyExample_twoIsomorphic

#print axioms whitneyExample_circuit_iff
#print axioms whitneyExample_matroid_eq
#print axioms whitneyExample_matroid_iso


theorem whitneyExampleDirect_loopless :
    ∀ e : WhitneyExampleEdges,
      whitneyExampleDirect.tail e ≠ whitneyExampleDirect.head e := by
  decide

theorem whitneyExampleCrossed_loopless :
    ∀ e : WhitneyExampleEdges,
      whitneyExampleCrossed.tail e ≠ whitneyExampleCrossed.head e := by
  decide

def whitneyExampleDirectSupport : SimpleGraph WhitneyExampleVertices :=
  whitneyExampleDirect.simpleSupport whitneyExampleDirect_loopless

def whitneyExampleCrossedSupport : SimpleGraph WhitneyExampleVertices :=
  whitneyExampleCrossed.simpleSupport whitneyExampleCrossed_loopless

#print axioms whitneyExampleDirect_loopless
#print axioms whitneyExampleCrossed_loopless
#print axioms whitneyExampleDirectSupport
#print axioms whitneyExampleCrossedSupport


local instance whitneyExampleDirect_decidableAdj :
    DecidableRel whitneyExampleDirectSupport.Adj := by
  intro v w
  change Decidable (whitneyExampleDirect.Adj v w)
  unfold Network.Adj Network.Step
  infer_instance

local instance whitneyExampleCrossed_decidableAdj :
    DecidableRel whitneyExampleCrossedSupport.Adj := by
  intro v w
  change Decidable (whitneyExampleCrossed.Adj v w)
  unfold Network.Adj Network.Step
  infer_instance

theorem whitneyExampleDirect_maxDegree :
    whitneyExampleDirectSupport.maxDegree = 6 := by
  decide

theorem whitneyExampleCrossed_maxDegree :
    whitneyExampleCrossedSupport.maxDegree = 5 := by
  decide

#print axioms whitneyExampleDirect_maxDegree
#print axioms whitneyExampleCrossed_maxDegree


/-- The two simple supports are not isomorphic, since their maximum degrees differ. -/
theorem whitneyExample_not_isomorphic :
    ¬ Nonempty (whitneyExampleDirectSupport ≃g whitneyExampleCrossedSupport) := by
  rintro ⟨σ⟩
  have h := SimpleGraph.Iso.maxDegree_eq σ
  rw [whitneyExampleDirect_maxDegree, whitneyExampleCrossed_maxDegree] at h
  omega

/-- I2: an explicit Whitney twist preserves circuits and the graphic matroid,
    but does not preserve the graph isomorphism type. -/
theorem whitneyExample_I2 :
    (∀ C : Finset WhitneyExampleEdges,
      IsCircuit whitneyExampleDirect C ↔ IsCircuit whitneyExampleCrossed C) ∧
    (whitneyExampleDirect.graphicMatroid.mapEquiv whitneyExampleEdgeEquiv =
      whitneyExampleCrossed.graphicMatroid) ∧
    ¬ Nonempty (whitneyExampleDirectSupport ≃g whitneyExampleCrossedSupport) := by
  exact ⟨whitneyExample_circuit_iff, whitneyExample_matroid_iso,
    whitneyExample_not_isomorphic⟩

#print axioms whitneyExample_not_isomorphic
#print axioms whitneyExample_I2


#print axioms WhitneyExampleEdges
#print axioms WhitneyExampleVertices

end Theorie.Reseaux
