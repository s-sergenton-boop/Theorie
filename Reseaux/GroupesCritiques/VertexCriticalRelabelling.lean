import Reseaux.GroupesCritiques.CriticalMarkedDuality
import Reseaux.GroupesCritiques.SmithCoordinates

/-! # Vertex relabelling of marked critical groups -/

open scoped Matrix

namespace Theorie.Reseaux

variable {V U E : Type*}

/-- Pull vertex labels back without changing any edge index. -/
def Network.reindexVertices (G : Network V E) (e : U ≃ V) : Network U E where
  tail i := e.symm (G.tail i)
  head i := e.symm (G.head i)

theorem Network.reindexVertices_incidence (G : Network V E) (e : U ≃ V)
    (R : Type*) [Ring R] (u : U) (i : E) :
    (G.reindexVertices e).incidence R u i = G.incidence R (e u) i := by
  classical
  have ht : e.symm (G.tail i) = u ↔ G.tail i = e u := by
    constructor
    · intro h
      simpa using congrArg e h
    · intro h
      simpa using congrArg e.symm h
  have hh : e.symm (G.head i) = u ↔ G.head i = e u := by
    constructor
    · intro h
      simpa using congrArg e h
    · intro h
      simpa using congrArg e.symm h
  simp [Network.incidence, Network.reindexVertices, ht, hh]

theorem Network.reindexVertices_laplacian_int [Fintype E]
    (G : Network V E) (e : U ≃ V) :
    (G.reindexVertices e).laplacian ℤ = (G.laplacian ℤ).submatrix e e := by
  ext u v
  simp only [Network.laplacian, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, G.reindexVertices_incidence]

variable [DecidableEq V] [DecidableEq U]

/-- Relabelling restricts to the complements of the two grounds. -/
def groundedVertexEquiv (e : U ≃ V) (b : U) :
    {u : U // u ∉ ({b} : Finset U)} ≃ {v : V // v ∉ ({e b} : Finset V)} where
  toFun u := ⟨e u.val, by simpa using u.property⟩
  invFun v := ⟨e.symm v.val, by
    have hv : v.val ≠ e b := by simpa using v.property
    have hh : e.symm v.val ≠ b := fun h => hv (by simpa using congrArg e h)
    simpa using hh⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)

theorem groundedSource_reindex (e : U ≃ V) (a b : U) :
    (fun u => groundedSource (e a) (e b) (groundedVertexEquiv e b u)) =
      groundedSource a b := by
  funext u
  simp [groundedSource, groundedVertexEquiv]

variable [Fintype V] [Fintype U] [Fintype E]

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem Network.reindexVertices_reducedLaplacian_int (G : Network V E)
    (e : U ≃ V) (b : U) :
    (G.reindexVertices e).reducedLaplacian {b} ℤ =
      (G.reducedLaplacian {e b} ℤ).submatrix (groundedVertexEquiv e b)
        (groundedVertexEquiv e b) := by
  ext u v
  change (G.reindexVertices e).laplacian ℤ u.val v.val =
    G.laplacian ℤ (e u.val) (e v.val)
  exact congrArg (fun M : Matrix U U ℤ => M u.val v.val)
    (G.reindexVertices_laplacian_int e)

noncomputable def Network.reindexVerticesCriticalEquiv (G : Network V E)
    (e : U ≃ V) (b : U) :
    G.CriticalGroup (e b) ≃ₗ[ℤ] (G.reindexVertices e).CriticalGroup b :=
  (integerMatrixCokernelReindex (G.reducedLaplacian {e b} ℤ)
    (groundedVertexEquiv e b)).trans
      ((LinearMap.range ((G.reducedLaplacian {e b} ℤ).submatrix
        (groundedVertexEquiv e b) (groundedVertexEquiv e b)).mulVecLin).quotEquivOfEq _
        (by rw [← G.reindexVertices_reducedLaplacian_int e b]))

theorem Network.reindexVerticesCriticalEquiv_polarClass (G : Network V E)
    (e : U ≃ V) (a b : U) :
    PreservesMarkedClass (G.reindexVerticesCriticalEquiv e b)
      (G.polarClass (e a) (e b)) ((G.reindexVertices e).polarClass a b) := by
  unfold PreservesMarkedClass Network.reindexVerticesCriticalEquiv Network.polarClass
  rw [LinearEquiv.trans_apply, integerMatrixCokernelReindex_class, groundedSource_reindex]
  unfold integerMatrixClass
  exact integerQuotEquivOfEq_mkQ _ _ _ _

noncomputable def Network.reindexVerticesPolarQuotientEquiv (G : Network V E)
    (e : U ≃ V) (a b : U) :
    G.PolarQuotient (e a) (e b) ≃ₗ[ℤ] (G.reindexVertices e).PolarQuotient a b :=
  markedQuotientEquiv (G.reindexVerticesCriticalEquiv e b)
    (G.polarClass (e a) (e b)) ((G.reindexVertices e).polarClass a b)
    (G.reindexVerticesCriticalEquiv_polarClass e a b).upToSign.preservesSpan

#print axioms Network.reindexVertices
#print axioms Network.reindexVertices_incidence
#print axioms Network.reindexVertices_laplacian_int
#print axioms groundedVertexEquiv
#print axioms groundedSource_reindex
#print axioms Network.reindexVertices_reducedLaplacian_int
#print axioms Network.reindexVerticesCriticalEquiv
#print axioms Network.reindexVerticesCriticalEquiv_polarClass
#print axioms Network.reindexVerticesPolarQuotientEquiv

end Theorie.Reseaux
