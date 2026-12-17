import Reseaux.GroupesCritiques.CriticalMarkedDuality
import Reseaux.EdgeReorientation

/-! # Marked equivalence under equality of integer Laplacians -/

open scoped Matrix

namespace Theorie.Reseaux

variable {V E F : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype F]

/-- Equality of integer Laplacians induces the identity on vertex-vector classes. -/
noncomputable def Network.criticalGroupEquivOfLaplacianEq
    (G : Network V E) (D : Network V F) (b : V)
    (h : G.laplacian ℤ = D.laplacian ℤ) :
    G.CriticalGroup b ≃ₗ[ℤ] D.CriticalGroup b := by
  have he : G.reducedLaplacian {b} ℤ = D.reducedLaplacian {b} ℤ := by
    unfold Network.reducedLaplacian
    rw [h]
  exact (LinearMap.range (G.reducedLaplacian {b} ℤ).mulVecLin).quotEquivOfEq _
    (by rw [he])

theorem Network.criticalGroupEquivOfLaplacianEq_class
    (G : Network V E) (D : Network V F) (b : V)
    (h : G.laplacian ℤ = D.laplacian ℤ)
    (x : {v : V // v ∉ ({b} : Finset V)} → ℤ) :
    G.criticalGroupEquivOfLaplacianEq D b h
      (integerMatrixClass (G.reducedLaplacian {b} ℤ) x) =
      integerMatrixClass (D.reducedLaplacian {b} ℤ) x := by
  unfold Network.criticalGroupEquivOfLaplacianEq integerMatrixClass
  exact integerQuotEquivOfEq_mkQ _ _ _ _

theorem Network.criticalGroupEquivOfLaplacianEq_polarClass
    (G : Network V E) (D : Network V F) (a b : V)
    (h : G.laplacian ℤ = D.laplacian ℤ) :
    PreservesMarkedClass (G.criticalGroupEquivOfLaplacianEq D b h)
      (G.polarClass a b) (D.polarClass a b) :=
  G.criticalGroupEquivOfLaplacianEq_class D b h (groundedSource a b)

noncomputable def Network.polarQuotientEquivOfLaplacianEq
    (G : Network V E) (D : Network V F) (a b : V)
    (h : G.laplacian ℤ = D.laplacian ℤ) :
    G.PolarQuotient a b ≃ₗ[ℤ] D.PolarQuotient a b :=
  markedQuotientEquiv (G.criticalGroupEquivOfLaplacianEq D b h)
    (G.polarClass a b) (D.polarClass a b)
    (G.criticalGroupEquivOfLaplacianEq_polarClass D a b h).upToSign.preservesSpan

omit [Fintype V] [DecidableEq V] [Fintype F] in
theorem Network.reorient_laplacian_int (G : Network V E) (m : E → Bool) :
    (G.reorient m).laplacian ℤ = G.laplacian ℤ :=
  G.reorient_incidence_product G m

noncomputable def Network.reorientPolarQuotientEquiv
    (G : Network V E) (m : E → Bool) (a b : V) :
    (G.reorient m).PolarQuotient a b ≃ₗ[ℤ] G.PolarQuotient a b :=
  (G.reorient m).polarQuotientEquivOfLaplacianEq G a b (G.reorient_laplacian_int m)

#print axioms Network.criticalGroupEquivOfLaplacianEq
#print axioms Network.criticalGroupEquivOfLaplacianEq_class
#print axioms Network.criticalGroupEquivOfLaplacianEq_polarClass
#print axioms Network.polarQuotientEquivOfLaplacianEq
#print axioms Network.reorient_laplacian_int
#print axioms Network.reorientPolarQuotientEquiv

end Theorie.Reseaux
