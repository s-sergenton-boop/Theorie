import Fondations.IntegerCokernelReindex
import Certification.IntegerSmithCokernel
import Reseaux.GroupesCritiques.CriticalGroup
import Certification.IntegerCertificates

/-! # Smith certificates for the actually grounded Laplacian -/

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- A Smith certificate verified on a computable integer Laplacian in labeled
coordinates gives a linear equivalence for the original critical group. -/
noncomputable def Network.criticalGroupEquivSmith (G : Network V E) (b : V)
    {n : ℕ} (e : Fin n ≃ {v : V // v ∉ ({b} : Finset V)}) (d : Fin n → ℕ)
    (C : IntegerSmithCertificate
      (G.intLaplacian.submatrix (fun i => (e i).val) (fun i => (e i).val)) d) :
    G.CriticalGroup b ≃ₗ[ℤ] (∀ i, ZMod (d i)) := by
  have he : (G.reducedLaplacian {b} ℤ).submatrix e e =
      G.intLaplacian.submatrix (fun i => (e i).val) (fun i => (e i).val) := by
    calc
      _ = (G.laplacian ℤ).submatrix
          (fun i => (e i).val) (fun i => (e i).val) := rfl
      _ = _ := by rw [G.intLaplacian_eq]
  exact (integerMatrixCokernelReindex (G.reducedLaplacian {b} ℤ) e).trans
    (C.ofEq he.symm).cokernelEquiv

#print axioms Network.criticalGroupEquivSmith

end Theorie.Reseaux
