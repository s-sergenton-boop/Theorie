import Reseaux.GroupesCritiques.CriticalGroupSmith

/-! # Coordinates of a distinguished class in the certified Smith product -/

open scoped Matrix

namespace Theorie.Reseaux

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem integerMatrixCokernelReindex_class (A : Matrix ι ι ℤ) (e : κ ≃ ι)
    (x : ι → ℤ) :
    integerMatrixCokernelReindex A e (integerMatrixClass A x) =
      integerMatrixClass (A.submatrix e e) (fun j => x (e j)) := by
  rfl

variable [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℕ}

theorem IntegerSmithCertificate.cokernelEquiv_class (C : IntegerSmithCertificate A d)
    (x : ι → ℤ) :
    C.cokernelEquiv (integerMatrixClass A x) = fun i => ((C.left *ᵥ x) i : ZMod (d i)) := by
  change C.cokernelEquiv (Submodule.Quotient.mk x) = C.residueMap x
  unfold IntegerSmithCertificate.cokernelEquiv
  rw [LinearEquiv.trans_apply]
  change C.residueMap.quotKerEquivOfSurjective C.residueMap_surjective
    (Submodule.Quotient.mk x) = C.residueMap x
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem Network.criticalGroupEquivSmith_polarClass (G : Network V E) (a b : V)
    {n : ℕ} (e : Fin n ≃ {v : V // v ∉ ({b} : Finset V)}) (d : Fin n → ℕ)
    (C : IntegerSmithCertificate
      (G.intLaplacian.submatrix (fun i => (e i).val) (fun i => (e i).val)) d) :
    G.criticalGroupEquivSmith b e d C (G.polarClass a b) =
      fun i => ((C.left *ᵥ (fun j => groundedSource a b (e j))) i : ZMod (d i)) := by
  simp only [Network.criticalGroupEquivSmith, Network.polarClass, LinearEquiv.trans_apply,
    integerMatrixCokernelReindex_class, IntegerSmithCertificate.cokernelEquiv_class,
    IntegerSmithCertificate.ofEq]

#print axioms integerMatrixCokernelReindex_class
#print axioms IntegerSmithCertificate.cokernelEquiv_class
#print axioms Network.criticalGroupEquivSmith_polarClass

end Theorie.Reseaux
