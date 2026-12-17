import Exemples.Rectangle32x33.Example32x33SmithCertificates
import Reseaux.GroupesCritiques.CriticalGroupSmith

/-! # Certified invariant factors of the two critical groups -/

open Theorie.Reseaux
open scoped Matrix

namespace Theorie.Pavages.Example32x33

noncomputable def hCriticalGroupSmithEquiv :
    hNetwork.CriticalGroup 0 ≃ₗ[ℤ] (∀ i : Fin 5, ZMod (hSmithFactors i)) := by
  have he : hNetwork.intLaplacian = hLaplacian := by
    ext v w
    exact hIntLaplacian v w
  have hmat : hLaplacian.submatrix Fin.succ Fin.succ =
      hNetwork.intLaplacian.submatrix (fun i => (treeInteriorEquiv i).val)
        (fun i => (treeInteriorEquiv i).val) := by
    calc
      _ = hLaplacian.submatrix (fun i => (treeInteriorEquiv i).val)
          (fun i => (treeInteriorEquiv i).val) := rfl
      _ = _ := by rw [he]
  exact hNetwork.criticalGroupEquivSmith 0 treeInteriorEquiv hSmithFactors
    (hSmithCertificate.ofEq hmat)

noncomputable def vCriticalGroupSmithEquiv :
    vNetwork.CriticalGroup 0 ≃ₗ[ℤ] (∀ i : Fin 5, ZMod (vSmithFactors i)) := by
  have he : vNetwork.intLaplacian = vLaplacian := by
    ext v w
    exact vIntLaplacian v w
  have hmat : vLaplacian.submatrix Fin.succ Fin.succ =
      vNetwork.intLaplacian.submatrix (fun i => (treeInteriorEquiv i).val)
        (fun i => (treeInteriorEquiv i).val) := by
    calc
      _ = vLaplacian.submatrix (fun i => (treeInteriorEquiv i).val)
          (fun i => (treeInteriorEquiv i).val) := rfl
      _ = _ := by rw [he]
  exact vNetwork.criticalGroupEquivSmith 0 treeInteriorEquiv vSmithFactors
    (vSmithCertificate.ofEq hmat)

#print axioms Theorie.Pavages.Example32x33.hCriticalGroupSmithEquiv
#print axioms Theorie.Pavages.Example32x33.vCriticalGroupSmithEquiv

end Theorie.Pavages.Example32x33
