import Exemples.Carre112x112.Example112x112SmithCertificates
import Reseaux.GroupesCritiques.CriticalGroupSmith

/-! # Certified invariant factors of the two critical groups -/

open Theorie.Reseaux
open scoped Matrix

namespace Theorie.Pavages.Example112x112

noncomputable def hCriticalGroupSmithEquiv :
    hNetwork.CriticalGroup 0 ≃ₗ[ℤ] (∀ i : Fin 10, ZMod (hSmithFactors i)) := by
  have he : hNetwork.intLaplacian = hLaplacian := by
    ext v w
    exact hIntLaplacian v w
  have hmat : hLaplacian.submatrix Fin.succ Fin.succ =
      hNetwork.intLaplacian.submatrix (fun i => (hTreeInteriorEquiv i).val)
        (fun i => (hTreeInteriorEquiv i).val) := by
    calc
      _ = hLaplacian.submatrix (fun i => (hTreeInteriorEquiv i).val)
          (fun i => (hTreeInteriorEquiv i).val) := rfl
      _ = _ := by rw [he]
  exact hNetwork.criticalGroupEquivSmith 0 hTreeInteriorEquiv hSmithFactors
    (hSmithCertificate.ofEq hmat)

noncomputable def vCriticalGroupSmithEquiv :
    vNetwork.CriticalGroup 0 ≃ₗ[ℤ] (∀ i : Fin 12, ZMod (vSmithFactors i)) := by
  have he : vNetwork.intLaplacian = vLaplacian := by
    ext v w
    exact vIntLaplacian v w
  have hmat : vLaplacian.submatrix Fin.succ Fin.succ =
      vNetwork.intLaplacian.submatrix (fun i => (vTreeInteriorEquiv i).val)
        (fun i => (vTreeInteriorEquiv i).val) := by
    calc
      _ = vLaplacian.submatrix (fun i => (vTreeInteriorEquiv i).val)
          (fun i => (vTreeInteriorEquiv i).val) := rfl
      _ = _ := by rw [he]
  exact vNetwork.criticalGroupEquivSmith 0 vTreeInteriorEquiv vSmithFactors
    (vSmithCertificate.ofEq hmat)

#print axioms Theorie.Pavages.Example112x112.hCriticalGroupSmithEquiv
#print axioms Theorie.Pavages.Example112x112.vCriticalGroupSmithEquiv

end Theorie.Pavages.Example112x112
