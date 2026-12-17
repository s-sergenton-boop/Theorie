import Reseaux.GroupesCritiques.CriticalGroupDuality
import Exemples.Rectangle32x33.Example32x33Reconstruction
import Exemples.Carre112x112.Example112x112Reconstruction
import Exemples.Rectangle130x79.WideExample2Reconstruction

/-! # The two completed critical groups of each explicit tiling are isomorphic -/

open Theorie.Reseaux

namespace Theorie.Pavages.Example32x33

noncomputable def completedCriticalGroupEquiv :
    hCompleted.CriticalGroup 0 ≃ₗ[ℤ] vCompleted.CriticalGroup 0 :=
  completedDual.criticalGroupEquiv 0 0

#print axioms Theorie.Pavages.Example32x33.completedCriticalGroupEquiv

end Theorie.Pavages.Example32x33

namespace Theorie.Pavages.Example112x112

noncomputable def completedCriticalGroupEquiv :
    hCompleted.CriticalGroup 0 ≃ₗ[ℤ] vCompleted.CriticalGroup 0 :=
  completedDual.criticalGroupEquiv 0 0

#print axioms Theorie.Pavages.Example112x112.completedCriticalGroupEquiv

end Theorie.Pavages.Example112x112

namespace Theorie.Pavages.WideExample2

noncomputable def completedCriticalGroupEquiv :
    hCompleted.CriticalGroup 0 ≃ₗ[ℤ] vCompleted.CriticalGroup 0 :=
  completedDual.criticalGroupEquiv 0 0

#print axioms Theorie.Pavages.WideExample2.completedCriticalGroupEquiv

end Theorie.Pavages.WideExample2
