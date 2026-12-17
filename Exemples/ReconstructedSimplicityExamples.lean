import Exemples.ExampleSimplicityCertificates
import Exemples.Rectangle32x33.Example32x33Reconstruction
import Exemples.Carre112x112.Example112x112Reconstruction

/-! # The exact geometric certificate also applies to the reconstructed tilings. -/
namespace Theorie.Pavages.Example32x33

theorem reconstructed_simple : reconstructed.IsSimple := by
  exact (reconstructed.isSimple_iff_natCornerTest example32x33Data data_side_pos
    (fun i => (reconstructed_tile i).trans rfl)).mpr example32x33_cornerTest

end Theorie.Pavages.Example32x33

namespace Theorie.Pavages.Example112x112

theorem reconstructed_simple : reconstructed.IsSimple := by
  exact (reconstructed.isSimple_iff_natCornerTest example112x112Data data_side_pos
    (fun i => (reconstructed_tile i).trans rfl)).mpr example112x112_cornerTest

end Theorie.Pavages.Example112x112

#print axioms Theorie.Pavages.Example32x33.reconstructed_simple
#print axioms Theorie.Pavages.Example112x112.reconstructed_simple
