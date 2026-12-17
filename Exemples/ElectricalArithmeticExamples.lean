import Reseaux.ElectricalArithmetic
import Exemples.Rectangle32x33.Example32x33Determinants
import Exemples.Carre112x112.Example112x112Determinants
import Exemples.Rectangle130x79.WideExample2Determinants

/-! # Exact witnesses for the arithmetic factors, via certified counts. -/
open Theorie.Reseaux

namespace Theorie.Pavages.Example32x33

theorem hTreeForestFactor : hNetwork.treeForestFactor 5 0 = 2 := by
  simpa only [Network.treeForestFactor, hTreeCount, hForestCount] using
    (show Nat.gcd 64 66 = 2 from by decide)

theorem hPrimitiveCountMultiplier :
    (hNetwork.spanningTrees 0).card = 2*32 ∧
    (hNetwork.rootedSpanningForests {5,0}).card = 2*33 := by
  simpa only [hTreeCount, hForestCount] using
    (show 64 = 2*32 ∧ 66 = 2*33 from by decide)

theorem vTreeForestFactor : vNetwork.treeForestFactor 5 0 = 2 := by
  simpa only [Network.treeForestFactor, vTreeCount, vForestCount] using
    (show Nat.gcd 66 64 = 2 from by decide)

theorem vPrimitiveCountMultiplier :
    (vNetwork.spanningTrees 0).card = 2*33 ∧
    (vNetwork.rootedSpanningForests {5,0}).card = 2*32 := by
  simpa only [vTreeCount, vForestCount] using
    (show 66 = 2*33 ∧ 64 = 2*32 from by decide)

end Theorie.Pavages.Example32x33

namespace Theorie.Pavages.Example112x112

theorem hTreeForestFactor : hNetwork.treeForestFactor 10 0 = 37632 := by
  simpa only [Network.treeForestFactor, hTreeCount, hForestCount] using
    (show Nat.gcd 37632 37632 = 37632 from by decide)

theorem hPrimitiveCountMultiplier :
    (hNetwork.spanningTrees 0).card = 336*112 ∧
    (hNetwork.rootedSpanningForests {10,0}).card = 336*112 := by
  simpa only [hTreeCount, hForestCount] using
    (show 37632 = 336*112 ∧ 37632 = 336*112 from by decide)

theorem vTreeForestFactor : vNetwork.treeForestFactor 12 0 = 37632 := by
  simpa only [Network.treeForestFactor, vTreeCount, vForestCount] using
    (show Nat.gcd 37632 37632 = 37632 from by decide)

theorem vPrimitiveCountMultiplier :
    (vNetwork.spanningTrees 0).card = 336*112 ∧
    (vNetwork.rootedSpanningForests {12,0}).card = 336*112 := by
  simpa only [vTreeCount, vForestCount] using
    (show 37632 = 336*112 ∧ 37632 = 336*112 from by decide)

end Theorie.Pavages.Example112x112

namespace Theorie.Pavages.WideExample2

theorem hTreeForestFactor : hNetwork.treeForestFactor 5 0 = 1 := by
  simpa only [Network.treeForestFactor, hTreeCount, hForestCount] using
    (show Nat.gcd 130 79 = 1 from by decide)

theorem hPrimitiveCountMultiplier :
    (hNetwork.spanningTrees 0).card = 1*130 ∧
    (hNetwork.rootedSpanningForests {5,0}).card = 1*79 := by
  simpa only [hTreeCount, hForestCount] using
    (show 130 = 1*130 ∧ 79 = 1*79 from by decide)

theorem vTreeForestFactor : vNetwork.treeForestFactor 6 0 = 1 := by
  simpa only [Network.treeForestFactor, vTreeCount, vForestCount] using
    (show Nat.gcd 79 130 = 1 from by decide)

theorem vPrimitiveCountMultiplier :
    (vNetwork.spanningTrees 0).card = 1*79 ∧
    (vNetwork.rootedSpanningForests {6,0}).card = 1*130 := by
  simpa only [vTreeCount, vForestCount] using
    (show 79 = 1*79 ∧ 130 = 1*130 from by decide)

end Theorie.Pavages.WideExample2

#print axioms Theorie.Pavages.Example32x33.hTreeForestFactor
#print axioms Theorie.Pavages.Example32x33.hPrimitiveCountMultiplier
#print axioms Theorie.Pavages.Example32x33.vTreeForestFactor
#print axioms Theorie.Pavages.Example32x33.vPrimitiveCountMultiplier
#print axioms Theorie.Pavages.Example112x112.hTreeForestFactor
#print axioms Theorie.Pavages.Example112x112.hPrimitiveCountMultiplier
#print axioms Theorie.Pavages.Example112x112.vTreeForestFactor
#print axioms Theorie.Pavages.Example112x112.vPrimitiveCountMultiplier
#print axioms Theorie.Pavages.WideExample2.hTreeForestFactor
#print axioms Theorie.Pavages.WideExample2.hPrimitiveCountMultiplier
#print axioms Theorie.Pavages.WideExample2.vTreeForestFactor
#print axioms Theorie.Pavages.WideExample2.vPrimitiveCountMultiplier
