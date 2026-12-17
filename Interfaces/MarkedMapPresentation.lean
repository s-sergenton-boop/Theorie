import Interfaces.MapReconstruction
import Graphes.Projection

/-! # Transport of indexed polar networks along exact map labels -/
open Theorie.Reseaux

namespace Theorie.Reseaux.RotationMap

variable {E V U : Type*} (M : RotationMap (Option E))
  (G : Network V (Option E)) (D : Network U (Option E))
  (hG : M.Realizes G) (hD : M.dual.Realizes D)

/-- The equivalences label the canonical vertex and face quotients. -/
noncomputable def primalLabel : M.Vertex ≃ V := M.vertexEquiv hG

noncomputable def dualLabel : M.Face ≃ U := M.dual.vertexEquiv hD

theorem primalLabel_tail (e : E) :
    M.primalLabel G hG (M.polarPrimal.tail e) = G.tail (some e) := rfl

theorem primalLabel_head (e : E) :
    M.primalLabel G hG (M.polarPrimal.head e) = G.head (some e) := rfl

theorem dualLabel_tail (e : E) :
    M.dualLabel D hD (M.polarDual.tail e) = D.tail (some e) := rfl

theorem dualLabel_head (e : E) :
    M.dualLabel D hD (M.polarDual.head e) = D.head (some e) := rfl

theorem primalLabel_top : M.primalLabel G hG M.polarTop = G.tail none := rfl

theorem primalLabel_bottom : M.primalLabel G hG M.polarBottom = G.head none := rfl

theorem dualLabel_left : M.dualLabel D hD M.polarLeft = D.tail none := rfl

theorem dualLabel_right : M.dualLabel D hD M.polarRight = D.head none := rfl

theorem polarPrimal_current (p : V → ℝ) (e : E) :
    M.polarPrimal.current (p ∘ M.primalLabel G hG) e = G.removePolarEdge.current p e := rfl

theorem polarDual_current (q : U → ℝ) (e : E) :
    M.polarDual.current (q ∘ M.dualLabel D hD) e = D.removePolarEdge.current q e := rfl

theorem polarPrimal_energy [Fintype E] (p : V → ℝ) :
    M.polarPrimal.energy (p ∘ M.primalLabel G hG) = G.removePolarEdge.energy p := by
  exact M.polarPrimal.energy_pullback G.removePolarEdge (M.primalLabel G hG)
    (M.primalLabel_tail G hG) (M.primalLabel_head G hG) p

theorem polarDual_energy [Fintype E] (q : U → ℝ) :
    M.polarDual.energy (q ∘ M.dualLabel D hD) = D.removePolarEdge.energy q := by
  exact M.polarDual.energy_pullback D.removePolarEdge (M.dualLabel D hD)
    (M.dualLabel_tail D hD) (M.dualLabel_head D hD) q

theorem polar_commonCurrents (p : V → ℝ) (q : U → ℝ)
    (h : D.removePolarEdge.current q = G.removePolarEdge.current p) :
    M.polarDual.current (q ∘ M.dualLabel D hD) =
      M.polarPrimal.current (p ∘ M.primalLabel G hG) := by
  funext e
  rw [M.polarDual_current D hD, M.polarPrimal_current G hG, h]

#print axioms Theorie.Reseaux.RotationMap.primalLabel
#print axioms Theorie.Reseaux.RotationMap.dualLabel
#print axioms Theorie.Reseaux.RotationMap.primalLabel_tail
#print axioms Theorie.Reseaux.RotationMap.primalLabel_head
#print axioms Theorie.Reseaux.RotationMap.dualLabel_tail
#print axioms Theorie.Reseaux.RotationMap.dualLabel_head
#print axioms Theorie.Reseaux.RotationMap.primalLabel_top
#print axioms Theorie.Reseaux.RotationMap.primalLabel_bottom
#print axioms Theorie.Reseaux.RotationMap.dualLabel_left
#print axioms Theorie.Reseaux.RotationMap.dualLabel_right
#print axioms Theorie.Reseaux.RotationMap.polarPrimal_current
#print axioms Theorie.Reseaux.RotationMap.polarDual_current
#print axioms Theorie.Reseaux.RotationMap.polarPrimal_energy
#print axioms Theorie.Reseaux.RotationMap.polarDual_energy
#print axioms Theorie.Reseaux.RotationMap.polar_commonCurrents

end Theorie.Reseaux.RotationMap
