import Graphes.MapDuality
import Reseaux.PolarConnectivity
import Interfaces.PolarReconstruction

/-! # Reconstruction from a marked combinatorial map
The marked edge has index none; original edges have indices some e.
The two poles are ordered oppositely in the completed pair. -/
open Theorie.Reseaux
namespace Theorie.Reseaux
variable {V E : Type*}

/-- Delete the distinguished edge, preserving all vertices and all other indices. -/
def Network.removePolarEdge (G : Network V (Option E)) : Network V E where
  tail e := G.tail (some e)
  head e := G.head (some e)

theorem Network.addPolarEdge_removePolarEdge (G : Network V (Option E)) :
    G.removePolarEdge.addPolarEdge (G.tail none) (G.head none) = G := by
  have ht : (G.removePolarEdge.addPolarEdge (G.tail none) (G.head none)).tail = G.tail := by
    funext e
    cases e <;> rfl
  have hh : (G.removePolarEdge.addPolarEdge (G.tail none) (G.head none)).head = G.head := by
    funext e
    cases e <;> rfl
  exact congrArg₂ Network.mk ht hh

namespace RotationMap
variable (M : RotationMap (Option E))

abbrev polarPrimal := M.toNetwork.removePolarEdge
abbrev polarDual := M.dualNetwork.removePolarEdge
abbrev polarTop := M.toNetwork.tail none
abbrev polarBottom := M.toNetwork.head none
abbrev polarLeft := M.dualNetwork.tail none
abbrev polarRight := M.dualNetwork.head none

variable [Fintype E] [Fintype M.Vertex] [Fintype M.Face]

/-- A connected Euler-two map supplies exactly the required polar duality. -/
theorem polar_completions_dual (hc : M.DartConnected) (he : M.eulerCharacteristic = 2) :
    (M.polarPrimal.addPolarEdge M.polarTop M.polarBottom).IsIncidenceDual
      (M.polarDual.addPolarEdge M.polarLeft M.polarRight) := by
  change (M.toNetwork.removePolarEdge.addPolarEdge (M.toNetwork.tail none) (M.toNetwork.head none)).IsIncidenceDual
    (M.dualNetwork.removePolarEdge.addPolarEdge (M.dualNetwork.tail none) (M.dualNetwork.head none))
  rw [Network.addPolarEdge_removePolarEdge, Network.addPolarEdge_removePolarEdge]
  exact M.canonical_dual_iff.mpr ⟨hc, he⟩

/-- Both deleted networks are connected when neither marked edge is a loop. -/
theorem polar_connected (hc : M.DartConnected) (he : M.eulerCharacteristic = 2)
    (ht : M.polarTop ≠ M.polarBottom) (hd : M.polarRight ≠ M.polarLeft) :
    M.polarPrimal.connectivityGraph.Connected ∧ M.polarDual.connectivityGraph.Connected :=
  M.polarPrimal.connected_of_polar_dual M.polarDual M.polarTop M.polarBottom
    M.polarRight M.polarLeft ht hd (M.polar_completions_dual hc he)

end RotationMap
end Theorie.Reseaux

namespace Theorie.Pavages
variable {E : Type*} [Fintype E] (M : RotationMap (Option E))
variable [Fintype M.Vertex] [Fintype M.Face]

/-- A connected Euler-two map with a marked non-loop in both networks
produces a normalized tiling. The order counts nonzero currents only. -/
theorem exists_tiling_of_marked_map (hc : M.DartConnected) (he : M.eulerCharacteristic = 2)
    (ht : M.polarTop ≠ M.polarBottom) (hd : M.polarRight ≠ M.polarLeft) :
    ∃ (W : ℝ) (n : ℕ) (T : Tiling W 1 n) (p : M.Vertex → ℝ) (q : M.Face → ℝ),
      M.polarPrimal.IsUnitPotential M.polarTop M.polarBottom p ∧
      q M.polarLeft = 0 ∧ q M.polarRight = W ∧ M.polarDual.current q = M.polarPrimal.current p ∧
      ∃ f : Fin n ≃ {e : E // M.polarPrimal.current p e ≠ 0},
        (∀ i, T.tile i = reconstructedSquare M.polarPrimal M.polarDual p q (f i)) ∧
        (T.IsPerfect ↔ Function.Injective (fun e : {e : E // M.polarPrimal.current p e ≠ 0} =>
          |M.polarPrimal.current p e.val|)) := by
  have hg := (M.polar_connected hc he ht hd).1
  have hreach : ∀ v, M.polarPrimal.Reaches v M.polarTop ∨ M.polarPrimal.Reaches v M.polarBottom :=
    fun v => Or.inr ((M.polarPrimal.connectivityGraph_reachable v M.polarBottom).mp
      (hg.preconnected v M.polarBottom))
  have htb := (M.polarPrimal.connectivityGraph_reachable M.polarTop M.polarBottom).mp
    (hg.preconnected M.polarTop M.polarBottom)
  obtain ⟨p, q, hp, hql, hqr, hcurr, n, T, f, hf⟩ :=
    exists_tiling_of_polar_dual M.polarPrimal M.polarDual M.polarTop M.polarBottom
      M.polarRight M.polarLeft ht hd hreach htb (M.polar_completions_dual hc he)
  refine ⟨_, n, T, p, q, hp, hql, hqr, hcurr, f, hf, ?_⟩
  constructor
  · intro h a b hab
    have hs (i : Fin n) : (T.tile i).side = |M.polarPrimal.current p (f i).val| := by
      rw [hf i]; rfl
    have hab' : (T.tile (f.symm a)).side = (T.tile (f.symm b)).side := by
      simpa only [hs, f.apply_symm_apply] using hab
    exact f.symm.injective (h hab')
  · intro h i j hij
    apply f.injective
    apply h
    change (T.tile i).side = (T.tile j).side at hij
    rw [hf i, hf j] at hij
    exact hij

end Theorie.Pavages

#print axioms Theorie.Reseaux.Network.removePolarEdge
#print axioms Theorie.Reseaux.Network.addPolarEdge_removePolarEdge
#print axioms Theorie.Reseaux.RotationMap.polarPrimal
#print axioms Theorie.Reseaux.RotationMap.polarDual
#print axioms Theorie.Reseaux.RotationMap.polarTop
#print axioms Theorie.Reseaux.RotationMap.polarBottom
#print axioms Theorie.Reseaux.RotationMap.polarLeft
#print axioms Theorie.Reseaux.RotationMap.polarRight
#print axioms Theorie.Reseaux.RotationMap.polar_completions_dual
#print axioms Theorie.Reseaux.RotationMap.polar_connected
#print axioms Theorie.Pavages.exists_tiling_of_marked_map
