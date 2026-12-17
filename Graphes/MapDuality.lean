import Graphes.MapConnectivity
import Graphes.MapIncidence

/-! # The connected map and incidence duality
The connectivity graph deletes loops; reachability is unchanged. This
module links the combinatorial condition to the existing algebraic theory. -/
open Relation
namespace Theorie.Reseaux.RotationMap

variable {V E : Type*}

/-- The simple connectivity graph retains precisely the non-loop adjacency. -/
theorem network_adj_iff (G : Network V E) (x y : V) :
    G.connectivityGraph.Adj x y ↔ x ≠ y ∧ G.Adj x y := by
  rfl

theorem network_reachable_iff (G : Network V E) (x y : V) :
    G.connectivityGraph.Reachable x y ↔ G.Reaches x y := by
  exact G.connectivityGraph_reachable x y

variable (M : RotationMap E)

theorem connected_iff_networkGraph [Finite E] {G : Network V E} (hG : M.Realizes G) :
    M.DartConnected ↔ G.connectivityGraph.Connected := by
  rw [M.connected_iff_network_reaches hG]
  constructor
  · rintro ⟨hn,h⟩
    have hp : G.connectivityGraph.Preconnected := fun x y =>
      (network_reachable_iff G x y).mpr (h x y)
    exact { preconnected := hp, nonempty := hn }
  · intro h
    exact ⟨h.nonempty,fun x y => (network_reachable_iff G x y).mp (h x y)⟩

theorem primal_dual_connected_iff [Finite E] {U : Type*} {G : Network V E} {D : Network U E}
    (hG : M.Realizes G) (hD : M.dual.Realizes D) :
    G.connectivityGraph.Connected ↔ D.connectivityGraph.Connected := by
  rw [← M.connected_iff_networkGraph hG,← M.dual.connected_iff_networkGraph hD,
    M.dual_connected_iff]

/-- For exact vertex and face labels, incidence duality is equivalent to
connectedness of the map and Euler characteristic two. No planar drawing
or surface realization is inferred from this algebraic statement. -/
theorem realizes_dual_iff [Fintype E] {U : Type*} [Fintype V] [Fintype U]
    {G : Network V E} {D : Network U E} (hG : M.Realizes G) (hD : M.dual.Realizes D) :
    G.IsIncidenceDual D ↔ M.DartConnected ∧ M.eulerCharacteristic = 2 := by
  constructor
  · intro h
    exact ⟨(M.connected_iff_networkGraph hG).mpr h.2.1,
      (M.realizes_isIncidenceDual_iff hG hD h.2.1 h.2.2.1).mp h⟩
  · rintro ⟨hc,he⟩
    have hcG := (M.connected_iff_networkGraph hG).mp hc
    have hcD := (M.primal_dual_connected_iff hG hD).mp hcG
    exact (M.realizes_isIncidenceDual_iff hG hD hcG hcD).mpr he

theorem canonical_dual_iff [Fintype E] [Fintype M.Vertex] [Fintype M.Face] :
    M.toNetwork.IsIncidenceDual M.dualNetwork ↔ M.DartConnected ∧ M.eulerCharacteristic = 2 :=
  M.realizes_dual_iff M.realizes_toNetwork M.realizes_dualNetwork

end Theorie.Reseaux.RotationMap

#print axioms Theorie.Reseaux.RotationMap.network_adj_iff
#print axioms Theorie.Reseaux.RotationMap.network_reachable_iff
#print axioms Theorie.Reseaux.RotationMap.connected_iff_networkGraph
#print axioms Theorie.Reseaux.RotationMap.primal_dual_connected_iff
#print axioms Theorie.Reseaux.RotationMap.realizes_dual_iff
#print axioms Theorie.Reseaux.RotationMap.canonical_dual_iff
