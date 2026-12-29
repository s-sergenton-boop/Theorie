import Cartes.MapComponents
import Fondations.PermutationCyclicOrder

namespace Theorie.Reseaux
open PermutationOrbits
universe u

section ComponentOrbitTransport

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable (c : Component M)
variable [Fintype (ComponentEdge M c)] [DecidableEq (ComponentEdge M c)]

theorem component_vertexOrbitList (d : Dart (ComponentEdge M c)) :
    (orbitList (componentMap M c).rotation d).map (componentDartInclusion M c) =
      orbitList M.rotation (componentDartInclusion M c d) := by
  exact orbitTransport_list_eq _ _ _
    (componentDartInclusion_injective M c)
    (componentDartInclusion_rotation M c) d

theorem component_faceOrbitList (d : Dart (ComponentEdge M c)) :
    (orbitList (componentMap M c).facePerm d).map (componentDartInclusion M c) =
      orbitList M.facePerm (componentDartInclusion M c d) := by
  exact orbitTransport_list_eq _ _ _
    (componentDartInclusion_injective M c)
    (componentDartInclusion_facePerm M c) d

omit [DecidableEq E] [DecidableEq (ComponentEdge M c)] in
omit [Fintype (ComponentEdge M c)] in
theorem component_vertexOf_eq_iff (d e : Dart (ComponentEdge M c)) :
    (componentMap M c).vertexOf d = (componentMap M c).vertexOf e ↔
      M.vertexOf (componentDartInclusion M c d) =
        M.vertexOf (componentDartInclusion M c e) := by
  simp only [RotationMap.vertexOf_eq_iff]
  exact orbitTransport_sameCycle_iff _ _ _
    (componentDartInclusion_injective M c)
    (componentDartInclusion_rotation M c) d e

omit [DecidableEq E] [DecidableEq (ComponentEdge M c)] in
omit [Fintype (ComponentEdge M c)] in
theorem component_faceOf_eq_iff (d e : Dart (ComponentEdge M c)) :
    (componentMap M c).faceOf d = (componentMap M c).faceOf e ↔
      M.faceOf (componentDartInclusion M c d) =
        M.faceOf (componentDartInclusion M c e) := by
  simp only [RotationMap.faceOf_eq_iff]
  exact orbitTransport_sameCycle_iff _ _ _
    (componentDartInclusion_injective M c)
    (componentDartInclusion_facePerm M c) d e

end ComponentOrbitTransport

end Theorie.Reseaux

namespace Theorie.Reseaux
universe u

section ComponentEdgeDomains
variable {E : Type u} [Finite E] (M : RotationMap E)

theorem componentEdgeDomain_mem_iff (c : Component M) (d : Dart E) :
    edgeComponent M d.1 = c ↔ componentOf M d = c := by
  rw [edgeComponent_dart]

theorem componentEdgeDomain_nonempty (d : Dart E) :
    ({e : E | edgeComponent M e = componentOf M d} : Set E).Nonempty := by
  exact ⟨d.1, edgeComponent_dart M d⟩

theorem componentEdgeDomain_stable (c : Component M) (d : Dart E)
    (hd : edgeComponent M d.1 = c) :
    edgeComponent M (M.rotation d).1 = c := by
  rw [edgeComponent_dart, componentOf_rotation, ← edgeComponent_dart]
  exact hd

end ComponentEdgeDomains
end Theorie.Reseaux
