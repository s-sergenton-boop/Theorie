import Graphes.MapDarts

/-! # Oriented combinatorial maps on indexed edges
Convention: sigma rotates darts with the same origin; phi = sigma after
reversal traces a face. No topological realization is asserted. -/
namespace Theorie.Reseaux
open PermutationOrbits

structure RotationMap (E : Type*) where
  rotation : Equiv.Perm (Dart E)

namespace RotationMap
variable {E : Type*} (M : RotationMap E)

def facePerm : Equiv.Perm (Dart E) := Dart.reverse.trans M.rotation

@[simp] theorem facePerm_apply (d : Dart E) : M.facePerm d = M.rotation (Dart.reverse d) := rfl
@[simp] theorem facePerm_reverse (d : Dart E) : M.facePerm (Dart.reverse d) = M.rotation d := by simp

abbrev Vertex := Classes M.rotation
abbrev Face := Classes M.facePerm

def vertexOf : Dart E → M.Vertex := classOf M.rotation

def faceOf : Dart E → M.Face := classOf M.facePerm

@[simp] theorem vertexOf_rotation (d : Dart E) : M.vertexOf (M.rotation d) = M.vertexOf d :=
  classOf_apply M.rotation d

@[simp] theorem faceOf_facePerm (d : Dart E) : M.faceOf (M.facePerm d) = M.faceOf d :=
  classOf_apply M.facePerm d

theorem faceOf_rotation (d : Dart E) : M.faceOf (M.rotation d) = M.faceOf (Dart.reverse d) := by
  rw [← M.facePerm_reverse d, M.faceOf_facePerm]

theorem vertexOf_eq_iff (d e : Dart E) : M.vertexOf d = M.vertexOf e ↔ M.rotation.SameCycle d e :=
  classOf_eq_iff M.rotation d e

theorem faceOf_eq_iff (d e : Dart E) : M.faceOf d = M.faceOf e ↔ M.facePerm.SameCycle d e :=
  classOf_eq_iff M.facePerm d e

theorem vertexOf_surjective : Function.Surjective M.vertexOf := classOf_surjective _
theorem faceOf_surjective : Function.Surjective M.faceOf := classOf_surjective _

theorem finite_vertex [Finite E] : Finite M.Vertex := finite_classes M.rotation

theorem finite_face [Finite E] : Finite M.Face := finite_classes M.facePerm

def toNetwork : Network M.Vertex E := ⟨fun e => M.vertexOf (e,false),fun e => M.vertexOf (e,true)⟩

def dualNetwork : Network M.Face E := ⟨fun e => M.faceOf (e,false),fun e => M.faceOf (e,true)⟩

@[simp] theorem toNetwork_origin (d : Dart E) : M.toNetwork.dartOrigin d = M.vertexOf d := by
  rcases d with ⟨e,b⟩; cases b <;> rfl

@[simp] theorem dualNetwork_origin (d : Dart E) : M.dualNetwork.dartOrigin d = M.faceOf d := by
  rcases d with ⟨e,b⟩; cases b <;> rfl

theorem toNetwork_target (d : Dart E) : M.toNetwork.dartTarget d = M.vertexOf (Dart.reverse d) := by
  exact M.toNetwork_origin (Dart.reverse d)

theorem dualNetwork_target (d : Dart E) : M.dualNetwork.dartTarget d = M.faceOf (Dart.reverse d) := by
  exact M.dualNetwork_origin (Dart.reverse d)

theorem face_boundary_successor (d : Dart E) :
    M.toNetwork.dartOrigin (M.facePerm d) = M.toNetwork.dartTarget d := by
  simp [M.toNetwork_target]

/-- Dual rotation swaps vertex and face cycles with this dart convention. -/
def dual : RotationMap E := ⟨M.facePerm⟩

@[simp] theorem dual_rotation : M.dual.rotation = M.facePerm := rfl

@[simp] theorem dual_facePerm : M.dual.facePerm = M.rotation := by
  apply Equiv.ext
  intro d
  change M.facePerm (Dart.reverse d) = M.rotation d
  simp

@[simp] theorem dual_dual : M.dual.dual = M := by
  have h : M.dual.dual.rotation = M.rotation := M.dual_facePerm
  cases M with
  | mk s => exact congrArg RotationMap.mk h

@[simp] theorem dual_toNetwork : M.dual.toNetwork = M.dualNetwork := rfl

/-- Exact vertex labels: this does not assert that a topological drawing
induces the given rotation. Isolated vertices cannot occur in this model. -/
def Realizes {V : Type*} (G : Network V E) : Prop := Labels M.rotation G.dartOrigin

theorem realizes_toNetwork : M.Realizes M.toNetwork := by
  constructor
  · intro v
    obtain ⟨d,hd⟩ := M.vertexOf_surjective v
    exact ⟨d,by simpa using hd⟩
  · intro d e
    simp only [toNetwork_origin,vertexOf_eq_iff]

theorem realizes_dualNetwork : M.dual.Realizes M.dualNetwork := by
  rw [← M.dual_toNetwork]
  exact M.dual.realizes_toNetwork

noncomputable def vertexEquiv {V : Type*} {G : Network V E} (h : M.Realizes G) : M.Vertex ≃ V :=
  labelEquiv M.rotation G.dartOrigin h

@[simp] theorem vertexEquiv_vertexOf {V : Type*} {G : Network V E} (h : M.Realizes G) (d : Dart E) :
    M.vertexEquiv h (M.vertexOf d) = G.dartOrigin d := rfl

theorem vertexEquiv_edges {V : Type*} {G : Network V E} (h : M.Realizes G) (e : E) :
    M.vertexEquiv h (M.toNetwork.tail e) = G.tail e ∧
    M.vertexEquiv h (M.toNetwork.head e) = G.head e := ⟨rfl,rfl⟩

theorem realizes_card {V : Type*} {G : Network V E} (h : M.Realizes G) :
    Nat.card M.Vertex = Nat.card V := Nat.card_congr (M.vertexEquiv h)

theorem realizes_origin_rotation {V : Type*} {G : Network V E} (h : M.Realizes G) (d : Dart E) :
    G.dartOrigin (M.rotation d) = G.dartOrigin d := Labels.invariant M.rotation h d

theorem realizes_origin_surjective {V : Type*} {G : Network V E} (h : M.Realizes G) :
    Function.Surjective G.dartOrigin := h.1

theorem realizes_no_isolated {V : Type*} {G : Network V E} (h : M.Realizes G) (v : V) :
    ∃ e, G.tail e = v ∨ G.head e = v := (G.dartOrigin_surjective_iff.mp h.1) v

end RotationMap
end Theorie.Reseaux

#print axioms Theorie.Reseaux.RotationMap
#print axioms Theorie.Reseaux.RotationMap.facePerm
#print axioms Theorie.Reseaux.RotationMap.facePerm_apply
#print axioms Theorie.Reseaux.RotationMap.facePerm_reverse
#print axioms Theorie.Reseaux.RotationMap.Vertex
#print axioms Theorie.Reseaux.RotationMap.Face
#print axioms Theorie.Reseaux.RotationMap.vertexOf
#print axioms Theorie.Reseaux.RotationMap.faceOf
#print axioms Theorie.Reseaux.RotationMap.vertexOf_rotation
#print axioms Theorie.Reseaux.RotationMap.faceOf_facePerm
#print axioms Theorie.Reseaux.RotationMap.faceOf_rotation
#print axioms Theorie.Reseaux.RotationMap.vertexOf_eq_iff
#print axioms Theorie.Reseaux.RotationMap.faceOf_eq_iff
#print axioms Theorie.Reseaux.RotationMap.vertexOf_surjective
#print axioms Theorie.Reseaux.RotationMap.faceOf_surjective
#print axioms Theorie.Reseaux.RotationMap.finite_vertex
#print axioms Theorie.Reseaux.RotationMap.finite_face
#print axioms Theorie.Reseaux.RotationMap.toNetwork
#print axioms Theorie.Reseaux.RotationMap.dualNetwork
#print axioms Theorie.Reseaux.RotationMap.toNetwork_origin
#print axioms Theorie.Reseaux.RotationMap.dualNetwork_origin
#print axioms Theorie.Reseaux.RotationMap.toNetwork_target
#print axioms Theorie.Reseaux.RotationMap.dualNetwork_target
#print axioms Theorie.Reseaux.RotationMap.face_boundary_successor
#print axioms Theorie.Reseaux.RotationMap.dual
#print axioms Theorie.Reseaux.RotationMap.dual_rotation
#print axioms Theorie.Reseaux.RotationMap.dual_facePerm
#print axioms Theorie.Reseaux.RotationMap.dual_dual
#print axioms Theorie.Reseaux.RotationMap.dual_toNetwork
#print axioms Theorie.Reseaux.RotationMap.Realizes
#print axioms Theorie.Reseaux.RotationMap.realizes_toNetwork
#print axioms Theorie.Reseaux.RotationMap.realizes_dualNetwork
#print axioms Theorie.Reseaux.RotationMap.vertexEquiv
#print axioms Theorie.Reseaux.RotationMap.vertexEquiv_vertexOf
#print axioms Theorie.Reseaux.RotationMap.vertexEquiv_edges
#print axioms Theorie.Reseaux.RotationMap.realizes_card
#print axioms Theorie.Reseaux.RotationMap.realizes_origin_rotation
#print axioms Theorie.Reseaux.RotationMap.realizes_origin_surjective
#print axioms Theorie.Reseaux.RotationMap.realizes_no_isolated
