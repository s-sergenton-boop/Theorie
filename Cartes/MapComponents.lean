import Cartes.MapIsomorphisms
import Fondations.PermutationOrbits

/-! # Mission 030 — A3–A6: connected components and counting -/

namespace Theorie.Reseaux
open PermutationOrbits

universe u
open Relation

variable {E : Type u} (M : RotationMap E)

section Components

variable [Finite E]

theorem walk_symm {a b : Dart E} (h : M.Walk a b) : M.Walk b a := by
  change ReflTransGen M.Move a b at h
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail x y hp hs ih =>
    apply ReflTransGen.trans _ ih
    rcases hs with hr | hr
    · rw [hr]
      apply M.walk_of_vertexOf_eq
      exact M.vertexOf_rotation x
    · rw [hr]
      have hh := M.walk_reverse (Dart.reverse x)
      change ReflTransGen M.Move (Dart.reverse x) (Dart.reverse (Dart.reverse x)) at hh
      simpa only [Dart.reverse_reverse] using hh

def componentSetoid : Setoid (Dart E) where
  r := M.Walk
  iseqv := ⟨fun _ => ReflTransGen.refl, fun h => walk_symm M h,
    fun h k => ReflTransGen.trans h k⟩

def Component := Quotient (componentSetoid M)

def componentOf (d : Dart E) : Component M :=
  Quotient.mk (componentSetoid M) d

theorem componentOf_eq_iff (a b : Dart E) :
    componentOf M a = componentOf M b ↔ M.Walk a b := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound (s := componentSetoid M) h

theorem componentOf_surjective : Function.Surjective (componentOf M) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro d
  exact ⟨d, rfl⟩

instance finiteComponent : Finite (Component M) :=
  Finite.of_surjective (componentOf M) (componentOf_surjective M)

@[simp] theorem componentOf_rotation (d : Dart E) :
    componentOf M (M.rotation d) = componentOf M d :=
  (componentOf_eq_iff M _ _).mpr (walk_symm M (M.walk_rotation d))

@[simp] theorem componentOf_reverse (d : Dart E) :
    componentOf M (Dart.reverse d) = componentOf M d :=
  (componentOf_eq_iff M _ _).mpr (walk_symm M (M.walk_reverse d))

@[simp] theorem componentOf_facePerm (d : Dart E) :
    componentOf M (M.facePerm d) = componentOf M d := by
  simp

def edgeComponent (e : E) : Component M := componentOf M (e, false)

theorem edgeComponent_dart (d : Dart E) :
    edgeComponent M d.1 = componentOf M d := by
  rcases d with ⟨e, b⟩
  cases b
  · rfl
  · exact (componentOf_eq_iff M _ _).mpr (M.walk_reverse (e, false))

def vertexComponent : M.Vertex → Component M :=
  Quotient.lift (componentOf M) (fun _ _ h =>
    (componentOf_eq_iff M _ _).mpr (M.walk_of_sameCycle h))

@[simp] theorem vertexComponent_vertexOf (d : Dart E) :
    vertexComponent M (M.vertexOf d) = componentOf M d := rfl

def faceComponent : M.Face → Component M :=
  Quotient.lift (componentOf M) (fun a b h =>
    (componentOf_eq_iff M a b).mpr ((M.dual_walk_iff a b).mp
      (M.dual.walk_of_sameCycle h)))

@[simp] theorem faceComponent_faceOf (d : Dart E) :
    faceComponent M (M.faceOf d) = componentOf M d := rfl

def dualComponentEquiv : Component M ≃ Component M.dual where
  toFun := Quotient.lift (componentOf M.dual) (fun a b h =>
    (componentOf_eq_iff M.dual a b).mpr ((M.dual_walk_iff a b).mpr h))
  invFun := Quotient.lift (componentOf M) (fun a b h =>
    (componentOf_eq_iff M a b).mpr ((M.dual_walk_iff a b).mp h))
  left_inv := by
    intro c
    refine Quotient.inductionOn c ?_
    intro d
    rfl
  right_inv := by
    intro c
    refine Quotient.inductionOn c ?_
    intro d
    rfl

@[simp] theorem dualComponentEquiv_componentOf (d : Dart E) :
    dualComponentEquiv M (componentOf M d) = componentOf M.dual d := rfl

noncomputable def componentCount : ℕ := Nat.card (Component M)

theorem componentCount_dual : componentCount M.dual = componentCount M :=
  (Nat.card_congr (dualComponentEquiv M)).symm

end Components

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u
variable {E : Type u} (M : RotationMap E) [Finite E]

def ComponentEdge (c : Component M) := {e : E // edgeComponent M e = c}

def ComponentDart (c : Component M) := {d : Dart E // componentOf M d = c}

def componentDartEquiv (c : Component M) :
    Dart (ComponentEdge M c) ≃ ComponentDart M c where
  toFun := fun d => ⟨(d.1.val, d.2), (edgeComponent_dart M (d.1.val, d.2)).symm.trans d.1.property⟩
  invFun := fun d => (⟨d.val.1, (edgeComponent_dart M d.val).trans d.property⟩, d.val.2)
  left_inv := by
    rintro ⟨⟨e, he⟩, b⟩
    rfl
  right_inv := by
    rintro ⟨⟨e, b⟩, h⟩
    rfl

theorem component_rotation_symm (d : Dart E) :
    componentOf M (M.rotation.symm d) = componentOf M d := by
  have h := componentOf_rotation M (M.rotation.symm d)
  simpa only [Equiv.apply_symm_apply] using h.symm

def componentRotation (c : Component M) : Equiv.Perm (ComponentDart M c) :=
  M.rotation.subtypePerm (p := fun a => componentOf M a = c) (fun a => by rw [componentOf_rotation M a])

def componentMap (c : Component M) : RotationMap (ComponentEdge M c) where
  rotation := (componentDartEquiv M c).symm.permCongr (componentRotation M c)

def componentDartInclusion (c : Component M) (d : Dart (ComponentEdge M c)) : Dart E :=
  (componentDartEquiv M c d).val

theorem componentDartInclusion_injective (c : Component M) :
    Function.Injective (componentDartInclusion M c) := by
  intro a b h
  apply (componentDartEquiv M c).injective
  exact Subtype.ext h

@[simp] theorem componentDartInclusion_component (c : Component M)
    (d : Dart (ComponentEdge M c)) :
    componentOf M (componentDartInclusion M c d) = c :=
  (componentDartEquiv M c d).property

theorem componentDartInclusion_rotation (c : Component M)
    (d : Dart (ComponentEdge M c)) :
    componentDartInclusion M c ((componentMap M c).rotation d) =
      M.rotation (componentDartInclusion M c d) := by
  change ((componentDartEquiv M c) (((componentDartEquiv M c).permCongr.symm
    (componentRotation M c)) d)).val = _
  simp [componentRotation, componentDartInclusion]
  rfl

theorem componentDartInclusion_reverse (c : Component M)
    (d : Dart (ComponentEdge M c)) :
    componentDartInclusion M c (Dart.reverse d) =
      Dart.reverse (componentDartInclusion M c d) := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

theorem componentDartInclusion_facePerm (c : Component M)
    (d : Dart (ComponentEdge M c)) :
    componentDartInclusion M c ((componentMap M c).facePerm d) =
      M.facePerm (componentDartInclusion M c d) := by
  simp only [RotationMap.facePerm_apply, componentDartInclusion_rotation,
    componentDartInclusion_reverse]

theorem componentEdge_nonempty (c : Component M) : Nonempty (ComponentEdge M c) := by
  obtain ⟨d, hd⟩ := componentOf_surjective M c
  exact ⟨⟨d.1, (edgeComponent_dart M d).trans hd⟩⟩

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u
open Relation
variable {E : Type u} (M : RotationMap E) [Finite E]

theorem componentDartInclusion_surjective_fiber (c : Component M)
    (d : Dart E) (hd : componentOf M d = c) :
    ∃ a : Dart (ComponentEdge M c), componentDartInclusion M c a = d :=
  ⟨(componentDartEquiv M c).symm ⟨d, hd⟩, by
    unfold componentDartInclusion
    exact congrArg (fun x : ComponentDart M c => x.val) ((componentDartEquiv M c).apply_symm_apply (⟨d, hd⟩ : ComponentDart M c))⟩

theorem component_walk_lift (c : Component M)
    (a : Dart (ComponentEdge M c)) {d : Dart E}
    (h : M.Walk (componentDartInclusion M c a) d) :
    ∃ b : Dart (ComponentEdge M c),
      componentDartInclusion M c b = d ∧ (componentMap M c).Walk a b := by
  change ReflTransGen M.Move (componentDartInclusion M c a) d at h
  induction h with
  | refl => exact ⟨a, rfl, ReflTransGen.refl⟩
  | @tail x y hp hs ih =>
    obtain ⟨b, hb, hw⟩ := ih
    rcases hs with hr | hr
    · refine ⟨(componentMap M c).rotation b, ?_, ?_⟩
      · rw [componentDartInclusion_rotation, hb, hr]
      · exact ReflTransGen.trans hw ((componentMap M c).walk_rotation b)
    · refine ⟨Dart.reverse b, ?_, ?_⟩
      · rw [componentDartInclusion_reverse, hb, hr]
      · exact ReflTransGen.trans hw ((componentMap M c).walk_reverse b)

theorem componentMap_connected (c : Component M) :
    (componentMap M c).DartConnected := by
  refine ⟨componentEdge_nonempty M c, ?_⟩
  intro a b
  have h : M.Walk (componentDartInclusion M c a)
      (componentDartInclusion M c b) :=
    (componentOf_eq_iff M _ _).mp (by simp)
  obtain ⟨d, hd, hw⟩ := component_walk_lift M c a h
  have he : d = b := componentDartInclusion_injective M c hd
  exact he ▸ hw

def componentEdgesEquiv : (Σ c : Component M, ComponentEdge M c) ≃ E where
  toFun := fun x => x.2.val
  invFun := fun e => ⟨edgeComponent M e, ⟨e, rfl⟩⟩
  left_inv := by
    rintro ⟨c, ⟨e, he⟩⟩
    subst c
    rfl
  right_inv := fun _ => rfl

def componentDartsEquiv : (Σ c : Component M, ComponentDart M c) ≃ Dart E where
  toFun := fun x => x.2.val
  invFun := fun d => ⟨componentOf M d, ⟨d, rfl⟩⟩
  left_inv := by
    rintro ⟨c, ⟨d, hd⟩⟩
    subst c
    rfl
  right_inv := fun _ => rfl

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ComponentOrbits

variable {E : Type u} (M : RotationMap E) [Finite E]

theorem component_rotation_cycle (a b : Dart E) (h : M.rotation.SameCycle a b) :
    componentOf M a = componentOf M b :=
  (componentOf_eq_iff M a b).mpr (M.walk_of_sameCycle h)

theorem component_face_cycle (a b : Dart E) (h : M.facePerm.SameCycle a b) :
    componentOf M a = componentOf M b :=
  (componentOf_eq_iff M a b).mpr ((M.dual_walk_iff a b).mp (M.dual.walk_of_sameCycle h))

theorem componentRotation_eq_fiberPerm (c : Component M) :
    componentRotation M c = M.rotation.subtypePerm (p := fun a => componentOf M a = c) (fun a => by rw [componentOf_rotation M a]) := by
  apply Equiv.ext
  intro d
  apply Subtype.ext
  rfl

noncomputable def componentVertexEquiv (c : Component M) :
    (componentMap M c).Vertex ≃ {q : M.Vertex // vertexComponent M q = c} := by
  have h := transportClasses (componentDartEquiv M c).symm (componentRotation M c)
  have h2 := fiberOrbitEquiv M.rotation (componentOf M) (component_rotation_cycle M)
    (componentOf_rotation M) c
  rw [← componentRotation_eq_fiberPerm M c] at h2
  exact h.symm.trans h2

end ComponentOrbits

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u
variable {E : Type u} (M : RotationMap E) [Finite E]

theorem componentFacePerm_eq (c : Component M) :
    (componentDartEquiv M c).permCongr (componentMap M c).facePerm =
      M.facePerm.subtypePerm (p := fun a => componentOf M a = c) (fun a => by rw [componentOf_facePerm M a]) := by
  apply Equiv.ext
  intro d
  obtain ⟨a, rfl⟩ := (componentDartEquiv M c).surjective d
  simp only [Equiv.permCongr_def, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Subtype.ext
  change componentDartInclusion M c ((componentMap M c).facePerm a) =
    M.facePerm (componentDartInclusion M c a)
  exact componentDartInclusion_facePerm M c a

noncomputable def componentFaceEquiv (c : Component M) :
    (componentMap M c).Face ≃ {q : M.Face // faceComponent M q = c} := by
  have h := transportClasses (componentDartEquiv M c) (componentMap M c).facePerm
  have h2 := fiberOrbitEquiv M.facePerm (componentOf M) (component_face_cycle M)
    (componentOf_facePerm M) c
  rw [componentFacePerm_eq M c] at h
  exact h.trans h2

theorem dual_edgeComponent (e : E) :
    dualComponentEquiv M (edgeComponent M e) = edgeComponent M.dual e := rfl

def dualComponentEdgeEquiv (c : Component M) :
    ComponentEdge M c ≃ ComponentEdge M.dual (dualComponentEquiv M c) where
  toFun := fun e => ⟨e.val, (dual_edgeComponent M e.val).symm.trans
    (congrArg (dualComponentEquiv M) e.property)⟩
  invFun := fun e => ⟨e.val, (dualComponentEquiv M).injective
    ((dual_edgeComponent M e.val).trans e.property)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def dualComponentDartEquiv (c : Component M) :
    Dart (ComponentEdge M c) ≃
      Dart (ComponentEdge M.dual (dualComponentEquiv M c)) :=
  Equiv.prodCongr (dualComponentEdgeEquiv M c) (Equiv.refl Bool)

theorem dualComponentDartEquiv_inclusion (c : Component M)
    (d : Dart (ComponentEdge M c)) :
    componentDartInclusion M.dual (dualComponentEquiv M c)
      (dualComponentDartEquiv M c d) = componentDartInclusion M c d := rfl

def componentDualIso (c : Component M) :
    MapIso (componentMap M c).dual
      (componentMap M.dual (dualComponentEquiv M c)) where
  darts := dualComponentDartEquiv M c
  rotation_comm := by
    intro d
    apply componentDartInclusion_injective M.dual (dualComponentEquiv M c)
    change componentDartInclusion M.dual (dualComponentEquiv M c)
      (dualComponentDartEquiv M c ((componentMap M c).facePerm d)) =
      componentDartInclusion M.dual (dualComponentEquiv M c)
        ((componentMap M.dual (dualComponentEquiv M c)).rotation (dualComponentDartEquiv M c d))
    rw [dualComponentDartEquiv_inclusion, componentDartInclusion_facePerm,
      componentDartInclusion_rotation, dualComponentDartEquiv_inclusion]
    rfl
  reverse_comm := by
    rintro ⟨e, b⟩
    cases b <;> rfl

theorem componentDual_euler (c : Component M) :
    (componentMap M.dual (dualComponentEquiv M c)).eulerCharacteristic =
      (componentMap M c).eulerCharacteristic := by
  rw [← (componentDualIso M c).euler_eq, RotationMap.euler_dual]

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u v
open scoped BigOperators

section Counting

variable {E : Type u} (M : RotationMap E) [Finite E]

instance finiteComponentEdge (c : Component M) : Finite (ComponentEdge M c) := by
  unfold ComponentEdge
  infer_instance

noncomputable def componentVerticesEquiv :
    (Σ c : Component M, (componentMap M c).Vertex) ≃ M.Vertex :=
  (Equiv.sigmaCongrRight (componentVertexEquiv M)).trans (Equiv.sigmaFiberEquiv (vertexComponent M))

noncomputable def componentFacesEquiv :
    (Σ c : Component M, (componentMap M c).Face) ≃ M.Face :=
  (Equiv.sigmaCongrRight (componentFaceEquiv M)).trans (Equiv.sigmaFiberEquiv (faceComponent M))

theorem card_edges_components [Fintype (Component M)] :
    Nat.card E = ∑ c : Component M, Nat.card (ComponentEdge M c) := by
  exact (Nat.card_congr (componentEdgesEquiv M)).symm.trans Nat.card_sigma

theorem card_vertices_components [Fintype (Component M)] :
    Nat.card M.Vertex = ∑ c : Component M, Nat.card (componentMap M c).Vertex := by
  let (c : Component M) : Finite (componentMap M c).Vertex := (componentMap M c).finite_vertex
  exact (Nat.card_congr (componentVerticesEquiv M)).symm.trans Nat.card_sigma

theorem card_faces_components [Fintype (Component M)] :
    Nat.card M.Face = ∑ c : Component M, Nat.card (componentMap M c).Face := by
  let (c : Component M) : Finite (componentMap M c).Face := (componentMap M c).finite_face
  exact (Nat.card_congr (componentFacesEquiv M)).symm.trans Nat.card_sigma

theorem euler_components [Fintype (Component M)] :
    M.eulerCharacteristic = ∑ c : Component M, (componentMap M c).eulerCharacteristic := by
  simp only [RotationMap.eulerCharacteristic]
  rw [card_vertices_components M, card_edges_components M, card_faces_components M]
  push_cast
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]

noncomputable def vertexDegree (q : M.Vertex) : ℕ :=
  Nat.card {d : Dart E // M.vertexOf d = q}

noncomputable def faceDegree (q : M.Face) : ℕ :=
  Nat.card {d : Dart E // M.faceOf d = q}

theorem vertexDegree_pos (q : M.Vertex) : 0 < vertexDegree M q := by
  obtain ⟨d, hd⟩ := M.vertexOf_surjective q
  let : Nonempty {d : Dart E // M.vertexOf d = q} := ⟨⟨d, hd⟩⟩
  exact Nat.card_pos

theorem faceDegree_pos (q : M.Face) : 0 < faceDegree M q := by
  obtain ⟨d, hd⟩ := M.faceOf_surjective q
  let : Nonempty {d : Dart E // M.faceOf d = q} := ⟨⟨d, hd⟩⟩
  exact Nat.card_pos

theorem sum_vertexDegree [Fintype M.Vertex] :
    ∑ q : M.Vertex, vertexDegree M q = 2 * Nat.card E := by
  change (∑ q : M.Vertex, Nat.card {d : Dart E // M.vertexOf d = q}) = _
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv M.vertexOf)]
  change Nat.card (E × Bool) = _
  rw [Nat.card_prod]
  simp [Nat.mul_comm]

theorem sum_faceDegree [Fintype M.Face] :
    ∑ q : M.Face, faceDegree M q = 2 * Nat.card E := by
  change (∑ q : M.Face, Nat.card {d : Dart E // M.faceOf d = q}) = _
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv M.faceOf)]
  change Nat.card (E × Bool) = _
  rw [Nat.card_prod]
  simp [Nat.mul_comm]

omit [Finite E] in
theorem dual_vertexDegree (q : M.Face) :
    vertexDegree M.dual q = faceDegree M q := rfl

end Counting

end Theorie.Reseaux

namespace Theorie.Reseaux

universe u

section ConnectedComponentCount

variable {E : Type u} [Finite E] (M : RotationMap E)

theorem componentCount_eq_one_of_connected (h : M.DartConnected) :
    componentCount M = 1 := by
  have hn : Nonempty (Component M) := by
    obtain ⟨e⟩ := h.1
    exact ⟨componentOf M (e, false)⟩
  have hs : Subsingleton (Component M) := by
    constructor
    intro c d
    obtain ⟨a, rfl⟩ := componentOf_surjective M c
    obtain ⟨b, rfl⟩ := componentOf_surjective M d
    exact (componentOf_eq_iff M a b).mpr (h.2 a b)
  let := hn
  let := hs
  unfold componentCount
  exact Nat.card_unique

theorem componentMap_componentCount (c : Component M) :
    componentCount (componentMap M c) = 1 :=
  componentCount_eq_one_of_connected _ (componentMap_connected M c)

end ConnectedComponentCount

end Theorie.Reseaux

namespace Theorie.Reseaux

universe u

variable {E : Type u} [Finite E]

theorem dartConnected_of_componentCount_eq_one
    (N : RotationMap E) (h : componentCount N = 1) : N.DartConnected := by
  have hc : Nat.card (Component N) = 1 := h
  have hpos : 0 < Nat.card (Component N) := by omega
  have hne : Nonempty (Component N) := (Nat.card_pos_iff.mp hpos).1
  classical
  let : Fintype (Component N) := Fintype.ofFinite _
  have hf : Fintype.card (Component N) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact hc
  have hl : Fintype.card (Component N) ≤ 1 := by omega
  have hs : Subsingleton (Component N) := ⟨Fintype.card_le_one_iff.mp hl⟩
  constructor
  · obtain ⟨q⟩ := hne
    obtain ⟨d, hd⟩ := componentOf_surjective N q
    exact ⟨d.1⟩
  · intro a b
    exact (componentOf_eq_iff N a b).mp (Subsingleton.elim _ _)

theorem componentCount_eq_one_iff_connected (M : RotationMap E) :
    componentCount M = 1 ↔ M.DartConnected :=
  ⟨dartConnected_of_componentCount_eq_one M, componentCount_eq_one_of_connected M⟩

end Theorie.Reseaux
