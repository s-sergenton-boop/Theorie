import Graphes.MapDuality

/-! # Isomorphisms of oriented combinatorial maps. -/

namespace Theorie.Reseaux

universe u v w

structure MapIso {E : Type u} {F : Type v}
    (M : RotationMap E) (N : RotationMap F) where
  darts : Dart E ≃ Dart F
  rotation_comm : ∀ d, darts (M.rotation d) = N.rotation (darts d)
  reverse_comm : ∀ d, darts (Dart.reverse d) = Dart.reverse (darts d)

namespace MapIso

variable {E : Type u} {F : Type v} {H : Type w}
variable {M : RotationMap E} {N : RotationMap F} {P : RotationMap H}

def refl (M : RotationMap E) : MapIso M M where
  darts := Equiv.refl _
  rotation_comm := fun _ => rfl
  reverse_comm := fun _ => rfl

def symm (i : MapIso M N) : MapIso N M where
  darts := i.darts.symm
  rotation_comm := by
    intro d
    apply i.darts.injective
    simp only [Equiv.apply_symm_apply, i.rotation_comm]
  reverse_comm := by
    intro d
    apply i.darts.injective
    simp only [Equiv.apply_symm_apply, i.reverse_comm]

def trans (i : MapIso M N) (j : MapIso N P) : MapIso M P where
  darts := i.darts.trans j.darts
  rotation_comm := by
    intro d
    change j.darts (i.darts (M.rotation d)) = P.rotation (j.darts (i.darts d))
    rw [i.rotation_comm, j.rotation_comm]
  reverse_comm := by
    intro d
    change j.darts (i.darts (Dart.reverse d)) = Dart.reverse (j.darts (i.darts d))
    rw [i.reverse_comm, j.reverse_comm]

theorem face_comm (i : MapIso M N) (d : Dart E) :
    i.darts (M.facePerm d) = N.facePerm (i.darts d) := by
  simp only [RotationMap.facePerm_apply, i.rotation_comm, i.reverse_comm]

def dual (i : MapIso M N) : MapIso M.dual N.dual where
  darts := i.darts
  rotation_comm := i.face_comm
  reverse_comm := i.reverse_comm

theorem transport_rotation (i : MapIso M N) :
    i.darts.permCongr M.rotation = N.rotation := by
  apply Equiv.ext
  intro d
  obtain ⟨a, rfl⟩ := i.darts.surjective d
  simp [Equiv.permCongr_def, i.rotation_comm]

theorem transport_facePerm (i : MapIso M N) :
    i.darts.permCongr M.facePerm = N.facePerm := i.dual.transport_rotation

theorem vertex_sameCycle_iff (i : MapIso M N) (a b : Dart E) :
    N.rotation.SameCycle (i.darts a) (i.darts b) ↔ M.rotation.SameCycle a b := by
  rw [← i.transport_rotation, PermutationOrbits.permCongr_sameCycle_iff]

theorem face_sameCycle_iff (i : MapIso M N) (a b : Dart E) :
    N.facePerm.SameCycle (i.darts a) (i.darts b) ↔ M.facePerm.SameCycle a b :=
  i.dual.vertex_sameCycle_iff a b

noncomputable def vertexEquiv (i : MapIso M N) : M.Vertex ≃ N.Vertex := by
  apply PermutationOrbits.labelEquiv M.rotation (fun d => N.vertexOf (i.darts d))
  constructor
  · intro q
    obtain ⟨b, hb⟩ := N.vertexOf_surjective q
    obtain ⟨a, ha⟩ := i.darts.surjective b
    exact ⟨a, by simpa only [ha] using hb⟩
  · intro a b
    change N.vertexOf (i.darts a) = N.vertexOf (i.darts b) ↔ _
    rw [N.vertexOf_eq_iff, i.vertex_sameCycle_iff]

noncomputable def faceEquiv (i : MapIso M N) : M.Face ≃ N.Face :=
  i.dual.vertexEquiv

@[simp] theorem vertexEquiv_vertexOf (i : MapIso M N) (d : Dart E) :
    i.vertexEquiv (M.vertexOf d) = N.vertexOf (i.darts d) := rfl

@[simp] theorem faceEquiv_faceOf (i : MapIso M N) (d : Dart E) :
    i.faceEquiv (M.faceOf d) = N.faceOf (i.darts d) := rfl

end MapIso
end Theorie.Reseaux

namespace Theorie.Reseaux.MapIso

universe u v
variable {E : Type u} {F : Type v}
variable {M : RotationMap E} {N : RotationMap F}

theorem edgeOf_dart (i : MapIso M N) (d : Dart E) :
    (i.darts d).1 = (i.darts (d.1, false)).1 := by
  rcases d with ⟨e, b⟩
  cases b
  · rfl
  · change (i.darts (Dart.reverse (e, false))).1 = _
    rw [i.reverse_comm, Dart.reverse_fst]

def edgeEquiv (i : MapIso M N) : E ≃ F where
  toFun := fun e => (i.darts (e, false)).1
  invFun := fun f => (i.darts.symm (f, false)).1
  left_inv := by
    intro e
    change (i.symm.darts ((i.darts (e, false)).1, false)).1 = e
    rw [← i.symm.edgeOf_dart (i.darts (e, false))]
    change (i.darts.symm (i.darts (e, false))).1 = e
    simp
  right_inv := by
    intro f
    change (i.darts ((i.darts.symm (f, false)).1, false)).1 = f
    rw [← i.edgeOf_dart (i.darts.symm (f, false))]
    simp

@[simp] theorem edgeEquiv_dart (i : MapIso M N) (d : Dart E) :
    i.edgeEquiv d.1 = (i.darts d).1 := (i.edgeOf_dart d).symm

theorem primal_origin (i : MapIso M N) (d : Dart E) :
    i.vertexEquiv (M.toNetwork.dartOrigin d) = N.toNetwork.dartOrigin (i.darts d) := by
  simp

theorem primal_target (i : MapIso M N) (d : Dart E) :
    i.vertexEquiv (M.toNetwork.dartTarget d) = N.toNetwork.dartTarget (i.darts d) := by
  rw [← Network.dartOrigin_reverse, i.primal_origin, i.reverse_comm, Network.dartOrigin_reverse]

theorem dual_origin (i : MapIso M N) (d : Dart E) :
    i.faceEquiv (M.dualNetwork.dartOrigin d) = N.dualNetwork.dartOrigin (i.darts d) :=
  i.dual.primal_origin d

theorem dual_target (i : MapIso M N) (d : Dart E) :
    i.faceEquiv (M.dualNetwork.dartTarget d) = N.dualNetwork.dartTarget (i.darts d) :=
  i.dual.primal_target d

theorem primal_adj (i : MapIso M N) {x y : M.Vertex}
    (h : M.toNetwork.Adj x y) : N.toNetwork.Adj (i.vertexEquiv x) (i.vertexEquiv y) := by
  rcases h with ⟨e, hx, hy⟩ | ⟨e, hx, hy⟩
  · have h1 := i.primal_origin (e, false)
    have h2 := i.primal_target (e, false)
    rw [Network.dartOrigin_false, hx] at h1
    rw [Network.dartTarget_false, hy] at h2
    rw [h1, h2]
    exact N.toNetwork.dartOrigin_adj _
  · have h1 := i.primal_origin (e, true)
    have h2 := i.primal_target (e, true)
    rw [Network.dartOrigin_true, hy] at h1
    rw [Network.dartTarget_true, hx] at h2
    rw [h1, h2]
    exact N.toNetwork.dartOrigin_adj _

theorem vertexEquiv_symm_apply (i : MapIso M N) (x : M.Vertex) :
    i.symm.vertexEquiv (i.vertexEquiv x) = x := by
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective x
  simp [MapIso.symm]

theorem primal_adj_iff (i : MapIso M N) (x y : M.Vertex) :
    N.toNetwork.Adj (i.vertexEquiv x) (i.vertexEquiv y) ↔ M.toNetwork.Adj x y := by
  constructor
  · intro h
    have hh := i.symm.primal_adj h
    rw [i.vertexEquiv_symm_apply, i.vertexEquiv_symm_apply] at hh
    exact hh
  · exact i.primal_adj

theorem dual_adj_iff (i : MapIso M N) (x y : M.Face) :
    N.dualNetwork.Adj (i.faceEquiv x) (i.faceEquiv y) ↔ M.dualNetwork.Adj x y :=
  i.dual.primal_adj_iff x y

theorem card_edges (i : MapIso M N) : Nat.card E = Nat.card F :=
  Nat.card_congr i.edgeEquiv

theorem card_vertices (i : MapIso M N) : Nat.card M.Vertex = Nat.card N.Vertex :=
  Nat.card_congr i.vertexEquiv

theorem card_faces (i : MapIso M N) : Nat.card M.Face = Nat.card N.Face :=
  Nat.card_congr i.faceEquiv

theorem euler_eq (i : MapIso M N) :
    M.eulerCharacteristic = N.eulerCharacteristic := by
  unfold RotationMap.eulerCharacteristic
  rw [i.card_vertices, i.card_edges, i.card_faces]

end Theorie.Reseaux.MapIso
