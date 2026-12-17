import Graphes.RotationMaps

/-! # Connectivity of oriented maps
Rotation and reversal generate the walks of a map. A finite cycle can be
traversed in the forward direction, so the two generators suffice. -/
open Relation
namespace Theorie.Reseaux.RotationMap
variable {E : Type*} (M : RotationMap E)

def Move (d e : Dart E) : Prop := e = M.rotation d ∨ e = Dart.reverse d

def Walk (d e : Dart E) : Prop := ReflTransGen M.Move d e

def DartConnected : Prop := Nonempty E ∧ ∀ d e, M.Walk d e

theorem walk_rotation (d : Dart E) : M.Walk d (M.rotation d) :=
  ReflTransGen.single (Or.inl rfl)

theorem walk_reverse (d : Dart E) : M.Walk d (Dart.reverse d) :=
  ReflTransGen.single (Or.inr rfl)

theorem walk_pow (d : Dart E) (k : ℕ) : M.Walk d ((M.rotation ^ k) d) := by
  induction k with
  | zero =>
    rw [pow_zero]
    change M.Walk d d
    exact ReflTransGen.refl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (M.walk_rotation _)

theorem walk_of_sameCycle [Finite E] {d e : Dart E} (h : M.rotation.SameCycle d e) : M.Walk d e := by
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  rw [← hk]
  exact M.walk_pow d k

theorem walk_of_vertexOf_eq [Finite E] {d e : Dart E} (h : M.vertexOf d = M.vertexOf e) : M.Walk d e :=
  M.walk_of_sameCycle ((M.vertexOf_eq_iff d e).mp h)

theorem dual_walk_rotation (d : Dart E) : M.dual.Walk d (M.rotation d) := by
  have h : M.dual.Walk d (M.dual.rotation (Dart.reverse d)) :=
    (M.dual.walk_reverse d).trans (M.dual.walk_rotation (Dart.reverse d))
  rw [dual_rotation, facePerm_reverse] at h
  exact h

theorem dual_walk_of_walk {d e : Dart E} (h : M.Walk d e) : M.dual.Walk d e := by
  change ReflTransGen M.Move d e at h
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail a b hpath hstep ih =>
    rcases hstep with h | h
    · rw [h]; exact ih.trans (M.dual_walk_rotation a)
    · rw [h]; exact ih.trans (M.dual.walk_reverse a)

theorem dual_walk_iff (d e : Dart E) : M.dual.Walk d e ↔ M.Walk d e := by
  constructor
  · intro h
    simpa only [dual_dual] using M.dual.dual_walk_of_walk h
  · exact M.dual_walk_of_walk

theorem dual_connected_iff : M.dual.DartConnected ↔ M.DartConnected := by
  constructor
  · intro h
    exact ⟨h.1,fun d e => (M.dual_walk_iff d e).mp (h.2 d e)⟩
  · intro h
    exact ⟨h.1,fun d e => (M.dual_walk_iff d e).mpr (h.2 d e)⟩

/-- The projection of a dart walk is an undirected network path, allowing
stationary steps at a vertex. -/
theorem reaches_of_walk {V : Type*} {G : Network V E} (hG : M.Realizes G)
    {d e : Dart E} (h : M.Walk d e) : G.Reaches (G.dartOrigin d) (G.dartOrigin e) := by
  change ReflTransGen M.Move d e at h
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail a b hpath hstep ih =>
    rcases hstep with h | h
    · rw [h,M.realizes_origin_rotation hG]
      exact ih
    · rw [h]
      exact ih.trans (ReflTransGen.single (G.dartOrigin_adj a))

/-- A network path lifts to a dart walk once the starting and ending darts
are fixed. Exact orbit fibres are essential for this converse. -/
theorem walk_of_reaches [Finite E] {V : Type*} {G : Network V E} (hG : M.Realizes G)
    (d e : Dart E) (h : G.Reaches (G.dartOrigin d) (G.dartOrigin e)) : M.Walk d e := by
  have same (a b : Dart E) (he : G.dartOrigin a = G.dartOrigin b) : M.Walk a b :=
    M.walk_of_sameCycle ((hG.2 a b).mp he)
  have lift : ∀ v, G.Reaches (G.dartOrigin d) v →
      ∀ f : Dart E, G.dartOrigin f = v → M.Walk d f := by
    intro v hv
    change ReflTransGen G.Adj (G.dartOrigin d) v at hv
    induction hv with
    | refl =>
      intro f hf
      exact same d f hf.symm
    | @tail a b hpath hstep ih =>
      intro f hf
      rcases hstep with ⟨i,hi,hj⟩ | ⟨i,hi,hj⟩
      · have hd : M.Walk d (i,false) := ih (i,false) hi
        exact (hd.trans (M.walk_reverse (i,false))).trans
          (same (i,true) f (hj.trans hf.symm))
      · have hd : M.Walk d (i,true) := ih (i,true) hj
        exact (hd.trans (M.walk_reverse (i,true))).trans
          (same (i,false) f (hi.trans hf.symm))
  exact lift _ h e rfl

theorem walk_iff_reaches [Finite E] {V : Type*} {G : Network V E} (hG : M.Realizes G)
    (d e : Dart E) : M.Walk d e ↔ G.Reaches (G.dartOrigin d) (G.dartOrigin e) :=
  ⟨M.reaches_of_walk hG,M.walk_of_reaches hG d e⟩

theorem connected_iff_network_reaches [Finite E] {V : Type*} {G : Network V E} (hG : M.Realizes G) :
    M.DartConnected ↔ Nonempty V ∧ ∀ u v, G.Reaches u v := by
  constructor
  · intro h
    obtain ⟨e⟩ := h.1
    refine ⟨⟨G.tail e⟩,?_⟩
    intro u v
    obtain ⟨d,hd⟩ := hG.1 u
    obtain ⟨f,hf⟩ := hG.1 v
    rw [← hd,← hf]
    exact M.reaches_of_walk hG (h.2 d f)
  · rintro ⟨⟨v⟩,h⟩
    obtain ⟨d,hd⟩ := hG.1 v
    exact ⟨⟨d.1⟩,fun a b => M.walk_of_reaches hG a b (h _ _)⟩

theorem primal_dual_reaches_iff [Finite E] {V U : Type*} {G : Network V E} {D : Network U E}
    (hG : M.Realizes G) (hD : M.dual.Realizes D) :
    (Nonempty V ∧ ∀ u v, G.Reaches u v) ↔ (Nonempty U ∧ ∀ u v, D.Reaches u v) := by
  rw [← M.connected_iff_network_reaches hG,← M.dual.connected_iff_network_reaches hD,
    M.dual_connected_iff]

end Theorie.Reseaux.RotationMap

#print axioms Theorie.Reseaux.RotationMap.Move
#print axioms Theorie.Reseaux.RotationMap.Walk
#print axioms Theorie.Reseaux.RotationMap.DartConnected
#print axioms Theorie.Reseaux.RotationMap.walk_rotation
#print axioms Theorie.Reseaux.RotationMap.walk_reverse
#print axioms Theorie.Reseaux.RotationMap.walk_pow
#print axioms Theorie.Reseaux.RotationMap.walk_of_sameCycle
#print axioms Theorie.Reseaux.RotationMap.walk_of_vertexOf_eq
#print axioms Theorie.Reseaux.RotationMap.dual_walk_rotation
#print axioms Theorie.Reseaux.RotationMap.dual_walk_of_walk
#print axioms Theorie.Reseaux.RotationMap.dual_walk_iff
#print axioms Theorie.Reseaux.RotationMap.dual_connected_iff
#print axioms Theorie.Reseaux.RotationMap.reaches_of_walk
#print axioms Theorie.Reseaux.RotationMap.walk_of_reaches
#print axioms Theorie.Reseaux.RotationMap.walk_iff_reaches
#print axioms Theorie.Reseaux.RotationMap.connected_iff_network_reaches
#print axioms Theorie.Reseaux.RotationMap.primal_dual_reaches_iff
