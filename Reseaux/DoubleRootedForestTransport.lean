import Graphes.DoubleRootedForests
import Fondations.OrderedEnumerationTransport
import Reseaux.GroupesCritiques.VertexCriticalRelabelling
import Reseaux.GroupesCritiques.SignedPolarDuality
import Reseaux.EdgeReorientation

/-! # Transport of double-rooted forests -/

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Rooted forests are invariant under independent edge reversals. -/
theorem Network.isRootedForest_reorient_iff [Fintype V] [DecidableEq V]
    (G : Network V E) (P : Finset V) (m : E → Bool) :
    (G.reorient m).IsRootedForest P ↔ G.IsRootedForest P := by
  rw [(G.reorient m).isRootedForest_iff_reachesBoundary_card P,
    G.isRootedForest_iff_reachesBoundary_card P]
  have hr : (G.reorient m).ReachesBoundary P ↔ G.ReachesBoundary P := by
    constructor
    · intro h v
      obtain ⟨p, hp, hvp⟩ := h v
      exact ⟨p, hp, (G.reorient_reaches_iff m v p).mp hvp⟩
    · intro h v
      obtain ⟨p, hp, hvp⟩ := h v
      exact ⟨p, hp, (G.reorient_reaches_iff m v p).mpr hvp⟩
  rw [hr]

/-- Double-rooted forests are invariant under edge reorientation. -/
theorem Network.isDoubleRootedForest_reorient_iff [Fintype V] [DecidableEq V]
    (G : Network V E) (P Q : Finset V) (m : E → Bool) :
    (G.reorient m).IsDoubleRootedForest P Q ↔ G.IsDoubleRootedForest P Q := by
  unfold Network.IsDoubleRootedForest
  rw [G.isRootedForest_reorient_iff P m, G.isRootedForest_reorient_iff Q m]

/-- The component matching itself is unchanged by reorientation. -/
theorem Network.rootCorrespondence_reorient
    (G : Network V E) (P Q : Finset V) (m : E → Bool)
    (h : G.IsDoubleRootedForest P Q)
    (hm : (G.reorient m).IsDoubleRootedForest P Q) :
    (G.reorient m).rootCorrespondence P Q hm = G.rootCorrespondence P Q h := by
  apply Equiv.ext
  intro p
  symm
  apply G.rootCorrespondence_unique P Q h p _
  exact (G.reorient_reaches_iff m _ _).mp
    ((G.reorient m).reaches_rootCorrespondence P Q hm p)

#print axioms Network.isRootedForest_reorient_iff
#print axioms Network.isDoubleRootedForest_reorient_iff
#print axioms Network.rootCorrespondence_reorient

omit [Fintype E] [DecidableEq E] in
/-- Edge relabelling preserves reachability. -/
theorem Network.reindexEdges_reaches_iff {F : Type*}
    (G : Network V F) (e : E ≃ F) (a b : V) :
    (G.reindexEdges e).Reaches a b ↔ G.Reaches a b := by
  constructor
  · intro h
    apply (G.reindexEdges e).reaches_transfer_of_edgePaths G _ h
    intro i
    exact Relation.ReflTransGen.single (Or.inl ⟨e i, rfl, rfl⟩)
  · intro h
    apply G.reaches_transfer_of_edgePaths (G.reindexEdges e) _ h
    intro i
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨e.symm i, by simp [Network.reindexEdges], by simp [Network.reindexEdges]⟩

/-- Edge relabelling preserves rooted forests. -/
theorem Network.isRootedForest_reindexEdges_iff {F : Type*}
    [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]
    (G : Network V F) (e : E ≃ F) (P : Finset V) :
    (G.reindexEdges e).IsRootedForest P ↔ G.IsRootedForest P := by
  rw [(G.reindexEdges e).isRootedForest_iff_reachesBoundary_card P,
    G.isRootedForest_iff_reachesBoundary_card P, Fintype.card_congr e]
  have hr : (G.reindexEdges e).ReachesBoundary P ↔ G.ReachesBoundary P := by
    constructor
    · intro h v
      obtain ⟨p, hp, hvp⟩ := h v
      exact ⟨p, hp, (G.reindexEdges_reaches_iff e v p).mp hvp⟩
    · intro h v
      obtain ⟨p, hp, hvp⟩ := h v
      exact ⟨p, hp, (G.reindexEdges_reaches_iff e v p).mpr hvp⟩
  rw [hr]

/-- Edge relabelling preserves double-rooted forests. -/
theorem Network.isDoubleRootedForest_reindexEdges_iff {F : Type*}
    [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]
    (G : Network V F) (e : E ≃ F) (P Q : Finset V) :
    (G.reindexEdges e).IsDoubleRootedForest P Q ↔ G.IsDoubleRootedForest P Q := by
  unfold Network.IsDoubleRootedForest
  rw [G.isRootedForest_reindexEdges_iff e P, G.isRootedForest_reindexEdges_iff e Q]

/-- Edge relabelling preserves the component matching. -/
theorem Network.rootCorrespondence_reindexEdges {F : Type*}
    [Fintype F] [DecidableEq F]
    (G : Network V F) (e : E ≃ F) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q)
    (he : (G.reindexEdges e).IsDoubleRootedForest P Q) :
    (G.reindexEdges e).rootCorrespondence P Q he = G.rootCorrespondence P Q h := by
  apply Equiv.ext
  intro p
  symm
  apply G.rootCorrespondence_unique P Q h p _
  exact (G.reindexEdges_reaches_iff e _ _).mp
    ((G.reindexEdges e).reaches_rootCorrespondence P Q he p)

#print axioms Network.reindexEdges_reaches_iff
#print axioms Network.isRootedForest_reindexEdges_iff
#print axioms Network.isDoubleRootedForest_reindexEdges_iff
#print axioms Network.rootCorrespondence_reindexEdges


omit [Fintype E] [DecidableEq E] in
/-- Vertex relabelling transports adjacency. -/
theorem Network.reindexVertices_adj_iff {U : Type*}
    (G : Network V E) (e : U ≃ V) (a b : U) :
    (G.reindexVertices e).Adj a b ↔ G.Adj (e a) (e b) := by
  have hs (x y : U) : (G.reindexVertices e).Step x y ↔ G.Step (e x) (e y) := by
    constructor
    · rintro ⟨i, hi, hj⟩
      exact ⟨i, by simpa [Network.reindexVertices] using congrArg e hi,
        by simpa [Network.reindexVertices] using congrArg e hj⟩
    · rintro ⟨i, hi, hj⟩
      exact ⟨i, by simp [Network.reindexVertices, hi],
        by simp [Network.reindexVertices, hj]⟩
  unfold Network.Adj
  rw [hs a b, hs b a]

omit [Fintype E] [DecidableEq E] in
/-- Vertex relabelling transports reachability in both directions. -/
theorem Network.reindexVertices_reaches_iff {U : Type*}
    (G : Network V E) (e : U ≃ V) (a b : U) :
    (G.reindexVertices e).Reaches a b ↔ G.Reaches (e a) (e b) := by
  constructor
  · intro h
    exact Relation.ReflTransGen.lift e (fun x y hxy =>
      (G.reindexVertices_adj_iff e x y).mp hxy) a b h
  · intro h
    have hh : (G.reindexVertices e).Reaches (e.symm (e a)) (e.symm (e b)) :=
      Relation.ReflTransGen.lift e.symm (fun x y hxy =>
        (G.reindexVertices_adj_iff e (e.symm x) (e.symm y)).mpr
          (by simpa using hxy)) (e a) (e b) h
    simpa using hh

#print axioms Network.reindexVertices_adj_iff
#print axioms Network.reindexVertices_reaches_iff


/-- Vertex relabelling preserves rooted forests with transported boundaries. -/
theorem Network.isRootedForest_reindexVertices_iff {U : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : Network V E) (e : U ≃ V) (P : Finset U) (Q : Finset V)
    (hP : ∀ u : U, u ∈ P ↔ e u ∈ Q) :
    (G.reindexVertices e).IsRootedForest P ↔ G.IsRootedForest Q := by
  have ec : {u : U // u ∉ P} ≃ {v : V // v ∉ Q} :=
    e.subtypeEquiv (fun u => not_congr (hP u))
  have hc := Fintype.card_congr ec
  have hr : (G.reindexVertices e).ReachesBoundary P ↔ G.ReachesBoundary Q := by
    constructor
    · intro h v
      obtain ⟨p, hp, hvp⟩ := h (e.symm v)
      refine ⟨e p, (hP p).mp hp, ?_⟩
      simpa using (G.reindexVertices_reaches_iff e (e.symm v) p).mp hvp
    · intro h u
      obtain ⟨q, hq, huq⟩ := h (e u)
      refine ⟨e.symm q, (hP (e.symm q)).mpr (by simpa using hq), ?_⟩
      apply (G.reindexVertices_reaches_iff e u (e.symm q)).mpr
      simpa using huq
  rw [(G.reindexVertices e).isRootedForest_iff_reachesBoundary_card P,
    G.isRootedForest_iff_reachesBoundary_card Q, hr, hc]

/-- Vertex relabelling preserves simultaneous rooting in two boundaries. -/
theorem Network.isDoubleRootedForest_reindexVertices_iff {U : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (G : Network V E) (e : U ≃ V)
    (P Q : Finset U) (P2 Q2 : Finset V)
    (hp : ∀ u : U, u ∈ P ↔ e u ∈ P2)
    (hq : ∀ u : U, u ∈ Q ↔ e u ∈ Q2) :
    (G.reindexVertices e).IsDoubleRootedForest P Q ↔
      G.IsDoubleRootedForest P2 Q2 := by
  unfold Network.IsDoubleRootedForest
  rw [G.isRootedForest_reindexVertices_iff e P P2 hp,
    G.isRootedForest_reindexVertices_iff e Q Q2 hq]

#print axioms Network.isRootedForest_reindexVertices_iff
#print axioms Network.isDoubleRootedForest_reindexVertices_iff


/-- The component matching commutes with vertex relabelling. -/
theorem Network.rootCorrespondence_reindexVertices {U : Type*}
    (G : Network V E) (e : U ≃ V)
    (P Q : Finset U) (P2 Q2 : Finset V)
    (hp : ∀ u : U, u ∈ P ↔ e u ∈ P2)
    (hq : ∀ u : U, u ∈ Q ↔ e u ∈ Q2)
    (hU : (G.reindexVertices e).IsDoubleRootedForest P Q)
    (hV : G.IsDoubleRootedForest P2 Q2) :
    ((G.reindexVertices e).rootCorrespondence P Q hU).trans (e.subtypeEquiv hq) =
      (e.subtypeEquiv hp).trans (G.rootCorrespondence P2 Q2 hV) := by
  apply (G.reindexVertices e).rootCorrespondence_transport G P Q P2 Q2
    hU hV e (e.subtypeEquiv hp) (e.subtypeEquiv hq)
  · intro p
    rfl
  · intro q
    rfl
  · intro a b hab
    exact (G.reindexVertices_reaches_iff e a b).mp hab

#print axioms Network.rootCorrespondence_reindexVertices

/-- Increasing vertex relabellings preserve the permutation of root ranks. -/
theorem Network.rootCorrespondencePerm_reindexVertices {U : Type*}
    [LinearOrder U] [LinearOrder V]
    (G : Network V E) (e : U ≃ V) (he : StrictMono e)
    (P Q : Finset U) (P2 Q2 : Finset V)
    (hp : ∀ u : U, u ∈ P ↔ e u ∈ P2)
    (hq : ∀ u : U, u ∈ Q ↔ e u ∈ Q2)
    (hU : (G.reindexVertices e).IsDoubleRootedForest P Q)
    (hV : G.IsDoubleRootedForest P2 Q2)
    (hcU : Q.card = P.card) (hcV : Q2.card = P2.card)
    (hc : P.card = P2.card) (i : Fin P.card) :
    Fin.cast hc ((G.reindexVertices e).rootCorrespondencePerm P Q hU hcU i) =
      G.rootCorrespondencePerm P2 Q2 hV hcV (Fin.cast hc i) := by
  let j := (G.reindexVertices e).rootCorrespondencePerm P Q hU hcU i
  have hp0 : e (P.orderEmbOfFin rfl i) =
      P2.orderEmbOfFin rfl (Fin.cast hc i) := by
    exact (orderEmbOfFin_transport P P2 e he hp rfl hc.symm i).trans
      (orderEmbOfFin_cast P2 hc.symm rfl hc i)
  have hq0 : e (Q.orderEmbOfFin hcU j) =
      Q2.orderEmbOfFin hcV (Fin.cast hc j) := by
    have hh := orderEmbOfFin_transport Q Q2 e he hq hcU (hcV.trans hc.symm) j
    exact hh.trans (orderEmbOfFin_cast Q2 (hcV.trans hc.symm) hcV hc j)
  apply (Q2.orderEmbOfFin hcV).injective
  rw [← hq0]
  have hu := (G.reindexVertices e).rootCorrespondencePerm_spec P Q hU hcU i
  have hv := G.rootCorrespondencePerm_spec P2 Q2 hV hcV (Fin.cast hc i)
  have ht := congrArg (fun f : ↥P ≃ ↥Q2 => (f ((P.orderIsoOfFin rfl) i)).val)
    (G.rootCorrespondence_reindexVertices e P Q P2 Q2 hp hq hU hV)
  change e ((G.reindexVertices e).rootCorrespondence P Q hU ((P.orderIsoOfFin rfl) i)).val =
    (G.rootCorrespondence P2 Q2 hV ((e.subtypeEquiv hp) ((P.orderIsoOfFin rfl) i))).val at ht
  have hpp : (e.subtypeEquiv hp) ((P.orderIsoOfFin rfl) i) =
      (P2.orderIsoOfFin rfl) (Fin.cast hc i) := by
    apply Subtype.ext
    exact hp0
  rw [hpp] at ht
  exact (congrArg e (congrArg Subtype.val hu)).trans (ht.trans (congrArg Subtype.val hv).symm)

#print axioms Network.rootCorrespondencePerm_reindexVertices

/-- Increasing vertex relabellings preserve the sign of the root matching. -/
theorem Network.rootCorrespondenceSign_reindexVertices {U : Type*}
    [LinearOrder U] [LinearOrder V]
    (G : Network V E) (e : U ≃ V) (he : StrictMono e)
    (P Q : Finset U) (P2 Q2 : Finset V)
    (hp : ∀ u : U, u ∈ P ↔ e u ∈ P2)
    (hq : ∀ u : U, u ∈ Q ↔ e u ∈ Q2)
    (hU : (G.reindexVertices e).IsDoubleRootedForest P Q)
    (hV : G.IsDoubleRootedForest P2 Q2)
    (hcU : Q.card = P.card) (hcV : Q2.card = P2.card)
    (hc : P.card = P2.card) :
    Equiv.Perm.sign ((G.reindexVertices e).rootCorrespondencePerm P Q hU hcU) =
      Equiv.Perm.sign (G.rootCorrespondencePerm P2 Q2 hV hcV) := by
  apply sign_finPerm_of_cast_commutes hc
  intro i
  exact G.rootCorrespondencePerm_reindexVertices e he P Q P2 Q2
    hp hq hU hV hcU hcV hc i

#print axioms Network.rootCorrespondenceSign_reindexVertices


end Theorie.Reseaux
