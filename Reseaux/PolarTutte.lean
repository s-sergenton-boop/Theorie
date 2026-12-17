import Graphes.TutteMinors
import Reseaux.ElectricalArithmetic

/-! # The polar minors recover the original tree and two-root forest counts -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E R : Type*}

/-- Lifting an indexed subset into the polar completion preserves rank. -/
theorem Network.edgeRank_addPolarEdge_map_some (G : Network V E)
    (a b : V) (S : Finset E) :
    (G.addPolarEdge a b).edgeRank (S.map Function.Embedding.some) = G.edgeRank S := by
  classical
  rw [(G.addPolarEdge a b).edgeRank_eq_span,G.edgeRank_eq_span]
  have h : (G.addPolarEdge a b).edgeColumnSpan ℚ (S.map Function.Embedding.some) =
      G.edgeColumnSpan ℚ S := by
    unfold Network.edgeColumnSpan
    apply congrArg (Submodule.span ℚ)
    ext x
    constructor
    · rintro ⟨e,rfl⟩
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp e.property
      refine ⟨⟨i,hi⟩,?_⟩
      change (G.incidence ℚ).col i = ((G.addPolarEdge a b).incidence ℚ).col e.val
      rw [← he]
      rfl
    · rintro ⟨e,rfl⟩
      exact ⟨⟨some e.val,Finset.mem_map.mpr ⟨e.val,e.property,rfl⟩⟩,rfl⟩
  rw [h]

theorem Network.rankGenerating_addPolarEdge_map_some [CommSemiring R]
    (G : Network V E) (a b : V) (S : Finset E) (x y : R) :
    (G.addPolarEdge a b).rankGenerating (S.map Function.Embedding.some) x y =
      G.rankGenerating S x y := by
  classical
  unfold Network.rankGenerating
  rw [G.edgeRank_addPolarEdge_map_some]
  symm
  refine Finset.sum_bij (fun A _ => A.map Function.Embedding.some) ?_ ?_ ?_ ?_
  · intro A hA
    apply Finset.mem_powerset.mpr
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_map.mpr ⟨i,Finset.mem_powerset.mp hA hi,rfl⟩
  · intro A _ B _ he
    simpa only [Finset.eraseNone_map_some] using congrArg (fun T : Finset (Option E) => T.eraseNone) he
  · intro T hT
    have hs := Finset.mem_powerset.mp hT
    have hn : none ∉ T := fun h => by
      have hh := hs h
      simp at hh
    have hm : T.eraseNone.map Function.Embedding.some = T := by
      rw [Finset.map_some_eraseNone,Finset.erase_eq_of_notMem hn]
    refine ⟨T.eraseNone,Finset.mem_powerset.mpr ?_,hm⟩
    intro e he
    have hh := hs (Finset.mem_eraseNone.mp he)
    simpa using hh
  · intro A _
    rw [G.edgeRank_addPolarEdge_map_some,Finset.card_map]

theorem Network.tutteValue_addPolarEdge_map_some [CommRing R]
    (G : Network V E) (a b : V) (S : Finset E) (x y : R) :
    (G.addPolarEdge a b).tutteValue (S.map Function.Embedding.some) x y =
      G.tutteValue S x y :=
  G.rankGenerating_addPolarEdge_map_some a b S _ _

variable [Fintype E] [DecidableEq E]

theorem Network.polarDelete_tutteValue [CommRing R] (G : Network V E)
    (a b : V) (x y : R) :
    ((G.addPolarEdge a b).deleteEdge none).tutteValue Finset.univ x y =
      G.tutteValue Finset.univ x y := by
  rw [(G.addPolarEdge a b).tutteValue_deleteEdge]
  have he : (Finset.univ : Finset (Option E)).erase none =
      (Finset.univ : Finset E).map Function.Embedding.some := by
    ext e
    cases e <;> simp
  rw [he,G.tutteValue_addPolarEdge_map_some]

variable [Fintype V] [DecidableEq V]

theorem Network.polarDelete_tutte_one_one [CommRing R] (G : Network V E)
    (a b : V) (hr : ∀ v, G.Reaches v b) :
    ((G.addPolarEdge a b).deleteEdge none).tutteValue Finset.univ (1 : R) 1 =
      (G.spanningTrees b).card := by
  rw [G.polarDelete_tutteValue,G.tutteValue_one_one_tree_count b hr]

theorem Network.polarCompletion_tutte_one_one [CommRing R] (G : Network V E)
    (a b : V) (hab : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    (G.addPolarEdge a b).tutteValue Finset.univ (1 : R) 1 =
      (G.spanningTrees b).card + (G.rootedSpanningForests {a,b}).card := by
  have hc : ∀ v, (G.addPolarEdge a b).Reaches v a := by
    intro v
    apply G.reaches_transfer_of_edgePaths (G.addPolarEdge a b) _ ((hr v).trans (G.reaches_reverse_path (hr a)))
    intro e
    exact Relation.ReflTransGen.single (Or.inl ⟨some e,rfl,rfl⟩)
  rw [(G.addPolarEdge a b).tutteValue_one_one_tree_count a hc,
    G.card_polarTrees_eq_add a b hab,G.spanningTrees_eq a b,Nat.cast_add]

/-- The polar edge is ordinary under the hypotheses of distinct poles and
connected original network. The contracted minor counts separating forests. -/
theorem Network.polarContract_tutte_one_one [CommRing R] (G : Network V E)
    (a b : V) (hab : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    ((G.addPolarEdge a b).contractEdge none).tutteValue Finset.univ (1 : R) 1 =
      (G.rootedSpanningForests {a,b}).card := by
  have hl : (G.addPolarEdge a b).tail none ≠ (G.addPolarEdge a b).head none := hab
  have hn : ((G.addPolarEdge a b).deleteEdge none).Reaches
      ((G.addPolarEdge a b).tail none) ((G.addPolarEdge a b).head none) := by
    change ((G.addPolarEdge a b).deleteEdge none).Reaches a b
    apply G.reaches_transfer_of_edgePaths _ _ (hr a)
    intro e
    exact Relation.ReflTransGen.single (Or.inl ⟨⟨some e,by simp⟩,rfl,rfl⟩)
  have hh := (G.addPolarEdge a b).tutteValue_ordinary none hl hn (1 : R) 1
  rw [G.polarCompletion_tutte_one_one a b hab hr,G.polarDelete_tutte_one_one a b hr] at hh
  exact (add_left_cancel hh).symm

theorem Network.effectiveConductance_eq_polarTutte_ratio (G : Network V E)
    (a b : V) (hab : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    G.effectiveConductance a b hab (fun v => Or.inr (hr v)) =
      ((G.addPolarEdge a b).deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      ((G.addPolarEdge a b).contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 := by
  rw [G.polarDelete_tutte_one_one a b hr,G.polarContract_tutte_one_one a b hab hr]
  exact G.effectiveConductance_eq_tree_forest_ratio a b hab _

theorem Network.polarContract_tutte_positive (G : Network V E)
    (a b : V) (hab : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    0 < ((G.addPolarEdge a b).contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 := by
  rw [G.polarContract_tutte_one_one a b hab hr]
  exact_mod_cast G.twoForestCount_pos_of_access a b (fun v => Or.inr (hr v))

theorem Network.effectiveResistance_eq_polarTutte_ratio (G : Network V E)
    (a b : V) (hab : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    G.effectiveResistance a b hab (fun v => Or.inr (hr v)) (hr a) =
      ((G.addPolarEdge a b).contractEdge none).tutteValue Finset.univ (1 : ℝ) 1 /
      ((G.addPolarEdge a b).deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 := by
  rw [G.polarDelete_tutte_one_one a b hr,G.polarContract_tutte_one_one a b hab hr]
  exact G.effectiveResistance_eq_forest_tree_ratio a b hab _ (hr a)

theorem Network.polarDelete_tutte_positive (G : Network V E)
    (a b : V) (hr : ∀ v, G.Reaches v b) :
    0 < ((G.addPolarEdge a b).deleteEdge none).tutteValue Finset.univ (1 : ℝ) 1 := by
  rw [G.polarDelete_tutte_one_one a b hr]
  exact_mod_cast G.treeCount_pos_of_access b hr

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem Network.polarDual_tutte_one_one_cross [CommRing R] (G : Network V E)
    (D : Network U E) (a b : V) (c d : U)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hrG : ∀ v, G.Reaches v b) (hrD : ∀ v, D.Reaches v d)
    (h : (G.addPolarEdge a b).IsIncidenceDual (D.addPolarEdge c d)) :
    ((G.addPolarEdge a b).deleteEdge none).tutteValue Finset.univ (1 : R) 1 =
      ((D.addPolarEdge c d).contractEdge none).tutteValue Finset.univ (1 : R) 1 ∧
    ((G.addPolarEdge a b).contractEdge none).tutteValue Finset.univ (1 : R) 1 =
      ((D.addPolarEdge c d).deleteEdge none).tutteValue Finset.univ (1 : R) 1 := by
  rw [G.polarDelete_tutte_one_one a b hrG,G.polarContract_tutte_one_one a b hab hrG,
    D.polarDelete_tutte_one_one c d hrD,D.polarContract_tutte_one_one c d hcd hrD]
  constructor
  · rw [G.spanningTrees_eq b a,G.card_polarTree_eq_dual_twoRootForest D a b c d hcd h]
  · rw [D.spanningTrees_eq d c,D.card_polarTree_eq_dual_twoRootForest G c d a b hab h.symm]

#print axioms Network.edgeRank_addPolarEdge_map_some
#print axioms Network.rankGenerating_addPolarEdge_map_some
#print axioms Network.tutteValue_addPolarEdge_map_some
#print axioms Network.polarDelete_tutteValue
#print axioms Network.polarDelete_tutte_one_one
#print axioms Network.polarCompletion_tutte_one_one
#print axioms Network.polarContract_tutte_one_one
#print axioms Network.effectiveConductance_eq_polarTutte_ratio
#print axioms Network.polarContract_tutte_positive
#print axioms Network.effectiveResistance_eq_polarTutte_ratio
#print axioms Network.polarDelete_tutte_positive
#print axioms Network.polarDual_tutte_one_one_cross

end Theorie.Reseaux
