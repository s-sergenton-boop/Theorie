import Reseaux.PolarEdgeCompletion

/-! # Tree and two-root forest counts for indexed polar completions

The new edge is `none`. Complementation exchanges the two classes of trees
when two completed networks satisfy incidence duality. No embedding is used.
-/

open scoped Matrix

namespace Theorie.Reseaux

variable {V U E : Type*}

section Counts
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A two-root forest is characterized by access to either root and minimum size. -/
theorem Network.mem_twoRootForests_iff_reaches_card (G : Network V E)
    (a b : V) (hab : a ≠ b) (S : Finset E) :
    S ∈ G.rootedSpanningForests {a, b} ↔
      (∀ v : V, (G.restrictEdges S).Reaches v a ∨ (G.restrictEdges S).Reaches v b) ∧
        S.card = Fintype.card V - 2 := by
  rw [G.mem_rootedSpanningForests,
    (G.restrictEdges S).isRootedForest_iff_reachesBoundary_card]
  have hc : Fintype.card {v : V // v ∉ ({a, b} : Finset V)} = Fintype.card V - 2 := by
    rw [Fintype.card_subtype_compl (fun v : V => v ∈ ({a, b} : Finset V))]
    rw [Fintype.card_coe, Finset.card_pair hab]
  rw [Fintype.card_coe, hc]
  constructor
  · rintro ⟨hr, hcard⟩
    refine ⟨?_, hcard⟩
    intro v
    obtain ⟨x, hx, hp⟩ := hr v
    rcases (show x = a ∨ x = b from by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx) with h | h
    · subst x
      exact Or.inl hp
    · subst x
      exact Or.inr hp
  · rintro ⟨hr, hcard⟩
    refine ⟨?_, hcard⟩
    intro v
    rcases hr v with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩

/-- Lifting a tree without the extra edge preserves and reflects tree membership. -/
theorem Network.map_some_mem_polarTrees_iff (G : Network V E) (a b : V) (S : Finset E) :
    S.map Function.Embedding.some ∈ (G.addPolarEdge a b).spanningTrees a ↔
      S ∈ G.spanningTrees a := by
  have hn : none ∉ S.map Function.Embedding.some := by simp
  have he : (S.map Function.Embedding.some).eraseNone = S := by
    simp only [Finset.eraseNone_map_some]
  have hp (v : V) :
      ((G.addPolarEdge a b).restrictEdges (S.map Function.Embedding.some)).Reaches v a ↔
        (G.restrictEdges S).Reaches v a := by
    have h := G.reaches_restrict_addPolarEdge_iff_of_not_mem a b _ hn v a
    have heq := congrArg (fun T : Finset E => (G.restrictEdges T).Reaches v a) he
    exact h.trans ⟨Eq.mp heq, Eq.mpr heq⟩
  rw [(G.addPolarEdge a b).mem_spanningTrees_iff_reaches_card,
    G.mem_spanningTrees_iff_reaches_card, Finset.card_map]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨fun v => (hp v).mp (hr v), hc⟩
  · rintro ⟨hr, hc⟩
    exact ⟨fun v => (hp v).mpr (hr v), hc⟩

/-- Adding the extra edge turns precisely two-root forests into spanning trees. -/
theorem Network.insertNone_mem_polarTrees_iff (G : Network V E)
    (a b : V) (hab : a ≠ b) (S : Finset E) :
    S.insertNone ∈ (G.addPolarEdge a b).spanningTrees a ↔
      S ∈ G.rootedSpanningForests {a, b} := by
  have he : S.insertNone.eraseNone = S := by
    simp only [Finset.eraseNone_insertNone]
  have hp : (∀ v : V, ((G.addPolarEdge a b).restrictEdges S.insertNone).Reaches v a) ↔
      (∀ v : V, (G.restrictEdges S).Reaches v a ∨ (G.restrictEdges S).Reaches v b) := by
    have h := G.reaches_root_restrict_addPolarEdge_iff_of_mem a b S.insertNone
      Finset.none_mem_insertNone
    have heq := congrArg (fun T : Finset E =>
      ∀ v : V, (G.restrictEdges T).Reaches v a ∨ (G.restrictEdges T).Reaches v b) he
    exact h.trans ⟨Eq.mp heq, Eq.mpr heq⟩
  rw [(G.addPolarEdge a b).mem_spanningTrees_iff_reaches_card,
    G.mem_twoRootForests_iff_reaches_card a b hab, Finset.card_insertNone]
  have hv : 2 ≤ Fintype.card V := by
    simpa only [Finset.card_pair hab] using (Finset.card_le_univ ({a, b} : Finset V))
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨hp.mp hr, by omega⟩
  · rintro ⟨hr, hc⟩
    exact ⟨hp.mpr hr, by omega⟩

/-- Partition the completed spanning trees by membership of the extra edge. -/
theorem Network.card_polarTrees_eq_add (G : Network V E) (a b : V) (hab : a ≠ b) :
    ((G.addPolarEdge a b).spanningTrees a).card =
      (G.spanningTrees a).card + (G.rootedSpanningForests {a, b}).card := by
  classical
  let T := (G.addPolarEdge a b).spanningTrees a
  let P : Finset (Option E) → Prop := fun S => none ∈ S
  have hno : (G.spanningTrees a).card = (T.filter fun S => ¬ P S).card := by
    apply Finset.card_bij (fun S _ => S.map Function.Embedding.some)
    · intro S hs
      exact Finset.mem_filter.mpr ⟨(G.map_some_mem_polarTrees_iff a b S).mpr hs, by simp [P]⟩
    · intro S _ R _ h
      simpa only [Finset.eraseNone_map_some] using congrArg (fun s : Finset (Option E) => s.eraseNone) h
    · intro R hr
      obtain ⟨hR, hn⟩ := Finset.mem_filter.mp hr
      change none ∉ R at hn
      have he : R.eraseNone.map Function.Embedding.some = R := by
        rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hn]
      refine ⟨R.eraseNone, (G.map_some_mem_polarTrees_iff a b R.eraseNone).mp ?_, he⟩
      rw [he]
      exact hR
  have hyes : (G.rootedSpanningForests {a, b}).card = (T.filter P).card := by
    apply Finset.card_bij (fun S _ => S.insertNone)
    · intro S hs
      exact Finset.mem_filter.mpr ⟨(G.insertNone_mem_polarTrees_iff a b hab S).mpr hs, Finset.none_mem_insertNone⟩
    · intro S _ R _ h
      simpa only [Finset.eraseNone_insertNone] using congrArg (fun s : Finset (Option E) => s.eraseNone) h
    · intro R hr
      obtain ⟨hR, hn⟩ := Finset.mem_filter.mp hr
      change none ∈ R at hn
      have he : R.eraseNone.insertNone = R := by
        rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hn]
      refine ⟨R.eraseNone, (G.insertNone_mem_polarTrees_iff a b hab R.eraseNone).mp ?_, he⟩
      rw [he]
      exact hR
  change T.card = _
  rw [hno, hyes, Nat.add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := T) P).symm

end Counts

section Dual
variable [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  [Fintype E] [DecidableEq E]

/-- An original tree corresponds by complementation to a two-root forest of
    the other original network, when the indexed completions are dual. -/
theorem Network.polarTree_iff_compl_twoRootForest (G : Network V E) (D : Network U E)
    (a b : V) (c d : U) (hcd : c ≠ d)
    (h : (G.addPolarEdge a b).IsIncidenceDual (D.addPolarEdge c d)) (S : Finset E) :
    S ∈ G.spanningTrees a ↔ Sᶜ ∈ D.rootedSpanningForests {c, d} := by
  have he : (S.map Function.Embedding.some)ᶜ = (Sᶜ).insertNone := by
    ext e
    cases e <;> simp
  have ht := h.mem_spanningTrees_iff_compl a c (S.map Function.Embedding.some)
  rw [he] at ht
  exact (G.map_some_mem_polarTrees_iff a b S).symm.trans
    (ht.trans (D.insertNone_mem_polarTrees_iff c d hcd Sᶜ))

/-- The two original counts exchanged by dual completion are equal. -/
theorem Network.card_polarTree_eq_dual_twoRootForest (G : Network V E) (D : Network U E)
    (a b : V) (c d : U) (hcd : c ≠ d)
    (h : (G.addPolarEdge a b).IsIncidenceDual (D.addPolarEdge c d)) :
    (G.spanningTrees a).card = (D.rootedSpanningForests {c, d}).card := by
  apply Finset.card_bij (fun S _ => Sᶜ)
  · intro S hs
    exact (G.polarTree_iff_compl_twoRootForest D a b c d hcd h S).mp hs
  · intro S _ R _ he
    simpa only [compl_compl] using congrArg (fun s : Finset E => sᶜ) he
  · intro R hr
    refine ⟨Rᶜ, (G.polarTree_iff_compl_twoRootForest D a b c d hcd h Rᶜ).mpr ?_, compl_compl R⟩
    simpa only [compl_compl] using hr

/-- The crossed integer Laplacian determinant identities for dual completions. -/
theorem Network.polarDual_reducedLaplacian_cross_eq (G : Network V E) (D : Network U E)
    (a b : V) (c d : U) (hab : a ≠ b) (hcd : c ≠ d)
    (h : (G.addPolarEdge a b).IsIncidenceDual (D.addPolarEdge c d)) :
    (G.reducedLaplacian {a} ℤ).det = (D.reducedLaplacian {c, d} ℤ).det ∧
      (G.reducedLaplacian {a, b} ℤ).det = (D.reducedLaplacian {c} ℤ).det := by
  constructor
  · rw [G.reducedLaplacian_singleton_det_eq_card_spanningTrees,
      D.reducedLaplacian_det_eq_card_rootedSpanningForests,
      G.card_polarTree_eq_dual_twoRootForest D a b c d hcd h]
  · rw [G.reducedLaplacian_det_eq_card_rootedSpanningForests,
      D.reducedLaplacian_singleton_det_eq_card_spanningTrees,
      D.card_polarTree_eq_dual_twoRootForest G c d a b hab h.symm]

end Dual

#print axioms Network.mem_twoRootForests_iff_reaches_card
#print axioms Network.map_some_mem_polarTrees_iff
#print axioms Network.insertNone_mem_polarTrees_iff
#print axioms Network.card_polarTrees_eq_add
#print axioms Network.polarTree_iff_compl_twoRootForest
#print axioms Network.card_polarTree_eq_dual_twoRootForest
#print axioms Network.polarDual_reducedLaplacian_cross_eq

end Theorie.Reseaux
