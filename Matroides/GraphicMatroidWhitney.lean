import Graphes.WhitneyCircuits
import Graphes.WhitneyTwoIsomorphism
import Matroides.GraphicMatroidBlocks
import Matroides.GraphicMatroidTransport

/-!
# Whitney transformations and graphic matroid invariance
-/

namespace Theorie.Reseaux

open Theorie.Matroides
open scoped Matroid

section IsolatedVertices

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitneyRemoveIsolated_matroid (G : Network V E) :
    (whitneyRemoveIsolated G).graphicMatroid = G.graphicMatroid := by
  classical
  exact network_graphicMatroid_eq_of_vertexEmbedding
    (whitneyRemoveIsolated G) G (Function.Embedding.subtype _)
    (fun _ => rfl) (fun _ => rfl)

omit [Fintype V] [Fintype E] in
theorem whitneyRemoveIsolated_circuit (G : Network V E) (C : Finset E) :
    IsCircuit (whitneyRemoveIsolated G) C ↔ IsCircuit G C := by
  exact network_circuit_iff_of_vertexEmbedding
    (whitneyRemoveIsolated G) G (Function.Embedding.subtype _)
    (fun _ => rfl) (fun _ => rfl) C

end IsolatedVertices

section WhitneyTransport

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E] [DecidableEq E]

theorem whitney_matroid_of_forest_iff (G : Network V E)
    (H : Network W E)
    (h : ∀ S : Finset E, G.IsEdgeForest S ↔ H.IsEdgeForest S) :
    G.graphicMatroid = H.graphicMatroid := by
  apply Matroid.ext_indep
  · simp
  intro I _
  rw [G.graphicMatroid_indep_set_iff, H.graphicMatroid_indep_set_iff,
    G.isEdgeIndependent_iff_forest, H.isEdgeIndependent_iff_forest]
  exact h _

end WhitneyTransport

section WhitneyIdentificationInvariance

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem whitneyIdentify_matroid (G : Network V E)
    (a b : V) (hab : a ≠ b) (S : Finset V)
    (ha : a ∈ S) (hb : b ∉ S)
    (hS : ∀ e : E, G.tail e ∈ S ↔ G.head e ∈ S) :
    (whitneyIdentify G a b hab).graphicMatroid = G.graphicMatroid := by
  exact whitney_matroid_of_forest_iff _ _
    (whitneyIdentify_forest_iff G a b hab S ha hb hS)


end WhitneyIdentificationInvariance

section WhitneyDistinctComponents

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem whitneyIdentify_distinctComponents_matroid (G : Network V E)
    (a b : V) (hne : a ≠ b) (hab : ¬ G.Reaches a b) :
    (whitneyIdentify G a b hne).graphicMatroid = G.graphicMatroid := by
  obtain ⟨S, ha, hb, hS⟩ := whitney_component_stable G a b hab
  exact whitneyIdentify_matroid G a b hne S ha hb hS

end WhitneyDistinctComponents

section WhitneySplitting

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem whitneySplit_matroid (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E) (H : Network V E)
    (h : whitneyIsSplit G H a hne) :
    H.graphicMatroid = G.graphicMatroid := by
  obtain ⟨hc, hg⟩ := h
  rw [← hg]
  exact (whitneyIdentify_distinctComponents_matroid H a b hne hc).symm

end WhitneySplitting

section WhitneyTwistInvariance

variable {A B E F : Type*} [Fintype A] [Fintype B] [DecidableEq B]
variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

/-- Whitney twisting preserves the native graphic matroid. -/
theorem whitneyTwist_matroid (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    (whitneyDirect P Q a₀ a₁ b₀ b₁).graphicMatroid =
      (whitneyCrossed P Q a₀ a₁ b₀ b₁).graphicMatroid := by
  classical
  exact whitney_matroid_of_forest_iff
    (whitneyDirect P Q a₀ a₁ b₀ b₁)
    (whitneyCrossed P Q a₀ a₁ b₀ b₁)
    (whitneyTwist_forest_iff P Q a₀ a₁ b₀ b₁ ha hb)

end WhitneyTwistInvariance

#print axioms whitneyRemoveIsolated_matroid
#print axioms whitneyRemoveIsolated_circuit
#print axioms whitney_matroid_of_forest_iff
#print axioms whitneyIdentify_matroid
#print axioms whitneyIdentify_distinctComponents_matroid
#print axioms whitneySplit_matroid
#print axioms whitneyTwist_matroid


section WhitneyGeneratedMatroid

universe u v

noncomputable def WhitneyNetwork.matroid {E : Type v}
    [Fintype E] [DecidableEq E] (X : WhitneyNetwork.{u, v} E) : Matroid E :=
  X.network.graphicMatroid

theorem whitneyPack_matroid {V : Type u} {E : Type v}
    [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E) :
    (whitneyPack G).matroid = G.graphicMatroid := rfl


end WhitneyGeneratedMatroid

#print axioms WhitneyNetwork.matroid
#print axioms whitneyPack_matroid

section WhitneyEdgeRelabelling
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem whitneyReindex_forest_iff (G : Network V F) (a : E ≃ F)
    (S : Finset E) :
    (G.reindexEdges a).IsEdgeForest S ↔ G.IsEdgeForest (S.map a.toEmbedding) := by
  classical
  rw [whitney_forest_iff_no_integral_cycle, whitney_forest_iff_no_integral_cycle]
  constructor
  · intro h x hx hs
    have hz : edgeRelabelEquiv a x = 0 := by
      apply h _ ((edgeRelabelEquiv_mem_cycle_iff G a x).mpr hx)
      intro e he
      rw [edgeRelabelEquiv_apply]
      apply hs
      simpa using he
    exact (edgeRelabelEquiv a).injective (by simpa using hz)
  · intro h x hx hs
    let y : F → ℤ := (edgeRelabelEquiv a).symm x
    have hy : edgeRelabelEquiv a y = x := (edgeRelabelEquiv a).apply_symm_apply x
    have hyc : y ∈ G.intCycleLattice := by
      apply (edgeRelabelEquiv_mem_cycle_iff G a y).mp
      rw [hy]
      exact hx
    have hz : y = 0 := by
      apply h y hyc
      intro f hf
      have he : a.symm f ∉ S := by
        intro hm
        apply hf
        exact Finset.mem_map.mpr ⟨a.symm f, hm, a.apply_symm_apply f⟩
      have hh := congrFun hy (a.symm f)
      rw [edgeRelabelEquiv_apply, a.apply_symm_apply] at hh
      exact hh.trans (hs _ he)
    rw [hz, map_zero] at hy
    exact hy.symm

end WhitneyEdgeRelabelling

#print axioms whitneyReindex_forest_iff


section WhitneyReindexedTwist

variable {A B E F K : Type*} [Fintype A] [Fintype B]
  [DecidableEq B] [Fintype E] [Fintype F] [Fintype K]
  [DecidableEq E] [DecidableEq F] [DecidableEq K]

theorem whitneyReindexedTwist_forest_iff (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (e : K ≃ E ⊕ F) (S : Finset K) :
    ((whitneyDirect P Q a₀ a₁ b₀ b₁).reindexEdges e).IsEdgeForest S ↔
      ((whitneyCrossed P Q a₀ a₁ b₀ b₁).reindexEdges e).IsEdgeForest S := by
  rw [whitneyReindex_forest_iff, whitneyReindex_forest_iff]
  exact whitneyTwist_forest_iff P Q a₀ a₁ b₀ b₁ ha hb _

theorem whitneyReindexedTwist_circuit_iff (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (e : K ≃ E ⊕ F) (C : Finset K) :
    IsCircuit ((whitneyDirect P Q a₀ a₁ b₀ b₁).reindexEdges e) C ↔
      IsCircuit ((whitneyCrossed P Q a₀ a₁ b₀ b₁).reindexEdges e) C := by
  exact whitney_circuit_of_forest_iff _ _
    (whitneyReindexedTwist_forest_iff P Q a₀ a₁ b₀ b₁ ha hb e) C

theorem whitneyReindexedTwist_matroid (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (e : K ≃ E ⊕ F) :
    ((whitneyDirect P Q a₀ a₁ b₀ b₁).reindexEdges e).graphicMatroid =
      ((whitneyCrossed P Q a₀ a₁ b₀ b₁).reindexEdges e).graphicMatroid := by
  exact whitney_matroid_of_forest_iff _ _
    (whitneyReindexedTwist_forest_iff P Q a₀ a₁ b₀ b₁ ha hb e)

end WhitneyReindexedTwist

#print axioms whitneyReindexedTwist_forest_iff
#print axioms whitneyReindexedTwist_circuit_iff
#print axioms whitneyReindexedTwist_matroid


section WhitneyRepresentationTransport

variable {U V E : Type*} [Fintype U] [Fintype V]
  [Fintype E] [DecidableEq E]

omit [Fintype U] [Fintype V] [Fintype E] in
theorem whitneyReindexVertices_forest_iff (G : Network V E)
    (a : U ≃ V) (S : Finset E) :
    (G.reindexVertices a).IsEdgeForest S ↔ G.IsEdgeForest S := by
  apply network_forest_iff_of_vertexEmbedding (G.reindexVertices a) G a.toEmbedding
  · intro e
    change a (a.symm (G.tail e)) = G.tail e
    exact a.apply_symm_apply _
  · intro e
    change a (a.symm (G.head e)) = G.head e
    exact a.apply_symm_apply _

omit [Fintype E] [DecidableEq E] in
theorem whitneyReorient_zero_iff (m : E → Bool) (x : E → ℤ) (e : E) :
    signedEdgeEquiv m x e = 0 ↔ x e = 0 := by
  rw [signedEdgeEquiv_apply]
  cases m e <;> simp

theorem whitneyReorient_forest_iff (G : Network V E)
    (m : E → Bool) (S : Finset E) :
    G.IsEdgeForest S ↔ (G.reorient m).IsEdgeForest S := by
  constructor
  · intro hS
    apply whitney_forest_of_cycle_transport G (G.reorient m) _ S hS
    intro x hx
    refine ⟨signedEdgeEquiv m x, ?_, whitneyReorient_zero_iff m x⟩
    apply (signedEdgeEquiv_mem_cycle_iff G m (signedEdgeEquiv m x)).mp
    rw [signedEdgeEquiv_involutive]
    exact hx
  · intro hS
    apply whitney_forest_of_cycle_transport (G.reorient m) G _ S hS
    intro x hx
    exact ⟨signedEdgeEquiv m x, (signedEdgeEquiv_mem_cycle_iff G m x).mpr hx,
      whitneyReorient_zero_iff m x⟩

end WhitneyRepresentationTransport

#print axioms whitneyReindexVertices_forest_iff
#print axioms whitneyReorient_zero_iff
#print axioms whitneyReorient_forest_iff


section WhitneyElementaryInvariance

universe u v w

variable {K : Type v} [Fintype K] [DecidableEq K]

/-- Every elementary Whitney operation preserves the native graphic matroid. -/
theorem whitneyElementary_matroid {X Y : WhitneyNetwork.{u, v} K}
    (h : WhitneyElementary.{u, v, w} K X Y) : X.matroid = Y.matroid := by
  cases h with
  | removeIsolated G =>
    exact (whitneyRemoveIsolated_matroid G).symm
  | identify G a b hne h =>
    exact (whitneyIdentify_distinctComponents_matroid G a b hne h).symm
  | split a b hne G H h =>
    exact (whitneySplit_matroid a b hne G H h).symm
  | twist P Q a₀ a₁ b₀ b₁ ha hb e =>
    exact whitneyReindexedTwist_matroid P Q a₀ a₁ b₀ b₁ ha hb e

  | reindexVertices G a =>
    exact whitney_matroid_of_forest_iff G (G.reindexVertices a)
      (fun S => (whitneyReindexVertices_forest_iff G a S).symm)
  | reorient G m =>
    exact whitney_matroid_of_forest_iff G (G.reorient m)
      (whitneyReorient_forest_iff G m)

end WhitneyElementaryInvariance

#print axioms whitneyElementary_matroid



section WhitneyClosureMatroid

universe u v w

variable {K : Type v}

theorem whitneyEquivalent_matroid [Fintype K] [DecidableEq K]
    {X Y : WhitneyNetwork.{u, v} K} (h : WhitneyEquivalent.{u, v, w} K X Y) :
    X.matroid = Y.matroid := by
  apply whitneyEquivalent_minimal (fun A B => A.matroid = B.matroid) _ _ h
  · exact ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  · intro A B he
    exact whitneyElementary_matroid he


end WhitneyClosureMatroid

#print axioms whitneyEquivalent_matroid

section WhitneyEquivalentCircuits

universe u v w

variable {K : Type v} [Fintype K] [DecidableEq K]

/-- Whitney equivalence preserves all historical circuits. -/
theorem whitneyEquivalent_circuit_iff
    {X Y : WhitneyNetwork.{u, v} K}
    (h : WhitneyEquivalent.{u, v, w} K X Y) (C : Finset K) :
    IsCircuit X.network C ↔ IsCircuit Y.network C := by
  have hm : X.network.graphicMatroid = Y.network.graphicMatroid :=
    whitneyEquivalent_matroid h
  rw [← X.network.graphicMatroid_isCircuit_iff,
      ← Y.network.graphicMatroid_isCircuit_iff, hm]

end WhitneyEquivalentCircuits

#print axioms whitneyEquivalent_circuit_iff


section WhitneyCircuitEdgeTransport

universe u v w

variable {V : Type u} {E : Type v} {F : Type w}
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

theorem whitneyReindex_circuit_iff (G : Network V F) (f : E ≃ F)
    (C : Finset E) :
    IsCircuit (G.reindexEdges f) C ↔ IsCircuit G (C.map f.toEmbedding) := by
  classical
  unfold IsCircuit
  simp only [whitneyReindex_forest_iff]
  constructor
  · rintro ⟨hn, hs⟩
    refine ⟨hn, ?_⟩
    intro T ht
    have he : (T.map f.symm.toEmbedding).map f.toEmbedding = T := by
      ext x
      simp
    have hc : T.map f.symm.toEmbedding ⊂ C := by
      have hh : (T.map f.symm.toEmbedding).map f.toEmbedding ⊂ C.map f.toEmbedding := by
        rw [he]
        exact ht
      exact Finset.map_ssubset_map.mp hh
    simpa only [he] using hs _ hc
  · rintro ⟨hn, hs⟩
    exact ⟨hn, fun S hS => hs _ (Finset.map_ssubset_map.mpr hS)⟩

end WhitneyCircuitEdgeTransport

#print axioms whitneyReindex_circuit_iff

section WhitneyGeneralCircuitInvariance

universe u v w z

variable {V : Type u} {W : Type z} {E : Type v} {F : Type w}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

theorem whitneyTwoIsomorphic_circuit_iff
    {G : Network V E} {H : Network W F} {f : E ≃ F}
    (h : WhitneyTwoIsomorphic G H f) (C : Finset E) :
    IsCircuit G C ↔ IsCircuit H (C.map f.toEmbedding) := by
  have hG := whitney_circuit_of_forest_iff (whitneyVertexRepresentative.{0} G) G
    (fun S => whitneyReindexVertices_forest_iff G _ S) C
  have hH := whitney_circuit_of_forest_iff (whitneyVertexRepresentative.{0} H) H
    (fun S => whitneyReindexVertices_forest_iff H _ S) (C.map f.toEmbedding)
  unfold WhitneyTwoIsomorphic at h
  have hc := whitneyEquivalent_circuit_iff h C
  exact hG.symm.trans 
    (hc.trans ((whitneyReindex_circuit_iff (whitneyVertexRepresentative.{0} H) f C).trans hH))

end WhitneyGeneralCircuitInvariance

#print axioms whitneyTwoIsomorphic_circuit_iff


section WhitneyGeneralMatroidInvariance

universe u v w z

variable {V : Type u} {W : Type z} {E : Type v} {F : Type w}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

theorem whitneyTwoIsomorphic_matroid
    {G : Network V E} {H : Network W F} {f : E ≃ F}
    (h : WhitneyTwoIsomorphic G H f) :
    G.graphicMatroid.mapEquiv f = H.graphicMatroid := by
  apply (G.graphicMatroid_map_eq_iff_historical_circuit H f).mpr
  intro C
  exact whitneyTwoIsomorphic_circuit_iff h C

end WhitneyGeneralMatroidInvariance

#print axioms whitneyTwoIsomorphic_matroid

end Theorie.Reseaux
