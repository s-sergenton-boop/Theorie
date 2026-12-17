import Interfaces.PartialConnectivity
import Interfaces.PolarCompletion
import Graphes.EdgeVertexConnectivity

/-! # Indexed polar completion and vertex connectivity of partial networks -/
open Set Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n) (S : Finset (ℝ × ℝ))

noncomputable def partialCompletedSupport : SimpleGraph (PartialComponent T S) :=
  (partialCompletedNetwork T S).simpleSupport (partialCompleted_no_loop T S)

theorem partialCompleted_exists_two (v : PartialComponent T S) :
    ∃ e f : Option (Fin n), e ≠ f ∧
      ((partialCompletedNetwork T S).tail e = v ∨ (partialCompletedNetwork T S).head e = v) ∧
      ((partialCompletedNetwork T S).tail f = v ∨ (partialCompletedNetwork T S).head f = v) := by
  by_cases ht : v = partialTop T S
  · obtain ⟨i,hi⟩ := partial_exists_tail T S v (fun he => partialTop_ne_partialBottom T S (ht.symm.trans he))
    exact ⟨none,some i,by simp,Or.inl ht.symm,Or.inl hi⟩
  by_cases hb : v = partialBottom T S
  · obtain ⟨i,hi⟩ := partial_exists_head T S v ht
    exact ⟨none,some i,by simp,Or.inr hb.symm,Or.inr hi⟩
  obtain ⟨i,j,hij,hi,hj⟩ := partial_exists_distinct_edges T S v hb ht
  exact ⟨some i,some j,by simpa using hij,Or.inl hi,Or.inr hj⟩

theorem partialCompleted_exists_edge (v : PartialComponent T S) :
    ∃ e : Option (Fin n), (partialCompletedNetwork T S).tail e = v ∨
      (partialCompletedNetwork T S).head e = v := by
  obtain ⟨e,_,_,he,_⟩ := partialCompleted_exists_two T S v
  exact ⟨e,he⟩

theorem three_lt_card_partialComponents (hp : T.IsPerfect) (hn : 1 < n) :
    3 < Nat.card (PartialComponent T S) := by
  classical
  let : Finite (PartialComponent T S) := finite_partialComponents T S
  let : Finite (HComponent T) := finite_components T
  have h := Nat.card_le_card_of_surjective (fun s : PartialComponent T S => s.1)
    (partial_projection_surjective T S)
  exact (three_lt_card_components T hp hn).trans_le h

/-- The polar completion is a simple indexed network exactly when no
original edge shares the endpoints of the extra edge (under perfection). -/
theorem partialCompleted_edgePair_injective (hp : T.IsPerfect)
    (h : ¬ (partialNetwork T S).Adj (partialTop T S) (partialBottom T S)) :
    Function.Injective (partialCompletedNetwork T S).edgePair := by
  intro e f hef
  cases e with
  | none =>
    cases f with
    | none => rfl
    | some j =>
      exfalso
      apply h
      change s(partialTop T S, partialBottom T S) =
        s((partialNetwork T S).tail j, (partialNetwork T S).head j) at hef
      rw [Sym2.eq_iff] at hef
      rcases hef with ⟨ht,hb⟩ | ⟨ht,hb⟩
      · exact Or.inl ⟨j,ht.symm,hb.symm⟩
      · exact Or.inr ⟨j,hb.symm,ht.symm⟩
  | some i =>
    cases f with
    | none =>
      exfalso
      apply h
      change s((partialNetwork T S).tail i, (partialNetwork T S).head i) =
        s(partialTop T S, partialBottom T S) at hef
      rw [Sym2.eq_iff] at hef
      rcases hef with ⟨ht,hb⟩ | ⟨ht,hb⟩
      · exact Or.inl ⟨i,ht,hb⟩
      · exact Or.inr ⟨i,ht,hb⟩
    | some j =>
      exact congrArg some (partial_edgePair_injective T S hp hef)

theorem partialCompleted_three_connected_of_no_separation (hp : T.IsPerfect) (hn : 1 < n)
    (h : ¬ (partialCompletedNetwork T S).HasEdgeSeparation 2) :
    IsVertexConnected (partialCompletedSupport T S) 3 := by
  let : Finite (PartialComponent T S) := finite_partialComponents T S
  exact (partialCompletedNetwork T S).three_connected_of_no_edgeSeparation
    (partialCompleted_no_loop T S) (three_lt_card_partialComponents T S hp hn)
    (partialCompleted_exists_two T S) h

theorem partialCompleted_no_separation_of_three_connected (hp : T.IsPerfect)
    (hpolar : ¬ (partialNetwork T S).Adj (partialTop T S) (partialBottom T S))
    (h : IsVertexConnected (partialCompletedSupport T S) 3) :
    ¬ (partialCompletedNetwork T S).HasEdgeSeparation 2 :=
  (partialCompletedNetwork T S).no_edgeSeparation_of_three_connected (partialCompleted_no_loop T S)
    (partialCompleted_edgePair_injective T S hp hpolar) (partialCompleted_exists_edge T S) h

theorem partialCompleted_three_connected_iff (hp : T.IsPerfect) (hn : 1 < n)
    (hpolar : ¬ (partialNetwork T S).Adj (partialTop T S) (partialBottom T S)) :
    IsVertexConnected (partialCompletedSupport T S) 3 ↔
      ¬ (partialCompletedNetwork T S).HasEdgeSeparation 2 :=
  ⟨partialCompleted_no_separation_of_three_connected T S hp hpolar,
    partialCompleted_three_connected_of_no_separation T S hp hn⟩

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.partialCompletedSupport
#print axioms Theorie.Pavages.HorizontalSides.partialCompleted_exists_two
#print axioms Theorie.Pavages.HorizontalSides.partialCompleted_exists_edge
#print axioms Theorie.Pavages.HorizontalSides.three_lt_card_partialComponents
#print axioms Theorie.Pavages.HorizontalSides.partialCompleted_edgePair_injective
#print axioms Theorie.Pavages.HorizontalSides.partialCompleted_three_connected_of_no_separation
#print axioms Theorie.Pavages.HorizontalSides.partialCompleted_no_separation_of_three_connected
#print axioms Theorie.Pavages.HorizontalSides.partialCompleted_three_connected_iff
