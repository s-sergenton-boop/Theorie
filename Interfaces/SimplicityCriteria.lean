import Interfaces.RectangleSeparations

/-! # Exact criteria for simplicity
The indexed criterion has no extra assumption beyond perfection. The
simple-support criterion must also exclude an original polar edge. -/
open Set Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n) (S : Finset (ℝ × ℝ))

/-- The polar adjacency is independent of the chosen resolution: it is
exactly the existence of a full-height tile. -/
theorem partial_adj_poles_iff_full_height :
    (partialNetwork T S).Adj (partialTop T S) (partialBottom T S) ↔
      ∃ i : Fin n, (T.tile i).side = H := by
  constructor
  · intro h
    rcases h with ⟨i,ht,hb⟩ | ⟨i,ht,hb⟩
    · have h₁ := congrArg (partialPotential T S) ht
      have h₂ := congrArg (partialPotential T S) hb
      rw [partialPotential_tail T S,partialPotential_top T S] at h₁
      rw [partialPotential_head T S,partialPotential_bottom T S] at h₂
      exact ⟨i,by linarith⟩
    · have h₁ := congrArg (partialPotential T S) ht
      have h₂ := congrArg (partialPotential T S) hb
      rw [partialPotential_tail T S,partialPotential_bottom T S] at h₁
      rw [partialPotential_head T S,partialPotential_top T S] at h₂
      exfalso
      linarith [T.height_pos,(T.tile i).side_pos]
  · rintro ⟨i,hi⟩
    have hb := (partialPotential_mem_Icc T S ((partialNetwork T S).head i)).1
    have ht := (partialPotential_mem_Icc T S ((partialNetwork T S).tail i)).2
    rw [partialPotential_head T S] at hb
    rw [partialPotential_tail T S] at ht
    have hy : (T.tile i).y = 0 := by linarith
    exact Or.inl ⟨i,partial_eq_top_of_height T S _ (by rw [partialPotential_tail T S,hy,hi,zero_add]),
      partial_eq_bottom_of_height T S _ (by rw [partialPotential_head T S,hy])⟩

theorem partial_adj_poles_iff_resolution (R : Finset (ℝ × ℝ)) :
    (partialNetwork T S).Adj (partialTop T S) (partialBottom T S) ↔
      (partialNetwork T R).Adj (partialTop T R) (partialBottom T R) :=
  (partial_adj_poles_iff_full_height T S).trans (partial_adj_poles_iff_full_height T R).symm

theorem simple_no_partial_adj_poles (hp : T.IsPerfect) (hs : T.IsSimple) (hn : 1 < n) :
    ¬ (partialNetwork T S).Adj (partialTop T S) (partialBottom T S) := by
  intro h
  apply componentSupportGraph_not_adj_poles T hp hs hn
  apply (componentSupportGraph_adj T).mpr
  rcases h with ⟨i,ht,hb⟩ | ⟨i,ht,hb⟩
  · exact Or.inl ⟨i,((partial_projection_edges T S i).1).symm.trans (congrArg Sigma.fst ht),
      ((partial_projection_edges T S i).2).symm.trans (congrArg Sigma.fst hb)⟩
  · exact Or.inr ⟨i,((partial_projection_edges T S i).1).symm.trans (congrArg Sigma.fst ht),
      ((partial_projection_edges T S i).2).symm.trans (congrArg Sigma.fst hb)⟩

theorem simple_no_full_height (hp : T.IsPerfect) (hs : T.IsSimple) (hn : 1 < n) :
    ¬ ∃ i : Fin n, (T.tile i).side = H := by
  intro h
  exact simple_no_partial_adj_poles T ∅ hp hs hn ((partial_adj_poles_iff_full_height T ∅).mpr h)

/-- A simple perfect nontrivial tiling is characterized by the absence of
full-height tiles and 3-connectivity for every horizontal resolution. -/
theorem simple_iff_no_full_height_and_all_partial_three_connected (hp : T.IsPerfect) (hn : 1 < n) :
    T.IsSimple ↔ (¬ ∃ i : Fin n, (T.tile i).side = H) ∧
      ∀ R : Finset (ℝ × ℝ), R ⊆ T.crossingPoints → IsVertexConnected (partialCompletedSupport T R) 3 := by
  constructor
  · intro hs
    exact ⟨simple_no_full_height T hp hs hn,fun R _ => simple_partial_three_connected T R hp hs hn⟩
  · rintro ⟨hheight,hconn⟩
    apply (simple_iff_all_partial_no_edgeSeparation T hp).mpr
    intro R hR
    apply partialCompleted_no_separation_of_three_connected T R hp _ (hconn R hR)
    intro h
    exact hheight ((partial_adj_poles_iff_full_height T R).mp h)

/-- When there are no crossings, the empty resolution already suffices. -/
theorem simple_iff_empty_no_edgeSeparation_of_no_crossings (hp : T.IsPerfect) (hc : T.crossingPoints = ∅) :
    T.IsSimple ↔ ¬ (partialCompletedNetwork T ∅).HasEdgeSeparation 2 := by
  constructor
  · intro hs
    exact simple_no_partial_edgeSeparation T ∅ hp hs
  · intro h
    apply (simple_iff_all_partial_no_edgeSeparation T hp).mpr
    intro R hR
    have he : R = ∅ := by
      rw [hc] at hR
      exact le_antisymm hR (Finset.empty_subset _)
    subst R
    exact h

theorem simple_iff_empty_three_connected_of_no_crossings (hp : T.IsPerfect) (hn : 1 < n)
    (hc : T.crossingPoints = ∅) (hheight : ¬ ∃ i : Fin n, (T.tile i).side = H) :
    T.IsSimple ↔ IsVertexConnected (partialCompletedSupport T ∅) 3 := by
  rw [simple_iff_empty_no_edgeSeparation_of_no_crossings T hp hc]
  exact (partialCompleted_three_connected_iff T ∅ hp hn
    (fun h => hheight ((partial_adj_poles_iff_full_height T ∅).mp h))).symm

/-- The existing order-nine theorem implies every resolution passes the
indexed criterion. -/
theorem order_nine_no_partial_edgeSeparation (T : Tiling W H 9) (hp : T.IsPerfect)
    (R : Finset (ℝ × ℝ)) : ¬ (partialCompletedNetwork T R).HasEdgeSeparation 2 :=
  simple_no_partial_edgeSeparation T R hp (T.simple_of_perfect_order_nine hp)

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.partial_adj_poles_iff_full_height
#print axioms Theorie.Pavages.HorizontalSides.partial_adj_poles_iff_resolution
#print axioms Theorie.Pavages.HorizontalSides.simple_no_partial_adj_poles
#print axioms Theorie.Pavages.HorizontalSides.simple_no_full_height
#print axioms Theorie.Pavages.HorizontalSides.simple_iff_no_full_height_and_all_partial_three_connected
#print axioms Theorie.Pavages.HorizontalSides.simple_iff_empty_no_edgeSeparation_of_no_crossings
#print axioms Theorie.Pavages.HorizontalSides.simple_iff_empty_three_connected_of_no_crossings
#print axioms Theorie.Pavages.HorizontalSides.order_nine_no_partial_edgeSeparation
