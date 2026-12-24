import Interfaces.ComponentKirchhoff

/-! # Current and length of a horizontal component
The geometric equality behind B02 (1.21) uses a regular section just below
the component. A crossing tile can touch the component at an endpoint.
-/

open Set MeasureTheory Theorie.Topologie Theorie.Reseaux
open scoped Classical
namespace Theorie.Pavages
namespace HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- A horizontal side of any tile avoids the open interior of every tile. -/
theorem side_disjoint_interior (j : SideIndex n) (i : Fin n) :
    Disjoint (sideSet T j) (T.tile i).interior := by
  apply Set.disjoint_left.mpr
  intro p hp hi
  change (T.tile i).x < p.1 ∧ p.1 < (T.tile i).x + (T.tile i).side ∧
    (T.tile i).y < p.2 ∧ p.2 < (T.tile i).y + (T.tile i).side at hi
  rcases j with ⟨k, d⟩
  by_cases he : k = i
  · subst k
    have hy : p.2 = sideHeight T (i, d) := hp.2
    cases d <;> simp only [sideHeight] at hy <;> linarith
  · have hk := side_subset_tile T (k, d) hp
    change (T.tile k).x ≤ p.1 ∧ p.1 ≤ (T.tile k).x + (T.tile k).side ∧
      (T.tile k).y ≤ p.2 ∧ p.2 ≤ (T.tile k).y + (T.tile k).side at hk
    rcases T.tiles_separated he with h | h | h | h <;> linarith

theorem support_disjoint_interior (c : HComponent T) (i : Fin n) :
    Disjoint (support T c) (T.tile i).interior := by
  apply Set.disjoint_left.mpr
  intro p hp hi
  obtain ⟨j, _, hj⟩ := (mem_componentUnion (sideSet T) c p).mp hp
  exact Set.disjoint_left.mp (side_disjoint_interior T j i) hj hi

/-- Only endpoints of the projection of a crossing tile can lie in J. -/
theorem crossing_width_zero {c : HComponent T} {J : Set ℝ} {h : ℝ}
    (hs : support T c = J ×ˢ ({h} : Set ℝ)) (i : Fin n)
    (hi : T.HorizontalActive h i) : (T.tile i).widthIn J = 0 := by
  have hd : Disjoint (Ioo (T.tile i).x ((T.tile i).x + (T.tile i).side)) J := by
    apply Set.disjoint_left.mpr
    intro x hx hxJ
    have hp : (x, h) ∈ support T c := by
      rw [hs]
      exact ⟨hxJ, rfl⟩
    exact Set.disjoint_left.mp (support_disjoint_interior T c i) hp
      ⟨hx.1, hx.2, hi.1, hi.2⟩
  have hm : volume.real (Ioo (T.tile i).x ((T.tile i).x + (T.tile i).side) ∩ J) =
      (T.tile i).widthIn J := by
    unfold Square.widthIn
    exact measureReal_congr (ae_eq_set_inter Ioo_ae_eq_Icc (by rfl))
  rw [Set.disjoint_iff_inter_eq_empty.mp hd, measureReal_empty] at hm
  exact hm.symm

/-- The outgoing current of an interior component is its horizontal length. -/
theorem outgoing_eq_length {c : HComponent T} {a b h : ℝ}
    (hs : support T c = Icc a b ×ˢ ({h} : Set ℝ))
    (hb : c ≠ bottomPole T) (ht : c ≠ topPole T) :
    (∑ i : Fin n, if (componentNetwork T).tail i = c then
      (componentNetwork T).current (componentPotential T) i else 0) = b - a := by
  obtain ⟨p, hp⟩ := (componentUnion_isConnected (sideSet T) (side_connected T) c).nonempty
  have hp' : p ∈ Icc a b ×ˢ ({h} : Set ℝ) := by
    rw [← hs]
    exact hp
  have hab : a ≤ b := hp'.1.1.trans hp'.1.2
  have he : h = componentPotential T c :=
    (show p.2 = h from hp'.2).symm.trans (componentPotential_spec T c hp)
  have hh := interior_height T c hb ht
  rw [← he] at hh
  have hpt (x : ℝ) (hx : x ∈ Icc a b) : (x, h) ∈ rectangle W H := by
    apply support_subset_rectangle T c
    rw [hs]
    exact ⟨hx, rfl⟩
  have ha : 0 ≤ a := (hpt a ⟨le_rfl, hab⟩).1
  have hbw : b ≤ W := (hpt b ⟨hab, le_rfl⟩).2.1
  obtain ⟨u, _, hu0, huh, _, _, hur, _, hu, _⟩ :=
    T.exists_regular_neighbors h hh.1 hh.2
  refine Eq.trans ?_ (T.horizontal_sum_Icc ha hab hbw u hu0 (huh.trans hh.2).le hur)
  apply Finset.sum_congr rfl
  intro i _
  rw [componentNetwork_current T i]
  have hw : (if (componentNetwork T).tail i = c then (T.tile i).side else 0) =
      (if (T.tile i).y + (T.tile i).side = h then (T.tile i).widthIn (Icc a b) else 0) :=
    side_contribution T hs (i, .upper)
  rw [hw]
  by_cases hu' : T.HorizontalActive u i
  · rw [ite_eq_left hu']
    obtain ⟨hy, hz⟩ := (hu i).mp hu'
    by_cases hz' : (T.tile i).y + (T.tile i).side = h
    · rw [ite_eq_left hz']
    · rw [ite_eq_right hz']
      exact (crossing_width_zero T hs i ⟨hy, lt_of_le_of_ne hz (Ne.symm hz')⟩).symm
  · rw [ite_eq_right hu']
    have hn : (T.tile i).y + (T.tile i).side ≠ h := by
      intro hz
      apply hu'
      apply (hu i).mpr
      exact ⟨by linarith [(T.tile i).side_pos], hz.ge⟩
    rw [ite_eq_right hn]

/-- Kirchhoff's law gives the same length for the incoming current. -/
theorem incoming_eq_length {c : HComponent T} {a b h : ℝ}
    (hs : support T c = Icc a b ×ˢ ({h} : Set ℝ))
    (hb : c ≠ bottomPole T) (ht : c ≠ topPole T) :
    (∑ i : Fin n, if (componentNetwork T).head i = c then
      (componentNetwork T).current (componentPotential T) i else 0) = b - a := by
  have hk := componentNetwork_kirchhoff T c hb ht
  unfold Network.divergence at hk
  exact (sub_eq_zero.mp hk).symm.trans (outgoing_eq_length T hs hb ht)

end HorizontalSides

#print axioms HorizontalSides.side_disjoint_interior
#print axioms HorizontalSides.support_disjoint_interior
#print axioms HorizontalSides.crossing_width_zero
#print axioms HorizontalSides.outgoing_eq_length
#print axioms HorizontalSides.incoming_eq_length

end Theorie.Pavages
