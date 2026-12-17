import Interfaces.PartialConnectivity

/-! # Geometry of cuts and the extreme resolutions
These lemmas will also be used for the converse: a selected cut between
horizontal sides prevents their identification, while uncut components
retain their entire support. -/
open Set Theorie.Topologie
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n) (S : Finset (ℝ × ℝ))

theorem partialSide_eq_first_of_no_cuts (j : SideIndex n)
    (h : selectedCuts T S (sideComponent T j) = ∅) :
    partialSide T S j = partialFirst T S (sideComponent T j) := by
  have he := (partialSide_spec T S j).1
  have h' : selectedCuts T S (partialSide T S j).1 = ∅ := by rw [he]; exact h
  rw [partial_eq_first_of_no_cuts T S _ h',he]

theorem partialSide_eq_of_closed_and_no_cuts (j k : SideIndex n)
    (hc : sideComponent T j = sideComponent T k)
    (h : selectedCuts T S (sideComponent T j) = ∅) : partialSide T S j = partialSide T S k := by
  rw [partialSide_eq_first_of_no_cuts T S j h,
    partialSide_eq_first_of_no_cuts T S k (by rw [← hc]; exact h),hc]

theorem partialSide_height_of_eq {j k : SideIndex n} (he : partialSide T S j = partialSide T S k) :
    sideHeight T j = sideHeight T k := by
  rw [← partialPotential_side T S j, ← partialPotential_side T S k, he]

theorem partialSide_ne_of_cut_between (j k : SideIndex n) {x : ℝ}
    (hx : x ∈ selectedCuts T S (sideComponent T j))
    (hl : (T.tile j.1).x + (T.tile j.1).side ≤ x) (hr : x ≤ (T.tile k.1).x) :
    partialSide T S j ≠ partialSide T S k := by
  classical
  intro he
  have hj := partialSide_spec T S j
  have hk := partialSide_spec T S k
  rw [← he] at hk
  have hm : x ∈ partialStarts T S (partialSide T S j).1 := by
    rw [hj.1]
    exact Finset.mem_insert.mpr (Or.inr hx)
  exact (partial_no_start_between T S _ hm)
    ⟨by linarith [hj.2.1,(T.tile j.1).side_pos],by linarith [hk.2.2,(T.tile k.1).side_pos]⟩

theorem selectedCuts_eq_empty_of_height (c : HComponent T)
    (h : (segmentData T c).2.2 = 0 ∨ (segmentData T c).2.2 = H) : selectedCuts T S c = ∅ := by
  classical
  ext x
  constructor
  · intro hx
    have hm := selectedCuts_subset T S c hx
    rw [crossingAbscissae_eq_empty_of_boundary_height T c h] at hm
    exact hm
  · intro hx
    simp at hx

theorem partialSupport_bottom : partialSupport T S (partialBottom T S) = support T (bottomPole T) := by
  apply partialSupport_eq_support_of_no_cuts T S
  exact selectedCuts_eq_empty_of_height T S (bottomPole T)
    (Or.inl ((segmentData_height T _).trans (componentPotential_bottom T)))

theorem partialSupport_top : partialSupport T S (partialTop T S) = support T (topPole T) := by
  apply partialSupport_eq_support_of_no_cuts T S
  exact selectedCuts_eq_empty_of_height T S (topPole T)
    (Or.inr ((segmentData_height T _).trans (componentPotential_top T)))

theorem card_partialStarts (c : HComponent T) :
    (partialStarts T S c).card = 1 + (selectedCuts T S c).card := by
  classical
  have hn : (segmentData T c).1 ∉ selectedCuts T S c := by
    intro hx
    exact (lt_irrefl _) (crossingAbscissae_strict T c (selectedCuts_subset T S c hx)).1
  rw [partialStarts, Finset.card_insert_of_notMem hn, Nat.add_comm]

theorem card_partialComponents_empty : Nat.card (PartialComponent T ∅) = Nat.card (HComponent T) :=
  Nat.card_congr (emptyPartialEquiv T)

theorem card_partialComponents_full : Nat.card (PartialComponent T T.crossingPoints) = Nat.card (SplitComponent T) :=
  Nat.card_congr (fullPartialEquiv T)

theorem card_partialComponents_mono (R : Finset (ℝ × ℝ)) (h : S ⊆ R) :
    Nat.card (PartialComponent T S) ≤ Nat.card (PartialComponent T R) := by
  let : Finite (PartialComponent T R) := finite_partialComponents T R
  exact Nat.card_le_card_of_surjective (partialCoarsen T S R) (partialCoarsen_surjective T S R h)

/-- The selected support is exactly the union of the horizontal sides assigned
 to it. The endpoints are included by closedness of the finite union. -/
theorem partialSupport_eq_union_sides (s : PartialComponent T S) :
    partialSupport T S s = ⋃ j : {j : SideIndex n // partialSide T S j = s}, sideSet T j.val := by
  let J := {j : SideIndex n // partialSide T S j = s}
  let U : Set (ℝ × ℝ) := ⋃ j : J, sideSet T j.val
  have hclosed : IsClosed U := by
    have hc : IsCompact U := by
      apply isCompact_iUnion
      intro j
      change IsCompact (Icc (T.tile j.val.1).x ((T.tile j.val.1).x + (T.tile j.val.1).side) ×ˢ
        ({sideHeight T j.val} : Set ℝ))
      exact isCompact_Icc.prod isCompact_singleton
    exact hc.isClosed
  change partialSupport T S s = U
  apply le_antisymm
  · intro p hp
    let y := (segmentData T s.1).2.2
    let X : Set ℝ := {x | (x,y) ∈ U}
    have hX : IsClosed X := hclosed.preimage (show Continuous (fun x : ℝ => (x,y)) by fun_prop)
    have hsub : Ioo s.2.val (partialRight T S s) ⊆ X := by
      intro x hx
      have hq : (x,y) ∈ partialSupport T S s := ⟨⟨hx.1.le,hx.2.le⟩,rfl⟩
      obtain ⟨j,_,hj⟩ := (mem_componentUnion (sideSet T) s.1 (x,y)).mp (partialSupport_subset T S s hq)
      have he := partialSide_eq_of_interior T S j s (x,y) hj hq hx
      exact Set.mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩
    have hcl := closure_mono hsub
    rw [hX.closure_eq, closure_Ioo (partialRight_spec T S s).2.ne] at hcl
    have hx : p.1 ∈ X := hcl hp.1
    have hy : p.2 = y := hp.2
    change (p.1,y) ∈ U at hx
    have he : (p.1,y) = p := Prod.ext rfl hy.symm
    rwa [he] at hx
  · intro p hp
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
    have hm := sideSet_subset_partialSupport T S j.val hj
    rw [j.property] at hm
    exact hm

theorem support_eq_union_partial (c : HComponent T) :
    support T c = ⋃ s : {s : PartialComponent T S // s.1 = c}, partialSupport T S s.val := by
  ext p
  constructor
  · intro hp
    obtain ⟨j,hj,hp⟩ := (mem_componentUnion (sideSet T) c p).mp hp
    have he : (partialSide T S j).1 = c := (partialSide_spec T S j).1.trans hj
    exact Set.mem_iUnion.mpr ⟨⟨partialSide T S j,he⟩,sideSet_subset_partialSupport T S j hp⟩
  · intro hp
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hp
    have h := partialSupport_subset T S s.val hs
    rw [s.property] at h
    exact h

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.partialSide_eq_first_of_no_cuts
#print axioms Theorie.Pavages.HorizontalSides.partialSide_eq_of_closed_and_no_cuts
#print axioms Theorie.Pavages.HorizontalSides.partialSide_height_of_eq
#print axioms Theorie.Pavages.HorizontalSides.partialSide_ne_of_cut_between
#print axioms Theorie.Pavages.HorizontalSides.selectedCuts_eq_empty_of_height
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_bottom
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_top
#print axioms Theorie.Pavages.HorizontalSides.card_partialStarts
#print axioms Theorie.Pavages.HorizontalSides.card_partialComponents_empty
#print axioms Theorie.Pavages.HorizontalSides.card_partialComponents_full
#print axioms Theorie.Pavages.HorizontalSides.card_partialComponents_mono
#print axioms Theorie.Pavages.HorizontalSides.partialSupport_eq_union_sides
#print axioms Theorie.Pavages.HorizontalSides.support_eq_union_partial
