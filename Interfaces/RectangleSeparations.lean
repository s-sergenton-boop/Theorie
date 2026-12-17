import Pavages.RectangleCrossings

/-! # From rectangular subfamilies to indexed edge separations
The resolution is chosen using only the two vertical boundaries of the
subrectangle and strictly intermediate heights. The extra polar edge is
always in the complement. This direction does not require perfection. -/
open Set Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- At intermediate height a selected and an exterior side cannot have
the same partially resolved component. -/
theorem familyRectangle_partialSide_ne_exterior {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r)
    (j k : SideIndex n) (hj : j.1 ∈ F) (hk : k.1 ∉ F)
    (hy : sideHeight T j ∈ Ioo a b) :
    partialSide T (rectangleCuts T l r a b) j ≠ partialSide T (rectangleCuts T l r a b) k := by
  intro he
  let S := rectangleCuts T l r a b
  change partialSide T S j = partialSide T S k at he
  have hc : sideComponent T j = sideComponent T k :=
    (partialSide_spec T S j).1.symm.trans ((congrArg Sigma.fst he).trans (partialSide_spec T S k).1)
  have heh := partialSide_height_of_eq T S he
  have hyk : sideHeight T k ∈ Ioo a b := by rw [← heh]; exact hy
  have hjr := familyRectangle_tile_bounds T h hj
  have hjs := side_segment_bounds T j
  have hks := side_segment_bounds T k
  rcases familyRectangle_exterior_side_left_or_right T h hlr k hk hyk with hleft | hright
  · rw [hc] at hjs
    have hcut := familyRectangle_selectedCut T h hlr (x := l) (Or.inl rfl) (sideComponent T k)
      (by rw [← hks.2.2]; exact hyk)
      ⟨by linarith [hks.1,(T.tile k.1).side_pos],by linarith [hjs.2.1,hjr.1,(T.tile j.1).side_pos]⟩
    exact partialSide_ne_of_cut_between T S k j hcut hleft hjr.1 he.symm
  · rw [← hc] at hks
    have hcut := familyRectangle_selectedCut T h hlr (x := r) (Or.inr rfl) (sideComponent T j)
      (by rw [← hjs.2.2]; exact hy)
      ⟨by linarith [hjs.1,hjr.2.1,(T.tile j.1).side_pos],by linarith [hks.2.1,(T.tile k.1).side_pos]⟩
    exact partialSide_ne_of_cut_between T S j k hcut hjr.2.1 hright he

/-- The selected part of the indexed completion never contains the extra edge. -/
def rectangleEdgePart (F : Set (Fin n)) : Set (Option (Fin n)) := {e | ∃ i ∈ F, e = some i}

theorem none_not_mem_rectangleEdgePart (F : Set (Fin n)) : none ∉ rectangleEdgePart F := by
  rintro ⟨i,_,hi⟩
  cases hi

theorem some_mem_rectangleEdgePart_iff (F : Set (Fin n)) (i : Fin n) :
    some i ∈ rectangleEdgePart F ↔ i ∈ F := by
  constructor
  · rintro ⟨j,hj,he⟩
    have h := Option.some.inj he
    rwa [h]
  · intro hi
    exact ⟨i,hi,rfl⟩

theorem rectangleEdgePart_has_two {F : Set (Fin n)}
    (h : ∃ i ∈ F, ∃ j ∈ F, i ≠ j) :
    ∃ e ∈ rectangleEdgePart F, ∃ f ∈ rectangleEdgePart F, e ≠ f := by
  obtain ⟨i,hi,j,hj,hij⟩ := h
  exact ⟨some i,(some_mem_rectangleEdgePart_iff F i).mpr hi,
    some j,(some_mem_rectangleEdgePart_iff F j).mpr hj,fun h => hij (Option.some.inj h)⟩

theorem rectangleEdgePart_compl_has_two {F : Set (Fin n)} (h : ∃ i, i ∉ F) :
    ∃ e ∉ rectangleEdgePart F, ∃ f ∉ rectangleEdgePart F, e ≠ f := by
  obtain ⟨i,hi⟩ := h
  exact ⟨none,none_not_mem_rectangleEdgePart F,some i,
    fun he => hi ((some_mem_rectangleEdgePart_iff F i).mp he),by simp⟩

/-- A side assigned to an endpoint of an exterior edge, including the
extra edge, has boundary height whenever it is also a selected side. -/
theorem familyRectangle_shared_side_height {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r)
    (j : SideIndex n) (hj : j.1 ∈ F) (e : Option (Fin n)) (he : e ∉ rectangleEdgePart F)
    (hv : (partialCompletedNetwork T (rectangleCuts T l r a b)).tail e = partialSide T (rectangleCuts T l r a b) j ∨
      (partialCompletedNetwork T (rectangleCuts T l r a b)).head e = partialSide T (rectangleCuts T l r a b) j) :
    sideHeight T j = a ∨ sideHeight T j = b := by
  let S := rectangleCuts T l r a b
  have hy := familyRectangle_selected_side_height T h j hj
  by_contra hn
  have hya : a < sideHeight T j := lt_of_le_of_ne hy.1 (fun h => hn (Or.inl h.symm))
  have hyb : sideHeight T j < b := lt_of_le_of_ne hy.2 (fun h => hn (Or.inr h))
  have hb := familyRectangle_outer_bounds T h hlr (hya.trans hyb)
  cases e with
  | none =>
    rcases hv with hv | hv
    · change partialTop T S = partialSide T S j at hv
      have hh := congrArg (partialPotential T S) hv
      rw [partialPotential_top T S,partialPotential_side T S j] at hh
      linarith [hb.2.2.2]
    · change partialBottom T S = partialSide T S j at hv
      have hh := congrArg (partialPotential T S) hv
      rw [partialPotential_bottom T S,partialPotential_side T S j] at hh
      linarith [hb.2.2.1]
  | some i =>
    have hi : i ∉ F := fun hi => he ((some_mem_rectangleEdgePart_iff F i).mpr hi)
    rcases hv with hv | hv
    · change partialSide T S (i,.upper) = partialSide T S j at hv
      exact familyRectangle_partialSide_ne_exterior T h hlr j (i,.upper) hj hi ⟨hya,hyb⟩ hv.symm
    · change partialSide T S (i,.lower) = partialSide T S j at hv
      exact familyRectangle_partialSide_ne_exterior T h hlr j (i,.lower) hj hi ⟨hya,hyb⟩ hv.symm

/-- Every mixed vertex is one of the two uncut boundary components. -/
theorem familyRectangle_edgeBoundary_subset {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r)
    (c d : HComponent T)
    (hc : Icc l r ×ˢ ({a} : Set ℝ) ⊆ support T c)
    (hd : Icc l r ×ˢ ({b} : Set ℝ) ⊆ support T d) :
    (partialCompletedNetwork T (rectangleCuts T l r a b)).edgePartBoundary (rectangleEdgePart F) ⊆
      ({partialFirst T (rectangleCuts T l r a b) c,partialFirst T (rectangleCuts T l r a b) d} : Set (PartialComponent T (rectangleCuts T l r a b))) := by
  let S := rectangleCuts T l r a b
  apply ((partialCompletedNetwork T S).edgePartBoundary_subset_iff).mpr
  intro e f he hf v hv hw
  obtain ⟨i,hi,rfl⟩ := he
  have hside : ∃ j : SideIndex n, j.1 ∈ F ∧ partialSide T S j = v := by
    rcases hv with hv | hv
    · exact ⟨(i,.upper),hi,hv⟩
    · exact ⟨(i,.lower),hi,hv⟩
  obtain ⟨j,hj,heq⟩ := hside
  rw [← heq] at hw ⊢
  rcases familyRectangle_shared_side_height T h hlr j hj f hf hw with ha | hb
  · exact Or.inl (familyRectangle_partialSide_eq_boundary T h hlr.le c hc (Or.inl rfl) j hj ha)
  · exact Or.inr (familyRectangle_partialSide_eq_boundary T h hlr.le d hd (Or.inr rfl) j hj hb)

/-- The rectangular family gives a separation without a perfection assumption. -/
theorem familyRectangle_isEdgeSeparation {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (hab : a < b)
    (htwo : ∃ i ∈ F, ∃ j ∈ F, i ≠ j) (hproper : ∃ i, i ∉ F) :
    (partialCompletedNetwork T (rectangleCuts T l r a b)).IsEdgeSeparation (rectangleEdgePart F) 2 := by
  classical
  obtain ⟨c,hc⟩ := familyRectangle_boundary_component T h hlr.le hab.le (y := a) (Or.inl rfl)
  obtain ⟨d,hd⟩ := familyRectangle_boundary_component T h hlr.le hab.le (y := b) (Or.inr rfl)
  let S := rectangleCuts T l r a b
  refine ⟨rectangleEdgePart_has_two htwo,rectangleEdgePart_compl_has_two hproper,
    {partialFirst T S c,partialFirst T S d},Finset.card_le_two,?_⟩
  simpa only [Finset.coe_insert,Finset.coe_singleton] using familyRectangle_edgeBoundary_subset T h hlr c d hc hd

/-- Every composite tiling gives an edge separation in an explicitly
chosen partial horizontal resolution. -/
theorem exists_partial_edgeSeparation_of_composite (h : T.IsComposite) :
    ∃ S : Finset (ℝ × ℝ), S ⊆ T.crossingPoints ∧ (partialCompletedNetwork T S).HasEdgeSeparation 2 := by
  classical
  obtain ⟨s,hs,hproper,x,y,w,h,hw,hh,he⟩ := h
  let F : Set (Fin n) := (s : Set (Fin n))
  have hrect : FamilyRectangle T F x (x+w) y (y+h) := by
    unfold FamilyRectangle
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,hpi⟩ := (mem_tileFamilyRegion T).mp hp
      have hpr : p ∈ translatedRectangle x y w h := by
        rw [← he]
        exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hpi⟩⟩
      exact ⟨⟨hpr.1,hpr.2.1⟩,hpr.2.2.1,hpr.2.2.2⟩
    · intro hp
      have hpr : p ∈ translatedRectangle x y w h := ⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2⟩
      rw [← he] at hpr
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hpr
      obtain ⟨his,hpi⟩ := Set.mem_iUnion.mp hi
      exact (mem_tileFamilyRegion T).mpr ⟨i,his,hpi⟩
  have htwo : ∃ i ∈ F, ∃ j ∈ F, i ≠ j := Finset.one_lt_card.mp hs
  have hpro : ∃ i, i ∉ F := by
    by_contra hn
    have hsall : (Finset.univ : Finset (Fin n)) ⊆ s := by
      intro i _
      by_contra hi
      exact hn ⟨i,hi⟩
    exact hproper.2 hsall
  exact ⟨rectangleCuts T x (x+w) y (y+h),rectangleCuts_subset T _ _ _ _,rectangleEdgePart F,
    familyRectangle_isEdgeSeparation T hrect (by linarith) (by linarith) htwo hpro⟩

/-- Exact characterization by indexed edge separations in some resolution. -/
theorem composite_iff_exists_partial_edgeSeparation (hp : T.IsPerfect) :
    T.IsComposite ↔ ∃ S : Finset (ℝ × ℝ), S ⊆ T.crossingPoints ∧ (partialCompletedNetwork T S).HasEdgeSeparation 2 :=
  ⟨exists_partial_edgeSeparation_of_composite T,
    fun ⟨S,_,h⟩ => composite_of_partial_edgeSeparation T S hp h⟩

theorem simple_iff_all_partial_no_edgeSeparation (hp : T.IsPerfect) :
    T.IsSimple ↔ ∀ S : Finset (ℝ × ℝ), S ⊆ T.crossingPoints → ¬ (partialCompletedNetwork T S).HasEdgeSeparation 2 := by
  constructor
  · intro hs S _
    exact simple_no_partial_edgeSeparation T S hp hs
  · intro hs hc
    obtain ⟨S,hS,hsep⟩ := exists_partial_edgeSeparation_of_composite T hc
    exact hs S hS hsep

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_partialSide_ne_exterior
#print axioms Theorie.Pavages.HorizontalSides.rectangleEdgePart
#print axioms Theorie.Pavages.HorizontalSides.none_not_mem_rectangleEdgePart
#print axioms Theorie.Pavages.HorizontalSides.some_mem_rectangleEdgePart_iff
#print axioms Theorie.Pavages.HorizontalSides.rectangleEdgePart_has_two
#print axioms Theorie.Pavages.HorizontalSides.rectangleEdgePart_compl_has_two
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_shared_side_height
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_edgeBoundary_subset
#print axioms Theorie.Pavages.HorizontalSides.familyRectangle_isEdgeSeparation
#print axioms Theorie.Pavages.HorizontalSides.exists_partial_edgeSeparation_of_composite
#print axioms Theorie.Pavages.HorizontalSides.composite_iff_exists_partial_edgeSeparation
#print axioms Theorie.Pavages.HorizontalSides.simple_iff_all_partial_no_edgeSeparation
