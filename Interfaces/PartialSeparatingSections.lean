import Interfaces.PartialEdgeConnectivity
import Pavages.TileFamilies

/-! # From indexed edge separations to geometric composition
At a regular abscissa the horizontal sides of vertically consecutive
squares are assigned to the same partial cut, regardless of resolution.
The extreme heights of a selected edge family are shared vertices of the
completed network, including when an extreme is an outer pole. -/
open Set Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n) (S : Finset (ℝ × ℝ))

def selectedTiles (_T : Tiling W H n) (F : Set (Option (Fin n))) : Set (Fin n) := {i | some i ∈ F}

theorem selectedTiles_has_two {F : Set (Option (Fin n))} (hnone : none ∉ F)
    (h : ∃ e ∈ F, ∃ f ∈ F, e ≠ f) : ∃ i ∈ selectedTiles T F, ∃ j ∈ selectedTiles T F, i ≠ j := by
  obtain ⟨e,he,f,hf,hef⟩ := h
  cases e with
  | none => exact (hnone he).elim
  | some i =>
    cases f with
    | none => exact (hnone hf).elim
    | some j => exact ⟨i,he,j,hf,fun hij => hef (congrArg some hij)⟩

theorem selectedTiles_proper {F : Set (Option (Fin n))}
    (h : ∃ e ∉ F, ∃ f ∉ F, e ≠ f) : ∃ i : Fin n, i ∉ selectedTiles T F := by
  obtain ⟨e,he,f,hf,hef⟩ := h
  cases e with
  | some i => exact ⟨i,he⟩
  | none =>
    cases f with
    | none => exact (hef rfl).elim
    | some i => exact ⟨i,hf⟩

theorem partial_exists_tile_above_side (i : Fin n) {x : ℝ}
    (hx : T.IsRegularAbscissa x) (hp : (x,(T.tile i).y + (T.tile i).side) ∈ sideSet T (i,.upper))
    (hH : (T.tile i).y + (T.tile i).side < H) :
    ∃ j : Fin n, j ≠ i ∧ (T.tile j).x < x ∧ x < (T.tile j).x + (T.tile j).side ∧
      (T.tile j).y = (T.tile i).y + (T.tile i).side ∧
      (partialNetwork T S).head j = (partialNetwork T S).tail i := by
  obtain ⟨j,hne,hjl,hjr,hy,hc⟩ := exists_tile_above_side T i hx hp hH
  refine ⟨j,hne,hjl,hjr,hy,?_⟩
  exact partialSide_eq_of_overlap T S (j,.lower) (i,.upper) hc x ⟨hjl,hjr⟩
    (T.regular_abscissa_strict hx i hp.1.1 hp.1.2)

theorem partial_exists_tile_below_side (i : Fin n) {x : ℝ}
    (hx : T.IsRegularAbscissa x) (hp : (x,(T.tile i).y) ∈ sideSet T (i,.lower))
    (h0 : 0 < (T.tile i).y) :
    ∃ j : Fin n, j ≠ i ∧ (T.tile j).x < x ∧ x < (T.tile j).x + (T.tile j).side ∧
      (T.tile j).y + (T.tile j).side = (T.tile i).y ∧
      (partialNetwork T S).tail j = (partialNetwork T S).head i := by
  obtain ⟨j,hne,hjl,hjr,hy,hc⟩ := exists_tile_below_side T i hx hp h0
  refine ⟨j,hne,hjl,hjr,hy,?_⟩
  exact partialSide_eq_of_overlap T S (j,.upper) (i,.lower) hc x ⟨hjl,hjr⟩
    (T.regular_abscissa_strict hx i hp.1.1 hp.1.2)

theorem partial_boundary_tail_head {F : Set (Option (Fin n))} {i j : Fin n}
    (hi : i ∈ selectedTiles T F) (hj : j ∉ selectedTiles T F)
    (he : (partialNetwork T S).head j = (partialNetwork T S).tail i) :
    (partialNetwork T S).tail i ∈ (partialCompletedNetwork T S).edgePartBoundary F :=
  ⟨⟨some i,hi,Or.inl rfl⟩,⟨some j,hj,Or.inr he⟩⟩

theorem partial_boundary_head_tail {F : Set (Option (Fin n))} {i j : Fin n}
    (hi : i ∈ selectedTiles T F) (hj : j ∉ selectedTiles T F)
    (he : (partialNetwork T S).tail j = (partialNetwork T S).head i) :
    (partialNetwork T S).head i ∈ (partialCompletedNetwork T S).edgePartBoundary F :=
  ⟨⟨some i,hi,Or.inr rfl⟩,⟨some j,hj,Or.inl he⟩⟩

theorem partial_boundary_top {F : Set (Option (Fin n))} {i : Fin n}
    (hi : i ∈ selectedTiles T F) (hnone : none ∉ F)
    (he : (T.tile i).y + (T.tile i).side = H) :
    (partialNetwork T S).tail i ∈ (partialCompletedNetwork T S).edgePartBoundary F := by
  have ht := partial_eq_top_of_height T S ((partialNetwork T S).tail i)
    ((partialPotential_tail T S i).trans he)
  exact ⟨⟨some i,hi,Or.inl rfl⟩,⟨none,hnone,Or.inl ht.symm⟩⟩

theorem partial_boundary_bottom {F : Set (Option (Fin n))} {i : Fin n}
    (hi : i ∈ selectedTiles T F) (hnone : none ∉ F) (he : (T.tile i).y = 0) :
    (partialNetwork T S).head i ∈ (partialCompletedNetwork T S).edgePartBoundary F := by
  have hb := partial_eq_bottom_of_height T S ((partialNetwork T S).head i)
    ((partialPotential_head T S i).trans he)
  exact ⟨⟨some i,hi,Or.inr rfl⟩,⟨none,hnone,Or.inr hb.symm⟩⟩

theorem partial_boundary_of_max_tile {F : Set (Option (Fin n))} {i : Fin n}
    (hi : i ∈ selectedTiles T F) (hnone : none ∉ F)
    (hm : ∀ j ∈ selectedTiles T F, (T.tile j).y + (T.tile j).side ≤ (T.tile i).y + (T.tile i).side) :
    (partialNetwork T S).tail i ∈ (partialCompletedNetwork T S).edgePartBoundary F := by
  have hH := (partialPotential_mem_Icc T S ((partialNetwork T S).tail i)).2
  rw [partialPotential_tail T S i] at hH
  rcases lt_or_eq_of_le hH with hlt | he
  · obtain ⟨x,hx,hreg⟩ := exists_regular_abscissa_between T
      (show (T.tile i).x < (T.tile i).x + (T.tile i).side by linarith [(T.tile i).side_pos])
    have hp : (x,(T.tile i).y + (T.tile i).side) ∈ sideSet T (i,.upper) := ⟨⟨hx.1.le,hx.2.le⟩,rfl⟩
    obtain ⟨j,_,_,_,hy,hc⟩ := partial_exists_tile_above_side T S i hreg hp hlt
    apply partial_boundary_tail_head T S hi (j := j) _ hc
    intro hj
    linarith [hm j hj,(T.tile j).side_pos]
  · exact partial_boundary_top T S hi hnone he

theorem partial_boundary_of_min_tile {F : Set (Option (Fin n))} {i : Fin n}
    (hi : i ∈ selectedTiles T F) (hnone : none ∉ F)
    (hm : ∀ j ∈ selectedTiles T F, (T.tile i).y ≤ (T.tile j).y) :
    (partialNetwork T S).head i ∈ (partialCompletedNetwork T S).edgePartBoundary F := by
  have h0 := (partialPotential_mem_Icc T S ((partialNetwork T S).head i)).1
  rw [partialPotential_head T S i] at h0
  rcases lt_or_eq_of_le h0 with hlt | he
  · obtain ⟨x,hx,hreg⟩ := exists_regular_abscissa_between T
      (show (T.tile i).x < (T.tile i).x + (T.tile i).side by linarith [(T.tile i).side_pos])
    have hp : (x,(T.tile i).y) ∈ sideSet T (i,.lower) := ⟨⟨hx.1.le,hx.2.le⟩,rfl⟩
    obtain ⟨j,_,_,_,hy,hc⟩ := partial_exists_tile_below_side T S i hreg hp hlt
    apply partial_boundary_head_tail T S hi (j := j) _ hc
    intro hj
    linarith [hm j hj,(T.tile j).side_pos]
  · exact partial_boundary_bottom T S hi hnone he.symm

/-- The selected family is contained between two distinct boundary vertices
and these are the only boundary vertices when the separation has size two. -/
theorem partial_separation_band {F : Set (Option (Fin n))} (hnone : none ∉ F)
    (hF : (selectedTiles T F).Nonempty) (B : Finset (PartialComponent T S)) (hcard : B.card ≤ 2)
    (hB : (partialCompletedNetwork T S).edgePartBoundary F ⊆ (B : Set (PartialComponent T S))) :
    ∃ a b : PartialComponent T S, partialPotential T S a < partialPotential T S b ∧
      FamilyInBand T (selectedTiles T F) (partialPotential T S a) (partialPotential T S b) ∧
      (partialCompletedNetwork T S).edgePartBoundary F = ({a,b} : Set (PartialComponent T S)) := by
  classical
  obtain ⟨i,hi,hmin⟩ := Set.exists_min_image (selectedTiles T F) (fun j => (T.tile j).y)
    (Set.toFinite _) hF
  obtain ⟨j,hj,hmax⟩ := Set.exists_max_image (selectedTiles T F) (fun j => (T.tile j).y + (T.tile j).side)
    (Set.toFinite _) hF
  let a := (partialNetwork T S).head i
  let b := (partialNetwork T S).tail j
  have ha := partial_boundary_of_min_tile T S hi hnone hmin
  have hb := partial_boundary_of_max_tile T S hj hnone hmax
  have hab : partialPotential T S a < partialPotential T S b := by
    change partialPotential T S ((partialNetwork T S).head i) < partialPotential T S ((partialNetwork T S).tail j)
    rw [partialPotential_head T S i,partialPotential_tail T S j]
    linarith [hmax i hi,(T.tile i).side_pos]
  have hne : a ≠ b := fun he => (ne_of_lt hab) (congrArg (partialPotential T S) he)
  have hBpair : ({a,b} : Finset (PartialComponent T S)) = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hB ha
      · exact hB hb
    · simpa [hne] using hcard
  refine ⟨a,b,hab,?_,?_⟩
  · intro k hk
    change partialPotential T S ((partialNetwork T S).head i) ≤ (T.tile k).y ∧
      (T.tile k).y + (T.tile k).side ≤ partialPotential T S ((partialNetwork T S).tail j)
    rw [partialPotential_head T S i,partialPotential_tail T S j]
    exact ⟨hmin k hk,hmax k hk⟩
  · ext v
    constructor
    · intro hv
      have hm := hB hv
      rw [← hBpair] at hm
      simpa using hm
    · intro hv
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact ha
      · exact hb

theorem partial_regularFull_of_boundary {F : Set (Option (Fin n))} {a b : PartialComponent T S}
    (_hab : partialPotential T S a < partialPotential T S b)
    (hband : FamilyInBand T (selectedTiles T F) (partialPotential T S a) (partialPotential T S b))
    (hB : (partialCompletedNetwork T S).edgePartBoundary F ⊆ ({a,b} : Set (PartialComponent T S))) :
    FamilyRegularFull T (selectedTiles T F) (partialPotential T S a) (partialPotential T S b) := by
  intro x z y hx hz hy
  obtain ⟨i,hi,hzi⟩ := (mem_tileFamilyRegion T).mp hz
  change (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
    (T.tile i).y ≤ z ∧ z ≤ (T.tile i).y + (T.tile i).side at hzi
  by_cases hzy : z ≤ y
  · let A : Set (Fin n) := {j | j ∈ selectedTiles T F ∧
        (T.tile j).x ≤ x ∧ x ≤ (T.tile j).x + (T.tile j).side ∧ (T.tile j).y ≤ y}
    have hA : A.Nonempty := ⟨i,hi,hzi.1,hzi.2.1,hzi.2.2.1.trans hzy⟩
    obtain ⟨j,hj,hmax⟩ := Set.exists_max_image A
      (fun k => (T.tile k).y + (T.tile k).side) (Set.toFinite A) hA
    change j ∈ selectedTiles T F ∧ (T.tile j).x ≤ x ∧
      x ≤ (T.tile j).x + (T.tile j).side ∧ (T.tile j).y ≤ y at hj
    by_cases htop : y ≤ (T.tile j).y + (T.tile j).side
    · exact (mem_tileFamilyRegion T).mpr ⟨j,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2,htop⟩
    · exfalso
      have hlt : (T.tile j).y + (T.tile j).side < y := lt_of_not_ge htop
      have hlow : partialPotential T S a < (T.tile j).y + (T.tile j).side := by
        linarith [(T.tile j).side_pos,(hband j hj.1).1]
      have hhigh := hlt.trans_le hy.2
      have hp : (x,(T.tile j).y + (T.tile j).side) ∈ sideSet T (j,.upper) :=
        ⟨⟨hj.2.1,hj.2.2.1⟩,rfl⟩
      obtain ⟨k,_,hkl,hkr,hky,hkc⟩ := partial_exists_tile_above_side T S j hx hp
        (hhigh.trans_le (partialPotential_mem_Icc T S b).2)
      have hki : k ∈ selectedTiles T F := by
        by_contra hn
        have hv := hB (partial_boundary_tail_head T S hj.1 hn hkc)
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
        have he := partialPotential_tail T S j
        rcases hv with hv | hv <;> rw [hv] at he <;> linarith
      have hkA : k ∈ A := ⟨hki,hkl.le,hkr.le,hky.le.trans hlt.le⟩
      have hm := hmax k hkA
      change (T.tile k).y + (T.tile k).side ≤ (T.tile j).y + (T.tile j).side at hm
      linarith [(T.tile k).side_pos]
  · let A : Set (Fin n) := {j | j ∈ selectedTiles T F ∧
        (T.tile j).x ≤ x ∧ x ≤ (T.tile j).x + (T.tile j).side ∧ y ≤ (T.tile j).y + (T.tile j).side}
    have hA : A.Nonempty := ⟨i,hi,hzi.1,hzi.2.1,(le_of_not_ge hzy).trans hzi.2.2.2⟩
    obtain ⟨j,hj,hmin⟩ := Set.exists_min_image A (fun k => (T.tile k).y) (Set.toFinite A) hA
    change j ∈ selectedTiles T F ∧ (T.tile j).x ≤ x ∧
      x ≤ (T.tile j).x + (T.tile j).side ∧ y ≤ (T.tile j).y + (T.tile j).side at hj
    by_cases hbot : (T.tile j).y ≤ y
    · exact (mem_tileFamilyRegion T).mpr ⟨j,hj.1,hj.2.1,hj.2.2.1,hbot,hj.2.2.2⟩
    · exfalso
      have hlt : y < (T.tile j).y := lt_of_not_ge hbot
      have hlow := hy.1.trans_lt hlt
      have hhigh : (T.tile j).y < partialPotential T S b := by
        linarith [(T.tile j).side_pos,(hband j hj.1).2]
      have hp : (x,(T.tile j).y) ∈ sideSet T (j,.lower) := ⟨⟨hj.2.1,hj.2.2.1⟩,rfl⟩
      obtain ⟨k,_,hkl,hkr,hky,hkc⟩ := partial_exists_tile_below_side T S j hx hp
        ((partialPotential_mem_Icc T S a).1.trans_lt hlow)
      have hki : k ∈ selectedTiles T F := by
        by_contra hn
        have hv := hB (partial_boundary_head_tail T S hj.1 hn hkc)
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
        have he := partialPotential_head T S j
        rcases hv with hv | hv <;> rw [hv] at he <;> linarith
      have hkA : k ∈ A := ⟨hki,hkl.le,hkr.le,hlt.le.trans hky.ge⟩
      have hm := hmin k hkA
      change (T.tile j).y ≤ (T.tile k).y at hm
      linarith [(T.tile k).side_pos]

/-- A nontrivial indexed two-separation gives a compound perfect tiling,
for every selected resolution, with no planarity assumption. -/
theorem composite_of_partial_edgeSeparation (hp : T.IsPerfect)
    (h : (partialCompletedNetwork T S).HasEdgeSeparation 2) : T.IsComposite := by
  obtain ⟨F,hnone,hF,hC,B,hcard,hB⟩ := (partialCompleted_separation_iff T S).mp h
  have htwo := selectedTiles_has_two T hnone hF
  have hnonempty : (selectedTiles T F).Nonempty := by
    obtain ⟨i, hi, _, _, _⟩ := htwo
    exact ⟨i, hi⟩
  obtain ⟨a,b,hab,hband,hBpair⟩ := partial_separation_band T S hnone hnonempty B hcard hB
  exact composite_of_perfect_full_family T hp hband
    (partial_regularFull_of_boundary T S hab hband hBpair.subset) (selectedTiles_proper T hC) htwo

theorem simple_no_partial_edgeSeparation (hp : T.IsPerfect) (hs : T.IsSimple) :
    ¬ (partialCompletedNetwork T S).HasEdgeSeparation 2 :=
  fun h => hs (composite_of_partial_edgeSeparation T S hp h)

theorem simple_partial_three_connected (hp : T.IsPerfect) (hs : T.IsSimple) (hn : 1 < n) :
    IsVertexConnected (partialCompletedSupport T S) 3 :=
  partialCompleted_three_connected_of_no_separation T S hp hn (simple_no_partial_edgeSeparation T S hp hs)

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.selectedTiles
#print axioms Theorie.Pavages.HorizontalSides.selectedTiles_has_two
#print axioms Theorie.Pavages.HorizontalSides.selectedTiles_proper
#print axioms Theorie.Pavages.HorizontalSides.partial_exists_tile_above_side
#print axioms Theorie.Pavages.HorizontalSides.partial_exists_tile_below_side
#print axioms Theorie.Pavages.HorizontalSides.partial_boundary_tail_head
#print axioms Theorie.Pavages.HorizontalSides.partial_boundary_head_tail
#print axioms Theorie.Pavages.HorizontalSides.partial_boundary_top
#print axioms Theorie.Pavages.HorizontalSides.partial_boundary_bottom
#print axioms Theorie.Pavages.HorizontalSides.partial_boundary_of_max_tile
#print axioms Theorie.Pavages.HorizontalSides.partial_boundary_of_min_tile
#print axioms Theorie.Pavages.HorizontalSides.partial_separation_band
#print axioms Theorie.Pavages.HorizontalSides.partial_regularFull_of_boundary
#print axioms Theorie.Pavages.HorizontalSides.composite_of_partial_edgeSeparation
#print axioms Theorie.Pavages.HorizontalSides.simple_no_partial_edgeSeparation
#print axioms Theorie.Pavages.HorizontalSides.simple_partial_three_connected
