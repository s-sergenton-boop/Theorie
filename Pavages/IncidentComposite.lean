import Pavages.IncidentRegion
import Pavages.Simple

/-! # Rectangular incident regions and composite tilings -/
open Set Theorie.Reseaux
namespace Theorie.Pavages.HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Every component is incident to a tile, including the two poles. -/
theorem component_exists_incident_tile (c : HComponent T) :
    ∃ i : Fin n, (componentNetwork T).tail i = c ∨ (componentNetwork T).head i = c := by
  by_cases hb : c = bottomPole T
  · obtain ⟨i, hi⟩ := componentNetwork_exists_head T c
      (fun he => topPole_ne_bottomPole T (he.symm.trans hb))
    exact ⟨i, Or.inr hi⟩
  · obtain ⟨i, hi⟩ := componentNetwork_exists_tail T c hb
    exact ⟨i, Or.inl hi⟩

/-- At least two distinct tiles are incident to every interior component. -/
theorem exists_two_incident_tiles {C : Set (HComponent T)} (hn : C.Nonempty)
    (ht : topPole T ∉ C) (hb : bottomPole T ∉ C) :
    ∃ i ∈ incidentTiles T C, ∃ j ∈ incidentTiles T C, i ≠ j := by
  obtain ⟨c, hc⟩ := hn
  obtain ⟨i, hi⟩ := componentNetwork_exists_tail T c (fun he => hb (he ▸ hc))
  obtain ⟨j, hj⟩ := componentNetwork_exists_head T c (fun he => ht (he ▸ hc))
  refine ⟨i, Or.inl (hi.symm ▸ hc), j, Or.inr (hj.symm ▸ hc), ?_⟩
  intro he
  subst j
  exact componentNetwork_no_loop T i (hi.trans hj.symm)

/-- The selected region gives composition provided at least one tile is
not selected. No perfection is required for this implication. -/
theorem isComposite_of_small_component_boundary (C : Set (HComponent T))
    (hn : C.Nonempty) (hconn : ((componentSupportGraph T).induce C).Connected)
    (ht : topPole T ∉ C) (hb : bottomPole T ∉ C)
    (S : Finset (HComponent T)) (hS : S.card ≤ 2)
    (hB : vertexBoundary (componentSupportGraph T) C ⊆ (S : Set (HComponent T)))
    (hproper : ∃ i : Fin n, i ∉ incidentTiles T C) : T.IsComposite := by
  classical
  obtain ⟨a,b,l,r,hab,hlr,_,hr⟩ :=
    incidentRegion_rectangular_of_small_boundary T C hn hconn ht hb S hS hB
  let A := (incidentTiles T C).toFinset
  obtain ⟨i,hi,j,hj,hij⟩ := exists_two_incident_tiles T hn ht hb
  have hcard : 1 < A.card := Finset.one_lt_card.mpr
    ⟨i, by simpa [A] using hi, j, by simpa [A] using hj, hij⟩
  obtain ⟨k,hk⟩ := hproper
  have hstrict : A ⊂ Finset.univ := by
    apply lt_of_le_of_ne (Finset.subset_univ A)
    intro he
    apply hk
    have hm : k ∈ A := by rw [he]; exact Finset.mem_univ _
    simpa [A] using hm
  have hU : (⋃ i ∈ A, (T.tile i).carrier) = incidentRegion T C := by
    ext p
    simp only [Set.mem_iUnion, mem_incidentRegion]
    constructor
    · rintro ⟨i,hi,hpi⟩
      exact ⟨i, by simpa [A] using hi, hpi⟩
    · rintro ⟨i,hi,hpi⟩
      exact ⟨i, by simpa [A] using hi, hpi⟩
  refine ⟨A,hcard,hstrict,l,componentPotential T a,r-l,
    componentPotential T b - componentPotential T a,sub_pos.mpr hlr,sub_pos.mpr hab,?_⟩
  rw [hU,hr]
  ext p
  have hx : l + (r-l) = r := by ring
  have hy : componentPotential T a + (componentPotential T b - componentPotential T a) =
      componentPotential T b := by ring
  simp only [Set.mem_prod, Set.mem_Icc, translatedRectangle, Set.mem_ofPred_eq, hx, hy]
  tauto

/-- A vertex outside both the selected set and its allowed boundary
supplies a tile outside the selected family. -/
theorem exists_tile_not_incident_of_outside {C : Set (HComponent T)}
    {S : Set (HComponent T)} (hB : vertexBoundary (componentSupportGraph T) C ⊆ S)
    {d : HComponent T} (hd : d ∉ C) (hs : d ∉ S) :
    ∃ i : Fin n, i ∉ incidentTiles T C := by
  obtain ⟨i,hi⟩ := component_exists_incident_tile T d
  refine ⟨i, ?_⟩
  intro hm
  have he := incident_endpoints T hm
  have h : d ∈ C ∪ vertexBoundary (componentSupportGraph T) C := by
    rcases hi with hi | hi
    · rw [← hi]
      exact he.1
    · rw [← hi]
      exact he.2
  exact h.elim hd (fun h => hs (hB h))

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.component_exists_incident_tile
#print axioms Theorie.Pavages.HorizontalSides.exists_two_incident_tiles
#print axioms Theorie.Pavages.HorizontalSides.isComposite_of_small_component_boundary
#print axioms Theorie.Pavages.HorizontalSides.exists_tile_not_incident_of_outside
