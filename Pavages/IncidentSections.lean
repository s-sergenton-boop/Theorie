import Interfaces.ComponentBounds
import Pavages.VerticalSections

/-! # Vertical sections of tiles incident to a set of components -/
open Set Theorie.Reseaux Theorie.Topologie
namespace Theorie.Pavages.HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- All tiles incident to at least one of the selected components. -/
def incidentTiles (C : Set (HComponent T)) : Set (Fin n) :=
  {i | (componentNetwork T).tail i ∈ C ∨ (componentNetwork T).head i ∈ C}

/-- Closed geometric union of all incident tiles. -/
def incidentRegion (C : Set (HComponent T)) : Set (ℝ × ℝ) :=
  ⋃ i : incidentTiles T C, (T.tile i.val).carrier

theorem mem_incidentRegion {C : Set (HComponent T)} {p : ℝ × ℝ} :
    p ∈ incidentRegion T C ↔ ∃ i ∈ incidentTiles T C, p ∈ (T.tile i).carrier := by
  unfold incidentRegion
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact ⟨i.val, i.property, hi⟩
  · rintro ⟨i, hi, hp⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hp⟩

/-- Both endpoints of an incident tile lie in the selected set or its boundary. -/
theorem incident_endpoints {C : Set (HComponent T)} {i : Fin n}
    (hi : i ∈ incidentTiles T C) :
    (componentNetwork T).tail i ∈ C ∪ vertexBoundary (componentSupportGraph T) C ∧
    (componentNetwork T).head i ∈ C ∪ vertexBoundary (componentSupportGraph T) C := by
  have hadj : (componentSupportGraph T).Adj ((componentNetwork T).tail i)
      ((componentNetwork T).head i) :=
    (componentSupportGraph_adj T).mpr (Or.inl ⟨i, rfl, rfl⟩)
  change (componentNetwork T).tail i ∈ C ∨ (componentNetwork T).head i ∈ C at hi
  constructor
  · by_cases ht : (componentNetwork T).tail i ∈ C
    · exact Or.inl ht
    · have hh := hi.resolve_left ht
      exact Or.inr ((mem_vertexBoundary _).mpr ⟨ht, _, hh, hadj.symm⟩)
  · by_cases hh : (componentNetwork T).head i ∈ C
    · exact Or.inl hh
    · have ht := hi.resolve_right hh
      exact Or.inr ((mem_vertexBoundary _).mpr ⟨hh, _, ht, hadj⟩)

/-- Every component height lies between the two outer heights. -/
theorem componentPotential_mem_Icc (c : HComponent T) :
    componentPotential T c ∈ Icc (0 : ℝ) H := by
  obtain ⟨p, hp⟩ := (componentUnion_isConnected (sideSet T) (side_connected T) c).nonempty
  obtain ⟨j, _, hj⟩ := (mem_componentUnion (sideSet T) c p).mp hp
  have hr := T.tile_subset j.1 (side_subset_tile T j hj)
  change 0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ H at hr
  rw [← componentPotential_spec T c hp]
  exact ⟨hr.2.2.1, hr.2.2.2⟩

/-- Bounds for the potential at both endpoints of a selected tile. -/
theorem incident_tile_band {C : Set (HComponent T)} {a b : HComponent T}
    (hab : componentPotential T a < componentPotential T b)
    (hB : vertexBoundary (componentSupportGraph T) C ⊆ ({a, b} : Set (HComponent T)))
    (hC : ∀ c ∈ C, componentPotential T a < componentPotential T c ∧
      componentPotential T c < componentPotential T b)
    {i : Fin n} (hi : i ∈ incidentTiles T C) :
    componentPotential T a ≤ (T.tile i).y ∧
      (T.tile i).y + (T.tile i).side ≤ componentPotential T b := by
  have hmem : ∀ v ∈ C ∪ vertexBoundary (componentSupportGraph T) C,
      componentPotential T a ≤ componentPotential T v ∧
        componentPotential T v ≤ componentPotential T b := by
    intro v hv
    rcases hv with hv | hv
    · exact ⟨(hC v hv).1.le, (hC v hv).2.le⟩
    · have hp := hB hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
  have he := incident_endpoints T hi
  have hl := (hmem _ he.2).1
  have hu := (hmem _ he.1).2
  change componentPotential T a ≤ componentPotential T (sideComponent T (i, .lower)) at hl
  change componentPotential T (sideComponent T (i, .upper)) ≤ componentPotential T b at hu
  rw [componentPotential_side] at hl hu
  exact ⟨hl, hu⟩

/-- An endpoint strictly inside the band must itself be selected. -/
theorem incident_endpoint_internal {C : Set (HComponent T)} {a b v : HComponent T}
    (hB : vertexBoundary (componentSupportGraph T) C ⊆ ({a, b} : Set (HComponent T)))
    (hv : v ∈ C ∪ vertexBoundary (componentSupportGraph T) C)
    (ha : componentPotential T a < componentPotential T v)
    (hb : componentPotential T v < componentPotential T b) : v ∈ C := by
  rcases hv with hv | hv
  · exact hv
  · have hp := hB hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact (lt_irrefl _ ha).elim
    · exact (lt_irrefl _ hb).elim

/-- A nonempty section at a regular abscissa fills the whole band. -/
theorem incident_section_full {C : Set (HComponent T)} {a b : HComponent T}
    (hab : componentPotential T a < componentPotential T b)
    (hB : vertexBoundary (componentSupportGraph T) C ⊆ ({a, b} : Set (HComponent T)))
    (hC : ∀ c ∈ C, componentPotential T a < componentPotential T c ∧
      componentPotential T c < componentPotential T b)
    {x z : ℝ} (hx : T.IsRegularAbscissa x) (hz : (x, z) ∈ incidentRegion T C)
    {y : ℝ} (hy : y ∈ Icc (componentPotential T a) (componentPotential T b)) :
    (x, y) ∈ incidentRegion T C := by
  obtain ⟨i, hi, hzi⟩ := (mem_incidentRegion T).mp hz
  change (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
    (T.tile i).y ≤ z ∧ z ≤ (T.tile i).y + (T.tile i).side at hzi
  by_cases hzy : z ≤ y
  · let A : Set (Fin n) := {j | j ∈ incidentTiles T C ∧
        (T.tile j).x ≤ x ∧ x ≤ (T.tile j).x + (T.tile j).side ∧ (T.tile j).y ≤ y}
    have hA : A.Nonempty := ⟨i, hi, hzi.1, hzi.2.1, hzi.2.2.1.trans hzy⟩
    obtain ⟨j, hj, hmax⟩ := Set.exists_max_image A
      (fun k => (T.tile k).y + (T.tile k).side) (Set.toFinite A) hA
    change j ∈ incidentTiles T C ∧ (T.tile j).x ≤ x ∧
      x ≤ (T.tile j).x + (T.tile j).side ∧ (T.tile j).y ≤ y at hj
    by_cases htop : y ≤ (T.tile j).y + (T.tile j).side
    · exact (mem_incidentRegion T).mpr ⟨j, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2, htop⟩
    · exfalso
      have hlt : (T.tile j).y + (T.tile j).side < y := lt_of_not_ge htop
      have hband := incident_tile_band T hab hB hC hj.1
      have hlow : componentPotential T a < (T.tile j).y + (T.tile j).side := by
        linarith [(T.tile j).side_pos, hband.1]
      have hhigh := hlt.trans_le hy.2
      have hv := (incident_endpoints T hj.1).1
      change sideComponent T (j, .upper) ∈ C ∪ vertexBoundary (componentSupportGraph T) C at hv
      have hvc : sideComponent T (j, .upper) ∈ C := by
        apply incident_endpoint_internal T hB hv
        · rw [componentPotential_side]; exact hlow
        · rw [componentPotential_side]; exact hhigh
      have hp : (x, (T.tile j).y + (T.tile j).side) ∈ sideSet T (j, .upper) :=
        ⟨⟨hj.2.1, hj.2.2.1⟩, rfl⟩
      obtain ⟨k, _, hkl, hkr, hky, hkc⟩ := exists_tile_above_side T j hx hp
        (hhigh.trans_le (componentPotential_mem_Icc T b).2)
      have hki : k ∈ incidentTiles T C := by
        right
        change sideComponent T (k, .lower) ∈ C
        rw [hkc]; exact hvc
      have hkA : k ∈ A := ⟨hki, hkl.le, hkr.le, hky.le.trans hlt.le⟩
      have hm := hmax k hkA
      change (T.tile k).y + (T.tile k).side ≤ (T.tile j).y + (T.tile j).side at hm
      linarith [(T.tile k).side_pos]
  · let A : Set (Fin n) := {j | j ∈ incidentTiles T C ∧
        (T.tile j).x ≤ x ∧ x ≤ (T.tile j).x + (T.tile j).side ∧
        y ≤ (T.tile j).y + (T.tile j).side}
    have hA : A.Nonempty := ⟨i, hi, hzi.1, hzi.2.1, (le_of_not_ge hzy).trans hzi.2.2.2⟩
    obtain ⟨j, hj, hmin⟩ := Set.exists_min_image A
      (fun k => (T.tile k).y) (Set.toFinite A) hA
    change j ∈ incidentTiles T C ∧ (T.tile j).x ≤ x ∧
      x ≤ (T.tile j).x + (T.tile j).side ∧ y ≤ (T.tile j).y + (T.tile j).side at hj
    by_cases hbot : (T.tile j).y ≤ y
    · exact (mem_incidentRegion T).mpr ⟨j, hj.1, hj.2.1, hj.2.2.1, hbot, hj.2.2.2⟩
    · exfalso
      have hlt : y < (T.tile j).y := lt_of_not_ge hbot
      have hband := incident_tile_band T hab hB hC hj.1
      have hlow := hy.1.trans_lt hlt
      have hhigh : (T.tile j).y < componentPotential T b := by
        linarith [(T.tile j).side_pos, hband.2]
      have hv := (incident_endpoints T hj.1).2
      change sideComponent T (j, .lower) ∈ C ∪ vertexBoundary (componentSupportGraph T) C at hv
      have hvc : sideComponent T (j, .lower) ∈ C := by
        apply incident_endpoint_internal T hB hv
        · rw [componentPotential_side]; exact hlow
        · rw [componentPotential_side]; exact hhigh
      have hp : (x, (T.tile j).y) ∈ sideSet T (j, .lower) :=
        ⟨⟨hj.2.1, hj.2.2.1⟩, rfl⟩
      obtain ⟨k, _, hkl, hkr, hky, hkc⟩ := exists_tile_below_side T j hx hp
        ((componentPotential_mem_Icc T a).1.trans_lt hlow)
      have hki : k ∈ incidentTiles T C := by
        left
        change sideComponent T (k, .upper) ∈ C
        rw [hkc]; exact hvc
      have hkA : k ∈ A := ⟨hki, hkl.le, hkr.le, hlt.le.trans hky.ge⟩
      have hm := hmin k hkA
      change (T.tile j).y ≤ (T.tile k).y at hm
      linarith [(T.tile k).side_pos]

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.incidentTiles
#print axioms Theorie.Pavages.HorizontalSides.incidentRegion
#print axioms Theorie.Pavages.HorizontalSides.mem_incidentRegion
#print axioms Theorie.Pavages.HorizontalSides.incident_endpoints
#print axioms Theorie.Pavages.HorizontalSides.componentPotential_mem_Icc
#print axioms Theorie.Pavages.HorizontalSides.incident_tile_band
#print axioms Theorie.Pavages.HorizontalSides.incident_endpoint_internal
#print axioms Theorie.Pavages.HorizontalSides.incident_section_full
