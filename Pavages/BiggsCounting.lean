import Interfaces.ComponentEndpoints

/-! # The junction counting identity
Count indexed tile corners and indexed component endpoints using the
local classification. No planar embedding or perfection is required. -/

open scoped BigOperators
namespace Theorie.Pavages

/-- The four outer rectangle corners, indexed by inward signs. -/
noncomputable def rectangleCorner (W H : ℝ) (q : Quadrant) : ℝ × ℝ :=
  (axisCorner 0 W q.1, axisCorner 0 H q.2)

theorem rectangleCorner_injective {W H : ℝ} (hW : 0 < W) (hH : 0 < H) :
    Function.Injective (rectangleCorner W H) := by
  intro q r he
  have hx : axisCorner 0 W q.1 = axisCorner 0 W r.1 := congrArg Prod.fst he
  have hy : axisCorner 0 H q.2 = axisCorner 0 H r.2 := congrArg Prod.snd he
  have hg := (axisGerm_corner_iff 0 W hW q.1 q.1).mpr rfl
  have hk := (axisGerm_corner_iff 0 H hH q.2 q.2).mpr rfl
  rw [hx] at hg
  rw [hy] at hk
  exact Prod.ext ((axisGerm_corner_iff 0 W hW r.1 q.1).mp hg)
    ((axisGerm_corner_iff 0 H hH r.2 q.2).mp hk)

theorem rectangleCorner_admissible_card {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (q : Quadrant) : (admissibleQuadrants W H (rectangleCorner W H q)).card = 1 := by
  have hx := axisGerm_closed ((axisGerm_corner_iff 0 W hW q.1 q.1).mpr rfl)
  have hy := axisGerm_closed ((axisGerm_corner_iff 0 H hH q.2 q.2).mpr rfl)
  have hp : rectangleCorner W H q ∈ rectangle W H := ⟨hx.1, hx.2, hy.1, hy.2⟩
  have hnx : ¬ (0 < axisCorner 0 W q.1 ∧ axisCorner 0 W q.1 < W) := by
    cases q.1 <;> simp [axisCorner]
  have hny : ¬ (0 < axisCorner 0 H q.2 ∧ axisCorner 0 H q.2 < H) := by
    cases q.2 <;> simp [axisCorner]
  rw [admissibleQuadrants_card hW hH hp]
  simp [rectangleCorner, hnx, hny]

/-- One admissible quadrant in the rectangle forces an outer corner. -/
theorem exists_rectangleCorner_of_admissible_card_one {W H : ℝ}
    (hW : 0 < W) (hH : 0 < H) {p : ℝ × ℝ} (hp : p ∈ rectangle W H)
    (hq : (admissibleQuadrants W H p).card = 1) :
    ∃ q : Quadrant, rectangleCorner W H q = p := by
  classical
  rw [admissibleQuadrants_card hW hH hp] at hq
  have hnx : ¬ (0 < p.1 ∧ p.1 < W) := by
    intro hx
    rw [ite_eq_left hx] at hq
    split_ifs at hq <;> omega
  have hny : ¬ (0 < p.2 ∧ p.2 < H) := by
    intro hy
    rw [ite_eq_right hnx, ite_eq_left hy] at hq
    omega
  have hx : ∃ d : Bool, axisCorner 0 W d = p.1 := by
    by_cases h : p.1 = 0
    · exact ⟨true, h.symm⟩
    · have hpos : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm h)
      have he : p.1 = W := le_antisymm hp.2.1 (le_of_not_gt (fun ht => hnx ⟨hpos, ht⟩))
      exact ⟨false, he.symm⟩
  have hy : ∃ d : Bool, axisCorner 0 H d = p.2 := by
    by_cases h : p.2 = 0
    · exact ⟨true, h.symm⟩
    · have hpos : 0 < p.2 := lt_of_le_of_ne hp.2.2.1 (Ne.symm h)
      have he : p.2 = H := le_antisymm hp.2.2.2 (le_of_not_gt (fun ht => hny ⟨hpos, ht⟩))
      exact ⟨false, he.symm⟩
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hy
  exact ⟨(d, e), Prod.ext hd he⟩

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Junctions classified by the number of indexed tile corners. -/
noncomputable def Tiling.junctionPointsOfMultiplicity (k : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact T.cornerPoints.filter (fun p => (T.cornerFiber p).card = k)

/-- The singleton-corner junctions are exactly the four outer corners. -/
theorem Tiling.card_junctionPointsOfMultiplicity_one :
    (T.junctionPointsOfMultiplicity 1).card = 4 := by
  classical
  have hc : (Finset.univ : Finset Quadrant).card = (T.junctionPointsOfMultiplicity 1).card := by
    apply Finset.card_bij (fun q _ => rectangleCorner W H q)
    · intro q _
      have hq := rectangleCorner_admissible_card T.width_pos T.height_pos q
      have hp := T.mem_cornerPoints_of_admissible_card_one _ hq
      have hj := T.junction_counts hp
      exact Finset.mem_filter.mpr ⟨hp, by omega⟩
    · intro q _ r _ he
      exact rectangleCorner_injective T.width_pos T.height_pos he
    · intro p hp
      have h := Finset.mem_filter.mp hp
      have hj := T.junction_counts h.1
      have hq : (admissibleQuadrants W H p).card = 1 := by omega
      obtain ⟨q, hq'⟩ := exists_rectangleCorner_of_admissible_card_one T.width_pos
        T.height_pos (T.cornerPoints_mem_rectangle h.1) hq
      exact ⟨q, Finset.mem_univ _, hq'⟩
  simpa [Quadrant] using hc.symm

/-- The corner fibres partition the entire indexed corner type. -/
theorem Tiling.biUnion_cornerFibers :
    T.cornerPoints.biUnion T.cornerFiber = Finset.univ := by
  classical
  ext j
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    apply Finset.mem_biUnion.mpr
    refine ⟨T.cornerPoint j, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem Tiling.sum_cornerFiber_card :
    (∑ p ∈ T.cornerPoints, (T.cornerFiber p).card) = 4 * n := by
  classical
  have hd : (T.cornerPoints : Set (ℝ × ℝ)).PairwiseDisjoint T.cornerFiber := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact hpq ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hk).2)
  rw [← Finset.card_biUnion hd, T.biUnion_cornerFibers, Finset.card_univ, card_cornerIndex]

/-- A weighted indicator sum is a weighted cardinal of its filter. -/
theorem sum_indicator_eq_mul_card_filter {α : Type*} (S : Finset α)
    (P : α → Prop) [DecidablePred P] (k : ℕ) :
    (∑ a ∈ S, if P a then k else 0) = k * (S.filter P).card := by
  calc
    _ = ∑ _a ∈ S.filter P, k := (Finset.sum_filter P (fun _ => k)).symm
    _ = _ := by simp [Nat.mul_comm]

/-- Count all four indexed corners of every tile by junction multiplicity. -/
theorem Tiling.corner_count :
    4 * n = 4 + 2 * (T.junctionPointsOfMultiplicity 2).card +
      4 * (T.junctionPointsOfMultiplicity 4).card := by
  classical
  calc
    4 * n = ∑ p ∈ T.cornerPoints, (T.cornerFiber p).card := T.sum_cornerFiber_card.symm
    _ = ∑ p ∈ T.cornerPoints, ((if (T.cornerFiber p).card = 1 then 1 else 0) +
      (if (T.cornerFiber p).card = 2 then 2 else 0) +
      (if (T.cornerFiber p).card = 4 then 4 else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rcases T.junction_ray_counts hp with h | h | h <;> simp [h.1]
    _ = _ := by
      simp only [Finset.sum_add_distrib, sum_indicator_eq_mul_card_filter, one_mul]
      change (T.junctionPointsOfMultiplicity 1).card +
        2 * (T.junctionPointsOfMultiplicity 2).card +
        4 * (T.junctionPointsOfMultiplicity 4).card = _
      rw [T.card_junctionPointsOfMultiplicity_one]

/-- The endpoint multiplicity is two at an outer corner, one at a T-junction,
and zero at a crossing. -/
theorem Tiling.junction_endpoint_weight {p : ℝ × ℝ} (hp : p ∈ T.cornerPoints) :
    (if (T.horizontalRaySigns p).card = 1 then 1 else 0 : ℕ) +
      (if (T.verticalRaySigns p).card = 1 then 1 else 0) =
      (if (T.cornerFiber p).card = 1 then 2 else 0) +
      (if (T.cornerFiber p).card = 2 then 1 else 0) := by
  classical
  rcases T.junction_ray_counts hp with h | h | h
  · simp [h.1, h.2.1, h.2.2]
  · rcases h.2 with hr | hr
    · simp [h.1, hr.1, hr.2]
    · simp [h.1, hr.1, hr.2]
  · simp [h.1, h.2.1, h.2.2]

/-- Count both horizontal and vertical endpoint occurrences. -/
theorem Tiling.endpoint_count :
    2 * Nat.card (HorizontalSides.HComponent T) +
      2 * Nat.card (HorizontalSides.HComponent T.transpose) =
      8 + (T.junctionPointsOfMultiplicity 2).card := by
  classical
  rw [← T.card_horizontalEndpointPoints, ← T.card_verticalEndpointPoints]
  have hs : (∑ p ∈ T.cornerPoints,
      ((if (T.horizontalRaySigns p).card = 1 then 1 else 0 : ℕ) +
        (if (T.verticalRaySigns p).card = 1 then 1 else 0))) =
      ∑ p ∈ T.cornerPoints, ((if (T.cornerFiber p).card = 1 then 2 else 0) +
        (if (T.cornerFiber p).card = 2 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact T.junction_endpoint_weight hp
  simp only [Finset.sum_add_distrib, sum_indicator_eq_mul_card_filter, one_mul] at hs
  change T.horizontalEndpointPoints.card + T.verticalEndpointPoints.card =
    2 * (T.junctionPointsOfMultiplicity 1).card + (T.junctionPointsOfMultiplicity 2).card at hs
  rw [T.card_junctionPointsOfMultiplicity_one] at hs
  omega

/-- Biggs' counting identity for closed components and four-way crossings. -/
theorem Tiling.component_count_add_crossings :
    Nat.card (HorizontalSides.HComponent T) +
      Nat.card (HorizontalSides.HComponent T.transpose) +
      (T.junctionPointsOfMultiplicity 4).card = n + 3 := by
  have hc := T.corner_count
  have he := T.endpoint_count
  omega

#print axioms rectangleCorner
#print axioms rectangleCorner_injective
#print axioms rectangleCorner_admissible_card
#print axioms exists_rectangleCorner_of_admissible_card_one
#print axioms Tiling.junctionPointsOfMultiplicity
#print axioms Tiling.card_junctionPointsOfMultiplicity_one
#print axioms Tiling.biUnion_cornerFibers
#print axioms Tiling.sum_cornerFiber_card
#print axioms sum_indicator_eq_mul_card_filter
#print axioms Tiling.corner_count
#print axioms Tiling.junction_endpoint_weight
#print axioms Tiling.endpoint_count
#print axioms Tiling.component_count_add_crossings

end Theorie.Pavages
