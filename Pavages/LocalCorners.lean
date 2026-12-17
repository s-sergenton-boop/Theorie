import Mathlib.Data.Fintype.Prod
import Pavages.LocalQuadrants

/-! # Indexed corners and quadrant fibres
The signs at a corner point towards the interior of its tile.
See ETUDE-100.md, V.2a. -/

namespace Theorie.Pavages

/-- The endpoint from which the sign points into the interval. -/
noncomputable def axisCorner (l r : ℝ) (d : Bool) : ℝ :=
  if d then l else r

/-- At the corresponding endpoint exactly the inward sign is admissible. -/
theorem axisGerm_corner_iff (l r : ℝ) (h : l < r) (d e : Bool) :
    axisGerm l r (axisCorner l r d) e ↔ e = d := by
  cases d <;> cases e <;> simp [axisCorner, axisGerm] <;> exact h

/-- Every admissible germ lies in the closed interval. -/
theorem axisGerm_closed {l r x : ℝ} {d : Bool} (h : axisGerm l r x d) :
    l ≤ x ∧ x ≤ r := by
  cases d
  · exact ⟨h.1.le, h.2⟩
  · exact ⟨h.1, h.2.le⟩

/-- Either sign is admissible at an interior point. -/
theorem axisGerm_of_strict {l r x : ℝ} (h : l < x ∧ x < r) (d : Bool) :
    axisGerm l r x d := by
  cases d
  · exact ⟨h.1, h.2.le⟩
  · exact ⟨h.1.le, h.2⟩

/-- A germ is either the inward germ of its endpoint or an interior germ. -/
theorem axisGerm_eq_corner_or_strict {l r x : ℝ} {d : Bool}
    (h : axisGerm l r x d) : x = axisCorner l r d ∨ (l < x ∧ x < r) := by
  cases d
  · change l < x ∧ x ≤ r at h
    change x = r ∨ (l < x ∧ x < r)
    rcases lt_or_eq_of_le h.2 with hr | hr
    · exact Or.inr ⟨h.1, hr⟩
    · exact Or.inl hr
  · change l ≤ x ∧ x < r at h
    change x = l ∨ (l < x ∧ x < r)
    rcases lt_or_eq_of_le h.1 with hl | hl
    · exact Or.inr ⟨hl, h.2⟩
    · exact Or.inl hl.symm

/-- The finite set of admissible signs at a coordinate. -/
noncomputable def axisDirections (l r x : ℝ) : Finset Bool := by
  classical
  exact Finset.univ.filter (axisGerm l r x)

theorem mem_axisDirections (l r x : ℝ) (d : Bool) :
    d ∈ axisDirections l r x ↔ axisGerm l r x d := by
  classical
  simp [axisDirections]

/-- A nondegenerate interval has one inward sign at an endpoint, two inside. -/
theorem axisDirections_card {l r x : ℝ} (hlr : l < r) (hx : l ≤ x ∧ x ≤ r) :
    (axisDirections l r x).card = if l < x ∧ x < r then 2 else 1 := by
  classical
  by_cases h : l < x ∧ x < r
  · have he : axisDirections l r x = Finset.univ := by
      ext d
      exact ⟨fun _ => Finset.mem_univ _, fun _ =>
        (mem_axisDirections _ _ _ _).mpr (axisGerm_of_strict h d)⟩
    simp [he, h]
  · have he : x = l ∨ x = r := by
      rcases lt_or_eq_of_le hx.1 with h1 | h1
      · rcases lt_or_eq_of_le hx.2 with h2 | h2
        · exact (h ⟨h1, h2⟩).elim
        · exact Or.inr h2
      · exact Or.inl h1.symm
    rcases he with he | he
    · subst x
      have hs : axisDirections l r l = {true} := by
        ext d
        rw [mem_axisDirections, Finset.mem_singleton]
        exact axisGerm_corner_iff l r hlr true d
      simp [hs]
    · subst x
      have hs : axisDirections l r r = {false} := by
        ext d
        rw [mem_axisDirections, Finset.mem_singleton]
        exact axisGerm_corner_iff l r hlr false d
      simp [hs]

/-- A corner indexed by the two inward signs. -/
noncomputable def Square.localCorner (s : Square) (q : Quadrant) : ℝ × ℝ :=
  (axisCorner s.x (s.x + s.side) q.1, axisCorner s.y (s.y + s.side) q.2)

/-- Only the corresponding quadrant is occupied at a tile corner. -/
theorem Square.occupies_localCorner_iff (s : Square) (q r : Quadrant) :
    s.OccupiesQuadrant (s.localCorner q) r ↔ r = q := by
  change (axisGerm s.x (s.x + s.side) (axisCorner s.x (s.x + s.side) q.1) r.1 ∧
    axisGerm s.y (s.y + s.side) (axisCorner s.y (s.y + s.side) q.2) r.2) ↔ r = q
  rw [axisGerm_corner_iff _ _ (lt_add_of_pos_right _ s.side_pos),
    axisGerm_corner_iff _ _ (lt_add_of_pos_right _ s.side_pos)]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- Occupation implies membership in the closed square. -/
theorem Square.occupies_mem_carrier (s : Square) {p : ℝ × ℝ} {q : Quadrant}
    (h : s.OccupiesQuadrant p q) : p ∈ s.carrier := by
  have hx := axisGerm_closed h.1
  have hy := axisGerm_closed h.2
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- Quadrants occupied by a given tile at a point. -/
noncomputable def Square.quadrantFiber (s : Square) (p : ℝ × ℝ) : Finset Quadrant := by
  classical
  exact Finset.univ.filter (s.OccupiesQuadrant p)

theorem Square.mem_quadrantFiber (s : Square) (p : ℝ × ℝ) (q : Quadrant) :
    q ∈ s.quadrantFiber p ↔ s.OccupiesQuadrant p q := by
  classical
  simp [Square.quadrantFiber]

/-- The fibre is the product of its two independent sets of signs. -/
theorem Square.quadrantFiber_eq_product (s : Square) (p : ℝ × ℝ) :
    s.quadrantFiber p = (axisDirections s.x (s.x + s.side) p.1).product
      (axisDirections s.y (s.y + s.side) p.2) := by
  ext q
  rw [s.mem_quadrantFiber, Finset.product_eq_sprod, Finset.mem_product,
    mem_axisDirections, mem_axisDirections]; rfl

/-- A point of a square occupies one, two or four quadrants, with the two
sign sets independent. -/
theorem Square.quadrantFiber_card (s : Square) {p : ℝ × ℝ} (hp : p ∈ s.carrier) :
    (s.quadrantFiber p).card =
      (if s.x < p.1 ∧ p.1 < s.x + s.side then 2 else 1) *
      (if s.y < p.2 ∧ p.2 < s.y + s.side then 2 else 1) := by
  classical
  rw [s.quadrantFiber_eq_product, Finset.product_eq_sprod, Finset.card_product,
    axisDirections_card (lt_add_of_pos_right _ s.side_pos) ⟨hp.1, hp.2.1⟩,
    axisDirections_card (lt_add_of_pos_right _ s.side_pos) ⟨hp.2.2.1, hp.2.2.2⟩]

/-- The singleton fibres are precisely the indexed corners. -/
theorem Square.quadrantFiber_eq_singleton_iff (s : Square) (p : ℝ × ℝ) (q : Quadrant) :
    s.quadrantFiber p = {q} ↔ p = s.localCorner q := by
  classical
  constructor
  · intro h
    have hq : s.OccupiesQuadrant p q := (s.mem_quadrantFiber p q).mp (by rw [h]; simp)
    have hx : p.1 = axisCorner s.x (s.x + s.side) q.1 := by
      rcases axisGerm_eq_corner_or_strict hq.1 with hx | hx
      · exact hx
      · have hm : (Bool.not q.1, q.2) ∈ s.quadrantFiber p :=
          (s.mem_quadrantFiber p _).mpr ⟨axisGerm_of_strict hx _, hq.2⟩
        rw [h, Finset.mem_singleton] at hm
        have he := congrArg Prod.fst hm
        change Bool.not q.1 = q.1 at he
        cases hsign : q.1 <;> simp [hsign] at he
    have hy : p.2 = axisCorner s.y (s.y + s.side) q.2 := by
      rcases axisGerm_eq_corner_or_strict hq.2 with hy | hy
      · exact hy
      · have hm : (q.1, Bool.not q.2) ∈ s.quadrantFiber p :=
          (s.mem_quadrantFiber p _).mpr ⟨hq.1, axisGerm_of_strict hy _⟩
        rw [h, Finset.mem_singleton] at hm
        have he := congrArg Prod.snd hm
        change Bool.not q.2 = q.2 at he
        cases hsign : q.2 <;> simp [hsign] at he
    exact Prod.ext hx hy
  · intro h
    subst p
    ext r
    rw [s.mem_quadrantFiber, Finset.mem_singleton]
    exact s.occupies_localCorner_iff q r

/-- Indexed occurrences of tile corners, with multiplicity at shared points. -/
abbrev CornerIndex (n : ℕ) := Fin n × Quadrant

theorem card_cornerIndex (n : ℕ) : Fintype.card (CornerIndex n) = 4 * n := by
  simp [CornerIndex, Quadrant, Nat.mul_comm]

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

noncomputable def Tiling.cornerPoint (j : CornerIndex n) : ℝ × ℝ :=
  (T.tile j.1).localCorner j.2

/-- Every indexed corner is a point of the rectangle. -/
theorem Tiling.cornerPoint_mem_rectangle (j : CornerIndex n) :
    T.cornerPoint j ∈ rectangle W H := by
  apply T.tile_subset j.1
  exact (T.tile j.1).occupies_mem_carrier
    (((T.tile j.1).occupies_localCorner_iff j.2 j.2).mpr rfl)

/-- Geometric points of corners, without multiplicities. -/
noncomputable def Tiling.cornerPoints : Finset (ℝ × ℝ) := by
  classical
  exact Finset.univ.image T.cornerPoint

/-- The indexed occurrences over one geometric point. -/
noncomputable def Tiling.cornerFiber (p : ℝ × ℝ) : Finset (CornerIndex n) := by
  classical
  exact Finset.univ.filter (fun j => T.cornerPoint j = p)

theorem Tiling.mem_cornerFiber_iff (p : ℝ × ℝ) (j : CornerIndex n) :
    j ∈ T.cornerFiber p ↔ (T.tile j.1).quadrantFiber p = {j.2} := by
  classical
  rw [(T.tile j.1).quadrantFiber_eq_singleton_iff]
  simp [Tiling.cornerFiber, Tiling.cornerPoint, eq_comm]

/-- At most one indexed corner at a point can point into a fixed quadrant. -/
theorem Tiling.cornerFiber_sign_injective (p : ℝ × ℝ) :
    Set.InjOn (fun j : CornerIndex n => j.2) (T.cornerFiber p : Set (CornerIndex n)) := by
  intro i hi j hj he
  have hi' := (T.mem_cornerFiber_iff p i).mp hi
  have hj' := (T.mem_cornerFiber_iff p j).mp hj
  have hio : (T.tile i.1).OccupiesQuadrant p i.2 :=
    ((T.tile i.1).mem_quadrantFiber p i.2).mp (by rw [hi']; simp)
  have hjo : (T.tile j.1).OccupiesQuadrant p i.2 := by
    apply ((T.tile j.1).mem_quadrantFiber p i.2).mp
    rw [hj', Finset.mem_singleton]
    exact he
  obtain ⟨k, _, hk⟩ := T.existsUnique_quadrant_tile p i.2
    (T.occupied_quadrant_inside p i.2 i.1 hio)
  exact Prod.ext ((hk i.1 hio).trans (hk j.1 hjo).symm) he

/-- At most four indexed corners occur at any geometric point. -/
theorem Tiling.cornerFiber_card_le_four (p : ℝ × ℝ) :
    (T.cornerFiber p).card ≤ 4 := by
  have h := Finset.card_le_card_of_injOn (s := T.cornerFiber p)
    (t := (Finset.univ : Finset Quadrant)) (fun j : CornerIndex n => j.2)
    (fun _ _ => Finset.mem_univ _) (T.cornerFiber_sign_injective p)
  simpa [Quadrant] using h

#print axioms axisCorner
#print axioms axisGerm_corner_iff
#print axioms axisGerm_closed
#print axioms axisGerm_of_strict
#print axioms axisGerm_eq_corner_or_strict
#print axioms axisDirections
#print axioms mem_axisDirections
#print axioms axisDirections_card
#print axioms Square.localCorner
#print axioms Square.occupies_localCorner_iff
#print axioms Square.occupies_mem_carrier
#print axioms Square.quadrantFiber
#print axioms Square.mem_quadrantFiber
#print axioms Square.quadrantFiber_eq_product
#print axioms Square.quadrantFiber_card
#print axioms Square.quadrantFiber_eq_singleton_iff
#print axioms CornerIndex
#print axioms card_cornerIndex
#print axioms Tiling.cornerPoint
#print axioms Tiling.cornerPoint_mem_rectangle
#print axioms Tiling.cornerPoints
#print axioms Tiling.cornerFiber
#print axioms Tiling.mem_cornerFiber_iff
#print axioms Tiling.cornerFiber_sign_injective
#print axioms Tiling.cornerFiber_card_le_four

end Theorie.Pavages
