import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Pavages.LocalCorners

/-! # Local counts of junctions
The admissible quadrants are partitioned by the indexed tiles. The counts
of singleton, double and quadruple fibres determine the junction types.
See ETUDE-100.md, V.2b. -/

open scoped BigOperators
namespace Theorie.Pavages

/-- The admissible quadrant germs of the outer rectangle. -/
noncomputable def admissibleQuadrants (W H : ℝ) (p : ℝ × ℝ) : Finset Quadrant :=
  axisDirections 0 W p.1 ×ˢ axisDirections 0 H p.2

theorem mem_admissibleQuadrants (W H : ℝ) (p : ℝ × ℝ) (q : Quadrant) :
    q ∈ admissibleQuadrants W H p ↔ quadrantInside W H p q := by
  rw [admissibleQuadrants, Finset.mem_product, mem_axisDirections, mem_axisDirections]; rfl

/-- One, two or four admissible quadrants, according to the outer boundary. -/
theorem admissibleQuadrants_card {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    {p : ℝ × ℝ} (hp : p ∈ rectangle W H) :
    (admissibleQuadrants W H p).card =
      (if 0 < p.1 ∧ p.1 < W then 2 else 1) *
      (if 0 < p.2 ∧ p.2 < H then 2 else 1) := by
  classical
  rw [admissibleQuadrants, Finset.card_product,
    axisDirections_card hW ⟨hp.1, hp.2.1⟩,
    axisDirections_card hH ⟨hp.2.2.1, hp.2.2.2⟩]

/-- A tile occupies zero, one, two or four quadrants at any point. -/
theorem Square.quadrantFiber_card_cases (s : Square) (p : ℝ × ℝ) :
    (s.quadrantFiber p).card = 0 ∨ (s.quadrantFiber p).card = 1 ∨
    (s.quadrantFiber p).card = 2 ∨ (s.quadrantFiber p).card = 4 := by
  classical
  by_cases hp : p ∈ s.carrier
  · rw [s.quadrantFiber_card hp]
    split_ifs <;> decide
  · left
    by_contra hn
    obtain ⟨q, hq⟩ := Finset.card_ne_zero.mp hn
    exact hp (s.occupies_mem_carrier ((s.mem_quadrantFiber p q).mp hq))

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Different indexed tiles have disjoint local quadrant fibres. -/
theorem Tiling.quadrantFibers_disjoint (p : ℝ × ℝ) {i j : Fin n} (hij : i ≠ j) :
    Disjoint ((T.tile i).quadrantFiber p) ((T.tile j).quadrantFiber p) := by
  apply Finset.disjoint_left.mpr
  intro q hi hj
  have hi' := ((T.tile i).mem_quadrantFiber p q).mp hi
  have hj' := ((T.tile j).mem_quadrantFiber p q).mp hj
  obtain ⟨k, _, hk⟩ := T.existsUnique_quadrant_tile p q
    (T.occupied_quadrant_inside p q i hi')
  exact hij ((hk i hi').trans (hk j hj').symm)

/-- The local fibres cover exactly the admissible quadrants. -/
theorem Tiling.biUnion_quadrantFibers (p : ℝ × ℝ) :
    (Finset.univ : Finset (Fin n)).biUnion (fun i => (T.tile i).quadrantFiber p) =
      admissibleQuadrants W H p := by
  ext q
  rw [Finset.mem_biUnion, mem_admissibleQuadrants]
  constructor
  · rintro ⟨i, _, hi⟩
    exact T.occupied_quadrant_inside p q i (((T.tile i).mem_quadrantFiber p q).mp hi)
  · intro hq
    obtain ⟨i, hi, _⟩ := T.existsUnique_quadrant_tile p q hq
    exact ⟨i, Finset.mem_univ _, ((T.tile i).mem_quadrantFiber p q).mpr hi⟩

/-- The sum of the cardinalities of the local fibres counts the admissible quadrants. -/
theorem Tiling.sum_quadrantFiber_card (p : ℝ × ℝ) :
    (∑ i : Fin n, ((T.tile i).quadrantFiber p).card) = (admissibleQuadrants W H p).card := by
  have h : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => (T.tile i).quadrantFiber p) := by
    intro i _ j _ hij
    exact T.quadrantFibers_disjoint p hij
  rw [← T.biUnion_quadrantFibers p, Finset.card_biUnion h]

/-- Tiles classified by the size of their local quadrant fibre. -/
noncomputable def Tiling.localTilesOfSize (p : ℝ × ℝ) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ((T.tile i).quadrantFiber p).card = k)

/-- Singleton fibres correspond bijectively to indexed corners at the point. -/
theorem Tiling.card_cornerFiber_eq_card_localTilesOfSize_one (p : ℝ × ℝ) :
    (T.cornerFiber p).card = (T.localTilesOfSize p 1).card := by
  classical
  apply Finset.card_bij (fun j _ => j.1)
  · intro j hj
    have he := (T.mem_cornerFiber_iff p j).mp hj
    change j.1 ∈ Finset.univ.filter (fun i => ((T.tile i).quadrantFiber p).card = 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he, Finset.card_singleton]⟩
  · intro j hj k hk he
    change j.1 = k.1 at he
    have hj' := (T.mem_cornerFiber_iff p j).mp hj
    have hk' := (T.mem_cornerFiber_iff p k).mp hk
    rw [← he] at hk'
    have hq : j.2 ∈ ({k.2} : Finset Quadrant) := by
      rw [← hk', hj']
      exact Finset.mem_singleton_self _
    exact Prod.ext he (Finset.mem_singleton.mp hq)
  · intro i hi
    change i ∈ Finset.univ.filter (fun j => ((T.tile j).quadrantFiber p).card = 1) at hi
    have hc : ((T.tile i).quadrantFiber p).card = 1 := (Finset.mem_filter.mp hi).2
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
    exact ⟨(i, q), (T.mem_cornerFiber_iff p (i, q)).mpr hq, rfl⟩

/-- The weighted local counting identity. -/
theorem Tiling.local_quadrant_count (p : ℝ × ℝ) :
    (admissibleQuadrants W H p).card = (T.cornerFiber p).card +
      2 * (T.localTilesOfSize p 2).card + 4 * (T.localTilesOfSize p 4).card := by
  classical
  let f : Fin n → ℕ := fun i => ((T.tile i).quadrantFiber p).card
  have hc (k : ℕ) : (∑ i : Fin n, if f i = k then k else 0) =
      k * (T.localTilesOfSize p k).card := by
    calc
      _ = ∑ _i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => f i = k), k :=
        (Finset.sum_filter (fun i : Fin n => f i = k) (fun _ => k)).symm
      _ = _ := by
        change (∑ _i ∈ T.localTilesOfSize p k, k) = k * (T.localTilesOfSize p k).card
        simp [Nat.mul_comm]
  calc
    _ = ∑ i : Fin n, f i := (T.sum_quadrantFiber_card p).symm
    _ = ∑ i : Fin n, ((if f i = 1 then 1 else 0) +
        (if f i = 2 then 2 else 0) + (if f i = 4 then 4 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : f i = 0 ∨ f i = 1 ∨ f i = 2 ∨ f i = 4 :=
        (T.tile i).quadrantFiber_card_cases p
      rcases hi with hi | hi | hi | hi <;> simp [hi]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc 1, hc 2, hc 4,
        one_mul, ← T.card_cornerFiber_eq_card_localTilesOfSize_one p]

/-- A junction point is precisely a point with positive corner multiplicity. -/
theorem Tiling.mem_cornerPoints_iff_pos (p : ℝ × ℝ) :
    p ∈ T.cornerPoints ↔ 0 < (T.cornerFiber p).card := by
  classical
  rw [Finset.card_pos]
  unfold Tiling.cornerPoints Tiling.cornerFiber
  constructor
  · intro hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  · rintro ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

/-- Every junction is in the tiled rectangle. -/
theorem Tiling.cornerPoints_mem_rectangle {p : ℝ × ℝ} (hp : p ∈ T.cornerPoints) :
    p ∈ rectangle W H := by
  unfold Tiling.cornerPoints at hp
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
  rw [← hj]
  exact T.cornerPoint_mem_rectangle j

/-- A point with one admissible quadrant is necessarily a junction. -/
theorem Tiling.mem_cornerPoints_of_admissible_card_one (p : ℝ × ℝ)
    (h : (admissibleQuadrants W H p).card = 1) : p ∈ T.cornerPoints := by
  have hc := T.local_quadrant_count p
  rw [h] at hc
  apply (T.mem_cornerPoints_iff_pos p).mpr
  omega

/-- Exhaustive numerical junction classification. The first entry in each case
is the number of admissible quadrants, the others count singleton, double,
and quadruple fibres respectively. -/
theorem Tiling.junction_counts {p : ℝ × ℝ} (hp : p ∈ T.cornerPoints) :
    ((admissibleQuadrants W H p).card = 1 ∧ (T.cornerFiber p).card = 1 ∧
      (T.localTilesOfSize p 2).card = 0 ∧ (T.localTilesOfSize p 4).card = 0) ∨
    ((admissibleQuadrants W H p).card = 2 ∧ (T.cornerFiber p).card = 2 ∧
      (T.localTilesOfSize p 2).card = 0 ∧ (T.localTilesOfSize p 4).card = 0) ∨
    ((admissibleQuadrants W H p).card = 4 ∧ (T.cornerFiber p).card = 2 ∧
      (T.localTilesOfSize p 2).card = 1 ∧ (T.localTilesOfSize p 4).card = 0) ∨
    ((admissibleQuadrants W H p).card = 4 ∧ (T.cornerFiber p).card = 4 ∧
      (T.localTilesOfSize p 2).card = 0 ∧ (T.localTilesOfSize p 4).card = 0) := by
  classical
  have hc := T.local_quadrant_count p
  have hpos := (T.mem_cornerPoints_iff_pos p).mp hp
  have hq : (admissibleQuadrants W H p).card = 1 ∨
      (admissibleQuadrants W H p).card = 2 ∨ (admissibleQuadrants W H p).card = 4 := by
    rw [admissibleQuadrants_card T.width_pos T.height_pos (T.cornerPoints_mem_rectangle hp)]
    split_ifs <;> decide
  omega

#print axioms admissibleQuadrants
#print axioms mem_admissibleQuadrants
#print axioms admissibleQuadrants_card
#print axioms Square.quadrantFiber_card_cases
#print axioms Tiling.quadrantFibers_disjoint
#print axioms Tiling.biUnion_quadrantFibers
#print axioms Tiling.sum_quadrantFiber_card
#print axioms Tiling.localTilesOfSize
#print axioms Tiling.card_cornerFiber_eq_card_localTilesOfSize_one
#print axioms Tiling.local_quadrant_count
#print axioms Tiling.mem_cornerPoints_iff_pos
#print axioms Tiling.cornerPoints_mem_rectangle
#print axioms Tiling.mem_cornerPoints_of_admissible_card_one
#print axioms Tiling.junction_counts

end Theorie.Pavages
