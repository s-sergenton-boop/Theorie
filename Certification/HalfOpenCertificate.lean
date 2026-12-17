import Certification.Certificate

/-! # From a half-open covering to a closed square tiling
This criterion is independent of networks, energy and area identities. -/
open Set
namespace Theorie.Pavages

/-- A square with the lower and left sides included, upper and right excluded. -/
def Square.halfOpen (s : Square) : Set (ℝ × ℝ) :=
  {p | s.x ≤ p.1 ∧ p.1 < s.x + s.side ∧ s.y ≤ p.2 ∧ p.2 < s.y + s.side}

theorem Square.interior_subset_halfOpen (s : Square) : s.interior ⊆ s.halfOpen := by
  intro p hp
  exact ⟨hp.1.le, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩

theorem Square.halfOpen_subset_carrier (s : Square) : s.halfOpen ⊆ s.carrier := by
  intro p hp
  exact ⟨hp.1, hp.2.1.le, hp.2.2.1, hp.2.2.2.le⟩

/-- Positivity of the side makes the open interior dense in the closed carrier. -/
theorem Square.closure_interior_eq_carrier (s : Square) : closure s.interior = s.carrier := by
  have hx : s.x < s.x + s.side := by linarith [s.side_pos]
  have hy : s.y < s.y + s.side := by linarith [s.side_pos]
  have hi : s.interior = Set.Ioo s.x (s.x + s.side) ×ˢ Set.Ioo s.y (s.y + s.side) := by
    ext p
    change (s.x < p.1 ∧ p.1 < s.x + s.side ∧ s.y < p.2 ∧ p.2 < s.y + s.side) ↔
      ((s.x < p.1 ∧ p.1 < s.x + s.side) ∧ (s.y < p.2 ∧ p.2 < s.y + s.side))
    tauto
  have hc : s.carrier = Set.Icc s.x (s.x + s.side) ×ˢ Set.Icc s.y (s.y + s.side) := by
    ext p
    change (s.x ≤ p.1 ∧ p.1 ≤ s.x + s.side ∧ s.y ≤ p.2 ∧ p.2 ≤ s.y + s.side) ↔
      ((s.x ≤ p.1 ∧ p.1 ≤ s.x + s.side) ∧ (s.y ≤ p.2 ∧ p.2 ≤ s.y + s.side))
    tauto
  rw [hi, closure_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne, hc]

/-- The closed carrier is also the closure of the half-open square. -/
theorem Square.closure_halfOpen_eq_carrier (s : Square) : closure s.halfOpen = s.carrier := by
  apply le_antisymm
  · exact closure_minimal s.halfOpen_subset_carrier s.carrier_isClosed
  · rw [← s.closure_interior_eq_carrier]
    exact closure_mono s.interior_subset_halfOpen

/-- A closed axis-aligned rectangle is closed in the topology of the plane. -/
theorem rectangle_isClosed (W H : ℝ) : IsClosed (rectangle W H) := by
  have hr : rectangle W H = Set.Icc (0 : ℝ) W ×ˢ Set.Icc (0 : ℝ) H := by
    ext p
    change (0 ≤ p.1 ∧ p.1 ≤ W ∧ 0 ≤ p.2 ∧ p.2 ≤ H) ↔
      ((0 ≤ p.1 ∧ p.1 ≤ W) ∧ (0 ≤ p.2 ∧ p.2 ≤ H))
    tauto
  rw [hr]
  exact isClosed_Icc.prod isClosed_Icc

/-- An exact indexed half-open partition produces a genuine closed tiling. -/
noncomputable def Tiling.ofHalfOpen {W H : ℝ} {n : ℕ} (a : Fin n → Square)
    (hW : 0 < W) (hH : 0 < H)
    (hin : ∀ p : ℝ × ℝ, ∀ i, p ∈ (a i).halfOpen →
      p ∈ Set.Ico (0 : ℝ) W ×ˢ Set.Ico (0 : ℝ) H)
    (hout : ∀ p : ℝ × ℝ, p ∈ Set.Ico (0 : ℝ) W ×ˢ Set.Ico (0 : ℝ) H →
      ∃ i, p ∈ (a i).halfOpen)
    (hu : ∀ (p : ℝ × ℝ) (i j : Fin n), p ∈ (a i).halfOpen → p ∈ (a j).halfOpen → i = j) :
    Tiling W H n := by
  have hsub (i : Fin n) : (a i).carrier ⊆ rectangle W H := by
    rw [← (a i).closure_halfOpen_eq_carrier]
    apply closure_minimal _ (rectangle_isClosed W H)
    intro p hp
    have hh := hin p i hp
    exact ⟨hh.1.1, hh.1.2.le, hh.2.1, hh.2.2.le⟩
  let C : Set (ℝ × ℝ) := ⋃ i, (a i).carrier
  have hC : IsClosed C := isClosed_iUnion_of_finite (fun i => (a i).carrier_isClosed)
  have hopen : Set.Ioo (0 : ℝ) W ×ˢ Set.Ioo (0 : ℝ) H ⊆ C := by
    intro p hp
    have hh : p ∈ Set.Ico (0 : ℝ) W ×ˢ Set.Ico (0 : ℝ) H :=
      ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
    obtain ⟨i, hi⟩ := hout p hh
    exact Set.mem_iUnion.mpr ⟨i, (a i).halfOpen_subset_carrier hi⟩
  have hcover : rectangle W H ⊆ C := by
    rw [← closure_open_rectangle hW hH]
    exact closure_minimal hopen hC
  refine ⟨hW, hH, a, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact hij (hu p i j ((a i).interior_subset_halfOpen hi) ((a j).interior_subset_halfOpen hj))
  · intro p
    constructor
    · intro hp
      exact Set.mem_iUnion.mp (hcover hp)
    · rintro ⟨i, hi⟩
      exact hsub i hi

#print axioms Square.halfOpen
#print axioms Square.interior_subset_halfOpen
#print axioms Square.halfOpen_subset_carrier
#print axioms Square.closure_interior_eq_carrier
#print axioms Square.closure_halfOpen_eq_carrier
#print axioms rectangle_isClosed
#print axioms Tiling.ofHalfOpen
end Theorie.Pavages
