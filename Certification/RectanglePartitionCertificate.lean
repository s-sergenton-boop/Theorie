import Constructions.RectangleAssembly
import Certification.HalfOpenCertificate

/-! # Half-open certificates for rectangular partitions
These certificates will also serve the finite rotor-stator layouts. -/
open Set
namespace Theorie.Pavages

def RectangleCell.halfOpen (R : RectangleCell) : Set (ℝ × ℝ) :=
  {p | R.x ≤ p.1 ∧ p.1 < R.x + R.width ∧ R.y ≤ p.2 ∧ p.2 < R.y + R.height}

@[simp] theorem Square.toCell_halfOpen (s : Square) : s.toCell.halfOpen = s.halfOpen := rfl

theorem RectangleCell.interior_subset_halfOpen (R : RectangleCell) : R.interior ⊆ R.halfOpen := by
  intro p h
  exact ⟨h.1.le,h.2.1,h.2.2.1.le,h.2.2.2⟩

theorem RectangleCell.halfOpen_subset_carrier (R : RectangleCell) : R.halfOpen ⊆ R.carrier := by
  intro p h
  exact ⟨h.1,h.2.1.le,h.2.2.1,h.2.2.2.le⟩

theorem RectangleCell.carrier_eq_prod (R : RectangleCell) :
    R.carrier = Set.Icc R.x (R.x+R.width) ×ˢ Set.Icc R.y (R.y+R.height) := by
  ext p
  change (R.x ≤ p.1 ∧ p.1 ≤ R.x+R.width ∧ R.y ≤ p.2 ∧ p.2 ≤ R.y+R.height) ↔
    ((R.x ≤ p.1 ∧ p.1 ≤ R.x+R.width) ∧ (R.y ≤ p.2 ∧ p.2 ≤ R.y+R.height))
  tauto

theorem RectangleCell.interior_eq_prod (R : RectangleCell) :
    R.interior = Set.Ioo R.x (R.x+R.width) ×ˢ Set.Ioo R.y (R.y+R.height) := by
  ext p
  change (R.x < p.1 ∧ p.1 < R.x+R.width ∧ R.y < p.2 ∧ p.2 < R.y+R.height) ↔
    ((R.x < p.1 ∧ p.1 < R.x+R.width) ∧ (R.y < p.2 ∧ p.2 < R.y+R.height))
  tauto

theorem RectangleCell.carrier_isClosed (R : RectangleCell) : IsClosed R.carrier := by
  rw [R.carrier_eq_prod]
  exact isClosed_Icc.prod isClosed_Icc

theorem RectangleCell.closure_interior (R : RectangleCell) : closure R.interior = R.carrier := by
  have hx : R.x < R.x+R.width := by linarith [R.width_pos]
  have hy : R.y < R.y+R.height := by linarith [R.height_pos]
  rw [R.interior_eq_prod, closure_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne, R.carrier_eq_prod]

theorem RectangleCell.closure_halfOpen (R : RectangleCell) : closure R.halfOpen = R.carrier := by
  apply le_antisymm
  · exact closure_minimal R.halfOpen_subset_carrier R.carrier_isClosed
  · rw [← R.closure_interior]
    exact closure_mono R.interior_subset_halfOpen

/-- A finite half-open rectangular partition suffices for the closed partition. -/
noncomputable def RectanglePartition.ofHalfOpen {W H : ℝ} {ι : Type*} [Fintype ι]
    (a : ι → RectangleCell) (hW : 0 < W) (hH : 0 < H)
    (hin : ∀ p i, p ∈ (a i).halfOpen → p ∈ Set.Ico (0 : ℝ) W ×ˢ Set.Ico (0 : ℝ) H)
    (hout : ∀ p, p ∈ Set.Ico (0 : ℝ) W ×ˢ Set.Ico (0 : ℝ) H → ∃ i, p ∈ (a i).halfOpen)
    (hu : ∀ p i j, p ∈ (a i).halfOpen → p ∈ (a j).halfOpen → i = j) : RectanglePartition W H ι := by
  have hsub (i : ι) : (a i).carrier ⊆ rectangle W H := by
    rw [← (a i).closure_halfOpen]
    apply closure_minimal _ (rectangle_isClosed W H)
    intro p hp
    have h := hin p i hp
    exact ⟨h.1.1,h.1.2.le,h.2.1,h.2.2.le⟩
  let C : Set (ℝ × ℝ) := ⋃ i, (a i).carrier
  have hC : IsClosed C := isClosed_iUnion_of_finite (fun i => (a i).carrier_isClosed)
  have hopen : Set.Ioo (0 : ℝ) W ×ˢ Set.Ioo (0 : ℝ) H ⊆ C := by
    intro p hp
    obtain ⟨i,hi⟩ := hout p ⟨⟨hp.1.1.le,hp.1.2⟩,⟨hp.2.1.le,hp.2.2⟩⟩
    exact Set.mem_iUnion.mpr ⟨i,(a i).halfOpen_subset_carrier hi⟩
  have hcover : rectangle W H ⊆ C := by
    rw [← closure_open_rectangle hW hH]
    exact closure_minimal hopen hC
  refine ⟨hW,hH,a,?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact hij (hu p i j ((a i).interior_subset_halfOpen hi) ((a j).interior_subset_halfOpen hj))
  · intro p
    constructor
    · intro hp
      exact Set.mem_iUnion.mp (hcover hp)
    · rintro ⟨i,hi⟩
      exact hsub i hi

/-- A square family with the rectangle certificate has a square tiling,
without any assumption of distinct side lengths. -/
def RectanglePartition.toTiling {W H : ℝ} {ι : Type*} {n : ℕ}
    (R : RectanglePartition W H ι) (h : ∀ i, (R.cell i).width = (R.cell i).height)
    (e : Fin n ≃ ι) : Tiling W H n where
  width_pos := R.width_pos
  height_pos := R.height_pos
  tile := fun k => ⟨(R.cell (e k)).x,(R.cell (e k)).y,(R.cell (e k)).width,(R.cell (e k)).width_pos⟩
  interiors_disjoint := by
    intro i j hij
    have hd := R.interiors_disjoint (e i) (e j) (fun he => hij (e.injective he))
    apply Set.disjoint_left.mpr
    intro p hi hj
    apply Set.disjoint_left.mp hd
    · change (R.cell (e i)).x < p.1 ∧ p.1 < (R.cell (e i)).x+(R.cell (e i)).width ∧
          (R.cell (e i)).y < p.2 ∧ p.2 < (R.cell (e i)).y+(R.cell (e i)).height
      rw [← h (e i)]
      exact hi
    · change (R.cell (e j)).x < p.1 ∧ p.1 < (R.cell (e j)).x+(R.cell (e j)).width ∧
          (R.cell (e j)).y < p.2 ∧ p.2 < (R.cell (e j)).y+(R.cell (e j)).height
      rw [← h (e j)]
      exact hj
  cover := by
    intro p
    rw [R.cover]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨e.symm i,?_⟩
      change (R.cell (e (e.symm i))).x ≤ p.1 ∧ p.1 ≤ (R.cell (e (e.symm i))).x+(R.cell (e (e.symm i))).width ∧
        (R.cell (e (e.symm i))).y ≤ p.2 ∧ p.2 ≤ (R.cell (e (e.symm i))).y+(R.cell (e (e.symm i))).width
      rw [e.apply_symm_apply]
      change (R.cell i).x ≤ p.1 ∧ p.1 ≤ (R.cell i).x+(R.cell i).width ∧ (R.cell i).y ≤ p.2 ∧ p.2 ≤ (R.cell i).y+(R.cell i).height at hi
      rw [← h i] at hi
      exact hi
    · rintro ⟨k,hk⟩
      refine ⟨e k,?_⟩
      change (R.cell (e k)).x ≤ p.1 ∧ p.1 ≤ (R.cell (e k)).x+(R.cell (e k)).width ∧
        (R.cell (e k)).y ≤ p.2 ∧ p.2 ≤ (R.cell (e k)).y+(R.cell (e k)).height
      rw [← h (e k)]
      exact hk

#print axioms RectangleCell.halfOpen
#print axioms Square.toCell_halfOpen
#print axioms RectangleCell.interior_subset_halfOpen
#print axioms RectangleCell.halfOpen_subset_carrier
#print axioms RectangleCell.carrier_eq_prod
#print axioms RectangleCell.interior_eq_prod
#print axioms RectangleCell.carrier_isClosed
#print axioms RectangleCell.closure_interior
#print axioms RectangleCell.closure_halfOpen
#print axioms RectanglePartition.ofHalfOpen
#print axioms RectanglePartition.toTiling

end Theorie.Pavages
