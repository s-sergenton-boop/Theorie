import Constructions.FiniteAvoidance

/-! # Finite avoidance is equivalent to an infinite sequence of disjoint size sets -/
namespace Theorie.Pavages
open scoped BigOperators

/-- Recursive selection using the union of all previously selected finite sets. -/
theorem exists_disjoint_sequence {α β : Type*} (sizes : α → Finset β)
    (h : ∀ F, ∃ a, Disjoint (sizes a) F) (F : Finset β) :
    ∃ a : ℕ → α, (∀ i, Disjoint (sizes (a i)) F) ∧
      (∀ i j, i ≠ j → Disjoint (sizes (a i)) (sizes (a j))) := by
  classical
  let select : Finset β → α := fun G => Classical.choose (h G)
  have hs (G : Finset β) : Disjoint (sizes (select G)) G := Classical.choose_spec (h G)
  let blocked : ℕ → Finset β := Nat.rec F (fun _ G => G ∪ sizes (select G))
  let a : ℕ → α := fun i => select (blocked i)
  have hrec (i : ℕ) : blocked (i+1) = blocked i ∪ sizes (a i) := rfl
  have hmono : Monotone blocked := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hrec]
    exact Finset.subset_union_left
  have hlt (i j : ℕ) (hij : i < j) : Disjoint (sizes (a i)) (sizes (a j)) := by
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    have hnext : z ∈ blocked (i+1) := by
      rw [hrec]
      exact Finset.mem_union.mpr (Or.inr hzi)
    exact Finset.disjoint_left.mp (hs (blocked j)) hzj (hmono (show i+1 ≤ j by omega) hnext)
  refine ⟨a,?_,?_⟩
  · intro i
    apply Finset.disjoint_left.mpr
    intro z hz hzF
    exact Finset.disjoint_left.mp (hs (blocked i)) hz (hmono (Nat.zero_le i) hzF)
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact hlt i j h'
    · exact (hlt j i h').symm

/-- A finite forbidden set can intersect only finitely many pairwise disjoint members. -/
theorem exists_avoiding_of_disjoint_sequence {α β : Type*} (sizes : α → Finset β)
    (a : ℕ → α) (h : ∀ i j, i ≠ j → Disjoint (sizes (a i)) (sizes (a j))) (F : Finset β) :
    ∃ i, Disjoint (sizes (a i)) F := by
  classical
  let index : β → ℕ := fun z => if hz : ∃ i, z ∈ sizes (a i) then Classical.choose hz else 0
  let N := (∑ z ∈ F, index z) + 1
  refine ⟨N,?_⟩
  apply Finset.disjoint_left.mpr
  intro z hz hzF
  have hex : ∃ i, z ∈ sizes (a i) := ⟨N,hz⟩
  have hi : z ∈ sizes (a (index z)) := by
    dsimp [index]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hbound : index z ≤ ∑ w ∈ F, index w :=
    Finset.single_le_sum (fun w _ => Nat.zero_le (index w)) hzF
  have hne : N ≠ index z := by dsimp [N]; omega
  exact Finset.disjoint_left.mp (h N (index z) hne) hz hi

theorem perfectAvoidance_iff_disjoint_sequence {W H : ℝ} : PerfectAvoidance W H ↔
    ∃ a : ℕ → NontrivialPerfectTiling W H, ∀ i j, i ≠ j →
      Disjoint (a i).tiling.sideLengths (a j).tiling.sideLengths := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := exists_disjoint_sequence (fun T : NontrivialPerfectTiling W H => T.tiling.sideLengths) h ∅
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩ F
    obtain ⟨i,hi⟩ := exists_avoiding_of_disjoint_sequence (fun T : NontrivialPerfectTiling W H => T.tiling.sideLengths) a ha F
    exact ⟨a i,hi⟩

#print axioms exists_disjoint_sequence
#print axioms exists_avoiding_of_disjoint_sequence
#print axioms perfectAvoidance_iff_disjoint_sequence

end Theorie.Pavages
