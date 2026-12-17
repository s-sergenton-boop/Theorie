import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Constructions.TilingSubstitution

/-! # Finite avoidance and simultaneous choices of disjoint size sets -/
namespace Theorie.Pavages
open scoped BigOperators

/-- A finite family can be chosen with pairwise disjoint finite value sets,
provided that at each index any finite forbidden set can be avoided. -/
theorem exists_disjoint_family_on_finset {ι α β : Type*} (s : Finset ι)
    (sizes : ι → α → Finset β)
    (h : ∀ i F, ∃ a, Disjoint (sizes i a) F) [Nonempty α]
    (F : Finset β) :
    ∃ a : ι → α, (∀ i ∈ s, Disjoint (sizes i (a i)) F) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (sizes i (a i)) (sizes j (a j))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice inferInstance, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha, hd⟩ := ih
    obtain ⟨b,hb⟩ := h i (F ∪ s.biUnion (fun j => sizes j (a j)))
    let c : ι → α := fun j => if j = i then b else a j
    have hbF : Disjoint (sizes i b) F := by
      apply Finset.disjoint_left.mpr
      intro z hz hzF
      exact Finset.disjoint_left.mp hb hz (Finset.mem_union.mpr (Or.inl hzF))
    have hbS (j : ι) (hj : j ∈ s) : Disjoint (sizes i b) (sizes j (a j)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hzS
      exact Finset.disjoint_left.mp hb hz (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j,hj,hzS⟩)))
    refine ⟨c, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [c] using hbF
      · have hji : j ≠ i := fun e => hi (e ▸ hj)
        simpa [c,hji] using ha j hj
    · intro j hj k hk hjk
      rcases Finset.mem_insert.mp hj with hjEq | hjS
      · subst j
        rcases Finset.mem_insert.mp hk with hkEq | hkS
        · exact False.elim (hjk hkEq.symm)
        · simpa [c,hjk.symm] using hbS k hkS
      · have hji : j ≠ i := fun e => hi (e ▸ hjS)
        rcases Finset.mem_insert.mp hk with hkEq | hkS
        · subst k
          simpa [c,hji] using (hbS j hjS).symm
        · have hki : k ≠ i := fun e => hi (e ▸ hkS)
          simpa [c,hji,hki] using hd j hjS k hkS hjk

/-- Finite choice on the entire index type. -/
theorem exists_disjoint_family {ι α β : Type*} [Fintype ι] [Nonempty α]
    (sizes : ι → α → Finset β) (h : ∀ i F, ∃ a, Disjoint (sizes i a) F)
    (F : Finset β) : ∃ a : ι → α, (∀ i, Disjoint (sizes i (a i)) F) ∧
      (∀ i j, i ≠ j → Disjoint (sizes i (a i)) (sizes j (a j))) := by
  obtain ⟨a,ha,hd⟩ := exists_disjoint_family_on_finset Finset.univ sizes h F
  exact ⟨a, fun i => ha i (Finset.mem_univ _), fun i j => hd i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

variable {W H : ℝ} {n : ℕ}

/-- The finite set of actual side lengths. -/
noncomputable def Tiling.sideLengths (T : Tiling W H n) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun i => (T.tile i).side)

theorem Tiling.mem_sideLengths (T : Tiling W H n) (x : ℝ) :
    x ∈ T.sideLengths ↔ ∃ i, (T.tile i).side = x := by
  classical
  simp [Tiling.sideLengths]

theorem Tiling.side_mem_sideLengths (T : Tiling W H n) (i : Fin n) :
    (T.tile i).side ∈ T.sideLengths := (T.mem_sideLengths _).mpr ⟨i,rfl⟩

theorem Tiling.pos_of_mem_sideLengths (T : Tiling W H n) {x : ℝ} (hx : x ∈ T.sideLengths) : 0 < x := by
  obtain ⟨i,hi⟩ := (T.mem_sideLengths x).mp hx
  rw [← hi]
  exact (T.tile i).side_pos

/-- Perfect tilings of order strictly greater than one, with their order retained. -/
structure NontrivialPerfectTiling (W H : ℝ) where
  order : ℕ
  tiling : Tiling W H order
  perfect : tiling.IsPerfect
  nontrivial : 1 < order

/-- Arbitrary finite avoidance; nonpositive forbidden lengths are harmless. -/
def PerfectAvoidance (W H : ℝ) : Prop :=
  ∀ F : Finset ℝ, ∃ T : NontrivialPerfectTiling W H, Disjoint T.tiling.sideLengths F

theorem PerfectAvoidance.nonempty (h : PerfectAvoidance W H) : Nonempty (NontrivialPerfectTiling W H) := by
  obtain ⟨T,_⟩ := h ∅
  exact ⟨T⟩

theorem PerfectAvoidance.exists_tiling (h : PerfectAvoidance W H) :
    ∃ n, 1 < n ∧ ∃ T : Tiling W H n, T.IsPerfect := by
  obtain ⟨T,_⟩ := h ∅
  exact ⟨T.order,T.nontrivial,T.tiling,T.perfect⟩

/-- A family of perfectly tiled unit cells can be selected with disjoint sizes. -/
theorem PerfectAvoidance.unit_family {ι : Type*} [Fintype ι]
    (h : PerfectAvoidance 1 1) (F : Finset ℝ) :
    ∃ a : ι → NontrivialPerfectTiling 1 1,
      (∀ i, Disjoint (a i).tiling.sideLengths F) ∧
      (∀ i j, i ≠ j → Disjoint (a i).tiling.sideLengths (a j).tiling.sideLengths) := by
  refine @exists_disjoint_family ι (NontrivialPerfectTiling 1 1) ℝ _ h.nonempty
    (fun _ a => a.tiling.sideLengths) ?_ F
  intro i G
  exact h G

/-- Any tiling with unit-sized mother pieces transfers the avoidance property. -/
theorem Tiling.perfectAvoidance_of_unit_cells (T : Tiling W H n)
    (hu : ∀ i, (T.tile i).side = 1) (h : PerfectAvoidance 1 1) : PerfectAvoidance W H := by
  intro F
  obtain ⟨a,ha,hd⟩ := h.unit_family (ι := Fin n) F
  let m : Fin n → ℕ := fun i => (a i).order
  let S : ∀ i, Tiling 1 1 (m i) := fun i => (a i).tiling
  let e := assemblyEquiv m
  let U := T.substitute m S e
  have hs (k : Fin (∑ i, m i)) : (U.tile k).side = ((S (e k).1).tile (e k).2).side := by
    change ((T.substitute m S e).tile k).side = _
    rw [T.substitute_side, hu, mul_one]
  have hp : U.IsPerfect := by
    apply (T.substitute_isPerfect_iff m S e).mpr
    refine ⟨fun i => (a i).perfect, ?_⟩
    intro i j hij u v he
    simp only [hu, mul_one] at he
    exact Finset.disjoint_left.mp (hd i j hij) ((a i).tiling.side_mem_sideLengths u)
      (((a j).tiling.mem_sideLengths _).mpr ⟨v,he.symm⟩)
  let i : Fin n := ⟨0,T.order_pos⟩
  have hsum : m i ≤ ∑ j, m j := Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
  have hn : 1 < ∑ j, m j := lt_of_lt_of_le (a i).nontrivial hsum
  refine ⟨⟨_,U,hp,hn⟩, ?_⟩
  apply Finset.disjoint_left.mpr
  intro x hx hxF
  obtain ⟨k,hk⟩ := (U.mem_sideLengths x).mp hx
  rw [hs] at hk
  exact Finset.disjoint_left.mp (ha (e k).1)
    (((a (e k).1).tiling.mem_sideLengths x).mpr ⟨(e k).2,hk⟩) hxF

#print axioms exists_disjoint_family_on_finset
#print axioms exists_disjoint_family
#print axioms Tiling.sideLengths
#print axioms Tiling.mem_sideLengths
#print axioms Tiling.side_mem_sideLengths
#print axioms Tiling.pos_of_mem_sideLengths
#print axioms NontrivialPerfectTiling
#print axioms PerfectAvoidance
#print axioms PerfectAvoidance.nonempty
#print axioms PerfectAvoidance.exists_tiling
#print axioms PerfectAvoidance.unit_family
#print axioms Tiling.perfectAvoidance_of_unit_cells

end Theorie.Pavages
