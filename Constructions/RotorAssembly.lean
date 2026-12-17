import Constructions.RotorStencil
import Pavages.Scaling
import Pavages.Transpose
import Pavages.Trivial

/-! # Subdivision of the rotor-stator stencil by a tiled wide rectangle. -/
namespace Theorie.Pavages
open scoped BigOperators

abbrev RotorCellIndex := Fin 15 ⊕ Fin 6

def rotorIndex : RotorCellIndex → Fin 21
  | .inl i => rotorFixedIndex i
  | .inr i => rotorLongIndex i

theorem rotorIndex_injective : Function.Injective rotorIndex := by
  intro a b h
  have hv := congrArg Fin.val h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change i.val = j.val at hv
      exact congrArg Sum.inl (Fin.ext hv)
    | inr j =>
      change i.val = 15+j.val at hv
      have hi := i.isLt
      omega
  | inr i =>
    cases b with
    | inl j =>
      change 15+i.val = j.val at hv
      have hj := j.isLt
      omega
    | inr j =>
      change 15+i.val = 15+j.val at hv
      exact congrArg Sum.inr (Fin.ext (by omega))

theorem rotorIndex_surjective : Function.Surjective rotorIndex := by
  intro k
  have hk := k.isLt
  by_cases h : k.val < 15
  · exact ⟨Sum.inl ⟨k.val,h⟩,Fin.ext rfl⟩
  · refine ⟨Sum.inr ⟨k.val-15,by omega⟩,Fin.ext ?_⟩
    change 15+(k.val-15)=k.val
    omega

/-- The same certified partition with the two kinds of cells distinguished by a sum type. -/
noncomputable def rotorSplitPartition (t : ℝ) (ht : 180 < t) :
    RectanglePartition (rotorSide t) (rotorSide t) RotorCellIndex where
  width_pos := rotorSide_pos ht
  height_pos := rotorSide_pos ht
  cell := fun i => rotorCell t ht (rotorIndex i)
  interiors_disjoint := by
    intro i j hij
    exact (rotorPartition t ht).interiors_disjoint (rotorIndex i) (rotorIndex j)
      (fun he => hij (rotorIndex_injective he))
  cover := by
    intro z
    constructor
    · intro hz
      obtain ⟨k,hk⟩ := ((rotorPartition t ht).cover z).mp hz
      obtain ⟨i,hi⟩ := rotorIndex_surjective k
      refine ⟨i,?_⟩
      rw [hi]
      exact hk
    · rintro ⟨i,hi⟩
      exact ((rotorPartition t ht).cover z).mpr ⟨rotorIndex i,hi⟩

def rotorLocalOrder (N : ℕ) : RotorCellIndex → ℕ
  | .inl _ => 1
  | .inr _ => N

theorem rotorLocalOrder_sum (N : ℕ) : (∑ i : RotorCellIndex, rotorLocalOrder N i) = 15+6*N := by
  rw [Fintype.sum_sum_type]
  simp [rotorLocalOrder,Finset.sum_const]

/-- Transport dimensions without changing the indexed side lengths. -/
theorem Tiling.exists_of_dimensions_eq {W H W' H' : ℝ} {n : ℕ} (T : Tiling W H n)
    (hw : W=W') (hh : H=H') :
    ∃ U : Tiling W' H' n, ∀ i, (U.tile i).side=(T.tile i).side := by
  subst W'
  subst H'
  exact ⟨T,fun _ => rfl⟩

noncomputable def rotorModelSide {P Q : ℝ} {N : ℕ} (T : Tiling P Q N) :
    (i : RotorCellIndex) → Fin (rotorLocalOrder N i) → ℝ
  | .inl i => fun _ => rotorFixedSide (P/Q) i
  | .inr i => fun j => (T.tile j).side*(rotorMultiplier (P/Q) i/Q)

/-- Each cell admits exactly the indicated local family of square sizes. -/
theorem rotorLocal_exists {P Q : ℝ} {N : ℕ} (T : Tiling P Q N) (ht : 180 < P/Q)
    (i : RotorCellIndex) :
    ∃ U : Tiling ((rotorSplitPartition (P/Q) ht).cell i).width
      ((rotorSplitPartition (P/Q) ht).cell i).height (rotorLocalOrder N i),
      ∀ j, (U.tile j).side = rotorModelSide T i j := by
  cases i with
  | inl i =>
    obtain ⟨hw,hh⟩ := rotorFixed_dimensions (P/Q) ht i
    let s := rotorFixedSide (P/Q) i
    have hs : 0 < s := by
      change 0 < rotorFixedSide (P/Q) i
      rw [← hw]
      exact (rotorCell (P/Q) ht (rotorFixedIndex i)).width_pos
    obtain ⟨U,hU⟩ := (Tiling.single s hs).exists_of_dimensions_eq hw.symm hh.symm
    exact ⟨U,hU⟩
  | inr i =>
    let c := rotorMultiplier (P/Q) i/Q
    have hc : 0 < c := by
      apply div_pos _ T.height_pos
      have h := rotorLong_dimensions (P/Q) ht i
      rcases h with ⟨_,h⟩ | ⟨h,_⟩
      · rw [← h]
        exact (rotorCell (P/Q) ht (rotorLongIndex i)).height_pos
      · rw [← h]
        exact (rotorCell (P/Q) ht (rotorLongIndex i)).width_pos
    have hp : P*c = (P/Q)*rotorMultiplier (P/Q) i := by
      dsimp [c]
      simp only [div_eq_mul_inv]
      ring
    have hq : Q*c = rotorMultiplier (P/Q) i := by
      dsimp [c]
      rw [mul_comm Q,div_mul_cancel₀ _ T.height_pos.ne']
    rcases rotorLong_dimensions (P/Q) ht i with ⟨hw,hh⟩ | ⟨hw,hh⟩
    · obtain ⟨U,hU⟩ := (T.scale c hc).exists_of_dimensions_eq (hp.trans hw.symm) (hq.trans hh.symm)
      exact ⟨U,hU⟩
    · obtain ⟨U,hU⟩ := (T.scale c hc).transpose.exists_of_dimensions_eq (hq.trans hw.symm) (hp.trans hh.symm)
      exact ⟨U,hU⟩

/-- Assemble the 21 locally tiled cells, preserving the model side lengths. -/
theorem exists_rotor_assembly {P Q : ℝ} {N : ℕ} (T : Tiling P Q N) (ht : 180 < P/Q) :
    ∃ U : Tiling (rotorSide (P/Q)) (rotorSide (P/Q)) (∑ i : RotorCellIndex, rotorLocalOrder N i),
      ∀ k, (U.tile k).side = rotorModelSide T ((assemblyEquiv (rotorLocalOrder N)) k).1
        ((assemblyEquiv (rotorLocalOrder N)) k).2 := by
  classical
  choose S hS using fun i : RotorCellIndex => rotorLocal_exists T ht i
  let e := assemblyEquiv (rotorLocalOrder N)
  refine ⟨(rotorSplitPartition (P/Q) ht).assemble (rotorLocalOrder N) S e,?_⟩
  intro k
  rw [RectanglePartition.assemble_side]
  exact hS (e k).1 (e k).2

#print axioms RotorCellIndex
#print axioms rotorIndex
#print axioms rotorIndex_injective
#print axioms rotorIndex_surjective
#print axioms rotorSplitPartition
#print axioms rotorLocalOrder
#print axioms rotorLocalOrder_sum
#print axioms Tiling.exists_of_dimensions_eq
#print axioms rotorModelSide
#print axioms rotorLocal_exists
#print axioms exists_rotor_assembly
end Theorie.Pavages
