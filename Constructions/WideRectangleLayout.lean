import Constructions.WideRectangleSizes
import Certification.CornerPartition

/-! # The wide rectangle: explicit finite square family and exact corner count. -/
open scoped BigOperators
namespace Theorie.Pavages

abbrev WidePiece (n : ℕ) := (Fin n × Fin 3) ⊕ Fin 4

noncomputable def wideRegularSquare (n : ℕ) (i : Fin n) (k : Fin 3) : Square :=
  if k = 0 then ⟨wideLeft n i,0,wideBottom n i,wideBottom_pos n i i.isLt.le⟩
  else if k = 1 then ⟨wideRight n i,wideBottom n i,wideTop n i,wideTop_pos n i⟩
  else ⟨wideLeft n (i+1),wideBottom n (i+1),wideConnector i,wideConnector_pos i⟩

noncomputable def wideEndSquare (n : ℕ) (k : Fin 4) : Square :=
  if k = 0 then ⟨wideLeft n n,0,wideBottom n n,wideBottom_end_pos n⟩
  else if k = 1 then ⟨wideLeft n (n+1),0,wideLastBottom n,wideLastBottom_pos n⟩
  else if k = 2 then ⟨wideRight n n,wideBottom n n,wideJoin n,wideJoin_pos n⟩
  else ⟨wideRight n n,wideLastBottom n,wideLastTop n,wideLastTop_pos n⟩

noncomputable def wideSquare (n : ℕ) (a : WidePiece n) : Square :=
  Sum.elim (fun i => wideRegularSquare n i.1 i.2) (wideEndSquare n) a

noncomputable def wideRegularCount (n i : ℕ) (p : ℝ × ℝ) : ℝ :=
  cornerBox (wideLeft n i) (wideLeft n (i+1)) 0 (wideBottom n i) p +
  cornerBox (wideRight n i) (wideRight n (i+1)) (wideBottom n i) (wideQ n) p +
  cornerBox (wideLeft n (i+1)) (wideRight n (i+1)) (wideBottom n (i+1)) (wideBottom n i) p

noncomputable def wideEndCount (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  cornerBox (wideLeft n n) (wideLeft n (n+1)) 0 (wideBottom n n) p +
  cornerBox (wideLeft n (n+1)) (wideP n) 0 (wideLastBottom n) p +
  cornerBox (wideRight n n) (wideLeft n (n+1)) (wideBottom n n) (wideLastBottom n) p +
  cornerBox (wideRight n n) (wideP n) (wideLastBottom n) (wideQ n) p

theorem wideRegular_count (n : ℕ) (i : Fin n) (p : ℝ × ℝ) :
    ∑ k : Fin 3, (wideRegularSquare n i k).toCell.cornerCount p = wideRegularCount n i p := by
  have hy : wideBottom n i + wideTop n i = wideQ n := by unfold wideTop; ring
  have hc : wideBottom n (i+1) + wideConnector i = wideBottom n i := by
    linarith [wideBottom_sub_succ n i]
  have hx : wideLeft n (i+1) + wideConnector i = wideRight n (i+1) := by
    rw [wideRight,widePrevious_succ]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change cornerBox (wideLeft n i) (wideLeft n i + wideBottom n i) 0 (0+wideBottom n i) p +
    (cornerBox (wideRight n i) (wideRight n i + wideTop n i) (wideBottom n i) (wideBottom n i+wideTop n i) p +
     cornerBox (wideLeft n (i+1)) (wideLeft n (i+1)+wideConnector i) (wideBottom n (i+1))
       (wideBottom n (i+1)+wideConnector i) p) = wideRegularCount n i p
  simp only [← wideLeft_succ,← wideRight_succ,hy,hc,hx,zero_add,wideRegularCount]
  ring

theorem wideEnd_count (n : ℕ) (p : ℝ × ℝ) :
    ∑ k : Fin 4, (wideEndSquare n k).toCell.cornerCount p = wideEndCount n p := by
  have hy : wideLastBottom n + wideLastTop n = wideQ n := by
    linarith [wideLastTop_height n]
  have hx : wideRight n n + wideLastTop n = wideP n := by
    linarith [wideRight_end n,wideLastTop_eq n,wideWidth_sum n]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change cornerBox (wideLeft n n) (wideLeft n n + wideBottom n n) 0 (0+wideBottom n n) p +
    (cornerBox (wideLeft n (n+1)) (wideLeft n (n+1)+wideLastBottom n) 0 (0+wideLastBottom n) p +
      (cornerBox (wideRight n n) (wideRight n n+wideJoin n) (wideBottom n n) (wideBottom n n+wideJoin n) p +
       cornerBox (wideRight n n) (wideRight n n+wideLastTop n) (wideLastBottom n) (wideLastBottom n+wideLastTop n) p)) = wideEndCount n p
  simp only [← wideLeft_succ,wideWidth_sum,wideRight_end,← wideLastBottom_eq,hy,hx,zero_add,wideEndCount]
  ring

theorem widePartial_count (n k : ℕ) (p : ℝ × ℝ) :
    ∑ i ∈ Finset.range k, wideRegularCount n i p =
      cornerBox 0 (wideLeft n k) 0 (wideQ n) p +
      cornerBox (wideLeft n k) (wideRight n k) (wideBottom n k) (wideQ n) p := by
  induction k with
  | zero => simp [wideLeft_zero,wideRight_zero,cornerBox]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    exact cornerBox_staircase_step p (wideLeft n k) (wideLeft n (k+1))
      (wideRight n k) (wideRight n (k+1)) (wideBottom n k) (wideBottom n (k+1)) (wideQ n)

theorem wideSquare_count (n : ℕ) (p : ℝ × ℝ) :
    ∑ a : WidePiece n, (wideSquare n a).toCell.cornerCount p = cornerBox 0 (wideP n) 0 (wideQ n) p := by
  rw [Fintype.sum_sum_type]
  change (∑ a : Fin n × Fin 3, (wideRegularSquare n a.1 a.2).toCell.cornerCount p) +
    (∑ k : Fin 4, (wideEndSquare n k).toCell.cornerCount p) = _
  rw [Fintype.sum_prod_type,wideEnd_count]
  simp only [wideRegular_count]
  rw [Fin.sum_univ_eq_sum_range (fun i => wideRegularCount n i p) n,widePartial_count]
  exact cornerBox_staircase_end p (wideLeft n n) (wideLeft n (n+1)) (wideRight n n)
    (wideP n) (wideBottom n n) (wideLastBottom n) (wideQ n)

noncomputable def widePartition (n : ℕ) : RectanglePartition (wideP n) (wideQ n) (WidePiece n) :=
  RectanglePartition.ofCornerCount (fun a => (wideSquare n a).toCell)
    (wideP_pos n) (wideQ_pos n) (wideSquare_count n)

noncomputable def widePieceEquiv (n : ℕ) : Fin (3*n+4) ≃ WidePiece n :=
  (Fintype.equivFinOfCardEq (by simp [WidePiece,Nat.mul_comm])).symm

/-- The order and dimensions are fixed by the construction, before checking perfection. -/
noncomputable def wideTiling (n : ℕ) : Tiling (wideP n) (wideQ n) (3*n+4) :=
  (widePartition n).toTiling (fun _ => rfl) (widePieceEquiv n)

theorem wideTiling_side (n : ℕ) (i : Fin (3*n+4)) :
    ((wideTiling n).tile i).side = (wideSquare n (widePieceEquiv n i)).side := rfl

#print axioms WidePiece
#print axioms wideRegularSquare
#print axioms wideEndSquare
#print axioms wideSquare
#print axioms wideRegularCount
#print axioms wideEndCount
#print axioms wideRegular_count
#print axioms wideEnd_count
#print axioms widePartial_count
#print axioms wideSquare_count
#print axioms widePartition
#print axioms widePieceEquiv
#print axioms wideTiling
#print axioms wideTiling_side
end Theorie.Pavages
