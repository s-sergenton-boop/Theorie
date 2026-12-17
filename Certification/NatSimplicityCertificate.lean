import Certification.CornerSimplicity

/-! # Exact natural-number simplicity certificates -/
namespace Theorie.Pavages

abbrev NatSquare.cornerFits (i j k : NatSquare) : Prop :=
  i.x ≤ k.x ∧ k.x+k.side ≤ j.x+j.side ∧ i.y ≤ k.y ∧ k.y+k.side ≤ j.y+j.side

abbrev NatSquare.cornerApart (i j k : NatSquare) : Prop :=
  k.x+k.side ≤ i.x ∨ j.x+j.side ≤ k.x ∨ k.y+k.side ≤ i.y ∨ j.y+j.side ≤ k.y

def NatCornerSimplicityTest {n : ℕ} (d : Fin n → NatSquare) : Prop :=
  CornerSimplicityTest (fun i j k => NatSquare.cornerFits (d i) (d j) (d k))
    (fun i j k => NatSquare.cornerApart (d i) (d j) (d k))

theorem NatSquare.cornerFits_toSquare_iff (i j k : NatSquare)
    (hi : 0 < i.side) (hj : 0 < j.side) (hk : 0 < k.side) :
    Square.cornerFits (i.toSquare hi) (j.toSquare hj) (k.toSquare hk) ↔
      NatSquare.cornerFits i j k := by
  change ((i.x : ℝ) ≤ k.x ∧ (k.x : ℝ)+k.side ≤ (j.x : ℝ)+j.side ∧
    (i.y : ℝ) ≤ k.y ∧ (k.y : ℝ)+k.side ≤ (j.y : ℝ)+j.side) ↔ _
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;>
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

theorem NatSquare.cornerApart_toSquare_iff (i j k : NatSquare)
    (hi : 0 < i.side) (hj : 0 < j.side) (hk : 0 < k.side) :
    Square.cornerApart (i.toSquare hi) (j.toSquare hj) (k.toSquare hk) ↔
      NatSquare.cornerApart i j k := by
  change ((k.x : ℝ)+k.side ≤ i.x ∨ (j.x : ℝ)+j.side ≤ k.x ∨
    (k.y : ℝ)+k.side ≤ i.y ∨ (j.y : ℝ)+j.side ≤ k.y) ↔ _
  constructor <;> intro h
  · rcases h with h | h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
  · rcases h with h | h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))

/-- The criterion is exact for every integer-coordinate tiling, simple or compound. -/
theorem Tiling.isSimple_iff_natCornerTest {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (d : Fin n → NatSquare) (hp : ∀ i, 0 < (d i).side)
    (hd : ∀ i, T.tile i = (d i).toSquare (hp i)) :
    T.IsSimple ↔ NatCornerSimplicityTest d := by
  have hf : ∀ i j k, Square.cornerFits (T.tile i) (T.tile j) (T.tile k) ↔
      NatSquare.cornerFits (d i) (d j) (d k) := by
    intro i j k
    rw [hd i,hd j,hd k]
    exact NatSquare.cornerFits_toSquare_iff (d i) (d j) (d k) (hp i) (hp j) (hp k)
  have ha : ∀ i j k, Square.cornerApart (T.tile i) (T.tile j) (T.tile k) ↔
      NatSquare.cornerApart (d i) (d j) (d k) := by
    intro i j k
    rw [hd i,hd j,hd k]
    exact NatSquare.cornerApart_toSquare_iff (d i) (d j) (d k) (hp i) (hp j) (hp k)
  simpa only [CornerSimplicityTest, NatCornerSimplicityTest, hf, ha] using
    T.isSimple_iff_cornerTest

/-- A general decidable finite test for data, independently of tiling validity. -/
instance instDecidableNatCornerSimplicityTest {n : ℕ} (d : Fin n → NatSquare) :
    Decidable (NatCornerSimplicityTest d) := by
  unfold NatCornerSimplicityTest CornerSimplicityTest
  dsimp only [NatSquare.cornerFits, NatSquare.cornerApart]
  infer_instance

#print axioms NatSquare.cornerFits
#print axioms NatSquare.cornerApart
#print axioms NatCornerSimplicityTest
#print axioms NatSquare.cornerFits_toSquare_iff
#print axioms NatSquare.cornerApart_toSquare_iff
#print axioms Tiling.isSimple_iff_natCornerTest
#print axioms instDecidableNatCornerSimplicityTest

end Theorie.Pavages
