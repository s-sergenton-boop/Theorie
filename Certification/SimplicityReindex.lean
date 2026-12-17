import Certification.CornerSimplicity
import Pavages.Reindex

/-! # Transport of the exact corner criterion under reindexing -/

namespace Theorie.Pavages

theorem cornerTest_reindex_iff {I J : Type*} (e : J ≃ I)
    (fits apart : I → I → I → Prop) :
    CornerSimplicityTest (fun i j k => fits (e i) (e j) (e k))
      (fun i j k => apart (e i) (e j) (e k)) ↔ CornerSimplicityTest fits apart := by
  constructor
  · intro h i j hi hj hc
    have hi' : fits (e (e.symm i)) (e (e.symm j)) (e (e.symm i)) := by simpa using hi
    have hj' : fits (e (e.symm i)) (e (e.symm j)) (e (e.symm j)) := by simpa using hj
    have hc' (k : J) : fits (e (e.symm i)) (e (e.symm j)) (e k) ∨
        apart (e (e.symm i)) (e (e.symm j)) (e k) := by simpa using hc (e k)
    rcases h (e.symm i) (e.symm j) hi' hj' hc' with hall | hone
    · exact Or.inl (fun k => by simpa using hall (e.symm k))
    · right
      intro k hk
      have hk' : fits (e (e.symm i)) (e (e.symm j)) (e (e.symm k)) := by simpa using hk
      have he := congrArg e (hone (e.symm k) hk')
      simpa using he
  · intro h i j hi hj hc
    have hc' (k : I) : fits (e i) (e j) k ∨ apart (e i) (e j) k := by
      simpa using hc (e.symm k)
    rcases h (e i) (e j) hi hj hc' with hall | hone
    · exact Or.inl (fun k => hall (e k))
    · exact Or.inr (fun k hk => e.injective (hone (e k) hk))

theorem Tiling.reindex_isSimple_iff {W H : ℝ} {n m : ℕ} (T : Tiling W H n)
    (e : Fin m ≃ Fin n) : (T.reindex e).IsSimple ↔ T.IsSimple := by
  rw [(T.reindex e).isSimple_iff_cornerTest, T.isSimple_iff_cornerTest]
  exact cornerTest_reindex_iff e
    (fun i j k => Square.cornerFits (T.tile i) (T.tile j) (T.tile k))
    (fun i j k => Square.cornerApart (T.tile i) (T.tile j) (T.tile k))

#print axioms Theorie.Pavages.cornerTest_reindex_iff
#print axioms Theorie.Pavages.Tiling.reindex_isSimple_iff

end Theorie.Pavages
