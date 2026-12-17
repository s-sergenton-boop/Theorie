import Certification.RectangularFamilyCertificate

/-! # A quadratic family of candidate rectangles for simplicity -/
namespace Theorie.Pavages

/-- Box determined by the lower-left corner of i and upper-right corner of j. -/
abbrev Square.cornerFits (i j k : Square) : Prop :=
  k.fitsBox i.x (j.x+j.side) i.y (j.y+j.side)

abbrev Square.cornerApart (i j k : Square) : Prop :=
  k.apartBox i.x (j.x+j.side) i.y (j.y+j.side)

/-- A classified box containing both corner tiles must contain all tiles or only i.
This formulation includes equal corner indices and does not require perfection. -/
abbrev CornerSimplicityTest {I : Type*} (fits apart : I → I → I → Prop) : Prop :=
  ∀ i j, fits i j i → fits i j j → (∀ k, fits i j k ∨ apart i j k) →
    (∀ k, fits i j k) ∨ (∀ k, fits i j k → k = i)

/-- Exact geometric criterion for simplicity, using at most n² corner pairs. -/
theorem Tiling.isSimple_iff_cornerTest {W H : ℝ} {n : ℕ} (T : Tiling W H n) :
    T.IsSimple ↔ CornerSimplicityTest
      (fun i j k => Square.cornerFits (T.tile i) (T.tile j) (T.tile k))
      (fun i j k => Square.cornerApart (T.tile i) (T.tile j) (T.tile k)) := by
  classical
  constructor
  · intro hs i j hi hj hc
    by_cases hall : ∀ k, Square.cornerFits (T.tile i) (T.tile j) (T.tile k)
    · exact Or.inl hall
    · right
      intro k hk
      by_contra hki
      obtain ⟨m,hm⟩ := not_forall.mp hall
      have hbi := T.coord_bounds i
      have hbj := T.coord_bounds j
      change (T.tile i).fitsBox (T.tile i).x ((T.tile j).x+(T.tile j).side)
        (T.tile i).y ((T.tile j).y+(T.tile j).side) at hi
      have hlr : (T.tile i).x < (T.tile j).x+(T.tile j).side := by
        linarith [hi.2.1,(T.tile i).side_pos]
      have hab : (T.tile i).y < (T.tile j).y+(T.tile j).side := by
        linarith [hi.2.2.2,(T.tile i).side_pos]
      have hrect := familyRectangle_of_fits_apart T hlr hab hbi.1 hbj.2.2.1
        hbi.2.1 hbj.2.2.2 hc
      apply hs
      exact (T.composite_iff_familyRectangle).mpr
        ⟨{t | (T.tile t).fitsBox (T.tile i).x ((T.tile j).x+(T.tile j).side)
          (T.tile i).y ((T.tile j).y+(T.tile j).side)},
          (T.tile i).x, (T.tile j).x+(T.tile j).side,
          (T.tile i).y, (T.tile j).y+(T.tile j).side,
          hlr,hab,⟨i,hi,k,hk,Ne.symm hki⟩,⟨m,hm⟩,hrect⟩
  · intro ht hcomp
    obtain ⟨F,l,r,a,b,hlr,hab,htwo,hpro,hrect⟩ :=
      (T.composite_iff_familyRectangle).mp hcomp
    obtain ⟨i,hi,j,hj,hil,hia,hjr,hjb⟩ := familyRectangle_corner_witnesses T hrect hlr hab
    have hf : ∀ k, k ∈ F ↔ Square.cornerFits (T.tile i) (T.tile j) (T.tile k) := by
      intro k
      change k ∈ F ↔ (T.tile k).fitsBox (T.tile i).x ((T.tile j).x+(T.tile j).side)
        (T.tile i).y ((T.tile j).y+(T.tile j).side)
      rw [hil,hjr,hia,hjb]
      exact familyRectangle_mem_iff_fitsBox T hrect hlr hab k
    have hc : ∀ k, Square.cornerFits (T.tile i) (T.tile j) (T.tile k) ∨
        Square.cornerApart (T.tile i) (T.tile j) (T.tile k) := by
      intro k
      by_cases hk : k ∈ F
      · exact Or.inl ((hf k).mp hk)
      · right
        change (T.tile k).apartBox (T.tile i).x ((T.tile j).x+(T.tile j).side)
          (T.tile i).y ((T.tile j).y+(T.tile j).side)
        rw [hil,hjr,hia,hjb]
        exact familyRectangle_exterior_apartBox T hrect hlr hab hk
    rcases ht i j ((hf i).mp hi) ((hf j).mp hj) hc with hall | hone
    · obtain ⟨k,hk⟩ := hpro
      exact hk ((hf k).mpr (hall k))
    · obtain ⟨k,hk,m,hm,hkm⟩ := htwo
      exact hkm ((hone k ((hf k).mp hk)).trans (hone m ((hf m).mp hm)).symm)

#print axioms Square.cornerFits
#print axioms Square.cornerApart
#print axioms CornerSimplicityTest
#print axioms Tiling.isSimple_iff_cornerTest

end Theorie.Pavages
