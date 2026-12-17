import Pavages.RectangularFamilies
import Certification.Certificate

/-! # Finite rectangular families: containment, separation and corner witnesses -/
open Set
namespace Theorie.Pavages

/-- A square is contained in the closed box with the given four coordinates. -/
abbrev Square.fitsBox (s : Square) (l r a b : ℝ) : Prop :=
  l ≤ s.x ∧ s.x + s.side ≤ r ∧ a ≤ s.y ∧ s.y + s.side ≤ b

/-- The square is separated from the open box along at least one axis. -/
abbrev Square.apartBox (s : Square) (l r a b : ℝ) : Prop :=
  s.x + s.side ≤ l ∨ r ≤ s.x ∨ s.y + s.side ≤ a ∨ b ≤ s.y

theorem Square.not_apartBox_of_fitsBox (s : Square) {l r a b : ℝ}
    (hf : s.fitsBox l r a b) : ¬ s.apartBox l r a b := by
  rcases hf with ⟨hl, hr, ha, hb⟩
  intro hs
  rcases hs with hs | hs | hs | hs <;> linarith [s.side_pos]

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Express composition using a set of indices and the existing FamilyRectangle. -/
theorem Tiling.composite_iff_familyRectangle : T.IsComposite ↔
    ∃ (F : Set (Fin n)) (l r a b : ℝ), l < r ∧ a < b ∧
      (∃ i ∈ F, ∃ j ∈ F, i ≠ j) ∧ (∃ k, k ∉ F) ∧
        FamilyRectangle T F l r a b := by
  classical
  constructor
  · rintro ⟨s, hs, hproper, x, y, w, h, hw, hh, he⟩
    let F : Set (Fin n) := (s : Set (Fin n))
    have hrect : FamilyRectangle T F x (x+w) y (y+h) := by
      unfold FamilyRectangle
      ext p
      constructor
      · intro hp
        obtain ⟨i, hi, hpi⟩ := (mem_tileFamilyRegion T).mp hp
        have hpr : p ∈ translatedRectangle x y w h := by
          rw [← he]
          exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hpi⟩⟩
        exact ⟨⟨hpr.1,hpr.2.1⟩,hpr.2.2.1,hpr.2.2.2⟩
      · intro hp
        have hpr : p ∈ translatedRectangle x y w h := ⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2⟩
        rw [← he] at hpr
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpr
        obtain ⟨his,hpi⟩ := Set.mem_iUnion.mp hi
        exact (mem_tileFamilyRegion T).mpr ⟨i,his,hpi⟩
    have htwo : ∃ i ∈ F, ∃ j ∈ F, i ≠ j := Finset.one_lt_card.mp hs
    have hpro : ∃ i, i ∉ F := by
      by_contra hn
      have hsall : (Finset.univ : Finset (Fin n)) ⊆ s := by
        intro i _
        by_contra hi
        exact hn ⟨i,hi⟩
      exact hproper.2 hsall
    exact ⟨F,x,x+w,y,y+h,by linarith,by linarith,htwo,hpro,hrect⟩
  · rintro ⟨F,l,r,a,b,hlr,hab,htwo,hpro,hrect⟩
    let s := F.toFinset
    obtain ⟨i,hi,j,hj,hij⟩ := htwo
    obtain ⟨k,hk⟩ := hpro
    have hc : 1 < s.card := Finset.one_lt_card.mpr
      ⟨i,by simpa [s] using hi,j,by simpa [s] using hj,hij⟩
    have hproper : s ⊂ Finset.univ := by
      apply lt_of_le_of_ne (Finset.subset_univ s)
      intro he
      apply hk
      have hm : k ∈ s := by rw [he]; exact Finset.mem_univ _
      simpa [s] using hm
    have hu : (⋃ i ∈ s, (T.tile i).carrier) = tileFamilyRegion T F := by
      ext p
      simp only [Set.mem_iUnion, mem_tileFamilyRegion]
      constructor
      · rintro ⟨i,hi,hpi⟩
        exact ⟨i,by simpa [s] using hi,hpi⟩
      · rintro ⟨i,hi,hpi⟩
        exact ⟨i,by simpa [s] using hi,hpi⟩
    refine ⟨s,hc,hproper,l,a,r-l,b-a,sub_pos.mpr hlr,sub_pos.mpr hab,?_⟩
    rw [hu,hrect]
    ext p
    have hx : l + (r-l) = r := by ring
    have hy : a + (b-a) = b := by ring
    simp only [Set.mem_prod, Set.mem_Icc, translatedRectangle, Set.mem_ofPred_eq, hx, hy]
    tauto

/-- Every tile outside a positive rectangular family is separated from its open box. -/
theorem familyRectangle_exterior_apartBox {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (hab : a < b)
    {i : Fin n} (hi : i ∉ F) : (T.tile i).apartBox l r a b := by
  let s := T.tile i
  by_contra hn
  change ¬ (s.x+s.side ≤ l ∨ r ≤ s.x ∨ s.y+s.side ≤ a ∨ b ≤ s.y) at hn
  push Not at hn
  have hx : max l s.x < min r (s.x+s.side) := by
    apply max_lt_iff.mpr
    exact ⟨lt_min hlr hn.1,lt_min hn.2.1 (by linarith [s.side_pos])⟩
  have hy : max a s.y < min b (s.y+s.side) := by
    apply max_lt_iff.mpr
    exact ⟨lt_min hab hn.2.2.1,lt_min hn.2.2.2 (by linarith [s.side_pos])⟩
  let x := (max l s.x + min r (s.x+s.side))/2
  let y := (max a s.y + min b (s.y+s.side))/2
  have hxl : max l s.x < x := by dsimp [x]; linarith
  have hxr : x < min r (s.x+s.side) := by dsimp [x]; linarith
  have hyl : max a s.y < y := by dsimp [y]; linarith
  have hyr : y < min b (s.y+s.side) := by dsimp [y]; linarith
  have hs : (x,y) ∈ (T.tile i).carrier :=
    ⟨(le_max_right l s.x).trans hxl.le,hxr.le.trans (min_le_right r (s.x+s.side)),
      (le_max_right a s.y).trans hyl.le,hyr.le.trans (min_le_right b (s.y+s.side))⟩
  have hb : (x,y) ∈ Ioo l r ×ˢ Ioo a b :=
    ⟨⟨(le_max_left l s.x).trans_lt hxl,hxr.trans_le (min_le_left r (s.x+s.side))⟩,
      ⟨(le_max_left a s.y).trans_lt hyl,hyr.trans_le (min_le_left b (s.y+s.side))⟩⟩
  exact Set.disjoint_left.mp (familyRectangle_exterior_carrier_disjoint T h hi) hs hb

/-- Membership of a rectangular family is equivalent to geometric containment. -/
theorem familyRectangle_mem_iff_fitsBox {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (hab : a < b) (i : Fin n) :
    i ∈ F ↔ (T.tile i).fitsBox l r a b := by
  constructor
  · exact familyRectangle_tile_bounds T h
  · intro hf
    by_contra hi
    exact (T.tile i).not_apartBox_of_fitsBox hf
      (familyRectangle_exterior_apartBox T h hlr hab hi)

/-- A tile at each of the two opposite corners determines the four bounds. -/
theorem familyRectangle_corner_witnesses {F : Set (Fin n)} {l r a b : ℝ}
    (h : FamilyRectangle T F l r a b) (hlr : l < r) (hab : a < b) :
    ∃ i ∈ F, ∃ j ∈ F, (T.tile i).x = l ∧ (T.tile i).y = a ∧
      (T.tile j).x + (T.tile j).side = r ∧ (T.tile j).y + (T.tile j).side = b := by
  have hlo : (l,a) ∈ tileFamilyRegion T F := by
    rw [h]
    exact ⟨⟨le_rfl,hlr.le⟩,⟨le_rfl,hab.le⟩⟩
  have hhi : (r,b) ∈ tileFamilyRegion T F := by
    rw [h]
    exact ⟨⟨hlr.le,le_rfl⟩,⟨hab.le,le_rfl⟩⟩
  obtain ⟨i,hi,hpi⟩ := (mem_tileFamilyRegion T).mp hlo
  obtain ⟨j,hj,hpj⟩ := (mem_tileFamilyRegion T).mp hhi
  have hbi := familyRectangle_tile_bounds T h hi
  have hbj := familyRectangle_tile_bounds T h hj
  exact ⟨i,hi,j,hj,le_antisymm hpi.1 hbi.1,le_antisymm hpi.2.2.1 hbi.2.2.1,
    le_antisymm hbj.2.1 hpj.2.1,le_antisymm hbj.2.2.2 hpj.2.2.2⟩

/-- If every tile is inside or separated, the inside tiles fill the box.
The open box is covered using the original tiling; closure gives its boundary. -/
theorem familyRectangle_of_fits_apart {l r a b : ℝ} (hlr : l < r) (hab : a < b)
    (hl : 0 ≤ l) (hr : r ≤ W) (ha : 0 ≤ a) (hb : b ≤ H)
    (hc : ∀ k, (T.tile k).fitsBox l r a b ∨ (T.tile k).apartBox l r a b) :
    FamilyRectangle T {k | (T.tile k).fitsBox l r a b} l r a b := by
  let F : Set (Fin n) := {k | (T.tile k).fitsBox l r a b}
  change tileFamilyRegion T F = Icc l r ×ˢ Icc a b
  have hsub : tileFamilyRegion T F ⊆ Icc l r ×ˢ Icc a b := by
    intro p hp
    obtain ⟨k,hk,hpk⟩ := (mem_tileFamilyRegion T).mp hp
    change (T.tile k).fitsBox l r a b at hk
    exact ⟨⟨hk.1.trans hpk.1,hpk.2.1.trans hk.2.1⟩,
      ⟨hk.2.2.1.trans hpk.2.2.1,hpk.2.2.2.trans hk.2.2.2⟩⟩
  have hopen : Ioo l r ×ˢ Ioo a b ⊆ tileFamilyRegion T F := by
    intro p hp
    have hrect : p ∈ rectangle W H :=
      ⟨hl.trans hp.1.1.le,hp.1.2.le.trans hr,ha.trans hp.2.1.le,hp.2.2.le.trans hb⟩
    obtain ⟨k,hpk⟩ := (T.cover p).mp hrect
    rcases hc k with hf | hs
    · exact (mem_tileFamilyRegion T).mpr ⟨k,hf,hpk⟩
    · exfalso
      change (l < p.1 ∧ p.1 < r) ∧ (a < p.2 ∧ p.2 < b) at hp
      change (T.tile k).x ≤ p.1 ∧ p.1 ≤ (T.tile k).x+(T.tile k).side ∧
        (T.tile k).y ≤ p.2 ∧ p.2 ≤ (T.tile k).y+(T.tile k).side at hpk
      rcases hp with ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
      rcases hpk with ⟨hk,hk',hm,hm'⟩
      rcases hs with hs | hs | hs | hs <;> linarith
  have hclosed := closure_minimal hopen (tileFamilyRegion_isCompact T F).isClosed
  rw [closure_prod_eq, closure_Ioo hlr.ne, closure_Ioo hab.ne] at hclosed
  exact le_antisymm hsub hclosed

#print axioms Square.fitsBox
#print axioms Square.apartBox
#print axioms Square.not_apartBox_of_fitsBox
#print axioms Tiling.composite_iff_familyRectangle
#print axioms familyRectangle_exterior_apartBox
#print axioms familyRectangle_mem_iff_fitsBox
#print axioms familyRectangle_corner_witnesses
#print axioms familyRectangle_of_fits_apart

end Theorie.Pavages
