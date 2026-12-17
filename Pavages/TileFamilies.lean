import Pavages.IncidentRegion
import Pavages.OrderSpectrum

/-! # Geometry of arbitrary tile subfamilies
A full vertical section property, rather than a choice of component vertices,
is sufficient to obtain a rectangular region when its projection is connected. -/
open Set Theorie.Topologie
namespace Theorie.Pavages
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

def tileFamilyRegion (F : Set (Fin n)) : Set (ℝ × ℝ) := ⋃ i : F, (T.tile i.val).carrier

def tileXInterval (i : Fin n) : Set ℝ := Icc (T.tile i).x ((T.tile i).x + (T.tile i).side)

def tileYInterval (i : Fin n) : Set ℝ := Icc (T.tile i).y ((T.tile i).y + (T.tile i).side)

def tileFamilyProjection (F : Set (Fin n)) : Set ℝ := ⋃ i : F, tileXInterval T i.val

theorem tile_carrier_eq_product (i : Fin n) : (T.tile i).carrier = tileXInterval T i ×ˢ tileYInterval T i := by
  ext p
  simp only [Square.carrier, tileXInterval, tileYInterval, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
  tauto

theorem mem_tileFamilyRegion {F : Set (Fin n)} {p : ℝ × ℝ} :
    p ∈ tileFamilyRegion T F ↔ ∃ i ∈ F, p ∈ (T.tile i).carrier := by
  unfold tileFamilyRegion
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact ⟨i.val,i.property,hi⟩
  · rintro ⟨i,hi,hp⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hp⟩

theorem mem_tileFamilyProjection {F : Set (Fin n)} {x : ℝ} :
    x ∈ tileFamilyProjection T F ↔ ∃ i ∈ F, x ∈ tileXInterval T i := by
  unfold tileFamilyProjection
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i.val,i.property,hi⟩
  · rintro ⟨i,hi,hx⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩

theorem tileFamilyRegion_mono {F K : Set (Fin n)} (h : F ⊆ K) :
    tileFamilyRegion T F ⊆ tileFamilyRegion T K := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := (mem_tileFamilyRegion T).mp hp
  exact (mem_tileFamilyRegion T).mpr ⟨i,h hi,hp⟩

theorem tileFamilyProjection_mono {F K : Set (Fin n)} (h : F ⊆ K) :
    tileFamilyProjection T F ⊆ tileFamilyProjection T K := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := (mem_tileFamilyProjection T).mp hx
  exact (mem_tileFamilyProjection T).mpr ⟨i,h hi,hx⟩

theorem tileFamilyRegion_subset_rectangle (F : Set (Fin n)) : tileFamilyRegion T F ⊆ rectangle W H := by
  intro p hp
  obtain ⟨i,_,hp⟩ := (mem_tileFamilyRegion T).mp hp
  exact T.tile_subset i hp

theorem tileXInterval_nonempty (i : Fin n) : (tileXInterval T i).Nonempty :=
  ⟨(T.tile i).x,le_rfl,by linarith [(T.tile i).side_pos]⟩

theorem tileYInterval_nonempty (i : Fin n) : (tileYInterval T i).Nonempty :=
  ⟨(T.tile i).y,le_rfl,by linarith [(T.tile i).side_pos]⟩

theorem tileXInterval_isConnected (i : Fin n) : IsConnected (tileXInterval T i) :=
  isConnected_Icc (by linarith [(T.tile i).side_pos])

theorem tileXInterval_isCompact (i : Fin n) : IsCompact (tileXInterval T i) := isCompact_Icc

theorem tileYInterval_isCompact (i : Fin n) : IsCompact (tileYInterval T i) := isCompact_Icc

theorem tile_carrier_isCompact (i : Fin n) : IsCompact (T.tile i).carrier := by
  rw [tile_carrier_eq_product T]
  exact (tileXInterval_isCompact T i).prod (tileYInterval_isCompact T i)

theorem tileFamilyRegion_isCompact (F : Set (Fin n)) : IsCompact (tileFamilyRegion T F) := by
  unfold tileFamilyRegion
  exact isCompact_iUnion (fun i => tile_carrier_isCompact T i.val)

theorem tileFamilyProjection_isCompact (F : Set (Fin n)) : IsCompact (tileFamilyProjection T F) := by
  unfold tileFamilyProjection
  exact isCompact_iUnion (fun i => tileXInterval_isCompact T i.val)

theorem tileFamilyProjection_eq_image (F : Set (Fin n)) :
    tileFamilyProjection T F = Prod.fst '' tileFamilyRegion T F := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩ := (mem_tileFamilyProjection T).mp hx
    obtain ⟨y,hy⟩ := tileYInterval_nonempty T i
    refine ⟨(x,y),(mem_tileFamilyRegion T).mpr ⟨i,hi,?_⟩,rfl⟩
    rw [tile_carrier_eq_product T]
    exact ⟨hx,hy⟩
  · rintro ⟨⟨x,y⟩,hp,rfl⟩
    obtain ⟨i,hi,hp⟩ := (mem_tileFamilyRegion T).mp hp
    rw [tile_carrier_eq_product T] at hp
    exact (mem_tileFamilyProjection T).mpr ⟨i,hi,hp.1⟩

/-- The selected tiles lie in a common horizontal band. -/
def FamilyInBand (F : Set (Fin n)) (a b : ℝ) : Prop :=
  ∀ i ∈ F, a ≤ (T.tile i).y ∧ (T.tile i).y + (T.tile i).side ≤ b

/-- At every regular abscissa, membership propagates vertically within the band. -/
def FamilyRegularFull (F : Set (Fin n)) (a b : ℝ) : Prop :=
  ∀ {x z y : ℝ}, T.IsRegularAbscissa x → (x,z) ∈ tileFamilyRegion T F →
    y ∈ Icc a b → (x,y) ∈ tileFamilyRegion T F

theorem family_section_full_all {F : Set (Fin n)} {a b : ℝ}
    (hf : FamilyRegularFull T F a b) {x z y : ℝ}
    (hz : (x,z) ∈ tileFamilyRegion T F) (hy : y ∈ Icc a b) :
    (x,y) ∈ tileFamilyRegion T F := by
  obtain ⟨i,hi,hzi⟩ := (mem_tileFamilyRegion T).mp hz
  change (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
    (T.tile i).y ≤ z ∧ z ≤ (T.tile i).y + (T.tile i).side at hzi
  let X : Set ℝ := {t | (t,y) ∈ tileFamilyRegion T F}
  have hc : Continuous (fun t : ℝ => (t,y)) := by fun_prop
  have hX : IsClosed X := (tileFamilyRegion_isCompact T F).isClosed.preimage hc
  have hcl : x ∈ closure X := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let l := max (T.tile i).x (x - ε)
    let r := min ((T.tile i).x + (T.tile i).side) (x + ε)
    have hlr : l < r := by
      dsimp [l,r]
      apply max_lt_iff.mpr
      constructor <;> apply lt_min <;> linarith [(T.tile i).side_pos,hzi.1,hzi.2.1]
    obtain ⟨t,ht,hreg⟩ := HorizontalSides.exists_regular_abscissa_between T hlr
    have hl : max (T.tile i).x (x - ε) < t := ht.1
    have hr : t < min ((T.tile i).x + (T.tile i).side) (x + ε) := ht.2
    have htz : (t,z) ∈ tileFamilyRegion T F :=
      (mem_tileFamilyRegion T).mpr ⟨i,hi,(le_max_left _ _).trans hl.le,
        hr.le.trans (min_le_left _ _),hzi.2.2.1,hzi.2.2.2⟩
    refine ⟨t,hf hreg htz hy,?_⟩
    rw [Real.dist_eq,abs_lt]
    have hleft := (le_max_right (T.tile i).x (x - ε)).trans_lt hl
    have hright := hr.trans_le (min_le_right ((T.tile i).x + (T.tile i).side) (x + ε))
    exact ⟨by linarith,by linarith⟩
  rw [hX.closure_eq] at hcl
  exact hcl

theorem tileFamilyRegion_eq_product {F : Set (Fin n)} {a b : ℝ}
    (hb : FamilyInBand T F a b) (hf : FamilyRegularFull T F a b) :
    tileFamilyRegion T F = tileFamilyProjection T F ×ˢ Icc a b := by
  ext p
  rcases p with ⟨x,y⟩
  constructor
  · intro hp
    obtain ⟨i,hi,hpi⟩ := (mem_tileFamilyRegion T).mp hp
    have hh := hb i hi
    exact ⟨(mem_tileFamilyProjection T).mpr ⟨i,hi,hpi.1,hpi.2.1⟩,
      hh.1.trans hpi.2.2.1,hpi.2.2.2.trans hh.2⟩
  · intro hp
    obtain ⟨i,hi,hxi⟩ := (mem_tileFamilyProjection T).mp hp.1
    have hz : (x,(T.tile i).y) ∈ tileFamilyRegion T F :=
      (mem_tileFamilyRegion T).mpr ⟨i,hi,hxi.1,hxi.2,le_rfl,by linarith [(T.tile i).side_pos]⟩
    exact family_section_full_all T hf hz hp.2

/-- Each component of the intersection graph of horizontal projections
selects a subfamily with connected projection. -/
def familyProjectionGraph (F : Set (Fin n)) : SimpleGraph F :=
  intersectionGraph (fun i : F => tileXInterval T i.val)

def familyProjectionComponent (F : Set (Fin n)) (c : (familyProjectionGraph T F).ConnectedComponent) : Set (Fin n) :=
  {i | ∃ hi : i ∈ F, (⟨i,hi⟩ : F) ∈ c.supp}

theorem familyProjectionComponent_subset (F : Set (Fin n)) (c : (familyProjectionGraph T F).ConnectedComponent) :
    familyProjectionComponent T F c ⊆ F := by
  rintro i ⟨hi,_⟩
  exact hi

theorem familyProjectionComponent_mk_mem (F : Set (Fin n)) (i : F) :
    i.val ∈ familyProjectionComponent T F ((familyProjectionGraph T F).connectedComponentMk i) :=
  ⟨i.property,rfl⟩

theorem familyProjectionComponent_of_overlap {F : Set (Fin n)}
    {c : (familyProjectionGraph T F).ConnectedComponent} {i j : Fin n}
    (hi : i ∈ familyProjectionComponent T F c) (hj : j ∈ F) {x : ℝ}
    (hxi : x ∈ tileXInterval T i) (hxj : x ∈ tileXInterval T j) :
    j ∈ familyProjectionComponent T F c := by
  obtain ⟨hiF,hiC⟩ := hi
  have he : (familyProjectionGraph T F).connectedComponentMk ⟨i,hiF⟩ =
      (familyProjectionGraph T F).connectedComponentMk ⟨j,hj⟩ :=
    component_eq_of_intersection (fun k : F => tileXInterval T k.val) ⟨x,hxi,hxj⟩
  refine ⟨hj,?_⟩
  change (familyProjectionGraph T F).connectedComponentMk ⟨j,hj⟩ = c
  rw [← he]
  exact hiC

theorem familyProjectionComponent_projection (F : Set (Fin n))
    (c : (familyProjectionGraph T F).ConnectedComponent) :
    tileFamilyProjection T (familyProjectionComponent T F c) =
      componentUnion (fun i : F => tileXInterval T i.val) c := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,⟨hi,hc⟩,hxi⟩ := (mem_tileFamilyProjection T).mp hx
    exact (mem_componentUnion (fun i : F => tileXInterval T i.val) c x).mpr ⟨⟨i,hi⟩,hc,hxi⟩
  · intro hx
    obtain ⟨i,hc,hxi⟩ := (mem_componentUnion (fun i : F => tileXInterval T i.val) c x).mp hx
    exact (mem_tileFamilyProjection T).mpr ⟨i.val,⟨i.property,hc⟩,hxi⟩

theorem familyProjectionComponent_connected (F : Set (Fin n))
    (c : (familyProjectionGraph T F).ConnectedComponent) :
    IsConnected (tileFamilyProjection T (familyProjectionComponent T F c)) := by
  rw [familyProjectionComponent_projection T F c]
  exact componentUnion_isConnected (fun i : F => tileXInterval T i.val)
    (fun i => tileXInterval_isConnected T i.val) c

theorem familyProjectionComponent_inBand {F : Set (Fin n)} {a b : ℝ}
    (h : FamilyInBand T F a b) (c : (familyProjectionGraph T F).ConnectedComponent) :
    FamilyInBand T (familyProjectionComponent T F c) a b :=
  fun i hi => h i (familyProjectionComponent_subset T F c hi)

theorem familyProjectionComponent_regularFull {F : Set (Fin n)} {a b : ℝ}
    (h : FamilyRegularFull T F a b) (c : (familyProjectionGraph T F).ConnectedComponent) :
    FamilyRegularFull T (familyProjectionComponent T F c) a b := by
  intro x z y hx hz hy
  obtain ⟨i,hi,hzi⟩ := (mem_tileFamilyRegion T).mp hz
  have hzF := tileFamilyRegion_mono T (familyProjectionComponent_subset T F c) hz
  obtain ⟨j,hj,hyj⟩ := (mem_tileFamilyRegion T).mp (h hx hzF hy)
  exact (mem_tileFamilyRegion T).mpr ⟨j,
    familyProjectionComponent_of_overlap T hi hj (x := x) ⟨hzi.1,hzi.2.1⟩ ⟨hyj.1,hyj.2.1⟩,hyj⟩

theorem family_region_rectangle {F : Set (Fin n)} {a b : ℝ}
    (hF : F.Nonempty) (hb : FamilyInBand T F a b) (hf : FamilyRegularFull T F a b)
    (hc : IsConnected (tileFamilyProjection T F)) :
    ∃ l r : ℝ, l < r ∧ tileFamilyRegion T F = Icc l r ×ˢ Icc a b := by
  let A := tileFamilyProjection T F
  have hk : IsCompact A := tileFamilyProjection_isCompact T F
  have hA : A = Icc (sInf A) (sSup A) :=
    eq_Icc_csInf_csSup_of_connected_bdd_closed hc hk.bddBelow hk.bddAbove hk.isClosed
  obtain ⟨i,hi⟩ := hF
  have hl : (T.tile i).x ∈ A := (mem_tileFamilyProjection T).mpr
    ⟨i,hi,le_rfl,by linarith [(T.tile i).side_pos]⟩
  have hr : (T.tile i).x + (T.tile i).side ∈ A := (mem_tileFamilyProjection T).mpr
    ⟨i,hi,by linarith [(T.tile i).side_pos],le_rfl⟩
  rw [hA] at hl hr
  refine ⟨sInf A,sSup A,by linarith [hl.1,hr.2,(T.tile i).side_pos],?_⟩
  exact (tileFamilyRegion_eq_product T hb hf).trans (congrArg (fun s : Set ℝ => s ×ˢ Icc a b) hA)

/-- If a selected piece is shorter than the common band, its projection
component contains another piece, and a proper family yields a composition. -/
theorem composite_of_short_family_tile {F : Set (Fin n)} {a b : ℝ}
    (hb : FamilyInBand T F a b) (hf : FamilyRegularFull T F a b)
    (hproper : ∃ k : Fin n, k ∉ F) {i : Fin n} (hi : i ∈ F)
    (hshort : (T.tile i).side < b-a) : T.IsComposite := by
  classical
  let c := (familyProjectionGraph T F).connectedComponentMk ⟨i,hi⟩
  let C := familyProjectionComponent T F c
  have hiC : i ∈ C := familyProjectionComponent_mk_mem T F ⟨i,hi⟩
  have hCb := familyProjectionComponent_inBand T hb c
  have hCf : FamilyRegularFull T C a b := by
    intro x z y hx hz hy
    exact familyProjectionComponent_regularFull T hf c hx hz hy
  have hCconn := familyProjectionComponent_connected T F c
  obtain ⟨l,r,hlr,heq⟩ := family_region_rectangle T ⟨i,hiC⟩ hCb hCf hCconn
  have hab : a < b := by linarith [(T.tile i).side_pos]
  have htwo : ∃ j ∈ C, j ≠ i := by
    by_contra hn
    push Not at hn
    obtain ⟨x,hx,hreg⟩ := HorizontalSides.exists_regular_abscissa_between T
      (show (T.tile i).x < (T.tile i).x + (T.tile i).side by linarith [(T.tile i).side_pos])
    have hz : (x,(T.tile i).y) ∈ tileFamilyRegion T C :=
      (mem_tileFamilyRegion T).mpr ⟨i,hiC,hx.1.le,hx.2.le,le_rfl,by linarith [(T.tile i).side_pos]⟩
    have hlo := hCf hreg hz (y := a) ⟨le_rfl,hab.le⟩
    have hhi := hCf hreg hz (y := b) ⟨hab.le,le_rfl⟩
    obtain ⟨j,hj,hjp⟩ := (mem_tileFamilyRegion T).mp hlo
    obtain ⟨k,hk,hkp⟩ := (mem_tileFamilyRegion T).mp hhi
    rw [hn j hj] at hjp
    rw [hn k hk] at hkp
    linarith [hjp.2.2.1,hkp.2.2.2]
  obtain ⟨j,hj,hji⟩ := htwo
  let D : Finset (Fin n) := (Finset.univ.filter (fun k => k ∈ C))
  have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiC⟩
  have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  have hcard : 1 < D.card := by
    have hs : ({i,j} : Finset (Fin n)) ⊆ D := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hiD
      · exact hjD
    have hh := Finset.card_le_card hs
    simp [hji.symm] at hh
    omega
  obtain ⟨k,hk⟩ := hproper
  have hD : D ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _,fun hh => ?_⟩
    exact hk (familyProjectionComponent_subset T F c (Finset.mem_filter.mp (hh (Finset.mem_univ k))).2)
  refine ⟨D,hcard,hD,l,a,r-l,b-a,by linarith,by linarith,?_⟩
  have hU : (⋃ k ∈ D,(T.tile k).carrier) = tileFamilyRegion T C := by
    ext p
    simp only [Set.mem_iUnion,mem_tileFamilyRegion]
    constructor
    · rintro ⟨k,hk,hp⟩
      exact ⟨k,(Finset.mem_filter.mp hk).2,hp⟩
    · rintro ⟨k,hk,hp⟩
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,hp⟩
  rw [hU,heq]
  ext p
  simp only [translatedRectangle,Set.mem_prod,Set.mem_Icc,Set.mem_ofPred_eq]
  have h₁ : l + (r-l) = r := by ring
  have h₂ : a + (b-a) = b := by ring
  rw [h₁,h₂]
  tauto

theorem composite_of_perfect_full_family {F : Set (Fin n)} {a b : ℝ}
    (hp : T.IsPerfect) (hb : FamilyInBand T F a b) (hf : FamilyRegularFull T F a b)
    (hproper : ∃ k : Fin n, k ∉ F) (htwo : ∃ i ∈ F, ∃ j ∈ F, i ≠ j) : T.IsComposite := by
  obtain ⟨i,hi,j,hj,hij⟩ := htwo
  by_cases hs : (T.tile i).side < b-a
  · exact composite_of_short_family_tile T hb hf hproper hi hs
  · have he : (T.tile i).side = b-a := by linarith [(hb i hi).1,(hb i hi).2]
    have hs' : (T.tile j).side < b-a := by
      have hne : (T.tile j).side ≠ (T.tile i).side := fun h => hij (hp h).symm
      apply lt_of_le_of_ne
      · linarith [(hb j hj).1,(hb j hj).2]
      · rw [← he]
        exact hne
    exact composite_of_short_family_tile T hb hf hproper hj hs'

end Theorie.Pavages

#print axioms Theorie.Pavages.tileFamilyRegion
#print axioms Theorie.Pavages.tileXInterval
#print axioms Theorie.Pavages.tileYInterval
#print axioms Theorie.Pavages.tileFamilyProjection
#print axioms Theorie.Pavages.tile_carrier_eq_product
#print axioms Theorie.Pavages.mem_tileFamilyRegion
#print axioms Theorie.Pavages.mem_tileFamilyProjection
#print axioms Theorie.Pavages.tileFamilyRegion_mono
#print axioms Theorie.Pavages.tileFamilyProjection_mono
#print axioms Theorie.Pavages.tileFamilyRegion_subset_rectangle
#print axioms Theorie.Pavages.tileXInterval_nonempty
#print axioms Theorie.Pavages.tileYInterval_nonempty
#print axioms Theorie.Pavages.tileXInterval_isConnected
#print axioms Theorie.Pavages.tileXInterval_isCompact
#print axioms Theorie.Pavages.tileYInterval_isCompact
#print axioms Theorie.Pavages.tile_carrier_isCompact
#print axioms Theorie.Pavages.tileFamilyRegion_isCompact
#print axioms Theorie.Pavages.tileFamilyProjection_isCompact
#print axioms Theorie.Pavages.tileFamilyProjection_eq_image
#print axioms Theorie.Pavages.FamilyInBand
#print axioms Theorie.Pavages.FamilyRegularFull
#print axioms Theorie.Pavages.family_section_full_all
#print axioms Theorie.Pavages.tileFamilyRegion_eq_product
#print axioms Theorie.Pavages.familyProjectionGraph
#print axioms Theorie.Pavages.familyProjectionComponent
#print axioms Theorie.Pavages.familyProjectionComponent_subset
#print axioms Theorie.Pavages.familyProjectionComponent_mk_mem
#print axioms Theorie.Pavages.familyProjectionComponent_of_overlap
#print axioms Theorie.Pavages.familyProjectionComponent_projection
#print axioms Theorie.Pavages.familyProjectionComponent_connected
#print axioms Theorie.Pavages.familyProjectionComponent_inBand
#print axioms Theorie.Pavages.familyProjectionComponent_regularFull
#print axioms Theorie.Pavages.family_region_rectangle
#print axioms Theorie.Pavages.composite_of_short_family_tile
#print axioms Theorie.Pavages.composite_of_perfect_full_family
