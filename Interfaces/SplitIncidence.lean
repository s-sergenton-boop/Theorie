import Interfaces.SplitNetwork
import Reseaux.PolarTreeDuality

/-! # Signed geometric incidence duality
The horizontal cuts are split at four-way crossings; the vertical components
remain closed. The local signed sum factors into two signed interval germs.
The two extra polar columns have opposite orientation. -/
open scoped BigOperators Matrix Classical
open Set Theorie.Topologie Theorie.Reseaux
namespace Theorie.Pavages
namespace HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- The horizontal side met by an inward vertical sign. -/
def inwardSide (e : Bool) : HorizontalSide := if e then .lower else .upper

/-- The corner lies on the side selected by its inward vertical sign. -/
theorem corner_mem_inwardSide (i : Fin n) (d e : Bool) :
    T.cornerPoint (i, (d, e)) ∈ sideSet T (i, inwardSide e) := by
  have hx := axisGerm_closed ((axisGerm_corner_iff (T.tile i).x
    ((T.tile i).x + (T.tile i).side)
    (lt_add_of_pos_right _ (T.tile i).side_pos) d d).mpr rfl)
  change axisCorner (T.tile i).x ((T.tile i).x + (T.tile i).side) d ∈
    Icc (T.tile i).x ((T.tile i).x + (T.tile i).side) ∧
    axisCorner (T.tile i).y ((T.tile i).y + (T.tile i).side) e = sideHeight T (i, inwardSide e)
  exact ⟨hx, by cases e <;> rfl⟩

/-- The inward horizontal sign of a corner is a germ of its tile side. -/
theorem corner_inward_germ (i : Fin n) (d e : Bool) :
    axisGerm (T.tile i).x ((T.tile i).x + (T.tile i).side)
      (T.cornerPoint (i, (d,e))).1 d :=
  (axisGerm_corner_iff _ _ (lt_add_of_pos_right _ (T.tile i).side_pos) d d).mpr rfl

/-- A germ remains present when its interval is enlarged. -/
theorem axisGerm_mono {a b l r x : ℝ} {d : Bool}
    (ha : a ≤ l) (hb : r ≤ b) (h : axisGerm l r x d) : axisGerm a b x d := by
  cases d
  · exact ⟨ha.trans_lt h.1, h.2.trans hb⟩
  · exact ⟨ha.trans h.1, h.2.trans_le hb⟩

/-- A given germ can belong to at most one split cut of the same original component. -/
theorem split_eq_of_same_germ (s t : SplitComponent T) (hc : s.1 = t.1) (x : ℝ) (d : Bool)
    (hs : axisGerm s.2.val (splitRight T s) x d)
    (ht : axisGerm t.2.val (splitRight T t) x d) : s = t := by
  cases d
  · let z := (max s.2.val t.2.val + x) / 2
    have hm : max s.2.val t.2.val < x := max_lt_iff.mpr ⟨hs.1, ht.1⟩
    have hl : max s.2.val t.2.val ≤ z := by dsimp [z]; linarith
    have hr : z < x := by dsimp [z]; linarith
    exact split_at_unique T s t hc z
      ⟨(le_max_left _ _).trans hl, hr.trans_le hs.2⟩
      ⟨(le_max_right _ _).trans hl, hr.trans_le ht.2⟩
  · exact split_at_unique T s t hc x hs ht

/-- Incidence of a horizontal side at a corner is equivalent to its inward germ in the cut. -/
theorem splitSide_eq_iff_corner_germ (i : Fin n) (d e : Bool) (s : SplitComponent T) :
    splitSide T (i, inwardSide e) = s ↔
      (T.cornerPoint (i, (d,e))).2 = (segmentData T s.1).2.2 ∧
      axisGerm s.2.val (splitRight T s) (T.cornerPoint (i, (d,e))).1 d := by
  let j : SideIndex n := (i, inwardSide e)
  let p := T.cornerPoint (i, (d,e))
  have hp : p ∈ sideSet T j := corner_mem_inwardSide T i d e
  have hg := corner_inward_germ T i d e
  have hs := splitSide_spec T j
  have hps := sideSet_subset_splitSupport T j hp
  have hgs : axisGerm (splitSide T j).2.val (splitRight T (splitSide T j)) p.1 d :=
    axisGerm_mono hs.2.1 hs.2.2 hg
  change splitSide T j = s ↔ p.2 = _ ∧ axisGerm _ _ p.1 d
  constructor
  · intro he
    rw [← he]
    exact ⟨hps.2, hgs⟩
  · intro h
    have hpt : p ∈ splitSupport T s := ⟨axisGerm_closed h.2, h.1⟩
    have hc : (splitSide T j).1 = s.1 := by
      by_contra hn
      exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn)
        (splitSupport_subset T _ hps) (splitSupport_subset T _ hpt)
    exact split_eq_of_same_germ T _ _ hc p.1 d hgs h.2

/-- The analogous test for an unscinded component. -/
theorem sideComponent_eq_iff_corner_germ (i : Fin n) (d e : Bool) (c : HComponent T) :
    sideComponent T (i, inwardSide e) = c ↔
      (T.cornerPoint (i, (d,e))).2 = (segmentData T c).2.2 ∧
      axisGerm (segmentData T c).1 (segmentData T c).2.1 (T.cornerPoint (i, (d,e))).1 d := by
  let j : SideIndex n := (i, inwardSide e)
  let p := T.cornerPoint (i, (d,e))
  have hp : p ∈ sideSet T j := corner_mem_inwardSide T i d e
  have hps := sideSet_subset_support T j hp
  have hb := side_segment_bounds T j
  have hg := axisGerm_mono hb.1 hb.2.1 (corner_inward_germ T i d e)
  change sideComponent T j = c ↔ p.2 = _ ∧ axisGerm _ _ p.1 d
  constructor
  · intro he
    rw [← he]
    exact ⟨(componentPotential_spec T (sideComponent T j) (p := p) hps).trans
      (segmentData_height T (sideComponent T j)).symm, hg⟩
  · intro h
    have hpc : p ∈ support T c := by
      rw [(segmentData_spec T c).2]
      exact ⟨axisGerm_closed h.2, h.1⟩
    by_contra hn
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn) hps hpc

/-- A germ of the split interval is a ray of the tiling. -/
theorem split_germ_ray (s : SplitComponent T) (x : ℝ) (d : Bool)
    (h : axisGerm s.2.val (splitRight T s) x d) :
    RayPresent T (x, (segmentData T s.1).2.2) d := by
  have hp : (x, (segmentData T s.1).2.2) ∈ splitSupport T s := ⟨axisGerm_closed h, rfl⟩
  have hz := segmentData_spec T s.1
  exact (rayPresent_iff_germ_at_support T s.1 _ _ _ hz.1 hz.2 _
    (splitSupport_subset T s hp) d).mpr
    (axisGerm_mono (splitStarts_bounds T s.1 s.2.property).1
      (splitStops_bounds T s.1 (splitRight_spec T s).1).2 h)

/-- A germ of a closed interval is a ray of the tiling. -/
theorem closed_germ_ray (c : HComponent T) (x : ℝ) (d : Bool)
    (h : axisGerm (segmentData T c).1 (segmentData T c).2.1 x d) :
    RayPresent T (x, (segmentData T c).2.2) d := by
  have hz := segmentData_spec T c
  have hp : (x, (segmentData T c).2.2) ∈ support T c := by
    rw [hz.2]
    exact ⟨axisGerm_closed h, rfl⟩
  exact (rayPresent_iff_germ_at_support T c _ _ _ hz.1 hz.2 _ hp d).mpr h

/-- The intersection coordinates of a horizontal cut and a vertical component. -/
noncomputable def cutIntersection (s : SplitComponent T) (c : HComponent T.transpose) : ℝ × ℝ :=
  ((segmentData T.transpose c).2.2, (segmentData T s.1).2.2)

/-- A tile contributes at the pair of cuts exactly at their intersection and inward germs. -/
theorem corner_pair_iff (s : SplitComponent T) (c : HComponent T.transpose)
    (i : Fin n) (d e : Bool) :
    (splitSide T (i, inwardSide e) = s ∧ sideComponent T.transpose (i, inwardSide d) = c) ↔
      T.cornerPoint (i,(d,e)) = cutIntersection T s c ∧
      axisGerm s.2.val (splitRight T s) (cutIntersection T s c).1 d ∧
      axisGerm (segmentData T.transpose c).1 (segmentData T.transpose c).2.1
        (cutIntersection T s c).2 e := by
  rw [splitSide_eq_iff_corner_germ T, sideComponent_eq_iff_corner_germ T.transpose]
  change ((T.cornerPoint (i,(d,e))).2 = (cutIntersection T s c).2 ∧
      axisGerm s.2.val (splitRight T s) (T.cornerPoint (i,(d,e))).1 d) ∧
    ((T.cornerPoint (i,(d,e))).1 = (cutIntersection T s c).1 ∧
      axisGerm (segmentData T.transpose c).1 (segmentData T.transpose c).2.1
        (T.cornerPoint (i,(d,e))).2 e) ↔ _
  constructor
  · intro h
    have he := Prod.ext h.2.1 h.1.1
    refine ⟨he, ?_⟩
    rw [← he]
    exact ⟨h.1.2, h.2.2⟩
  · rintro ⟨he, hd, he'⟩
    rw [he]
    exact ⟨⟨rfl, hd⟩, rfl, he'⟩

/-- For each pair of present inward germs there is exactly one contributing tile. -/
theorem existsUnique_corner_pair (s : SplitComponent T) (c : HComponent T.transpose)
    (d e : Bool) (hd : axisGerm s.2.val (splitRight T s) (cutIntersection T s c).1 d)
    (he : axisGerm (segmentData T.transpose c).1 (segmentData T.transpose c).2.1
      (cutIntersection T s c).2 e) :
    ∃! i : Fin n, splitSide T (i, inwardSide e) = s ∧
      sideComponent T.transpose (i, inwardSide d) = c := by
  let p := cutIntersection T s c
  have hh : RayPresent T p d := split_germ_ray T s p.1 d hd
  have hv : T.VerticalRayPresent p e := closed_germ_ray T.transpose c p.2 e he
  obtain ⟨i, hi, hu⟩ := T.existsUnique_quadrant_tile p (d,e)
    ⟨T.horizontalRay_admissible p d hh, T.verticalRay_admissible p e hv⟩
  have hm := (T.mem_cornerFiber_iff_rays p i d e).mpr ⟨hi, hh, hv⟩
  have hp : T.cornerPoint (i,(d,e)) = p := (Finset.mem_filter.mp hm).2
  refine ⟨i, (corner_pair_iff T s c i d e).mpr ⟨hp, hd, he⟩, ?_⟩
  intro j hj
  have hjp : T.cornerPoint (j,(d,e)) = p := ((corner_pair_iff T s c j d e).mp hj).1
  apply hu j
  rw [← hjp]
  exact ((T.tile j).occupies_localCorner_iff (d,e) (d,e)).mpr rfl

/-- The unsigned corner count for fixed signs is the product of two germ indicators. -/
theorem corner_pair_sum (s : SplitComponent T) (c : HComponent T.transpose) (d e : Bool) :
    (∑ i : Fin n, (if splitSide T (i,inwardSide e) = s then (1 : ℤ) else 0) *
      (if sideComponent T.transpose (i,inwardSide d) = c then (1 : ℤ) else 0)) =
      (if axisGerm s.2.val (splitRight T s) (cutIntersection T s c).1 d then 1 else 0) *
      (if axisGerm (segmentData T.transpose c).1 (segmentData T.transpose c).2.1
        (cutIntersection T s c).2 e then 1 else 0) := by
  classical
  by_cases hd : axisGerm s.2.val (splitRight T s) (cutIntersection T s c).1 d <;>
    by_cases he : axisGerm (segmentData T.transpose c).1 (segmentData T.transpose c).2.1
      (cutIntersection T s c).2 e
  · obtain ⟨i, hi, hu⟩ := existsUnique_corner_pair T s c d e hd he
    rw [Finset.sum_eq_single i]
    · simp [hi.1, hi.2, hd, he]
    · intro j _ hj
      by_cases h : splitSide T (j,inwardSide e) = s
      · have hn : sideComponent T.transpose (j,inwardSide d) ≠ c :=
          fun hc => hj (hu j ⟨h,hc⟩)
        simp [h, hn]
      · simp [h]
    · simp
  all_goals
    have hz (i : Fin n) : ¬ (splitSide T (i,inwardSide e) = s ∧
        sideComponent T.transpose (i,inwardSide d) = c) := by
      intro h
      have hh := (corner_pair_iff T s c i d e).mp h
      first | exact hd hh.2.1 | exact he hh.2.2
    have hsum : (∑ i : Fin n, (if splitSide T (i,inwardSide e) = s then (1 : ℤ) else 0) *
        (if sideComponent T.transpose (i,inwardSide d) = c then (1 : ℤ) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : splitSide T (i,inwardSide e) = s
      · have hn : sideComponent T.transpose (i,inwardSide d) ≠ c := fun hc => hz i ⟨h,hc⟩
        simp [h, hn]
      · simp [h]
    rw [hsum]
    simp [hd, he]

/-- Signed contribution of a single interval, positive at its right endpoint. -/
noncomputable def germWeight (a b x : ℝ) : ℤ :=
  (if axisGerm a b x false then 1 else 0) - (if axisGerm a b x true then 1 else 0)

theorem germWeight_eq (a b x : ℝ) (hab : a < b) :
    germWeight a b x = (if x = b then 1 else 0) - (if x = a then 1 else 0) := by
  classical
  by_cases ha : x = a
  · subst x
    have h1 : ¬ axisGerm a b a false := fun h => (lt_irrefl a) h.1
    have h2 : axisGerm a b a true := ⟨le_rfl, hab⟩
    rw [germWeight, ite_eq_right h1, ite_eq_left h2, ite_eq_right hab.ne, ite_eq_left rfl]
  · by_cases hb : x = b
    · subst x
      have h1 : axisGerm a b b false := ⟨hab, le_rfl⟩
      have h2 : ¬ axisGerm a b b true := fun h => (lt_irrefl b) h.2
      rw [germWeight, ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl, ite_eq_right ha]
    · by_cases h : a < x ∧ x < b
      · have h1 : axisGerm a b x false := ⟨h.1, h.2.le⟩
        have h2 : axisGerm a b x true := ⟨h.1.le, h.2⟩
        simp only [germWeight, ite_eq_left h1, ite_eq_left h2, ite_eq_right hb, ite_eq_right ha, sub_self]
      · have h1 : ¬ axisGerm a b x false :=
          fun hh => h ⟨hh.1, lt_of_le_of_ne hh.2 hb⟩
        have h2 : ¬ axisGerm a b x true :=
          fun hh => h ⟨lt_of_le_of_ne hh.1 (fun he => ha he.symm), hh.2⟩
        rw [germWeight, ite_eq_right h1, ite_eq_right h2, ite_eq_right hb, ite_eq_right ha]


/-- The signed incidence product factors into two local interval weights. -/
theorem split_incidence_product (s : SplitComponent T) (c : HComponent T.transpose) :
    ((splitNetwork T).incidence ℤ * ((componentNetwork T.transpose).incidence ℤ)ᵀ) s c =
      germWeight s.2.val (splitRight T s) (cutIntersection T s c).1 *
      germWeight (segmentData T.transpose c).1 (segmentData T.transpose c).2.1
        (cutIntersection T s c).2 := by
  classical
  rw [Matrix.mul_apply]
  let f (i : Fin n) (d e : Bool) : ℤ :=
    (if splitSide T (i,inwardSide e) = s then 1 else 0) *
      (if sideComponent T.transpose (i,inwardSide d) = c then 1 else 0)
  have hf : (∑ i : Fin n, (splitNetwork T).incidence ℤ s i *
      (((componentNetwork T.transpose).incidence ℤ)ᵀ) i c) =
      ∑ i : Fin n, (f i false false - f i true false - f i false true + f i true true) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.transpose_apply, Network.incidence, Matrix.of_apply,
      splitNetwork, componentNetwork]
    dsimp [f, inwardSide]
    by_cases hu : splitSide T (i, HorizontalSide.upper) = s <;>
      by_cases hl : splitSide T (i, HorizontalSide.lower) = s <;>
      by_cases vu : sideComponent T.transpose (i, HorizontalSide.upper) = c <;>
      by_cases vl : sideComponent T.transpose (i, HorizontalSide.lower) = c <;>
      simp [*]
  rw [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  dsimp only [f]
  rw [corner_pair_sum T s c false false, corner_pair_sum T s c true false,
    corner_pair_sum T s c false true, corner_pair_sum T s c true true]
  unfold germWeight
  ring

/-- The ends of a split interval are old endpoints or genuine crossings. -/
theorem split_endpoint_old_or_crossing (s : SplitComponent T) (x : ℝ)
    (hx : x = s.2.val ∨ x = splitRight T s) :
    x = (segmentData T s.1).1 ∨ x = (segmentData T s.1).2.1 ∨
      (x, (segmentData T s.1).2.2) ∈ T.crossingPoints := by
  classical
  rcases hx with h | h
  · subst x
    rcases Finset.mem_insert.mp s.2.property with ha | hc
    · exact Or.inl ha
    · exact Or.inr (Or.inr ((mem_crossingAbscissae_iff T s.1 _).mp hc).1)
  · subst x
    rcases Finset.mem_insert.mp (splitRight_spec T s).1 with hb | hc
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ((mem_crossingAbscissae_iff T s.1 _).mp hc).1)

/-- A closed support at either outer height must be the corresponding pole. -/
theorem component_eq_pole_of_height (c : HComponent T)
    (h : (segmentData T c).2.2 = 0 ∨ (segmentData T c).2.2 = H) :
    c = bottomPole T ∨ c = topPole T := by
  have hp := endpointPoint_mem_support T (c,true)
  have hr := split_original_support_mem_rectangle T c hp
  rcases h with h | h
  · left
    by_contra hn
    have hb : endpointPoint T (c,true) ∈ support T (bottomPole T) := by
      rw [support_bottomPole T]
      exact ⟨⟨hr.1, hr.2.1⟩, h⟩
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn) hp hb
  · right
    by_contra hn
    have hb : endpointPoint T (c,true) ∈ support T (topPole T) := by
      rw [support_topPole T]
      exact ⟨⟨hr.1, hr.2.1⟩, h⟩
    exact Set.disjoint_left.mp (componentUnion_disjoint (sideSet T) hn) hp hb

/-- The two endpoints of a closed nondegenerate interval have one inward sign. -/
theorem closed_endpoint_ray_card (c : HComponent T) (x : ℝ)
    (hx : x = (segmentData T c).1 ∨ x = (segmentData T c).2.1) :
    (T.horizontalRaySigns (x,(segmentData T c).2.2)).card = 1 := by
  classical
  obtain ⟨d,hd⟩ : ∃ d : Bool, x = axisCorner (segmentData T c).1 (segmentData T c).2.1 d := by
    rcases hx with hx | hx
    · exact ⟨true,hx⟩
    · exact ⟨false,hx⟩
  have hp : (x,(segmentData T c).2.2) = endpointPoint T (c,d) := Prod.ext hd rfl
  rw [hp]
  have hs : T.horizontalRaySigns (endpointPoint T (c,d)) = {d} := by
    ext e
    rw [T.mem_horizontalRaySigns, endpointPoint_ray_iff, Finset.mem_singleton]
  rw [hs, Finset.card_singleton]

/-- A split horizontal endpoint and a vertical endpoint can meet only at an outer corner. -/
theorem split_endpoint_pair_polar (s : SplitComponent T) (c : HComponent T.transpose)
    (hx : (cutIntersection T s c).1 = s.2.val ∨ (cutIntersection T s c).1 = splitRight T s)
    (hy : (cutIntersection T s c).2 = (segmentData T.transpose c).1 ∨
      (cutIntersection T s c).2 = (segmentData T.transpose c).2.1) :
    (s = splitBottom T ∨ s = splitTop T) ∧ (c = bottomPole T.transpose ∨ c = topPole T.transpose) := by
  classical
  let p := cutIntersection T s c
  have hv : (T.verticalRaySigns p).card = 1 := by
    rw [T.verticalRaySigns_eq_transpose]
    exact closed_endpoint_ray_card T.transpose c p.2 hy
  have hx' := split_endpoint_old_or_crossing T s p.1 hx
  have hor : p.1 = (segmentData T s.1).1 ∨ p.1 = (segmentData T s.1).2.1 := by
    rcases hx' with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have hcross : p ∈ T.crossingPoints := h
      rw [(T.crossing_raySigns hcross).2] at hv
      simp at hv
  have hh : (T.horizontalRaySigns p).card = 1 := closed_endpoint_ray_card T s.1 p.1 hor
  have hm := T.card_cornerFiber_eq_ray_product p
  rw [hh,hv] at hm
  have hp : p ∈ T.cornerPoints := (T.mem_cornerPoints_iff_pos p).mpr (by omega)
  have ha := T.junction_counts hp
  have hcard : (admissibleQuadrants W H p).card = 1 := by omega
  obtain ⟨q,hq⟩ := exists_rectangleCorner_of_admissible_card_one T.width_pos T.height_pos
    (T.cornerPoints_mem_rectangle hp) hcard
  rcases q with ⟨d,e⟩
  have hpy : p.2 = 0 ∨ p.2 = H := by
    rw [← hq]
    cases e <;> simp [rectangleCorner,axisCorner]
  have hpx : p.1 = 0 ∨ p.1 = W := by
    rw [← hq]
    cases d <;> simp [rectangleCorner,axisCorner]
  have hpot : p.2 = splitPotential T s := segmentData_height T s.1
  constructor
  · rcases hpy with hy0 | hyH
    · exact Or.inl (split_eq_bottom_of_height T s (hpot.symm.trans hy0))
    · exact Or.inr (split_eq_top_of_height T s (hpot.symm.trans hyH))
  · exact component_eq_pole_of_height T.transpose c hpx

/-- Segment coordinates of a full boundary support. -/
theorem segmentData_full_bounds (c : HComponent T) (y : ℝ)
    (hc : support T c = Icc (0 : ℝ) W ×ˢ ({y} : Set ℝ)) :
    (segmentData T c).1 = 0 ∧ (segmentData T c).2.1 = W ∧ (segmentData T c).2.2 = y := by
  have hl := endpointPoint_mem_support T (c,true)
  have hr := endpointPoint_mem_support T (c,false)
  rw [hc] at hl hr
  have h0 : ((0:ℝ),y) ∈ support T c := by rw [hc]; exact ⟨⟨le_rfl,T.width_pos.le⟩,rfl⟩
  have hW : (W,y) ∈ support T c := by rw [hc]; exact ⟨⟨T.width_pos.le,le_rfl⟩,rfl⟩
  rw [(segmentData_spec T c).2] at h0 hW
  have hla : 0 ≤ (segmentData T c).1 := hl.1.1
  have hrb : (segmentData T c).2.1 ≤ W := hr.1.2
  exact ⟨le_antisymm h0.1.1 hla, le_antisymm hrb hW.1.2, hl.2⟩

/-- A boundary cut is unscinded and has the full horizontal width. -/
theorem splitPole_bounds (s : SplitComponent T) (h : s = splitBottom T ∨ s = splitTop T) :
    s.2.val = 0 ∧ splitRight T s = W := by
  classical
  have hc : support T s.1 = Icc (0:ℝ) W ×ˢ ({(segmentData T s.1).2.2} : Set ℝ) := by
    rcases h with h | h
    · subst s
      have hy := segmentData_height T (bottomPole T)
      rw [componentPotential_bottom T] at hy
      change support T (bottomPole T) = Icc (0:ℝ) W ×ˢ ({(segmentData T (bottomPole T)).2.2} : Set ℝ)
      rw [hy, support_bottomPole T]
    · subst s
      have hy := segmentData_height T (topPole T)
      rw [componentPotential_top T] at hy
      change support T (topPole T) = Icc (0:ℝ) W ×ˢ ({(segmentData T (topPole T)).2.2} : Set ℝ)
      rw [hy, support_topPole T]
  have hb := segmentData_full_bounds T s.1 _ hc
  have hy : (segmentData T s.1).2.2 = 0 ∨ (segmentData T s.1).2.2 = H := by
    rcases h with h | h
    · left
      exact (segmentData_height T s.1).trans ((congrArg (splitPotential T) h).trans (splitPotential_bottom T))
    · right
      exact (segmentData_height T s.1).trans ((congrArg (splitPotential T) h).trans (splitPotential_top T))
  have hn := crossingAbscissae_eq_empty_of_boundary_height T s.1 hy
  have hs := s.2.property
  change s.2.val ∈ insert (segmentData T s.1).1 (crossingAbscissae T s.1) at hs
  have ht := (splitRight_spec T s).1
  change splitRight T s ∈ insert (segmentData T s.1).2.1 (crossingAbscissae T s.1) at ht
  rw [hn] at hs ht
  have hl : s.2.val = (segmentData T s.1).1 := by simpa using hs
  have hr : splitRight T s = (segmentData T s.1).2.1 := by simpa using ht
  exact ⟨hl.trans hb.1, hr.trans hb.2.1⟩

/-- Signed pole indicator. -/
noncomputable def poleWeight {V : Type*} (a b z : V) : ℤ :=
  (if a = z then 1 else 0) - (if b = z then 1 else 0)

/-- A nonzero interval weight must occur at an endpoint. -/
theorem endpoint_of_germWeight_ne_zero (a b x : ℝ) (hab : a < b)
    (h : germWeight a b x ≠ 0) : x = a ∨ x = b := by
  by_contra hn
  apply h
  simp only [germWeight_eq a b x hab, ite_eq_right (not_or.mp hn).2, ite_eq_right (not_or.mp hn).1, sub_self]

/-- Before completion the incidence product has only the four polar entries. -/
theorem split_incidence_boundary (s : SplitComponent T) (c : HComponent T.transpose) :
    ((splitNetwork T).incidence ℤ * ((componentNetwork T.transpose).incidence ℤ)ᵀ) s c =
      poleWeight (splitTop T) (splitBottom T) s *
      poleWeight (topPole T.transpose) (bottomPole T.transpose) c := by
  classical
  rw [split_incidence_product T]
  by_cases hs : s = splitBottom T ∨ s = splitTop T
  · by_cases hc : c = bottomPole T.transpose ∨ c = topPole T.transpose
    · have hb := splitPole_bounds T s hs
      have hv : (segmentData T.transpose c).1 = 0 ∧ (segmentData T.transpose c).2.1 = H := by
        rcases hc with h | h
        · subst c
          exact ⟨(segmentData_full_bounds T.transpose _ 0 (support_bottomPole T.transpose)).1,
            (segmentData_full_bounds T.transpose _ 0 (support_bottomPole T.transpose)).2.1⟩
        · subst c
          exact ⟨(segmentData_full_bounds T.transpose _ W (support_topPole T.transpose)).1,
            (segmentData_full_bounds T.transpose _ W (support_topPole T.transpose)).2.1⟩
      rw [hb.1,hb.2,hv.1,hv.2,germWeight_eq _ _ _ T.width_pos,germWeight_eq _ _ _ T.height_pos]
      have hy : (cutIntersection T s c).2 = splitPotential T s := segmentData_height T s.1
      have hx : (cutIntersection T s c).1 = componentPotential T.transpose c := segmentData_height T.transpose c
      rw [hy,hx]
      rcases hs with hs | hs <;> rcases hc with hc | hc <;> rw [hs,hc] <;>
        norm_num [poleWeight, splitPotential_bottom, splitPotential_top, componentPotential_bottom,
          componentPotential_top, splitTop_ne_splitBottom, (splitTop_ne_splitBottom T).symm,
          topPole_ne_bottomPole, (topPole_ne_bottomPole T.transpose).symm,
          T.width_pos.ne, T.width_pos.ne', T.height_pos.ne, T.height_pos.ne']
    · have hz : poleWeight (topPole T.transpose) (bottomPole T.transpose) c = 0 := by
        have ht : topPole T.transpose ≠ c := fun h => hc (Or.inr h.symm)
        have hb : bottomPole T.transpose ≠ c := fun h => hc (Or.inl h.symm)
        simp [poleWeight,ht,hb]
      rw [hz,mul_zero]
      by_contra hn
      have hx := endpoint_of_germWeight_ne_zero s.2.val (splitRight T s) (cutIntersection T s c).1 (splitRight_spec T s).2
        (fun h => hn (by rw [h,zero_mul]))
      have hy := endpoint_of_germWeight_ne_zero (segmentData T.transpose c).1 (segmentData T.transpose c).2.1 (cutIntersection T s c).2 (segmentData_spec T.transpose c).1
        (fun h => hn (by rw [h,mul_zero]))
      exact hc (split_endpoint_pair_polar T s c hx hy).2
  · have hz : poleWeight (splitTop T) (splitBottom T) s = 0 := by
      have ht : splitTop T ≠ s := fun h => hs (Or.inr h.symm)
      have hb : splitBottom T ≠ s := fun h => hs (Or.inl h.symm)
      simp [poleWeight,ht,hb]
    rw [hz,zero_mul]
    by_contra hn
    have hx := endpoint_of_germWeight_ne_zero s.2.val (splitRight T s) (cutIntersection T s c).1 (splitRight_spec T s).2
      (fun h => hn (by rw [h,zero_mul]))
    have hy := endpoint_of_germWeight_ne_zero (segmentData T.transpose c).1 (segmentData T.transpose c).2.1 (cutIntersection T s c).2 (segmentData_spec T.transpose c).1
      (fun h => hn (by rw [h,mul_zero]))
    exact hs (split_endpoint_pair_polar T s c hx hy).1

end HorizontalSides

#print axioms HorizontalSides.inwardSide
#print axioms HorizontalSides.corner_mem_inwardSide
#print axioms HorizontalSides.corner_inward_germ
#print axioms HorizontalSides.axisGerm_mono
#print axioms HorizontalSides.split_eq_of_same_germ
#print axioms HorizontalSides.splitSide_eq_iff_corner_germ
#print axioms HorizontalSides.sideComponent_eq_iff_corner_germ
#print axioms HorizontalSides.split_germ_ray
#print axioms HorizontalSides.closed_germ_ray
#print axioms HorizontalSides.cutIntersection
#print axioms HorizontalSides.corner_pair_iff
#print axioms HorizontalSides.existsUnique_corner_pair
#print axioms HorizontalSides.corner_pair_sum
#print axioms HorizontalSides.germWeight
#print axioms HorizontalSides.germWeight_eq
#print axioms HorizontalSides.split_incidence_product
#print axioms HorizontalSides.split_endpoint_old_or_crossing
#print axioms HorizontalSides.component_eq_pole_of_height
#print axioms HorizontalSides.closed_endpoint_ray_card
#print axioms HorizontalSides.split_endpoint_pair_polar
#print axioms HorizontalSides.segmentData_full_bounds
#print axioms HorizontalSides.splitPole_bounds
#print axioms HorizontalSides.poleWeight
#print axioms HorizontalSides.endpoint_of_germWeight_ne_zero
#print axioms HorizontalSides.split_incidence_boundary

end Theorie.Pavages
