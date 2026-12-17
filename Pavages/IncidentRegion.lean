import Pavages.IncidentSections
import Mathlib.Order.Interval.Set.Infinite

/-! # Geometry of the region incident to a set of horizontal components -/
open Set Theorie.Reseaux Theorie.Topologie Relation
namespace Theorie.Pavages.HorizontalSides

variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

theorem incidentRegion_isCompact (C : Set (HComponent T)) :
    IsCompact (incidentRegion T C) := by
  unfold incidentRegion
  apply isCompact_iUnion
  intro i
  have he : (T.tile i.val).carrier =
      Icc (T.tile i.val).x ((T.tile i.val).x + (T.tile i.val).side) ×ˢ
        Icc (T.tile i.val).y ((T.tile i.val).y + (T.tile i.val).side) := by
    ext p
    simp only [Square.carrier, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]; tauto
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

/-- There are regular abscissae in every nonempty open interval. -/
theorem exists_regular_abscissa_between {l r : ℝ} (hlr : l < r) :
    ∃ x ∈ Ioo l r, T.IsRegularAbscissa x := by
  let E : Set ℝ := Set.range (fun i : Fin n => (T.tile i).x) ∪
    Set.range (fun i : Fin n => (T.tile i).x + (T.tile i).side)
  have hf : E.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨x, hx, hn⟩ := (Set.Ioo_infinite hlr).exists_notMem_finite hf
  refine ⟨x, hx, fun i => ⟨?_, ?_⟩⟩
  · intro he
    exact hn (Or.inl ⟨i, he.symm⟩)
  · intro he
    exact hn (Or.inr ⟨i, he.symm⟩)

/-- Full sections extend to critical abscissae by closedness. -/
theorem incident_section_full_all {C : Set (HComponent T)} {a b : HComponent T}
    (hab : componentPotential T a < componentPotential T b)
    (hB : vertexBoundary (componentSupportGraph T) C ⊆ ({a, b} : Set (HComponent T)))
    (hC : ∀ c ∈ C, componentPotential T a < componentPotential T c ∧
      componentPotential T c < componentPotential T b)
    {x z : ℝ} (hz : (x, z) ∈ incidentRegion T C)
    {y : ℝ} (hy : y ∈ Icc (componentPotential T a) (componentPotential T b)) :
    (x, y) ∈ incidentRegion T C := by
  obtain ⟨i, hi, hzi⟩ := (mem_incidentRegion T).mp hz
  change (T.tile i).x ≤ x ∧ x ≤ (T.tile i).x + (T.tile i).side ∧
    (T.tile i).y ≤ z ∧ z ≤ (T.tile i).y + (T.tile i).side at hzi
  let X : Set ℝ := {t | (t, y) ∈ incidentRegion T C}
  have hc : Continuous (fun t : ℝ => (t, y)) := by fun_prop
  have hX : IsClosed X := (incidentRegion_isCompact T C).isClosed.preimage hc
  have hcl : x ∈ closure X := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let l := max (T.tile i).x (x - ε)
    let r := min ((T.tile i).x + (T.tile i).side) (x + ε)
    have hlr : l < r := by
      dsimp [l, r]
      apply max_lt_iff.mpr
      constructor <;> apply lt_min <;> linarith [(T.tile i).side_pos, hzi.1, hzi.2.1]
    obtain ⟨t, ht, hreg⟩ := exists_regular_abscissa_between T hlr
    have hl : max (T.tile i).x (x - ε) < t := ht.1
    have hr : t < min ((T.tile i).x + (T.tile i).side) (x + ε) := ht.2
    have htz : (t, z) ∈ incidentRegion T C :=
      (mem_incidentRegion T).mpr ⟨i, hi, ((le_max_left _ _).trans hl.le),
        hr.le.trans (min_le_left _ _), hzi.2.2.1, hzi.2.2.2⟩
    refine ⟨t, incident_section_full T hab hB hC hreg htz hy, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hleft := (le_max_right (T.tile i).x (x - ε)).trans_lt hl
    have hright := hr.trans_le (min_le_right ((T.tile i).x + (T.tile i).side) (x + ε))
    exact ⟨by linarith, by linarith⟩
  rw [hX.closure_eq] at hcl
  exact hcl

/-- The selected region is a product of its horizontal projection and the band. -/
theorem incidentRegion_eq_product {C : Set (HComponent T)} {a b : HComponent T}
    (hab : componentPotential T a < componentPotential T b)
    (hB : vertexBoundary (componentSupportGraph T) C ⊆ ({a, b} : Set (HComponent T)))
    (hC : ∀ c ∈ C, componentPotential T a < componentPotential T c ∧
      componentPotential T c < componentPotential T b) :
    incidentRegion T C = (Prod.fst '' incidentRegion T C) ×ˢ
      Icc (componentPotential T a) (componentPotential T b) := by
  ext p
  rcases p with ⟨x,y⟩
  constructor
  · intro hp
    obtain ⟨i, hi, hpi⟩ := (mem_incidentRegion T).mp hp
    have hb := incident_tile_band T hab hB hC hi
    exact ⟨⟨(x,y), hp, rfl⟩, hb.1.trans hpi.2.2.1, hpi.2.2.2.trans hb.2⟩
  · intro hp
    obtain ⟨⟨t,z⟩, ht, he⟩ := hp.1
    change t = x at he
    subst t
    exact incident_section_full_all T hab hB hC ht hp.2

/-- The entire support of a selected component is in the incident region. -/
theorem support_subset_incidentRegion {C : Set (HComponent T)} {c : HComponent T}
    (hc : c ∈ C) : support T c ⊆ incidentRegion T C := by
  intro p hp
  obtain ⟨j, hj, hjp⟩ := (mem_componentUnion (sideSet T) c p).mp hp
  have he : sideComponent T j = c := hj
  refine (mem_incidentRegion T).mpr ⟨j.1, ?_, side_subset_tile T j hjp⟩
  rcases j with ⟨i,k⟩
  cases k with
  | lower =>
    right
    change sideComponent T (i, .lower) ∈ C
    rw [he]
    exact hc
  | upper =>
    left
    change sideComponent T (i, .upper) ∈ C
    rw [he]
    exact hc

/-- All tiles incident to a single component form a connected region. -/
theorem incidentRegion_singleton_connected (c : HComponent T) :
    IsConnected (incidentRegion T ({c} : Set (HComponent T))) := by
  let A := incidentTiles T ({c} : Set (HComponent T))
  let F : A → Set (ℝ × ℝ) := fun i => support T c ∪ (T.tile i.val).carrier
  have hs : IsConnected (support T c) :=
    componentUnion_isConnected (sideSet T) (side_connected T) c
  have hsub := support_subset_incidentRegion T (C := ({c} : Set (HComponent T)))
    (c := c) (by simp)
  obtain ⟨p,hp⟩ := hs.nonempty
  obtain ⟨i,hi,_⟩ := (mem_incidentRegion T).mp (hsub hp)
  let : Nonempty A := ⟨⟨i,hi⟩⟩
  have heq : (⋃ i : A, F i) = incidentRegion T ({c} : Set (HComponent T)) := by
    ext q
    constructor
    · intro hq
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hq
      change q ∈ support T c ∪ (T.tile j.val).carrier at hj
      rcases hj with hj | hj
      · exact hsub hj
      · exact (mem_incidentRegion T).mpr ⟨j.val,j.property,hj⟩
    · intro hq
      obtain ⟨j,hj,hjq⟩ := (mem_incidentRegion T).mp hq
      exact Set.mem_iUnion.mpr ⟨(⟨j,hj⟩ : A), Or.inr hjq⟩
  rw [← heq]
  apply IsConnected.iUnion_of_reflTransGen
  · intro j
    change IsConnected (support T c ∪ (T.tile j.val).carrier)
    have ht : IsConnected (T.tile j.val).carrier := by
      have he : (T.tile j.val).carrier =
          Icc (T.tile j.val).x ((T.tile j.val).x + (T.tile j.val).side) ×ˢ
            Icc (T.tile j.val).y ((T.tile j.val).y + (T.tile j.val).side) := by
        ext p
        simp only [Square.carrier, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]; tauto
      rw [he]
      exact (isConnected_Icc (by linarith [(T.tile j.val).side_pos])).prod
        (isConnected_Icc (by linarith [(T.tile j.val).side_pos]))
    have hj : (componentNetwork T).tail j.val = c ∨ (componentNetwork T).head j.val = c := by
      have hm := j.property
      change (componentNetwork T).tail j.val ∈ ({c} : Set (HComponent T)) ∨
        (componentNetwork T).head j.val ∈ ({c} : Set (HComponent T)) at hm
      simpa only [Set.mem_singleton_iff] using hm
    have hmeet : (support T c ∩ (T.tile j.val).carrier).Nonempty := by
      rcases hj with hj | hj
      · change sideComponent T (j.val, .upper) = c at hj
        obtain ⟨q,hq⟩ := (side_connected T (j.val, .upper)).nonempty
        refine ⟨q, ?_, side_subset_tile T _ hq⟩
        rw [← hj]
        exact sideSet_subset_support T _ hq
      · change sideComponent T (j.val, .lower) = c at hj
        obtain ⟨q,hq⟩ := (side_connected T (j.val, .lower)).nonempty
        refine ⟨q, ?_, side_subset_tile T _ hq⟩
        rw [← hj]
        exact sideSet_subset_support T _ hq
    exact IsConnected.union hmeet hs ht
  · intro j k
    exact ReflTransGen.single ⟨p, Or.inl hp, Or.inl hp⟩

/-- A connected induced graph of components has a connected incident region. -/
theorem incidentRegion_connected (C : Set (HComponent T))
    (hconn : ((componentSupportGraph T).induce C).Connected) :
    IsConnected (incidentRegion T C) := by
  let F : C → Set (ℝ × ℝ) := fun c => incidentRegion T ({c.val} : Set (HComponent T))
  let : Nonempty C := hconn.nonempty
  have heq : (⋃ c : C, F c) = incidentRegion T C := by
    ext p
    constructor
    · intro hp
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hp
      obtain ⟨i,hi,hip⟩ := (mem_incidentRegion T).mp hc
      refine (mem_incidentRegion T).mpr ⟨i, ?_, hip⟩
      change (componentNetwork T).tail i ∈ ({c.val} : Set (HComponent T)) ∨
        (componentNetwork T).head i ∈ ({c.val} : Set (HComponent T)) at hi
      simp only [Set.mem_singleton_iff] at hi
      rcases hi with hi | hi
      · exact Or.inl (by rw [hi]; exact c.property)
      · exact Or.inr (by rw [hi]; exact c.property)
    · intro hp
      obtain ⟨i,hi,hip⟩ := (mem_incidentRegion T).mp hp
      change (componentNetwork T).tail i ∈ C ∨ (componentNetwork T).head i ∈ C at hi
      rcases hi with hi | hi
      · refine Set.mem_iUnion.mpr ⟨(⟨(componentNetwork T).tail i,hi⟩ : C), ?_⟩
        exact (mem_incidentRegion T).mpr ⟨i, Or.inl rfl, hip⟩
      · refine Set.mem_iUnion.mpr ⟨(⟨(componentNetwork T).head i,hi⟩ : C), ?_⟩
        exact (mem_incidentRegion T).mpr ⟨i, Or.inr rfl, hip⟩
  rw [← heq]
  apply IsConnected.iUnion_of_reflTransGen (s := F)
    (fun c => incidentRegion_singleton_connected T c.val)
  intro c d
  have hpath := (SimpleGraph.reachable_iff_reflTransGen c d).mp (hconn c d)
  refine ReflTransGen.mono (r := ((componentSupportGraph T).induce C).Adj) ?_ c d hpath
  intro u v huv
  have hadj : (componentSupportGraph T).Adj u.val v.val := huv
  have hn := (componentSupportGraph_adj T).mp hadj
  rcases hn with ⟨i, htail, hhead⟩ | ⟨i, htail, hhead⟩
  · let p : ℝ × ℝ := ((T.tile i).x, (T.tile i).y)
    have hp : p ∈ (T.tile i).carrier := by
      exact ⟨le_rfl, by linarith [(T.tile i).side_pos], le_rfl,
        by linarith [(T.tile i).side_pos]⟩
    exact ⟨p, (mem_incidentRegion T).mpr ⟨i, Or.inl htail, hp⟩,
      (mem_incidentRegion T).mpr ⟨i, Or.inr hhead, hp⟩⟩
  · let p : ℝ × ℝ := ((T.tile i).x, (T.tile i).y)
    have hp : p ∈ (T.tile i).carrier := by
      exact ⟨le_rfl, by linarith [(T.tile i).side_pos], le_rfl,
        by linarith [(T.tile i).side_pos]⟩
    exact ⟨p, (mem_incidentRegion T).mpr ⟨i, Or.inr hhead, hp⟩,
      (mem_incidentRegion T).mpr ⟨i, Or.inl htail, hp⟩⟩

/-- A nonempty connected set with boundary at two extreme heights gives a
nondegenerate rectangle. Neither perfection nor planarity is required. -/
theorem incidentRegion_eq_rectangle {C : Set (HComponent T)} {a b : HComponent T}
    (hconn : ((componentSupportGraph T).induce C).Connected)
    (hab : componentPotential T a < componentPotential T b)
    (hB : vertexBoundary (componentSupportGraph T) C ⊆ ({a, b} : Set (HComponent T)))
    (hC : ∀ c ∈ C, componentPotential T a < componentPotential T c ∧
      componentPotential T c < componentPotential T b) :
    ∃ l r : ℝ, l < r ∧ incidentRegion T C =
      Icc l r ×ˢ Icc (componentPotential T a) (componentPotential T b) := by
  let A : Set ℝ := Prod.fst '' incidentRegion T C
  have hu := incidentRegion_connected T C hconn
  have hc : IsConnected A := hu.image Prod.fst continuous_fst.continuousOn
  have hk : IsCompact A := (incidentRegion_isCompact T C).image continuous_fst
  have hA : A = Icc (sInf A) (sSup A) :=
    eq_Icc_csInf_csSup_of_connected_bdd_closed hc hk.bddBelow hk.bddAbove hk.isClosed
  obtain ⟨p,hp⟩ := hu.nonempty
  obtain ⟨i,hi,_⟩ := (mem_incidentRegion T).mp hp
  have hleft : ((T.tile i).x, (T.tile i).y) ∈ incidentRegion T C := by
    apply (mem_incidentRegion T).mpr
    exact ⟨i, hi, le_rfl, by linarith [(T.tile i).side_pos], le_rfl,
      by linarith [(T.tile i).side_pos]⟩
  have hright : ((T.tile i).x + (T.tile i).side, (T.tile i).y) ∈ incidentRegion T C := by
    apply (mem_incidentRegion T).mpr
    exact ⟨i, hi, by linarith [(T.tile i).side_pos], le_rfl, le_rfl,
      by linarith [(T.tile i).side_pos]⟩
  have hl : (T.tile i).x ∈ A := ⟨_, hleft, rfl⟩
  have hr : (T.tile i).x + (T.tile i).side ∈ A := ⟨_, hright, rfl⟩
  rw [hA] at hl hr
  refine ⟨sInf A, sSup A, ?_, ?_⟩
  · linarith [hl.1, hr.2, (T.tile i).side_pos]
  · exact (incidentRegion_eq_product T hab hB hC).trans
      (congrArg (fun s : Set ℝ => s ×ˢ Icc (componentPotential T a) (componentPotential T b)) hA)

/-- Main two-boundary theorem, in the form needed for vertex separators. -/
theorem incidentRegion_rectangular_of_small_boundary (C : Set (HComponent T))
    (hn : C.Nonempty) (hconn : ((componentSupportGraph T).induce C).Connected)
    (ht : topPole T ∉ C) (hb : bottomPole T ∉ C)
    (S : Finset (HComponent T)) (hS : S.card ≤ 2)
    (hB : vertexBoundary (componentSupportGraph T) C ⊆ (S : Set (HComponent T))) :
    ∃ a b : HComponent T, ∃ l r : ℝ,
      componentPotential T a < componentPotential T b ∧ l < r ∧
      vertexBoundary (componentSupportGraph T) C = ({a, b} : Set (HComponent T)) ∧
      incidentRegion T C = Icc l r ×ˢ Icc (componentPotential T a) (componentPotential T b) := by
  obtain ⟨a,b,hab,he,_,hC⟩ := component_boundary_eq_pair T C hn ht hb S hS hB
  obtain ⟨l,r,hlr,hr⟩ := incidentRegion_eq_rectangle T hconn hab he.subset hC
  exact ⟨a,b,l,r,hab,hlr,he,hr⟩

end Theorie.Pavages.HorizontalSides

#print axioms Theorie.Pavages.HorizontalSides.incidentRegion_isCompact
#print axioms Theorie.Pavages.HorizontalSides.exists_regular_abscissa_between
#print axioms Theorie.Pavages.HorizontalSides.incident_section_full_all
#print axioms Theorie.Pavages.HorizontalSides.incidentRegion_eq_product
#print axioms Theorie.Pavages.HorizontalSides.support_subset_incidentRegion
#print axioms Theorie.Pavages.HorizontalSides.incidentRegion_singleton_connected
#print axioms Theorie.Pavages.HorizontalSides.incidentRegion_connected
#print axioms Theorie.Pavages.HorizontalSides.incidentRegion_eq_rectangle
#print axioms Theorie.Pavages.HorizontalSides.incidentRegion_rectangular_of_small_boundary
