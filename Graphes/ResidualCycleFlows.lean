import Graphes.GraphicLatticeDelaunay
import Reseaux.ElectricalRankOne
import Graphes.SignedCircuitsCocircuits
import Graphes.EdgeVertexConnectivity
import Graphes.GraphicRankConnectivity

/-! # Residual integral flows and signed circuits -/

noncomputable section

open Theorie
open scoped BigOperators

namespace Theorie.Reseaux

section DirectedIntegralFlow

open scoped Matrix

variable {V E : Type*} [Fintype E] [DecidableEq V]

theorem directedReach_exists_nonnegative_integralFlow (G : Network V E)
    {a b : V} (h : Relation.ReflTransGen G.Step a b) :
    ∃ j : E → ℤ, (∀ e, 0 ≤ j e) ∧
      ∀ v : V, (G.incidence ℤ *ᵥ j) v =
        (if a = v then 1 else 0) - (if b = v then 1 else 0) := by
  classical
  induction h with
  | refl =>
    exact ⟨0, fun e => le_rfl, by simp⟩
  | @tail c d hac hcd ih =>
    obtain ⟨j, hj, hdiv⟩ := ih
    obtain ⟨e, hec, hed⟩ := hcd
    refine ⟨j + Pi.single (M := fun _ : E => ℤ) e 1, ?_, ?_⟩
    · intro f
      change 0 ≤ j f + Pi.single (M := fun _ : E => ℤ) e 1 f
      apply add_nonneg (hj f)
      by_cases hf : f = e <;> simp [hf]
    · intro v
      rw [Matrix.mulVec_add, Matrix.mulVec_single_one]
      change (G.incidence ℤ *ᵥ j) v + G.incidence ℤ v e = _
      rw [hdiv v]
      simp only [Network.incidence, Matrix.of_apply, hec, hed]
      ring

end DirectedIntegralFlow

section ResidualReachability

variable {V E : Type*}

def residualStep (G : Network V E) (u : E → ℤ) (e : E) (a b : V) : Prop :=
  ∃ f : E, f ≠ e ∧
    ((u f < 1 ∧ G.tail f = a ∧ G.head f = b) ∨
     (-1 < u f ∧ G.head f = a ∧ G.tail f = b))

def residualReachable (G : Network V E) (u : E → ℤ) (e : E) : Set V :=
  {v | Relation.ReflTransGen (residualStep G u e) (G.head e) v}

theorem residualReachable_head (G : Network V E) (u : E → ℤ) (e : E) :
    G.head e ∈ residualReachable G u e :=
  Relation.ReflTransGen.refl

theorem residualReachable_saturated_outward (G : Network V E)
    (u : E → ℤ) (e f : E) (hne : f ≠ e)
    (ht : G.tail f ∈ residualReachable G u e)
    (hh : G.head f ∉ residualReachable G u e) :
    1 ≤ u f := by
  by_contra hn
  apply hh
  exact Relation.ReflTransGen.tail ht ⟨f, hne, Or.inl ⟨lt_of_not_ge hn, rfl, rfl⟩⟩

theorem residualReachable_saturated_inward (G : Network V E)
    (u : E → ℤ) (e f : E) (hne : f ≠ e)
    (hh : G.head f ∈ residualReachable G u e)
    (ht : G.tail f ∉ residualReachable G u e) :
    u f ≤ -1 := by
  by_contra hn
  apply ht
  exact Relation.ReflTransGen.tail hh ⟨f, hne, Or.inr ⟨lt_of_not_ge hn, rfl, rfl⟩⟩

end ResidualReachability

section ResidualCutFlux

variable {V E : Type*} [Fintype E]

theorem residualCutFlux_other_edge (G : Network V E)
    (u : E → ℤ) (e f : E) (hu : UnitCoefficients u)
    (hne : f ≠ e) (hf : f ∈ G.cutEdges (residualReachable G u e)) :
    G.cutSign (residualReachable G u e) f * (u f : ℝ) = 1 := by
  classical
  rw [G.mem_cutEdges] at hf
  by_cases ht : G.tail f ∈ residualReachable G u e <;>
    by_cases hh : G.head f ∈ residualReachable G u e
  · exact False.elim (hf (iff_of_true ht hh))
  · have hs := residualReachable_saturated_outward G u e f hne ht hh
    have hval : u f = 1 := by
      rcases hu f with h | h | h <;> omega
    simp [Network.cutSign, Network.current, ht, hh, hval]
  · have hs := residualReachable_saturated_inward G u e f hne hh ht
    have hval : u f = -1 := by
      rcases hu f with h | h | h <;> omega
    simp [Network.cutSign, Network.current, ht, hh, hval]
  · exact False.elim (hf (iff_of_false ht hh))

theorem residualCutFlux_distinguished_edge (G : Network V E)
    (u : E → ℤ) (e : E) (he : u e = 1)
    (ht : G.tail e ∉ residualReachable G u e) :
    e ∈ G.cutEdges (residualReachable G u e) ∧
      G.cutSign (residualReachable G u e) e * (u e : ℝ) = -1 := by
  classical
  have hh := residualReachable_head G u e
  constructor
  · rw [G.mem_cutEdges]
    exact fun h => ht (h.mpr hh)
  · simp [Network.cutSign, Network.current, ht, hh, he]

end ResidualCutFlux

section ResidualCutCardinality

open scoped Matrix

variable {V E : Type*} [Fintype V] [Fintype E]

theorem residualCut_card_eq_two (G : Network V E)
    (u : E → ℤ) (hu : u ∈ G.intCycleLattice)
    (hunit : UnitCoefficients u) (e : E) (he : u e = 1)
    (ht : G.tail e ∉ residualReachable G u e) :
    (G.cutEdges (residualReachable G u e)).card = 2 := by
  classical
  let S := residualReachable G u e
  obtain ⟨hem, hef⟩ := residualCutFlux_distinguished_edge G u e he ht
  have hz : G.incidence ℤ *ᵥ u = 0 := LinearMap.mem_ker.mp hu
  have hbal : ∀ v ∈ S, (G.incidence ℝ *ᵥ (fun f => (u f : ℝ))) v = 0 := by
    intro v _
    have hv := congrFun hz v
    change (∑ f : E, G.incidence ℤ v f * u f) = 0 at hv
    change (∑ f : E, G.incidence ℝ v f * (u f : ℝ)) = 0
    have hc : ∀ f : E, G.incidence ℝ v f = (G.incidence ℤ v f : ℝ) := by
      intro f
      by_cases ht : G.tail f = v <;> by_cases hh : G.head f = v <;>
        simp [Network.incidence, ht, hh]
    simp only [hc]
    exact_mod_cast hv
  have hflux := G.cut_flux_eq_zero hbal
  change e ∈ G.cutEdges S at hem
  change G.cutSign S e * (u e : ℝ) = -1 at hef
  have hsum : (∑ f ∈ (G.cutEdges S).erase e, G.cutSign S f * (u f : ℝ)) =
      (((G.cutEdges S).erase e).card : ℝ) := by
    calc
      _ = ∑ _f ∈ (G.cutEdges S).erase e, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro f hf
        exact residualCutFlux_other_edge G u e f hunit
          (Finset.mem_erase.mp hf).1 (Finset.mem_erase.mp hf).2
      _ = _ := by simp
  have hsplit := Finset.sum_erase_add (G.cutEdges S)
    (fun f => G.cutSign S f * (u f : ℝ)) hem
  rw [hsum, hef, hflux] at hsplit
  have hc : ((G.cutEdges S).erase e).card = 1 := by
    have hr : (((G.cutEdges S).erase e).card : ℝ) = 1 := by linarith
    exact_mod_cast hr
  rw [Finset.card_erase_of_mem hem] at hc
  have hp := Finset.card_pos.mpr ⟨e, hem⟩
  change (G.cutEdges S).card = 2
  omega

end ResidualCutCardinality

section ResidualAccessibility

variable {V E : Type*} [Fintype V] [Fintype E]

theorem residualReach_of_no_two_edge_cut (G : Network V E)
    (hcut : ∀ S : Set V, (G.cutEdges S).card ≠ 2)
    (u : E → ℤ) (hu : u ∈ G.intCycleLattice)
    (hunit : UnitCoefficients u) (e : E) (he : u e = 1) :
    Relation.ReflTransGen (residualStep G u e) (G.head e) (G.tail e) := by
  classical
  by_contra hn
  exact hcut (residualReachable G u e)
    (residualCut_card_eq_two G u hu hunit e he hn)

end ResidualAccessibility

section ResidualNetwork

variable {V E : Type*}

def ResidualArc (u : E → ℤ) (e : E) : Type _ :=
  {p : E × Bool // p.1 ≠ e ∧ if p.2 then u p.1 < 1 else -1 < u p.1}

def residualNetwork (G : Network V E) (u : E → ℤ) (e : E) :
    Network V (ResidualArc u e) where
  tail p := if p.val.2 then G.tail p.val.1 else G.head p.val.1
  head p := if p.val.2 then G.head p.val.1 else G.tail p.val.1

theorem residualNetwork_step_iff (G : Network V E)
    (u : E → ℤ) (e : E) (a b : V) :
    (residualNetwork G u e).Step a b ↔ residualStep G u e a b := by
  constructor
  · rintro ⟨p, ha, hb⟩
    obtain ⟨⟨f, s⟩, hf⟩ := p
    refine ⟨f, hf.1, ?_⟩
    cases s
    · exact Or.inr ⟨by simpa using hf.2, by simpa [residualNetwork] using ha,
        by simpa [residualNetwork] using hb⟩
    · exact Or.inl ⟨by simpa using hf.2, by simpa [residualNetwork] using ha,
        by simpa [residualNetwork] using hb⟩
  · rintro ⟨f, hf, h | h⟩
    · exact ⟨⟨(f, true), hf, by simpa using h.1⟩,
        by simpa [residualNetwork] using h.2.1,
        by simpa [residualNetwork] using h.2.2⟩
    · exact ⟨⟨(f, false), hf, by simpa using h.1⟩,
        by simpa [residualNetwork] using h.2.1,
        by simpa [residualNetwork] using h.2.2⟩

end ResidualNetwork

section ResidualNetworkAccessibility

variable {V E : Type*}

noncomputable instance residualArcFintype [Fintype E]
    (u : E → ℤ) (e : E) : Fintype (ResidualArc u e) := by
  classical
  unfold ResidualArc
  infer_instance

theorem residualNetwork_reach (G : Network V E)
    (u : E → ℤ) (e : E) {a b : V}
    (h : Relation.ReflTransGen (residualStep G u e) a b) :
    Relation.ReflTransGen (residualNetwork G u e).Step a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    exact Relation.ReflTransGen.tail ih ((residualNetwork_step_iff G u e _ _).mpr hs)

end ResidualNetworkAccessibility

section ResidualClosedFlow

open scoped Matrix

variable {V E : Type*} [Fintype E]

theorem residualClosedFlow_exists (G : Network V E)
    (u : E → ℤ) (e : E)
    (h : Relation.ReflTransGen (residualStep G u e) (G.head e) (G.tail e)) :
    ∃ z : Option (ResidualArc u e) → ℤ,
      z ∈ ((residualNetwork G u e).addPolarEdge (G.tail e) (G.head e)).intCycleLattice ∧
      z none = 1 ∧ ∀ p, 0 ≤ z p := by
  classical
  let R := residualNetwork G u e
  obtain ⟨j, hj, hdiv⟩ := directedReach_exists_nonnegative_integralFlow R
    (residualNetwork_reach G u e h)
  let z : Option (ResidualArc u e) → ℤ := fun
    | none => 1
    | some p => j p
  refine ⟨z, ?_, rfl, ?_⟩
  · apply LinearMap.mem_ker.mpr
    funext v
    change (∑ p : Option (ResidualArc u e),
      (R.addPolarEdge (G.tail e) (G.head e)).incidence ℤ v p * z p) = 0
    rw [Fintype.sum_option]
    simp only [Network.incidence_addPolarEdge_some, Network.incidence_addPolarEdge_none, z, mul_one]
    have hv := hdiv v
    change (∑ p : ResidualArc u e, R.incidence ℤ v p * j p) = _ at hv
    rw [hv]
    ring
  · intro p
    cases p with
    | none => exact zero_le_one
    | some p => exact hj p

end ResidualClosedFlow

section ResidualSignedCircuit

variable {V E : Type*} [Fintype V] [Fintype E]

noncomputable instance residualArcDecidableEq (u : E → ℤ) (e : E) :
    DecidableEq (ResidualArc u e) := Classical.decEq _

theorem residualSignedCircuit_exists (G : Network V E)
    (u : E → ℤ) (e : E)
    (h : Relation.ReflTransGen (residualStep G u e) (G.head e) (G.tail e)) :
    ∃ z : Option (ResidualArc u e) → ℤ,
      IsSignedCircuit ((residualNetwork G u e).addPolarEdge (G.tail e) (G.head e)) z ∧
      z none = 1 ∧ ∀ p, z p = 0 ∨ z p = 1 := by
  classical
  obtain ⟨j, hj, hn, hp⟩ := residualClosedFlow_exists G u e h
  obtain ⟨z, hz, hc, hne⟩ := cycle_exists_conformal_circuit_at_coordinate
    ((residualNetwork G u e).addPolarEdge (G.tail e) (G.head e)) j hj none
    (by rw [hn]; decide)
  have hunit : ∀ p, z p = 0 ∨ z p = 1 := by
    intro p
    rcases hz.2.1 p with hm | hzero | hone
    · have hneg : z p < 0 := by omega
      have := (hc p).2 hneg
      have := hp p
      omega
    · exact Or.inl hzero
    · exact Or.inr hone
  exact ⟨z, hz, (hunit none).resolve_left hne, hunit⟩

end ResidualSignedCircuit

section ResidualProjection

variable {E : Type*}

noncomputable def residualCoefficient (u : E → ℤ) (e : E)
    (z : Option (ResidualArc u e) → ℤ) (p : E × Bool) : ℤ := by
  classical
  exact if h : p.1 ≠ e ∧ (if p.2 then u p.1 < 1 else -1 < u p.1)
    then z (some ⟨p, h⟩) else 0

theorem residualCoefficient_of_admissible (u : E → ℤ) (e : E)
    (z : Option (ResidualArc u e) → ℤ) (p : ResidualArc u e) :
    residualCoefficient u e z p.val = z (some p) := by
  classical
  simp [residualCoefficient, p.property]; rfl

theorem residualCoefficient_unit (u : E → ℤ) (e : E)
    (z : Option (ResidualArc u e) → ℤ)
    (hz : ∀ p, z p = 0 ∨ z p = 1) (p : E × Bool) :
    residualCoefficient u e z p = 0 ∨ residualCoefficient u e z p = 1 := by
  classical
  by_cases h : p.1 ≠ e ∧ (if p.2 then u p.1 < 1 else -1 < u p.1)
  · rw [residualCoefficient, dite_eq_left h]
    exact hz _
  · rw [residualCoefficient, dite_eq_right h]
    exact Or.inl rfl

theorem residualCoefficient_distinguished (u : E → ℤ) (e : E)
    (z : Option (ResidualArc u e) → ℤ) (s : Bool) :
    residualCoefficient u e z (e, s) = 0 := by
  classical
  simp [residualCoefficient]

theorem residualCoefficient_forward_saturated (u : E → ℤ) (e f : E)
    (z : Option (ResidualArc u e) → ℤ) (hf : 1 ≤ u f) :
    residualCoefficient u e z (f, true) = 0 := by
  classical
  simp [residualCoefficient, not_lt.mpr hf]

theorem residualCoefficient_backward_saturated (u : E → ℤ) (e f : E)
    (z : Option (ResidualArc u e) → ℤ) (hf : u f ≤ -1) :
    residualCoefficient u e z (f, false) = 0 := by
  classical
  simp [residualCoefficient, not_lt.mpr hf]

end ResidualProjection

section ResidualAugmentation

variable {E : Type*}

noncomputable def residualAugmentation (u : E → ℤ) (e : E)
    (z : Option (ResidualArc u e) → ℤ) (f : E) : ℤ := by
  classical
  exact u f + residualCoefficient u e z (f, true) -
    residualCoefficient u e z (f, false) + (if f = e then 1 else 0)

theorem residualAugmentation_distinguished (u : E → ℤ) (e : E)
    (z : Option (ResidualArc u e) → ℤ) (he : u e = 1) :
    residualAugmentation u e z e = 2 := by
  classical
  simp [residualAugmentation, residualCoefficient_distinguished, he]

theorem residualAugmentation_other_bound (u : E → ℤ) (e f : E)
    (z : Option (ResidualArc u e) → ℤ)
    (hu : UnitCoefficients u) (hz : ∀ p, z p = 0 ∨ z p = 1)
    (hne : f ≠ e) : |residualAugmentation u e z f| ≤ 1 := by
  classical
  have hp := residualCoefficient_unit u e z hz (f, true)
  have hm := residualCoefficient_unit u e z hz (f, false)
  simp only [residualAugmentation, ite_eq_right hne, add_zero]
  rw [abs_le]
  rcases hu f with hneg | hzero | hpos
  · have hb := residualCoefficient_backward_saturated u e f z (by omega)
    omega
  · omega
  · have hb := residualCoefficient_forward_saturated u e f z (by omega)
    omega

end ResidualAugmentation

section ResidualIncidence

variable {V E : Type*} [DecidableEq V]

theorem residualNetwork_incidence (G : Network V E)
    (u : E → ℤ) (e : E) (v : V) (p : ResidualArc u e) :
    (residualNetwork G u e).incidence ℤ v p =
      if p.val.2 then G.incidence ℤ v p.val.1
      else -G.incidence ℤ v p.val.1 := by
  obtain ⟨⟨f, s⟩, hf⟩ := p
  cases s
  · calc
      _ = pairSource ℤ (G.head f) (G.tail f) v :=
        Network.incidence_eq_pairSource (residualNetwork G u e) ℤ ⟨(f, false), hf⟩ v
      _ = -pairSource ℤ (G.tail f) (G.head f) v :=
        congrFun (pairSource_reverse ℤ (G.tail f) (G.head f)) v
      _ = _ := by
        change -pairSource ℤ (G.tail f) (G.head f) v = -G.incidence ℤ v f
        rw [Network.incidence_eq_pairSource]
  · rfl

end ResidualIncidence

section ResidualIncidenceSum

variable {V E : Type*} [Fintype E] [DecidableEq V]

theorem residualIncidence_sum_extension (G : Network V E)
    (u : E → ℤ) (e : E) (v : V)
    (z : Option (ResidualArc u e) → ℤ) :
    (∑ p : ResidualArc u e, (residualNetwork G u e).incidence ℤ v p * z (some p)) =
      ∑ p : E × Bool, (if p.2 then G.incidence ℤ v p.1 else -G.incidence ℤ v p.1) *
        residualCoefficient u e z p := by
  classical
  let P : E × Bool → Prop := fun p =>
    p.1 ≠ e ∧ if p.2 then u p.1 < 1 else -1 < u p.1
  let g : E × Bool → ℤ := fun p =>
    (if p.2 then G.incidence ℤ v p.1 else -G.incidence ℤ v p.1) *
      residualCoefficient u e z p
  have hzero : (∑ p : {p // ¬ P p}, g p.val) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hp : ¬ (p.val.1 ≠ e ∧ if p.val.2 then u p.val.1 < 1 else -1 < u p.val.1) := p.property
    simp [g, residualCoefficient, hp]
  have hsum := Fintype.sum_subtype_add_sum_subtype P g
  rw [hzero, add_zero] at hsum
  calc
    _ = ∑ p : ResidualArc u e, g p.val := by
      apply Finset.sum_congr rfl
      intro p _
      rw [residualNetwork_incidence]
      simp only [g, residualCoefficient_of_admissible]
    _ = _ := hsum

end ResidualIncidenceSum

section ResidualIncidenceProjection

variable {V E : Type*} [Fintype E] [DecidableEq V]

theorem residualIncidence_sum_projection (G : Network V E)
    (u : E → ℤ) (e : E) (v : V)
    (z : Option (ResidualArc u e) → ℤ) :
    (∑ p : ResidualArc u e, (residualNetwork G u e).incidence ℤ v p * z (some p)) =
      ∑ f : E, G.incidence ℤ v f *
        (residualCoefficient u e z (f, true) - residualCoefficient u e z (f, false)) := by
  classical
  rw [residualIncidence_sum_extension, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.sum_bool]
  change G.incidence ℤ v f * residualCoefficient u e z (f, true) +
    (-G.incidence ℤ v f) * residualCoefficient u e z (f, false) =
    G.incidence ℤ v f * (residualCoefficient u e z (f, true) -
      residualCoefficient u e z (f, false))
  ring

end ResidualIncidenceProjection

section ResidualAugmentationCycle

open scoped Matrix

variable {V E : Type*} [Fintype E]

theorem residualAugmentation_mem_cycleLattice (G : Network V E)
    (u : E → ℤ) (hu : u ∈ G.intCycleLattice) (e : E)
    (z : Option (ResidualArc u e) → ℤ)
    (hz : z ∈ ((residualNetwork G u e).addPolarEdge (G.tail e) (G.head e)).intCycleLattice)
    (hn : z none = 1) :
    residualAugmentation u e z ∈ G.intCycleLattice := by
  classical
  have hu0 := LinearMap.mem_ker.mp hu
  have hz0 := LinearMap.mem_ker.mp hz
  apply LinearMap.mem_ker.mpr
  funext v
  have huv := congrFun hu0 v
  change (∑ f : E, G.incidence ℤ v f * u f) = 0 at huv
  have hzv := congrFun hz0 v
  change (∑ p : Option (ResidualArc u e),
    ((residualNetwork G u e).addPolarEdge (G.tail e) (G.head e)).incidence ℤ v p * z p) = 0 at hzv
  rw [Fintype.sum_option] at hzv
  simp only [Network.incidence_addPolarEdge_some, hn, mul_one] at hzv
  have hcol : ((residualNetwork G u e).addPolarEdge (G.tail e) (G.head e)).incidence ℤ v none =
      G.incidence ℤ v e := rfl
  rw [hcol, residualIncidence_sum_projection G u e v z] at hzv
  change (∑ f : E, G.incidence ℤ v f * residualAugmentation u e z f) = 0
  have hsingle : (∑ f : E, G.incidence ℤ v f * (if f = e then 1 else 0)) =
      G.incidence ℤ v e := by simp
  calc
    _ = (∑ f : E, G.incidence ℤ v f * u f) +
        (∑ f : E, G.incidence ℤ v f *
          (residualCoefficient u e z (f, true) - residualCoefficient u e z (f, false))) +
        (∑ f : E, G.incidence ℤ v f * (if f = e then 1 else 0)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      unfold residualAugmentation
      ring
    _ = 0 := by rw [huv, hsingle]; linarith

end ResidualAugmentationCycle

section CircuitWitnessExtraction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem signedCircuits_of_double_coordinate (G : Network V E)
    (d : E → ℤ) (hd : d ∈ G.intCycleLattice) (e : E)
    (he : d e = 2) (hb : ∀ f : E, f ≠ e → |d f| ≤ 1) :
    ∃ u v : E → ℤ, IsSignedCircuit G u ∧ IsSignedCircuit G v ∧
      u e = 1 ∧ v e = 1 ∧
      (∀ f : E, f ≠ e → u f = 0 ∨ v f = 0) := by
  obtain ⟨u, hu, hcu, hue⟩ := cycle_exists_conformal_circuit_at_coordinate G d hd e (by omega)
  have hu1 : u e = 1 := by
    have hc := hcu e
    rcases hu.2.1 e with h | h | h <;> omega
  have hr : d - u ∈ G.intCycleLattice := Submodule.sub_mem _ hd hu.1
  have hre : (d - u) e = 1 := by
    change d e - u e = 1
    omega
  obtain ⟨v, hv, hcv, hve⟩ := cycle_exists_conformal_circuit_at_coordinate G (d - u) hr e (by omega)
  have hv1 : v e = 1 := by
    have hc := hcv e
    rcases hv.2.1 e with h | h | h <;> omega
  refine ⟨u, v, hu, hv, hu1, hv1, ?_⟩
  intro f hf
  have hbound := hb f hf
  have hlo := (abs_le.mp hbound).1
  have hhi := (abs_le.mp hbound).2
  have huc := hcu f
  have hvc := hcv f
  change (0 < v f → 0 < d f - u f) ∧ (v f < 0 → d f - u f < 0) at hvc
  rcases hu.2.1 f with h | h | h <;>
    rcases hv.2.1 f with k | k | k <;> omega

end CircuitWitnessExtraction

section SingleEdgeCircuitIntersection

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem signedCircuits_single_intersection_of_no_two_edge_cut
    (G : Network V E)
    (hcut : ∀ S : Set V, (G.cutEdges S).card ≠ 2)
    (u : E → ℤ) (hu : IsSignedCircuit G u) (e : E) (he : u e = 1) :
    ∃ a b : E → ℤ, IsSignedCircuit G a ∧ IsSignedCircuit G b ∧
      a e = 1 ∧ b e = 1 ∧
      (∀ f : E, f ≠ e → a f = 0 ∨ b f = 0) := by
  classical
  have hr := residualReach_of_no_two_edge_cut G hcut u hu.1 hu.2.1 e he
  obtain ⟨z, hz, hn, hunit⟩ := residualSignedCircuit_exists G u e hr
  have hd := residualAugmentation_mem_cycleLattice G u hu.1 e z hz.1 hn
  have hde := residualAugmentation_distinguished u e z he
  have hb : ∀ f : E, f ≠ e → |residualAugmentation u e z f| ≤ 1 := by
    intro f hf
    exact residualAugmentation_other_bound u e f z hu.2.1 hunit hf
  exact signedCircuits_of_double_coordinate G (residualAugmentation u e z) hd e hde hb

end SingleEdgeCircuitIntersection

end Theorie.Reseaux
