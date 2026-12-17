import Reseaux.PolarCrossIncidence

/-! # Common potentials of incidence-dual polar completions -/
open scoped BigOperators Matrix
namespace Theorie.Reseaux
variable {V U E : Type*} [Fintype V] [Fintype U] [Fintype E]

/-- Full divergence of a unit potential, including both poles. -/
theorem Network.divergence_unitPotential_eq_polar (G : Network V E) (t b : V)
    (hne : t ≠ b) (p : V → ℝ) (hp : G.IsUnitPotential t b p) (s : V) :
    G.divergence p s = (by classical exact G.divergence p t *
      ((if t = s then (1 : ℝ) else 0) - (if b = s then 1 else 0))) := by
  classical
  by_cases ht : t = s
  · subst s
    simp [hne.symm]
  · by_cases hb : b = s
    · subst s
      rw [G.divergence_poles_eq_neg t b hne p hp]
      simp [hne]
    · rw [hp.2.2 s (Ne.symm ht) (Ne.symm hb)]
      simp [ht, hb]

/-- The physical current with a return flow on the extra edge is a cycle. -/
theorem Network.unitPotential_completed_cycle (G : Network V E) (t b : V)
    (hne : t ≠ b) (p : V → ℝ) (hp : G.IsUnitPotential t b p) :
    (fun e : Option E => match e with
      | none => -G.divergence p t
      | some e => G.current p e) ∈ (G.addPolarEdge t b).cycleSpace ℝ := by
  classical
  apply LinearMap.mem_ker.mpr
  change (G.addPolarEdge t b).incidence ℝ *ᵥ (fun e : Option E => match e with
    | none => -G.divergence p t
    | some e => G.current p e) = 0
  funext s
  rw [G.incidence_mulVec_addPolarEdge]
  change (G.addPolarEdge t b).incidence ℝ s none * (-G.divergence p t) +
    (G.incidence ℝ *ᵥ G.current p) s = 0
  rw [G.incidence_current_divergence, G.divergence_unitPotential_eq_polar t b hne p hp s,
    G.incidence_addPolarEdge_none]
  ring

/-- Duality gives a common current and fixes the second voltage difference.
No positivity assumption on individual edge currents is made. -/
theorem Network.exists_common_potential_of_unitPotential (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b) (p : V → ℝ) (hp : G.IsUnitPotential t b p)
    (hd : (G.addPolarEdge t b).IsIncidenceDual (D.addPolarEdge l r)) :
    ∃ q : U → ℝ, q l = 0 ∧ q r = G.divergence p t ∧ D.current q = G.current p := by
  let j : Option E → ℝ := fun e => match e with
    | none => -G.divergence p t
    | some e => G.current p e
  have hj : j ∈ (G.addPolarEdge t b).cycleSpace ℝ :=
    G.unitPotential_completed_cycle t b hne p hp
  rw [← hd.cutSpace_eq_cycleSpace ℝ] at hj
  obtain ⟨q, hq⟩ := LinearMap.mem_range.mp hj
  change ((D.addPolarEdge l r).incidence ℝ)ᵀ *ᵥ q = j at hq
  rw [(D.addPolarEdge l r).transpose_incidence_current] at hq
  have hn := congrFun hq none
  change q l - q r = -G.divergence p t at hn
  refine ⟨fun z => q z - q l, sub_self _, by linarith, ?_⟩
  funext e
  have he := congrFun hq (some e)
  change D.current q e = G.current p e at he
  change (q (D.tail e) - q l) - (q (D.head e) - q l) = G.current p e
  unfold Network.current at he ⊢
  linarith

omit [Fintype U] in
/-- The opposite potential has exactly unit total flux, irrespective of width. -/
theorem Network.common_potential_divergence (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (p : V → ℝ) (q : U → ℝ)
    (hp : p t = 1) (hb : p b = 0)
    (hc : D.current q = G.current p)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r)) (z : U) :
    D.divergence q z = (by classical exact
      (if r = z then (1 : ℝ) else 0) - (if l = z then 1 else 0)) := by
  classical
  have hz := D.polar_incidence_mulVec_current G l r b t ho.symm p z
  rw [← hc, D.incidence_current_divergence, hp, hb] at hz
  linear_combination hz

omit [Fintype V] [Fintype E] in
/-- A common potential is unique once a vertex value is fixed and reachable. -/
theorem Network.potential_unique_of_current_eq (G : Network V E) (a : V)
    (hr : ∀ v : V, G.Reaches v a) (p q : V → ℝ)
    (ha : p a = q a) (hc : G.current p = G.current q) : p = q := by
  have hz : ∀ e : E, G.current (fun v => p v - q v) e = 0 := by
    intro e
    rw [G.current_sub, hc, sub_self]
  funext v
  have hv := G.potential_eq_of_reaches (fun s => p s - q s) hz (hr v)
  change p v - q v = p a - q a at hv
  linarith

/-- Construct the two normalized potentials, with width equal to conductance. -/
theorem Network.exists_polar_common_potentials (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b) (hdne : r ≠ l)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b) (htb : G.Reaches t b)
    (hd : (G.addPolarEdge t b).IsIncidenceDual (D.addPolarEdge l r)) :
    ∃ p : V → ℝ, ∃ q : U → ℝ,
      G.IsUnitPotential t b p ∧ q l = 0 ∧
      q r = G.effectiveConductance t b hne hr ∧ 0 < q r ∧
      D.current q = G.current p ∧
      (∀ z : U, z ≠ r → z ≠ l → D.divergence q z = 0) ∧ D.divergence q r = 1 := by
  classical
  let p := G.unitPotential t b hne hr
  have hp := G.unitPotential_spec t b hne hr
  obtain ⟨q, hql, hqr, hc⟩ := G.exists_common_potential_of_unitPotential D t b r l hne p hp hd
  have hw : q r = G.effectiveConductance t b hne hr := hqr
  have hpos : 0 < q r := by
    rw [hw]
    exact G.effectiveConductance_pos t b hne hr htb
  refine ⟨p, q, hp, hql, hw, hpos, hc, ?_, ?_⟩
  · intro z hz1 hz2
    rw [G.common_potential_divergence D t b r l p q hp.1 hp.2.1 hc hd.1]
    simp [Ne.symm hz1, Ne.symm hz2]
  · rw [G.common_potential_divergence D t b r l p q hp.1 hp.2.1 hc hd.1]
    simp [hdne.symm]

/-- Conductances of dual polar completions are reciprocal. -/
theorem Network.polar_effectiveConductance_mul_eq_one (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b) (hdne : r ≠ l)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b) (htb : G.Reaches t b)
    (hs : ∀ z : U, D.Reaches z r ∨ D.Reaches z l)
    (hd : (G.addPolarEdge t b).IsIncidenceDual (D.addPolarEdge l r)) :
    G.effectiveConductance t b hne hr * D.effectiveConductance r l hdne hs = 1 := by
  obtain ⟨p, q, hp, hql, hqr, hpos, hc, hh, hf⟩ :=
    G.exists_polar_common_potentials D t b r l hne hdne hr htb hd
  have hunit : D.IsUnitPotential r l (fun z => q z / q r) := by
    refine ⟨div_self hpos.ne', ?_, ?_⟩
    · change q l / q r = 0
      rw [hql, zero_div]
    · intro z h1 h2
      rw [D.divergence_div, hh z h1 h2, zero_div]
  rw [D.effectiveConductance_eq_of_unitPotential r l hdne hs _ hunit,
    D.divergence_div, hf, ← hqr]
  field_simp [hpos.ne']

#print axioms Network.divergence_unitPotential_eq_polar
#print axioms Network.unitPotential_completed_cycle
#print axioms Network.exists_common_potential_of_unitPotential
#print axioms Network.common_potential_divergence
#print axioms Network.potential_unique_of_current_eq
#print axioms Network.exists_polar_common_potentials
#print axioms Network.polar_effectiveConductance_mul_eq_one
end Theorie.Reseaux
