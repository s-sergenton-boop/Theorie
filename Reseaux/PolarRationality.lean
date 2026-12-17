import Reseaux.PolarPotentials
import Reseaux.Rational

/-! # Rational potentials and currents for polar reconstruction -/
open scoped BigOperators
namespace Theorie.Reseaux
variable {V U E : Type*} [Fintype V] [Fintype U] [Fintype E]

/-- The rational Dirichlet lifting specialized to two prescribed rational pole values. -/
theorem Network.rat_of_polar_dirichlet (G : Network V E) (t b : V) (hne : t ≠ b)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b) (p : V → ℝ) (a c : ℚ)
    (ht : p t = (a : ℝ)) (hb : p b = (c : ℝ))
    (hh : ∀ v : V, v ≠ t → v ≠ b → G.divergence p v = 0) :
    ∃ r : V → ℚ, ∀ v, p v = (r v : ℝ) := by
  classical
  let B : Finset V := {t,b}
  let q : V → ℚ := fun v => if v = t then a else c
  apply G.rat_of_real_dirichlet B q p
  · intro v
    rcases hr v with h | h
    · exact ⟨t, by simp [B], h⟩
    · exact ⟨b, by simp [B], h⟩
  · intro v hv
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simpa [q] using ht
    · simpa [q, hne.symm] using hb
  · intro v hv
    apply hh v
    · intro he; exact hv (by simp [B, he])
    · intro he; exact hv (by simp [B, he])

/-- All values of a normalized harmonic potential are rational. -/
theorem Network.unitPotential_rational (G : Network V E) (t b : V) (hne : t ≠ b)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b) (p : V → ℝ)
    (hp : G.IsUnitPotential t b p) : ∃ r : V → ℚ, ∀ v, p v = (r v : ℝ) := by
  apply G.rat_of_polar_dirichlet t b hne hr p 1 0
  · simpa using hp.1
  · simpa using hp.2.1
  · exact hp.2.2

omit [Fintype V] [Fintype E] in
/-- The lift of a rational potential gives a rational lift of all currents. -/
theorem Network.current_rational_of_potential (G : Network V E) (p : V → ℝ)
    (r : V → ℚ) (hp : ∀ v, p v = (r v : ℝ)) :
    ∀ e : E, G.current p e = ((r (G.tail e) - r (G.head e) : ℚ) : ℝ) := by
  intro e
  simp only [Network.current, hp, Rat.cast_sub]

omit [Fintype V] in
/-- Divergence also preserves rationality, by the indexed finite sums. -/
theorem Network.divergence_rational_of_potential (G : Network V E) (p : V → ℝ)
    (r : V → ℚ) (hp : ∀ v, p v = (r v : ℝ)) (v : V) :
    ∃ c : ℚ, G.divergence p v = (c : ℝ) := by
  classical
  let j : E → ℚ := fun e => r (G.tail e) - r (G.head e)
  have hj (e : E) : G.current p e = (j e : ℝ) := G.current_rational_of_potential p r hp e
  let f : E → ℚ := fun e => if G.tail e = v then j e else 0
  let g : E → ℚ := fun e => if G.head e = v then j e else 0
  have hf (e : E) : (if G.tail e = v then G.current p e else 0) = (f e : ℝ) := by
    by_cases h : G.tail e = v <;> simp [h, f, hj]
  have hg (e : E) : (if G.head e = v then G.current p e else 0) = (g e : ℝ) := by
    by_cases h : G.head e = v <;> simp [h, g, hj]
  refine ⟨(∑ e : E, f e) - ∑ e : E, g e, ?_⟩
  unfold Network.divergence
  simp only [hf, hg, Rat.cast_sub, Rat.cast_sum]

/-- The effective conductance of a unit network is rational. -/
theorem Network.effectiveConductance_rational (G : Network V E) (t b : V) (hne : t ≠ b)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b) :
    ∃ c : ℚ, G.effectiveConductance t b hne hr = (c : ℝ) := by
  obtain ⟨r, hr'⟩ := G.unitPotential_rational t b hne hr _ (G.unitPotential_spec t b hne hr)
  exact G.divergence_rational_of_potential _ r hr' t

/-- Rationality of both common potentials, under accessibility of both terminal sets. -/
theorem Network.polar_common_potentials_rational (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b) (hdne : r ≠ l)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b)
    (hs : ∀ z : U, D.Reaches z r ∨ D.Reaches z l)
    (p : V → ℝ) (q : U → ℝ) (hp : G.IsUnitPotential t b p)
    (hql : q l = 0) (hqr : q r = G.effectiveConductance t b hne hr)
    (hc : D.current q = G.current p)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r)) :
    ∃ (a : V → ℚ) (c : U → ℚ), (∀ v, p v = (a v : ℝ)) ∧ (∀ z, q z = (c z : ℝ)) := by
  classical
  obtain ⟨a, ha⟩ := G.unitPotential_rational t b hne hr p hp
  obtain ⟨w, hw⟩ := G.effectiveConductance_rational t b hne hr
  have hh (z : U) (hz : z ≠ r) (hz' : z ≠ l) : D.divergence q z = 0 := by
    rw [G.common_potential_divergence D t b r l p q hp.1 hp.2.1 hc ho]
    simp [Ne.symm hz, Ne.symm hz']
  obtain ⟨c, hc'⟩ := D.rat_of_polar_dirichlet r l hdne hs q w 0 (hqr.trans hw) (by simpa using hql) hh
  exact ⟨a, c, ha, hc'⟩

#print axioms Network.rat_of_polar_dirichlet
#print axioms Network.unitPotential_rational
#print axioms Network.current_rational_of_potential
#print axioms Network.divergence_rational_of_potential
#print axioms Network.effectiveConductance_rational
#print axioms Network.polar_common_potentials_rational
end Theorie.Reseaux
