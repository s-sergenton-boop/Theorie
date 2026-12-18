import Reseaux.ImperfectionReduction
import Reseaux.PolarCrossIncidence

/-! # From full currents to the currents used by a geometric presentation. -/

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- An injective magnitude family of nonzero full currents gives an
injective magnitude family of the actual nonzero currents, provided a
scaled potential is the grounded unit-current solution. -/
theorem Network.current_abs_injOn_of_fullCurrent_natAbs_injOn (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b)
    (p : V → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hp : G.IsUnitCurrentPotential a b (fun v => p v / c))
    (hJ : Set.InjOn (fun e => (G.fullCurrent a b e).natAbs)
      {e | G.fullCurrent a b e ≠ 0}) :
    Set.InjOn (fun e => |G.current p e|) {e | G.current p e ≠ 0} := by
  have hpot := G.unitCurrentPotential_unique a b hr _ _
    (G.groundedTransferPotential_isUnitCurrentPotential a b hne hr) hp
  have ht : (0 : ℝ) < (G.spanningTrees b).card := by
    exact_mod_cast G.treeCount_pos_of_access b hr
  have hcast (i : E) : (G.fullCurrent a b i : ℝ) =
      ((G.spanningTrees b).card : ℝ) * (G.current p i / c) := by
    rw [G.fullCurrent_cast a b hr, hpot, G.current_div_potential]
  have hnonzero (i : E) (hi : G.current p i ≠ 0) : G.fullCurrent a b i ≠ 0 := by
    intro hz
    have hh := hcast i
    rw [hz, Int.cast_zero] at hh
    exact (mul_ne_zero ht.ne' (div_ne_zero hi hc)) hh.symm
  have hnat (i : E) : ((G.fullCurrent a b i).natAbs : ℝ) =
      |(G.fullCurrent a b i : ℝ)| := by
    by_cases hz : 0 ≤ G.fullCurrent a b i
    · have hR : (0 : ℝ) ≤ (G.fullCurrent a b i : ℝ) := by exact_mod_cast hz
      rw [abs_of_nonneg hR]
      have hZ := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hz)
      simpa only [Int.cast_natCast] using hZ
    · have hz' : G.fullCurrent a b i ≤ 0 := (lt_of_not_ge hz).le
      have hR : (G.fullCurrent a b i : ℝ) ≤ 0 := by exact_mod_cast hz'
      rw [abs_of_nonpos hR]
      have hZ := congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonpos hz')
      simpa only [Int.cast_natCast, Int.cast_neg] using hZ
  intro e he f hf hmag
  change |G.current p e| = |G.current p f| at hmag
  have hmag' : |(G.fullCurrent a b e : ℝ)| = |(G.fullCurrent a b f : ℝ)| := by
    rw [hcast e, hcast f, abs_mul, abs_mul, abs_div, abs_div, hmag]
  have hEq : (G.fullCurrent a b e).natAbs = (G.fullCurrent a b f).natAbs := by
    exact_mod_cast (hnat e).trans (hmag'.trans (hnat f).symm)
  exact hJ (hnonzero e he) (hnonzero f hf) hEq

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
/-- The common geometric potentials of a pair of completed orthogonal
networks carry unit polar current after scaling by the width. -/
theorem Network.isUnitCurrentPotential_of_common_potentials (G : Network V E)
    {U : Type*} [Fintype U] (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b)
    (p : V → ℝ) (q : U → ℝ) (W : ℝ) (hW : 0 < W)
    (hb : p b = 0) (hr : q r = W) (hl : q l = 0)
    (hc : D.current q = G.current p)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r)) :
    G.IsUnitCurrentPotential t b (fun v => p v / W) := by
  classical
  refine ⟨by simp [hb], ?_, ?_⟩
  · have hh := G.polar_incidence_mulVec_current D t b r l ho q t
    rw [hc, G.incidence_current_divergence, hr, hl, sub_zero] at hh
    have htop : G.divergence p t = W := by simpa [hne.symm] using hh
    rw [G.divergence_div, htop, div_self hW.ne']
  · intro v hv₁ hv₂
    have hh := G.polar_incidence_mulVec_current D t b r l ho q v
    rw [hc, G.incidence_current_divergence, hr, hl, sub_zero] at hh
    have hz : G.divergence p v = 0 := by simpa [hv₁.symm, hv₂.symm] using hh
    rw [G.divergence_div, hz, zero_div]

#print axioms Network.current_abs_injOn_of_fullCurrent_natAbs_injOn
#print axioms Network.isUnitCurrentPotential_of_common_potentials

end Theorie.Reseaux
