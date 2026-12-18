import Reseaux.TransferCutBounds

/-! # Cut structure in the proof of B02 (6.16).

The cut condition is imposed on the original network and proved for
its polar completion. Single-edge cuts with both poles on the same
side cannot carry a nonzero polar current. -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
/-- Absence of the two-edge cut producing a trivial imperfection
with the two poles on the same side. -/
def Network.NoPolarPairCut (G : Network V E) (a b : V) (e f : E) : Prop :=
  ∀ S : Set V, (a ∈ S ↔ b ∈ S) → G.cutEdges S ≠ {e,f}

omit [DecidableEq E] in
/-- Unit polar flow has zero net flux across a cut not separating its poles. -/
theorem Network.cut_flux_eq_zero_of_pairSource_same_side (G : Network V E)
    (u : V → ℝ) (a b : V) (S : Set V)
    (hdiv : ∀ v, G.divergence u v = pairSource ℝ a b v)
    (hs : a ∈ S ↔ b ∈ S) :
    (∑ e ∈ G.cutEdges S, G.cutSign S e * G.current u e) = 0 := by
  classical
  rw [G.cut_flux_eq_sum_divergence, G.incidence_current_divergence]
  simp_rw [hdiv]
  by_cases ha : a ∈ S
  · have hb := hs.mp ha
    have hh (v : V) : (if v ∈ S then pairSource ℝ a b v else 0) = pairSource ℝ a b v := by
      by_cases hv : v ∈ S
      · simp [hv]
      · have hv₁ : v ≠ a := fun h => hv (by simpa [h] using ha)
        have hv₂ : v ≠ b := fun h => hv (by simpa [h] using hb)
        simp [hv, pairSource, hv₁, hv₂]
    simp_rw [hh]
    exact sum_pairSource ℝ a b
  · have hb : b ∉ S := fun h => ha (hs.mpr h)
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v ∈ S
    · have hv₁ : v ≠ a := fun h => ha (by simpa [h] using hv)
      have hv₂ : v ≠ b := fun h => hb (by simpa [h] using hv)
      simp [hv, pairSource, hv₁, hv₂]
    · simp [hv]

/-- A nonzero full polar current cannot be alone in a cut which
does not separate the poles. -/
theorem Network.cutEdges_ne_singleton_of_fullCurrent_ne_zero (G : Network V E)
    (a b : V) (e : E) (hr : ∀ v, G.Reaches v b) (hJ : G.fullCurrent a b e ≠ 0)
    (S : Set V) (hs : a ∈ S ↔ b ∈ S) :
    G.cutEdges S ≠ {e} := by
  intro hc
  let u := G.groundedTransferPotential b a b
  have hf := G.cut_flux_eq_zero_of_pairSource_same_side u a b S
    (G.groundedTransferPotential_divergence b a b hr) hs
  have he : e ∈ G.cutEdges S := by simp [hc]
  rw [hc, Finset.sum_singleton] at hf
  have hsign := G.abs_cutSign_of_mem he
  have habs := congrArg (fun r : ℝ => |r|) hf
  rw [abs_mul, hsign, one_mul, abs_zero] at habs
  have hz : G.current u e = 0 := abs_eq_zero.mp habs
  have hh := G.fullCurrent_cast a b hr e
  change (G.fullCurrent a b e : ℝ) = ((G.spanningTrees b).card : ℝ) * G.current u e at hh
  rw [hz, mul_zero] at hh
  exact hJ (by exact_mod_cast hh)

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
/-- Old indices cross exactly the original cuts after polar adjunction. -/
theorem Network.mem_cutEdges_addPolarEdge_some_iff (G : Network V E)
    (a b : V) (S : Set V) (e : E) :
    some e ∈ (G.addPolarEdge a b).cutEdges S ↔ e ∈ G.cutEdges S :=
  ((G.addPolarEdge a b).mem_cutEdges S (some e)).trans (G.mem_cutEdges S e).symm

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
/-- The extra polar edge crosses exactly the cuts separating the poles. -/
theorem Network.mem_cutEdges_addPolarEdge_none_iff (G : Network V E)
    (a b : V) (S : Set V) :
    none ∈ (G.addPolarEdge a b).cutEdges S ↔ ¬ (a ∈ S ↔ b ∈ S) :=
  (G.addPolarEdge a b).mem_cutEdges S none

omit [DecidableEq V] [Fintype V] in
/-- Absence of a trivial two-edge cut is preserved by polar adjunction. -/
theorem Network.NoPolarPairCut.addPolarEdge (G : Network V E)
    (a b : V) (e f : E) (h : G.NoPolarPairCut a b e f) :
    (G.addPolarEdge a b).NoPolarPairCut a b (some e) (some f) := by
  intro S hs heq
  apply h S hs
  ext i
  rw [← G.mem_cutEdges_addPolarEdge_some_iff a b S i, heq]
  simp

/-- In a polar completion, any cut crossed by one member of a
nontrivial current pair contains a third edge. -/
theorem Network.polarCompletion_cut_third (G : Network V E)
    (a b : V) (e f : E) (hr : ∀ v, G.Reaches v b)
    (hJ : G.fullCurrent a b e ≠ 0) (hno : G.NoPolarPairCut a b e f)
    (S : Set V) (he : some e ∈ (G.addPolarEdge a b).cutEdges S) :
    ∃ k ∈ (G.addPolarEdge a b).cutEdges S, k ≠ some e ∧ k ≠ some f := by
  classical
  let D := G.addPolarEdge a b
  by_contra hn
  have hsub : ∀ k ∈ D.cutEdges S, k = some e ∨ k = some f := by
    intro k hk
    by_cases hke : k = some e
    · exact Or.inl hke
    · right
      by_contra hkf
      exact hn ⟨k, hk, hke, hkf⟩
  have hnone : none ∉ D.cutEdges S := by
    intro hn'
    rcases hsub none hn' with h | h <;> cases h
  have hs : a ∈ S ↔ b ∈ S := by
    by_contra hh
    exact hnone ((G.mem_cutEdges_addPolarEdge_none_iff a b S).mpr hh)
  have he' : e ∈ G.cutEdges S := (G.mem_cutEdges_addPolarEdge_some_iff a b S e).mp he
  have hsub' : G.cutEdges S ⊆ ({e,f} : Finset E) := by
    intro i hi
    have hi' := (G.mem_cutEdges_addPolarEdge_some_iff a b S i).mpr hi
    rcases hsub (some i) hi' with h | h
    · simp [Option.some.inj h]
    · simp [Option.some.inj h]
  by_cases hf' : f ∈ G.cutEdges S
  · apply hno S hs
    apply Finset.Subset.antisymm hsub'
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact he'
    · exact hf'
  · apply G.cutEdges_ne_singleton_of_fullCurrent_ne_zero a b e hr hJ S hs
    ext i
    constructor
    · intro hi
      have hh := hsub' hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · simp
      · exact False.elim (hf' hi)
    · intro hi
      simp only [Finset.mem_singleton] at hi
      rwa [hi]

#print axioms Network.NoPolarPairCut
#print axioms Network.cut_flux_eq_zero_of_pairSource_same_side
#print axioms Network.cutEdges_ne_singleton_of_fullCurrent_ne_zero
#print axioms Network.mem_cutEdges_addPolarEdge_some_iff
#print axioms Network.mem_cutEdges_addPolarEdge_none_iff
#print axioms Network.NoPolarPairCut.addPolarEdge
#print axioms Network.polarCompletion_cut_third

end Theorie.Reseaux
