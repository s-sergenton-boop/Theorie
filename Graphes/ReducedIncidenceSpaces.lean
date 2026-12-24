import Graphes.IncidenceDuality
import Reseaux.WeightedCurrent

/-! # Reduced incidence, divergence and cut spaces -/
open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E K : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [Field K]

/-- H2. Reduced divergence determines full divergence. -/
theorem Network.reducedIncidence_mulVec_eq_zero_iff_full
    (G : Network V E) (g : V) (x : E → K) :
    G.reducedIncidence {g} K *ᵥ x = 0 ↔ G.incidence K *ᵥ x = 0 := by
  classical
  constructor
  · intro h
    have hz (v : V) (hv : v ≠ g) : (G.incidence K *ᵥ x) v = 0 := by
      exact congrFun h ⟨v, by simpa using hv⟩
    have hs := G.sum_incidence_mulVec x
    have hg : (G.incidence K *ᵥ x) g = 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g)] at hs
      have he : ∑ v ∈ Finset.univ.erase g, (G.incidence K *ᵥ x) v = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        exact hz v (Finset.ne_of_mem_erase hv)
      simpa [he] using hs
    funext v
    by_cases hv : v = g
    · subst v
      exact hg
    · exact hz v hv
  · intro h
    funext v
    exact congrFun h v.val

omit [Fintype E] in
/-- H4. Reduced gradients are full gradients with grounded potentials. -/
theorem Network.reducedIncidence_transpose_mulVec_eq_full
    (G : Network V E) (g : V)
    (z : {v : V // v ∉ ({g} : Finset V)} → K) :
    (G.reducedIncidence {g} K)ᵀ *ᵥ z =
      (G.incidence K)ᵀ *ᵥ (fun v => if h : v ∉ ({g} : Finset V) then z ⟨v, h⟩ else 0) := by
  classical
  funext e
  change (∑ v : {v : V // v ∉ ({g} : Finset V)}, G.incidence K v.val e * z v) =
    ∑ v : V, G.incidence K v e * (if h : v ∉ ({g} : Finset V) then z ⟨v, h⟩ else 0)
  let f : V → K := fun v => G.incidence K v e * (if h : v ∉ ({g} : Finset V) then z ⟨v, h⟩ else 0)
  calc
    _ = ∑ v : {v : V // v ∉ ({g} : Finset V)}, f v.val := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [f, dite_eq_left v.property]
    _ = ∑ v ∈ Finset.univ.erase g, f v := by
      exact (Finset.sum_subtype (Finset.univ.erase g) (p := fun v => v ∉ ({g} : Finset V)) (by intro v; simp) f).symm
    _ = ∑ v : V, f v := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g)]
      simp [f]
    _ = _ := rfl

omit [Fintype E] in
/-- H4. Grounding does not change the cut space. -/
theorem Network.reducedIncidence_transpose_range_eq_cutSpace
    (G : Network V E) (g : V) :
    LinearMap.range ((G.reducedIncidence {g} K)ᵀ).mulVecLin = G.cutSpace K := by
  classical
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨fun v => if h : v ∉ ({g} : Finset V) then z ⟨v, h⟩ else 0, ?_⟩
    exact (G.reducedIncidence_transpose_mulVec_eq_full g z).symm
  · rintro ⟨u, rfl⟩
    let z : {v : V // v ∉ ({g} : Finset V)} → K := fun v => u v.val - u g
    refine ⟨z, ?_⟩
    change (G.reducedIncidence {g} K)ᵀ *ᵥ z = (G.incidence K)ᵀ *ᵥ u
    rw [G.reducedIncidence_transpose_mulVec_eq_full]
    have he : (fun v => if h : v ∉ ({g} : Finset V) then z ⟨v, h⟩ else 0) =
        fun v => u v - u g := by
      funext v
      by_cases hv : v = g
      · subst v
        simp
      · simp [hv, z]
    rw [he]
    funext e
    rw [G.transpose_incidence_mulVec, G.transpose_incidence_mulVec]
    ring


#print axioms Theorie.Reseaux.Network.reducedIncidence_mulVec_eq_zero_iff_full
#print axioms Theorie.Reseaux.Network.reducedIncidence_transpose_mulVec_eq_full
#print axioms Theorie.Reseaux.Network.reducedIncidence_transpose_range_eq_cutSpace

end Theorie.Reseaux
