import Reseaux.WeightedReducedLaplacian

/-! # Weighted Dirichlet problem — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Uniqueness for the weighted Dirichlet problem under boundary accessibility. -/
theorem Network.weightedDirichlet_unique
    [Fintype V] [Fintype E]
    (G : Network V E) (S : Set V) (c : E → ℝ)
    (p q : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b)
    (hS : ∀ a ∈ S, p a = q a)
    (hD : ∀ a : V, a ∉ S →
      (G.weightedLaplacian c *ᵥ p) a = (G.weightedLaplacian c *ᵥ q) a) :
    p = q := by
  classical
  let u : V → ℝ := p - q
  have hb : ∀ a ∈ S, u a = 0 := by
    intro a ha
    change p a - q a = 0
    exact sub_eq_zero.mpr (hS a ha)
  have hi : ∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ u) a = 0 := by
    intro a ha
    change (G.weightedLaplacian c *ᵥ (p - q)) a = 0
    rw [Matrix.mulVec_sub]
    change (G.weightedLaplacian c *ᵥ p) a - (G.weightedLaplacian c *ᵥ q) a = 0
    exact sub_eq_zero.mpr (hD a ha)
  have he : G.weightedEnergy c u = 0 := by
    rw [← G.weightedLaplacian_quadratic_eq_energy c u]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a ∈ S
    · rw [hb a ha, zero_mul]
    · rw [hi a ha, mul_zero]
  have hcurrent := (G.weightedEnergy_eq_zero_iff c u hc).mp he
  funext a
  obtain ⟨b, hbS, hr⟩ := hreach a
  have hh := G.potential_eq_of_reaches u hcurrent hr
  rw [hb b hbS] at hh
  exact sub_eq_zero.mp hh

/-- Totalized inverse construction. Its interpretation as the unique electrical
    Dirichlet solution requires positive conductances and boundary accessibility,
    as in weightedDirichletPotential_spec. -/
noncomputable def Network.weightedDirichletPotential
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (q j : V → ℝ) : V → ℝ :=
  let b : V → ℝ := fun v => if v ∈ S then q v else 0
  let rhs : {v : V // v ∉ S} → ℝ := fun v => j v.val - (G.weightedLaplacian c *ᵥ b) v.val
  b + zeroExtend S ((G.weightedReducedLaplacian S c)⁻¹ *ᵥ rhs)

/-- The inverse construction solves the weighted Dirichlet problem. -/
theorem Network.weightedDirichletPotential_spec
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (q j : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b) :
    (∀ a ∈ S, G.weightedDirichletPotential S c q j a = q a) ∧
    (∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ G.weightedDirichletPotential S c q j) a = j a) := by
  classical
  let b : V → ℝ := fun v => if v ∈ S then q v else 0
  let rhs : {v : V // v ∉ S} → ℝ := fun v => j v.val - (G.weightedLaplacian c *ᵥ b) v.val
  let z : {v : V // v ∉ S} → ℝ := (G.weightedReducedLaplacian S c)⁻¹ *ᵥ rhs
  have hz : G.weightedReducedLaplacian S c *ᵥ z = rhs := by
    change G.weightedReducedLaplacian S c *ᵥ ((G.weightedReducedLaplacian S c)⁻¹ *ᵥ rhs) = rhs
    rw [Matrix.mulVec_mulVec, (G.weightedReducedLaplacian_inverse_spec S c hc hreach).1, Matrix.one_mulVec]
  change (∀ a ∈ S, (b + zeroExtend S z) a = q a) ∧
    (∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ (b + zeroExtend S z)) a = j a)
  constructor
  · intro a ha
    change b a + zeroExtend S z a = q a
    simp [b, ha, zeroExtend_boundary S z ha]
  · intro a ha
    rw [Matrix.mulVec_add]
    change (G.weightedLaplacian c *ᵥ b) a + (G.weightedLaplacian c *ᵥ zeroExtend S z) a = j a
    let v : {v : V // v ∉ S} := ⟨a, ha⟩
    have hh := congrFun hz v
    rw [G.weightedReducedLaplacian_mulVec S c z v] at hh
    change (G.weightedLaplacian c *ᵥ zeroExtend S z) a = j a - (G.weightedLaplacian c *ᵥ b) a at hh
    rw [hh]
    ring

/-- Existence and uniqueness for the weighted Dirichlet problem. -/
theorem Network.existsUnique_weightedDirichlet
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (q j : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b) :
    ∃! p : V → ℝ, (∀ a ∈ S, p a = q a) ∧
      (∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ p) a = j a) := by
  have hs := G.weightedDirichletPotential_spec S c q j hc hreach
  refine ⟨G.weightedDirichletPotential S c q j, hs, ?_⟩
  intro p hp
  apply G.weightedDirichlet_unique (S : Set V) c p (G.weightedDirichletPotential S c q j) hc hreach
  · intro a ha
    exact (hp.1 a ha).trans (hs.1 a ha).symm
  · intro a ha
    exact (hp.2 a ha).trans (hs.2 a ha).symm

/-- Every weighted Dirichlet solution satisfies the reduced inverse formula. -/
theorem Network.weightedDirichlet_interior_eq_inv
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (q j p : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b)
    (hS : ∀ a ∈ S, p a = q a)
    (hD : ∀ a : V, a ∉ S → (G.weightedLaplacian c *ᵥ p) a = j a) :
    (fun v : {v : V // v ∉ S} => p v.val) =
      (G.weightedReducedLaplacian S c)⁻¹ *ᵥ
        (fun v : {v : V // v ∉ S} => j v.val -
          (G.weightedLaplacian c *ᵥ (fun a => if a ∈ S then q a else 0)) v.val) := by
  have hs := G.weightedDirichletPotential_spec S c q j hc hreach
  have hp : p = G.weightedDirichletPotential S c q j := by
    apply G.weightedDirichlet_unique (S : Set V) c p (G.weightedDirichletPotential S c q j) hc hreach
    · intro a ha
      exact (hS a ha).trans (hs.1 a ha).symm
    · intro a ha
      exact (hD a ha).trans (hs.2 a ha).symm
  rw [hp]
  funext v
  unfold Network.weightedDirichletPotential
  change (if v.val ∈ S then q v.val else 0) +
    zeroExtend S ((G.weightedReducedLaplacian S c)⁻¹ *ᵥ
      (fun w : {w : V // w ∉ S} => j w.val -
        (G.weightedLaplacian c *ᵥ (fun a => if a ∈ S then q a else 0)) w.val)) v.val = _
  rw [ite_eq_right v.property, zeroExtend_interior, zero_add]

/-- A balanced injection on a connected network admits a grounded weighted potential. -/
theorem Network.exists_weightedGroundedPotential
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (g : V) (c : E → ℝ) (j : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ v : V, G.Reaches v g)
    (hj : (∑ v : V, j v) = 0) :
    ∃ p : V → ℝ, p g = 0 ∧ G.weightedLaplacian c *ᵥ p = j := by
  classical
  have ha : ∀ a : V, ∃ b : V, b ∈ ({g} : Finset V) ∧ G.Reaches a b := by
    intro a
    exact ⟨g, Finset.mem_singleton_self g, hreach a⟩
  let p : V → ℝ := G.weightedDirichletPotential {g} c (fun _ => 0) j
  have hs := G.weightedDirichletPotential_spec {g} c (fun _ => 0) j hc ha
  have hpg : p g = 0 := hs.1 g (Finset.mem_singleton_self g)
  have hi : ∀ v : V, v ≠ g → (G.weightedLaplacian c *ᵥ p) v = j v := by
    intro v hv
    exact hs.2 v (by simpa using hv)
  let d : V → ℝ := fun v => (G.weightedLaplacian c *ᵥ p) v - j v
  have hd : (∑ v : V, d v) = 0 := by
    simp only [d, Finset.sum_sub_distrib, G.sum_weightedLaplacian_mulVec c p, hj, sub_self]
  have hg : (∑ v : V, d v) = d g := by
    apply Finset.sum_eq_single g
    · intro v _ hv
      exact sub_eq_zero.mpr (hi v hv)
    · intro h
      exact (h (Finset.mem_univ g)).elim
  have hzero : d g = 0 := hg.symm.trans hd
  refine ⟨p, hpg, ?_⟩
  funext v
  by_cases hv : v = g
  · subst v
    exact sub_eq_zero.mp hzero
  · exact hi v hv

/-- On a connected network, weighted potentials with equal injections differ by a constant. -/
theorem Network.weightedLaplacian_mulVec_eq_iff_add_const
    [Fintype V] [Fintype E]
    (G : Network V E) (c : E → ℝ) (p q : V → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hconn : ∀ a b : V, G.Reaches a b) :
    G.weightedLaplacian c *ᵥ p = G.weightedLaplacian c *ᵥ q ↔
      ∃ k : ℝ, ∀ v : V, p v = q v + k := by
  classical
  constructor
  · intro h
    have hz : G.weightedLaplacian c *ᵥ (p - q) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    have hk := (G.weightedLaplacian_mulVec_eq_zero_iff_reaches c (p - q) hc).mp hz
    by_cases hn : Nonempty V
    · obtain ⟨g⟩ := hn
      refine ⟨p g - q g, ?_⟩
      intro v
      have hh := hk v g (hconn v g)
      change p v - q v = p g - q g at hh
      linarith
    · refine ⟨0, ?_⟩
      intro v
      exact (hn ⟨v⟩).elim
  · rintro ⟨k, hk⟩
    have hp : p = q + (fun _ : V => k) := by
      funext v
      exact hk v
    rw [hp, Matrix.mulVec_add, G.weightedLaplacian_mulVec_const c k, add_zero]

/-- H1. The weighted Dirichlet inverse formula specializes to ordinary Laplacians. -/
theorem Network.weightedDirichletPotential_one
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (q j : V → ℝ) :
    G.weightedDirichletPotential S (fun _ : E => 1) q j =
      (let b : V → ℝ := fun v => if v ∈ S then q v else 0
       b + zeroExtend S ((G.reducedLaplacian S ℝ)⁻¹ *ᵥ
         (fun v : {v : V // v ∉ S} => j v.val - (G.laplacian ℝ *ᵥ b) v.val))) := by
  unfold Network.weightedDirichletPotential
  rw [G.weightedReducedLaplacian_one, G.weightedLaplacian_one]

section Reorientation

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- H2. The weighted Dirichlet potential is orientation independent. -/
theorem Network.weightedDirichletPotential_reorient
    (G : Network V E) (S : Finset V) (c : E → ℝ) (m : E → Bool) (q j : V → ℝ) :
    (G.reorient m).weightedDirichletPotential S c q j =
      G.weightedDirichletPotential S c q j := by
  unfold Network.weightedDirichletPotential
  rw [G.weightedReducedLaplacian_reorient, G.weightedLaplacian_reorient]

end Reorientation

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedDirichlet_unique
#print axioms Theorie.Reseaux.Network.weightedDirichletPotential
#print axioms Theorie.Reseaux.Network.weightedDirichletPotential_spec
#print axioms Theorie.Reseaux.Network.existsUnique_weightedDirichlet
#print axioms Theorie.Reseaux.Network.weightedDirichlet_interior_eq_inv
#print axioms Theorie.Reseaux.Network.exists_weightedGroundedPotential
#print axioms Theorie.Reseaux.Network.weightedLaplacian_mulVec_eq_iff_add_const
#print axioms Theorie.Reseaux.Network.weightedDirichletPotential_one
#print axioms Theorie.Reseaux.Network.weightedDirichletPotential_reorient
