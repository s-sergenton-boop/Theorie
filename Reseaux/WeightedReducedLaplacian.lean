import Reseaux.WeightedEnergy

/-! # Reduced weighted Laplacian: positivity and invertibility — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Reduced multiplication agrees with full multiplication after zero extension. -/
theorem Network.weightedReducedLaplacian_mulVec
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V)
    {K : Type*} [CommRing K] (c : E → K)
    (z : {v : V // v ∉ S} → K) (v : {v : V // v ∉ S}) :
    (G.weightedReducedLaplacian S c *ᵥ z) v =
      (G.weightedLaplacian c *ᵥ zeroExtend S z) v.val := by
  change (∑ j : {j : V // j ∉ S}, G.weightedLaplacian c v.val j.val * z j) =
    ∑ j : V, G.weightedLaplacian c v.val j * zeroExtend S z j
  let f : V → K := fun j => G.weightedLaplacian c v.val j * zeroExtend S z j
  calc
    (∑ j : {j : V // j ∉ S}, G.weightedLaplacian c v.val j.val * z j) =
        ∑ j : {j : V // j ∉ S}, f j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, zeroExtend_interior]
    _ = ∑ j ∈ (Finset.univ : Finset V).filter (fun j => j ∉ S), f j := by
      exact (Finset.sum_subtype _ (fun j => by simp) f).symm
    _ = ∑ j : V, f j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · simp [hj, f, zeroExtend_boundary S z hj]
      · simp [hj]
    _ = _ := rfl

/-- The reduced weighted Laplacian is positive definite under boundary accessibility. -/
theorem Network.weightedReducedLaplacian_posDef
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b) :
    (G.weightedReducedLaplacian S c).PosDef := by
  classical
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (G.weightedReducedLaplacian S c)ᴴ = G.weightedReducedLaplacian S c
    ext i j
    change star (G.weightedLaplacian c j.val i.val) = G.weightedLaplacian c i.val j.val
    rw [star_trivial]
    exact congrFun (congrFun (G.weightedLaplacian_transpose c) i.val) j.val
  · intro z hz
    let p : V → ℝ := zeroExtend S z
    have he : 0 < G.weightedEnergy c p := by
      have hn := G.weightedEnergy_nonneg c p (fun e => (hc e).le)
      by_contra h
      have hzero : G.weightedEnergy c p = 0 := le_antisymm (le_of_not_gt h) hn
      have hcurrent := (G.weightedEnergy_eq_zero_iff c p hc).mp hzero
      apply hz
      funext v
      obtain ⟨b, hb, hr⟩ := hreach v.val
      have hp := G.potential_eq_of_reaches p hcurrent hr
      change zeroExtend S z v.val = zeroExtend S z b at hp
      rw [zeroExtend_interior, zeroExtend_boundary S z hb] at hp
      exact hp
    have hq : (∑ v : {v : V // v ∉ S}, z v * (G.weightedReducedLaplacian S c *ᵥ z) v) =
        G.weightedEnergy c p := by
      rw [← G.weightedLaplacian_quadratic_eq_energy c p]
      let f : V → ℝ := fun v => p v * (G.weightedLaplacian c *ᵥ p) v
      calc
        (∑ v : {v : V // v ∉ S}, z v * (G.weightedReducedLaplacian S c *ᵥ z) v) =
            ∑ v : {v : V // v ∉ S}, f v.val := by
          apply Finset.sum_congr rfl
          intro v _
          simp only [f, p, zeroExtend_interior, G.weightedReducedLaplacian_mulVec S c z v]
        _ = ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ S), f v := by
          exact (Finset.sum_subtype _ (fun v => by simp) f).symm
        _ = ∑ v : V, f v := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : v ∈ S
          · simp [hv, f, p, zeroExtend_boundary S z hv]
          · simp [hv]
        _ = _ := rfl
    simpa [dotProduct, hq] using he

/-- The reduced weighted Laplacian is invertible. -/
theorem Network.weightedReducedLaplacian_isUnit
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b) :
    IsUnit (G.weightedReducedLaplacian S c) :=
  (G.weightedReducedLaplacian_posDef S c hc hreach).isUnit

/-- Multiplication by the reduced weighted Laplacian is injective. -/
theorem Network.weightedReducedLaplacian_injective
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b) :
    Function.Injective (G.weightedReducedLaplacian S c).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr (G.weightedReducedLaplacian_isUnit S c hc hreach)

/-- The reduced weighted Laplacian has positive determinant. -/
theorem Network.weightedReducedLaplacian_det_pos
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b) :
    0 < (G.weightedReducedLaplacian S c).det :=
  (G.weightedReducedLaplacian_posDef S c hc hreach).det_pos

/-- The reduced weighted Laplacian has nonzero determinant. -/
theorem Network.weightedReducedLaplacian_det_ne_zero
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b) :
    (G.weightedReducedLaplacian S c).det ≠ 0 :=
  ne_of_gt (G.weightedReducedLaplacian_det_pos S c hc hreach)

/-- The totalized matrix inverse is a genuine two-sided inverse. -/
theorem Network.weightedReducedLaplacian_inverse_spec
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e)
    (hreach : ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b) :
    (G.weightedReducedLaplacian S c) * (G.weightedReducedLaplacian S c)⁻¹ = 1 ∧
    (G.weightedReducedLaplacian S c)⁻¹ * (G.weightedReducedLaplacian S c) = 1 := by
  have hd : IsUnit (G.weightedReducedLaplacian S c).det :=
    isUnit_iff_ne_zero.mpr (G.weightedReducedLaplacian_det_ne_zero S c hc hreach)
  exact ⟨Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd⟩

/-- A component disjoint from the boundary forces the reduced determinant to vanish. -/
theorem Network.weightedReducedLaplacian_det_eq_zero_of_not_reaches
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (a : V)
    (ha : ∀ b : V, b ∈ S → ¬ G.Reaches a b) :
    (G.weightedReducedLaplacian S c).det = 0 := by
  classical
  let p : V → ℝ := fun v => if G.Reaches a v then 1 else 0
  let z : {v : V // v ∉ S} → ℝ := fun v => p v.val
  have hra : G.Reaches a a := Relation.ReflTransGen.refl
  have haS : a ∉ S := fun h => ha a h hra
  have hz : z ≠ 0 := by
    intro h
    have hh := congrFun h (⟨a, haS⟩ : {v : V // v ∉ S})
    simp [z, p, hra] at hh
  have hext : zeroExtend S z = p := by
    funext v
    by_cases hv : v ∈ S
    · rw [zeroExtend_boundary S z hv]
      simp [p, ha v hv]
    · have hh := zeroExtend_interior S z (⟨v, hv⟩ : {v : V // v ∉ S})
      exact hh
  have hcurrent : G.weightedCurrent c p = 0 := by
    funext e
    have hstep : G.Step (G.tail e) (G.head e) := ⟨e, rfl, rfl⟩
    have hf : G.Reaches (G.tail e) (G.head e) :=
      Relation.ReflTransGen.single (Or.inl hstep)
    have hb : G.Reaches (G.head e) (G.tail e) :=
      Relation.ReflTransGen.single (Or.inr hstep)
    have hi : G.Reaches a (G.tail e) ↔ G.Reaches a (G.head e) :=
      ⟨fun h => h.trans hf, fun h => h.trans hb⟩
    change c e * (p (G.tail e) - p (G.head e)) = 0
    have hp : p (G.tail e) = p (G.head e) := by
      simp only [p, hi]
    rw [hp, sub_self, mul_zero]
  have hfull : G.weightedLaplacian c *ᵥ p = 0 := by
    rw [← G.incidence_weightedCurrent c p, hcurrent, Matrix.mulVec_zero]
  have hred : G.weightedReducedLaplacian S c *ᵥ z = 0 := by
    funext v
    rw [G.weightedReducedLaplacian_mulVec S c z v, hext, hfull]
    rfl
  by_contra hd
  have hu : IsUnit (G.weightedReducedLaplacian S c) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
  apply hz
  apply hinj
  rw [hred, Matrix.mulVec_zero]

/-- With positive conductances, invertibility is equivalent to boundary accessibility. -/
theorem Network.weightedReducedLaplacian_isUnit_iff
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    IsUnit (G.weightedReducedLaplacian S c) ↔
      ∀ a : V, ∃ b : V, b ∈ S ∧ G.Reaches a b := by
  classical
  constructor
  · intro hu a
    by_contra h
    have ha : ∀ b : V, b ∈ S → ¬ G.Reaches a b := by
      intro b hb hr
      exact h ⟨b, hb, hr⟩
    have hd := G.weightedReducedLaplacian_det_eq_zero_of_not_reaches S c a ha
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hd
  · intro hreach
    exact G.weightedReducedLaplacian_isUnit S c hc hreach

section ReducedSymmetry

variable [Fintype E]

/-- G3. The weighted reduced Laplacian is symmetric. -/
theorem Network.weightedReducedLaplacian_transpose
    (G : Network V E) (S : Finset V) (c : E → ℝ) :
    (G.weightedReducedLaplacian S c)ᵀ = G.weightedReducedLaplacian S c := by
  ext i j
  change G.weightedLaplacian c j.val i.val = G.weightedLaplacian c i.val j.val
  exact congrFun (congrFun (G.weightedLaplacian_transpose c) i.val) j.val

end ReducedSymmetry

section ReducedInverseSymmetry

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- G3. The totalized inverse of the weighted reduced Laplacian is symmetric. -/
theorem Network.weightedReducedLaplacian_inverse_transpose
    (G : Network V E) (S : Finset V) (c : E → ℝ) :
    ((G.weightedReducedLaplacian S c)⁻¹)ᵀ =
      (G.weightedReducedLaplacian S c)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, G.weightedReducedLaplacian_transpose]

end ReducedInverseSymmetry

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_mulVec
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_posDef
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_isUnit
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_injective
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_det_pos
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_det_ne_zero
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_inverse_spec
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_det_eq_zero_of_not_reaches
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_isUnit_iff
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_transpose
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_inverse_transpose
