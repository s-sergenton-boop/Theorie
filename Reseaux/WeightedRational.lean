import Reseaux.WeightedTransferForms
import Reseaux.ZeroExtendRational

/-! # Exact rational representatives of weighted electrical quantities — IX.J.1 -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- H3. The weighted reduced Laplacian commutes with rational-to-real casting. -/
theorem Network.weightedReducedLaplacian_ratCast
    [Fintype E] (G : Network V E) (S : Finset V) (c : E → ℚ) :
    (G.weightedReducedLaplacian S c).map (Rat.castHom ℝ) =
      G.weightedReducedLaplacian S (fun e => (c e : ℝ)) := by
  ext i j
  change (Rat.castHom ℝ) (G.weightedLaplacian c i.val j.val) = _
  exact congrFun (congrFun (G.weightedLaplacian_map (Rat.castHom ℝ) c) i.val) j.val

/-- H3. Positive rational conductances give an invertible reduced Laplacian. -/
theorem Network.weightedReducedLaplacian_rat_isUnit
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℚ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, ∃ b ∈ S, G.Reaches v b) :
    IsUnit (G.weightedReducedLaplacian S c) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply matrix_mulVec_injective_of_map (Rat.castHom ℝ)
  rw [G.weightedReducedLaplacian_ratCast]
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply G.weightedReducedLaplacian_isUnit S
  · intro e
    exact_mod_cast hc e
  · exact hr

/-- H3. The inverse of the rational reduced Laplacian transports to the real inverse. -/
theorem Network.weightedReducedLaplacian_inverse_ratCast
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℚ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, ∃ b ∈ S, G.Reaches v b) :
    ((G.weightedReducedLaplacian S c)⁻¹).map (Rat.castHom ℝ) =
      (G.weightedReducedLaplacian S (fun e => (c e : ℝ)))⁻¹ := by
  let A := G.weightedReducedLaplacian S c
  let B := G.weightedReducedLaplacian S (fun e => (c e : ℝ))
  have hu : IsUnit A := G.weightedReducedLaplacian_rat_isUnit S c hc hr
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hq : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hd
  have hm : A.map (Rat.castHom ℝ) = B := G.weightedReducedLaplacian_ratCast S c
  have hprod : B * (A⁻¹).map (Rat.castHom ℝ) = 1 := by
    rw [← hm, ← Matrix.map_mul, hq, Matrix.map_one]
    · exact map_zero _
    · exact map_one _
  have hcR : ∀ e : E, 0 < (c e : ℝ) := by
    intro e
    exact_mod_cast hc e
  have hleft : B⁻¹ * B = 1 :=
    (G.weightedReducedLaplacian_inverse_spec S (fun e => (c e : ℝ)) hcR hr).2
  change (A⁻¹).map (Rat.castHom ℝ) = B⁻¹
  calc
    (A⁻¹).map (Rat.castHom ℝ) = 1 * (A⁻¹).map (Rat.castHom ℝ) := (one_mul _).symm
    _ = (B⁻¹ * B) * (A⁻¹).map (Rat.castHom ℝ) := by rw [hleft]
    _ = B⁻¹ * (B * (A⁻¹).map (Rat.castHom ℝ)) := mul_assoc _ _ _
    _ = B⁻¹ := by rw [hprod, mul_one]

/-- H3. Weighted currents commute with rational-to-real casting. -/
theorem Network.weightedCurrent_ratCast
    (G : Network V E) (c : E → ℚ) (p : V → ℚ) (e : E) :
    (G.weightedCurrent (K := ℚ) c p e : ℝ) =
      G.weightedCurrent (fun f => (c f : ℝ)) (fun v => (p v : ℝ)) e := by
  simp [Network.weightedCurrent]

/-- H3. The real grounded potential is the cast of its rational inverse formula. -/
theorem Network.weightedGroundedGeneralPotential_ratCast
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℚ) (g : V) (s : V → ℚ)
    (hc : ∀ e : E, 0 < c e) (hr : ∀ v : V, G.Reaches v g) :
    G.weightedGroundedGeneralPotential (fun e => (c e : ℝ)) g (fun v => (s v : ℝ)) =
      fun v => (Rat.castHom ℝ) (zeroExtend {g} ((G.weightedReducedLaplacian {g} c)⁻¹ *ᵥ
        (fun i => s i.val)) v) := by
  have ha : ∀ v : V, ∃ b ∈ ({g} : Finset V), G.Reaches v b :=
    fun v => ⟨g, Finset.mem_singleton_self g, hr v⟩
  let A := (G.weightedReducedLaplacian {g} c)⁻¹
  let x : {v : V // v ∉ ({g} : Finset V)} → ℚ := fun i => s i.val
  have hm := G.weightedReducedLaplacian_inverse_ratCast {g} c hc ha
  have hz : (fun i => (Rat.castHom ℝ) ((A *ᵥ x) i)) =
      A.map (Rat.castHom ℝ) *ᵥ (fun i => (x i : ℝ)) := by
    funext i
    exact (Rat.castHom ℝ).map_mulVec A x i
  funext v
  unfold Network.weightedGroundedGeneralPotential
  rw [zeroExtend_ratCast]
  change zeroExtend {g} ((G.weightedReducedLaplacian {g} (fun e => (c e : ℝ)))⁻¹ *ᵥ
    (fun i => (x i : ℝ))) v = zeroExtend {g} (fun i => (Rat.castHom ℝ) ((A *ᵥ x) i)) v
  rw [hz]
  change _ = zeroExtend {g} (((G.weightedReducedLaplacian {g} c)⁻¹).map
    (Rat.castHom ℝ) *ᵥ (fun i => (x i : ℝ))) v
  rw [hm]

/-- H3. Source transfer is the real cast of an exact rational pairing. -/
theorem Network.weightedSourceTransfer_ratCast
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℚ) (g : V) (s t : V → ℚ)
    (hc : ∀ e : E, 0 < c e) (hr : ∀ v : V, G.Reaches v g) :
    G.weightedSourceTransfer (fun e => (c e : ℝ)) g
      (fun v => (s v : ℝ)) (fun v => (t v : ℝ)) =
      (Rat.castHom ℝ) (∑ v : V, t v * zeroExtend {g}
        ((G.weightedReducedLaplacian {g} c)⁻¹ *ᵥ (fun i => s i.val)) v) := by
  rw [G.weightedSourceTransfer_eq_sum_mul_potential,
    G.weightedGroundedGeneralPotential_ratCast c g s hc hr]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul]
  rfl

/-- H3. The exact rational pairing is the reduced inverse dot product. -/
theorem Network.weightedSourceTransfer_inverse_ratCast
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (c : E → ℚ) (g : V) (s t : V → ℚ)
    (hc : ∀ e : E, 0 < c e) (hr : ∀ v : V, G.Reaches v g) :
    G.weightedSourceTransfer (fun e => (c e : ℝ)) g
      (fun v => (s v : ℝ)) (fun v => (t v : ℝ)) =
      (Rat.castHom ℝ) ((fun i : {v : V // v ∉ ({g} : Finset V)} => t i.val) ⬝ᵥ
        (G.weightedReducedLaplacian {g} c)⁻¹ *ᵥ (fun i => s i.val)) := by
  rw [G.weightedSourceTransfer_ratCast c g s t hc hr]
  congr 1
  symm
  apply dotProduct_restrict_zeroExtend

/-- H3. The real Dirichlet potential is the cast of the rational inverse formula. -/
theorem Network.weightedDirichletPotential_ratCast
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (S : Finset V) (c : E → ℚ) (q j : V → ℚ)
    (hc : ∀ e : E, 0 < c e)
    (hr : ∀ v : V, ∃ b ∈ S, G.Reaches v b) :
    G.weightedDirichletPotential S (fun e => (c e : ℝ))
      (fun v => (q v : ℝ)) (fun v => (j v : ℝ)) =
      (let b : V → ℚ := fun v => if v ∈ S then q v else 0
       let z := (G.weightedReducedLaplacian S c)⁻¹ *ᵥ
         (fun i : {v : V // v ∉ S} => j i.val - (G.weightedLaplacian c *ᵥ b) i.val)
       fun v => (Rat.castHom ℝ) (b v + zeroExtend S z v)) := by
  let b : V → ℚ := fun v => if v ∈ S then q v else 0
  let bR : V → ℝ := fun v => if v ∈ S then (q v : ℝ) else 0
  have hb : (fun v => (Rat.castHom ℝ) (b v)) = bR := by
    funext v
    by_cases hv : v ∈ S <;> simp [b, bR, hv]
  let A := G.weightedLaplacian c
  let AR := G.weightedLaplacian (fun e => (c e : ℝ))
  have hA : A.map (Rat.castHom ℝ) = AR := G.weightedLaplacian_map (Rat.castHom ℝ) c
  have hAb : (fun v => (Rat.castHom ℝ) ((A *ᵥ b) v)) = AR *ᵥ bR := by
    calc
      _ = A.map (Rat.castHom ℝ) *ᵥ (fun v => (Rat.castHom ℝ) (b v)) := by
        funext v
        exact (Rat.castHom ℝ).map_mulVec A b v
      _ = _ := by rw [hA, hb]
  let x : {v : V // v ∉ S} → ℚ := fun i => j i.val - (A *ᵥ b) i.val
  let xR : {v : V // v ∉ S} → ℝ := fun i => (j i.val : ℝ) - (AR *ᵥ bR) i.val
  have hx : (fun i => (Rat.castHom ℝ) (x i)) = xR := by
    funext i
    change (Rat.castHom ℝ) (j i.val - (A *ᵥ b) i.val) = _
    rw [map_sub]
    change (j i.val : ℝ) - (fun v => (Rat.castHom ℝ) ((A *ᵥ b) v)) i.val = xR i
    rw [hAb]
  let M := (G.weightedReducedLaplacian S c)⁻¹
  let MR := (G.weightedReducedLaplacian S (fun e => (c e : ℝ)))⁻¹
  have hM : M.map (Rat.castHom ℝ) = MR :=
    G.weightedReducedLaplacian_inverse_ratCast S c hc hr
  have hz : (fun i => (Rat.castHom ℝ) ((M *ᵥ x) i)) = MR *ᵥ xR := by
    calc
      _ = M.map (Rat.castHom ℝ) *ᵥ (fun i => (Rat.castHom ℝ) (x i)) := by
        funext i
        exact (Rat.castHom ℝ).map_mulVec M x i
      _ = _ := by rw [hM, hx]
  funext v
  change bR v + zeroExtend S (MR *ᵥ xR) v =
    (Rat.castHom ℝ) (b v + zeroExtend S (M *ᵥ x) v)
  rw [map_add, zeroExtend_ratCast]
  change bR v + zeroExtend S (MR *ᵥ xR) v =
    (fun w => (Rat.castHom ℝ) (b w)) v +
      zeroExtend S (fun i => (Rat.castHom ℝ) ((M *ᵥ x) i)) v
  rw [hb, hz]

section WeightedRationalElectricalValues

variable [Fintype V] [Fintype E]

/-- H3. Rational conductances give a rational unit-voltage potential. -/
theorem Network.weightedUnitPotential_exists_rat
    (G : Network V E) (c : E → ℚ) (a b : V)
    (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
    (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    ∃ p : V → ℚ, G.weightedUnitPotential (fun e => (c e : ℝ)) a b
      (fun e => by exact_mod_cast hc e) hne hr = fun v => (p v : ℝ) := by
  classical
  have ha : ∀ v : V, ∃ w ∈ ({a, b} : Finset V), G.Reaches v w := by
    intro v
    rcases hr v with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
  let q : V → ℚ := fun v => if v = a then 1 else 0
  let S : Finset V := {a, b}
  let d : V → ℚ := fun v => if v ∈ S then q v else 0
  let z := (G.weightedReducedLaplacian S c)⁻¹ *ᵥ
    (fun i : {v : V // v ∉ S} => 0 - (G.weightedLaplacian c *ᵥ d) i.val)
  refine ⟨fun v => d v + zeroExtend S z v, ?_⟩
  have h := G.weightedDirichletPotential_ratCast S c q (fun _ => 0) hc ha
  have hq : (fun v => (q v : ℝ)) = fun v => if v = a then 1 else 0 := by
    funext v
    by_cases hv : v = a <;> simp [q, hv]
  rw [hq] at h
  simpa [Network.weightedUnitPotential, S, d, z] using h

/-- H3. Effective conductance is the cast of a rational Laplacian injection. -/
theorem Network.weightedEffectiveConductance_exists_rat
    (G : Network V E) (c : E → ℚ) (a b : V)
    (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
    (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    ∃ C : ℚ, G.weightedEffectiveConductance (fun e => (c e : ℝ)) a b
      (fun e => by exact_mod_cast hc e) hne hr = (C : ℝ) := by
  obtain ⟨p, hp⟩ := G.weightedUnitPotential_exists_rat c a b hc hne hr
  refine ⟨(G.weightedLaplacian c *ᵥ p) a, ?_⟩
  unfold Network.weightedEffectiveConductance
  rw [hp]
  have h := (Rat.castHom ℝ).map_mulVec (G.weightedLaplacian c) p a
  rw [G.weightedLaplacian_map (Rat.castHom ℝ) c] at h
  exact h.symm

/-- H3. Effective resistance is the cast of an exact rational inverse. -/
theorem Network.weightedEffectiveResistance_exists_rat
    (G : Network V E) (c : E → ℚ) (a b : V)
    (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
    (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    ∃ R : ℚ, G.weightedEffectiveResistance (fun e => (c e : ℝ)) a b
      (fun e => by exact_mod_cast hc e) hne hr hab = (R : ℝ) := by
  obtain ⟨C, hC⟩ := G.weightedEffectiveConductance_exists_rat c a b hc hne hr
  refine ⟨C⁻¹, ?_⟩
  unfold Network.weightedEffectiveResistance
  rw [hC, Rat.cast_inv]

end WeightedRationalElectricalValues

section WeightedRationalUnitFlow

variable [Fintype V] [Fintype E]

/-- H3. The unit-injection potential admits an exact rational representative. -/
theorem Network.weightedUnitCurrentPotential_exists_rat
    (G : Network V E) (c : E → ℚ) (a b : V)
    (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
    (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    ∃ p : V → ℚ, G.weightedUnitCurrentPotential (fun e => (c e : ℝ)) a b
      (fun e => by exact_mod_cast hc e) hne hr hab = fun v => (p v : ℝ) := by
  obtain ⟨u, hu⟩ := G.weightedUnitPotential_exists_rat c a b hc hne hr
  obtain ⟨C, hC⟩ := G.weightedEffectiveConductance_exists_rat c a b hc hne hr
  refine ⟨fun v => u v / C, ?_⟩
  unfold Network.weightedUnitCurrentPotential
  rw [hu, hC]
  funext v
  simp only [Rat.cast_div]

/-- H3. The unit electrical flow admits an exact rational representative. -/
theorem Network.weightedUnitFlow_exists_rat
    (G : Network V E) (c : E → ℚ) (a b : V)
    (hc : ∀ e : E, 0 < c e) (hne : a ≠ b)
    (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    ∃ j : E → ℚ, G.weightedUnitFlow (fun e => (c e : ℝ)) a b
      (fun e => by exact_mod_cast hc e) hne hr hab = fun e => (j e : ℝ) := by
  obtain ⟨p, hp⟩ := G.weightedUnitCurrentPotential_exists_rat c a b hc hne hr hab
  refine ⟨G.weightedCurrent (K := ℚ) c p, ?_⟩
  unfold Network.weightedUnitFlow
  rw [hp]
  funext e
  exact (G.weightedCurrent_ratCast c p e).symm

end WeightedRationalUnitFlow

end Theorie.Reseaux

#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_ratCast
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_rat_isUnit
#print axioms Theorie.Reseaux.Network.weightedReducedLaplacian_inverse_ratCast
#print axioms Theorie.Reseaux.Network.weightedCurrent_ratCast
#print axioms Theorie.Reseaux.Network.weightedGroundedGeneralPotential_ratCast
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_ratCast
#print axioms Theorie.Reseaux.Network.weightedSourceTransfer_inverse_ratCast
#print axioms Theorie.Reseaux.Network.weightedDirichletPotential_ratCast
#print axioms Theorie.Reseaux.Network.weightedUnitPotential_exists_rat
#print axioms Theorie.Reseaux.Network.weightedEffectiveConductance_exists_rat
#print axioms Theorie.Reseaux.Network.weightedEffectiveResistance_exists_rat
#print axioms Theorie.Reseaux.Network.weightedUnitCurrentPotential_exists_rat
#print axioms Theorie.Reseaux.Network.weightedUnitFlow_exists_rat
