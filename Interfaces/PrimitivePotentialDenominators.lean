import Interfaces.PrimitiveElectricalArithmetic
import Reseaux.GroundedIntegerSystems

/-! # Exact denominators for primitive tilings
The unit-voltage potential has common denominator the primitive height,
and the unit-current potential the primitive width. The grounded integer
source is solvable precisely at multiples of that width.
-/

open scoped Matrix

namespace Theorie.Pavages

open Theorie.Reseaux HorizontalSides

variable {W H : ℝ} {n : ℕ}

/-- Only grounding, reachability and the primitive edge currents are needed. -/
theorem Tiling.primitive_potential_denominator_iff (T : Tiling W H n)
    (hp : T.IsPrimitive) {V : Type*} (G : Network V (Fin n)) (bot : V)
    (p : V → ℝ) (hb : p bot = 0) (hr : ∀ v, G.Reaches v bot)
    (hc : ∀ i, G.current p i = (T.tile i).side) (D d : ℕ) (hd : 0 < d) :
    ClearsDenominators D (fun v => p v / (d : ℝ)) ↔ d ∣ D := by
  have he : G.current (fun v => p v / (d : ℝ)) =
      fun i => (T.tile i).side / (d : ℝ) := by
    funext i
    rw [G.current_div_potential, hc i]
  rw [G.clearsDenominators_grounded_iff D (fun v => p v / (d : ℝ)) bot
    (by simp [hb]) hr, he]
  exact T.primitive_current_denominator_iff hp d D hd

/-- The normalized geometric potential supplies unit current at the top. -/
theorem Tiling.isUnitCurrentPotential_of_network (T : Tiling W H n)
    {V : Type*} [Fintype V] (G : Network V (Fin n)) (top bot : V)
    (p : V → ℝ) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hflux : G.divergence p top = W) :
    G.IsUnitCurrentPotential top bot (fun v => p v / W) := by
  refine ⟨?_,?_,?_⟩
  · simp [hbot]
  · rw [G.divergence_div,hflux,div_self T.width_pos.ne']
  · intro v ht hb
    rw [G.divergence_div,hkir v ht hb,zero_div]

/-- The unit-current solution is the scaled geometric potential. -/
theorem Tiling.unitCurrentPotential_eq_of_network (T : Tiling W H n)
    {V : Type*} [Fintype V] (G : Network V (Fin n)) (top bot : V)
    (hne : top ≠ bot) (hr : ∀ v, G.Reaches v bot)
    (p : V → ℝ) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hflux : G.divergence p top = W) :
    G.unitCurrentPotential top bot hne hr = fun v => p v / W :=
  G.unitCurrentPotential_unique top bot hr _ _
    (G.unitCurrentPotential_spec top bot hne hr)
    (T.isUnitCurrentPotential_of_network G top bot p hbot hkir hflux)

/-- The voltage-one solution is the geometric potential divided by the height. -/
theorem Tiling.unitPotential_eq_of_network (T : Tiling W H n)
    {V : Type*} [Fintype V] (G : Network V (Fin n)) (top bot : V)
    (hne : top ≠ bot) (hr : ∀ v, G.Reaches v bot)
    (p : V → ℝ) (htop : p top = H) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0) :
    G.unitPotential top bot hne (fun v => Or.inr (hr v)) = fun v => p v / H := by
  apply G.unitPotential_unique top bot (fun v => Or.inr (hr v))
  · exact G.unitPotential_spec top bot hne _
  · refine ⟨?_,?_,?_⟩
    · simp [htop,T.height_pos.ne']
    · simp [hbot]
    · intro v ht hb
      rw [G.divergence_div,hkir v ht hb,zero_div]

theorem Tiling.primitive_unitVoltage_denominator_of_network (T : Tiling W H n)
    (hp : T.IsPrimitive) {h : ℕ} (hh : H = (h : ℝ))
    {V : Type*} [Fintype V] (G : Network V (Fin n)) (top bot : V)
    (hne : top ≠ bot) (hr : ∀ v, G.Reaches v bot)
    (p : V → ℝ) (htop : p top = H) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hc : ∀ i, G.current p i = (T.tile i).side) (D : ℕ) :
    ClearsDenominators D (G.unitPotential top bot hne (fun v => Or.inr (hr v))) ↔ h ∣ D := by
  rw [T.unitPotential_eq_of_network G top bot hne hr p htop hbot hkir, hh]
  have hpos : 0 < h := by
    have he := T.height_pos
    rw [hh] at he
    exact_mod_cast he
  exact T.primitive_potential_denominator_iff hp G bot p hbot hr hc D h hpos

theorem Tiling.primitive_unitCurrent_denominator_of_network (T : Tiling W H n)
    (hp : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ))
    {V : Type*} [Fintype V] (G : Network V (Fin n)) (top bot : V)
    (hne : top ≠ bot) (hr : ∀ v, G.Reaches v bot)
    (p : V → ℝ) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hc : ∀ i, G.current p i = (T.tile i).side)
    (hflux : G.divergence p top = W) (D : ℕ) :
    ClearsDenominators D (G.unitCurrentPotential top bot hne hr) ↔ w ∣ D := by
  rw [T.unitCurrentPotential_eq_of_network G top bot hne hr p hbot hkir hflux,hw]
  have hpos : 0 < w := by
    have he := T.width_pos
    rw [hw] at he
    exact_mod_cast he
  exact T.primitive_potential_denominator_iff hp G bot p hbot hr hc D w hpos

/-- Natural multipliers admitting an integer solution of the grounded
source system are exactly multiples of the primitive width (zero included). -/
theorem Tiling.primitive_grounded_source_iff (T : Tiling W H n)
    (hp : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Network V (Fin n)) (top bot : V)
    (hr : ∀ v, G.Reaches v bot)
    (p : V → ℝ) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hc : ∀ i, G.current p i = (T.tile i).side)
    (hflux : G.divergence p top = W) (D : ℕ) :
    (∃ z : {v : V // v ∉ ({bot} : Finset V)} → ℤ,
      G.reducedLaplacian {bot} ℤ *ᵥ z = fun v => (D : ℤ) * groundedSource top bot v) ↔
      w ∣ D := by
  have hu := T.isUnitCurrentPotential_of_network G top bot p hbot hkir hflux
  rw [← G.grounded_source_multiple_iff top bot hr _ hu D,hw]
  have hpos : 0 < w := by
    have he := T.width_pos
    rw [hw] at he
    exact_mod_cast he
  exact T.primitive_potential_denominator_iff hp G bot p hbot hr hc D w hpos

/-- Geometric level potentials yield the exact denominator for any
positive natural scaling divisor, not merely the two normalizations. -/
theorem Tiling.primitive_level_potential_denominator_iff (T : Tiling W H n)
    (hp : T.IsPrimitive) (D d : ℕ) (hd : 0 < d) :
    ClearsDenominators D (fun v : T.Level => Tiling.levelPotential (T := T) v / (d : ℝ)) ↔ d ∣ D :=
  T.primitive_potential_denominator_iff hp T.levelNetwork T.bottomLevel
    (Tiling.levelPotential (T := T)) rfl T.levelNetwork_reaches_bottom
    T.levelNetwork_current D d hd

theorem Tiling.primitive_component_potential_denominator_iff (T : Tiling W H n)
    (hp : T.IsPrimitive) (D d : ℕ) (hd : 0 < d) :
    ClearsDenominators D (fun v : HComponent T => componentPotential T v / (d : ℝ)) ↔ d ∣ D :=
  T.primitive_potential_denominator_iff hp (componentNetwork T) (bottomPole T)
    (componentPotential T) (componentPotential_bottom T)
    (fun v => componentNetwork_connected T v (bottomPole T)) (componentNetwork_current T) D d hd

theorem Tiling.levelNetwork_kirchhoff_of_ne_poles (T : Tiling W H n) (v : T.Level)
    (ht : v ≠ T.topLevel) (hb : v ≠ T.bottomLevel) :
    T.levelNetwork.divergence (Tiling.levelPotential (T := T)) v = 0 := by
  have h0 : v.val ≠ 0 := fun he => hb (Subtype.ext he)
  have hH : v.val ≠ H := fun he => ht (Subtype.ext he)
  have hv := T.level_bounds v
  exact T.levelNetwork_kirchhoff v (lt_of_le_of_ne hv.1 (Ne.symm h0))
    (lt_of_le_of_ne hv.2 hH)

/-- The source vector for the level network has least positive annihilator w
in the cokernel; this is the integer-image statement prior to defining it. -/
theorem Tiling.primitive_level_grounded_source_iff (T : Tiling W H n)
    (hp : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ)) (D : ℕ) :
    (∃ z : {v : T.Level // v ∉ ({T.bottomLevel} : Finset T.Level)} → ℤ,
      T.levelNetwork.reducedLaplacian {T.bottomLevel} ℤ *ᵥ z =
        fun v => (D : ℤ) * groundedSource T.topLevel T.bottomLevel v) ↔ w ∣ D :=
  T.primitive_grounded_source_iff hp hw T.levelNetwork T.topLevel T.bottomLevel
    T.levelNetwork_reaches_bottom (Tiling.levelPotential (T := T)) rfl
    T.levelNetwork_kirchhoff_of_ne_poles T.levelNetwork_current T.levelNetwork_top D

theorem Tiling.primitive_component_grounded_source_iff (T : Tiling W H n)
    (hp : T.IsPrimitive) {w : ℕ} (hw : W = (w : ℝ)) (D : ℕ) :
    letI : Fintype (HComponent T) := @Fintype.ofFinite _ (finite_components T)
    letI : DecidableEq (HComponent T) := Classical.decEq _
    (∃ z : {v : HComponent T // v ∉ ({bottomPole T} : Finset (HComponent T))} → ℤ,
      (componentNetwork T).reducedLaplacian {bottomPole T} ℤ *ᵥ z =
        fun v => (D : ℤ) * groundedSource (topPole T) (bottomPole T) v) ↔ w ∣ D := by
  classical
  let : Fintype (HComponent T) := @Fintype.ofFinite _ (finite_components T)
  exact T.primitive_grounded_source_iff hp hw (componentNetwork T) (topPole T) (bottomPole T)
    (fun v => componentNetwork_connected T v (bottomPole T)) (componentPotential T)
    (componentPotential_bottom T) (fun v ht hb => componentNetwork_kirchhoff T v hb ht)
    (componentNetwork_current T) (componentNetwork_top T) D

#print axioms Tiling.primitive_potential_denominator_iff
#print axioms Tiling.isUnitCurrentPotential_of_network
#print axioms Tiling.unitCurrentPotential_eq_of_network
#print axioms Tiling.unitPotential_eq_of_network
#print axioms Tiling.primitive_unitVoltage_denominator_of_network
#print axioms Tiling.primitive_unitCurrent_denominator_of_network
#print axioms Tiling.primitive_grounded_source_iff
#print axioms Tiling.primitive_level_potential_denominator_iff
#print axioms Tiling.primitive_component_potential_denominator_iff
#print axioms Tiling.levelNetwork_kirchhoff_of_ne_poles
#print axioms Tiling.primitive_level_grounded_source_iff
#print axioms Tiling.primitive_component_grounded_source_iff

end Theorie.Pavages
