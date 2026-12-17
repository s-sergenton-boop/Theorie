import Reseaux.EffectiveResistanceProperties
import Interfaces.LevelDirichlet
import Interfaces.ComponentPaths
import Interfaces.ComponentKirchhoff
import Pavages.Transpose

/-! # Effective quantities of squared rectangles

The geometric potential, divided by the height, is the unit potential.
Both horizontal networks have the same conductance and resistance.
No perfection, integrality, simplicity or planar embedding is required.
-/

namespace Theorie.Pavages

open Theorie.Reseaux HorizontalSides

variable {W H : ℝ} {n : ℕ}

/-- A network with the geometric boundary voltages and top flux has
    conductance equal to the aspect ratio. -/
theorem Tiling.effectiveConductance_eq_of_network (T : Tiling W H n)
    {V : Type*} [Fintype V] (G : Network V (Fin n)) (top bot : V)
    (hne : top ≠ bot) (hr : ∀ v : V, G.Reaches v top ∨ G.Reaches v bot)
    (p : V → ℝ) (htop : p top = H) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hflux : G.divergence p top = W) :
    G.effectiveConductance top bot hne hr = W / H := by
  have hu : G.IsUnitPotential top bot (fun v => p v / H) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [htop, T.height_pos.ne']
    · simp [hbot]
    · intro v hvtop hvbot
      rw [G.divergence_div, hkir v hvtop hvbot, zero_div]
  rw [G.effectiveConductance_eq_of_unitPotential top bot hne hr _ hu,
    G.divergence_div, hflux]

/-- Conductance of the horizontal level network. -/
noncomputable def Tiling.levelEffectiveConductance (T : Tiling W H n) : ℝ := by
  classical
  have hne : T.topLevel ≠ T.bottomLevel := by
    intro h
    have he := congrArg Subtype.val h
    change H = 0 at he
    exact T.height_pos.ne' he
  exact T.levelNetwork.effectiveConductance T.topLevel T.bottomLevel hne
    (fun v => Or.inr (T.levelNetwork_reaches_bottom v))

/-- Real effective resistance of the horizontal level network. -/
noncomputable def Tiling.levelEffectiveResistance (T : Tiling W H n) : ℝ := by
  classical
  have hne : T.topLevel ≠ T.bottomLevel := by
    intro h
    have he := congrArg Subtype.val h
    change H = 0 at he
    exact T.height_pos.ne' he
  exact T.levelNetwork.effectiveResistance T.topLevel T.bottomLevel hne
    (fun v => Or.inr (T.levelNetwork_reaches_bottom v))
    (T.levelNetwork_reaches_bottom T.topLevel)

/-- The level conductance is the width divided by the height. -/
theorem Tiling.levelEffectiveConductance_eq (T : Tiling W H n) :
    T.levelEffectiveConductance = W / H := by
  classical
  unfold Tiling.levelEffectiveConductance
  refine T.effectiveConductance_eq_of_network T.levelNetwork T.topLevel
    T.bottomLevel _ _ (Tiling.levelPotential (T := T)) rfl rfl ?_ T.levelNetwork_top
  intro v hvtop hvbot
  have h0 : v.val ≠ 0 := fun h => hvbot (Subtype.ext h)
  have hH : v.val ≠ H := fun h => hvtop (Subtype.ext h)
  have hb := T.level_bounds v
  exact T.levelNetwork_kirchhoff v
    (lt_of_le_of_ne hb.1 (Ne.symm h0)) (lt_of_le_of_ne hb.2 hH)

/-- The level resistance is the height divided by the width. -/
theorem Tiling.levelEffectiveResistance_eq (T : Tiling W H n) :
    T.levelEffectiveResistance = H / W := by
  classical
  change (T.levelEffectiveConductance)⁻¹ = H / W
  rw [T.levelEffectiveConductance_eq, inv_div]

/-- Conductance of the horizontal component network. -/
noncomputable def Tiling.componentEffectiveConductance (T : Tiling W H n) : ℝ := by
  classical
  letI : Finite (HComponent T) := finite_components T
  letI : Fintype (HComponent T) := Fintype.ofFinite _
  exact (componentNetwork T).effectiveConductance (topPole T) (bottomPole T)
    (topPole_ne_bottomPole T)
    (fun v => Or.inr (componentNetwork_connected T v (bottomPole T)))

/-- Real effective resistance of the horizontal component network. -/
noncomputable def Tiling.componentEffectiveResistance (T : Tiling W H n) : ℝ := by
  classical
  letI : Finite (HComponent T) := finite_components T
  letI : Fintype (HComponent T) := Fintype.ofFinite _
  exact (componentNetwork T).effectiveResistance (topPole T) (bottomPole T)
    (topPole_ne_bottomPole T)
    (fun v => Or.inr (componentNetwork_connected T v (bottomPole T)))
    (componentNetwork_connected T (topPole T) (bottomPole T))

/-- The component conductance is the width divided by the height. -/
theorem Tiling.componentEffectiveConductance_eq (T : Tiling W H n) :
    T.componentEffectiveConductance = W / H := by
  classical
  let : Finite (HComponent T) := finite_components T
  let : Fintype (HComponent T) := Fintype.ofFinite _
  unfold Tiling.componentEffectiveConductance
  exact T.effectiveConductance_eq_of_network (componentNetwork T)
    (topPole T) (bottomPole T) _ _ (componentPotential T)
    (componentPotential_top T) (componentPotential_bottom T)
    (fun v ht hb => componentNetwork_kirchhoff T v hb ht)
    (componentNetwork_top T)

/-- The component resistance is the height divided by the width. -/
theorem Tiling.componentEffectiveResistance_eq (T : Tiling W H n) :
    T.componentEffectiveResistance = H / W := by
  classical
  change (T.componentEffectiveConductance)⁻¹ = H / W
  rw [T.componentEffectiveConductance_eq, inv_div]

/-- Identifying equal geometric heights preserves conductance in this setting. -/
theorem Tiling.levelEffectiveConductance_eq_component (T : Tiling W H n) :
    T.levelEffectiveConductance = T.componentEffectiveConductance := by
  rw [T.levelEffectiveConductance_eq, T.componentEffectiveConductance_eq]

/-- The two horizontal networks have the same resistance. -/
theorem Tiling.levelEffectiveResistance_eq_component (T : Tiling W H n) :
    T.levelEffectiveResistance = T.componentEffectiveResistance := by
  rw [T.levelEffectiveResistance_eq, T.componentEffectiveResistance_eq]

/-- Transposition exchanges conductance and resistance of the level networks. -/
theorem Tiling.transpose_levelEffectiveConductance (T : Tiling W H n) :
    T.transpose.levelEffectiveConductance = T.levelEffectiveResistance := by
  rw [T.transpose.levelEffectiveConductance_eq, T.levelEffectiveResistance_eq]

/-- The other transposition identity for level networks. -/
theorem Tiling.transpose_levelEffectiveResistance (T : Tiling W H n) :
    T.transpose.levelEffectiveResistance = T.levelEffectiveConductance := by
  rw [T.transpose.levelEffectiveResistance_eq, T.levelEffectiveConductance_eq]

/-- Transposition exchanges conductance and resistance of component networks. -/
theorem Tiling.transpose_componentEffectiveConductance (T : Tiling W H n) :
    T.transpose.componentEffectiveConductance = T.componentEffectiveResistance := by
  rw [T.transpose.componentEffectiveConductance_eq, T.componentEffectiveResistance_eq]

/-- The other transposition identity for component networks. -/
theorem Tiling.transpose_componentEffectiveResistance (T : Tiling W H n) :
    T.transpose.componentEffectiveResistance = T.componentEffectiveConductance := by
  rw [T.transpose.componentEffectiveResistance_eq, T.componentEffectiveConductance_eq]

/-- The conductances of the two perpendicular level networks are reciprocal. -/
theorem Tiling.levelEffectiveConductance_mul_transpose (T : Tiling W H n) :
    T.levelEffectiveConductance * T.transpose.levelEffectiveConductance = 1 := by
  rw [T.levelEffectiveConductance_eq, T.transpose.levelEffectiveConductance_eq]
  rw [← inv_div W H]
  exact mul_inv_cancel₀ (div_ne_zero T.width_pos.ne' T.height_pos.ne')

/-- The conductances of the perpendicular component networks are reciprocal. -/
theorem Tiling.componentEffectiveConductance_mul_transpose (T : Tiling W H n) :
    T.componentEffectiveConductance * T.transpose.componentEffectiveConductance = 1 := by
  rw [T.componentEffectiveConductance_eq, T.transpose.componentEffectiveConductance_eq]
  rw [← inv_div W H]
  exact mul_inv_cancel₀ (div_ne_zero T.width_pos.ne' T.height_pos.ne')

#print axioms Tiling.effectiveConductance_eq_of_network
#print axioms Tiling.levelEffectiveConductance
#print axioms Tiling.levelEffectiveResistance
#print axioms Tiling.levelEffectiveConductance_eq
#print axioms Tiling.levelEffectiveResistance_eq
#print axioms Tiling.componentEffectiveConductance
#print axioms Tiling.componentEffectiveResistance
#print axioms Tiling.componentEffectiveConductance_eq
#print axioms Tiling.componentEffectiveResistance_eq
#print axioms Tiling.levelEffectiveConductance_eq_component
#print axioms Tiling.levelEffectiveResistance_eq_component
#print axioms Tiling.transpose_levelEffectiveConductance
#print axioms Tiling.transpose_levelEffectiveResistance
#print axioms Tiling.transpose_componentEffectiveConductance
#print axioms Tiling.transpose_componentEffectiveResistance
#print axioms Tiling.levelEffectiveConductance_mul_transpose
#print axioms Tiling.componentEffectiveConductance_mul_transpose

end Theorie.Pavages
