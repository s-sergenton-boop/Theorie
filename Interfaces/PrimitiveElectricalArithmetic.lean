import Interfaces.ComponentDeterminant
import Interfaces.EffectiveQuantities
import Reseaux.ElectricalArithmetic

/-! # Primitive dimensions and electrical counts

A compatible connected network gives a common integral multiplier of the
actual primitive dimensions, not only of the reduced aspect ratio.
No perfection, simplicity, or embedding is assumed.
-/

namespace Theorie.Pavages

open Theorie.Reseaux HorizontalSides

variable {W H : ℝ} {n : ℕ}

theorem Tiling.primitive_counts_of_network (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Network V (Fin n)) (top bot : V) (hne : top ≠ bot)
    (hr : ∀ v, G.Reaches v bot) (p : V → ℝ)
    (htop : p top = H) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hcur : ∀ i, G.current p i = (T.tile i).side)
    (hflux : G.divergence p top = W) :
    ∃ m : ℕ, 0 < m ∧ (G.spanningTrees bot).card = m*w ∧
      (G.rootedSpanningForests {top,bot}).card = m*h := by
  classical
  have hd := T.height_dvd_det_of_network hp hh G bot top p hbot htop
    (fun v hb ht => hkir v ht hb) hcur
  rw [G.reducedLaplacian_int_det_natAbs_eq_card_rootedSpanningForests] at hd
  rw [show ({bot,top} : Finset V) = {top,bot} by ext v; simp [or_comm]] at hd
  obtain ⟨m,hm⟩ := hd
  have ha : ∀ v, G.Reaches v top ∨ G.Reaches v bot := fun v => Or.inr (hr v)
  have hf := G.twoForestCount_pos_of_access top bot ha
  have hmpos : 0 < m := by
    by_contra hn
    have hz : m = 0 := by omega
    rw [hz, mul_zero] at hm
    omega
  have hF : ((G.rootedSpanningForests {top,bot}).card : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  have hH : (h : ℝ) ≠ 0 := by
    rw [← hh]
    exact T.height_pos.ne'
  have he : ((G.spanningTrees bot).card : ℝ) /
      ((G.rootedSpanningForests {top,bot}).card : ℝ) = (w : ℝ) / (h : ℝ) := by
    rw [← G.effectiveConductance_eq_tree_forest_ratio top bot hne ha,
      T.effectiveConductance_eq_of_network G top bot hne ha p htop hbot hkir hflux, hw, hh]
  have hc := (div_eq_div_iff hF hH).mp he
  rw [hm] at hc
  push_cast at hc
  have htR : ((G.spanningTrees bot).card : ℝ) * (h : ℝ) =
      ((m : ℝ) * (w : ℝ)) * (h : ℝ) := hc.trans (by ring)
  refine ⟨m,hmpos,?_,by simpa [Nat.mul_comm] using hm⟩
  exact_mod_cast (mul_right_cancel₀ hH htR)

/-- Arithmetic refinement and completion identity, for the same multiplier. -/
theorem Tiling.primitive_counts_and_factor_of_network (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Network V (Fin n)) (top bot : V) (hne : top ≠ bot)
    (hr : ∀ v, G.Reaches v bot) (p : V → ℝ)
    (htop : p top = H) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hcur : ∀ i, G.current p i = (T.tile i).side)
    (hflux : G.divergence p top = W) :
    ∃ m : ℕ, 0 < m ∧ (G.spanningTrees bot).card = m*w ∧
      (G.rootedSpanningForests {top,bot}).card = m*h ∧
      G.treeForestFactor top bot = m * Nat.gcd w h ∧
      ((G.addPolarEdge top bot).spanningTrees top).card = m*(w+h) := by
  obtain ⟨m,hm,ht,hf⟩ := T.primitive_counts_of_network hp hw hh G top bot hne hr p
    htop hbot hkir hcur hflux
  refine ⟨m,hm,ht,hf,?_,?_⟩
  · rw [Network.treeForestFactor, ht, hf, Nat.gcd_mul_left]
  · rw [G.card_polarTrees_eq_add top bot hne, G.spanningTrees_eq top bot, ht, hf, Nat.mul_add]

/-- The factor is divisible by the gcd of the primitive dimensions. -/
theorem Tiling.primitive_dimension_gcd_dvd_factor (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ))
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : Network V (Fin n)) (top bot : V) (hne : top ≠ bot)
    (hr : ∀ v, G.Reaches v bot) (p : V → ℝ)
    (htop : p top = H) (hbot : p bot = 0)
    (hkir : ∀ v, v ≠ top → v ≠ bot → G.divergence p v = 0)
    (hcur : ∀ i, G.current p i = (T.tile i).side)
    (hflux : G.divergence p top = W) :
    Nat.gcd w h ∣ G.treeForestFactor top bot := by
  obtain ⟨m,_,_,_,hm,_⟩ := T.primitive_counts_and_factor_of_network hp hw hh
    G top bot hne hr p htop hbot hkir hcur hflux
  exact ⟨m,by simpa [Nat.mul_comm] using hm⟩

/-- Specialization to the existing horizontal level network. -/
theorem Tiling.primitive_level_counts (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ (T.levelNetwork.spanningTrees T.bottomLevel).card = m*w ∧
      (T.levelNetwork.rootedSpanningForests {T.topLevel,T.bottomLevel}).card = m*h ∧
      T.levelNetwork.treeForestFactor T.topLevel T.bottomLevel = m * Nat.gcd w h ∧
      ((T.levelNetwork.addPolarEdge T.topLevel T.bottomLevel).spanningTrees T.topLevel).card =
        m*(w+h) := by
  classical
  have hne : T.topLevel ≠ T.bottomLevel := by
    intro he
    have hh' := congrArg Subtype.val he
    change H = 0 at hh'
    exact T.height_pos.ne' hh'
  refine T.primitive_counts_and_factor_of_network hp hw hh T.levelNetwork
    T.topLevel T.bottomLevel hne T.levelNetwork_reaches_bottom
    (Tiling.levelPotential (T := T)) rfl rfl ?_ T.levelNetwork_current T.levelNetwork_top
  intro v ht hb
  have h0 : v.val ≠ 0 := fun he => hb (Subtype.ext he)
  have hH : v.val ≠ H := fun he => ht (Subtype.ext he)
  have hv := T.level_bounds v
  exact T.levelNetwork_kirchhoff v (lt_of_le_of_ne hv.1 (Ne.symm h0))
    (lt_of_le_of_ne hv.2 hH)

/-- The same result for actual horizontal components, with no identification
of distinct components at equal heights. -/
theorem Tiling.primitive_component_counts (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ)) :
    letI : Fintype (HComponent T) := @Fintype.ofFinite _ (finite_components T)
    letI : DecidableEq (HComponent T) := Classical.decEq _
    ∃ m : ℕ, 0 < m ∧ ((componentNetwork T).spanningTrees (bottomPole T)).card = m*w ∧
      ((componentNetwork T).rootedSpanningForests {topPole T,bottomPole T}).card = m*h ∧
      (componentNetwork T).treeForestFactor (topPole T) (bottomPole T) = m * Nat.gcd w h ∧
      (((componentNetwork T).addPolarEdge (topPole T) (bottomPole T)).spanningTrees
        (topPole T)).card = m*(w+h) := by
  classical
  let : Fintype (HComponent T) := @Fintype.ofFinite _ (finite_components T)
  exact T.primitive_counts_and_factor_of_network hp hw hh (componentNetwork T)
    (topPole T) (bottomPole T) (topPole_ne_bottomPole T)
    (fun v => componentNetwork_connected T v (bottomPole T)) (componentPotential T)
    (componentPotential_top T) (componentPotential_bottom T)
    (fun v ht hb => componentNetwork_kirchhoff T v hb ht)
    (componentNetwork_current T) (componentNetwork_top T)

/-- Natural absolute values of the two-pole minors are the forest counts. -/
theorem Tiling.levelReducedDet_eq_forestCount (T : Tiling W H n) :
    T.levelReducedDet.natAbs =
      (T.levelNetwork.rootedSpanningForests {T.topLevel,T.bottomLevel}).card := by
  classical
  unfold Tiling.levelReducedDet
  rw [T.levelNetwork.reducedLaplacian_int_det_natAbs_eq_card_rootedSpanningForests,
    show ({T.bottomLevel,T.topLevel} : Finset T.Level) = {T.topLevel,T.bottomLevel} by
      ext v
      simp [or_comm]]

/-- The coefficient of the primitive height can be read from the determinant. -/
noncomputable def Tiling.levelElectricalMultiplier (T : Tiling W H n) (h : ℕ) : ℕ :=
  T.levelReducedDet.natAbs / h

theorem Tiling.primitive_level_multiplier (T : Tiling W H n)
    (hp : T.IsPrimitive) {w h : ℕ} (hw : W = (w : ℝ)) (hh : H = (h : ℝ)) :
    0 < T.levelElectricalMultiplier h ∧
      (T.levelNetwork.spanningTrees T.bottomLevel).card = T.levelElectricalMultiplier h*w ∧
      (T.levelNetwork.rootedSpanningForests {T.topLevel,T.bottomLevel}).card =
        T.levelElectricalMultiplier h*h ∧
      T.levelNetwork.treeForestFactor T.topLevel T.bottomLevel =
        T.levelElectricalMultiplier h * Nat.gcd w h := by
  classical
  obtain ⟨m,hm,ht,hf,hg,_⟩ := T.primitive_level_counts hp hw hh
  have hpos : 0 < h := by
    have hh' := T.height_pos
    rw [hh] at hh'
    exact_mod_cast hh'
  have he : T.levelElectricalMultiplier h = m := by
    rw [Tiling.levelElectricalMultiplier, T.levelReducedDet_eq_forestCount, hf]
    exact Nat.mul_div_cancel m hpos
  rw [he]
  exact ⟨hm,ht,hf,hg⟩

/-- Characterization of integral common multiples of normalized primitive
currents, independent of the actual network. -/
theorem Tiling.primitive_current_denominator_iff (T : Tiling W H n)
    (hp : T.IsPrimitive) (d D : ℕ) (hd : 0 < d) :
    (∀ i : Fin n, ∃ z : ℤ, (D : ℝ) * ((T.tile i).side / (d : ℝ)) = (z : ℝ)) ↔ d ∣ D := by
  obtain ⟨a,ha,hg⟩ := hp
  constructor
  · intro hs
    have hi (i : Fin n) : ∃ z : ℤ, ((D : ℤ) : ℝ) * ((a i : ℝ)/(d : ℝ)) = (z : ℝ) := by
      simpa only [Int.cast_natCast, ← ha i] using hs i
    simpa using dvd_natAbs_of_primitive_ratios a d (D : ℤ) hd hg hi
  · rintro ⟨k,rfl⟩ i
    refine ⟨(k : ℤ) * (a i : ℤ),?_⟩
    rw [ha i]
    push_cast
    have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    calc
      (d : ℝ) * (k : ℝ) * ((a i : ℝ) / (d : ℝ)) =
          ((d : ℝ) * (a i : ℝ) / (d : ℝ)) * (k : ℝ) := by ring
      _ = (k : ℝ) * (a i : ℝ) := by
        have hc : (d : ℝ) * (a i : ℝ) / (d : ℝ) = (a i : ℝ) :=
          (div_eq_iff hdn).2 (by ring)
        rw [hc, mul_comm]

#print axioms Tiling.primitive_counts_of_network
#print axioms Tiling.primitive_counts_and_factor_of_network
#print axioms Tiling.primitive_dimension_gcd_dvd_factor
#print axioms Tiling.primitive_level_counts
#print axioms Tiling.primitive_component_counts
#print axioms Tiling.levelReducedDet_eq_forestCount
#print axioms Tiling.levelElectricalMultiplier
#print axioms Tiling.primitive_level_multiplier
#print axioms Tiling.primitive_current_denominator_iff

end Theorie.Pavages
