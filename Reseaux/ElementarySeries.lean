import Reseaux.ElementaryTwoPole
import Reseaux.EdgeReorientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Two bundles in series
The edge types are independent. The middle voltage is determined by the
Kirchhoff equation, with a separate nondegeneracy condition on the total
number of edges. No positivity of each bundle is required for conductance. -/

open scoped BigOperators
namespace Theorie.Reseaux.Elementary

variable {E F : Type*}

/-- Left bundle 0→1 and right bundle 1→2. -/
def seriesNetwork (E F : Type*) : Network (Fin 3) (E ⊕ F) where
  tail e := match e with | .inl _ => 0 | .inr _ => 1
  head e := match e with | .inl _ => 1 | .inr _ => 2

/-- An arbitrary middle voltage, with prescribed boundary values. -/
def seriesVoltage (x : ℝ) (v : Fin 3) : ℝ :=
  if v = 0 then 1 else if v = 1 then x else 0

theorem series_current_left (x : ℝ) (e : E) :
    (seriesNetwork E F).current (seriesVoltage x) (Sum.inl e) = 1 - x := by
  norm_num [Network.current, seriesNetwork, seriesVoltage]

theorem series_current_right (x : ℝ) (e : F) :
    (seriesNetwork E F).current (seriesVoltage x) (Sum.inr e) = x := by
  change x - 0 = x
  exact sub_zero x

section Finite
variable [Fintype E] [Fintype F]

theorem series_divergence_top (x : ℝ) :
    (seriesNetwork E F).divergence (seriesVoltage x) 0 = (Fintype.card E : ℝ) * (1 - x) := by
  classical
  norm_num [Network.divergence, Fintype.sum_sum_type, seriesNetwork,
    Network.current, seriesVoltage, Finset.sum_const, nsmul_eq_mul,
    (show (1 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide)]
  all_goals ring

theorem series_divergence_middle (x : ℝ) :
    (seriesNetwork E F).divergence (seriesVoltage x) 1 =
      (Fintype.card F : ℝ) * x - (Fintype.card E : ℝ) * (1 - x) := by
  classical
  norm_num [Network.divergence, Fintype.sum_sum_type, seriesNetwork,
    Network.current, seriesVoltage, Finset.sum_const, nsmul_eq_mul,
    (show (0 : Fin 3) ≠ 1 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide),
    (show (2 : Fin 3) ≠ 0 from by decide)]
  all_goals ring

theorem series_divergence_bottom (x : ℝ) :
    (seriesNetwork E F).divergence (seriesVoltage x) 2 = -(Fintype.card F : ℝ) * x := by
  classical
  norm_num [Network.divergence, Fintype.sum_sum_type, seriesNetwork,
    Network.current, seriesVoltage, Finset.sum_const, nsmul_eq_mul,
    (show (0 : Fin 3) ≠ 2 from by decide),
    (show (1 : Fin 3) ≠ 2 from by decide),
    (show (1 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide)]

theorem series_energy (x : ℝ) :
    (seriesNetwork E F).energy (seriesVoltage x) =
      (Fintype.card E : ℝ) * (1 - x)^2 + (Fintype.card F : ℝ) * x^2 := by
  classical
  simp [Network.energy, Fintype.sum_sum_type, series_current_left, series_current_right,
    Finset.sum_const, nsmul_eq_mul]

omit [Fintype E] [Fintype F] in
theorem series_access (h : Nonempty E ∨ Nonempty F) (v : Fin 3) :
    (seriesNetwork E F).Reaches v 0 ∨ (seriesNetwork E F).Reaches v 2 := by
  fin_cases v
  · exact Or.inl Relation.ReflTransGen.refl
  · rcases h with hE | hF
    · obtain ⟨e⟩ := hE
      exact Or.inl (Relation.ReflTransGen.single (Or.inr ⟨Sum.inl e, rfl, rfl⟩))
    · obtain ⟨e⟩ := hF
      exact Or.inr (Relation.ReflTransGen.single (Or.inl ⟨Sum.inr e, rfl, rfl⟩))
  · exact Or.inr Relation.ReflTransGen.refl

omit [Fintype E] [Fintype F] in
theorem series_reaches (hE : Nonempty E) (hF : Nonempty F) :
    (seriesNetwork E F).Reaches 0 2 := by
  obtain ⟨e⟩ := hE
  obtain ⟨f⟩ := hF
  have h₁ : (seriesNetwork E F).Reaches 0 1 :=
    Relation.ReflTransGen.single (Or.inl ⟨Sum.inl e, rfl, rfl⟩)
  have h₂ : (seriesNetwork E F).Reaches 1 2 :=
    Relation.ReflTransGen.single (Or.inl ⟨Sum.inr f, rfl, rfl⟩)
  exact h₁.trans h₂

theorem series_card_sum_pos (h : Nonempty E ∨ Nonempty F) :
    0 < (Fintype.card E : ℝ) + (Fintype.card F : ℝ) := by
  rcases h with hE | hF
  · have he : 0 < (Fintype.card E : ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr hE : 0 < Fintype.card E)
    have hf : 0 ≤ (Fintype.card F : ℝ) := by positivity
    linarith
  · have hf : 0 < (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr hF : 0 < Fintype.card F)
    have he : 0 ≤ (Fintype.card E : ℝ) := by positivity
    linarith

theorem series_voltage_spec (x : ℝ) :
    (seriesNetwork E F).IsUnitPotential 0 2 (seriesVoltage x) ↔
      (Fintype.card F : ℝ) * x = (Fintype.card E : ℝ) * (1 - x) := by
  constructor
  · intro h
    have hh := h.2.2 1 (by decide) (by decide)
    rw [series_divergence_middle] at hh
    exact sub_eq_zero.mp hh
  · intro h
    refine ⟨rfl, rfl, ?_⟩
    intro v h0 h2
    fin_cases v
    · exact (h0 rfl).elim
    · change (seriesNetwork E F).divergence (seriesVoltage x) 1 = 0
      rw [series_divergence_middle, h, sub_self]
    · exact (h2 rfl).elim

theorem series_voltage_ratio_spec (h : Nonempty E ∨ Nonempty F) :
    (seriesNetwork E F).IsUnitPotential 0 2
      (seriesVoltage ((Fintype.card E : ℝ) / ((Fintype.card E : ℝ) + (Fintype.card F : ℝ)))) := by
  apply (series_voltage_spec _).mpr
  have hne := ne_of_gt (series_card_sum_pos h)
  field_simp [hne]
  all_goals ring

theorem series_unitPotential (h : Nonempty E ∨ Nonempty F) :
    (seriesNetwork E F).unitPotential 0 2 (by decide) (series_access h) =
      seriesVoltage ((Fintype.card E : ℝ) / ((Fintype.card E : ℝ) + (Fintype.card F : ℝ))) :=
  (seriesNetwork E F).unitPotential_unique 0 2 (series_access h) _ _
    ((seriesNetwork E F).unitPotential_spec 0 2 (by decide) (series_access h))
    (series_voltage_ratio_spec h)

theorem series_conductance (h : Nonempty E ∨ Nonempty F) :
    (seriesNetwork E F).effectiveConductance 0 2 (by decide) (series_access h) =
      (Fintype.card E : ℝ) * (Fintype.card F : ℝ) /
        ((Fintype.card E : ℝ) + (Fintype.card F : ℝ)) := by
  rw [(seriesNetwork E F).effectiveConductance_eq_of_unitPotential 0 2 (by decide)
    (series_access h) _ (series_voltage_ratio_spec h), series_divergence_top]
  have hne := ne_of_gt (series_card_sum_pos h)
  field_simp [hne]
  all_goals ring

theorem series_resistance (hE : Nonempty E) (hF : Nonempty F) :
    (seriesNetwork E F).effectiveResistance 0 2 (by decide) (series_access (Or.inl hE))
      (series_reaches hE hF) = (Fintype.card E : ℝ)⁻¹ + (Fintype.card F : ℝ)⁻¹ := by
  unfold Network.effectiveResistance
  rw [series_conductance (Or.inl hE : Nonempty E ∨ Nonempty F)]
  have he : (Fintype.card E : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast (Fintype.card_pos_iff.mpr hE : 0 < Fintype.card E))
  have hf : (Fintype.card F : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast (Fintype.card_pos_iff.mpr hF : 0 < Fintype.card F))
  have hs := ne_of_gt (series_card_sum_pos (Or.inl hE : Nonempty E ∨ Nonempty F))
  field_simp [he, hf, hs]
  all_goals ring

theorem series_reoriented_energy (m : E ⊕ F → Bool) (x : ℝ) :
    ((seriesNetwork E F).reorient m).energy (seriesVoltage x) =
      (Fintype.card E : ℝ) * (1 - x)^2 + (Fintype.card F : ℝ) * x^2 := by
  rw [Network.reorient_energy, series_energy]

omit [Fintype E] [Fintype F] in
theorem series_reoriented_access (m : E ⊕ F → Bool) (h : Nonempty E ∨ Nonempty F)
    (v : Fin 3) : ((seriesNetwork E F).reorient m).Reaches v 0 ∨
      ((seriesNetwork E F).reorient m).Reaches v 2 := by
  rcases series_access h v with hv | hv
  · exact Or.inl (((seriesNetwork E F).reorient_reaches_iff m v 0).mpr hv)
  · exact Or.inr (((seriesNetwork E F).reorient_reaches_iff m v 2).mpr hv)

theorem series_reoriented_conductance (m : E ⊕ F → Bool) (h : Nonempty E ∨ Nonempty F) :
    ((seriesNetwork E F).reorient m).effectiveConductance 0 2 (by decide)
      (series_reoriented_access m h) =
      (Fintype.card E : ℝ) * (Fintype.card F : ℝ) /
        ((Fintype.card E : ℝ) + (Fintype.card F : ℝ)) := by
  rw [(seriesNetwork E F).reorient_conductance m 0 2 (by decide) (series_access h)
    (series_reoriented_access m h), series_conductance h]


/-- The only interior vertex is 1. -/
theorem series_interior_card :
    Fintype.card {v : Fin 3 // v ∉ ({0, 2} : Finset (Fin 3))} = 1 := by
  let e : {v : Fin 3 // v ∉ ({0, 2} : Finset (Fin 3))} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨1, by decide⟩
      left_inv := by
        intro v
        apply Subtype.ext
        rcases v with ⟨v, hv⟩
        change (1 : Fin 3) = v
        fin_cases v
        · exact (hv (by decide)).elim
        · rfl
        · exact (hv (by decide)).elim
      right_inv := by
        intro v
        exact Subsingleton.elim _ _ }
  exact (Fintype.card_congr e).trans (Fintype.card_fin 1)

/-- Rooted forests consist of exactly one indexed edge, from either bundle. -/
theorem series_rootedForests [DecidableEq E] [DecidableEq F] :
    (seriesNetwork E F).rootedSpanningForests {0, 2} =
      (Finset.univ : Finset (E ⊕ F)).powersetCard 1 := by
  classical
  ext S
  rw [(seriesNetwork E F).mem_rootedSpanningForests,
    ((seriesNetwork E F).restrictEdges S).isRootedForest_iff_reachesBoundary_card,
    series_interior_card, Fintype.card_coe, Finset.mem_powersetCard]
  constructor
  · intro h
    exact ⟨Finset.subset_univ _, h.2⟩
  · intro h
    refine ⟨?_, h.2⟩
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp h.2
    subst S
    intro v
    fin_cases v
    · exact ⟨0, by decide, Relation.ReflTransGen.refl⟩
    · cases e with
      | inl e =>
        exact ⟨0, by decide, Relation.ReflTransGen.single
          (Or.inr ⟨⟨Sum.inl e, Finset.mem_singleton_self _⟩, rfl, rfl⟩)⟩
      | inr e =>
        exact ⟨2, by decide, Relation.ReflTransGen.single
          (Or.inl ⟨⟨Sum.inr e, Finset.mem_singleton_self _⟩, rfl, rfl⟩)⟩
    · exact ⟨2, by decide, Relation.ReflTransGen.refl⟩

theorem series_forest_count [DecidableEq E] [DecidableEq F] :
    ((seriesNetwork E F).rootedSpanningForests {0, 2}).card =
      Fintype.card E + Fintype.card F := by
  rw [series_rootedForests, Finset.card_powersetCard, Nat.choose_one_right,
    Finset.card_univ, Fintype.card_sum]

theorem series_tree_count [DecidableEq E] [DecidableEq F] (h : Nonempty E ∨ Nonempty F) :
    ((seriesNetwork E F).spanningTrees 2).card = Fintype.card E * Fintype.card F := by
  have hh := (seriesNetwork E F).effectiveConductance_eq_tree_forest_ratio
    0 2 (by decide) (series_access h)
  rw [series_conductance h, series_forest_count, Nat.cast_add] at hh
  have hs := ne_of_gt (series_card_sum_pos h)
  have hh' := congrArg (fun x : ℝ => x * ((Fintype.card E : ℝ) + (Fintype.card F : ℝ))) hh
  simp only [div_mul_cancel₀ _ hs] at hh'
  exact_mod_cast hh'.symm

end Finite

/-- The two-edge path, as a specific instance of the series formulas. -/
theorem twoEdgePath_conductance :
    (seriesNetwork (Fin 1) (Fin 1)).effectiveConductance 0 2 (by decide)
      (series_access (Or.inl ⟨0⟩)) = (1 : ℝ) / 2 := by
  rw [series_conductance (E := Fin 1) (F := Fin 1) (Or.inl ⟨0⟩)]
  norm_num

theorem twoEdgePath_tree_count :
    ((seriesNetwork (Fin 1) (Fin 1)).spanningTrees 2).card = 1 := by
  rw [series_tree_count (E := Fin 1) (F := Fin 1) (Or.inl ⟨0⟩)]
  norm_num

theorem twoEdgePath_forest_count :
    ((seriesNetwork (Fin 1) (Fin 1)).rootedSpanningForests {0, 2}).card = 2 := by
  rw [series_forest_count]
  norm_num

/-- The middle vertex remains attached to one pole, but not to the other. -/
theorem oneBundleEmpty_conductance :
    (seriesNetwork (Fin 0) (Fin 2)).effectiveConductance 0 2 (by decide)
      (series_access (Or.inr ⟨0⟩)) = 0 := by
  rw [series_conductance (E := Fin 0) (F := Fin 2) (Or.inr ⟨0⟩)]
  norm_num

theorem bothBundlesEmpty_voltage (x : ℝ) :
    (seriesNetwork (Fin 0) (Fin 0)).IsUnitPotential 0 2 (seriesVoltage x) := by
  apply (series_voltage_spec _).mpr
  simp

end Theorie.Reseaux.Elementary

#print axioms Theorie.Reseaux.Elementary.seriesNetwork
#print axioms Theorie.Reseaux.Elementary.seriesVoltage
#print axioms Theorie.Reseaux.Elementary.series_current_left
#print axioms Theorie.Reseaux.Elementary.series_current_right
#print axioms Theorie.Reseaux.Elementary.series_divergence_top
#print axioms Theorie.Reseaux.Elementary.series_divergence_middle
#print axioms Theorie.Reseaux.Elementary.series_divergence_bottom
#print axioms Theorie.Reseaux.Elementary.series_energy
#print axioms Theorie.Reseaux.Elementary.series_access
#print axioms Theorie.Reseaux.Elementary.series_reaches
#print axioms Theorie.Reseaux.Elementary.series_card_sum_pos
#print axioms Theorie.Reseaux.Elementary.series_voltage_spec
#print axioms Theorie.Reseaux.Elementary.series_voltage_ratio_spec
#print axioms Theorie.Reseaux.Elementary.series_unitPotential
#print axioms Theorie.Reseaux.Elementary.series_conductance
#print axioms Theorie.Reseaux.Elementary.series_resistance
#print axioms Theorie.Reseaux.Elementary.series_reoriented_energy
#print axioms Theorie.Reseaux.Elementary.series_reoriented_access
#print axioms Theorie.Reseaux.Elementary.series_reoriented_conductance
#print axioms Theorie.Reseaux.Elementary.series_interior_card
#print axioms Theorie.Reseaux.Elementary.series_rootedForests
#print axioms Theorie.Reseaux.Elementary.series_forest_count
#print axioms Theorie.Reseaux.Elementary.series_tree_count
#print axioms Theorie.Reseaux.Elementary.twoEdgePath_conductance
#print axioms Theorie.Reseaux.Elementary.twoEdgePath_tree_count
#print axioms Theorie.Reseaux.Elementary.twoEdgePath_forest_count
#print axioms Theorie.Reseaux.Elementary.oneBundleEmpty_conductance
#print axioms Theorie.Reseaux.Elementary.bothBundlesEmpty_voltage
