import Reseaux.ForestEnumeration
import Reseaux.EffectiveResistanceProperties
import Mathlib.Tactic.FinCases

/-! # Two-vertex unit networks
Both vertices are boundary vertices. Loops are retained, and edges crossing
between the two vertices are counted with their indices, not by support. -/

open scoped BigOperators
namespace Theorie.Reseaux.Elementary

variable {E : Type*}

/-- The voltage-one pole is true; the voltage-zero pole is false. -/
def twoPoleVoltage (v : Bool) : ℝ := if v then 1 else 0

theorem twoPole_access (G : Network Bool E) (v : Bool) :
    G.Reaches v true ∨ G.Reaches v false := by
  cases v
  · exact Or.inr Relation.ReflTransGen.refl
  · exact Or.inl Relation.ReflTransGen.refl

theorem twoPole_voltage_spec [Fintype E] (G : Network Bool E) :
    G.IsUnitPotential true false twoPoleVoltage := by
  refine ⟨rfl, rfl, ?_⟩
  intro v ht hf
  cases v
  · exact (hf rfl).elim
  · exact (ht rfl).elim

theorem twoPole_unitPotential [Fintype E] (G : Network Bool E) :
    G.unitPotential true false (by decide) (twoPole_access G) = twoPoleVoltage :=
  G.unitPotential_unique true false (twoPole_access G) _ _
    (G.unitPotential_spec true false (by decide) (twoPole_access G)) (twoPole_voltage_spec G)

/-- All indexed edges joining the two distinct vertices. -/
def crossingEdges [Fintype E] (G : Network Bool E) : Finset E :=
  Finset.univ.filter (fun e => G.tail e ≠ G.head e)

theorem twoPole_current (G : Network Bool E) (e : E) :
    G.current twoPoleVoltage e =
      if G.tail e = G.head e then 0 else if G.tail e then 1 else -1 := by
  cases ht : G.tail e <;> cases hh : G.head e <;>
    norm_num [Network.current, twoPoleVoltage, ht, hh]

theorem twoPole_abs_current (G : Network Bool E) (e : E) :
    |G.current twoPoleVoltage e| = if G.tail e = G.head e then 0 else 1 := by
  cases ht : G.tail e <;> cases hh : G.head e <;>
    norm_num [Network.current, twoPoleVoltage, ht, hh]

theorem twoPole_active_iff [Fintype E] (G : Network Bool E) (e : E) :
    G.current twoPoleVoltage e ≠ 0 ↔ e ∈ crossingEdges G := by
  cases ht : G.tail e <;> cases hh : G.head e <;>
    norm_num [Network.current, twoPoleVoltage, crossingEdges, ht, hh]

theorem twoPole_energy [Fintype E] (G : Network Bool E) :
    G.energy twoPoleVoltage = ((crossingEdges G).card : ℝ) := by
  classical
  calc
    G.energy twoPoleVoltage = ∑ e : E, (if G.tail e ≠ G.head e then (1 : ℝ) else 0) := by
      unfold Network.energy
      apply Finset.sum_congr rfl
      intro e _
      cases ht : G.tail e <;> cases hh : G.head e <;>
        norm_num [Network.current, twoPoleVoltage, ht, hh]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [crossingEdges]

theorem twoPole_conductance [Fintype E] (G : Network Bool E) :
    G.effectiveConductance true false (by decide) (twoPole_access G) =
      ((crossingEdges G).card : ℝ) := by
  rw [G.effectiveConductance_eq_energy, twoPole_unitPotential]
  exact twoPole_energy G

theorem twoPole_reaches_iff [Fintype E] (G : Network Bool E) :
    G.Reaches true false ↔ 0 < (crossingEdges G).card := by
  constructor
  · intro h
    have hp := G.effectiveConductance_pos true false (by decide) (twoPole_access G) h
    rw [twoPole_conductance] at hp
    exact_mod_cast hp
  · intro h
    by_contra hn
    have hz := (G.effectiveConductance_eq_zero_iff true false (by decide)
      (twoPole_access G)).mpr hn
    rw [twoPole_conductance] at hz
    exact (ne_of_gt h) (by exact_mod_cast hz)

theorem twoPole_resistance [Fintype E] (G : Network Bool E) (h : G.Reaches true false) :
    G.effectiveResistance true false (by decide) (twoPole_access G) h =
      (((crossingEdges G).card : ℝ))⁻¹ := by
  unfold Network.effectiveResistance
  rw [twoPole_conductance]

theorem twoPole_rootedForests [Fintype E] [DecidableEq E] (G : Network Bool E) :
    G.rootedSpanningForests {true, false} = {∅} := by
  classical
  have hB : ∀ v : Bool, v ∈ ({true, false} : Finset Bool) := by
    intro v
    cases v <;> simp
  let : IsEmpty {v : Bool // v ∉ ({true, false} : Finset Bool)} :=
    ⟨fun v => v.property (hB v.val)⟩
  ext S
  rw [G.mem_rootedSpanningForests, (G.restrictEdges S).isRootedForest_iff_reachesBoundary_card]
  simp only [Finset.mem_singleton]
  constructor
  · intro h
    apply Finset.card_eq_zero.mp
    simpa [Fintype.card_coe] using h.2
  · intro h
    subst S
    refine ⟨?_, ?_⟩
    · intro v
      exact ⟨v, hB v, Relation.ReflTransGen.refl⟩
    · simp

theorem twoPole_forest_count [Fintype E] [DecidableEq E] (G : Network Bool E) :
    (G.rootedSpanningForests {true, false}).card = 1 := by
  rw [twoPole_rootedForests]; simp

theorem twoPole_tree_count [Fintype E] [DecidableEq E] (G : Network Bool E) :
    (G.spanningTrees false).card = (crossingEdges G).card := by
  have h := G.effectiveConductance_eq_tree_forest_ratio true false (by decide) (twoPole_access G)
  rw [twoPole_conductance, twoPole_forest_count] at h
  simp only [Nat.cast_one, div_one] at h
  exact_mod_cast h.symm

/-- A bundle of equally oriented edges, including the empty bundle. -/
def parallelNetwork (E : Type*) : Network Bool E where
  tail _ := true
  head _ := false

theorem parallel_crossingEdges [Fintype E] : crossingEdges (parallelNetwork E) = Finset.univ := by
  ext e
  simp [crossingEdges, parallelNetwork]

theorem parallel_current (e : E) : (parallelNetwork E).current twoPoleVoltage e = 1 := by
  norm_num [parallelNetwork, Network.current, twoPoleVoltage]

theorem parallel_conductance [Fintype E] :
    (parallelNetwork E).effectiveConductance true false (by decide)
      (twoPole_access (parallelNetwork E)) = (Fintype.card E : ℝ) := by
  rw [twoPole_conductance, parallel_crossingEdges, Finset.card_univ]

theorem parallel_tree_count [Fintype E] [DecidableEq E] :
    ((parallelNetwork E).spanningTrees false).card = Fintype.card E := by
  rw [twoPole_tree_count, parallel_crossingEdges, Finset.card_univ]

theorem parallel_reaches_iff [Fintype E] :
    (parallelNetwork E).Reaches true false ↔ 0 < Fintype.card E := by
  rw [twoPole_reaches_iff, parallel_crossingEdges, Finset.card_univ]


/-- Two oppositely oriented parallel edges and one loop. -/
def mixedNetwork : Network Bool (Fin 3) where
  tail e := if e = 0 then true else false
  head e := if e = 1 then true else false

theorem mixed_currents :
    mixedNetwork.current twoPoleVoltage 0 = 1 ∧
    mixedNetwork.current twoPoleVoltage 1 = -1 ∧
    mixedNetwork.current twoPoleVoltage 2 = 0 := by
  change (1 : ℝ) - 0 = 1 ∧ (0 : ℝ) - 1 = -1 ∧ (0 : ℝ) - 0 = 0
  norm_num

theorem mixed_crossingEdges : crossingEdges mixedNetwork = {0, 1} := by
  ext e
  fin_cases e <;> norm_num [crossingEdges, mixedNetwork]

theorem mixed_conductance : mixedNetwork.effectiveConductance true false (by decide)
    (twoPole_access mixedNetwork) = 2 := by
  rw [twoPole_conductance, mixed_crossingEdges]; norm_num

theorem mixed_tree_count : (mixedNetwork.spanningTrees false).card = 2 := by
  rw [twoPole_tree_count, mixed_crossingEdges]; decide

theorem mixed_forest_count : (mixedNetwork.rootedSpanningForests {true, false}).card = 1 :=
  twoPole_forest_count mixedNetwork

end Theorie.Reseaux.Elementary

#print axioms Theorie.Reseaux.Elementary.twoPoleVoltage
#print axioms Theorie.Reseaux.Elementary.twoPole_access
#print axioms Theorie.Reseaux.Elementary.twoPole_voltage_spec
#print axioms Theorie.Reseaux.Elementary.twoPole_unitPotential
#print axioms Theorie.Reseaux.Elementary.crossingEdges
#print axioms Theorie.Reseaux.Elementary.twoPole_current
#print axioms Theorie.Reseaux.Elementary.twoPole_abs_current
#print axioms Theorie.Reseaux.Elementary.twoPole_active_iff
#print axioms Theorie.Reseaux.Elementary.twoPole_energy
#print axioms Theorie.Reseaux.Elementary.twoPole_conductance
#print axioms Theorie.Reseaux.Elementary.twoPole_reaches_iff
#print axioms Theorie.Reseaux.Elementary.twoPole_resistance
#print axioms Theorie.Reseaux.Elementary.twoPole_rootedForests
#print axioms Theorie.Reseaux.Elementary.twoPole_forest_count
#print axioms Theorie.Reseaux.Elementary.twoPole_tree_count
#print axioms Theorie.Reseaux.Elementary.parallelNetwork
#print axioms Theorie.Reseaux.Elementary.parallel_crossingEdges
#print axioms Theorie.Reseaux.Elementary.parallel_current
#print axioms Theorie.Reseaux.Elementary.parallel_conductance
#print axioms Theorie.Reseaux.Elementary.parallel_tree_count
#print axioms Theorie.Reseaux.Elementary.parallel_reaches_iff
#print axioms Theorie.Reseaux.Elementary.mixedNetwork
#print axioms Theorie.Reseaux.Elementary.mixed_currents
#print axioms Theorie.Reseaux.Elementary.mixed_crossingEdges
#print axioms Theorie.Reseaux.Elementary.mixed_conductance
#print axioms Theorie.Reseaux.Elementary.mixed_tree_count
#print axioms Theorie.Reseaux.Elementary.mixed_forest_count
