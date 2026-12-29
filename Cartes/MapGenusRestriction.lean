import Cartes.MapGenus
import Cartes.MapStableRestriction

open scoped BigOperators

namespace Theorie.Reseaux

open PermutationOrbits

universe u

variable {E : Type u}

section GenusSeparation

variable [Finite E]

theorem exists_genus_separated (M : RotationMap E) (P : E → Prop) :
    ∃ N : RotationMap E, combinatorialGenus N ≤ combinatorialGenus M ∧
      (∀ d : Dart E, P d.1 → P (N.rotation d).1) ∧
      restrictedMap N P = restrictedMap M P := by
  classical
  by_cases hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1
  · exact ⟨M, le_rfl, hs, rfl⟩
  · push Not at hs
    obtain ⟨d, hd, hn⟩ := hs
    let Q : Dart E → Prop := fun z => P z.1
    let x : Subtype Q := ⟨d, hd⟩
    let y := returnPredecessor M.rotation Q x
    have hc := returnPredecessor_crossing M.rotation Q x hn
    have hab : d ≠ y := hc.2.1
    have hv : M.vertexOf d = M.vertexOf y :=
      (M.vertexOf_eq_iff d y).mpr hc.1
    let N := vertexSwitch M d y
    have hng : combinatorialGenus N ≤ combinatorialGenus M :=
      combinatorialGenus_split_le M d y hab hv
    have hlt : vertexDeficit N < vertexDeficit M := vertexDeficit_split_lt M d y hab hv
    have hi : inducedPerm N.rotation Q = inducedPerm M.rotation Q :=
      swapReturn_inducedPerm_eq M.rotation Q x
    have hr : restrictedMap N P = restrictedMap M P := by
      unfold restrictedMap
      rw [hi]
    obtain ⟨L, hl, hpres, he⟩ := exists_genus_separated N P
    exact ⟨L, hl.trans hng, hpres, he.trans hr⟩
termination_by vertexDeficit M
decreasing_by exact hlt

end GenusSeparation

variable (M : RotationMap E)

section StableRestrictionGenus

variable [Finite E]

theorem combinatorialGenus_restricted_of_stable_le (P : E → Prop)
    (hs : ∀ d : Dart E, P d.1 → P (M.rotation d).1) :
    combinatorialGenus (restrictedMap M P) ≤ combinatorialGenus M := by
  classical
  let := Fintype.ofFinite (Component M)
  let := Fintype.ofFinite (Component (restrictedMap M P))
  have hg : ∀ c : Component (restrictedMap M P),
      combinatorialGenus (componentMap (restrictedMap M P) c) =
        combinatorialGenus (componentMap M (restrictedComponentInclusion M P hs c)) := by
    intro c
    apply (combinatorialGenus_eq_iff _ _).mpr
    rw [componentMap_componentCount, (restrictedComponentIso M P hs c).euler_eq]
    have he := euler_eq_two_components_sub_genus
      (componentMap M (restrictedComponentInclusion M P hs c))
    rw [componentMap_componentCount] at he
    exact he
  let i : Component (restrictedMap M P) ↪ Component M :=
    ⟨restrictedComponentInclusion M P hs, restrictedComponentInclusion_injective M P hs⟩
  rw [combinatorialGenus_components (restrictedMap M P), combinatorialGenus_components M]
  simp only [hg]
  calc
    (∑ c : Component (restrictedMap M P),
        combinatorialGenus (componentMap M (restrictedComponentInclusion M P hs c))) =
        ∑ c ∈ Finset.univ.map i, combinatorialGenus (componentMap M c) := by
          rw [Finset.sum_map]
          rfl
    _ ≤ ∑ c : Component M, combinatorialGenus (componentMap M c) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem combinatorialGenus_restricted_le (P : E → Prop) :
    combinatorialGenus (restrictedMap M P) ≤ combinatorialGenus M := by
  obtain ⟨N, hn, hs, he⟩ := exists_genus_separated M P
  rw [← he]
  exact (combinatorialGenus_restricted_of_stable_le N P hs).trans hn

end StableRestrictionGenus

end Theorie.Reseaux
