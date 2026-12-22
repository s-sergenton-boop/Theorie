import Reseaux.GroupesCritiques.MonodromyPairing
import Reseaux.GroupesCritiques.CriticalDiscriminant
import Graphes.ReducedCutBasis

/-! # IX.K.4 — Jacobian and intrinsic discriminant pairings -/

noncomputable section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]

section DiscriminantCompatibility

variable [DecidableEq V] [DecidableEq E]

def jacobianCutDiscriminantEquiv (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    Jacobian G ≃ₗ[ℤ] IntrinsicDiscriminant G.intCutLattice :=
  (jacobianCriticalEquiv G b).trans (intrinsicCutCriticalEquiv G b hr).symm

def jacobianCycleDiscriminantEquiv (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    Jacobian G ≃ₗ[ℤ] IntrinsicDiscriminant G.intCycleLattice :=
  (jacobianCriticalEquiv G b).trans (intrinsicCycleCriticalEquiv G b hr).symm

theorem jacobianCutDiscriminantEquiv_incidence (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (z : E → ℤ) :
    jacobianCutDiscriminantEquiv G b hr (jacobianClass G (incidenceDivisor G z)) =
      intrinsicDiscriminantProjection G.intCutLattice z := by
  apply (intrinsicCutCriticalEquiv G b hr).injective
  simp only [jacobianCutDiscriminantEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [jacobianCriticalEquiv_class, divisorRestriction_incidence, intrinsicCutCriticalEquiv_class]

theorem jacobianCycleDiscriminantEquiv_incidence (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (z : E → ℤ) :
    jacobianCycleDiscriminantEquiv G b hr (jacobianClass G (incidenceDivisor G z)) =
      intrinsicDiscriminantProjection G.intCycleLattice z := by
  apply (intrinsicCycleCriticalEquiv G b hr).injective
  simp only [jacobianCycleDiscriminantEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [jacobianCriticalEquiv_class, divisorRestriction_incidence, intrinsicCycleCriticalEquiv_class]

omit [DecidableEq V] [DecidableEq E] in
theorem rationalDivisorRestriction_incidence (G : Network V E) (b : V) (z : E → ℤ) :
    rationalDivisorRestriction b (incidenceDivisor G z) =
      fun i => ((G.reducedIncidence {b} ℤ *ᵥ z) i : ℚ) := by
  funext i
  exact congrArg (fun u : {v : V // v ∉ ({b} : Finset V)} → ℤ => (u i : ℚ))
    (divisorRestriction_incidence G b z)

omit [DecidableEq E] in
theorem monodromyPair_cut_incidence (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (z w : E → ℤ) :
    monodromyPair G b hr (jacobianClass G (incidenceDivisor G z))
      (jacobianClass G (incidenceDivisor G w)) =
    intrinsicDiscriminantPair G.intCutLattice
      (intrinsicDiscriminantProjection G.intCutLattice z)
      (intrinsicDiscriminantProjection G.intCutLattice w) := by
  rw [monodromyPair_reducedInverse]
  simp only [intrinsicDiscriminantProjection, LinearMap.comp_apply]
  rw [intrinsicDiscriminantPair_inverseGram (reducedCutBasis G b hr),
    reducedCutBasis_ratGram, reducedCutBasis_projection_coordinates,
    reducedCutBasis_projection_coordinates, rationalDivisorRestriction_incidence,
    rationalDivisorRestriction_incidence]

theorem monodromyPair_cut (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (x y : Jacobian G) :
    monodromyPair G b hr x y =
      intrinsicDiscriminantPair G.intCutLattice
        (jacobianCutDiscriminantEquiv G b hr x)
        (jacobianCutDiscriminantEquiv G b hr y) := by
  obtain ⟨D, rfl⟩ := (principalDivisors G).mkQ_surjective x
  obtain ⟨F, rfl⟩ := (principalDivisors G).mkQ_surjective y
  obtain ⟨z, rfl⟩ := incidenceDivisor_surjective G b hr D
  obtain ⟨w, rfl⟩ := incidenceDivisor_surjective G b hr F
  change monodromyPair G b hr (jacobianClass G (incidenceDivisor G z))
    (jacobianClass G (incidenceDivisor G w)) = _
  rw [show (principalDivisors G).mkQ (incidenceDivisor G z) =
    jacobianClass G (incidenceDivisor G z) from rfl,
    show (principalDivisors G).mkQ (incidenceDivisor G w) =
    jacobianClass G (incidenceDivisor G w) from rfl]
  rw [jacobianCutDiscriminantEquiv_incidence, jacobianCutDiscriminantEquiv_incidence]
  exact monodromyPair_cut_incidence G b hr z w

theorem monodromyPair_cycle (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (x y : Jacobian G) :
    monodromyPair G b hr x y =
      -intrinsicDiscriminantPair G.intCycleLattice
        (jacobianCycleDiscriminantEquiv G b hr x)
        (jacobianCycleDiscriminantEquiv G b hr y) := by
  rw [monodromyPair_cut]
  obtain ⟨D, rfl⟩ := (principalDivisors G).mkQ_surjective x
  obtain ⟨F, rfl⟩ := (principalDivisors G).mkQ_surjective y
  obtain ⟨z, rfl⟩ := incidenceDivisor_surjective G b hr D
  obtain ⟨w, rfl⟩ := incidenceDivisor_surjective G b hr F
  change intrinsicDiscriminantPair G.intCutLattice
    (jacobianCutDiscriminantEquiv G b hr (jacobianClass G (incidenceDivisor G z)))
    (jacobianCutDiscriminantEquiv G b hr (jacobianClass G (incidenceDivisor G w))) =
    -intrinsicDiscriminantPair G.intCycleLattice
    (jacobianCycleDiscriminantEquiv G b hr (jacobianClass G (incidenceDivisor G z)))
    (jacobianCycleDiscriminantEquiv G b hr (jacobianClass G (incidenceDivisor G w)))
  rw [jacobianCutDiscriminantEquiv_incidence, jacobianCutDiscriminantEquiv_incidence,
    jacobianCycleDiscriminantEquiv_incidence, jacobianCycleDiscriminantEquiv_incidence]
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact intrinsicGraphicDiscriminantPair_sum_class G z w

end DiscriminantCompatibility

end Theorie.Reseaux
