import Fondations.EuclideanIntegralLattices
import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-!
# Intrinsic dual lattices

Dual lattices and nondegeneracy in the intrinsic Euclidean span.
-/

noncomputable section

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators Matrix

variable {E : Type*} [Fintype E]

/-- Dual lattice in the intrinsic real span. -/
def intrinsicDualLattice (L : Submodule ℤ (E → ℤ)) :
    Submodule ℤ (euclideanSpan L) :=
  LinearMap.BilinForm.dualSubmodule (innerₗ (euclideanSpan L)) (intrinsicLattice L)

/-- Membership in the intrinsic dual is characterized by integral pairings with every lattice vector. -/
theorem mem_intrinsicDualLattice_iff (L : Submodule ℤ (E → ℤ))
    (x : euclideanSpan L) :
    x ∈ intrinsicDualLattice L ↔
      ∀ y ∈ intrinsicLattice L, ∃ n : ℤ, inner ℝ x y = (n : ℝ) := by
  simp only [intrinsicDualLattice, LinearMap.BilinForm.mem_dualSubmodule,
    Submodule.mem_one, innerₗ_apply_apply]
  constructor <;> intro h y hy <;> obtain ⟨n, hn⟩ := h y hy <;> exact ⟨n, hn.symm⟩

/-- An integral lattice is contained in its intrinsic dual lattice. -/
theorem intrinsicLattice_le_dual (L : Submodule ℤ (E → ℤ)) :
    intrinsicLattice L ≤ intrinsicDualLattice L := by
  intro x hx
  apply (mem_intrinsicDualLattice_iff L x).mpr
  intro y hy
  exact euclideanLattice_inner_integral L x.val y.val hx hy

/-- The real inner product on the intrinsic span is nondegenerate. -/
theorem intrinsicInner_nondegenerate (L : Submodule ℤ (E → ℤ)) :
    (innerₗ (euclideanSpan L)).Nondegenerate := by
  constructor <;> intro x hx <;>
    exact by have h := hx x; change inner ℝ x x = 0 at h; simpa using h

end Theorie.Reseaux
