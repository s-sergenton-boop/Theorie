import Fondations.EuclideanIntegralLattices
import Mathlib.Algebra.Ring.Int.Parity

namespace Theorie

open scoped BigOperators Matrix

section ConformalVectors

variable {E : Type*}

/-- Coordinatewise sign compatibility, allowing zero coordinates. -/
def Conformal (y x : E → ℤ) : Prop :=
  ∀ e, (0 < y e → 0 < x e) ∧ (y e < 0 → x e < 0)

/-- An integral vector has unit coefficients when every coordinate belongs to minus one, zero, or one. -/
def UnitCoefficients (y : E → ℤ) : Prop :=
  ∀ e, y e = -1 ∨ y e = 0 ∨ y e = 1

/-- Subtracting a sign-compatible, coordinatewise dominated vector preserves conformity and splits the absolute values without cancellation. -/
theorem conformal_sub_natAbs (x y : E → ℤ) (hc : Conformal y x)
    (hd : ∀ e, (y e).natAbs ≤ (x e).natAbs) :
    Conformal (x - y) x ∧
      ∀ e, (x e - y e).natAbs + (y e).natAbs = (x e).natAbs := by
  constructor
  · intro e
    have h := hc e
    have hle := hd e
    simp only [Pi.sub_apply]
    omega
  · intro e
    have h := hc e
    have hle := hd e
    omega

/-- Coordinatewise sign compatibility is transitive. -/
theorem conformal_trans {x y z : E → ℤ}
    (hzy : Conformal z y) (hyx : Conformal y x) : Conformal z x := by
  intro e
  exact ⟨fun h => (hyx e).1 ((hzy e).1 h), fun h => (hyx e).2 ((hzy e).2 h)⟩

end ConformalVectors
section ConformalDecomposition

variable {E : Type*} [Fintype E]

/-- A lattice admits conformal decompositions whenever every nonzero vector admits a nonzero sign-compatible summand dominated coordinatewise in absolute value. Strong induction on the sum of absolute coordinate values ensures termination. -/
theorem conformal_decomposition (L : Submodule ℤ (E → ℤ))
    (P : (E → ℤ) → Prop)
    (hex : ∀ x ∈ L, x ≠ 0 → ∃ y ∈ L, P y ∧ y ≠ 0 ∧
      (∀ e, (y e).natAbs ≤ (x e).natAbs) ∧ Conformal y x)
    (x : E → ℤ) (hx : x ∈ L) :
    ∃ ys : List (E → ℤ), ys.sum = x ∧
      ∀ y ∈ ys, y ∈ L ∧ P y ∧ Conformal y x := by
  classical
  let l1Mass (z : E → ℤ) : ℕ := ∑ e, (z e).natAbs
  let Q := fun n : ℕ => ∀ z ∈ L, l1Mass z = n →
    ∃ ys : List (E → ℤ), ys.sum = z ∧
      ∀ y ∈ ys, y ∈ L ∧ P y ∧ Conformal y z
  have hall : ∀ n, Q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hz hn
      by_cases hzero : z = 0
      · subst z
        exact ⟨[], rfl, by simp⟩
      obtain ⟨y, hy, hP, hny, hu, hc⟩ := hex z hz hzero
      obtain ⟨hsub, habs⟩ := conformal_sub_natAbs z y hc hu
      have hp : 0 < l1Mass y := by
        have hex : ∃ e, y e ≠ 0 := by
          by_contra h
          push Not at h
          exact hny (funext h)
        obtain ⟨e, he⟩ := hex
        have hle : (y e).natAbs ≤ l1Mass y := by
          exact Finset.single_le_sum (fun b _ => Nat.zero_le (y b).natAbs) (Finset.mem_univ e)
        omega
      have he : l1Mass (z - y) + l1Mass y = l1Mass z := by
        dsimp only [l1Mass]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => habs e)
      have hlt : l1Mass (z - y) < l1Mass z := by omega
      rw [hn] at hlt
      obtain ⟨ys, hs, hys⟩ := ih _ hlt (z - y) (L.sub_mem hz hy) rfl
      refine ⟨y :: ys, ?_, ?_⟩
      · rw [List.sum_cons, hs]
        abel
      · intro w hw
        rcases List.mem_cons.mp hw with he | he
        · subst w
          exact ⟨hy, hP, hc⟩
        · obtain ⟨hwL, hwP, hwc⟩ := hys w he
          exact ⟨hwL, hwP, conformal_trans hwc hsub⟩
  exact hall _ x hx rfl

end ConformalDecomposition
section ConformalCircuitReduction

variable {E : Type*}

/-- Coordinatewise absolute domination suffices for conformity of the difference. -/
theorem conformal_sub_of_natAbs_le (x y : E → ℤ)
    (h : ∀ e, (y e).natAbs ≤ (x e).natAbs) :
    Conformal (x - y) x := by
  intro e
  have he := h e
  simp only [Pi.sub_apply]
  omega

/-- Negation preserves the unit coefficient property. -/
theorem unitCoefficients_neg (y : E → ℤ)
    (hy : UnitCoefficients y) : UnitCoefficients (-y) := by
  intro e
  change -y e = -1 ∨ -y e = 0 ∨ -y e = 1
  rcases hy e with h | h | h <;> omega

end ConformalCircuitReduction

section FiniteSupport

variable {E : Type*} [Fintype E]

/-- The finite support consists of the nonzero coordinates of an integral vector. -/
def integralSupport (x : E → ℤ) : Finset E :=
  Finset.univ.filter (fun e => x e ≠ 0)

/-- Membership in the finite support is equivalent to a nonzero coordinate. -/
theorem mem_integralSupport (x : E → ℤ) (e : E) :
    e ∈ integralSupport x ↔ x e ≠ 0 := by
  simp [integralSupport]

/-- The finite integral support represents the ordinary function support. -/
theorem coe_integralSupport (x : E → ℤ) :
    (↑(integralSupport x) : Set E) = Function.support x := by
  ext e
  simp [integralSupport, Function.mem_support]

/-- A conformal vector has support contained in that of its reference vector. -/
theorem conformal_integralSupport_subset {x y : E → ℤ}
    (h : Conformal y x) : integralSupport y ⊆ integralSupport x := by
  intro e he
  apply (mem_integralSupport x e).mpr
  have hy := (mem_integralSupport y e).mp he
  have hc := h e
  omega


end FiniteSupport

end Theorie
