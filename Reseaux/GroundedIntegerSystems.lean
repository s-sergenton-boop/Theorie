import Reseaux.PotentialDenominators
import Reseaux.ElectricalArithmetic

/-! # Integral solvability and grounded source vectors

An integral multiple of the right-hand side is in the image of the integer
matrix exactly when that multiple clears the denominators of the unique real
solution. This is the interface for a future cokernel construction.
-/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integral_system_multiple_iff (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (x : ι → ℝ) (D : ℕ)
    (h : (Int.castRingHom ℝ).mapMatrix A *ᵥ x = (Int.castRingHom ℝ) ∘ b)
    (hi : Function.Injective ((Int.castRingHom ℝ).mapMatrix A).mulVec) :
    ClearsDenominators D x ↔
      ∃ z : ι → ℤ, A *ᵥ z = fun i => (D : ℤ) * b i := by
  let f := Int.castRingHom ℝ
  have hs : f.mapMatrix A *ᵥ (fun i => (D : ℝ) * x i) =
      fun i => (D : ℝ) * (b i : ℝ) := by
    funext i
    have he := congrFun h i
    change (∑ j, (f.mapMatrix A) i j * x j) = (b i : ℝ) at he
    change (∑ j, (f.mapMatrix A) i j * ((D : ℝ) * x j)) =
      (D : ℝ) * (b i : ℝ)
    rw [← he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := (clearsDenominators_iff_exists_vector D x).mp hx
    refine ⟨z,?_⟩
    funext i
    have hm := f.map_mulVec A z i
    change ((A *ᵥ z) i : ℝ) = (f.mapMatrix A *ᵥ (fun j => (z j : ℝ))) i at hm
    have hz' : (fun j => (z j : ℝ)) = fun j => (D : ℝ) * x j :=
      funext (fun j => (hz j).symm)
    rw [hz'] at hm
    have hh := hm.trans (congrFun hs i)
    exact_mod_cast hh
  · rintro ⟨z,hz⟩
    have hm : f.mapMatrix A *ᵥ (fun j => (z j : ℝ)) =
        f.mapMatrix A *ᵥ (fun j => (D : ℝ) * x j) := by
      rw [hs]
      funext i
      have hh := f.map_mulVec A z i
      change ((A *ᵥ z) i : ℝ) = (f.mapMatrix A *ᵥ (fun j => (z j : ℝ))) i at hh
      rw [hz,Int.cast_mul,Int.cast_natCast] at hh
      exact hh.symm
    have he := hi hm
    intro i
    exact ⟨z i,(congrFun he i).symm⟩

variable {V E : Type*} [DecidableEq V]

/-- Unit source at a in the coordinates outside the grounded vertex b. -/
def groundedSource (a b : V) : {v : V // v ∉ ({b} : Finset V)} → ℤ :=
  fun v => if v.val = a then 1 else 0

theorem zeroExtend_grounded_restriction (b : V) (u : V → ℝ)
    (hb : u b = 0) : zeroExtend {b} (fun v => u v.val) = u := by
  funext v
  by_cases hv : v ∈ ({b} : Finset V)
  · have he : v = b := by simpa using hv
    subst v
    rw [zeroExtend_boundary _ _ hv,hb]
  · let i : {v : V // v ∉ ({b} : Finset V)} := ⟨v,hv⟩
    exact zeroExtend_interior {b} (fun v => u v.val) i

variable [Fintype V] [Fintype E]

theorem Network.grounded_equation_of_unitCurrent (G : Network V E) (a b : V)
    (u : V → ℝ) (hu : G.IsUnitCurrentPotential a b u) :
    G.reducedLaplacian {b} ℝ *ᵥ (fun v => u v.val) =
      fun v => (groundedSource a b v : ℝ) := by
  funext v
  rw [G.reducedLaplacian_mulVec {b} (fun v => u v.val) v,
    zeroExtend_grounded_restriction b u hu.1, G.laplacian_mulVec_divergence]
  have hb : v.val ≠ b := by simpa using v.property
  by_cases ha : v.val = a
  · rw [ha,hu.2.1]
    simp [groundedSource,ha]
  · rw [hu.2.2 v.val ha hb]
    simp [groundedSource,ha]

/-- Membership of the scaled source in the integral image is exactly the
common-denominator criterion for the grounded unit-current potential. -/
theorem Network.grounded_source_multiple_iff (G : Network V E) (a b : V)
    (hr : ∀ v, G.Reaches v b) (u : V → ℝ) (hu : G.IsUnitCurrentPotential a b u)
    (D : ℕ) :
    ClearsDenominators D u ↔
      ∃ z : {v : V // v ∉ ({b} : Finset V)} → ℤ,
        G.reducedLaplacian {b} ℤ *ᵥ z = fun v => (D : ℤ) * groundedSource a b v := by
  have he : (Int.castRingHom ℝ).mapMatrix (G.reducedLaplacian {b} ℤ) *ᵥ
      (fun v => u v.val) = (Int.castRingHom ℝ) ∘ groundedSource a b := by
    change (G.reducedLaplacian {b} ℤ).map (Int.castRingHom ℝ) *ᵥ
      (fun v => u v.val) = _
    rw [G.reducedLaplacian_map]
    exact G.grounded_equation_of_unitCurrent a b u hu
  have hinj : Function.Injective ((Int.castRingHom ℝ).mapMatrix
      (G.reducedLaplacian {b} ℤ)).mulVec := by
    change Function.Injective ((G.reducedLaplacian {b} ℤ).map (Int.castRingHom ℝ)).mulVec
    rw [G.reducedLaplacian_map]
    exact G.reducedLaplacian_injective {b} (fun v => ⟨b,by simp,hr v⟩)
  have hc := integral_system_multiple_iff (G.reducedLaplacian {b} ℤ)
    (groundedSource a b) (fun v => u v.val) D he hinj
  refine Iff.trans ?_ hc
  constructor
  · intro h v
    exact h v.val
  · intro h v
    by_cases hv : v = b
    · subst v
      exact ⟨0, by simp [hu.1]⟩
    · exact h ⟨v,by simpa using hv⟩

/-- By the adjugate identity the tree count annihilates the grounded source
in the integer cokernel, without a group construction. -/
theorem Network.treeCount_clears_unitCurrent [DecidableEq E] (G : Network V E)
    (a b : V) (u : V → ℝ) (hu : G.IsUnitCurrentPotential a b u) :
    ClearsDenominators (G.spanningTrees b).card u := by
  classical
  let q : V → ℤ := fun _ => 0
  let j : V → ℤ := fun v => if v = a then 1 else 0
  have hq : ∀ v ∈ ({b} : Finset V), u v = (q v : ℝ) := by
    intro v hv
    have he : v = b := by simpa using hv
    subst v
    simpa [q] using hu.1
  have hj : ∀ v ∉ ({b} : Finset V), G.divergence u v = (j v : ℝ) := by
    intro v hv
    have hb : v ≠ b := by simpa using hv
    by_cases ha : v = a
    · subst v
      simpa [j] using hu.2.1
    · simpa [j,ha] using hu.2.2 v ha hb
  have h := G.det_mul_potential_integral {b} q j u hq hj
  rw [G.reducedLaplacian_singleton_det_eq_card_spanningTrees] at h
  simpa only [ClearsDenominators,Int.cast_natCast] using h

#print axioms integral_system_multiple_iff
#print axioms groundedSource
#print axioms zeroExtend_grounded_restriction
#print axioms Network.grounded_equation_of_unitCurrent
#print axioms Network.grounded_source_multiple_iff
#print axioms Network.treeCount_clears_unitCurrent

end Theorie.Reseaux
