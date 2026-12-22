import Graphes.GraphicLatticeDiscriminant

/-! # Reduced integral cut lattice basis -/

noncomputable section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]

section CutBasis

variable [DecidableEq V]

def reducedCutMap (G : Network V E) (b : V) :
    ({v : V // v ∉ ({b} : Finset V)} → ℤ) →ₗ[ℤ] G.intCutLattice :=
  ((G.reducedIncidence {b} ℤ)ᵀ).mulVecLin.codRestrict G.intCutLattice (fun z => by
    rw [← G.reducedIncidence_transpose_range_eq_intCutLattice b]
    exact ⟨z, rfl⟩)

omit [Fintype E] in
theorem reducedCutMap_surjective (G : Network V E) (b : V) :
    Function.Surjective (reducedCutMap G b) := by
  intro x
  have hx : x.val ∈ LinearMap.range ((G.reducedIncidence {b} ℤ)ᵀ).mulVecLin := by
    exact (congrArg (fun S : Submodule ℤ (E → ℤ) => x.val ∈ S) (G.reducedIncidence_transpose_range_eq_intCutLattice b)).mpr x.property
  obtain ⟨z, hz⟩ := hx
  exact ⟨z, Subtype.ext hz⟩

theorem reducedCutMap_injective (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) : Function.Injective (reducedCutMap G b) := by
  intro x y h
  have he := congrArg Subtype.val h
  change (G.reducedIncidence {b} ℤ)ᵀ *ᵥ x = (G.reducedIncidence {b} ℤ)ᵀ *ᵥ y at he
  have hl : G.reducedLaplacian {b} ℤ *ᵥ x = G.reducedLaplacian {b} ℤ *ᵥ y := by
    rw [G.reducedLaplacian_eq_reducedIncidence_gram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he]
  let A := G.reducedLaplacian {b} ℚ
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (G.reducedLaplacian_rat_isUnit {b} (fun v => ⟨b, by simp, hr v⟩))
  have hq : A *ᵥ (fun i => (x i : ℚ)) = A *ᵥ (fun i => (y i : ℚ)) := by
    funext i
    have hx := (Int.castRingHom ℚ).map_mulVec (G.reducedLaplacian {b} ℤ) x i
    have hy := (Int.castRingHom ℚ).map_mulVec (G.reducedLaplacian {b} ℤ) y i
    rw [G.reducedLaplacian_map] at hx hy
    change ((G.reducedLaplacian {b} ℤ *ᵥ x) i : ℚ) = (A *ᵥ (fun j => (x j : ℚ))) i at hx
    change ((G.reducedLaplacian {b} ℤ *ᵥ y) i : ℚ) = (A *ᵥ (fun j => (y j : ℚ))) i at hy
    rw [← hx, ← hy, hl]
  have hz := congrArg (fun z => A⁻¹ *ᵥ z) hq
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hd, Matrix.one_mulVec, Matrix.one_mulVec] at hz
  funext i
  exact_mod_cast congrFun hz i

def reducedCutEquiv (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    ({v : V // v ∉ ({b} : Finset V)} → ℤ) ≃ₗ[ℤ] G.intCutLattice :=
  LinearEquiv.ofBijective (reducedCutMap G b)
    ⟨reducedCutMap_injective G b hr, reducedCutMap_surjective G b⟩

def reducedCutBasis (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    Module.Basis {v : V // v ∉ ({b} : Finset V)} ℤ G.intCutLattice :=
  Module.Basis.ofEquivFun (reducedCutEquiv G b hr).symm

theorem reducedCutBasis_apply (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b)
    (i : {v : V // v ∉ ({b} : Finset V)}) (e : E) :
    (reducedCutBasis G b hr i).val e = G.reducedIncidence {b} ℤ i e := by
  classical
  have hrepr : (reducedCutEquiv G b hr).symm (reducedCutBasis G b hr i) =
      Pi.single i (1 : ℤ) := by
    funext j
    change (reducedCutBasis G b hr).repr (reducedCutBasis G b hr i) j = (Pi.single i (1 : ℤ) : {v : V // v ∉ ({b} : Finset V)} → ℤ) j
    rw [Module.Basis.repr_self]
    by_cases hij : j = i <;> simp [hij]
  have hb : reducedCutBasis G b hr i = reducedCutEquiv G b hr (Pi.single i (1 : ℤ)) := by
    rw [← hrepr, LinearEquiv.apply_symm_apply]
  rw [hb]
  change ((G.reducedIncidence {b} ℤ)ᵀ *ᵥ Pi.single i (1 : ℤ)) e = _
  rw [Matrix.mulVec, dotProduct_single, mul_one]
  rfl

theorem reducedCutBasis_ratGram (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    intrinsicRatGram (reducedCutBasis G b hr) = G.reducedLaplacian {b} ℚ := by
  have h : integralGram (reducedCutBasis G b hr) = G.reducedLaplacian {b} ℤ := by
    rw [G.reducedLaplacian_eq_reducedIncidence_gram]
    ext i j
    simp [integralGram, integralLatticeBilin, Matrix.mul_apply, dotProduct, reducedCutBasis_apply]
  unfold intrinsicRatGram
  rw [h]
  exact G.reducedLaplacian_map {b} (Int.castRingHom ℚ)

theorem reducedCutBasis_projection_coordinates (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (z : E → ℤ) :
    intrinsicDualCoordinates (reducedCutBasis G b hr)
      (intrinsicIntegralProjection G.intCutLattice z) =
        G.reducedIncidence {b} ℤ *ᵥ z := by
  funext i
  rw [intrinsicIntegralProjection_coordinates]
  simp only [reducedCutBasis_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro e _
  exact mul_comm _ _

end CutBasis

end Theorie.Reseaux
