import Reseaux.EffectiveDeterminants
import Reseaux.WeightedEffectiveResistance

/-! # Weighted effective determinant identities — IX.J.2 -/

open scoped BigOperators Matrix
namespace Theorie.Reseaux
variable {V E : Type*}
variable [Fintype V] [DecidableEq V] [Fintype E]
theorem Network.weightedReducedDet_singleton_eq_of_unitPotential (G : Network V E)
    (c : E → ℝ) (a b : V) (hne : a ≠ b) (u : V → ℝ) (hu : G.IsWeightedUnitPotential c a b u) :
    (G.weightedReducedLaplacian {b} c).det =
      (G.weightedReducedLaplacian {a, b} c).det * (G.weightedLaplacian c *ᵥ u) a := by
  let I := {v : V // v ∉ ({a, b} : Finset V)}
  let J := {v : V // v ∉ ({b} : Finset V)}
  have ha : a ∉ ({b} : Finset V) := by simpa using hne
  let e : Unit ⊕ I ≃ J := splitOffBoundaryVertex {b} a ha
  let L := G.weightedLaplacian c
  let A : Matrix Unit Unit ℝ := Matrix.of (fun _ _ => L a a)
  let B : Matrix Unit I ℝ := Matrix.of (fun _ i => L a i.val)
  let C : Matrix I Unit ℝ := Matrix.of (fun i _ => L i.val a)
  let D : Matrix I I ℝ := G.weightedReducedLaplacian {a, b} c
  let x : I → ℝ := fun i => u i.val
  let z : J → ℝ := fun i => u i.val
  have hz : zeroExtend ({b} : Finset V) z = u := by
    funext v
    by_cases hv : v ∈ ({b} : Finset V)
    · have hvb : v = b := by simpa using hv
      rw [zeroExtend_boundary {b} z hv, hvb, hu.2.1]
    · exact zeroExtend_interior {b} z ⟨v, hv⟩
  have hrow (r : J) : L r.val a + (∑ i : I, L r.val i.val * x i) =
      (G.weightedLaplacian c *ᵥ u) r.val := by
    let f : J → ℝ := fun s => L r.val s.val * z s
    calc
      L r.val a + (∑ i : I, L r.val i.val * x i) =
          ∑ s : Unit ⊕ I, f (e s) := by
        rw [Fintype.sum_sum_type]
        change L r.val a + (∑ i : I, L r.val i.val * u i.val) =
          (∑ _ : Unit, L r.val a * u a) + ∑ i : I, L r.val i.val * u i.val
        simp [hu.1]
      _ = ∑ s : J, f s := Equiv.sum_comp e f
      _ = (G.weightedReducedLaplacian {b} c *ᵥ z) r := rfl
      _ = (G.weightedLaplacian c *ᵥ u) r.val := by
        rw [G.weightedReducedLaplacian_mulVec {b} c z r, hz]
  have hblocks : (G.weightedReducedLaplacian {b} c).submatrix e e =
      Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  have hdet : (Matrix.fromBlocks A B C D).det = (G.weightedReducedLaplacian {b} c).det := by
    rw [← hblocks]
    exact Matrix.det_submatrix_equiv_self e _
  have hinner (i : I) : C i () + (D *ᵥ x) i = 0 := by
    have hi : i.val ≠ a ∧ i.val ≠ b := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using i.property
    calc
      C i () + (D *ᵥ x) i = (G.weightedLaplacian c *ᵥ u) i.val := hrow (e (Sum.inr i))
      _ = 0 := hu.2.2 i.val hi.1 hi.2
  have hresponse : A () () + (B *ᵥ x) () = (G.weightedLaplacian c *ᵥ u) a := hrow (e (Sum.inl ()))
  calc
    (G.weightedReducedLaplacian {b} c).det = (Matrix.fromBlocks A B C D).det := hdet.symm
    _ = D.det * (A () () + (B *ᵥ x) ()) :=
      det_fromBlocks_unit_eq_of_interior_solution A B C D x hinner
    _ = (G.weightedReducedLaplacian {a, b} c).det * (G.weightedLaplacian c *ᵥ u) a := by
      rw [hresponse]


/-- G1. Determinant identity for the canonical weighted unit potential. -/
theorem Network.weightedReducedDet_singleton_eq_conductance_mul (G : Network V E)
    (c : E → ℝ) (a b : V) (hc : ∀ e : E, 0 < c e)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    (G.weightedReducedLaplacian {b} c).det =
      (G.weightedReducedLaplacian {a, b} c).det * G.weightedEffectiveConductance c a b hc hne hr :=
  G.weightedReducedDet_singleton_eq_of_unitPotential c a b hne _
    (G.weightedUnitPotential_spec c a b hc hne hr)


end Theorie.Reseaux


#print axioms Theorie.Reseaux.Network.weightedReducedDet_singleton_eq_of_unitPotential
#print axioms Theorie.Reseaux.Network.weightedReducedDet_singleton_eq_conductance_mul
