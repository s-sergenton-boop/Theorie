import Reseaux.GroundedForestInverse

/-! # Grounded inverse kernels and elementary transfers -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {E R : Type*}
/-- E3. The grounded inverse kernel extended by zero at the ground. -/
noncomputable def Network.groundedInverseKernel
    {V : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing R]
    (G : Network V E) (c : E → R) (g u v : V) : R :=
  if hu : u ∉ ({g} : Finset V) then
    if hv : v ∉ ({g} : Finset V) then
      (G.weightedReducedLaplacian {g} c)⁻¹ ⟨u, hu⟩ ⟨v, hv⟩
    else 0
  else 0

/-- The extended inverse kernel vanishes at the ground in its first argument. -/
theorem Network.groundedInverseKernel_ground_left
    {V : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing R]
    (G : Network V E) (c : E → R) (g v : V) :
    G.groundedInverseKernel c g g v = 0 := by
  simp [Network.groundedInverseKernel]

/-- The extended inverse kernel vanishes at the ground in its second argument. -/
theorem Network.groundedInverseKernel_ground_right
    {V : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing R]
    (G : Network V E) (c : E → R) (g u : V) :
    G.groundedInverseKernel c g u g = 0 := by
  unfold Network.groundedInverseKernel
  split <;> simp

/-- Interior entries recover the canonical grounded inverse. -/
theorem Network.groundedInverseKernel_interior
    {V : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing R]
    (G : Network V E) (c : E → R) (g : V)
    (u v : {w : V // w ∉ ({g} : Finset V)}) :
    G.groundedInverseKernel c g u.val v.val =
      (G.weightedReducedLaplacian {g} c)⁻¹ u v := by
  simp [Network.groundedInverseKernel, u.property, v.property]

#print axioms Network.groundedInverseKernel
#print axioms Network.groundedInverseKernel_ground_left
#print axioms Network.groundedInverseKernel_ground_right
#print axioms Network.groundedInverseKernel_interior


/-- E3. Forest numerator of the zero-extended grounded inverse kernel. -/
noncomputable def Network.groundedForestNumerator
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (c : E → R) (g u v : V) : R :=
  if u = g ∨ v = g then 0 else
    ∑ S ∈ G.doubleRootedSpanningForests {g, v} {g, u}, edgeSetWeight c S

/-- The forest numerator vanishes at the ground in its first argument. -/
theorem Network.groundedForestNumerator_ground_left
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (c : E → R) (g v : V) :
    G.groundedForestNumerator c g g v = 0 := by
  simp [Network.groundedForestNumerator]

/-- The forest numerator vanishes at the ground in its second argument. -/
theorem Network.groundedForestNumerator_ground_right
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (c : E → R) (g u : V) :
    G.groundedForestNumerator c g u g = 0 := by
  simp [Network.groundedForestNumerator]

/-- E3. Forest expansion of the extended grounded inverse kernel. -/
theorem Network.groundedInverseKernel_eq_forestNumerator
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (c : E → R)
    (g u v : Fin (n + 2)) :
    G.groundedInverseKernel c g u v =
      Ring.inverse (G.weightedSpanningTreeSum g c) *
        G.groundedForestNumerator c g u v := by
  by_cases hu : u = g
  · subst u
    rw [G.groundedInverseKernel_ground_left, G.groundedForestNumerator_ground_left, mul_zero]
  by_cases hv : v = g
  · subst v
    rw [G.groundedInverseKernel_ground_right, G.groundedForestNumerator_ground_right, mul_zero]
  let i : {w : Fin (n + 2) // w ∉ ({g} : Finset (Fin (n + 2)))} := ⟨u, by simpa using hu⟩
  let j : {w : Fin (n + 2) // w ∉ ({g} : Finset (Fin (n + 2)))} := ⟨v, by simpa using hv⟩
  change G.groundedInverseKernel c g i.val j.val = _
  rw [G.groundedInverseKernel_interior c g i j,
    G.weightedReducedLaplacian_inv_apply_eq_doubleRootedForestSum g i j c]
  simp [Network.groundedForestNumerator, hu, hv, i, j]

#print axioms Network.groundedForestNumerator
#print axioms Network.groundedForestNumerator_ground_left
#print axioms Network.groundedForestNumerator_ground_right
#print axioms Network.groundedInverseKernel_eq_forestNumerator


/-- E3. Algebraic elementary-source transfer from the extended grounded inverse kernel. -/
noncomputable def Network.groundedElementaryTransfer
    {V : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing R]
    (G : Network V E) (c : E → R) (g a b d f : V) : R :=
  G.groundedInverseKernel c g a d - G.groundedInverseKernel c g a f -
    G.groundedInverseKernel c g b d + G.groundedInverseKernel c g b f

/-- E3. Forest numerator of an elementary-source transfer. -/
noncomputable def Network.groundedElementaryTransferNumerator
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (c : E → R) (g a b d f : V) : R :=
  G.groundedForestNumerator c g a d - G.groundedForestNumerator c g a f -
    G.groundedForestNumerator c g b d + G.groundedForestNumerator c g b f

/-- E3. Elementary-source transfer as a signed combination of forest numerators. -/
theorem Network.groundedElementaryTransfer_eq_forestNumerator
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (c : E → R)
    (g a b d f : Fin (n + 2)) :
    G.groundedElementaryTransfer c g a b d f =
      Ring.inverse (G.weightedSpanningTreeSum g c) *
        G.groundedElementaryTransferNumerator c g a b d f := by
  unfold Network.groundedElementaryTransfer Network.groundedElementaryTransferNumerator
  simp only [Network.groundedInverseKernel_eq_forestNumerator]
  ring

#print axioms Network.groundedElementaryTransfer
#print axioms Network.groundedElementaryTransferNumerator
#print axioms Network.groundedElementaryTransfer_eq_forestNumerator


/-- Contraction of a finite kernel against an elementary source. -/
theorem sum_mul_elementarySource_eq_sub
    {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (H : V → K) (d f : V) :
    (∑ v : V, H v * ((if v = d then 1 else 0) - (if v = f then 1 else 0))) =
      H d - H f := by
  classical
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp

/-- E3. Potential generated by an elementary source through the extended inverse kernel. -/
theorem Network.groundedInverseKernel_mul_elementarySource
    {V : Type*} [Fintype V] [DecidableEq V] [Fintype E] [CommRing R]
    (G : Network V E) (c : E → R) (g u d f : V) :
    (∑ v : V, G.groundedInverseKernel c g u v *
      ((if v = d then 1 else 0) - (if v = f then 1 else 0))) =
      G.groundedInverseKernel c g u d - G.groundedInverseKernel c g u f := by
  exact sum_mul_elementarySource_eq_sub (G.groundedInverseKernel c g u) d f

#print axioms sum_mul_elementarySource_eq_sub
#print axioms Network.groundedInverseKernel_mul_elementarySource


/-- Evaluation of a grounded function on an interior elementary source. -/
theorem sum_interior_mul_elementarySource_eq_sub
    {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (H : V → K) (g d f : V) (hg : H g = 0) :
    (∑ v : {w : V // w ∉ ({g} : Finset V)},
      H v.val * ((if v.val = d then 1 else 0) - (if v.val = f then 1 else 0))) =
      H d - H f := by
  classical
  have hs (a : V) :
      (∑ v : {w : V // w ∉ ({g} : Finset V)},
        H v.val * (if v.val = a then 1 else 0)) = H a := by
    by_cases ha : a = g
    · subst a
      have hn (v : {w : V // w ∉ ({g} : Finset V)}) : v.val ≠ g := by
        simpa using v.property
      simp [hn, hg]
    · let x : {w : V // w ∉ ({g} : Finset V)} := ⟨a, by simpa using ha⟩
      have he (v : {w : V // w ∉ ({g} : Finset V)}) : v.val = a ↔ v = x := by
        constructor
        · intro h
          exact Subtype.ext h
        · intro h
          exact congrArg Subtype.val h
      simp [he, x]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hs d, hs f]

#print axioms sum_interior_mul_elementarySource_eq_sub


/-- E3. The existing grounded potential of an elementary source is a difference of inverse kernel entries. -/
theorem Network.weightedGroundedGeneralPotential_pairSource_eq_kernel_sub
    {V : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (c : E → ℝ) (g u d f : V) :
    G.weightedGroundedGeneralPotential c g (pairSource ℝ d f) u =
      G.groundedInverseKernel c g u d - G.groundedInverseKernel c g u f := by
  classical
  by_cases hu : u = g
  · subst u
    rw [G.weightedGroundedGeneralPotential_ground,
      G.groundedInverseKernel_ground_left, G.groundedInverseKernel_ground_left, sub_zero]
  let i : {w : V // w ∉ ({g} : Finset V)} := ⟨u, by simpa using hu⟩
  change G.weightedGroundedGeneralPotential c g (pairSource ℝ d f) i.val = _
  rw [G.weightedGroundedGeneralPotential_interior c g _ i]
  unfold Matrix.mulVec dotProduct
  calc
    (∑ v : {w : V // w ∉ ({g} : Finset V)},
      (G.weightedReducedLaplacian {g} c)⁻¹ i v * pairSource ℝ d f v.val) =
        ∑ v : {w : V // w ∉ ({g} : Finset V)},
          G.groundedInverseKernel c g u v.val *
            ((if v.val = d then 1 else 0) - (if v.val = f then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      have hk := G.groundedInverseKernel_interior c g i v
      change G.groundedInverseKernel c g u v.val = _ at hk
      rw [hk]
      simp [pairSource, eq_comm]
    _ = _ := sum_interior_mul_elementarySource_eq_sub
      (G.groundedInverseKernel c g u) g d f
      (G.groundedInverseKernel_ground_right c g u)

#print axioms Network.weightedGroundedGeneralPotential_pairSource_eq_kernel_sub


/-- E3. Identification of the existing source transfer with the algebraic elementary transfer. -/
theorem Network.weightedSourceTransfer_pairSource_eq_groundedElementaryTransfer
    {V : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (c : E → ℝ) (g a b d f : V) :
    G.weightedSourceTransfer c g (pairSource ℝ d f) (pairSource ℝ a b) =
      G.groundedElementaryTransfer c g a b d f := by
  classical
  rw [G.weightedSourceTransfer_eq_sum_mul_potential]
  let p := G.weightedGroundedGeneralPotential c g (pairSource ℝ d f)
  change (∑ v : V, pairSource ℝ a b v * p v) = _
  have hs : (∑ v : V, pairSource ℝ a b v * p v) = p a - p b := by
    simp [pairSource, sub_mul, Finset.sum_sub_distrib]
  rw [hs]
  dsimp only [p]
  rw [G.weightedGroundedGeneralPotential_pairSource_eq_kernel_sub c g a d f,
    G.weightedGroundedGeneralPotential_pairSource_eq_kernel_sub c g b d f]
  unfold Network.groundedElementaryTransfer
  ring

/-- E3. Forest ratio for the existing elementary-source transfer. -/
theorem Network.weightedSourceTransfer_pairSource_eq_forestRatio
    [Fintype E] [DecidableEq E] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (c : E → ℝ)
    (g a b d f : Fin (n + 2)) :
    G.weightedSourceTransfer c g (pairSource ℝ d f) (pairSource ℝ a b) =
      G.groundedElementaryTransferNumerator c g a b d f /
        G.weightedSpanningTreeSum g c := by
  rw [G.weightedSourceTransfer_pairSource_eq_groundedElementaryTransfer c g a b d f,
    G.groundedElementaryTransfer_eq_forestNumerator c g a b d f,
    Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

#print axioms Network.weightedSourceTransfer_pairSource_eq_groundedElementaryTransfer
#print axioms Network.weightedSourceTransfer_pairSource_eq_forestRatio



end Theorie.Reseaux
