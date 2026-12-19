import Reseaux.TransferCurrentTheorem
import Reseaux.SymmetricTransferProjection
import Reseaux.WeightedTreeEdgeResistance

/-! # Transfer-current minor specializations and orientation invariance -/

open scoped BigOperators Matrix

namespace Theorie

namespace Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- J3. Current and potential transfer principal minors. -/
theorem Network.currentTransferMatrix_principalMinor
    {R : Type*} [Field R] (G : Network V E) (c : E → R)
    (g : V) (A : Finset E) :
    transferPrincipalMinor (G.currentTransferMatrix c g) A =
      (∏ e ∈ A, c e) * transferPrincipalMinor (G.potentialTransferMatrix c g) A := by
  rw [G.currentTransferMatrix_eq_diagonal_mul, transferPrincipalMinor_diagonal_mul]

/-- J3. Burton-Pemantle identity in terms of potential transfer. -/
theorem Network.weightedSpanningTreeContainingSum_div_eq_potentialMinor
    {R : Type*} [Field R] (G : Network V E) (g : V)
    (c : E → R) (A : Finset E)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeContainingSum g c A / G.weightedSpanningTreeSum g c =
      (∏ e ∈ A, c e) * transferPrincipalMinor (G.potentialTransferMatrix c g) A := by
  rw [G.weightedSpanningTreeContainingSum_div_eq_transferMinor g c A h,
    G.currentTransferMatrix_principalMinor]

/-- J4. Symmetric and physical transfer matrices have equal principal minors. -/
theorem Network.symmetricTransferMatrix_principalMinor
    (G : Network V E) (c : E → ℝ) (g : V) (A : Finset E)
    (hc : ∀ e, 0 ≤ c e) :
    transferPrincipalMinor (G.symmetricTransferMatrix c g) A =
      transferPrincipalMinor (G.currentTransferMatrix c g) A := by
  unfold Network.symmetricTransferMatrix
  rw [transferPrincipalMinor_mul_diagonal, transferPrincipalMinor_diagonal_mul,
    G.currentTransferMatrix_principalMinor]
  have hp : (∏ e ∈ A, Real.sqrt (c e)) * (∏ e ∈ A, Real.sqrt (c e)) =
      ∏ e ∈ A, c e := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    exact Real.mul_self_sqrt (hc e)
  rw [← hp]
  ring

/-- J4. Burton-Pemantle identity in terms of the symmetric transfer projection. -/
theorem Network.weightedSpanningTreeContainingSum_div_eq_symmetricMinor
    (G : Network V E) (g : V) (c : E → ℝ) (A : Finset E)
    (hc : ∀ e, 0 ≤ c e)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeContainingSum g c A / G.weightedSpanningTreeSum g c =
      transferPrincipalMinor (G.symmetricTransferMatrix c g) A := by
  rw [G.symmetricTransferMatrix_principalMinor c g A hc]
  exact G.weightedSpanningTreeContainingSum_div_eq_transferMinor g c A h

end Reseaux

namespace Reseaux

section UnitWeights

variable {V E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

/-- J5. Unit weights count spanning trees containing the prescribed family. -/
theorem Network.weightedSpanningTreeContainingSum_one
    (G : Network V E) (g : V) (A : Finset E) :
    G.weightedSpanningTreeContainingSum g (fun _ => (1 : R)) A =
      (((G.spanningTrees g).filter (fun T => A ⊆ T)).card : R) := by
  classical
  simp [Network.weightedSpanningTreeContainingSum, edgeSetWeight]

end UnitWeights

section CountingAndSingleton

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

/-- J5. Unnormalized counting identity for unit conductances. -/
theorem Network.spanningTreeContainingCard_eq_transferMinor
    {R : Type*} [Field R] (G : Network V E) (g : V) (A : Finset E)
    (h : IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : R))).det) :
    (((G.spanningTrees g).filter (fun T => A ⊆ T)).card : R) =
      ((G.spanningTrees g).card : R) *
        transferPrincipalMinor (G.currentTransferMatrix (fun _ => (1 : R)) g) A := by
  rw [← G.weightedSpanningTreeContainingSum_one g A,
    G.weightedSpanningTreeContainingSum_eq_transferMinor g _ A h,
    G.weightedSpanningTreeSum_one]

/-- J5. Normalized counting identity for unit conductances. -/
theorem Network.spanningTreeContainingCard_div_eq_transferMinor
    {R : Type*} [Field R] (G : Network V E) (g : V) (A : Finset E)
    (h : IsUnit (G.weightedReducedLaplacian {g} (fun _ => (1 : R))).det) :
    (((G.spanningTrees g).filter (fun T => A ⊆ T)).card : R) /
      ((G.spanningTrees g).card : R) =
        transferPrincipalMinor (G.currentTransferMatrix (fun _ => (1 : R)) g) A := by
  rw [← G.weightedSpanningTreeContainingSum_one g A,
    ← G.weightedSpanningTreeSum_one g]
  exact G.weightedSpanningTreeContainingSum_div_eq_transferMinor g _ A h

/-- J6. The singleton transfer-current theorem. -/
theorem Network.weightedSpanningTreeContainingSum_singleton_div
    {R : Type*} [Field R] (G : Network V E) (g : V) (c : E → R) (e : E)
    (h : IsUnit (G.weightedReducedLaplacian {g} c).det) :
    G.weightedSpanningTreeContainingSum g c {e} / G.weightedSpanningTreeSum g c =
      G.currentTransferMatrix c g e e := by
  rw [G.weightedSpanningTreeContainingSum_div_eq_transferMinor g c {e} h,
    transferPrincipalMinor_singleton]

/-- J6. Explicit agreement with the historical effective resistance identity. -/
theorem Network.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance
    (G : Network V E) (c : E → ℝ) (e : E)
    (hc : ∀ f : E, 0 < c f) (hl : G.tail e ≠ G.head e)
    (hG : ∀ v : V, G.Reaches v (G.head e))
    (h : IsUnit (G.weightedReducedLaplacian {G.head e} c).det) :
    G.currentTransferMatrix c (G.head e) e e =
      c e * G.weightedEffectiveResistance c (G.tail e) (G.head e) hc hl
        (fun v => Or.inr (hG v)) (hG (G.tail e)) := by
  rw [← G.weightedSpanningTreeContainingSum_singleton_div (G.head e) c e h]
  have hn : G.weightedSpanningTreeSum (G.head e) c ≠ 0 :=
    ne_of_gt ((G.weightedSpanningTreeSum_pos_iff_reaches (G.head e) c hc).mpr hG)
  apply (div_eq_iff hn).2
  unfold Network.weightedSpanningTreeContainingSum
  simpa only [Finset.singleton_subset_iff] using
    G.sum_weightedSpanningTrees_containing_eq_resistance c e hc hl hG

end CountingAndSingleton

end Reseaux

namespace Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- J6. Positive conductances and connectivity imply the required determinant unit. -/
theorem Network.transferGroundedDet_isUnit
    (G : Network V E) (c : E → ℝ) (g : V)
    (hc : ∀ e, 0 < c e) (hg : ∀ v, G.Reaches v g) :
    IsUnit (G.weightedReducedLaplacian {g} c).det := by
  apply isUnit_iff_ne_zero.mpr
  exact G.weightedReducedLaplacian_det_ne_zero {g} c hc
    (fun v => ⟨g, Finset.mem_singleton_self g, hg v⟩)

/-- J2. Physical transfer-current theorem for positive connected networks. -/
theorem Network.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos
    (G : Network V E) (g : V) (c : E → ℝ) (A : Finset E)
    (hc : ∀ e, 0 < c e) (hg : ∀ v, G.Reaches v g) :
    G.weightedSpanningTreeContainingSum g c A / G.weightedSpanningTreeSum g c =
      transferPrincipalMinor (G.currentTransferMatrix c g) A :=
  G.weightedSpanningTreeContainingSum_div_eq_transferMinor g c A
    (G.transferGroundedDet_isUnit c g hc hg)

/-- J6. Agreement with IX.J.2 under its original physical hypotheses. -/
theorem Network.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance_of_pos
    (G : Network V E) (c : E → ℝ) (e : E)
    (hc : ∀ f : E, 0 < c f) (hl : G.tail e ≠ G.head e)
    (hG : ∀ v : V, G.Reaches v (G.head e)) :
    G.currentTransferMatrix c (G.head e) e e =
      c e * G.weightedEffectiveResistance c (G.tail e) (G.head e) hc hl
        (fun v => Or.inr (hG v)) (hG (G.tail e)) :=
  G.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance c e hc hl hG
    (G.transferGroundedDet_isUnit c (G.head e) hc hG)

/-- J7. Current transfer principal minors are independent of edge orientation. -/
theorem Network.currentTransferMatrix_principalMinor_reorient
    {R : Type*} [Field R] (G : Network V E) (c : E → R)
    (g : V) (m : E → Bool) (A : Finset E) :
    transferPrincipalMinor ((G.reorient m).currentTransferMatrix c g) A =
      transferPrincipalMinor (G.currentTransferMatrix c g) A := by
  rw [G.currentTransferMatrix_reorient]
  unfold transferOrientationSign
  apply transferPrincipalMinor_signed_conjugation
  intro e
  cases m e <;> simp

end Reseaux

#print axioms Theorie.Reseaux.Network.currentTransferMatrix_principalMinor
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_potentialMinor
#print axioms Theorie.Reseaux.Network.symmetricTransferMatrix_principalMinor
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_symmetricMinor
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_one
#print axioms Theorie.Reseaux.Network.spanningTreeContainingCard_eq_transferMinor
#print axioms Theorie.Reseaux.Network.spanningTreeContainingCard_div_eq_transferMinor
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_singleton_div
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance
#print axioms Theorie.Reseaux.Network.transferGroundedDet_isUnit
#print axioms Theorie.Reseaux.Network.weightedSpanningTreeContainingSum_div_eq_transferMinor_of_pos
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_diagonal_eq_weightedEffectiveResistance_of_pos
#print axioms Theorie.Reseaux.Network.currentTransferMatrix_principalMinor_reorient

end Theorie
