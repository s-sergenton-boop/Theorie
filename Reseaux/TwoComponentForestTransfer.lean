import Reseaux.GroundedForestTransfer
import Reseaux.TwoComponentForestSeparation

/-! # Signed forest transfers and effective resistance -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {E R : Type*}
/-- E4. Every grounded forest numerator is a sum over the common two-component forest family. -/
theorem Network.groundedForestNumerator_eq_sum_separationIndicators
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (c : E → R) (g u v : V) :
    G.groundedForestNumerator c g u v =
      ∑ S ∈ G.twoComponentSpanningForests g,
        edgeSetWeight c S *
          ((G.restrictEdges S).forestSeparationIndicator (R := R) g u *
            (G.restrictEdges S).forestSeparationIndicator (R := R) g v) := by
  classical
  by_cases hu : u = g
  · subst u
    simp [Network.groundedForestNumerator, Network.forestSeparationIndicator_ground]
  by_cases hv : v = g
  · subst v
    simp [Network.groundedForestNumerator, Network.forestSeparationIndicator_ground]
  unfold Network.groundedForestNumerator
  rw [ite_eq_right (not_or.mpr ⟨hu, hv⟩)]
  rw [G.doubleRootedSpanningForests_pair_eq_filter g v u hv, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  rw [mul_comm ((G.restrictEdges S).forestSeparationIndicator (R := R) g u),
    G.forestSeparationIndicator_mul_eq_doubleRootedIndicator g v u S hS,
    G.isDoubleRootedForest_pair_iff_separation g v u S hS]
  split <;> simp_all

#print axioms Network.groundedForestNumerator_eq_sum_separationIndicators


/-- E4. The elementary transfer numerator is the signed two-component spanning forest sum. -/
theorem Network.groundedElementaryTransferNumerator_eq_signedForestSum
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (c : E → R) (g a b d f : V) :
    G.groundedElementaryTransferNumerator c g a b d f =
      ∑ S ∈ G.twoComponentSpanningForests g,
        edgeSetWeight c S *
          (G.restrictEdges S).forestSignedSeparation (R := R) g a b *
          (G.restrictEdges S).forestSignedSeparation (R := R) g d f := by
  classical
  unfold Network.groundedElementaryTransferNumerator
  simp only [Network.groundedForestNumerator_eq_sum_separationIndicators]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  unfold Network.forestSignedSeparation
  ring

#print axioms Network.groundedElementaryTransferNumerator_eq_signedForestSum


/-- E4. Multiplicative signed forest formula over a commutative ring with unit tree sum. -/
theorem Network.treeSum_mul_groundedElementaryTransfer_eq_signedForestSum
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (c : E → R)
    (g a b d f : Fin (n + 2))
    (hτ : IsUnit (G.weightedSpanningTreeSum g c)) :
    G.weightedSpanningTreeSum g c * G.groundedElementaryTransfer c g a b d f =
      ∑ S ∈ G.twoComponentSpanningForests g,
        edgeSetWeight c S *
          (G.restrictEdges S).forestSignedSeparation (R := R) g a b *
          (G.restrictEdges S).forestSignedSeparation (R := R) g d f := by
  rw [G.groundedElementaryTransfer_eq_forestNumerator c g a b d f,
    ← mul_assoc, Ring.mul_inverse_cancel _ hτ, one_mul,
    G.groundedElementaryTransferNumerator_eq_signedForestSum c g a b d f]

/-- E4. Signed two-component forest quotient over a field. -/
theorem Network.groundedElementaryTransfer_eq_signedForestRatio
    [Fintype E] [DecidableEq E] [Field R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (c : E → R)
    (g a b d f : Fin (n + 2)) :
    G.groundedElementaryTransfer c g a b d f =
      (∑ S ∈ G.twoComponentSpanningForests g,
        edgeSetWeight c S *
          (G.restrictEdges S).forestSignedSeparation (R := R) g a b *
          (G.restrictEdges S).forestSignedSeparation (R := R) g d f) /
        G.weightedSpanningTreeSum g c := by
  rw [G.groundedElementaryTransfer_eq_forestNumerator c g a b d f,
    G.groundedElementaryTransferNumerator_eq_signedForestSum c g a b d f,
    Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

#print axioms Network.treeSum_mul_groundedElementaryTransfer_eq_signedForestSum
#print axioms Network.groundedElementaryTransfer_eq_signedForestRatio


/-- E4. The signed two-component forest sum is independent of the anchor. -/
theorem Network.signedTwoComponentForestSum_anchor_independent
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (c : E → R) (g h a b d f : V) :
    (∑ S ∈ G.twoComponentSpanningForests g,
      edgeSetWeight c S * ((G.restrictEdges S).forestSignedSeparation (R := R) g a b *
        (G.restrictEdges S).forestSignedSeparation (R := R) g d f)) =
    ∑ S ∈ G.twoComponentSpanningForests h,
      edgeSetWeight c S * ((G.restrictEdges S).forestSignedSeparation (R := R) h a b *
        (G.restrictEdges S).forestSignedSeparation (R := R) h d f) := by
  classical
  rw [← G.twoComponentSpanningForests_anchor_independent g h]
  apply Finset.sum_congr rfl
  intro S hS
  rw [G.forestSignedSeparation_product_anchor_independent g h a b d f S hS]

#print axioms Network.signedTwoComponentForestSum_anchor_independent


/-- E5. The diagonal transfer numerator is the weight sum of separating forests. -/
theorem Network.groundedElementaryTransferNumerator_eq_separatingForestSum
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (c : E → R) (a b : V) :
    G.groundedElementaryTransferNumerator c b a b a b =
      ∑ S ∈ G.separatingTwoComponentSpanningForests a b, edgeSetWeight c S := by
  classical
  rw [G.groundedElementaryTransferNumerator_eq_signedForestSum]
  unfold Network.separatingTwoComponentSpanningForests
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_assoc, ← pow_two, (G.restrictEdges S).forestSignedSeparation_sq_endpoint (R := R) a b]
  by_cases hab : (G.restrictEdges S).Reaches a b <;> simp [hab]

#print axioms Network.groundedElementaryTransferNumerator_eq_separatingForestSum


/-- E5. The diagonal elementary transfer is the separating forest ratio. -/
theorem Network.groundedElementaryTransfer_eq_separatingForestRatio
    [Fintype E] [DecidableEq E] [Field R] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (c : E → R)
    (a b : Fin (n + 2)) :
    G.groundedElementaryTransfer c b a b a b =
      (∑ S ∈ G.separatingTwoComponentSpanningForests a b, edgeSetWeight c S) /
        G.weightedSpanningTreeSum b c := by
  rw [G.groundedElementaryTransfer_eq_forestNumerator,
    G.groundedElementaryTransferNumerator_eq_separatingForestSum,
    Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

#print axioms Network.groundedElementaryTransfer_eq_separatingForestRatio


/-- E5. Effective resistance as the separating two-component forest ratio. -/
theorem Network.weightedEffectiveResistance_eq_separatingForestRatio
    [Fintype E] [DecidableEq E] {n : ℕ}
    (G : Network (Fin (n + 2)) E) (c : E → ℝ)
    (a b : Fin (n + 2)) (hc : ∀ e, 0 < c e)
    (hne : a ≠ b) (hb : ∀ v, G.Reaches v b) :
    G.weightedEffectiveResistance c a b hc hne
      (fun v => Or.inr (hb v)) (hb a) =
      (∑ S ∈ G.separatingTwoComponentSpanningForests a b, edgeSetWeight c S) /
        G.weightedSpanningTreeSum b c := by
  rw [G.weightedEffectiveResistance_eq_sourceTransfer c a b b hc hne hb hb,
    G.weightedSourceTransfer_pairSource_eq_groundedElementaryTransfer,
    G.groundedElementaryTransfer_eq_separatingForestRatio]

#print axioms Network.weightedEffectiveResistance_eq_separatingForestRatio

end Theorie.Reseaux
