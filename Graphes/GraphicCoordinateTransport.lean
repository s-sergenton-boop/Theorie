import Graphes.GraphicMetricReconstruction
import Graphes.GraphicCombinatorialTorelli
import Matroides.GraphicLatticeMetric

/-! # Signed and quadratic transports of graphic cycle coordinates -/

noncomputable section

open Theorie
open scoped BigOperators

namespace Theorie.Reseaux

section WeightedCoordinateTransport

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

theorem weightedIsometry_coordinate_transport
    (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (T : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm)
    (hT : ∀ x : weightedCycleSpan G ell hell,
      T x ∈ weightedIntegralLattice H m hm ↔
        x ∈ weightedIntegralLattice G ell hell)
    (e : E) (he : cycleIntrinsicCoordinate G e ≠ 0) :
    let U := ((weightedCycleEquiv G ell hell).trans T.toLinearEquiv).trans
      (weightedCycleEquiv H m hm).symm
    ∃ f : F, cycleIntrinsicCoordinate H f ≠ 0 ∧
      ((cycleIntrinsicCoordinate H f).comp U.toLinearMap = cycleIntrinsicCoordinate G e ∨
        (cycleIntrinsicCoordinate H f).comp U.toLinearMap = -cycleIntrinsicCoordinate G e) := by
  let U := ((weightedCycleEquiv G ell hell).trans T.toLinearEquiv).trans
    (weightedCycleEquiv H m hm).symm
  have hU : ∀ x : CycleEuclidean G,
      U x ∈ intrinsicLattice H.intCycleLattice ↔
        x ∈ intrinsicLattice G.intCycleLattice := by
    intro x
    rw [← weightedIntegral_mem_iff H m hm (U x)]
    have hx : weightedCycleEquiv H m hm (U x) = T (weightedCycleEquiv G ell hell x) := by
      change weightedCycleEquiv H m hm ((weightedCycleEquiv H m hm).symm
        (T (weightedCycleEquiv G ell hell x))) = _
      exact LinearEquiv.apply_symm_apply _ _
    rw [hx, hT, weightedIntegral_mem_iff G ell hell x]
  exact cycleCoordinate_linear_transport G H U hU
    (weightedIsometry_generatingHyperplanes_transport G H ell m hell hm T hT) e he

end WeightedCoordinateTransport

section SignedLinearFormTransport

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

theorem linearForm_eq_or_eq_neg_of_transport
    (U : X ≃ₗ[ℝ] Y) (a : X →ₗ[ℝ] ℝ) (b c : Y →ₗ[ℝ] ℝ)
    (hb : b.comp U.toLinearMap = a ∨ b.comp U.toLinearMap = -a)
    (hc : c.comp U.toLinearMap = a ∨ c.comp U.toLinearMap = -a) :
    c = b ∨ c = -b := by
  rcases hb with hb | hb <;> rcases hc with hc | hc
  · left
    ext y
    obtain ⟨x, rfl⟩ := U.surjective y
    have h₁ := LinearMap.congr_fun hb x
    have h₂ := LinearMap.congr_fun hc x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h₂.trans h₁.symm
  · right
    ext y
    obtain ⟨x, rfl⟩ := U.surjective y
    have h₁ := LinearMap.congr_fun hb x
    have h₂ := LinearMap.congr_fun hc x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at h₁ h₂ ⊢
    linarith
  · right
    ext y
    obtain ⟨x, rfl⟩ := U.surjective y
    have h₁ := LinearMap.congr_fun hb x
    have h₂ := LinearMap.congr_fun hc x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at h₁ h₂ ⊢
    linarith
  · left
    ext y
    obtain ⟨x, rfl⟩ := U.surjective y
    have h₁ := LinearMap.congr_fun hb x
    have h₂ := LinearMap.congr_fun hc x
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h₂.trans h₁.symm

end SignedLinearFormTransport

section SignedCoordinateEquivalence

variable {X Y E F : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

theorem signedCoordinate_exists_equiv
    (U : X ≃ₗ[ℝ] Y) (a : E → X →ₗ[ℝ] ℝ) (b : F → Y →ₗ[ℝ] ℝ)
    (ha : ∀ e d, a d = a e ∨ a d = -a e → e = d)
    (hb : ∀ f g, b g = b f ∨ b g = -b f → f = g)
    (hf : ∀ e, ∃ f, (b f).comp U.toLinearMap = a e ∨
      (b f).comp U.toLinearMap = -a e)
    (hr : ∀ f, ∃ e, (b f).comp U.toLinearMap = a e ∨
      (b f).comp U.toLinearMap = -a e) :
    ∃ q : E ≃ F, ∀ e, (b (q e)).comp U.toLinearMap = a e ∨
      (b (q e)).comp U.toLinearMap = -a e := by
  classical
  choose p hp using hf
  have hi : Function.Injective p := by
    intro e d hed
    have hpe := hp e
    have hpd := hp d
    rw [← hed] at hpd
    apply ha e d
    rcases hpe with hpe | hpe <;> rcases hpd with hpd | hpd
    · exact Or.inl (hpd.symm.trans hpe)
    · right
      rw [hpe] at hpd
      calc
        a d = -(-a d) := (neg_neg _).symm
        _ = -a e := congrArg Neg.neg hpd.symm
    · exact Or.inr (hpd.symm.trans hpe)
    · exact Or.inl (neg_injective (hpd.symm.trans hpe))
  have hs : Function.Surjective p := by
    intro f
    obtain ⟨e, he⟩ := hr f
    exact ⟨e, hb (p e) f (linearForm_eq_or_eq_neg_of_transport U
      (a e) (b (p e)) (b f) (hp e) he)⟩
  exact ⟨Equiv.ofBijective p ⟨hi, hs⟩, hp⟩

end SignedCoordinateEquivalence

section WeightedCoordinateReverse

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]

theorem weightedIsometry_coordinate_transport_reverse
    (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (T : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm)
    (hT : ∀ x : weightedCycleSpan G ell hell,
      T x ∈ weightedIntegralLattice H m hm ↔
        x ∈ weightedIntegralLattice G ell hell)
    (f : F) (hf : cycleIntrinsicCoordinate H f ≠ 0) :
    let U := ((weightedCycleEquiv G ell hell).trans T.toLinearEquiv).trans
      (weightedCycleEquiv H m hm).symm
    ∃ e : E, cycleIntrinsicCoordinate G e ≠ 0 ∧
      ((cycleIntrinsicCoordinate H f).comp U.toLinearMap = cycleIntrinsicCoordinate G e ∨
        (cycleIntrinsicCoordinate H f).comp U.toLinearMap = -cycleIntrinsicCoordinate G e) := by
  let U := ((weightedCycleEquiv G ell hell).trans T.toLinearEquiv).trans
    (weightedCycleEquiv H m hm).symm
  let R := ((weightedCycleEquiv H m hm).trans T.symm.toLinearEquiv).trans
    (weightedCycleEquiv G ell hell).symm
  have hTs : ∀ y : weightedCycleSpan H m hm,
      T.symm y ∈ weightedIntegralLattice G ell hell ↔
        y ∈ weightedIntegralLattice H m hm := by
    intro y
    simpa only [T.apply_symm_apply] using (hT (T.symm y)).symm
  obtain ⟨e, he, h⟩ := weightedIsometry_coordinate_transport H G m ell hm hell T.symm hTs f hf
  change (cycleIntrinsicCoordinate G e).comp R.toLinearMap = cycleIntrinsicCoordinate H f ∨
    (cycleIntrinsicCoordinate G e).comp R.toLinearMap = -cycleIntrinsicCoordinate H f at h
  have hRU (x : CycleEuclidean G) : R (U x) = x := by
    simp [R, U]
  refine ⟨e, he, ?_⟩
  rcases h with h | h
  · left
    ext x
    have hx := LinearMap.congr_fun h (U x)
    change cycleIntrinsicCoordinate G e (R (U x)) = cycleIntrinsicCoordinate H f (U x) at hx
    rw [hRU] at hx
    exact hx.symm
  · right
    ext x
    have hx := LinearMap.congr_fun h (U x)
    change cycleIntrinsicCoordinate G e (R (U x)) = -cycleIntrinsicCoordinate H f (U x) at hx
    rw [hRU] at hx
    change cycleIntrinsicCoordinate H f (U x) = -cycleIntrinsicCoordinate G e x
    linarith

end WeightedCoordinateReverse

section WeightedReducedEdgeEquivalence

variable {V E W F A B C D : Type*}
  [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]
  [Fintype A] [Fintype B] [DecidableEq B]
  [Fintype C] [Fintype D] [DecidableEq D]

theorem weightedIsometry_reducedEdgeEquiv
    (G : Network V E) (r : C1RepresentativeSystem G)
    (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (G₂ : Network A B) (r₂ : C1RepresentativeSystem G₂)
    (H₂ : Network C D) (j₂ : D ↪ B)
    (hH₂ : H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂)
    (ell : F → ℝ) (m : D → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (T : weightedCycleSpan H ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H₂ m hm)
    (hT : ∀ x : weightedCycleSpan H ell hell,
      T x ∈ weightedIntegralLattice H₂ m hm ↔
        x ∈ weightedIntegralLattice H ell hell) :
    let U := ((weightedCycleEquiv H ell hell).trans T.toLinearEquiv).trans
      (weightedCycleEquiv H₂ m hm).symm
    ∃ q : F ≃ D, ∀ e,
      (cycleIntrinsicCoordinate H₂ (q e)).comp U.toLinearMap = cycleIntrinsicCoordinate H e ∨
      (cycleIntrinsicCoordinate H₂ (q e)).comp U.toLinearMap = -cycleIntrinsicCoordinate H e := by
  let U := ((weightedCycleEquiv H ell hell).trans T.toLinearEquiv).trans
    (weightedCycleEquiv H₂ m hm).symm
  apply signedCoordinate_exists_equiv U (cycleIntrinsicCoordinate H) (cycleIntrinsicCoordinate H₂)
  · exact reduction_coordinate_eq_of_eq_or_eq_neg G r H j hH
  · exact reduction_coordinate_eq_of_eq_or_eq_neg G₂ r₂ H₂ j₂ hH₂
  · intro e
    have he : cycleIntrinsicCoordinate H e ≠ 0 := by
      intro hz
      exact graphic_reduction_no_coloop G r H j hH e
        ((cycleIntrinsicCoordinate_eq_zero_iff_isColoop H e).mp hz)
    obtain ⟨f, _, hf⟩ := weightedIsometry_coordinate_transport H H₂ ell m hell hm T hT e he
    exact ⟨f, hf⟩
  · intro f
    have hf : cycleIntrinsicCoordinate H₂ f ≠ 0 := by
      intro hz
      exact graphic_reduction_no_coloop G₂ r₂ H₂ j₂ hH₂ f
        ((cycleIntrinsicCoordinate_eq_zero_iff_isColoop H₂ f).mp hz)
    obtain ⟨e, _, he⟩ := weightedIsometry_coordinate_transport_reverse H H₂ ell m hell hm T hT f hf
    exact ⟨e, he⟩

end WeightedReducedEdgeEquivalence

section WeightedPairingTransport

variable {V E W F : Type*} [Fintype E]
  [Fintype F]

theorem weightedIsometry_pairing_transport
    (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (T : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm)
    (x y : CycleEuclidean G) :
    let U := ((weightedCycleEquiv G ell hell).trans T.toLinearEquiv).trans
      (weightedCycleEquiv H m hm).symm
    weightedPairing m (U x).val (U y).val = weightedPairing ell x.val y.val := by
  let U := ((weightedCycleEquiv G ell hell).trans T.toLinearEquiv).trans
    (weightedCycleEquiv H m hm).symm
  have hU (z : CycleEuclidean G) :
      weightedCycleEquiv H m hm (U z) = T (weightedCycleEquiv G ell hell z) := by
    change weightedCycleEquiv H m hm ((weightedCycleEquiv H m hm).symm
      (T (weightedCycleEquiv G ell hell z))) = _
    exact LinearEquiv.apply_symm_apply _ _
  change weightedPairing m (U x).val (U y).val = weightedPairing ell x.val y.val
  rw [← weightedCycle_inner H m hm, ← weightedCycle_inner G ell hell, hU, hU]
  exact T.inner_map_map _ _

end WeightedPairingTransport

section SignedCoordinateProduct

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

theorem linearForm_product_of_signed_transport
    (U : X ≃ₗ[ℝ] Y) (a : X →ₗ[ℝ] ℝ) (b : Y →ₗ[ℝ] ℝ)
    (h : b.comp U.toLinearMap = a ∨ b.comp U.toLinearMap = -a)
    (x y : X) :
    b (U x) * b (U y) = a x * a y := by
  rcases h with h | h
  · have hx := LinearMap.congr_fun h x
    have hy := LinearMap.congr_fun h y
    change b (U x) = a x at hx
    change b (U y) = a y at hy
    rw [hx, hy]
  · have hx := LinearMap.congr_fun h x
    have hy := LinearMap.congr_fun h y
    change b (U x) = -a x at hx
    change b (U y) = -a y at hy
    rw [hx, hy]
    ring

end SignedCoordinateProduct

section IntrinsicLengthIsolation

variable {V E : Type*} [Fintype E]

theorem weightedPairing_eq_length_of_coordinate_products
    (G : Network V E) (ell : E → ℝ)
    (x y : CycleEuclidean G) (e : E)
    (he : cycleIntrinsicCoordinate G e x * cycleIntrinsicCoordinate G e y = 1)
    (hz : ∀ f : E, f ≠ e →
      cycleIntrinsicCoordinate G f x * cycleIntrinsicCoordinate G f y = 0) :
    weightedPairing ell x.val y.val = ell e := by
  classical
  change (∑ f : E, ell f * x.val f * y.val f) = ell e
  rw [Finset.sum_eq_single e]
  · change x.val e * y.val e = 1 at he
    rw [mul_assoc, he, mul_one]
  · intro f _ hf
    have h := hz f hf
    change x.val f * y.val f = 0 at h
    rw [mul_assoc, h, mul_zero]
  · simp

end IntrinsicLengthIsolation

section WeightedReducedLengthEquivalence

variable {V E W F A B C D : Type*}
  [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]
  [Fintype A] [Fintype B] [DecidableEq B]
  [Fintype C] [Fintype D] [DecidableEq D]

theorem weightedIsometry_reducedLengthEquiv
    (G : Network V E) (r : C1RepresentativeSystem G)
    (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (G₂ : Network A B) (r₂ : C1RepresentativeSystem G₂)
    (H₂ : Network C D) (j₂ : D ↪ B)
    (hH₂ : H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂)
    (ell : F → ℝ) (m : D → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (T : weightedCycleSpan H ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H₂ m hm)
    (hT : ∀ x : weightedCycleSpan H ell hell,
      T x ∈ weightedIntegralLattice H₂ m hm ↔
        x ∈ weightedIntegralLattice H ell hell) :
    let U := ((weightedCycleEquiv H ell hell).trans T.toLinearEquiv).trans
      (weightedCycleEquiv H₂ m hm).symm
    ∃ q : F ≃ D, (∀ e, m (q e) = ell e) ∧
      (∀ e, (cycleIntrinsicCoordinate H₂ (q e)).comp U.toLinearMap = cycleIntrinsicCoordinate H e ∨
        (cycleIntrinsicCoordinate H₂ (q e)).comp U.toLinearMap = -cycleIntrinsicCoordinate H e) := by
  let U := ((weightedCycleEquiv H ell hell).trans T.toLinearEquiv).trans
    (weightedCycleEquiv H₂ m hm).symm
  obtain ⟨q, hq⟩ := weightedIsometry_reducedEdgeEquiv G r H j hH G₂ r₂ H₂ j₂ hH₂ ell m hell hm T hT
  refine ⟨q, ?_, hq⟩
  intro e
  obtain ⟨a, b, ha, hb, hae, hbe, hi, hpair⟩ :=
    reduction_edgeLength_reconstruction G r H j hH ell e
  let x : CycleEuclidean H := (integralIntrinsicEquiv H.intCycleLattice ⟨a, ha.1⟩).val
  let y : CycleEuclidean H := (integralIntrinsicEquiv H.intCycleLattice ⟨b, hb.1⟩).val
  have hx : cycleIntrinsicCoordinate H e x = 1 := by
    change (a e : ℝ) = 1
    exact_mod_cast hae
  have hy : cycleIntrinsicCoordinate H e y = 1 := by
    change (b e : ℝ) = 1
    exact_mod_cast hbe
  have hp (f : F) : cycleIntrinsicCoordinate H₂ (q f) (U x) *
      cycleIntrinsicCoordinate H₂ (q f) (U y) =
        cycleIntrinsicCoordinate H f x * cycleIntrinsicCoordinate H f y :=
    linearForm_product_of_signed_transport U (cycleIntrinsicCoordinate H f)
      (cycleIntrinsicCoordinate H₂ (q f)) (hq f) x y
  have he : cycleIntrinsicCoordinate H₂ (q e) (U x) *
      cycleIntrinsicCoordinate H₂ (q e) (U y) = 1 := by
    rw [hp, hx, hy, mul_one]
  have hz : ∀ d : D, d ≠ q e → cycleIntrinsicCoordinate H₂ d (U x) *
      cycleIntrinsicCoordinate H₂ d (U y) = 0 := by
    intro d hd
    obtain ⟨f, rfl⟩ := q.surjective d
    have hf : f ≠ e := fun h => hd (congrArg q h)
    rw [hp]
    change (a f : ℝ) * (b f : ℝ) = 0
    rcases hi f hf with h | h <;> simp [h]
  calc
    m (q e) = weightedPairing m (U x).val (U y).val :=
      (weightedPairing_eq_length_of_coordinate_products H₂ m (U x) (U y) (q e) he hz).symm
    _ = weightedPairing ell x.val y.val :=
      weightedIsometry_pairing_transport H H₂ ell m hell hm T x y
    _ = ell e := hpair

end WeightedReducedLengthEquivalence

section AggregatedLengthReconstruction

variable {V E W F A B C D : Type*}
  [Fintype V] [Fintype E] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq F]
  [Fintype A] [Fintype B] [DecidableEq B]
  [Fintype C] [Fintype D] [DecidableEq D]

theorem weightedIsometry_aggregatedLengthEquiv
    (G : Network V E) (r : C1RepresentativeSystem G)
    (H : Network W F) (j : F ↪ E)
    (hH : H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r)
    (G₂ : Network A B) (r₂ : C1RepresentativeSystem G₂)
    (H₂ : Network C D) (j₂ : D ↪ B)
    (hH₂ : H₂.graphicMatroid.mapEmbedding j₂ = C1ReducedMatroid G₂ r₂)
    (ell : E → ℝ) (m : B → ℝ)
    (b₁ : C1Classes G ≃ F) (b₂ : C1Classes G₂ ≃ D)
    (l₁ : F → ℝ) (l₂ : D → ℝ)
    (hl₁ : ∀ c, l₁ (b₁ c) = C1AggregatedLength G ell c)
    (hl₂ : ∀ c, l₂ (b₂ c) = C1AggregatedLength G₂ m c)
    (hp₁ : ∀ e, 0 < l₁ e) (hp₂ : ∀ f, 0 < l₂ f)
    (T : weightedCycleSpan H l₁ hp₁ ≃ₗᵢ[ℝ] weightedCycleSpan H₂ l₂ hp₂)
    (hT : ∀ x : weightedCycleSpan H l₁ hp₁,
      T x ∈ weightedIntegralLattice H₂ l₂ hp₂ ↔
        x ∈ weightedIntegralLattice H l₁ hp₁) :
    let U := ((weightedCycleEquiv H l₁ hp₁).trans T.toLinearEquiv).trans
      (weightedCycleEquiv H₂ l₂ hp₂).symm
    ∃ (q : F ≃ D) (p : C1Classes G ≃ C1Classes G₂),
      (∀ c, b₂ (p c) = q (b₁ c)) ∧
      (∀ c, C1AggregatedLength G₂ m (p c) = C1AggregatedLength G ell c) ∧
      (∀ e, l₂ (q e) = l₁ e) ∧
      (∀ e, (cycleIntrinsicCoordinate H₂ (q e)).comp U.toLinearMap = cycleIntrinsicCoordinate H e ∨
        (cycleIntrinsicCoordinate H₂ (q e)).comp U.toLinearMap = -cycleIntrinsicCoordinate H e) := by
  obtain ⟨q, hq, hs⟩ := weightedIsometry_reducedLengthEquiv
    G r H j hH G₂ r₂ H₂ j₂ hH₂ l₁ l₂ hp₁ hp₂ T hT
  let p := (b₁.trans q).trans b₂.symm
  have hp (c : C1Classes G) : b₂ (p c) = q (b₁ c) := by
    simp [p]
  refine ⟨q, p, hp, ?_, hq, hs⟩
  intro c
  calc
    C1AggregatedLength G₂ m (p c) = l₂ (b₂ (p c)) := (hl₂ (p c)).symm
    _ = l₂ (q (b₁ c)) := congrArg l₂ (hp c)
    _ = l₁ (b₁ c) := hq (b₁ c)
    _ = C1AggregatedLength G ell c := hl₁ c

end AggregatedLengthReconstruction

section CoordinateSquareTransport

variable {V E W F A B : Type*} [Fintype E] [Fintype F] [Fintype B]

def CycleCoordinateSquareTransport (G : Network V E) (H : Network W F)
    (q : E ≃ F) : Prop :=
  ∃ T : (E → ℤ) ≃ₗ[ℤ] (F → ℤ),
    (∀ x, T x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice) ∧
    (∀ x e, (T x (q e)) ^ 2 = (x e) ^ 2)

theorem coordinateSquareTransport_refl (G : Network V E) :
    CycleCoordinateSquareTransport G G (Equiv.refl E) := by
  exact ⟨LinearEquiv.refl ℤ (E → ℤ), fun _ => Iff.rfl, fun _ _ => rfl⟩

theorem coordinateSquareTransport_symm
    {G : Network V E} {H : Network W F} {q : E ≃ F}
    (h : CycleCoordinateSquareTransport G H q) :
    CycleCoordinateSquareTransport H G q.symm := by
  obtain ⟨T, hc, hs⟩ := h
  refine ⟨T.symm, ?_, ?_⟩
  · intro x
    simpa only [T.apply_symm_apply] using (hc (T.symm x)).symm
  · intro x f
    simpa only [T.apply_symm_apply, q.apply_symm_apply] using
      (hs (T.symm x) (q.symm f)).symm

theorem coordinateSquareTransport_trans
    {G : Network V E} {H : Network W F} {J : Network A B}
    {q : E ≃ F} {p : F ≃ B}
    (hGH : CycleCoordinateSquareTransport G H q)
    (hHJ : CycleCoordinateSquareTransport H J p) :
    CycleCoordinateSquareTransport G J (q.trans p) := by
  obtain ⟨T, hc, hs⟩ := hGH
  obtain ⟨S, hd, ht⟩ := hHJ
  refine ⟨T.trans S, ?_, ?_⟩
  · intro x
    exact (hd (T x)).trans (hc x)
  · intro x e
    exact (ht (T x) (q e)).trans (hs x e)

end CoordinateSquareTransport

section ElementaryCoordinateSquareTransport

variable {V W E F : Type*} [Fintype E] [Fintype F]

theorem coordinateSquareTransport_of_cycleLattice_eq
    (G : Network V E) (H : Network W E)
    (h : G.intCycleLattice = H.intCycleLattice) :
    CycleCoordinateSquareTransport G H (Equiv.refl E) := by
  refine ⟨LinearEquiv.refl ℤ (E → ℤ), ?_, fun _ _ => rfl⟩
  intro x
  change x ∈ H.intCycleLattice ↔ x ∈ G.intCycleLattice
  rw [h]

theorem coordinateSquareTransport_of_signedEdgeEquiv
    (G : Network V E) (H : Network W E) (m : E → Bool)
    (h : ∀ x, signedEdgeEquiv m x ∈ H.intCycleLattice ↔
      x ∈ G.intCycleLattice) :
    CycleCoordinateSquareTransport G H (Equiv.refl E) := by
  refine ⟨signedEdgeEquiv m, h, ?_⟩
  intro x e
  change (signedEdgeEquiv m x e) ^ 2 = (x e) ^ 2
  simpa only [pow_two] using signedEdgeEquiv_mul m x x e

theorem coordinateSquareTransport_reindexEdges
    (G : Network V F) (a : E ≃ F) :
    CycleCoordinateSquareTransport G (G.reindexEdges a) a.symm := by
  refine ⟨edgeRelabelEquiv a, edgeRelabelEquiv_mem_cycle_iff G a, ?_⟩
  intro x f
  rw [edgeRelabelEquiv_apply, a.apply_symm_apply]

end ElementaryCoordinateSquareTransport

section WhitneyTwistCoordinateTransport

variable {A B E F K : Type*} [Fintype B] [DecidableEq B]
  [Fintype E] [Fintype F] [Fintype K]

theorem whitneyTwist_coordinateSquareTransport
    (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    CycleCoordinateSquareTransport
      (whitneyDirect P Q a₀ a₁ b₀ b₁)
      (whitneyCrossed P Q a₀ a₁ b₀ b₁) (Equiv.refl (E ⊕ F)) := by
  exact coordinateSquareTransport_of_signedEdgeEquiv _ _
    (Sum.elim (fun _ : E => false) (fun _ : F => true))
    (fun x => (whitneyFlip_cycle_iff P Q a₀ a₁ b₀ b₁ ha hb x).symm)

theorem whitneyReindexedTwist_coordinateSquareTransport
    (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (e : K ≃ E ⊕ F) :
    CycleCoordinateSquareTransport
      ((whitneyDirect P Q a₀ a₁ b₀ b₁).reindexEdges e)
      ((whitneyCrossed P Q a₀ a₁ b₀ b₁).reindexEdges e) (Equiv.refl K) := by
  have h := coordinateSquareTransport_trans
    (coordinateSquareTransport_symm
      (coordinateSquareTransport_reindexEdges (whitneyDirect P Q a₀ a₁ b₀ b₁) e))
    (coordinateSquareTransport_trans
      (whitneyTwist_coordinateSquareTransport P Q a₀ a₁ b₀ b₁ ha hb)
      (coordinateSquareTransport_reindexEdges (whitneyCrossed P Q a₀ a₁ b₀ b₁) e))
  simpa using h

end WhitneyTwistCoordinateTransport

section WhitneyCoordinateSquareClosure

universe u v w

variable {K : Type v} [Fintype K]

theorem whitneyElementary_coordinateSquareTransport
    {X Y : WhitneyNetwork.{u, v} K}
    (h : WhitneyElementary.{u, v, w} K X Y) :
    CycleCoordinateSquareTransport X.network Y.network (Equiv.refl K) := by
  cases h with
  | removeIsolated G =>
    exact coordinateSquareTransport_of_cycleLattice_eq _ _
      (whitneyRemoveIsolated_cycleLattice_eq G).symm
  | identify G a b hne h =>
    exact coordinateSquareTransport_of_cycleLattice_eq _ _
      (whitneyIdentify_cycleLattice_eq G a b hne h).symm
  | split a b hne G H h =>
    exact coordinateSquareTransport_of_cycleLattice_eq _ _
      (whitneySplit_cycleLattice_eq a b hne G H h)
  | twist P Q a₀ a₁ b₀ b₁ ha hb e =>
    exact whitneyReindexedTwist_coordinateSquareTransport P Q a₀ a₁ b₀ b₁ ha hb e
  | reindexVertices G a =>
    exact coordinateSquareTransport_of_cycleLattice_eq _ _
      (vertexRelabel_cycle_eq G a).symm
  | reorient G m =>
    exact coordinateSquareTransport_of_signedEdgeEquiv _ _ m
      (signedEdgeEquiv_mem_cycle_iff G m)

theorem whitneyEquivalent_coordinateSquareTransport
    {X Y : WhitneyNetwork.{u, v} K}
    (h : WhitneyEquivalent.{u, v, w} K X Y) :
    CycleCoordinateSquareTransport X.network Y.network (Equiv.refl K) := by
  apply whitneyEquivalent_minimal
    (fun A B => CycleCoordinateSquareTransport A.network B.network (Equiv.refl K)) _ _ h
  · constructor
    · intro A
      exact coordinateSquareTransport_refl A.network
    · intro A B hab
      simpa using coordinateSquareTransport_symm hab
    · intro A B C hab hbc
      simpa using coordinateSquareTransport_trans hab hbc
  · intro A B hab
    exact whitneyElementary_coordinateSquareTransport hab

end WhitneyCoordinateSquareClosure

section WhitneyTwoIsomorphicCoordinateTransport

variable {V W E F : Type*} [Fintype V] [Fintype W]
  [Fintype E] [Fintype F]

theorem whitneyVertexRepresentative_coordinateSquareTransport
    (G : Network V E) :
    CycleCoordinateSquareTransport G (whitneyVertexRepresentative.{0} G)
      (Equiv.refl E) := by
  unfold whitneyVertexRepresentative
  exact coordinateSquareTransport_of_cycleLattice_eq _ _
    (vertexRelabel_cycle_eq G _).symm

theorem whitneyTwoIsomorphic_coordinateSquareTransport
    (G : Network V E) (H : Network W F) (q : E ≃ F)
    (h : WhitneyTwoIsomorphic G H q) :
    CycleCoordinateSquareTransport G H q := by
  unfold WhitneyTwoIsomorphic at h
  have hm := whitneyEquivalent_coordinateSquareTransport h
  change CycleCoordinateSquareTransport (whitneyVertexRepresentative.{0} G)
    ((whitneyVertexRepresentative.{0} H).reindexEdges q) (Equiv.refl E) at hm
  have ht := coordinateSquareTransport_trans
    (whitneyVertexRepresentative_coordinateSquareTransport G)
    (coordinateSquareTransport_trans hm
      (coordinateSquareTransport_symm
        (coordinateSquareTransport_trans
          (whitneyVertexRepresentative_coordinateSquareTransport H)
          (coordinateSquareTransport_reindexEdges (whitneyVertexRepresentative.{0} H) q))))
  simpa using ht

end WhitneyTwoIsomorphicCoordinateTransport

section GraphicMatroidCoordinateTransport

variable {V W E F : Type*} [Fintype V] [Fintype W]
  [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem graphicMatroid_iso_implies_coordinateSquareTransport
    (G : Network V E) (H : Network W F) (q : E ≃ F)
    (hq : G.graphicMatroid.mapEquiv q = H.graphicMatroid) :
    CycleCoordinateSquareTransport G H q := by
  classical
  have hm : (whitneyRemoveIsolated G).graphicMatroid.mapEquiv q =
      (whitneyRemoveIsolated H).graphicMatroid := by
    rw [whitneyRemoveIsolated_matroid, whitneyRemoveIsolated_matroid]
    exact hq
  have hw := (whitney_twoIsomorphism_theorem
    (whitneyRemoveIsolated G) (whitneyRemoveIsolated H) q
    (whitneyRemoveIsolated_everyVertex_incident G)
    (whitneyRemoveIsolated_everyVertex_incident H)).mp hm
  obtain ⟨T, hc, hs⟩ := whitneyTwoIsomorphic_coordinateSquareTransport
    (whitneyRemoveIsolated G) (whitneyRemoveIsolated H) q hw
  refine ⟨T, ?_, hs⟩
  intro x
  have hx := hc x
  rw [whitneyRemoveIsolated_cycleLattice_eq G,
    whitneyRemoveIsolated_cycleLattice_eq H] at hx
  exact hx

end GraphicMatroidCoordinateTransport

section WeightedEnergyTransport

variable {V W E F : Type*}
  [Fintype E] [Fintype F]

theorem coordinateSquareTransport_weightedEnergy
    (G : Network V E) (H : Network W F) (q : E ≃ F)
    (h : CycleCoordinateSquareTransport G H q)
    (ell : E → ℝ) (m : F → ℝ)
    (hm : ∀ e, m (q e) = ell e) :
    ∃ C : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice,
      ∀ x : G.intCycleLattice,
        (∑ f : F, m f * ((C x).val f : ℝ) ^ 2) =
          ∑ e : E, ell e * (x.val e : ℝ) ^ 2 := by
  obtain ⟨T, hc, hs⟩ := h
  refine ⟨restrictIntegralEquiv _ _ T hc, ?_⟩
  intro x
  change (∑ f : F, m f * (T x.val f : ℝ) ^ 2) =
    ∑ e : E, ell e * (x.val e : ℝ) ^ 2
  calc
    (∑ f : F, m f * (T x.val f : ℝ) ^ 2) =
        ∑ e : E, m (q e) * (T x.val (q e) : ℝ) ^ 2 :=
      (Equiv.sum_comp q (fun f => m f * (T x.val f : ℝ) ^ 2)).symm
    _ = ∑ e : E, ell e * (x.val e : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro e _
      have he : (T x.val (q e) : ℝ) ^ 2 = (x.val e : ℝ) ^ 2 := by
        exact_mod_cast hs x.val e
      rw [hm e, he]

end WeightedEnergyTransport

section WeightedTorelliConverse

variable {V W E F : Type*} [Fintype V] [Fintype W]
  [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem weightedAlbanese_of_lengthPreserving_matroid_iso
    (G : Network V E) (H : Network W F) (q : E ≃ F)
    (hq : G.graphicMatroid.mapEquiv q = H.graphicMatroid)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (hlen : ∀ e, m (q e) = ell e) :
    ∃ f : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H m hm,
      f 0 = 0 := by
  have ht := graphicMatroid_iso_implies_coordinateSquareTransport G H q hq
  obtain ⟨C, hC⟩ := coordinateSquareTransport_weightedEnergy G H q ht ell m hlen
  obtain ⟨T, hT⟩ := exists_weighted_linear_isometry G H ell m hell hm C hC
  obtain ⟨f, hf, _⟩ := weightedAlbanese_exists_quotient_isometry G H ell hell m hm T hT
  exact ⟨f, hf⟩

end WeightedTorelliConverse

section IntrinsicLinearRestriction

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

def intrinsicLinearRestriction (L : Submodule ℤ X) (M : Submodule ℤ Y)
    (U : X ≃ₗ[ℝ] Y) (hU : ∀ x, U x ∈ M ↔ x ∈ L) :
    L ≃ₗ[ℤ] M :=
  restrictZLinearEquiv L M (U.restrictScalars ℤ) hU

end IntrinsicLinearRestriction

section IntegralCycleTransport

variable {V W E F : Type*} [Fintype E] [Fintype F]

theorem cycleIntegralEquiv_of_intrinsicLinearTransport
    (G : Network V E) (H : Network W F)
    (U : CycleEuclidean G ≃ₗ[ℝ] CycleEuclidean H)
    (hU : ∀ x, U x ∈ intrinsicLattice H.intCycleLattice ↔
      x ∈ intrinsicLattice G.intCycleLattice) :
    ∃ C : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice,
      ∀ x : G.intCycleLattice,
        (integralIntrinsicEquiv H.intCycleLattice (C x)).val =
          U (integralIntrinsicEquiv G.intCycleLattice x).val := by
  let R := intrinsicLinearRestriction (intrinsicLattice G.intCycleLattice)
    (intrinsicLattice H.intCycleLattice) U hU
  let C := (integralIntrinsicEquiv G.intCycleLattice).trans
    (R.trans (integralIntrinsicEquiv H.intCycleLattice).symm)
  refine ⟨C, ?_⟩
  intro x
  change (integralIntrinsicEquiv H.intCycleLattice
    ((integralIntrinsicEquiv H.intCycleLattice).symm
      (R (integralIntrinsicEquiv G.intCycleLattice x)))).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end IntegralCycleTransport

section IntegralSignedCoordinateTransport

variable {V W E F : Type*} [Fintype E] [Fintype F]

theorem integralCoordinate_signed_transport
    (G : Network V E) (H : Network W F)
    (U : CycleEuclidean G ≃ₗ[ℝ] CycleEuclidean H)
    (C : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hC : ∀ x : G.intCycleLattice,
      (integralIntrinsicEquiv H.intCycleLattice (C x)).val =
        U (integralIntrinsicEquiv G.intCycleLattice x).val)
    (e : E) (f : F)
    (hs : (cycleIntrinsicCoordinate H f).comp U.toLinearMap =
        cycleIntrinsicCoordinate G e ∨
      (cycleIntrinsicCoordinate H f).comp U.toLinearMap =
        -cycleIntrinsicCoordinate G e)
    (x : G.intCycleLattice) :
    (C x).val f = x.val e ∨ (C x).val f = -x.val e := by
  rcases hs with hs | hs
  · left
    have hx := congrArg (fun l : CycleEuclidean G →ₗ[ℝ] ℝ =>
      l (integralIntrinsicEquiv G.intCycleLattice x).val) hs
    change cycleIntrinsicCoordinate H f
      (U (integralIntrinsicEquiv G.intCycleLattice x).val) =
        (x.val e : ℝ) at hx
    rw [← hC x] at hx
    change ((C x).val f : ℝ) = (x.val e : ℝ) at hx
    exact_mod_cast hx
  · right
    have hx := congrArg (fun l : CycleEuclidean G →ₗ[ℝ] ℝ =>
      l (integralIntrinsicEquiv G.intCycleLattice x).val) hs
    change cycleIntrinsicCoordinate H f
      (U (integralIntrinsicEquiv G.intCycleLattice x).val) =
        -(x.val e : ℝ) at hx
    rw [← hC x] at hx
    change ((C x).val f : ℝ) = -(x.val e : ℝ) at hx
    exact_mod_cast hx

end IntegralSignedCoordinateTransport

section SignedCoordinateInnerTransport

variable {V W E F : Type*} [Fintype E] [Fintype F]

theorem signedCoordinateTransport_inner
    (G : Network V E) (H : Network W F)
    (U : CycleEuclidean G ≃ₗ[ℝ] CycleEuclidean H)
    (q : E ≃ F)
    (hs : ∀ e, (cycleIntrinsicCoordinate H (q e)).comp U.toLinearMap =
        cycleIntrinsicCoordinate G e ∨
      (cycleIntrinsicCoordinate H (q e)).comp U.toLinearMap =
        -cycleIntrinsicCoordinate G e)
    (x y : CycleEuclidean G) :
    inner ℝ (U x) (U y) = inner ℝ x y := by
  change inner ℝ (U x).val (U y).val = inner ℝ x.val y.val
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  calc
    (∑ f : F, (U y).val f * (U x).val f) =
        ∑ e : E, (U y).val (q e) * (U x).val (q e) :=
      (Equiv.sum_comp q (fun f => (U y).val f * (U x).val f)).symm
    _ = ∑ e : E, y.val e * x.val e := by
      apply Finset.sum_congr rfl
      intro e _
      exact linearForm_product_of_signed_transport U
        (cycleIntrinsicCoordinate G e) (cycleIntrinsicCoordinate H (q e))
        (hs e) y x

end SignedCoordinateInnerTransport

section IntegralInnerTransport

variable {V W E F : Type*} [Fintype E] [Fintype F]

theorem signedCoordinateTransport_integralInner
    (G : Network V E) (H : Network W F)
    (U : CycleEuclidean G ≃ₗ[ℝ] CycleEuclidean H)
    (C : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hC : ∀ x : G.intCycleLattice,
      (integralIntrinsicEquiv H.intCycleLattice (C x)).val =
        U (integralIntrinsicEquiv G.intCycleLattice x).val)
    (q : E ≃ F)
    (hs : ∀ e, (cycleIntrinsicCoordinate H (q e)).comp U.toLinearMap =
        cycleIntrinsicCoordinate G e ∨
      (cycleIntrinsicCoordinate H (q e)).comp U.toLinearMap =
        -cycleIntrinsicCoordinate G e)
    (x y : G.intCycleLattice) :
    inner ℝ (integralEmbedding (C x).val) (integralEmbedding (C y).val) =
      inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  change inner ℝ (integralIntrinsicEquiv H.intCycleLattice (C x)).val
      (integralIntrinsicEquiv H.intCycleLattice (C y)).val =
    inner ℝ (integralIntrinsicEquiv G.intCycleLattice x).val
      (integralIntrinsicEquiv G.intCycleLattice y).val
  rw [hC x, hC y]
  exact signedCoordinateTransport_inner G H U q hs _ _

end IntegralInnerTransport

section IntegralSignedCircuitTransport

variable {V W E F : Type*} [Fintype V] [Fintype W]
  [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem integralInnerTransport_signedCircuit_iff
    (G : Network V E) (H : Network W F)
    (C : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hC : ∀ x y : G.intCycleLattice,
      inner ℝ (integralEmbedding (C x).val) (integralEmbedding (C y).val) =
        inner ℝ (integralEmbedding x.val) (integralEmbedding y.val))
    (x : G.intCycleLattice) :
    IsSignedCircuit H (C x).val ↔ IsSignedCircuit G x.val := by
  obtain ⟨_, D, _, _, hD, _, hc, _⟩ :=
    cycleIntrinsicLattice_reconstruction G H (integralEquiv_toIntrinsic C)
      (integralEquiv_toIntrinsic_inner C hC)
  have he : D x = C x := by
    apply (integralIntrinsicEquiv H.intCycleLattice).injective
    calc
      integralIntrinsicEquiv H.intCycleLattice (D x) =
          integralEquiv_toIntrinsic C (integralIntrinsicEquiv G.intCycleLattice x) := hD x
      _ = integralIntrinsicEquiv H.intCycleLattice (C x) := by
        simp only [integralEquiv_toIntrinsic, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply]
  simpa only [he] using hc x

end IntegralSignedCircuitTransport

section FullMatroidSignedSupportTransport

variable {V W E F : Type*} [Fintype V] [Fintype W]
  [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem graphicMatroid_map_eq_of_signedSupport
    (G : Network V E) (H : Network W F)
    (C : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (q : E ≃ F)
    (hc : ∀ x : G.intCycleLattice,
      IsSignedCircuit H (C x).val ↔ IsSignedCircuit G x.val)
    (hs : ∀ (x : G.intCycleLattice) e,
      (C x).val (q e) ≠ 0 ↔ x.val e ≠ 0) :
    G.graphicMatroid.mapEquiv q = H.graphicMatroid := by
  classical
  apply (G.graphicMatroid_map_eq_iff_historical_circuit H q).mpr
  intro A
  constructor
  · intro hA
    obtain ⟨e, he⟩ := D1_circuit_nonempty G hA
    obtain ⟨u, hu, _, huS⟩ := D3_exists_signed_circuit G hA he
    let x : G.intCycleLattice := ⟨u, hu.1⟩
    obtain ⟨B, hB, hBS⟩ := ((hc x).mpr hu).2.2
    have hBA : B = A.map q.toEmbedding := by
      ext f
      obtain ⟨i, rfl⟩ := q.surjective f
      rw [← hBS (q i), hs x i]
      simpa only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq,
        exists_eq_right] using huS i
    simpa only [hBA] using hB
  · intro hA
    obtain ⟨f, hf⟩ := D1_circuit_nonempty H hA
    obtain ⟨v, hv, _, hvS⟩ := D3_exists_signed_circuit H hA hf
    let y : H.intCycleLattice := ⟨v, hv.1⟩
    obtain ⟨x, hx⟩ := C.surjective y
    have hy : IsSignedCircuit H (C x).val := by rw [hx]; exact hv
    obtain ⟨B, hB, hBS⟩ := ((hc x).mp hy).2.2
    have hBA : B = A := by
      ext i
      rw [← hBS i, ← hs x i, hx]
      simpa only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq,
        exists_eq_right] using hvS (q i)
    simpa only [hBA] using hB

end FullMatroidSignedSupportTransport

section IntrinsicMatroidTransport

variable {V W E F : Type*} [Fintype V] [Fintype W]
  [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem graphicMatroid_map_eq_of_intrinsicSignedTransport
    (G : Network V E) (H : Network W F)
    (U : CycleEuclidean G ≃ₗ[ℝ] CycleEuclidean H)
    (hU : ∀ x, U x ∈ intrinsicLattice H.intCycleLattice ↔
      x ∈ intrinsicLattice G.intCycleLattice)
    (q : E ≃ F)
    (hs : ∀ e, (cycleIntrinsicCoordinate H (q e)).comp U.toLinearMap =
        cycleIntrinsicCoordinate G e ∨
      (cycleIntrinsicCoordinate H (q e)).comp U.toLinearMap =
        -cycleIntrinsicCoordinate G e) :
    G.graphicMatroid.mapEquiv q = H.graphicMatroid := by
  obtain ⟨C, hC⟩ := cycleIntegralEquiv_of_intrinsicLinearTransport G H U hU
  have hi := signedCoordinateTransport_integralInner G H U C hC q hs
  apply graphicMatroid_map_eq_of_signedSupport G H C q
  · exact integralInnerTransport_signedCircuit_iff G H C hi
  · intro x e
    rcases integralCoordinate_signed_transport G H U C hC e (q e) (hs e) x with h | h
    · rw [h]
    · rw [h, neg_ne_zero]

end IntrinsicMatroidTransport

end Theorie.Reseaux
