import Matroides.GraphicC1Reduction
import Graphes.WeightedGraphicAlbanese

/-! # Weighted Albanese reduction of networks -/

noncomputable section

open scoped Matrix BigOperators Matroid

namespace Theorie.Reseaux

open Theorie

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

section C1WeightedCoordinates

theorem C1_coordinate_sq (G : Network V E)
    (e f : C1Edge G) (h : C1Class G e = C1Class G f)
    (x : G.intCycleLattice) :
    x.val e.val ^ 2 = x.val f.val ^ 2 := by
  classical
  by_cases hef : e = f
  · rw [hef]
  have hne : e.val ≠ f.val := fun h0 => hef (Subtype.ext h0)
  obtain ⟨S, hS⟩ := (C1Class_eq_iff_cut G e f hef).1 h
  have hz := intCycle_dot_intCut_zero G x.val (signedCut G S)
    x.property (signedCut_mem_intCutLattice G S)
  change (∑ a : E, x.val a * signedCut G S a) = 0 at hz
  have hsum : (∑ a : E, x.val a * signedCut G S a) =
      ∑ a ∈ ({e.val, f.val} : Finset E), x.val a * signedCut G S a := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a ha hnot
    have hzero : signedCut G S a = 0 := by
      by_contra hn
      apply hnot
      rw [← hS]
      exact (signedCut_ne_zero_iff G S a).1 hn
    rw [hzero, mul_zero]
  rw [hsum, Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hz
  have he0 : signedCut G S e.val ≠ 0 := by
    apply (signedCut_ne_zero_iff G S e.val).2
    rw [hS]
    simp
  have hf0 : signedCut G S f.val ≠ 0 := by
    apply (signedCut_ne_zero_iff G S f.val).2
    rw [hS]
    simp
  rcases signedCut_values G S e.val with he | he | he
  · rcases signedCut_values G S f.val with hf | hf | hf
    · rw [he, hf] at hz
      have hh : x.val e.val = -x.val f.val := by omega
      rw [hh]
      ring
    · exact (hf0 hf).elim
    · rw [he, hf] at hz
      have hh : x.val e.val = x.val f.val := by omega
      rw [hh]
  · exact (he0 he).elim
  · rcases signedCut_values G S f.val with hf | hf | hf
    · rw [he, hf] at hz
      have hh : x.val e.val = x.val f.val := by omega
      rw [hh]
    · exact (hf0 hf).elim
    · rw [he, hf] at hz
      have hh : x.val e.val = -x.val f.val := by omega
      rw [hh]
      ring

end C1WeightedCoordinates

section C1AggregatedLengths

def C1ClassEdges (G : Network V E) (c : C1Classes G) : Finset (C1Edge G) := by
  classical
  exact Finset.univ.filter (fun e => C1Class G e = c)

theorem mem_classEdges (G : Network V E) (c : C1Classes G) (e : C1Edge G) :
    e ∈ C1ClassEdges G c ↔ C1Class G e = c := by
  classical
  simp [C1ClassEdges]

def C1AggregatedLength (G : Network V E) (ell : E → ℝ)
    (c : C1Classes G) : ℝ :=
  ∑ e ∈ C1ClassEdges G c, ell e.val

theorem representative_mem_classEdges (G : Network V E)
    (r : C1RepresentativeSystem G) (c : C1Classes G) :
    r.val c ∈ C1ClassEdges G c :=
  (mem_classEdges G c (r.val c)).2 (r.property c)

theorem aggregatedLength_pos (G : Network V E) (ell : E → ℝ)
    (hell : ∀ e, 0 < ell e) (c : C1Classes G) :
    0 < C1AggregatedLength G ell c := by
  classical
  unfold C1AggregatedLength
  apply Finset.sum_pos
  · intro e he
    exact hell e.val
  · exact ⟨(chooseC1Representatives G).val c,
      representative_mem_classEdges G (chooseC1Representatives G) c⟩

theorem class_energy (G : Network V E) (ell : E → ℝ)
    (r : C1RepresentativeSystem G) (c : C1Classes G)
    (x : G.intCycleLattice) :
    (∑ e ∈ C1ClassEdges G c, ell e.val * (x.val e.val : ℝ) ^ 2) =
      C1AggregatedLength G ell c * (x.val (r.val c).val : ℝ) ^ 2 := by
  classical
  unfold C1AggregatedLength
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  have hc : C1Class G e = C1Class G (r.val c) :=
    ((mem_classEdges G c e).1 he).trans (r.property c).symm
  have hz := C1_coordinate_sq G e (r.val c) hc x
  have hr : (x.val e.val : ℝ) ^ 2 = (x.val (r.val c).val : ℝ) ^ 2 := by
    exact_mod_cast hz
  rw [hr]

end C1AggregatedLengths

section C1GlobalEnergy

noncomputable instance C1ClassesFintype (G : Network V E) :
    Fintype (C1Classes G) := Fintype.ofFinite _

theorem energy_nonColoop (G : Network V E) (ell : E → ℝ)
    (x : G.intCycleLattice) :
    (∑ e : E, ell e * (x.val e : ℝ) ^ 2) =
      ∑ e : C1Edge G, ell e.val * (x.val e.val : ℝ) ^ 2 := by
  classical
  calc
    (∑ e : E, ell e * (x.val e : ℝ) ^ 2) =
        ∑ e ∈ cycleNonColoopEdges G, ell e * (x.val e : ℝ) ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e he hn
      rw [cycle_zero_outside_nonColoopEdges G x e hn]
      simp
    _ = ∑ e : C1Edge G, ell e.val * (x.val e.val : ℝ) ^ 2 := by
      exact Finset.sum_subtype (cycleNonColoopEdges G) (fun _ => Iff.rfl) _

theorem global_energy (G : Network V E) (ell : E → ℝ)
    (r : C1RepresentativeSystem G) (x : G.intCycleLattice) :
    (∑ e : E, ell e * (x.val e : ℝ) ^ 2) =
      ∑ c : C1Classes G,
        C1AggregatedLength G ell c * (x.val (r.val c).val : ℝ) ^ 2 := by
  classical
  rw [energy_nonColoop G ell x]
  calc
    (∑ e : C1Edge G, ell e.val * (x.val e.val : ℝ) ^ 2) =
        ∑ c : C1Classes G, ∑ e ∈ C1ClassEdges G c,
          ell e.val * (x.val e.val : ℝ) ^ 2 := by
      symm
      exact Finset.sum_fiberwise Finset.univ (C1Class G)
        (fun e => ell e.val * (x.val e.val : ℝ) ^ 2)
    _ = ∑ c : C1Classes G,
        C1AggregatedLength G ell c * (x.val (r.val c).val : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      exact class_energy G ell r c x

end C1GlobalEnergy


section WeightedFullReduction

universe u v

theorem full_reduction_cycles
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (r : C1RepresentativeSystem G) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B)
      (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice),
      H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r ∧
      Set.range j = C1RetainedEdges G r ∧
      (∀ x : G.intCycleLattice, ∀ f : F, (q x).val f = x.val (j f)) := by
  obtain ⟨W, F, iW, iF, iD, H, j, q, hH, hr, hq, _, _, _, _⟩ :=
    graphic_full_reduction_cycles G r
  exact ⟨W, F, iW, iF, iD, H, j, q, hH, hr, hq⟩

end WeightedFullReduction

section ReducedEdgeIdentification

variable {F : Type*}

theorem exists_class_edge_equiv (G : Network V E)
    (r : C1RepresentativeSystem G) (j : F ↪ E)
    (hj : Set.range j = C1RetainedEdges G r) :
    ∃ b : C1Classes G ≃ F, ∀ c, j (b c) = (r.val c).val := by
  classical
  have hex : ∀ c : C1Classes G, ∃ f : F, j f = (r.val c).val := by
    intro c
    have hm : (r.val c).val ∈ Set.range j := by
      rw [hj]
      exact representative_retained G r c
    exact hm
  choose b hb using hex
  have hi : Function.Injective b := by
    intro c d h
    apply representative_val_injective G r
    exact (hb c).symm.trans ((congrArg (fun f : F => j f) h).trans (hb d))
  have hs : Function.Surjective b := by
    intro f
    have hm : j f ∈ C1RetainedEdges G r := by
      rw [← hj]
      exact ⟨f, rfl⟩
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, j.injective ((hb c).trans hc)⟩
  exact ⟨Equiv.ofBijective b ⟨hi, hs⟩, hb⟩

def reducedEdgeLength (G : Network V E) (ell : E → ℝ)
    (b : C1Classes G ≃ F) (f : F) : ℝ :=
  C1AggregatedLength G ell (b.symm f)

theorem reducedEdgeLength_apply (G : Network V E) (ell : E → ℝ)
    (b : C1Classes G ≃ F) (c : C1Classes G) :
    reducedEdgeLength G ell b (b c) = C1AggregatedLength G ell c := by
  simp [reducedEdgeLength]

theorem reducedEdgeLength_pos (G : Network V E) (ell : E → ℝ)
    (hell : ∀ e, 0 < ell e) (b : C1Classes G ≃ F) (f : F) :
    0 < reducedEdgeLength G ell b f :=
  aggregatedLength_pos G ell hell (b.symm f)

end ReducedEdgeIdentification

section ReducedLatticeEnergy

variable {W F : Type*} [Fintype W] [Fintype F]

omit [Fintype W] in
theorem reduced_cycle_energy (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (r : C1RepresentativeSystem G) (j : F ↪ E)
    (b : C1Classes G ≃ F)
    (hb : ∀ c, j (b c) = (r.val c).val)
    (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hq : ∀ x : G.intCycleLattice, ∀ f : F, (q x).val f = x.val (j f))
    (x : G.intCycleLattice) :
    (∑ f : F, reducedEdgeLength G ell b f * ((q x).val f : ℝ) ^ 2) =
      ∑ e : E, ell e * (x.val e : ℝ) ^ 2 := by
  classical
  rw [global_energy G ell r x]
  calc
    (∑ f : F, reducedEdgeLength G ell b f * ((q x).val f : ℝ) ^ 2) =
        ∑ c : C1Classes G,
          reducedEdgeLength G ell b (b c) * ((q x).val (b c) : ℝ) ^ 2 := by
      symm
      exact b.sum_comp (fun f => reducedEdgeLength G ell b f * ((q x).val f : ℝ) ^ 2)
    _ = ∑ c : C1Classes G,
        C1AggregatedLength G ell c * (x.val (r.val c).val : ℝ) ^ 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [reducedEdgeLength_apply, hq x (b c), hb c]

end ReducedLatticeEnergy

section WeightedIntrinsicExtension

variable {W F : Type*} [Fintype F]

omit [Fintype V] [DecidableEq E] in
theorem integral_weighted_norm_sq (G : Network V E)
    (ell : E → ℝ) (hell : ∀ e, 0 < ell e)
    (x : G.intCycleLattice) :
    ‖weightedCycleEquiv G ell hell (integralIntrinsicEquiv G.intCycleLattice x).val‖ ^ 2 =
      ∑ e : E, ell e * (x.val e : ℝ) ^ 2 := by
  rw [weightedCycle_norm_sq]
  unfold weightedPairing
  apply Finset.sum_congr rfl
  intro e he
  change ell e * (x.val e : ℝ) * (x.val e : ℝ) = ell e * (x.val e : ℝ) ^ 2
  ring

omit [Fintype V] [DecidableEq E] in
def cycleIntrinsicEquiv (G : Network V E) (H : Network W F)
    (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice) :
    intrinsicLattice G.intCycleLattice ≃ₗ[ℤ] intrinsicLattice H.intCycleLattice :=
  (integralIntrinsicEquiv G.intCycleLattice).symm.trans
    (q.trans (integralIntrinsicEquiv H.intCycleLattice))

omit [Fintype V] [DecidableEq E] in
theorem cycleIntrinsicEquiv_norm (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hq : ∀ x : G.intCycleLattice,
      (∑ f : F, m f * ((q x).val f : ℝ) ^ 2) =
        ∑ e : E, ell e * (x.val e : ℝ) ^ 2)
    (x : intrinsicLattice G.intCycleLattice) :
    ‖weightedCycleEquiv H m hm (cycleIntrinsicEquiv G H q x).val‖ ^ 2 =
      ‖weightedCycleEquiv G ell hell x.val‖ ^ 2 := by
  obtain ⟨a, rfl⟩ := (integralIntrinsicEquiv G.intCycleLattice).surjective x
  simpa only [cycleIntrinsicEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, integral_weighted_norm_sq] using hq a

end WeightedIntrinsicExtension

section WeightedPolarization

variable {W F : Type*} [Fintype F]

omit [Fintype V] [DecidableEq E] in
theorem cycleIntrinsicEquiv_inner (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hq : ∀ x : G.intCycleLattice,
      (∑ f : F, m f * ((q x).val f : ℝ) ^ 2) =
        ∑ e : E, ell e * (x.val e : ℝ) ^ 2)
    (x y : intrinsicLattice G.intCycleLattice) :
    inner ℝ (weightedCycleEquiv H m hm (cycleIntrinsicEquiv G H q x).val)
      (weightedCycleEquiv H m hm (cycleIntrinsicEquiv G H q y).val) =
    inner ℝ (weightedCycleEquiv G ell hell x.val)
      (weightedCycleEquiv G ell hell y.val) := by
  have hx := cycleIntrinsicEquiv_norm G H ell m hell hm q hq x
  have hy := cycleIntrinsicEquiv_norm G H ell m hell hm q hq y
  have hxy := cycleIntrinsicEquiv_norm G H ell m hell hm q hq (x + y)
  have ha : weightedCycleEquiv H m hm (cycleIntrinsicEquiv G H q (x + y)).val =
      weightedCycleEquiv H m hm (cycleIntrinsicEquiv G H q x).val +
      weightedCycleEquiv H m hm (cycleIntrinsicEquiv G H q y).val := by
    rw [map_add]
    exact map_add (weightedCycleEquiv H m hm) _ _
  have hb : weightedCycleEquiv G ell hell (x + y).val =
      weightedCycleEquiv G ell hell x.val + weightedCycleEquiv G ell hell y.val :=
    map_add (weightedCycleEquiv G ell hell) _ _
  rw [ha, hb, norm_add_sq_real, norm_add_sq_real] at hxy
  linarith

end WeightedPolarization


section WeightedReductionTransport

variable {W F : Type*} [Fintype F]

omit [Fintype V] [DecidableEq E] in
/-- Transport of a cycle lattice equivalence to the weighted integral lattices. -/
def weightedReductionEquiv (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice) :
    weightedIntegralLattice G ell hell ≃ₗ[ℤ] weightedIntegralLattice H m hm :=
  (weightedIntegralEquiv G ell hell).symm.trans
    ((cycleIntrinsicEquiv G H q).trans (weightedIntegralEquiv H m hm))

omit [Fintype V] [DecidableEq E] in
theorem weightedReductionEquiv_inner (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hq : ∀ x : G.intCycleLattice,
      (∑ f : F, m f * ((q x).val f : ℝ) ^ 2) =
        ∑ e : E, ell e * (x.val e : ℝ) ^ 2)
    (x y : weightedIntegralLattice G ell hell) :
    inner ℝ (weightedReductionEquiv G H ell m hell hm q x).val
      (weightedReductionEquiv G H ell m hell hm q y).val =
    inner ℝ x.val y.val := by
  obtain ⟨a, rfl⟩ := (weightedIntegralEquiv G ell hell).surjective x
  obtain ⟨b, rfl⟩ := (weightedIntegralEquiv G ell hell).surjective y
  simpa only [weightedReductionEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, weightedIntegralEquiv_apply] using
    cycleIntrinsicEquiv_inner G H ell m hell hm q hq a b

end WeightedReductionTransport


section WeightedLinearIsometry

variable {W F : Type*} [Fintype F]

omit [Fintype V] [DecidableEq E] in
theorem exists_weighted_linear_isometry_compatible (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hq : ∀ x : G.intCycleLattice,
      (∑ f : F, m f * ((q x).val f : ℝ) ^ 2) =
        ∑ e : E, ell e * (x.val e : ℝ) ^ 2) :
    ∃ T : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm,
      (∀ x : weightedIntegralLattice G ell hell,
        T x.val = (weightedReductionEquiv G H ell m hell hm q x).val) ∧
      (∀ x : weightedCycleSpan G ell hell,
        T x ∈ WeightedCycleIntegral H m hm ↔ x ∈ WeightedCycleIntegral G ell hell) := by
  exact weightedLattice_exists_real_isometric_extension G H ell hell m hm
    (weightedReductionEquiv G H ell m hell hm q)
    (weightedReductionEquiv_inner G H ell m hell hm q hq)

omit [Fintype V] [DecidableEq E] in
theorem exists_weighted_linear_isometry (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hq : ∀ x : G.intCycleLattice,
      (∑ f : F, m f * ((q x).val f : ℝ) ^ 2) =
        ∑ e : E, ell e * (x.val e : ℝ) ^ 2) :
    ∃ T : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm,
      ∀ x : weightedCycleSpan G ell hell,
        T x ∈ WeightedCycleIntegral H m hm ↔ x ∈ WeightedCycleIntegral G ell hell := by
  obtain ⟨T, _, hT⟩ := exists_weighted_linear_isometry_compatible G H ell m hell hm q hq
  exact ⟨T, hT⟩

end WeightedLinearIsometry


section WeightedExtensionMetric

variable {W F : Type*} [Fintype F]

omit [Fintype V] [DecidableEq E] in
theorem weightedCycle_extension_preserves_inner (G : Network V E) (H : Network W F)
    (ell : E → ℝ) (m : F → ℝ)
    (hell : ∀ e, 0 < ell e) (hm : ∀ f, 0 < m f)
    (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
    (hq : ∀ x : G.intCycleLattice,
      (∑ f : F, m f * ((q x).val f : ℝ) ^ 2) =
        ∑ e : E, ell e * (x.val e : ℝ) ^ 2)
    (e : CycleEuclidean G ≃ₗ[ℝ] CycleEuclidean H)
    (he : ∀ x : intrinsicLattice G.intCycleLattice,
      e x.val = (cycleIntrinsicEquiv G H q x).val)
    (x y : CycleEuclidean G) :
    inner ℝ (weightedCycleEquiv H m hm (e x)) (weightedCycleEquiv H m hm (e y)) =
      inner ℝ (weightedCycleEquiv G ell hell x) (weightedCycleEquiv G ell hell y) := by
  let A := weightedCycleEquiv G ell hell
  let B := weightedCycleEquiv H m hm
  let T := A.symm.trans (e.trans B)
  have ht (z : CycleEuclidean G) : T (A z) = B (e z) := by
    simp [T]
  have hcompat (z : weightedIntegralLattice G ell hell) :
      T z.val = (weightedReductionEquiv G H ell m hell hm q z).val := by
    obtain ⟨a, rfl⟩ := (weightedIntegralEquiv G ell hell).surjective z
    simp only [weightedReductionEquiv, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, weightedIntegralEquiv_apply]
    change T (A a.val) = B (cycleIntrinsicEquiv G H q a).val
    rw [ht, he a]
  have hi := integralLattice_extension_preserves_inner
    (weightedIntegralLattice G ell hell) (weightedIntegralLattice H m hm)
    (weightedReductionEquiv G H ell m hell hm q)
    (weightedReductionEquiv_inner G H ell m hell hm q hq)
    T hcompat (A x) (A y)
  rw [ht, ht] at hi
  exact hi

end WeightedExtensionMetric


section GraphicMetricReduction

universe u v

/-- A common structural and metric reduction with explicit cycle and quotient transport. -/
theorem graphic_metric_reduction
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (ell : B → ℝ) (hell : ∀ e, 0 < ell e)
    (r : C1RepresentativeSystem G) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B)
      (q : G.intCycleLattice ≃ₗ[ℤ] H.intCycleLattice)
      (b : C1Classes G ≃ F) (m : F → ℝ) (hm : ∀ f, 0 < m f)
      (T : weightedCycleSpan G ell hell ≃ₗᵢ[ℝ] weightedCycleSpan H m hm)
      (f : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H m hm),
      H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r ∧
      Set.range j = C1RetainedEdges G r ∧
      (∀ x : G.intCycleLattice, ∀ a : F, (q x).val a = x.val (j a)) ∧
      ((∀ a b : A, G.Reaches a b) → ∀ a b : W, H.Reaches a b) ∧
      (∀ a : F, ¬ IsBridge H a) ∧
      (∀ D : Finset F, D.card ≤ 2 → ∀ a b : W,
        H.Reaches a b ↔ (H.restrictEdges (Finset.univ \ D)).Reaches a b) ∧
      (∀ s : C1RepresentativeSystem G, C1ClassMatroid G r = C1ClassMatroid G s) ∧
      (∀ c, j (b c) = (r.val c).val) ∧
      (∀ c, m (b c) = C1AggregatedLength G ell c) ∧
      (∀ x : G.intCycleLattice,
        (∑ a : F, m a * ((q x).val a : ℝ) ^ 2) =
          ∑ a : B, ell a * (x.val a : ℝ) ^ 2) ∧
      (∀ x : weightedIntegralLattice G ell hell,
        T x.val = (weightedReductionEquiv G H ell m hell hm q x).val) ∧
      (∀ x : weightedCycleSpan G ell hell,
        T x ∈ WeightedCycleIntegral H m hm ↔ x ∈ WeightedCycleIntegral G ell hell) ∧
      f 0 = 0 ∧
      weightedAlbaneseProjection H m hm ∘ T =
        f ∘ weightedAlbaneseProjection G ell hell := by
  obtain ⟨W, F, iW, iF, dF, H, j, q, hmat, hj, hq, hconn, hbridge, hreach, hind⟩ :=
    graphic_full_reduction_cycles G r
  let : Fintype W := iW
  let : Fintype F := iF
  let : DecidableEq F := dF
  obtain ⟨b, hb⟩ := exists_class_edge_equiv G r j hj
  let m := reducedEdgeLength G ell b
  have hm : ∀ a, 0 < m a := reducedEdgeLength_pos G ell hell b
  have henergy (x : G.intCycleLattice) :
      (∑ a : F, m a * ((q x).val a : ℝ) ^ 2) =
        ∑ a : B, ell a * (x.val a : ℝ) ^ 2 :=
    reduced_cycle_energy G H ell r j b hb q hq x
  obtain ⟨T, hcompat, hT⟩ :=
    exists_weighted_linear_isometry_compatible G H ell m hell hm q henergy
  obtain ⟨f, hf, hcomm⟩ :=
    weightedAlbanese_exists_quotient_isometry G H ell hell m hm T hT
  exact ⟨W, F, iW, iF, dF, H, j, q, b, m, hm, T, f,
    hmat, hj, hq, hconn, hbridge, hreach, hind, hb,
    reducedEdgeLength_apply G ell b, henergy, hcompat, hT, hf, hcomm⟩

end GraphicMetricReduction


section MetricReductionCorollary

universe u v

theorem metric_reduction
    {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    (G : Network A B) (ell : B → ℝ) (hell : ∀ e, 0 < ell e)
    (r : C1RepresentativeSystem G) :
    ∃ (W : Type u) (F : Type v) (_ : Fintype W) (_ : Fintype F)
      (_ : DecidableEq F) (H : Network W F) (j : F ↪ B)
      (b : C1Classes G ≃ F) (m : F → ℝ) (hm : ∀ f, 0 < m f),
      H.graphicMatroid.mapEmbedding j = C1ReducedMatroid G r ∧
      Set.range j = C1RetainedEdges G r ∧
      (∀ c, j (b c) = (r.val c).val) ∧
      (∀ c, m (b c) = C1AggregatedLength G ell c) ∧
      (∃ f : WeightedAlbanese G ell hell ≃ᵢ WeightedAlbanese H m hm, f 0 = 0) := by
  obtain ⟨W, F, iW, iF, dF, H, j, q, b, m, hm, T, f,
    hmat, hj, _, _, _, _, _, hb, hmclass, _, _, _, hf, _⟩ :=
    graphic_metric_reduction G ell hell r
  exact ⟨W, F, iW, iF, dF, H, j, b, m, hm, hmat, hj, hb, hmclass, ⟨f, hf⟩⟩

end MetricReductionCorollary

section WeightedBridgeContraction

theorem bridge_contraction_energy [DecidableEq V] (G : Network V E)
    (ell : E → ℝ) (e : E) (he : IsBridge G e)
    (x : G.intCycleLattice) :
    (∑ f : ↥(Finset.univ.erase e), ell f.val *
      ((contractCycleEquiv G e (bridge_not_loop G e he) x).val f : ℝ) ^ 2) =
      ∑ f : E, ell f * (x.val f : ℝ) ^ 2 := by
  simp only [contractCycleEquiv_apply]
  rw [Finset.sum_coe_sort (Finset.univ.erase e) (fun f : E => ell f * (x.val f : ℝ) ^ 2)]
  have hz : ell e * (x.val e : ℝ) ^ 2 = 0 := by
    rw [bridge_cycle_zero G e he x]
    simp
  have h := Finset.sum_erase_add (Finset.univ : Finset E)
    (fun f => ell f * (x.val f : ℝ) ^ 2) (Finset.mem_univ e)
  rw [hz, add_zero] at h
  exact h

theorem bridge_contraction_weighted_albanese [DecidableEq V]
    (G : Network V E) (ell : E → ℝ) (hell : ∀ f, 0 < ell f)
    (e : E) (he : IsBridge G e) :
    ∃ f : WeightedAlbanese G ell hell ≃ᵢ
      WeightedAlbanese (G.contractEdge e)
        (fun a : ↥(Finset.univ.erase e) => ell a.val)
        (fun a => hell a.val), f 0 = 0 := by
  let H := G.contractEdge e
  let m : ↥(Finset.univ.erase e) → ℝ := fun a => ell a.val
  have hm : ∀ a, 0 < m a := fun a => hell a.val
  let q := contractCycleEquiv G e (bridge_not_loop G e he)
  have henergy (x : G.intCycleLattice) :
      (∑ a : ↥(Finset.univ.erase e), m a * ((q x).val a : ℝ) ^ 2) =
        ∑ a : E, ell a * (x.val a : ℝ) ^ 2 :=
    bridge_contraction_energy G ell e he x
  obtain ⟨T, hT⟩ := exists_weighted_linear_isometry G H ell m hell hm q henergy
  obtain ⟨f, hf, hcomm⟩ := weightedAlbanese_exists_quotient_isometry G H ell hell m hm T hT
  exact ⟨f, hf⟩

end WeightedBridgeContraction

end Theorie.Reseaux
