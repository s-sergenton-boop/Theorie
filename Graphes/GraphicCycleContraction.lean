import Graphes.GraphicAlbanese
import Graphes.GraphicContraction
import Matroides.GraphicLatticeMetric

/-! # Integral cycle lattices under edge contraction -/

noncomputable section

open scoped Matrix BigOperators Matroid

namespace Theorie.Reseaux

open Theorie

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

section BridgeContraction

def IsBridge (G : Network V E) (e : E) : Prop :=
  ¬ (G.restrictEdges (Finset.univ.erase e)).Reaches (G.tail e) (G.head e)

theorem bridge_iff_coloop (G : Network V E) (e : E) :
    IsBridge G e ↔ G.graphicMatroid.IsColoop e :=
  (G.graphicMatroid_isColoop_iff e).symm

omit [Fintype V] in
theorem bridge_not_loop (G : Network V E) (e : E)
    (he : IsBridge G e) : G.tail e ≠ G.head e := by
  intro h
  apply he
  rw [h]
  exact Relation.ReflTransGen.refl

theorem bridge_cycle_zero (G : Network V E) (e : E)
    (he : IsBridge G e) (x : G.intCycleLattice) : x.val e = 0 := by
  apply cycle_zero_outside_nonColoopEdges G x e
  intro hm
  exact (mem_cycleNonColoopEdges_iff G e).1 hm ((bridge_iff_coloop G e).1 he)

end BridgeContraction

section ContractionIncidence

variable [DecidableEq V]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem contract_incidence_other (G : Network V E) (e f : E)
    (v : V) (ht : v ≠ G.tail e) (hh : v ≠ G.head e) :
    (G.contractNetwork e).incidence ℤ ⟨v, Or.inl hh⟩ f =
      G.incidence ℤ v f := by
  classical
  have hp (w : V) :
      G.contractVertex e w = (⟨v, Or.inl hh⟩ : G.ContractVertex e) ↔ w = v := by
    by_cases hw : w = G.head e
    · simp [Subtype.ext_iff, G.contractVertex_val, hw, Ne.symm ht, Ne.symm hh]
    · simp [Subtype.ext_iff, G.contractVertex_val, hw]
  simp only [Network.incidence, Matrix.of_apply, Network.contractNetwork, hp]
  by_cases ht2 : G.tail f = v <;> by_cases hh2 : G.head f = v <;>
    simp [ht2, hh2]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem contract_incidence_merged (G : Network V E) (e f : E)
    (hne : G.tail e ≠ G.head e) :
    (G.contractNetwork e).incidence ℤ ⟨G.tail e, Or.inr rfl⟩ f =
      G.incidence ℤ (G.tail e) f + G.incidence ℤ (G.head e) f := by
  classical
  have hp (w : V) :
      G.contractVertex e w = (⟨G.tail e, Or.inr rfl⟩ : G.ContractVertex e) ↔
        w = G.tail e ∨ w = G.head e := by
    by_cases hw : w = G.head e <;> simp [Subtype.ext_iff, G.contractVertex_val, hw]
  simp only [Network.incidence, Matrix.of_apply, Network.contractNetwork, hp]
  by_cases hta : G.tail f = G.tail e <;> by_cases htb : G.tail f = G.head e <;>
    by_cases hha : G.head f = G.tail e <;> by_cases hhb : G.head f = G.head e <;>
    simp_all [Ne.symm hne]

end ContractionIncidence

section ContractionBalance

open scoped Matrix BigOperators

variable [DecidableEq V]

omit [Fintype V] [DecidableEq E] in
theorem contract_balance_other (G : Network V E) (e : E)
    (v : V) (ht : v ≠ G.tail e) (hh : v ≠ G.head e) (x : E → ℤ) :
    ((G.contractNetwork e).incidence ℤ *ᵥ x) ⟨v, Or.inl hh⟩ =
      (G.incidence ℤ *ᵥ x) v := by
  change (∑ f : E, (G.contractNetwork e).incidence ℤ ⟨v, Or.inl hh⟩ f * x f) =
    ∑ f : E, G.incidence ℤ v f * x f
  simp only [contract_incidence_other G e _ v ht hh]

omit [Fintype V] [DecidableEq E] in
theorem contract_balance_merged (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) (x : E → ℤ) :
    ((G.contractNetwork e).incidence ℤ *ᵥ x) ⟨G.tail e, Or.inr rfl⟩ =
      (G.incidence ℤ *ᵥ x) (G.tail e) + (G.incidence ℤ *ᵥ x) (G.head e) := by
  change (∑ f : E, (G.contractNetwork e).incidence ℤ ⟨G.tail e, Or.inr rfl⟩ f * x f) =
    (∑ f : E, G.incidence ℤ (G.tail e) f * x f) +
    (∑ f : E, G.incidence ℤ (G.head e) f * x f)
  simp only [contract_incidence_merged G e _ hne, add_mul, Finset.sum_add_distrib]

end ContractionBalance

section ContractionCycleDescent

open scoped Matrix BigOperators

variable [DecidableEq V]

omit [Fintype V] [DecidableEq E] in
theorem cycle_mem_contractNetwork (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) (x : E → ℤ)
    (hx : x ∈ G.intCycleLattice) :
    x ∈ (G.contractNetwork e).intCycleLattice := by
  have hx0 : G.incidence ℤ *ᵥ x = 0 := LinearMap.mem_ker.mp hx
  apply LinearMap.mem_ker.mpr
  funext v
  change ((G.contractNetwork e).incidence ℤ *ᵥ x) v = 0
  by_cases ht : v.val = G.tail e
  · have hv : v = ⟨G.tail e, Or.inr rfl⟩ := Subtype.ext ht
    rw [hv, contract_balance_merged G e hne x, hx0]
    rfl
  · have hh : v.val ≠ G.head e := by
      rcases v.property with hh | hh
      · exact hh
      · exact False.elim (ht hh)
    have hv : v = ⟨v.val, Or.inl hh⟩ := rfl
    rw [hv, contract_balance_other G e v.val ht hh x, hx0]
    rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem contract_incidence_loop_zero (G : Network V E) (e : E)
    (v : G.ContractVertex e) :
    (G.contractNetwork e).incidence ℤ v e = 0 := by
  simp only [Network.incidence, Matrix.of_apply, G.contractNetwork_loop e]
  by_cases h : (G.contractNetwork e).head e = v <;> simp [h]

omit [Fintype V] in
theorem contract_update_balance (G : Network V E) (e : E)
    (x : E → ℤ) (k : ℤ) :
    (G.contractNetwork e).incidence ℤ *ᵥ Function.update x e k =
      (G.contractNetwork e).incidence ℤ *ᵥ x := by
  funext v
  change (∑ f : E, (G.contractNetwork e).incidence ℤ v f * Function.update x e k f) =
    ∑ f : E, (G.contractNetwork e).incidence ℤ v f * x f
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : f = e
  · subst f
    simp [contract_incidence_loop_zero]
  · rw [Function.update_of_ne hf]

end ContractionCycleDescent

section ContractionCycleLift

open scoped Matrix BigOperators

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem update_balance (G : Network V E) (e : E)
    (x : E → ℤ) (k : ℤ) (v : V) :
    (G.incidence ℤ *ᵥ Function.update x e k) v =
      (G.incidence ℤ *ᵥ x) v + G.incidence ℤ v e * (k - x e) := by
  classical
  change (∑ f : E, G.incidence ℤ v f * Function.update x e k f) =
    (∑ f : E, G.incidence ℤ v f * x f) + G.incidence ℤ v e * (k - x e)
  have hsum (y : E → ℤ) :
      (∑ f : E, G.incidence ℤ v f * y f) =
        (∑ f ∈ Finset.univ.erase e, G.incidence ℤ v f * y f) +
          G.incidence ℤ v e * y e :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ e)).symm
  rw [hsum (Function.update x e k), hsum x]
  have hr :
      (∑ f ∈ Finset.univ.erase e, G.incidence ℤ v f * Function.update x e k f) =
        ∑ f ∈ Finset.univ.erase e, G.incidence ℤ v f * x f := by
    apply Finset.sum_congr rfl
    intro f hf
    rw [Function.update_of_ne (Finset.mem_erase.mp hf).1]
  rw [hr, Function.update_self]
  ring

end ContractionCycleLift

section ContractionLiftMembership

open scoped Matrix BigOperators

variable [DecidableEq V]

omit [Fintype V] in
theorem cycle_lift_mem (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) (x : E → ℤ)
    (hx : x ∈ (G.contractNetwork e).intCycleLattice) :
    Function.update x e (x e - (G.incidence ℤ *ᵥ x) (G.tail e)) ∈
      G.intCycleLattice := by
  classical
  have hx0 : (G.contractNetwork e).incidence ℤ *ᵥ x = 0 := LinearMap.mem_ker.mp hx
  have hm := contract_balance_merged G e hne x
  rw [hx0] at hm
  change 0 = (G.incidence ℤ *ᵥ x) (G.tail e) +
    (G.incidence ℤ *ᵥ x) (G.head e) at hm
  apply LinearMap.mem_ker.mpr
  funext v
  change (G.incidence ℤ *ᵥ Function.update x e
    (x e - (G.incidence ℤ *ᵥ x) (G.tail e))) v = 0
  rw [update_balance]
  by_cases ht : v = G.tail e
  · subst v
    have hi : G.incidence ℤ (G.tail e) e = 1 := by
      simp [Network.incidence, Ne.symm hne]
    rw [hi]
    ring
  · by_cases hh : v = G.head e
    · subst v
      have hi : G.incidence ℤ (G.head e) e = -1 := by
        simp [Network.incidence, hne]
      rw [hi]
      linarith
    · have ho := contract_balance_other G e v ht hh x
      rw [hx0] at ho
      change 0 = (G.incidence ℤ *ᵥ x) v at ho
      have hi : G.incidence ℤ v e = 0 := by
        simp [Network.incidence, Ne.symm ht, Ne.symm hh]
      rw [hi, zero_mul, add_zero]
      exact ho.symm

end ContractionLiftMembership

section ContractionCycleMaps

open scoped Matrix BigOperators

variable [DecidableEq V]

def contractCycleForward (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) (x : G.intCycleLattice) :
    (G.contractEdge e).intCycleLattice := by
  let z := Function.update x.val e 0
  have hz : ∀ f : E, f ∉ Finset.univ.erase e → z f = 0 := by
    intro f hf
    have he : f = e := by simpa using hf
    subst f
    simp [z]
  have hm : z ∈ (G.contractNetwork e).intCycleLattice := by
    apply LinearMap.mem_ker.mpr
    change (G.contractNetwork e).incidence ℤ *ᵥ z = 0
    rw [show z = Function.update x.val e 0 from rfl, contract_update_balance]
    exact LinearMap.mem_ker.mp (cycle_mem_contractNetwork G e hne x.val x.property)
  refine ⟨fun f => x.val f.val, ?_⟩
  have hr := (cycleLattice_restrict_mem_iff (G.contractNetwork e)
    (Finset.univ.erase e) z hz).2 hm
  have heq : (fun f : ↥(Finset.univ.erase e) => z f.val) =
      (fun f : ↥(Finset.univ.erase e) => x.val f.val) := by
    funext f
    exact Function.update_of_ne (Finset.mem_erase.mp f.property).1 _ _
  rw [heq] at hr
  exact hr

def contractCycleBackward (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) (y : (G.contractEdge e).intCycleLattice) :
    G.intCycleLattice := by
  let z : E → ℤ := fun f => if hf : f ∈ Finset.univ.erase e then y.val ⟨f, hf⟩ else 0
  have hz : ∀ f : E, f ∉ Finset.univ.erase e → z f = 0 := by
    intro f hf
    exact dite_eq_right hf
  have hr : (fun f : ↥(Finset.univ.erase e) => z f.val) = y.val := by
    funext f
    exact dite_eq_left f.property
  have hm : z ∈ (G.contractNetwork e).intCycleLattice := by
    apply (cycleLattice_restrict_mem_iff (G.contractNetwork e)
      (Finset.univ.erase e) z hz).1
    rw [hr]
    exact y.property
  exact ⟨Function.update z e (z e - (G.incidence ℤ *ᵥ z) (G.tail e)),
    cycle_lift_mem G e hne z hm⟩

end ContractionCycleMaps

section ContractionCycleInverse

open scoped Matrix BigOperators

variable [DecidableEq V]

omit [Fintype V] in
theorem contractCycleForward_apply (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) (x : G.intCycleLattice)
    (f : ↥(Finset.univ.erase e)) :
    (contractCycleForward G e hne x).val f = x.val f.val := rfl

omit [Fintype V] in
theorem contractCycleForward_injective (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) :
    Function.Injective (contractCycleForward G e hne) := by
  intro x y hxy
  have ho : ∀ f : E, f ≠ e → x.val f = y.val f := by
    intro f hf
    let a : ↥(Finset.univ.erase e) := ⟨f, Finset.mem_erase.mpr ⟨hf, Finset.mem_univ f⟩⟩
    exact congrArg (fun z : (G.contractEdge e).intCycleLattice => z.val a) hxy
  have hu : Function.update x.val e (y.val e) = y.val := by
    funext f
    by_cases hf : f = e
    · subst f
      exact Function.update_self e (y.val e) x.val
    · rw [Function.update_of_ne hf]
      exact ho f hf
  have hb := update_balance G e x.val (y.val e) (G.tail e)
  have hx : G.incidence ℤ *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
  have hy : G.incidence ℤ *ᵥ y.val = 0 := LinearMap.mem_ker.mp y.property
  have hi : G.incidence ℤ (G.tail e) e = 1 := by
    simp [Network.incidence, Ne.symm hne]
  rw [hu, hx, hy, hi] at hb
  have he : x.val e = y.val e := by
    simp only [Pi.zero_apply, one_mul, zero_add] at hb
    linarith
  apply Subtype.ext
  funext f
  by_cases hf : f = e
  · subst f
    exact he
  · exact ho f hf

omit [Fintype V] in
theorem contractCycleForward_backward (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) (y : (G.contractEdge e).intCycleLattice) :
    contractCycleForward G e hne (contractCycleBackward G e hne y) = y := by
  apply Subtype.ext
  funext f
  rw [contractCycleForward_apply]
  unfold contractCycleBackward
  let z : E → ℤ := fun a => if ha : a ∈ Finset.univ.erase e then y.val ⟨a, ha⟩ else 0
  change Function.update z e (z e - (G.incidence ℤ *ᵥ z) (G.tail e)) f.val = y.val f
  rw [Function.update_of_ne (Finset.mem_erase.mp f.property).1]
  exact dite_eq_left f.property

end ContractionCycleInverse

section ContractionCycleEquivalence

variable [DecidableEq V]

omit [Fintype V] in
theorem contractCycleBackward_forward (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) (x : G.intCycleLattice) :
    contractCycleBackward G e hne (contractCycleForward G e hne x) = x := by
  apply contractCycleForward_injective G e hne
  exact contractCycleForward_backward G e hne (contractCycleForward G e hne x)

def contractCycleEquiv (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) :
    G.intCycleLattice ≃ₗ[ℤ] (G.contractEdge e).intCycleLattice where
  toFun := contractCycleForward G e hne
  invFun := contractCycleBackward G e hne
  left_inv := contractCycleBackward_forward G e hne
  right_inv := contractCycleForward_backward G e hne
  map_add' := by
    intro x y
    apply Subtype.ext
    funext f
    rfl
  map_smul' := by
    intro k x
    apply Subtype.ext
    funext f
    rfl

omit [Fintype V] in
theorem contractCycleEquiv_apply (G : Network V E) (e : E)
    (hne : G.tail e ≠ G.head e) (x : G.intCycleLattice)
    (f : ↥(Finset.univ.erase e)) :
    (contractCycleEquiv G e hne x).val f = x.val f.val := rfl

end ContractionCycleEquivalence

section BridgeContractionMetric

open scoped BigOperators

variable [DecidableEq V]

theorem bridge_contraction_inner (G : Network V E) (e : E)
    (he : IsBridge G e) (x y : G.intCycleLattice) :
    inner ℝ (integralEmbedding (contractCycleEquiv G e (bridge_not_loop G e he) x).val)
      (integralEmbedding (contractCycleEquiv G e (bridge_not_loop G e he) y).val) =
    inner ℝ (integralEmbedding x.val) (integralEmbedding y.val) := by
  rw [integralEmbedding_inner, integralEmbedding_inner]
  simp only [contractCycleEquiv_apply]
  congr 1
  change (∑ f ∈ (Finset.univ.erase e).attach, x.val f.val * y.val f.val) =
    ∑ f : E, x.val f * y.val f
  refine (Finset.sum_attach (Finset.univ.erase e) (fun f : E => x.val f * y.val f)).trans ?_
  have hx := bridge_cycle_zero G e he x
  have hs := Finset.sum_erase_add (Finset.univ : Finset E)
    (fun f => x.val f * y.val f) (Finset.mem_univ e)
  simp [hx]

end BridgeContractionMetric

section BridgeContractionReal

variable [DecidableEq V]

def bridgeIntrinsicEquiv (G : Network V E) (e : E) (he : IsBridge G e) :
    intrinsicLattice G.intCycleLattice ≃ₗ[ℤ]
      intrinsicLattice (G.contractEdge e).intCycleLattice :=
  (integralIntrinsicEquiv G.intCycleLattice).symm.trans
    ((contractCycleEquiv G e (bridge_not_loop G e he)).trans
      (integralIntrinsicEquiv (G.contractEdge e).intCycleLattice))

theorem bridgeIntrinsicEquiv_inner (G : Network V E) (e : E)
    (he : IsBridge G e) (x y : intrinsicLattice G.intCycleLattice) :
    inner ℝ (bridgeIntrinsicEquiv G e he x).val (bridgeIntrinsicEquiv G e he y).val =
      inner ℝ x.val y.val := by
  obtain ⟨a, rfl⟩ := (integralIntrinsicEquiv G.intCycleLattice).surjective x
  obtain ⟨b, rfl⟩ := (integralIntrinsicEquiv G.intCycleLattice).surjective y
  simpa only [bridgeIntrinsicEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    cycleLattice_canonical_inner] using bridge_contraction_inner G e he a b

theorem bridge_contraction_real (G : Network V E) (e : E)
    (he : IsBridge G e) :
    ∃ T : CycleEuclidean G ≃ₗᵢ[ℝ] CycleEuclidean (G.contractEdge e),
      (∀ x : intrinsicLattice G.intCycleLattice,
        T x.val = (bridgeIntrinsicEquiv G e he x).val) ∧
      (∀ x : CycleEuclidean G,
        T x ∈ CycleIntegral (G.contractEdge e) ↔ x ∈ CycleIntegral G) := by
  exact cycleLattice_exists_real_isometric_extension G (G.contractEdge e)
    (bridgeIntrinsicEquiv G e he) (bridgeIntrinsicEquiv_inner G e he)

theorem bridge_contraction_albanese (G : Network V E) (e : E)
    (he : IsBridge G e) :
    ∃ T : CycleEuclidean G ≃ₗᵢ[ℝ] CycleEuclidean (G.contractEdge e),
      ∃ f : Albanese G ≃ᵢ Albanese (G.contractEdge e),
        f 0 = 0 ∧
        (∀ x : intrinsicLattice G.intCycleLattice,
          T x.val = (bridgeIntrinsicEquiv G e he x).val) ∧
        albaneseProjection (G.contractEdge e) ∘ T = f ∘ albaneseProjection G := by
  obtain ⟨T, hT, hL⟩ := bridge_contraction_real G e he
  obtain ⟨f, hf, hc⟩ := albanese_exists_quotient_isometry G (G.contractEdge e) T hL
  exact ⟨T, f, hf, hT, hc⟩

end BridgeContractionReal

end Theorie.Reseaux
