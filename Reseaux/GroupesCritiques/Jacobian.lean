import Reseaux.GroupesCritiques.CriticalGroupCard
import Reseaux.GroupesCritiques.CriticalEdgeClasses
import Reseaux.TransferCoefficients

/-! # IX.K.4 — Intrinsic graph Jacobian -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Integral divisors on the vertex set. -/
abbrev Divisor (V : Type*) := V → ℤ

/-- Degree of an integral divisor. -/
def divisorDegree [Fintype V] : Divisor V →ₗ[ℤ] ℤ where
  toFun D := ∑ v, D v
  map_add' D F := by simp [Finset.sum_add_distrib]
  map_smul' c D := by simp [Finset.mul_sum]

/-- Integral divisors of degree zero. -/
def degreeZero [Fintype V] : Submodule ℤ (Divisor V) :=
  LinearMap.ker divisorDegree

theorem mem_degreeZero_iff [Fintype V] (D : Divisor V) :
    D ∈ degreeZero ↔ ∑ v, D v = 0 := Iff.rfl

variable [Fintype V] [Fintype E]

theorem laplacian_mem_degreeZero (G : Network V E) (f : Divisor V) :
    G.laplacian ℤ *ᵥ f ∈ degreeZero := by
  rw [mem_degreeZero_iff, Network.laplacian, ← Matrix.mulVec_mulVec]
  exact G.sum_incidence_mulVec_int _

/-- The integral Laplacian with codomain restricted to degree-zero divisors. -/
noncomputable def principalMap (G : Network V E) :
    Divisor V →ₗ[ℤ] degreeZero (V := V) :=
  (G.laplacian ℤ).mulVecLin.codRestrict degreeZero (laplacian_mem_degreeZero G)

/-- Principal divisors, as a submodule of the degree-zero divisors. -/
noncomputable def principalDivisors (G : Network V E) :
    Submodule ℤ (degreeZero (V := V)) :=
  LinearMap.range (principalMap G)

theorem mem_principalDivisors_iff (G : Network V E) (D : degreeZero (V := V)) :
    D ∈ principalDivisors G ↔ ∃ f : Divisor V, G.laplacian ℤ *ᵥ f = D.val := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, congrArg Subtype.val hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Subtype.ext hf⟩

/-- The intrinsic Jacobian, without any distinguished vertex. -/
abbrev Jacobian (G : Network V E) :=
  degreeZero (V := V) ⧸ principalDivisors G

/-- Class of a degree-zero divisor in the intrinsic Jacobian. -/
noncomputable def jacobianClass (G : Network V E) :
    degreeZero (V := V) →ₗ[ℤ] Jacobian G :=
  (principalDivisors G).mkQ

theorem jacobianClass_zero_iff (G : Network V E) (D : degreeZero (V := V)) :
    jacobianClass G D = 0 ↔ ∃ f : Divisor V, G.laplacian ℤ *ᵥ f = D.val := by
  change (Submodule.Quotient.mk D : Jacobian G) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_principalDivisors_iff]

variable [DecidableEq V]

/-- Restriction of degree-zero divisors to the vertices outside the ground. -/
def divisorRestriction (b : V) :
    degreeZero (V := V) →ₗ[ℤ] ({v : V // v ∉ ({b} : Finset V)} → ℤ) where
  toFun D v := D.val v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem divisorRestriction_injective (b : V) :
    Function.Injective (divisorRestriction b) := by
  intro D F h
  have hz : ∀ v : V, v ≠ b → D.val v - F.val v = 0 := by
    intro v hv
    have he := congrFun h ⟨v, by simpa using hv⟩
    exact sub_eq_zero.mpr he
  have hs : ∑ v : V, (D.val v - F.val v) = 0 := by
    rw [Finset.sum_sub_distrib, (mem_degreeZero_iff D.val).mp D.property,
      (mem_degreeZero_iff F.val).mp F.property, sub_zero]
  rw [Finset.sum_eq_single b (fun v _ hv => hz v hv) (by simp)] at hs
  apply Subtype.ext
  funext v
  by_cases hv : v = b
  · subst v
    exact sub_eq_zero.mp hs
  · exact sub_eq_zero.mp (hz v hv)

theorem divisorRestriction_surjective (b : V) :
    Function.Surjective (divisorRestriction b) := by
  intro z
  let u := zeroExtend {b} z
  let D : Divisor V := fun v => u v - if v = b then ∑ w : V, u w else 0
  have hD : D ∈ degreeZero := by
    rw [mem_degreeZero_iff]
    simp [D, Finset.sum_sub_distrib]
  refine ⟨⟨D, hD⟩, ?_⟩
  funext v
  have hv : v.val ≠ b := by simpa using v.property
  change D v.val = z v
  simp [D, u, hv, zeroExtend_interior]

/-- Canonical coordinates of degree-zero divisors relative to a ground. -/
noncomputable def divisorRestrictionEquiv (b : V) :
    degreeZero (V := V) ≃ₗ[ℤ] ({v : V // v ∉ ({b} : Finset V)} → ℤ) :=
  LinearEquiv.ofBijective (divisorRestriction b)
    ⟨divisorRestriction_injective b, divisorRestriction_surjective b⟩

theorem principal_restriction_iff (G : Network V E) (b : V)
    (D : degreeZero (V := V)) :
    D ∈ principalDivisors G ↔
      divisorRestriction b D ∈ LinearMap.range (G.reducedLaplacian {b} ℤ).mulVecLin := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (mem_principalDivisors_iff G D).mp h
    let z := normalizedPotential b f
    have he : zeroExtend {b} z = f - (fun _ => f b) :=
      zeroExtend_normalizedPotential b f
    refine ⟨z, ?_⟩
    funext v
    change (G.reducedLaplacian {b} ℤ *ᵥ z) v = D.val v.val
    rw [G.reducedLaplacian_mulVec, he, Matrix.mulVec_sub,
      G.laplacian_mulVec_const, sub_zero, hf]
  · rintro ⟨z, hz⟩
    let f := zeroExtend {b} z
    let F : degreeZero (V := V) := principalMap G f
    have he : F = D := by
      apply divisorRestriction_injective b
      funext v
      change (G.laplacian ℤ *ᵥ f) v.val = D.val v.val
      rw [← G.reducedLaplacian_mulVec {b} z v]
      exact congrFun hz v
    exact ⟨f, he⟩

/-- The canonical map to the historical grounded critical group. -/
noncomputable def groundedClassMap (G : Network V E) (b : V) :
    degreeZero (V := V) →ₗ[ℤ] G.CriticalGroup b :=
  (LinearMap.range (G.reducedLaplacian {b} ℤ).mulVecLin).mkQ ∘ₗ divisorRestriction b

theorem groundedClassMap_ker (G : Network V E) (b : V) :
    LinearMap.ker (groundedClassMap G b) = principalDivisors G := by
  ext D
  change (Submodule.Quotient.mk (divisorRestriction b D) : G.CriticalGroup b) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact (principal_restriction_iff G b D).symm

/-- Canonical identification of the intrinsic Jacobian with any grounded presentation. -/
noncomputable def jacobianCriticalEquiv (G : Network V E) (b : V) :
    Jacobian G ≃ₗ[ℤ] G.CriticalGroup b :=
  ((principalDivisors G).quotEquivOfEq _ (groundedClassMap_ker G b).symm).trans
    ((groundedClassMap G b).quotKerEquivOfSurjective
      ((LinearMap.range (G.reducedLaplacian {b} ℤ).mulVecLin).mkQ_surjective.comp
        (divisorRestriction_surjective b)))

theorem jacobianCriticalEquiv_class (G : Network V E) (b : V)
    (D : degreeZero (V := V)) :
    jacobianCriticalEquiv G b (jacobianClass G D) =
      integerMatrixClass (G.reducedLaplacian {b} ℤ) (divisorRestriction b D) := by
  unfold jacobianCriticalEquiv jacobianClass
  rw [LinearEquiv.trans_apply, integerQuotEquivOfEq_mkQ]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

theorem jacobian_finite (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) : Finite (Jacobian G) := by
  let := G.criticalGroup_finite b hr
  exact Finite.of_injective _ (jacobianCriticalEquiv G b).injective

theorem jacobian_card [DecidableEq E] (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) :
    Nat.card (Jacobian G) = (G.spanningTrees b).card := by
  rw [Nat.card_congr (jacobianCriticalEquiv G b).toEquiv]
  exact G.criticalGroup_card b hr

/-- The integral divisor consisting of a source and a sink. -/
def vertexDifference (a b : V) : degreeZero (V := V) :=
  ⟨pairSource ℤ a b, (mem_degreeZero_iff _).mpr (sum_pairSource ℤ a b)⟩

theorem divisor_sum_vertexDifference (D : degreeZero (V := V)) (b : V) :
    D = ∑ a : V, D.val a • vertexDifference a b := by
  classical
  apply Subtype.ext
  funext v
  have hd := (mem_degreeZero_iff D.val).mp D.property
  change D.val v = ((∑ a : V, D.val a • vertexDifference a b : degreeZero (V := V)) : V → ℤ) v
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, vertexDifference, zsmul_eq_mul]
  change D.val v = ∑ a : V, D.val a * ((if v = a then 1 else 0) - (if v = b then 1 else 0))
  simp only [mul_sub, Finset.sum_sub_distrib]
  by_cases hv : v = b
  · simp [hv, mul_ite, hd]
  · simp [hv, mul_ite]

theorem jacobianClass_sum_vertexDifference (G : Network V E)
    (D : degreeZero (V := V)) (b : V) :
    jacobianClass G D = ∑ a : V, D.val a • jacobianClass G (vertexDifference a b) := by
  calc
    _ = jacobianClass G (∑ a : V, D.val a • vertexDifference a b) :=
      congrArg (jacobianClass G) (divisor_sum_vertexDifference D b)
    _ = _ := by simp only [map_sum, map_smul]

/-- The degree-zero divisor associated with an integral edge chain. -/
noncomputable def incidenceDivisor (G : Network V E) :
    (E → ℤ) →ₗ[ℤ] degreeZero (V := V) :=
  (G.incidence ℤ).mulVecLin.codRestrict degreeZero (fun j => G.sum_incidence_mulVec_int j)

omit [DecidableEq V] in
theorem divisorRestriction_incidence (G : Network V E) (b : V) (j : E → ℤ) :
    divisorRestriction b (incidenceDivisor G j) = G.reducedIncidence {b} ℤ *ᵥ j := by
  funext i
  rfl

theorem incidenceDivisor_surjective (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) : Function.Surjective (incidenceDivisor G) := by
  intro D
  obtain ⟨j, hj⟩ := G.reducedIncidence_surjective b hr (divisorRestriction b D)
  refine ⟨j, ?_⟩
  apply divisorRestriction_injective b
  rw [divisorRestriction_incidence]
  exact hj

theorem jacobianCriticalEquiv_incidence (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) (j : E → ℤ) :
    jacobianCriticalEquiv G b (jacobianClass G (incidenceDivisor G j)) =
      G.edgeCriticalEquiv b hr ((G.intCycleLattice ⊔ G.intCutLattice).mkQ j) := by
  rw [jacobianCriticalEquiv_class, divisorRestriction_incidence, G.edgeCriticalEquiv_class]

theorem jacobianCriticalEquiv_changeGround (G : Network V E) (a b : V)
    (hc : G.connectivityGraph.Connected) (x : Jacobian G) :
    G.criticalGroupChangeGround a b hc (jacobianCriticalEquiv G a x) =
      jacobianCriticalEquiv G b x := by
  have ha : ∀ v, G.Reaches v a := fun v =>
    (G.connectivityGraph_reachable v a).mp (hc.preconnected v a)
  have hb : ∀ v, G.Reaches v b := fun v =>
    (G.connectivityGraph_reachable v b).mp (hc.preconnected v b)
  obtain ⟨D, rfl⟩ := (principalDivisors G).mkQ_surjective x
  obtain ⟨j, rfl⟩ := incidenceDivisor_surjective G a ha D
  change G.criticalGroupChangeGround a b hc
    (jacobianCriticalEquiv G a (jacobianClass G (incidenceDivisor G j))) =
      jacobianCriticalEquiv G b (jacobianClass G (incidenceDivisor G j))
  rw [jacobianCriticalEquiv_incidence G a ha, jacobianCriticalEquiv_incidence G b hb]
  unfold Network.criticalGroupChangeGround
  simp

end Theorie.Reseaux
