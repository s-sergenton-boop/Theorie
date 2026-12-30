import Fondations.IntegralLatticeMetric

namespace Theorie

open scoped BigOperators Matrix

section OrthogonalDecomposition

variable {E : Type*} [Fintype E]

/-- Two integral submodules are orthogonal when all pairings between their vectors vanish. -/
def LatticeOrthogonal (A B : Submodule ℤ (E → ℤ)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, dotProduct x y = 0

/-- An integral lattice is orthogonally decomposable when it splits into two nonzero orthogonal submodules. -/
def IsOrthogonallyDecomposable (L : Submodule ℤ (E → ℤ)) : Prop :=
  ∃ A B : Submodule ℤ (E → ℤ),
    A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊔ B = L ∧ LatticeOrthogonal A B

/-- An integral lattice is orthogonally indecomposable when it admits no nontrivial orthogonal splitting. -/
def IsOrthogonallyIndecomposable (L : Submodule ℤ (E → ℤ)) : Prop :=
  ¬ IsOrthogonallyDecomposable L

/-- Orthogonality of integral submodules is symmetric. -/
theorem latticeOrthogonal_symm {A B : Submodule ℤ (E → ℤ)}
    (h : LatticeOrthogonal A B) : LatticeOrthogonal B A := by
  intro x hx y hy
  rw [dotProduct_comm]
  exact h y hy x hx

/-- Orthogonal integral submodules have trivial intersection. -/
theorem latticeOrthogonal_disjoint {A B : Submodule ℤ (E → ℤ)}
    (h : LatticeOrthogonal A B) : Disjoint A B := by
  rw [disjoint_iff_inf_le]
  intro x hx
  have hz : quadraticNorm x = 0 := h x hx.1 x hx.2
  have he : x = 0 := by
    by_contra hn
    have hpR := integralEmbedding_inner_self_pos x hn
    rw [integralEmbedding_inner] at hpR
    have hp : 0 < quadraticNorm x := by exact_mod_cast hpR
    omega
  simp [he]

/-- Orthogonal decomposability is equivalent to a splitting into nonzero disjoint orthogonal submodules. -/
theorem F1_orthogonalDecomposition_iff (L : Submodule ℤ (E → ℤ)) :
    IsOrthogonallyDecomposable L ↔
      ∃ A B : Submodule ℤ (E → ℤ),
        A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊔ B = L ∧ Disjoint A B ∧
          LatticeOrthogonal A B := by
  constructor
  · rintro ⟨A, B, hA, hB, hL, ho⟩
    exact ⟨A, B, hA, hB, hL, latticeOrthogonal_disjoint ho, ho⟩
  · rintro ⟨A, B, hA, hB, hL, _, ho⟩
    exact ⟨A, B, hA, hB, hL, ho⟩

/-- The zero lattice admits no nontrivial orthogonal splitting. -/
theorem zeroLattice_indecomposable :
    IsOrthogonallyIndecomposable (⊥ : Submodule ℤ (E → ℤ)) := by
  rintro ⟨A, B, hA, _, hL, _⟩
  apply hA
  apply le_antisymm _ bot_le
  calc
    A ≤ A ⊔ B := le_sup_left
    _ = ⊥ := hL

/-- Orthogonal indecomposability is equivalent to triviality of every orthogonal splitting, including for the zero lattice. -/
theorem indecomposable_iff (L : Submodule ℤ (E → ℤ)) :
    IsOrthogonallyIndecomposable L ↔
      ∀ A B : Submodule ℤ (E → ℤ),
        A ⊔ B = L → LatticeOrthogonal A B → A = ⊥ ∨ B = ⊥ := by
  classical
  constructor
  · intro hi A B hs ho
    by_contra hn
    exact hi ⟨A, B, fun ha => hn (Or.inl ha), fun hb => hn (Or.inr hb), hs, ho⟩
  · intro hi
    rintro ⟨A, B, ha, hb, hs, ho⟩
    exact (hi A B hs ho).elim ha hb

end OrthogonalDecomposition
section ElementaryOrthogonality

variable {E : Type*} [Fintype E]

/-- Orthogonal integral vectors whose sum has unit coefficients have disjoint supports. -/
theorem unit_sum_orthogonal_disjoint_support (x y : E → ℤ)
    (h : UnitCoefficients (x + y)) (ho : dotProduct x y = 0) :
    Disjoint (integralSupport x) (integralSupport y) := by
  classical
  rw [Finset.disjoint_left]
  intro e hx hy
  have hn (f : E) : x f * y f ≤ 0 := by
    have hf := h f
    change x f + y f = -1 ∨ x f + y f = 0 ∨ x f + y f = 1 at hf
    by_contra hneg
    rcases mul_pos_iff.mp (lt_of_not_ge hneg) with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> omega
  have hs : (∑ f : E, -(x f * y f)) = 0 := by
    rw [Finset.sum_neg_distrib]
    change -(dotProduct x y) = 0
    rw [ho, neg_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => neg_nonneg.mpr (hn f))).mp hs e (Finset.mem_univ e)
  have hz : x e * y e = 0 := by omega
  rcases mul_eq_zero.mp hz with hz | hz
  · exact (mem_integralSupport x e).mp hx hz
  · exact (mem_integralSupport y e).mp hy hz

end ElementaryOrthogonality
section ElementaryIndecomposability

variable {E : Type*} [Fintype E]

/-- A nonzero lattice vector is orthogonally indecomposable when every orthogonal splitting into lattice vectors has a zero summand. -/
def IsOrthogonallyIndecomposableVector (L : Submodule ℤ (E → ℤ))
    (u : E → ℤ) : Prop :=
  u ∈ L ∧ u ≠ 0 ∧
    ∀ x y : E → ℤ, x ∈ L → y ∈ L → x + y = u →
      dotProduct x y = 0 → x = 0 ∨ y = 0

/-- A nonzero unit coefficient lattice vector of minimal support is orthogonally indecomposable. -/
theorem unit_minimalSupport_indecomposable (L : Submodule ℤ (E → ℤ))
    (u : E → ℤ) (hu : u ∈ L) (hn : u ≠ 0) (hc : UnitCoefficients u)
    (hm : ∀ x : E → ℤ, x ∈ L → x ≠ 0 →
      (∀ e, x e ≠ 0 → u e ≠ 0) → (∀ e, u e ≠ 0 → x e ≠ 0)) :
    IsOrthogonallyIndecomposableVector L u := by
  refine ⟨hu, hn, ?_⟩
  intro x y hx hy he ho
  have hc2 : UnitCoefficients (x + y) := he.symm ▸ hc
  have hd := Finset.disjoint_left.mp (unit_sum_orthogonal_disjoint_support x y hc2 ho)
  have hz (e : E) : x e * y e = 0 := by
    by_cases hxe : x e = 0
    · simp [hxe]
    · have hye : y e = 0 := by
        by_contra hye
        exact hd ((mem_integralSupport x e).mpr hxe) ((mem_integralSupport y e).mpr hye)
      simp [hye]
  by_cases hxn : x = 0
  · exact Or.inl hxn
  right
  have hsub : ∀ e, x e ≠ 0 → u e ≠ 0 := by
    intro e hxe
    have hye := (mul_eq_zero.mp (hz e)).resolve_left hxe
    have hh := congrFun he e
    change x e + y e = u e at hh
    simpa [hye, ← hh] using hxe
  have hfull := hm x hx hxn hsub
  funext e
  change y e = 0
  by_contra hye
  have hxe := (mul_eq_zero.mp (hz e)).resolve_right hye
  have hh := congrFun he e
  change x e + y e = u e at hh
  have hue : u e ≠ 0 := by simpa [hxe, ← hh] using hye
  exact hfull e hue hxe

end ElementaryIndecomposability
section FactorMembership

variable {E : Type*} [Fintype E]

/-- An orthogonally indecomposable vector belongs to one factor of every orthogonal splitting of its lattice. -/
theorem indecomposableVector_mem_factor
    (L A B : Submodule ℤ (E → ℤ))
    (hL : A ⊔ B = L) (ho : LatticeOrthogonal A B)
    (u : E → ℤ) (hu : IsOrthogonallyIndecomposableVector L u) :
    u ∈ A ∨ u ∈ B := by
  have hm : u ∈ A ⊔ B := hL.symm ▸ hu.1
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hm
  have hxL : x ∈ L := hL ▸ ((le_sup_left : A ≤ A ⊔ B) hx)
  have hyL : y ∈ L := hL ▸ ((le_sup_right : B ≤ A ⊔ B) hy)
  rcases hu.2.2 x y hxL hyL he (ho x hx y hy) with hz | hz
  · right
    rw [hz, zero_add] at he
    exact he ▸ hy
  · left
    rw [hz, add_zero] at he
    exact he ▸ hx

/-- Two vectors with nonzero pairing must belong to the same factor of an orthogonal splitting when each belongs to one factor. -/
theorem nonorthogonal_vectors_same_factor
    (A B : Submodule ℤ (E → ℤ)) (ho : LatticeOrthogonal A B)
    (x y : E → ℤ) (hx : x ∈ A ∨ x ∈ B) (hy : y ∈ A ∨ y ∈ B)
    (hn : dotProduct x y ≠ 0) :
    (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · exact False.elim (hn (ho x hx y hy))
  · exact False.elim (hn (latticeOrthogonal_symm ho x hx y hy))
  · exact Or.inr ⟨hx, hy⟩

end FactorMembership
section SupportedFactors

variable {E : Type*} [Fintype E]

/-- The supported factor consists of lattice vectors vanishing outside the prescribed coordinate set. -/
def supportedFactor (L : Submodule ℤ (E → ℤ)) (S : Set E) :
    Submodule ℤ (E → ℤ) :=
  L ⊓ Submodule.pi Sᶜ (fun _ => (⊥ : Submodule ℤ ℤ))

omit [Fintype E] in
/-- Membership in a supported factor is equivalent to lattice membership and vanishing outside its coordinate set. -/
theorem mem_supportedFactor
    (L : Submodule ℤ (E → ℤ)) (S : Set E) (x : E → ℤ) :
    x ∈ supportedFactor L S ↔ x ∈ L ∧ ∀ e ∉ S, x e = 0 := by
  simp [supportedFactor, Submodule.mem_pi]

omit [Fintype E] in
/-- Every supported factor is a submodule of the original lattice. -/
theorem supportedFactor_le
    (L : Submodule ℤ (E → ℤ)) (S : Set E) :
    supportedFactor L S ≤ L := fun _ hx => hx.1

/-- Factors supported on disjoint coordinate sets are orthogonal. -/
theorem supportedFactors_orthogonal (L : Submodule ℤ (E → ℤ))
    (S T : Set E) (hST : Disjoint S T) :
    LatticeOrthogonal (supportedFactor L S) (supportedFactor L T) := by
  classical
  intro x hx y hy
  change (∑ e, x e * y e) = 0
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e ∈ S
  · have hn : e ∉ T := fun ht => Set.disjoint_left.mp hST he ht
    rw [hy.2 e hn, mul_zero]
  · rw [hx.2 e he, zero_mul]

/-- Factors supported on complementary coordinate sets are orthogonal. -/
theorem supportedFactors_compl_orthogonal
    (L : Submodule ℤ (E → ℤ)) (S : Set E) :
    LatticeOrthogonal (supportedFactor L S) (supportedFactor L Sᶜ) := by
  apply supportedFactors_orthogonal
  exact disjoint_compl_right

end SupportedFactors
section ConformalFactors
variable {E : Type*}

/-- A list of conformal vectors assigned to two submodules can be split into two conformal sums belonging to the respective submodules. -/
theorem conformal_list_sum_split (A B : Submodule ℤ (E → ℤ))
    (z : E → ℤ) (ys : List (E → ℤ))
    (hs : ∀ u ∈ ys, (u ∈ A ∨ u ∈ B) ∧ Conformal u z) :
    ∃ a b : E → ℤ, a ∈ A ∧ b ∈ B ∧ a + b = ys.sum ∧
      Conformal a z ∧ Conformal b z := by
  have conformal_add {x y : E → ℤ} (hx : Conformal x z) (hy : Conformal y z) :
      Conformal (x + y) z := by
    intro e
    have hxe := hx e
    have hye := hy e
    simp only [Pi.add_apply]
    omega
  induction ys with
  | nil =>
    exact ⟨0, 0, A.zero_mem, B.zero_mem, by simp, (by intro e; simp), (by intro e; simp)⟩
  | cons u us ih =>
    obtain ⟨a, b, ha, hb, hab, hca, hcb⟩ := ih (fun v hv => hs v (List.mem_cons_of_mem u hv))
    obtain ⟨hu, hcu⟩ := hs u (by simp)
    rcases hu with hu | hu
    · refine ⟨u + a, b, A.add_mem hu ha, hb, ?_, conformal_add hcu hca, hcb⟩
      rw [add_assoc, hab, List.sum_cons]
    · refine ⟨a, u + b, ha, B.add_mem hu hb, ?_, hca, conformal_add hcu hcb⟩
      rw [List.sum_cons, ← hab]
      abel

end ConformalFactors


section CoordinateProjection

variable {E : Type*}

/-- Coordinate restriction retains the coordinates in the prescribed set and sets all others to zero. -/
noncomputable def restrictVector (S : Set E) (x : E → ℤ) : E → ℤ :=
  S.indicator x

/-- Restrictions to complementary coordinate sets sum to the original vector. -/
theorem restrictVector_add_compl (S : Set E) (x : E → ℤ) :
    restrictVector S x + restrictVector Sᶜ x = x := by
  classical
  funext e
  by_cases he : e ∈ S <;> simp [restrictVector, Set.indicator, he]


variable [Fintype E]

/-- Coordinate restriction is self-adjoint with respect to the integral coordinate pairing. -/
theorem restrictVector_dot_swap (S : Set E) (x y : E → ℤ) :
    dotProduct (restrictVector S x) y = dotProduct x (restrictVector S y) := by
  classical
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ S <;> simp [restrictVector, Set.indicator, he]


end CoordinateProjection

section StableProjectionDecomposition
variable {E : Type*} [Fintype E]

omit [Fintype E] in
/-- Stability under coordinate restriction is equivalent to decomposition into factors with complementary supports. -/
theorem supportedFactors_sup_iff_stable (L : Submodule ℤ (E → ℤ))
    (S : Set E) : supportedFactor L S ⊔ supportedFactor L Sᶜ = L ↔
      ∀ x ∈ L, restrictVector S x ∈ L := by
  classical
  constructor
  · intro h x hx
    have hm : x ∈ supportedFactor L S ⊔ supportedFactor L Sᶜ := h.symm ▸ hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
    have haS := (mem_supportedFactor L S a).mp ha
    have hbS := (mem_supportedFactor L Sᶜ b).mp hb
    have he : restrictVector S x = a := by
      funext e
      have heq := congrFun hab e
      change a e + b e = x e at heq
      by_cases he : e ∈ S
      · have hb0 := hbS.2 e (by simpa using he)
        simp [restrictVector, Set.indicator, he]
        omega
      · simp [restrictVector, Set.indicator, he, haS.2 e he]
    rw [he]
    exact haS.1
  · intro hs
    apply le_antisymm (sup_le (supportedFactor_le L S) (supportedFactor_le L Sᶜ))
    intro x hx
    have he := restrictVector_add_compl S x
    have hc : restrictVector Sᶜ x = x - restrictVector S x := by
      funext e
      by_cases h : e ∈ S <;> simp [restrictVector, Set.indicator, h]
    apply Submodule.mem_sup.mpr
    refine ⟨restrictVector S x, ?_, restrictVector Sᶜ x, ?_, he⟩
    · apply (mem_supportedFactor L S _).mpr
      exact ⟨hs x hx, fun e hn => by simp [restrictVector, Set.indicator, hn]⟩
    · apply (mem_supportedFactor L Sᶜ _).mpr
      refine ⟨?_, fun e hn => by simp [restrictVector, Set.indicator, hn]⟩
      rw [hc]
      exact L.sub_mem hx (hs x hx)

end StableProjectionDecomposition

end Theorie
