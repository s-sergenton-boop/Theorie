import Fondations.IntegralLatticeVoronoiTransport
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Covering.Quotient

/-! # Metric quotients by discrete additive subgroups -/

noncomputable section

namespace Theorie

section LocalMetric

variable {X : Type*} [NormedAddCommGroup X]

theorem quotient_norm_eq_of_separation (S : AddSubgroup X)
    (r : ℝ) (hS : ∀ z ∈ S, z ≠ 0 → 2 * r ≤ ‖z‖)
    (x : X) (hx : ‖x‖ ≤ r) :
    ‖(QuotientAddGroup.mk x : X ⧸ S)‖ = ‖x‖ := by
  apply le_antisymm QuotientAddGroup.norm_mk_le_norm
  rw [QuotientAddGroup.norm_mk]
  apply (Metric.le_infDist ⟨0, S.zero_mem⟩).2
  intro z hz
  by_cases h : z = 0
  · subst z
    rw [dist_zero_right]
  · have hs := hS z hz h
    have ht : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
      calc
        ‖z‖ = ‖z - x + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
    rw [dist_comm, dist_eq_norm]
    linarith

end LocalMetric

section DiscreteSeparation

variable {X : Type*} [NormedAddCommGroup X]

theorem discreteSubgroup_exists_separation (S : AddSubgroup X)
    [DiscreteTopology S] :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ S, z ≠ 0 → 2 * r ≤ ‖z‖ := by
  have ho : IsOpen ({0} : Set S) := isOpen_discrete _
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho 0 (by simp)
  refine ⟨ε / 2, by positivity, ?_⟩
  intro z hz hn
  have hbound : ε ≤ ‖z‖ := by
    by_contra! h
    have hm : (⟨z, hz⟩ : S) ∈ Metric.ball (0 : S) ε := by
      change dist z 0 < ε
      simpa only [dist_zero_right] using h
    have he : (⟨z, hz⟩ : S) = 0 := by
      simpa only [Set.mem_singleton_iff] using hb hm
    exact hn (congrArg Subtype.val he)
  linarith

end DiscreteSeparation

section LocalProjection

variable {X : Type*} [NormedAddCommGroup X]

theorem quotient_projection_local_dist (S : AddSubgroup X)
    [DiscreteTopology S] [IsClosed (S : Set X)] :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : X,
      dist x y ≤ r →
      dist (QuotientAddGroup.mk' S x) (QuotientAddGroup.mk' S y) = dist x y := by
  obtain ⟨r, hr, hs⟩ := discreteSubgroup_exists_separation S
  refine ⟨r, hr, ?_⟩
  intro x y hxy
  rw [dist_eq_norm (QuotientAddGroup.mk' S x) (QuotientAddGroup.mk' S y), ← map_sub]
  rw [dist_eq_norm] at hxy ⊢
  exact quotient_norm_eq_of_separation S r hs (x - y) hxy

end LocalProjection

section QuotientCovering

variable {X : Type*} [NormedAddCommGroup X]

theorem quotient_projection_covering (S : AddSubgroup X)
    [DiscreteTopology S] :
    IsCoveringMap (QuotientAddGroup.mk' S) := by
  exact (S.isAddQuotientCoveringMap_of_comm
    (@DiscreteTopology.isDiscrete X _ (S : Set X) inferInstance)).isCoveringMap

end QuotientCovering

section QuotientLifting

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyPathConnectedSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [LocallyPathConnectedSpace Y]
  (S : AddSubgroup X) (T : AddSubgroup Y)
  [DiscreteTopology S] [DiscreteTopology T]
  [IsClosed (S : Set X)] [IsClosed (T : Set Y)]

omit [NormedSpace ℝ Y] [LocallyPathConnectedSpace Y] [DiscreteTopology ↥S] in
theorem quotient_existsUnique_lift
    (f : (X ⧸ S) ≃ᵢ (Y ⧸ T)) (hf : f 0 = 0) :
    ∃! g : C(X, Y),
      g 0 = 0 ∧ (QuotientAddGroup.mk' T) ∘ g = f ∘ (QuotientAddGroup.mk' S) := by
  let u : C(X, (Y ⧸ T)) :=
    ⟨f ∘ (QuotientAddGroup.mk' S), f.isometry.continuous.comp
      QuotientAddGroup.continuous_mk⟩
  have hu : (QuotientAddGroup.mk' T) 0 = u 0 := by
    change (QuotientAddGroup.mk' T) 0 = f ((QuotientAddGroup.mk' S) 0)
    rw [map_zero, map_zero, hf]
  exact (quotient_projection_covering T).existsUnique_continuousMap_lifts u 0 0 hu

theorem quotient_exists_lift_inverse
    (f : (X ⧸ S) ≃ᵢ (Y ⧸ T)) (hf : f 0 = 0) :
    ∃ g : C(X, Y),
      g 0 = 0 ∧ (QuotientAddGroup.mk' T) ∘ g = f ∘ (QuotientAddGroup.mk' S) ∧
      Function.Bijective g := by
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := quotient_existsUnique_lift S T f hf
  have hf0 : f.symm 0 = 0 := by
    rw [← hf, f.symm_apply_apply]
  obtain ⟨k, ⟨hk0, hk⟩, _⟩ := quotient_existsUnique_lift T S f.symm hf0
  have hleft : k.comp g = ContinuousMap.id (X) := by
    obtain ⟨u, _, hu⟩ := quotient_existsUnique_lift S S (IsometryEquiv.refl ((X ⧸ S))) rfl
    apply (hu _ ?_).trans (hu _ ?_).symm
    · constructor
      · change k (g 0) = 0
        rw [hg0, hk0]
      · funext x
        change (QuotientAddGroup.mk' S) (k (g x)) = (QuotientAddGroup.mk' S) x
        rw [show (QuotientAddGroup.mk' S) (k (g x)) = f.symm ((QuotientAddGroup.mk' T) (g x)) from
          congrFun hk (g x)]
        rw [show (QuotientAddGroup.mk' T) (g x) = f ((QuotientAddGroup.mk' S) x) from
          congrFun hg x, f.symm_apply_apply]
    · exact ⟨rfl, rfl⟩
  have hright : g.comp k = ContinuousMap.id (Y) := by
    obtain ⟨u, _, hu⟩ := quotient_existsUnique_lift T T (IsometryEquiv.refl ((Y ⧸ T))) rfl
    apply (hu _ ?_).trans (hu _ ?_).symm
    · constructor
      · change g (k 0) = 0
        rw [hk0, hg0]
      · funext x
        change (QuotientAddGroup.mk' T) (g (k x)) = (QuotientAddGroup.mk' T) x
        rw [show (QuotientAddGroup.mk' T) (g (k x)) = f ((QuotientAddGroup.mk' S) (k x)) from
          congrFun hg (k x)]
        rw [show (QuotientAddGroup.mk' S) (k x) = f.symm ((QuotientAddGroup.mk' T) x) from
          congrFun hk x, f.apply_symm_apply]
    · exact ⟨rfl, rfl⟩
  have hl : Function.LeftInverse k g := fun x => DFunLike.congr_fun hleft x
  have hr : Function.RightInverse k g := fun x => DFunLike.congr_fun hright x
  exact ⟨g, hg0, hg, hl.injective, hr.surjective⟩

end QuotientLifting

section QuotientLiftMetric

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedAddCommGroup Y]
  (S : AddSubgroup X) (T : AddSubgroup Y)
  [DiscreteTopology S] [DiscreteTopology T]
  [IsClosed (S : Set X)] [IsClosed (T : Set Y)]

theorem quotient_lift_local_dist
    (f : (X ⧸ S) ≃ᵢ (Y ⧸ T))
    (g : C(X, Y))
    (hg : (QuotientAddGroup.mk' T) ∘ g = f ∘ (QuotientAddGroup.mk' S))
    (x : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : X,
      dist y x < r → dist (g y) (g x) = dist y x := by
  obtain ⟨a, ha, hA⟩ := quotient_projection_local_dist S
  obtain ⟨b, hb, hB⟩ := quotient_projection_local_dist T
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt b hb
  refine ⟨min a δ, lt_min ha hδ, ?_⟩
  intro y hy
  have hyA : dist y x ≤ a := le_of_lt (lt_of_lt_of_le hy (min_le_left _ _))
  have hyB : dist (g y) (g x) ≤ b :=
    le_of_lt (hcont (lt_of_lt_of_le hy (min_le_right _ _)))
  calc
    dist (g y) (g x) =
      dist ((QuotientAddGroup.mk' T) (g y)) ((QuotientAddGroup.mk' T) (g x)) := (hB _ _ hyB).symm
    _ = dist (f ((QuotientAddGroup.mk' S) y)) (f ((QuotientAddGroup.mk' S) x)) := by
      rw [show (QuotientAddGroup.mk' T) (g y) = f ((QuotientAddGroup.mk' S) y) from congrFun hg y,
          show (QuotientAddGroup.mk' T) (g x) = f ((QuotientAddGroup.mk' S) x) from congrFun hg x]
    _ = dist ((QuotientAddGroup.mk' S) y) ((QuotientAddGroup.mk' S) x) := f.isometry.dist_eq _ _
    _ = dist y x := hA _ _ hyA

theorem quotient_lift_compact_dist
    (f : (X ⧸ S) ≃ᵢ (Y ⧸ T))
    (g : C(X, Y))
    (hg : (QuotientAddGroup.mk' T) ∘ g = f ∘ (QuotientAddGroup.mk' S))
    (K : Set (X)) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y ∈ K,
      dist x y < r → dist (g x) (g y) = dist x y := by
  obtain ⟨a, ha, hA⟩ := quotient_projection_local_dist S
  obtain ⟨b, hb, hB⟩ := quotient_projection_local_dist T
  have hu := hK.uniformContinuousOn_of_continuous g.continuous.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu b hb
  refine ⟨min a δ, lt_min ha hδ, ?_⟩
  intro x hx y hy hxy
  have h1 : dist x y ≤ a := le_of_lt (lt_of_lt_of_le hxy (min_le_left _ _))
  have h2 : dist (g x) (g y) ≤ b :=
    le_of_lt (hd x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _)))
  calc
    dist (g x) (g y) =
      dist ((QuotientAddGroup.mk' T) (g x)) ((QuotientAddGroup.mk' T) (g y)) := (hB _ _ h2).symm
    _ = dist (f ((QuotientAddGroup.mk' S) x)) (f ((QuotientAddGroup.mk' S) y)) := by
      rw [show (QuotientAddGroup.mk' T) (g x) = f ((QuotientAddGroup.mk' S) x) from congrFun hg x,
          show (QuotientAddGroup.mk' T) (g y) = f ((QuotientAddGroup.mk' S) y) from congrFun hg y]
    _ = dist ((QuotientAddGroup.mk' S) x) ((QuotientAddGroup.mk' S) y) := f.isometry.dist_eq _ _
    _ = dist x y := hA _ _ h1

variable [NormedSpace ℝ X]

theorem quotient_lift_dist_le
    (f : (X ⧸ S) ≃ᵢ (Y ⧸ T))
    (g : C(X, Y))
    (hg : (QuotientAddGroup.mk' T) ∘ g = f ∘ (QuotientAddGroup.mk' S))
    (x y : X) : dist (g x) (g y) ≤ dist x y := by
  let p : ℝ → X := AffineMap.lineMap x y
  have hp : Continuous p := AffineMap.lineMap_continuous
  let K := Set.image p (Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.image hp
  obtain ⟨r, hr, hloc⟩ := quotient_lift_compact_dist S T f g hg K hK
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / r)
  have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt (div_nonneg dist_nonneg hr.le) hn
  have hsmall : dist x y / (n : ℝ) < r := by
    apply (div_lt_iff₀ hnpos).2
    have hh := (div_lt_iff₀ hr).1 hn
    linarith [mul_comm (n : ℝ) r]
  let q : ℕ → X := fun i => p ((i : ℝ) / (n : ℝ))
  have hq0 : q 0 = x := by simp [q, p]
  have hqn : q n = y := by simp [q, p, ne_of_gt hnpos]
  have hmem (i : ℕ) (hi : i ≤ n) : q i ∈ K := by
    refine ⟨(i : ℝ) / (n : ℝ), ⟨by positivity, ?_⟩, rfl⟩
    exact (div_le_iff₀ hnpos).2 (by simpa using (show (i : ℝ) ≤ (n : ℝ) by exact_mod_cast hi))
  have hstep (i : ℕ) : dist (q i) (q (i + 1)) = dist x y / (n : ℝ) := by
    change dist (AffineMap.lineMap x y ((i : ℝ) / (n : ℝ)))
      (AffineMap.lineMap x y (((i + 1 : ℕ) : ℝ) / (n : ℝ))) = _
    rw [dist_lineMap_lineMap, Real.dist_eq, Nat.cast_add, Nat.cast_one, ← sub_div]
    have he : (i : ℝ) - ((i : ℝ) + 1) = -1 := by ring
    rw [he, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
    ring
  calc
    dist (g x) (g y) = dist (g (q 0)) (g (q n)) := by rw [hq0, hqn]
    _ ≤ ∑ i ∈ Finset.range n, dist (g (q i)) (g (q (i + 1))) :=
      dist_le_range_sum_dist (fun i => g (q i)) n
    _ = ∑ _i ∈ Finset.range n, dist x y / (n : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := Finset.mem_range.mp hi
      rw [hloc _ (hmem i hin.le) _ (hmem (i + 1) hin) (by rw [hstep]; exact hsmall), hstep]
    _ = dist x y := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

end QuotientLiftMetric

section QuotientIsometricLifting

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyPathConnectedSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [LocallyPathConnectedSpace Y]
  (S : AddSubgroup X) (T : AddSubgroup Y)
  [DiscreteTopology S] [DiscreteTopology T]
  [IsClosed (S : Set X)] [IsClosed (T : Set Y)]

theorem quotient_exists_isometric_lift
    (f : (X ⧸ S) ≃ᵢ (Y ⧸ T)) (hf : f 0 = 0) :
    ∃ g : C(X, Y),
      g 0 = 0 ∧ (QuotientAddGroup.mk' T) ∘ g = f ∘ (QuotientAddGroup.mk' S) ∧
      Function.Bijective g ∧ Isometry g := by
  obtain ⟨g, hg0, hg, hbij⟩ := quotient_exists_lift_inverse S T f hf
  have hf0 : f.symm 0 = 0 := by rw [← hf, f.symm_apply_apply]
  obtain ⟨k, ⟨hk0, hk⟩, _⟩ := quotient_existsUnique_lift T S f.symm hf0
  have hleft : k.comp g = ContinuousMap.id (X) := by
    obtain ⟨u, _, hu⟩ := quotient_existsUnique_lift S S (IsometryEquiv.refl ((X ⧸ S))) rfl
    apply (hu _ ?_).trans (hu _ ?_).symm
    · constructor
      · change k (g 0) = 0
        rw [hg0, hk0]
      · funext x
        change (QuotientAddGroup.mk' S) (k (g x)) = (QuotientAddGroup.mk' S) x
        rw [show (QuotientAddGroup.mk' S) (k (g x)) = f.symm ((QuotientAddGroup.mk' T) (g x)) from
          congrFun hk (g x)]
        rw [show (QuotientAddGroup.mk' T) (g x) = f ((QuotientAddGroup.mk' S) x) from
          congrFun hg x, f.symm_apply_apply]
    · exact ⟨rfl, rfl⟩
  have hl : Function.LeftInverse k g := fun x => DFunLike.congr_fun hleft x
  refine ⟨g, hg0, hg, hbij, ?_⟩
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm (quotient_lift_dist_le S T f g hg x y)
  have hh := quotient_lift_dist_le T S f.symm k hk (g x) (g y)
  rwa [hl x, hl y] at hh

theorem quotient_exists_linear_isometric_lift
    (f : (X ⧸ S) ≃ᵢ (Y ⧸ T)) (hf : f 0 = 0) :
    ∃ e : X ≃ₗᵢ[ℝ] Y,
      (QuotientAddGroup.mk' T) ∘ e = f ∘ (QuotientAddGroup.mk' S) ∧
      ∀ x : X, e x ∈ T ↔ x ∈ S := by
  obtain ⟨g, hg0, hg, hbij, hiso⟩ := quotient_exists_isometric_lift S T f hf
  let i : X ≃ᵢ Y :=
    { Equiv.ofBijective g hbij with isometry_toFun := hiso }
  have hi0 : i 0 = 0 := hg0
  let e := i.toRealLinearIsometryEquivOfMapZero hi0
  have he : (QuotientAddGroup.mk' T) ∘ e = f ∘ (QuotientAddGroup.mk' S) := hg
  refine ⟨e, he, ?_⟩
  intro x
  have hzeroG : (QuotientAddGroup.mk' S) x = 0 ↔ x ∈ S :=
    QuotientAddGroup.eq_zero_iff x
  have hzeroH : (QuotientAddGroup.mk' T) (e x) = 0 ↔ e x ∈ T :=
    QuotientAddGroup.eq_zero_iff (e x)
  rw [← hzeroH, ← hzeroG]
  change (QuotientAddGroup.mk' T) (e x) = 0 ↔ (QuotientAddGroup.mk' S) x = 0
  rw [show (QuotientAddGroup.mk' T) (e x) = f ((QuotientAddGroup.mk' S) x) from congrFun he x, ← hf]
  exact f.injective.eq_iff

end QuotientIsometricLifting

section QuotientDistance

variable {X : Type*} [NormedAddCommGroup X]

theorem quotient_projection_dist (S : AddSubgroup X)
    [IsClosed (S : Set X)] (x y : X) :
    dist (QuotientAddGroup.mk' S x) (QuotientAddGroup.mk' S y) =
      Metric.infDist (x - y) (S : Set X) := by
  rw [dist_eq_norm (QuotientAddGroup.mk' S x) (QuotientAddGroup.mk' S y), ← map_sub]
  exact QuotientAddGroup.norm_mk (x - y)

end QuotientDistance

section QuotientIsometryTransport

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (S : AddSubgroup X) (T : AddSubgroup Y)
  [IsClosed (S : Set X)] [IsClosed (T : Set Y)]

theorem quotient_exists_quotient_isometry
    (e : X ≃ₗᵢ[ℝ] Y)
    (he : ∀ x : X, e x ∈ T ↔ x ∈ S) :
    ∃ f : (X ⧸ S) ≃ᵢ (Y ⧸ T),
      f 0 = 0 ∧ (QuotientAddGroup.mk' T) ∘ e = f ∘ (QuotientAddGroup.mk' S) := by
  have hm : (S).map e.toLinearEquiv.toAddEquiv.toAddMonoidHom = T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (he x).2 hx
    · intro hy
      refine ⟨e.symm y, (he (e.symm y)).1 ?_, e.apply_symm_apply y⟩
      simpa only [e.apply_symm_apply] using hy
  let q : (X ⧸ S) ≃+ (Y ⧸ T) :=
    QuotientAddGroup.congr (S) (T) e.toLinearEquiv.toAddEquiv hm
  have hq (x : X) :
      q ((QuotientAddGroup.mk' S) x) = (QuotientAddGroup.mk' T) (e x) := rfl
  have himage : Set.image e (S : Set (X)) =
      (T : Set (Y)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (he x).2 hx
    · intro hy
      refine ⟨e.symm y, (he (e.symm y)).1 ?_, e.apply_symm_apply y⟩
      change y ∈ T at hy
      simpa only [e.apply_symm_apply] using hy
  have hi : Isometry q := by
    apply Isometry.of_dist_eq
    intro a b
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    change dist (q (QuotientAddGroup.mk' S x)) (q (QuotientAddGroup.mk' S y)) =
      dist (QuotientAddGroup.mk' S x) (QuotientAddGroup.mk' S y)
    rw [hq, hq, quotient_projection_dist, quotient_projection_dist, ← map_sub, ← himage]
    exact Metric.infDist_image e.isometry
  let f : (X ⧸ S) ≃ᵢ (Y ⧸ T) :=
    { q.toEquiv with isometry_toFun := hi }
  refine ⟨f, q.map_zero, ?_⟩
  funext x
  exact (hq x).symm

end QuotientIsometryTransport

section IntegralIsometricExtension

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (L : Submodule ℤ H) (M : Submodule ℤ K)
  [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

theorem integralLattice_exists_isometric_extension
    (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H)) :
    ∃ e : H ≃ₗᵢ[ℝ] K,
      (∀ x : L, e (x : H) = (f x : K)) ∧
      (∀ x : H, e x ∈ M ↔ x ∈ L) := by
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let e := realLatticeExtensionOfBasis L M b f
  let i : H ≃ₗᵢ[ℝ] K :=
    { e with norm_map' := realLatticeExtensionOfBasis_norm L M b f hf }
  refine ⟨i, ?_, ?_⟩
  · intro x
    exact realLatticeExtensionOfBasis_apply_lattice L M b f x
  · intro x
    exact realLatticeExtensionOfBasis_mem_iff L M b f x

end IntegralIsometricExtension

section IntegralQuotientCompactness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H]

/-- The additive quotient by a full discrete integral lattice is compact. -/
theorem integralLattice_quotient_compact (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    CompactSpace (H ⧸ L.toAddSubgroup) := by
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  have hc : Continuous p := QuotientAddGroup.continuous_mk
  have hp : ∀ z w : H, w ∈ L → p (z + w) = p z := by
    intro z w hw
    have hz : p w = 0 := (QuotientAddGroup.eq_zero_iff w).2 hw
    rw [map_add, hz, add_zero]
  have h := IsZLattice.isCompact_range_of_periodic L p hc hp
  have hs : Function.Surjective p := QuotientAddGroup.mk_surjective
  rw [Set.range_eq_univ.mpr hs] at h
  exact isCompact_univ_iff.mp h

end IntegralQuotientCompactness


section IntegralExtensionUniqueness

variable {H K : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Real linear maps are determined by their values on a full integral lattice. -/
theorem integralLattice_linearMap_ext (L : Submodule ℤ H)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (A B : H →ₗ[ℝ] K) (h : ∀ x : L, A x.val = B x.val) : A = B := by
  have hspan : Submodule.span ℝ (L : Set H) = ⊤ := IsZLattice.span_top
  apply LinearMap.ext_on hspan
  intro x hx
  exact h ⟨x, hx⟩

end IntegralExtensionUniqueness

section IntegralExtensionMetric

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (L : Submodule ℤ H) (M : Submodule ℤ K)
  [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

theorem integralLattice_extension_preserves_inner
    (f : L ≃ₗ[ℤ] M)
    (hf : ∀ x y : L, inner ℝ (f x : K) (f y : K) = inner ℝ (x : H) (y : H))
    (e : H ≃ₗ[ℝ] K) (he : ∀ x : L, e x.val = (f x).val)
    (x y : H) : inner ℝ (e x) (e y) = inner ℝ x y := by
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let T := realLatticeExtensionOfBasis L M b f
  have h : e.toLinearMap = T.toLinearMap := by
    apply integralLattice_linearMap_ext L
    intro z
    exact (he z).trans (realLatticeExtensionOfBasis_apply_lattice L M b f z).symm
  change inner ℝ (e.toLinearMap x) (e.toLinearMap y) = inner ℝ x y
  rw [h]
  exact realLatticeExtensionOfBasis_inner L M b f hf x y

end IntegralExtensionMetric

end Theorie
