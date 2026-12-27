import Mathlib.Analysis.Normed.Group.AddCircle
import Fondations.IntegralLatticeQuotient

/-! # Metric coordinates and lattice quotients in rank one -/

noncomputable section

open scoped BigOperators

namespace Theorie

section RankOneMetric

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {a : ℝ}

def rankOneCoordinate (a : ℝ) (g x : X) : ℝ :=
  inner ℝ g x / Real.sqrt a

theorem rankOneCoordinate_smul (g : X)
    (ha : 0 < a) (hg : inner ℝ g g = a) (t : ℝ) :
    rankOneCoordinate a g (t • g) = t * Real.sqrt a := by
  unfold rankOneCoordinate
  rw [inner_smul_right g g t, hg]
  have hs : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hp : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  apply (div_eq_iff hp.ne.symm).2
  nlinarith [congrArg (fun z : ℝ => t * z) hs]

theorem rankOneGenerator_norm (g : X)
    (ha : 0 < a) (hg : inner ℝ g g = a) : ‖g‖ = Real.sqrt a := by
  have hn : ‖g‖ ^ 2 = a := by
    rw [← real_inner_self_eq_norm_sq]
    exact hg
  have hs : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  nlinarith [norm_nonneg g, Real.sqrt_nonneg a]

theorem rankOneCoordinate_dist (g : X)
    (ha : 0 < a) (hg : inner ℝ g g = a)
    (hgen : ∀ x : X, ∃ t : ℝ, x = t • g) (x y : X) :
    dist (rankOneCoordinate a g x) (rankOneCoordinate a g y) = dist x y := by
  obtain ⟨s, rfl⟩ := hgen x
  obtain ⟨t, rfl⟩ := hgen y
  rw [rankOneCoordinate_smul g ha hg, rankOneCoordinate_smul g ha hg,
    dist_eq_norm, dist_eq_norm, ← sub_mul, ← sub_smul, norm_smul,
    rankOneGenerator_norm g ha hg, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg a), Real.norm_eq_abs]

theorem rankOneCoordinate_surjective (g : X)
    (ha : 0 < a) (hg : inner ℝ g g = a) : Function.Surjective (rankOneCoordinate a g) := by
  intro r
  refine ⟨(r / Real.sqrt a) • g, ?_⟩
  rw [rankOneCoordinate_smul g ha hg]
  exact div_mul_cancel₀ r (ne_of_gt (Real.sqrt_pos.2 ha))

end RankOneMetric

section RankOneCoordinateEquivalence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {a : ℝ}

def rankOneCoordinateIsometry (g : X)
    (ha : 0 < a) (hg : inner ℝ g g = a)
    (hgen : ∀ x : X, ∃ t : ℝ, x = t • g) : X ≃ᵢ ℝ :=
  { Equiv.ofBijective (rankOneCoordinate a g)
      ⟨(Isometry.of_dist_eq (rankOneCoordinate_dist g ha hg hgen)).injective,
        rankOneCoordinate_surjective g ha hg⟩ with
    isometry_toFun := Isometry.of_dist_eq (rankOneCoordinate_dist g ha hg hgen) }

theorem rankOneCoordinate_add (g x y : X) :
    rankOneCoordinate a g (x + y) =
      rankOneCoordinate a g x + rankOneCoordinate a g y := by
  unfold rankOneCoordinate
  rw [inner_add_right, add_div]

def rankOneCoordinateAddEquiv (g : X)
    (ha : 0 < a) (hg : inner ℝ g g = a)
    (hgen : ∀ x : X, ∃ t : ℝ, x = t • g) : X ≃+ ℝ :=
  { (rankOneCoordinateIsometry g ha hg hgen).toEquiv with
    map_add' := rankOneCoordinate_add g }

theorem rankOneCoordinate_lattice_iff (g : X)
    (ha : 0 < a) (hg : inner ℝ g g = a)
    (hgen : ∀ x : X, ∃ t : ℝ, x = t • g)
    (L : AddSubgroup X)
    (hL : ∀ x : X, x ∈ L ↔ ∃ n : ℤ, x = n • g)
    (x : X) :
    rankOneCoordinate a g x ∈ AddSubgroup.zmultiples (Real.sqrt a) ↔ x ∈ L := by
  constructor
  · intro hx
    change ∃ n : ℤ, n • Real.sqrt a = rankOneCoordinate a g x at hx
    obtain ⟨n, hn⟩ := hx
    apply (hL x).mpr
    refine ⟨n, (rankOneCoordinateIsometry g ha hg hgen).injective ?_⟩
    change rankOneCoordinate a g x = rankOneCoordinate a g (n • g)
    rw [← Int.cast_smul_eq_zsmul ℝ, rankOneCoordinate_smul g ha hg]
    simpa only [zsmul_eq_mul] using hn.symm
  · intro hx
    obtain ⟨n, rfl⟩ := (hL x).mp hx
    change ∃ k : ℤ, k • Real.sqrt a = rankOneCoordinate a g (n • g)
    refine ⟨n, ?_⟩
    calc
      n • Real.sqrt a = (n : ℝ) * Real.sqrt a := by rw [zsmul_eq_mul]
      _ = rankOneCoordinate a g ((n : ℝ) • g) := (rankOneCoordinate_smul g ha hg (n : ℝ)).symm
      _ = rankOneCoordinate a g (n • g) := by rw [Int.cast_smul_eq_zsmul]

end RankOneCoordinateEquivalence

section RankOneLatticeImage

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {a : ℝ}

theorem rankOneCoordinate_lattice_image (g : X)
    (ha : 0 < a) (hg : inner ℝ g g = a)
    (hgen : ∀ x : X, ∃ t : ℝ, x = t • g)
    (L : AddSubgroup X)
    (hL : ∀ x : X, x ∈ L ↔ ∃ n : ℤ, x = n • g) :
    L.map (rankOneCoordinateAddEquiv g ha hg hgen).toAddMonoidHom =
      AddSubgroup.zmultiples (Real.sqrt a) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (rankOneCoordinate_lattice_iff g ha hg hgen L hL x).mpr hx
  · intro hy
    obtain ⟨x, rfl⟩ := rankOneCoordinate_surjective g ha hg y
    exact ⟨x, (rankOneCoordinate_lattice_iff g ha hg hgen L hL x).mp hy, rfl⟩

theorem rankOneCoordinate_set_image (g : X)
    (ha : 0 < a) (hg : inner ℝ g g = a)
    (hgen : ∀ x : X, ∃ t : ℝ, x = t • g)
    (L : AddSubgroup X)
    (hL : ∀ x : X, x ∈ L ↔ ∃ n : ℤ, x = n • g) :
    Set.image (rankOneCoordinate a g) (L : Set X) =
      (AddSubgroup.zmultiples (Real.sqrt a) : Set ℝ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (rankOneCoordinate_lattice_iff g ha hg hgen L hL x).mpr hx
  · intro hy
    obtain ⟨x, rfl⟩ := rankOneCoordinate_surjective g ha hg y
    exact ⟨x, (rankOneCoordinate_lattice_iff g ha hg hgen L hL x).mp hy, rfl⟩

end RankOneLatticeImage

/-- Quadratic norm of an integral multiple of a rank-one generator. -/
theorem rankOne_quadratic {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {a : ℝ} (g : X) (ha : 0 < a) (hg : inner ℝ g g = a) (k : ℤ) :
    ‖k • g‖ ^ 2 = a * (k : ℝ) ^ 2 := by
  rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, mul_pow,
    rankOneGenerator_norm g ha hg, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt ha.le]
  ring

end Theorie
