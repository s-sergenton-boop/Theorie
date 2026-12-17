import Interfaces.PolarReconstruction
import Reseaux.PolarRationality
import Reseaux.PotentialBounds

/-! # Coordinate arithmetic and uniqueness of the normalized reconstruction -/
open Theorie.Reseaux
namespace Theorie.Pavages
variable {V U E : Type*}

/-- Minimum of two rational real numbers is rational. -/
theorem exists_rat_min_of_cast (a b : ℚ) : ∃ c : ℚ, min (a : ℝ) (b : ℝ) = (c : ℝ) := by
  rcases le_total (a : ℝ) (b : ℝ) with h | h
  · exact ⟨a, min_eq_left h⟩
  · exact ⟨b, min_eq_right h⟩

/-- Absolute value of a rational real number is rational. -/
theorem exists_rat_abs_of_cast (a : ℚ) : ∃ c : ℚ, |(a : ℝ)| = (c : ℝ) := by
  by_cases h : 0 ≤ (a : ℝ)
  · exact ⟨a, abs_of_nonneg h⟩
  · exact ⟨-a, by rw [abs_of_neg (lt_of_not_ge h), Rat.cast_neg]⟩

/-- Rational input potentials give rational coordinates and side of each square. -/
theorem reconstructedSquare_rational (G : Network V E) (D : Network U E)
    (p : V → ℝ) (q : U → ℝ) (a : V → ℚ) (c : U → ℚ)
    (hp : ∀ v, p v = (a v : ℝ)) (hq : ∀ z, q z = (c z : ℝ))
    (e : {e : E // G.current p e ≠ 0}) :
    ∃ x y s : ℚ, (reconstructedSquare G D p q e).x = (x : ℝ) ∧
      (reconstructedSquare G D p q e).y = (y : ℝ) ∧
      (reconstructedSquare G D p q e).side = (s : ℝ) := by
  obtain ⟨x, hx⟩ := exists_rat_min_of_cast (c (D.tail e.val)) (c (D.head e.val))
  obtain ⟨y, hy⟩ := exists_rat_min_of_cast (a (G.tail e.val)) (a (G.head e.val))
  obtain ⟨s, hs⟩ := exists_rat_abs_of_cast (a (G.tail e.val) - a (G.head e.val))
  refine ⟨x, y, s, ?_, ?_, ?_⟩
  · change min (q (D.tail e.val)) (q (D.head e.val)) = _
    simp only [hq]
    exact hx
  · change min (p (G.tail e.val)) (p (G.head e.val)) = _
    simp only [hp]
    exact hy
  · change |G.current p e.val| = _
    simp only [Network.current, hp]
    simpa only [Rat.cast_sub] using hs

variable [Fintype V] [Fintype U] [Fintype E]

omit [Fintype U] in
/-- A normalized compatible pair is unique if the opposite network reaches its zero pole.
The normalized primary potential needs only accessibility of its terminal set. -/
theorem polar_normalized_potentials_unique (G : Network V E) (D : Network U E)
    (t b : V) (l : U) (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b)
    (hs : ∀ z : U, D.Reaches z l)
    (p p' : V → ℝ) (q q' : U → ℝ)
    (hp : G.IsUnitPotential t b p) (hp' : G.IsUnitPotential t b p')
    (hql : q l = 0) (hql' : q' l = 0)
    (hc : D.current q = G.current p) (hc' : D.current q' = G.current p') : p = p' ∧ q = q' := by
  have he := G.unitPotential_unique t b hr p p' hp hp'
  refine ⟨he, D.potential_unique_of_current_eq l hs q q' (hql.trans hql'.symm) ?_⟩
  rw [hc, hc', he]

/-- The secondary common potential is bounded by the imposed horizontal pole values. -/
theorem polar_common_potential_bounds (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (p : V → ℝ) (q : U → ℝ)
    (hp : G.IsUnitPotential t b p) (hql : q l = 0) (hqr : 0 ≤ q r)
    (hc : D.current q = G.current p)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (hs : ∀ z : U, D.Reaches z r ∨ D.Reaches z l) (z : U) : 0 ≤ q z ∧ q z ≤ q r := by
  classical
  apply D.dirichlet_interval_bounds ({r,l} : Set U) q 0 (q r)
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact ⟨hqr, le_rfl⟩
    · exact ⟨hql.symm.le, hql.le.trans hqr⟩
  · intro a ha
    have h1 : a ≠ r := fun h => ha (by simp [h])
    have h2 : a ≠ l := fun h => ha (by simp [h])
    rw [G.common_potential_divergence D t b r l p q hp.1 hp.2.1 hc ho]
    simp [Ne.symm h1, Ne.symm h2]
  · intro a
    rcases hs a with h | h
    · exact ⟨r, by simp, h⟩
    · exact ⟨l, by simp, h⟩

/-- All reconstructed coordinates are rational for normalized dual electrical data. -/
theorem reconstructedSquare_rational_of_polar (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b) (hdne : r ≠ l)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b)
    (hs : ∀ z : U, D.Reaches z r ∨ D.Reaches z l)
    (p : V → ℝ) (q : U → ℝ) (hp : G.IsUnitPotential t b p)
    (hql : q l = 0) (hqr : q r = G.effectiveConductance t b hne hr)
    (hc : D.current q = G.current p)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (e : {e : E // G.current p e ≠ 0}) :
    ∃ x y s : ℚ, (reconstructedSquare G D p q e).x = (x : ℝ) ∧
      (reconstructedSquare G D p q e).y = (y : ℝ) ∧
      (reconstructedSquare G D p q e).side = (s : ℝ) := by
  obtain ⟨a, c, ha, hc'⟩ := G.polar_common_potentials_rational D t b r l hne hdne hr hs p q hp hql hqr hc ho
  exact reconstructedSquare_rational G D p q a c ha hc' e

#print axioms exists_rat_min_of_cast
#print axioms exists_rat_abs_of_cast
#print axioms reconstructedSquare_rational
#print axioms polar_normalized_potentials_unique
#print axioms polar_common_potential_bounds
#print axioms reconstructedSquare_rational_of_polar
end Theorie.Pavages
