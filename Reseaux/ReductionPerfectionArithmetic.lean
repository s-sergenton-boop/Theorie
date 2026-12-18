import Reseaux.ReductionDivisibility
import Mathlib.Data.Nat.PrimeFin

/-! # Arithmetic preparation for the imperfection theorem

B02 (6.17), with its prime-product proof, and its application to
the content of the full currents. No imperfection theorem is assumed. -/

open scoped BigOperators

namespace Theorie.Reseaux

/-- For a finite set of primes, a prime divides their product exactly
when it belongs to the set. -/
theorem prime_dvd_primeFinset_prod_iff (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime) (p : ℕ) (hp : p.Prime) :
    p ∣ (∏ q ∈ s, q) ↔ p ∈ s := by
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | @insert q s hq ih =>
    have hqp : q.Prime := hs q (Finset.mem_insert_self _ _)
    have hsp : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hq, hp.dvd_mul, ih hsp,
      Nat.prime_dvd_prime_iff_eq hp hqp, Finset.mem_insert]

/-- B02 (6.17): a common factor with every positive affine shift
forces a prime common to all three integers. -/
theorem exists_prime_dvd_three_of_gcd_affine_gt_one (H V t : ℕ)
    (ht : t ≠ 0) (h : ∀ n : ℕ, 0 < n → 1 < Nat.gcd (H + n * V) t) :
    ∃ p : ℕ, p.Prime ∧ p ∣ H ∧ p ∣ V ∧ p ∣ t := by
  let s := t.primeFactors.filter (fun q => ¬ q ∣ H)
  let N := ∏ q ∈ s, q
  have hs : ∀ q ∈ s, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hN : 0 < N := Finset.prod_pos (fun q hq => (hs q hq).pos)
  have hg := h N hN
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (H + N * V) t ≠ 1 by omega)
  have ha : p ∣ H + N * V := hd.trans (Nat.gcd_dvd_left _ _)
  have ht' : p ∣ t := hd.trans (Nat.gcd_dvd_right _ _)
  have hiff : p ∣ N ↔ p ∈ s := prime_dvd_primeFinset_prod_iff s hs p hp
  have hH : p ∣ H := by
    by_contra hn
    have hm : p ∈ s := Finset.mem_filter.mpr ⟨hp.mem_primeFactors ht' ht, hn⟩
    have hdN : p ∣ N := hiff.mpr hm
    exact hn ((Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd hdN V)).mpr ha)
  have hnN : ¬ p ∣ N := by
    intro hh
    exact (Finset.mem_filter.mp (hiff.mp hh)).2 hH
  have hV : p ∣ V :=
    (hp.dvd_mul.mp ((Nat.dvd_add_iff_right hH).mpr ha)).resolve_left hnN
  exact ⟨p, hp, hH, hV, ht'⟩

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- The arithmetic last step of B02 (6.16). The gcd inequalities
must be derived separately from a nontrivial imperfection. -/
theorem Network.currentReduction_gt_one_of_gcd_affine_gt_one (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) (t : ℕ)
    (ht : t ≠ 0)
    (h : ∀ n : ℕ, 0 < n →
      1 < Nat.gcd ((G.spanningTrees b).card +
        n * (G.rootedSpanningForests {a,b}).card) t) :
    1 < G.currentReduction a b := by
  obtain ⟨p, hp, hH, hV, _⟩ := exists_prime_dvd_three_of_gcd_affine_gt_one _ _ t ht h
  have hd : p ∣ G.treeForestFactor a b := Nat.dvd_gcd hH hV
  have hk : G.treeForestFactor a b ≠ 1 := by
    intro he
    rw [he] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have hm := G.currentReduction_pos a b hne hr
  by_contra hn
  have he : G.currentReduction a b = 1 := by omega
  exact hk ((G.currentReduction_eq_one_iff_treeForestFactor_eq_one a b hne hr).mp he)

#print axioms prime_dvd_primeFinset_prod_iff
#print axioms exists_prime_dvd_three_of_gcd_affine_gt_one
#print axioms Network.currentReduction_gt_one_of_gcd_affine_gt_one

end Theorie.Reseaux
