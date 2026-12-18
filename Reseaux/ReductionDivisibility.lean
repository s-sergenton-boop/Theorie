import Reseaux.GroupesCritiques.CurrentReductionCritical
import Reseaux.IntegerTransferMinors
import Mathlib.Data.Nat.Factorization.Basic

/-! # Divisibility of the content of full currents

B02 (6.12--6.15), with the intermediate gcd-square identity.
The final prime-sum statement is only an irreducibility condition,
not a perfection theorem. -/

namespace Theorie.Reseaux

/-- A nonzero integer dividing all squares divides the square of their gcd. -/
theorem nat_dvd_gcd_sq_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ)
    (hk : k ≠ 0) (hm : s.gcd f ≠ 0) (h : ∀ i ∈ s, k ∣ f i ^ 2) :
    k ∣ (s.gcd f) ^ 2 := by
  apply (Nat.factorization_prime_le_iff_dvd hk (pow_ne_zero _ hm)).mp
  intro p hp
  have hd : p ^ ((k.factorization p + 1) / 2) ∣ s.gcd f := by
    apply Finset.dvd_gcd
    intro i hi
    by_cases hz : f i = 0
    · simp [hz]
    · apply (hp.pow_dvd_iff_le_factorization hz).mpr
      have hh := (Nat.factorization_prime_le_iff_dvd hk (pow_ne_zero _ hz)).mpr (h i hi) p hp
      simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] at hh
      omega
  have he := (hp.pow_dvd_iff_le_factorization hm).mp hd
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  omega

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- The diagonal two-by-two transpedance minor gives the square divisibility
for each full current (B02, proof of 6.12). -/
theorem Network.treeForestFactor_dvd_fullCurrent_sq (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) (e : E) :
    G.treeForestFactor a b ∣ (G.fullCurrent a b e).natAbs ^ 2 := by
  let k := G.treeForestFactor a b
  let x := G.tail e
  let y := G.head e
  have hτ : (k : ℤ) ∣ ((G.spanningTrees b).card : ℤ) := by
    exact_mod_cast (Nat.gcd_dvd_left (G.spanningTrees b).card (G.rootedSpanningForests {a,b}).card)
  have hF : (k : ℤ) ∣ ((G.rootedSpanningForests {a,b}).card : ℤ) := by
    exact_mod_cast (Nat.gcd_dvd_right (G.spanningTrees b).card (G.rootedSpanningForests {a,b}).card)
  have hd := hτ.trans (G.treeCount_dvd_transpedance_minor b a b a b x y hr)
  rw [G.groundedTranspedance_diagonal b a b hne hr hr,
    G.groundedTranspedance_symm b x y a b] at hd
  have hp : (k : ℤ) ∣ ((G.rootedSpanningForests {a,b}).card : ℤ) *
      G.groundedTranspedance b x y x y := dvd_mul_of_dvd_left hF _
  have hs := dvd_sub hp hd
  rw [sub_sub_cancel] at hs
  have hs' : (k : ℤ) ∣ (G.fullCurrent a b e)^2 := by
    simpa only [Network.fullCurrent, pow_two, x, y] using hs
  simpa only [Int.natAbs_pow] using (Int.natCast_dvd.mp hs')

/-- B02 (6.12), in its gcd-square form: k divides m². -/
theorem Network.treeForestFactor_dvd_currentReduction_sq (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    G.treeForestFactor a b ∣ (G.currentReduction a b)^2 := by
  have hk : G.treeForestFactor a b ≠ 0 := by
    intro hz
    have hd : G.treeForestFactor a b ∣ (G.spanningTrees b).card :=
      Nat.gcd_dvd_left _ _
    rw [hz] at hd
    exact (G.treeCount_pos_of_access b hr).ne' (by simpa using hd)
  exact nat_dvd_gcd_sq_of_forall Finset.univ (fun e => (G.fullCurrent a b e).natAbs)
    (G.treeForestFactor a b) hk (G.currentReduction_pos a b hne hr).ne'
    (fun e _ => G.treeForestFactor_dvd_fullCurrent_sq a b hne hr e)

/-- The reduction itself always divides the gcd of the full dimensions. -/
theorem Network.currentReduction_dvd_treeForestFactor (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    G.currentReduction a b ∣ G.treeForestFactor a b :=
  Nat.dvd_gcd (G.currentReduction_dvd_treeCount a b hne hr)
    (G.currentReduction_dvd_twoForestCount a b hne hr)

/-- B02 (6.13): the gcd of the reduced dimensions divides the reduction. -/
theorem Network.reducedDimensionGcd_dvd_currentReduction (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    Nat.gcd ((G.spanningTrees b).card / G.currentReduction a b)
      ((G.rootedSpanningForests {a,b}).card / G.currentReduction a b) ∣
        G.currentReduction a b := by
  have h := G.treeForestFactor_dvd_currentReduction_sq a b hne hr
  rw [G.treeForestFactor_eq_currentReduction_mul_gcd a b hne hr, pow_two] at h
  exact Nat.dvd_of_mul_dvd_mul_left (G.currentReduction_pos a b hne hr) h

/-- B02 (6.14): the side of a reduced square divides the reduction. -/
theorem Network.reducedSquareSide_dvd_currentReduction (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b)
    (h : (G.spanningTrees b).card / G.currentReduction a b =
      (G.rootedSpanningForests {a,b}).card / G.currentReduction a b) :
    (G.spanningTrees b).card / G.currentReduction a b ∣ G.currentReduction a b := by
  have hd := G.reducedDimensionGcd_dvd_currentReduction a b hne hr
  rw [← h, Nat.gcd_self] at hd
  exact hd

/-- B02 (6.15): no reduction is possible exactly when the full dimensions
are coprime. -/
theorem Network.currentReduction_eq_one_iff_treeForestFactor_eq_one (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b) :
    G.currentReduction a b = 1 ↔ G.treeForestFactor a b = 1 := by
  constructor
  · intro hm
    have h := G.treeForestFactor_dvd_currentReduction_sq a b hne hr
    rw [hm, one_pow] at h
    exact Nat.dvd_one.mp h
  · intro hk
    have h := G.currentReduction_dvd_treeForestFactor a b hne hr
    rw [hk] at h
    exact Nat.dvd_one.mp h

/-- Prime full-dimension sum forces irreducibility (arithmetic part of 6.21).
The hypothesis of positive forest count excludes the degeneracy. -/
theorem Network.currentReduction_eq_one_of_prime_tree_add_forest (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b)
    (hF : 0 < (G.rootedSpanningForests {a,b}).card)
    (hp : Nat.Prime ((G.spanningTrees b).card + (G.rootedSpanningForests {a,b}).card)) :
    G.currentReduction a b = 1 := by
  apply (G.currentReduction_eq_one_iff_treeForestFactor_eq_one a b hne hr).mpr
  have ht : G.treeForestFactor a b ∣ (G.spanningTrees b).card := Nat.gcd_dvd_left _ _
  have hf : G.treeForestFactor a b ∣ (G.rootedSpanningForests {a,b}).card := Nat.gcd_dvd_right _ _
  rcases (Nat.dvd_prime hp).mp (dvd_add ht hf) with h | h
  · exact h
  · have hl := Nat.le_of_dvd (G.treeCount_pos_of_access b hr) ht
    omega

#print axioms nat_dvd_gcd_sq_of_forall
#print axioms Network.treeForestFactor_dvd_fullCurrent_sq
#print axioms Network.treeForestFactor_dvd_currentReduction_sq
#print axioms Network.currentReduction_dvd_treeForestFactor
#print axioms Network.reducedDimensionGcd_dvd_currentReduction
#print axioms Network.reducedSquareSide_dvd_currentReduction
#print axioms Network.currentReduction_eq_one_iff_treeForestFactor_eq_one
#print axioms Network.currentReduction_eq_one_of_prime_tree_add_forest

end Theorie.Reseaux
