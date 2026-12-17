import Reseaux.DeterminantBounds
import Reseaux.PolarTreeDuality

/-! # Arithmetic of two-terminal tree and forest counts

The gcd of the two integer counts is separated from the reduced ratio.
The tree root is immaterial. Accessibility and connectivity are distinguished.
-/

namespace Theorie.Reseaux

variable {V U E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

noncomputable def Network.treeForestFactor (G : Network V E) (a b : V) : ℕ :=
  Nat.gcd (G.spanningTrees b).card (G.rootedSpanningForests {a,b}).card

theorem Network.treeCount_pos_of_access (G : Network V E) (b : V)
    (hr : ∀ v, G.Reaches v b) : 0 < (G.spanningTrees b).card := by
  have hn := G.reducedLaplacian_int_det_ne_zero {b} (fun v => ⟨b, by simp, hr v⟩)
  rw [G.reducedLaplacian_singleton_det_eq_card_spanningTrees] at hn
  exact Nat.pos_of_ne_zero (fun h => hn (by simp [h]))

theorem Network.twoForestCount_pos_of_access (G : Network V E) (a b : V)
    (hr : ∀ v, G.Reaches v a ∨ G.Reaches v b) :
    0 < (G.rootedSpanningForests {a,b}).card := by
  have hn := G.reducedLaplacian_int_det_ne_zero {a,b} (fun v => by
    rcases hr v with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩)
  rw [G.reducedLaplacian_det_eq_card_rootedSpanningForests] at hn
  exact Nat.pos_of_ne_zero (fun h => hn (by simp [h]))

omit [Fintype V] in
theorem Network.treeForestFactor_dvd_tree (G : Network V E) (a b : V) :
    G.treeForestFactor a b ∣ (G.spanningTrees b).card :=
  Nat.gcd_dvd_left _ _

omit [Fintype V] in
theorem Network.treeForestFactor_dvd_forest (G : Network V E) (a b : V) :
    G.treeForestFactor a b ∣ (G.rootedSpanningForests {a,b}).card :=
  Nat.gcd_dvd_right _ _

theorem Network.treeForestFactor_pos (G : Network V E) (a b : V)
    (hr : ∀ v, G.Reaches v a ∨ G.Reaches v b) : 0 < G.treeForestFactor a b := by
  have hf := G.twoForestCount_pos_of_access a b hr
  have hd := G.treeForestFactor_dvd_forest a b
  apply Nat.pos_of_ne_zero
  intro h
  rw [h] at hd
  have hz : (G.rootedSpanningForests {a,b}).card = 0 := by simpa using hd
  omega

omit [Fintype V] in
theorem Network.treeForestFactor_symm (G : Network V E) (a b : V) :
    G.treeForestFactor a b = G.treeForestFactor b a := by
  unfold Network.treeForestFactor
  rw [G.spanningTrees_eq b a]
  rw [show ({a,b} : Finset V) = {b,a} by ext v; simp [or_comm]]

theorem Network.treeForestFactor_dvd_completion (G : Network V E) (a b : V)
    (hne : a ≠ b) : G.treeForestFactor a b ∣ ((G.addPolarEdge a b).spanningTrees a).card := by
  rw [G.card_polarTrees_eq_add a b hne, G.spanningTrees_eq a b]
  exact dvd_add (G.treeForestFactor_dvd_tree a b) (G.treeForestFactor_dvd_forest a b)

omit [Fintype V] in
theorem Network.treeForestFactor_eq_of_coprime_counts (G : Network V E) (a b : V)
    (k x y : ℕ) (hxy : Nat.Coprime x y)
    (ht : (G.spanningTrees b).card = k*x)
    (hf : (G.rootedSpanningForests {a,b}).card = k*y) :
    G.treeForestFactor a b = k := by
  unfold Network.treeForestFactor
  rw [ht, hf, Nat.gcd_mul_left]
  change x.gcd y = 1 at hxy
  rw [hxy, mul_one]

/-- The factor, reduced numerator and reduced denominator, with positive
denominator; the numerator may vanish without connectedness. -/
theorem Network.exists_reduced_treeForest_counts (G : Network V E) (a b : V)
    (hr : ∀ v, G.Reaches v a ∨ G.Reaches v b) :
    ∃ x y : ℕ, Nat.Coprime x y ∧ 0 < y ∧
      (G.spanningTrees b).card = G.treeForestFactor a b * x ∧
      (G.rootedSpanningForests {a,b}).card = G.treeForestFactor a b * y := by
  obtain ⟨x,y,hxy,ht,hf⟩ := Nat.exists_coprime
    (G.spanningTrees b).card (G.rootedSpanningForests {a,b}).card
  change (G.spanningTrees b).card = x * G.treeForestFactor a b at ht
  change (G.rootedSpanningForests {a,b}).card = y * G.treeForestFactor a b at hf
  have hy : 0 < y := by
    have hp := G.twoForestCount_pos_of_access a b hr
    by_contra hn
    have hz : y = 0 := by omega
    rw [hz, zero_mul] at hf
    omega
  exact ⟨x,y,hxy,hy,by simpa [Nat.mul_comm] using ht,by simpa [Nat.mul_comm] using hf⟩

theorem Network.exists_reduced_electrical_counts (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v a ∨ G.Reaches v b) :
    ∃ x y : ℕ, Nat.Coprime x y ∧ 0 < y ∧
      (G.spanningTrees b).card = G.treeForestFactor a b * x ∧
      (G.rootedSpanningForests {a,b}).card = G.treeForestFactor a b * y ∧
      ((G.addPolarEdge a b).spanningTrees a).card = G.treeForestFactor a b * (x+y) ∧
      G.effectiveConductance a b hne hr = (x : ℝ) / (y : ℝ) := by
  obtain ⟨x,y,hxy,hy,ht,hf⟩ := G.exists_reduced_treeForest_counts a b hr
  refine ⟨x,y,hxy,hy,ht,hf,?_,?_⟩
  · rw [G.card_polarTrees_eq_add a b hne, G.spanningTrees_eq a b, ht, hf, Nat.mul_add]
  · have hk : (G.treeForestFactor a b : ℝ) ≠ 0 := by
      exact_mod_cast (G.treeForestFactor_pos a b hr).ne'
    rw [G.effectiveConductance_eq_tree_forest_ratio a b hne hr, ht, hf]
    push_cast
    have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
    apply (div_eq_div_iff (mul_ne_zero hk hyR) hyR).2
    ring

/-- Counts of polar-dual completions exchange numerator and denominator. -/
theorem Network.treeForestFactor_eq_dual [Fintype U] [DecidableEq U]
    (G : Network V E) (D : Network U E) (a b : V) (c d : U)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hd : (G.addPolarEdge a b).IsIncidenceDual (D.addPolarEdge c d)) :
    G.treeForestFactor a b = D.treeForestFactor c d := by
  have ht := G.card_polarTree_eq_dual_twoRootForest D a b c d hcd hd
  have hf := D.card_polarTree_eq_dual_twoRootForest G c d a b hab hd.symm
  rw [G.spanningTrees_eq a b] at ht
  rw [D.spanningTrees_eq c d] at hf
  unfold Network.treeForestFactor
  rw [ht, ← hf, Nat.gcd_comm]

#print axioms Network.treeForestFactor
#print axioms Network.treeCount_pos_of_access
#print axioms Network.twoForestCount_pos_of_access
#print axioms Network.treeForestFactor_dvd_tree
#print axioms Network.treeForestFactor_dvd_forest
#print axioms Network.treeForestFactor_pos
#print axioms Network.treeForestFactor_symm
#print axioms Network.treeForestFactor_dvd_completion
#print axioms Network.treeForestFactor_eq_of_coprime_counts
#print axioms Network.exists_reduced_treeForest_counts
#print axioms Network.exists_reduced_electrical_counts
#print axioms Network.treeForestFactor_eq_dual

end Theorie.Reseaux
