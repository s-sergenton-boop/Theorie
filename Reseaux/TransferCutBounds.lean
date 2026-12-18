import Reseaux.ReductionPolarTransformations
import Reseaux.Cuts
import Reseaux.PotentialBounds

/-! # Threshold cuts for the transfer bound of B02 (6.16)

A level cut of a potential has positive contributions from all its
crossing edges. A third crossing edge forces the strict upper bound
on the difference of two transfer coefficients. -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype E]

/-- Every edge crossing a strict level cut has outward contribution
equal to its absolute current, and that contribution is positive. -/
theorem Network.thresholdCut_current_abs_pos (G : Network V E)
    (u : V → ℝ) (c : ℝ) (e : E)
    (he : e ∈ G.cutEdges {v | c < u v}) :
    G.cutSign {v | c < u v} e * G.current u e = |G.current u e| ∧
      0 < |G.current u e| := by
  classical
  rw [G.mem_cutEdges] at he
  change ¬ (c < u (G.tail e) ↔ c < u (G.head e)) at he
  by_cases ht : c < u (G.tail e)
  · have hh : ¬ c < u (G.head e) := fun h => he (iff_of_true ht h)
    have hpos : 0 < u (G.tail e) - u (G.head e) := by
      linarith [le_of_not_gt hh]
    constructor
    · simp [Network.cutSign, Network.current, ht, hh, abs_of_pos hpos]
    · change 0 < |u (G.tail e) - u (G.head e)|
      rw [abs_of_pos hpos]
      exact hpos
  · have hh : c < u (G.head e) := by
      by_contra hn
      exact he (iff_of_false ht hn)
    have hneg : u (G.tail e) - u (G.head e) < 0 := by
      linarith [le_of_not_gt ht]
    constructor
    · simp [Network.cutSign, Network.current, ht, hh, abs_of_neg hneg]
    · change 0 < |u (G.tail e) - u (G.head e)|
      rw [abs_of_neg hneg]
      exact neg_pos.mpr hneg

variable [DecidableEq V] [Fintype V]

/-- A level cut separating the positive and negative unit sources
has total absolute current exactly one. -/
theorem Network.thresholdCut_sum_abs_current_eq_one (G : Network V E)
    (u : V → ℝ) (x y : V) (c : ℝ)
    (hx : c < u x) (hy : u y ≤ c)
    (hdiv : ∀ v, G.divergence u v = pairSource ℝ x y v) :
    (∑ e ∈ G.cutEdges {v | c < u v}, |G.current u e|) = 1 := by
  classical
  have hxy : x ≠ y := by
    intro he
    rw [he] at hx
    exact (not_lt_of_ge hy) hx
  calc
    _ = ∑ e ∈ G.cutEdges {v | c < u v},
        G.cutSign {v | c < u v} e * G.current u e := by
      apply Finset.sum_congr rfl
      intro e he
      exact (G.thresholdCut_current_abs_pos u c e he).1.symm
    _ = ∑ v : V, if v ∈ {v | c < u v} then (G.incidence ℝ *ᵥ G.current u) v else 0 :=
      G.cut_flux_eq_sum_divergence _ _
    _ = 1 := by
      rw [G.incidence_current_divergence]
      simp_rw [hdiv]
      have hfun (v : V) :
          (if v ∈ {v | c < u v} then pairSource ℝ x y v else 0) =
            (if v = x then 1 else 0) := by
        by_cases hvx : v = x
        · subst v
          simp [pairSource, hx, hxy]
        · by_cases hvy : v = y
          · subst v
            simp [not_lt.mpr hy, hvx]
          · simp [pairSource, hvx, hvy]
      simp_rw [hfun]
      simp

variable [DecidableEq E]

/-- Transfer estimate underlying B02 (6.18).
The structural hypothesis says that every cut crossed by e contains
an edge outside the distinguished pair. The case where the second
current is negative uses the level of its tail, so both edges cross.
No assumption of planarity or perfection is used. -/
theorem Network.current_sub_current_lt_one_of_cut_third (G : Network V E)
    (u : V → ℝ) (e f : E) (hef : e ≠ f)
    (hpos : u (G.head e) < u (G.tail e))
    (hmin : ∀ v, u (G.head e) ≤ u v)
    (hmax : ∀ v, u v ≤ u (G.tail e))
    (hdiv : ∀ v, G.divergence u v = pairSource ℝ (G.tail e) (G.head e) v)
    (hcut : ∀ S : Set V, e ∈ G.cutEdges S →
      ∃ k ∈ G.cutEdges S, k ≠ e ∧ k ≠ f) :
    G.current u e - G.current u f < 1 := by
  classical
  have hepos : 0 < G.current u e := by
    change 0 < u (G.tail e) - u (G.head e)
    linarith
  by_cases hfneg : G.current u f < 0
  · let c := u (G.tail f)
    let S : Set V := {v | c < u v}
    have hfc : c < u (G.head f) := by
      change u (G.tail f) - u (G.head f) < 0 at hfneg
      exact sub_neg.mp hfneg
    have hc₁ : u (G.head e) ≤ c := hmin _
    have hc₂ : c < u (G.tail e) := hfc.trans_le (hmax _)
    have he : e ∈ G.cutEdges S := by
      rw [G.mem_cutEdges]
      change ¬ (c < u (G.tail e) ↔ c < u (G.head e))
      exact fun h => (not_lt_of_ge hc₁) (h.mp hc₂)
    have hf : f ∈ G.cutEdges S := by
      rw [G.mem_cutEdges]
      change ¬ (c < u (G.tail f) ↔ c < u (G.head f))
      exact fun h => (lt_irrefl c) (h.mpr hfc)
    obtain ⟨k, hk, hke, hkf⟩ := hcut S he
    have hks := (G.thresholdCut_current_abs_pos u c k hk).2
    have hsum : (∑ i ∈ G.cutEdges S, |G.current u i|) = 1 :=
      G.thresholdCut_sum_abs_current_eq_one u _ _ c hc₂ hc₁ hdiv
    have hsub : ({e, f, k} : Finset E) ⊆ G.cutEdges S := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact he
      · exact hf
      · exact hk
    have hle : (∑ i ∈ ({e, f, k} : Finset E), |G.current u i|) ≤
        ∑ i ∈ G.cutEdges S, |G.current u i| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => abs_nonneg _)
    rw [hsum] at hle
    simp [hef, hke.symm, hkf.symm, abs_of_pos hepos, abs_of_neg hfneg] at hle
    linarith
  · let c := u (G.head e)
    let S : Set V := {v | c < u v}
    have he : e ∈ G.cutEdges S := by
      rw [G.mem_cutEdges]
      change ¬ (c < u (G.tail e) ↔ c < u (G.head e))
      exact fun h => (lt_irrefl c) (h.mp hpos)
    obtain ⟨k, hk, hke, _⟩ := hcut S he
    have hks := (G.thresholdCut_current_abs_pos u c k hk).2
    have hsum : (∑ i ∈ G.cutEdges S, |G.current u i|) = 1 :=
      G.thresholdCut_sum_abs_current_eq_one u _ _ c hpos le_rfl hdiv
    have hsub : ({e, k} : Finset E) ⊆ G.cutEdges S := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact he
      · exact hk
    have hle : (∑ i ∈ ({e, k} : Finset E), |G.current u i|) ≤
        ∑ i ∈ G.cutEdges S, |G.current u i| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => abs_nonneg _)
    rw [hsum] at hle
    simp [hke.symm, abs_of_pos hepos] at hle
    linarith [le_of_not_gt hfneg]

/-- For the polar source formed by an edge, the transfer difference
is nonnegative and strictly smaller than one under the cut hypothesis. -/
theorem Network.groundedTransfer_edge_difference_bounds (G : Network V E)
    (g : V) (e f : E) (hef : e ≠ f)
    (hne : G.tail e ≠ G.head e) (hr : ∀ v, G.Reaches v g)
    (hcut : ∀ S : Set V, e ∈ G.cutEdges S →
      ∃ k ∈ G.cutEdges S, k ≠ e ∧ k ≠ f) :
    0 ≤ G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail e) (G.head e) -
      G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail f) (G.head f) ∧
    G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail e) (G.head e) -
      G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail f) (G.head f) < 1 := by
  let x := G.tail e
  let y := G.head e
  let u := G.groundedTransferPotential g x y
  have hp := G.groundedTransfer_diagonal_pos g x y hne hr
  rw [G.groundedTransfer_eq_difference] at hp
  change 0 < u x - u y at hp
  have hdiv : ∀ v, G.divergence u v = pairSource ℝ x y v :=
    G.groundedTransferPotential_divergence g x y hr
  have hbound (v : V) : u y ≤ u v ∧ u v ≤ u x := by
    apply G.dirichlet_interval_bounds ({x,y} : Set V) u (u y) (u x)
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> constructor <;> linarith
    · intro a ha
      have hx : a ≠ x := fun h => ha (by simp [h])
      have hy : a ≠ y := fun h => ha (by simp [h])
      rw [hdiv]
      simp [pairSource, hx, hy]
    · intro a
      exact ⟨y, by simp, (hr a).trans (G.reaches_reverse_path (hr y))⟩
  rw [G.groundedTransfer_eq_difference, G.groundedTransfer_eq_difference]
  change 0 ≤ u x - u y - (u (G.tail f) - u (G.head f)) ∧
    G.current u e - G.current u f < 1
  constructor
  · linarith [(hbound (G.tail f)).2, (hbound (G.head f)).1]
  · exact G.current_sub_current_lt_one_of_cut_third u e f hef (by linarith)
      (fun v => (hbound v).1) (fun v => (hbound v).2) hdiv hcut

omit [DecidableEq E] in
/-- The sum of the two opposite transfer differences is strictly
positive when the two signed sources differ. This is the positive
quadratic form on their difference, not a strict maximum principle. -/
theorem Network.groundedTransfer_edge_difference_sum_pos (G : Network V E)
    (g : V) (e f : E) (hr : ∀ v, G.Reaches v g)
    (hne : pairSource ℝ (G.tail e) (G.head e) ≠
      pairSource ℝ (G.tail f) (G.head f)) :
    0 < (G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail e) (G.head e) -
      G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail f) (G.head f)) +
      (G.groundedTransfer ℝ g (G.tail f) (G.head f) (G.tail f) (G.head f) -
      G.groundedTransfer ℝ g (G.tail f) (G.head f) (G.tail e) (G.head e)) := by
  let s := pairSource ℝ (G.tail e) (G.head e)
  let t := pairSource ℝ (G.tail f) (G.head f)
  have hz : ∑ v, (s-t) v = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, s, t, sum_pairSource, sub_self]
  have hp := G.sourceTransfer_pos g (s-t) hz (sub_ne_zero.mpr hne) hr
  let S := groundedPairSource ℝ g (G.tail e) (G.head e)
  let T := groundedPairSource ℝ g (G.tail f) (G.head f)
  change 0 < G.groundedTransferForm ℝ g (S-T) (S-T) at hp
  simp only [map_sub, LinearMap.sub_apply, S, T, G.groundedTransferForm_pair] at hp
  linarith

#print axioms Network.thresholdCut_current_abs_pos
#print axioms Network.thresholdCut_sum_abs_current_eq_one
#print axioms Network.current_sub_current_lt_one_of_cut_third
#print axioms Network.groundedTransfer_edge_difference_bounds
#print axioms Network.groundedTransfer_edge_difference_sum_pos

end Theorie.Reseaux
