import Reseaux.ImperfectionReorientation

/-! # B02 (6.16), (6.20), qualified (6.21)

Repeat the one-step gcd inequality uniformly over the type of the
edge indices, and then use the arithmetic lemma (6.17).
-/

namespace Theorie.Reseaux

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V]

/-- Induction over the number of polar adjunctions, with the edge
type quantified in the induction hypothesis (adjunction uses Option). -/
theorem gcd_affine_gt_one_of_nontrivial_signed_pair (n : ℕ) :
    ∀ {E : Type v} [Fintype E] [DecidableEq E] (G : Network V E)
      (a b : V) (_ : a ≠ b) (e f : E) (_ : e ≠ f)
      (_ : G.tail e ≠ G.head e) (_ : G.tail f ≠ G.head f)
      (_ : ∀ v, G.Reaches v b)
      (_ : G.fullCurrent a b e = G.fullCurrent a b f)
      (_ : G.fullCurrent a b e ≠ 0)
      (_ : pairSource ℝ (G.tail e) (G.head e) ≠ pairSource ℝ (G.tail f) (G.head f))
      (_ : G.NoPolarPairCut a b e f),
      1 < Nat.gcd ((G.spanningTrees b).card +
        (n+1) * (G.rootedSpanningForests {a,b}).card) (G.fullCurrent a b e).natAbs := by
  induction n with
  | zero =>
    intro E _ _ G a b hne e f hef he hf hr hJ hnz hsrc hno
    simpa using G.gcd_tree_add_forest_fullCurrent_gt_one_of_nontrivial_pair
      a b hne e f hef he hf hr hJ hnz hsrc hno
  | succ n ih =>
    intro E _ _ G a b hne e f hef he hf hr hJ hnz hsrc hno
    let D := G.addPolarEdge a b
    have hh : ∀ v, D.Reaches v b := fun v => G.reaches_addPolarEdge a b (hr v)
    have heJ := G.fullCurrent_addPolarEdge_some a b hr e
    have hfJ := G.fullCurrent_addPolarEdge_some a b hr f
    have hJ' : D.fullCurrent a b (some e) = D.fullCurrent a b (some f) :=
      heJ.trans (hJ.trans hfJ.symm)
    have hnz' : D.fullCurrent a b (some e) ≠ 0 := fun h => hnz (heJ.symm.trans h)
    have h := ih D a b hne (some e) (some f) (fun h => hef (Option.some.inj h))
      he hf hh hJ' hnz' hsrc (Network.NoPolarPairCut.addPolarEdge G a b e f hno)
    have hcount : (D.spanningTrees b).card =
        (G.spanningTrees b).card + (G.rootedSpanningForests {a,b}).card := by
      rw [D.spanningTrees_eq b a, G.card_polarTrees_eq_add a b hne, G.spanningTrees_eq a b]
    have hforest := G.forestCount_addPolarEdge_eq a b hne hr
    rw [hcount, hforest, heJ] at h
    have hsum : (G.spanningTrees b).card + (G.rootedSpanningForests {a,b}).card +
        (n+1) * (G.rootedSpanningForests {a,b}).card =
        (G.spanningTrees b).card + (n.succ+1) * (G.rootedSpanningForests {a,b}).card := by
      simp only [Nat.succ_eq_add_one]
      ring
    rwa [hsum] at h

variable {E : Type v} [Fintype E] [DecidableEq E]

/-- B02 (6.16), for equal nonzero signed full currents with distinct
sources and no trivial two-edge cut. -/
theorem Network.currentReduction_gt_one_of_nontrivial_signed_pair (G : Network V E)
    (a b : V) (hne : a ≠ b) (e f : E) (hef : e ≠ f)
    (he : G.tail e ≠ G.head e) (hf : G.tail f ≠ G.head f)
    (hr : ∀ v, G.Reaches v b)
    (hJ : G.fullCurrent a b e = G.fullCurrent a b f)
    (hnz : G.fullCurrent a b e ≠ 0)
    (hsrc : pairSource ℝ (G.tail e) (G.head e) ≠ pairSource ℝ (G.tail f) (G.head f))
    (hno : G.NoPolarPairCut a b e f) :
    1 < G.currentReduction a b := by
  apply G.currentReduction_gt_one_of_gcd_affine_gt_one a b hne hr _
    (Int.natAbs_pos.mpr hnz).ne'
  intro n hn
  have h := gcd_affine_gt_one_of_nontrivial_signed_pair (n-1)
    G a b hne e f hef he hf hr hJ hnz hsrc hno
  have hn' : n-1+1 = n := by omega
  rwa [hn'] at h

/-- B02 (6.16): equal nonzero magnitudes at a nonparallel pair of
edges, without a trivial two-edge cut, force reduction. -/
theorem Network.currentReduction_gt_one_of_nontrivial_imperfection (G : Network V E)
    (a b : V) (hne : a ≠ b) (e f : E) (hef : e ≠ f)
    (he : G.tail e ≠ G.head e) (hf : G.tail f ≠ G.head f)
    (hr : ∀ v, G.Reaches v b)
    (hJ : (G.fullCurrent a b e).natAbs = (G.fullCurrent a b f).natAbs)
    (hnz : G.fullCurrent a b e ≠ 0)
    (hpar : ¬ (G.tail e = G.tail f ∧ G.head e = G.head f))
    (hrev : ¬ (G.tail e = G.head f ∧ G.head e = G.tail f))
    (hno : G.NoPolarPairCut a b e f) :
    1 < G.currentReduction a b := by
  let m : E → Bool := fun i => decide (G.fullCurrent a b i < 0)
  let D := G.reorient m
  have hh : ∀ v, D.Reaches v b := fun v => (G.reorient_reaches_iff m v b).mpr (hr v)
  have he' : D.tail e ≠ D.head e := by
    cases hm : m e
    · simpa [D, Network.reorient, hm] using he
    · simpa [D, Network.reorient, hm] using he.symm
  have hf' : D.tail f ≠ D.head f := by
    cases hm : m f
    · simpa [D, Network.reorient, hm] using hf
    · simpa [D, Network.reorient, hm] using hf.symm
  have hpos (i : E) : D.fullCurrent a b i = ((G.fullCurrent a b i).natAbs : ℤ) :=
    G.fullCurrent_reorient_nonnegative a b i
  have hJ' : D.fullCurrent a b e = D.fullCurrent a b f := by
    rw [hpos e, hpos f, hJ]
  have hnz' : D.fullCurrent a b e ≠ 0 := by
    rw [hpos e]
    exact_mod_cast (Int.natAbs_pos.mpr hnz).ne'
  have hsrc : pairSource ℝ (D.tail e) (D.head e) ≠ pairSource ℝ (D.tail f) (D.head f) := by
    intro h
    have hp := (pairSource_eq_iff_endpoints (D.tail e) (D.head e) (D.tail f) (D.head f) he').mp h
    cases hme : m e <;> cases hmf : m f
    · exact hpar (by simpa [D, Network.reorient, hme, hmf] using hp)
    · exact hrev (by simpa [D, Network.reorient, hme, hmf] using hp)
    · have hp' : G.head e = G.tail f ∧ G.tail e = G.head f := by
        simpa [D, Network.reorient, hme, hmf] using hp
      exact hrev ⟨hp'.2, hp'.1⟩
    · have hp' : G.head e = G.head f ∧ G.tail e = G.tail f := by
        simpa [D, Network.reorient, hme, hmf] using hp
      exact hpar ⟨hp'.2, hp'.1⟩
  have hno' : D.NoPolarPairCut a b e f := by
    intro S hs heq
    have hc := G.cutEdges_reorient_eq m S
    exact hno S hs (hc.symm.trans heq)
  have hfina := D.currentReduction_gt_one_of_nontrivial_signed_pair
    a b hne e f hef he' hf' hh hJ' hnz' hsrc hno'
  rw [G.currentReduction_reorient m a b] at hfina
  exact hfina

/-- B02 (6.20): on a loopless irreducible network without trivial
imperfections, nonzero full-current magnitudes are injective. -/
theorem Network.fullCurrent_natAbs_injOn_of_irreducible (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b)
    (hloop : ∀ e, G.tail e ≠ G.head e)
    (hpar : ∀ e f, e ≠ f → G.fullCurrent a b e ≠ 0 → G.fullCurrent a b f ≠ 0 →
      ¬ (G.tail e = G.tail f ∧ G.head e = G.head f))
    (hrev : ∀ e f, e ≠ f → G.fullCurrent a b e ≠ 0 → G.fullCurrent a b f ≠ 0 →
      ¬ (G.tail e = G.head f ∧ G.head e = G.tail f))
    (hno : ∀ e f, e ≠ f → G.fullCurrent a b e ≠ 0 → G.fullCurrent a b f ≠ 0 →
      G.NoPolarPairCut a b e f)
    (hm : G.currentReduction a b = 1) :
    Set.InjOn (fun e => (G.fullCurrent a b e).natAbs) {e | G.fullCurrent a b e ≠ 0} := by
  intro e he f hf hJ
  by_contra hef
  have hh := G.currentReduction_gt_one_of_nontrivial_imperfection a b hne e f hef
    (hloop e) (hloop f) hr hJ he (hpar e f hef he hf) (hrev e f hef he hf) (hno e f hef he hf)
  omega

/-- Qualified B02 (6.21): prime completion complexity forces distinct
nonzero full-current magnitudes if trivial imperfections are excluded. -/
theorem Network.fullCurrent_natAbs_injOn_of_prime_completion (G : Network V E)
    (a b : V) (hne : a ≠ b) (hr : ∀ v, G.Reaches v b)
    (hloop : ∀ e, G.tail e ≠ G.head e)
    (hpar : ∀ e f, e ≠ f → G.fullCurrent a b e ≠ 0 → G.fullCurrent a b f ≠ 0 →
      ¬ (G.tail e = G.tail f ∧ G.head e = G.head f))
    (hrev : ∀ e f, e ≠ f → G.fullCurrent a b e ≠ 0 → G.fullCurrent a b f ≠ 0 →
      ¬ (G.tail e = G.head f ∧ G.head e = G.tail f))
    (hno : ∀ e f, e ≠ f → G.fullCurrent a b e ≠ 0 → G.fullCurrent a b f ≠ 0 →
      G.NoPolarPairCut a b e f)
    (hF : 0 < (G.rootedSpanningForests {a,b}).card)
    (hp : Nat.Prime ((G.addPolarEdge a b).spanningTrees a).card) :
    Set.InjOn (fun e => (G.fullCurrent a b e).natAbs) {e | G.fullCurrent a b e ≠ 0} := by
  rw [G.card_polarTrees_eq_add a b hne, G.spanningTrees_eq a b] at hp
  exact G.fullCurrent_natAbs_injOn_of_irreducible a b hne hr hloop hpar hrev hno
    (G.currentReduction_eq_one_of_prime_tree_add_forest a b hne hr hF hp)

#print axioms gcd_affine_gt_one_of_nontrivial_signed_pair
#print axioms Network.currentReduction_gt_one_of_nontrivial_signed_pair
#print axioms Network.currentReduction_gt_one_of_nontrivial_imperfection
#print axioms Network.fullCurrent_natAbs_injOn_of_irreducible
#print axioms Network.fullCurrent_natAbs_injOn_of_prime_completion

end Theorie.Reseaux
