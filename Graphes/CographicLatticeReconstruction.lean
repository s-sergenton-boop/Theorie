import Graphes.GraphicLatticeReconstruction

/-!
# Intrinsic reconstruction of cographic lattices

Parity representatives, nonloop coordinate multiplicities and intrinsic reconstruction of signed bond supports.
-/

noncomputable section

open scoped Matrix BigOperators Matroid

namespace Theorie.Reseaux

section CutParityRepresentatives

variable {V E : Type*} [Fintype V]

/-- Every parity class of the integral cut lattice contains a vector with unit coefficients. -/
theorem cut_exists_unit_parity_representative (G : Network V E)
    (x : G.intCutLattice) :
    ∃ z : G.intCutLattice, UnitCoefficients (x - (2 : ℤ) • z).val := by
  classical
  obtain ⟨p, hp⟩ := x.property
  change (G.incidence ℤ)ᵀ *ᵥ p = x.val at hp
  let q : V → ℤ := fun v => p v / 2
  let z : G.intCutLattice := ⟨(G.incidence ℤ)ᵀ *ᵥ q, ⟨q, rfl⟩⟩
  refine ⟨z, ?_⟩
  intro e
  change x.val e - 2 * ((G.incidence ℤ)ᵀ *ᵥ q) e = -1 ∨
    x.val e - 2 * ((G.incidence ℤ)ᵀ *ᵥ q) e = 0 ∨
    x.val e - 2 * ((G.incidence ℤ)ᵀ *ᵥ q) e = 1
  rw [← hp, G.transpose_incidence_mulVec, G.transpose_incidence_mulVec]
  change p (G.tail e) - p (G.head e) -
      2 * (p (G.tail e) / 2 - p (G.head e) / 2) = -1 ∨
    p (G.tail e) - p (G.head e) -
      2 * (p (G.tail e) / 2 - p (G.head e) / 2) = 0 ∨
    p (G.tail e) - p (G.head e) -
      2 * (p (G.tail e) / 2 - p (G.head e) / 2) = 1
  omega

end CutParityRepresentatives

end Theorie.Reseaux
namespace Theorie.Reseaux

section CutParitySumTransport

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [Fintype W] [Fintype F]

/-- Corresponding integral cuts under a lattice isometry have equal coordinate parity sums. -/
theorem cutParity_sum_transport (G : Network V E) (H : Network W F)
    (T : euclideanSpan G.intCutLattice ≃ₗᵢ[ℝ] euclideanSpan H.intCutLattice)
    (hm : ∀ z : euclideanSpan G.intCutLattice,
      T z ∈ intrinsicLattice H.intCutLattice ↔ z ∈ intrinsicLattice G.intCutLattice)
    (x : G.intCutLattice) (y : H.intCutLattice)
    (hxy : T (integralIntrinsicEquiv G.intCutLattice x).val =
      (integralIntrinsicEquiv H.intCutLattice y).val) :
    (∑ e : E, x.val e % 2) = ∑ j : F, y.val j % 2 := by
  exact integralParity_sum_transport G.intCutLattice H.intCutLattice T hm x y
    (cut_exists_unit_parity_representative G x)
    (cut_exists_unit_parity_representative H y) hxy

end CutParitySumTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutParityLoopDetection

variable {V E : Type*} [Fintype V] [DecidableEq E]

/-- The coordinate parity character of an integral cut lattice is trivial exactly on graph loops. -/
theorem cutParityCharacter_eq_one_iff_isLoop (G : Network V E) (e : E) :
    integralCoordinateParityCharacter G.intCutLattice e = 1 ↔
      G.graphicMatroid.IsLoop e := by
  classical
  rw [integralCoordinateParityCharacter_eq_one_iff, G.graphicMatroid_isLoop_iff]
  constructor
  · intro h
    by_contra hn
    let p : V → ℤ := fun v => if v = G.tail e then 1 else 0
    let x : G.intCutLattice := ⟨(G.incidence ℤ)ᵀ *ᵥ p, ⟨p, rfl⟩⟩
    have hx := h x
    change ((G.incidence ℤ)ᵀ *ᵥ p) e % 2 = 0 at hx
    rw [G.transpose_incidence_mulVec] at hx
    simp [p, Ne.symm hn] at hx
  · intro he x
    obtain ⟨p, hp⟩ := x.property
    change (G.incidence ℤ)ᵀ *ᵥ p = x.val at hp
    rw [← hp, G.transpose_incidence_mulVec, he, sub_self]
    decide

end CutParityLoopDetection

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutNonLoopEquivalence

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- An integral cut lattice isometry induces a parity-character-preserving bijection of non-loop
edges. -/
theorem cutParityCharacter_exists_nonLoopEquiv
    (G : Network V E) (H : Network W F)
    (T : euclideanSpan G.intCutLattice ≃ₗᵢ[ℝ] euclideanSpan H.intCutLattice)
    (hm : ∀ z : euclideanSpan G.intCutLattice,
      T z ∈ intrinsicLattice H.intCutLattice ↔ z ∈ intrinsicLattice G.intCutLattice)
    (f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice)
    (hf : ∀ x : G.intCutLattice,
      T (integralIntrinsicEquiv G.intCutLattice x).val =
        (integralIntrinsicEquiv H.intCutLattice (f x)).val) :
    ∃ p : {e : E // ¬ G.graphicMatroid.IsLoop e} ≃
        {j : F // ¬ H.graphicMatroid.IsLoop j},
      ∀ e, transportedIntegralCoordinateParityCharacter f (p e).val =
        integralCoordinateParityCharacter G.intCutLattice e.val := by
  have hsum : ∀ x : G.intCutLattice,
      (∑ e : E, x.val e % 2) = ∑ j : F, (f x).val j % 2 := by
    intro x
    exact cutParity_sum_transport G H T hm x (f x) (hf x)
  obtain ⟨q, hq⟩ := exists_nontrivialCharacterEquiv_of_multiplicity_eq
    (integralCoordinateParityCharacter G.intCutLattice)
    (transportedIntegralCoordinateParityCharacter f)
    (integralParityCharacter_multiplicity_transport f hsum)
  let a : {e : E // ¬ G.graphicMatroid.IsLoop e} ≃
      {e : E // integralCoordinateParityCharacter G.intCutLattice e ≠ 1} :=
    Equiv.subtypeEquivRight (fun e => not_congr
      (cutParityCharacter_eq_one_iff_isLoop G e).symm)
  let b : {j : F // transportedIntegralCoordinateParityCharacter f j ≠ 1} ≃
      {j : F // ¬ H.graphicMatroid.IsLoop j} :=
    Equiv.subtypeEquivRight (fun j => not_congr
      ((transportedIntegralCoordinateParityCharacter_eq_one_iff f j).trans
        (cutParityCharacter_eq_one_iff_isLoop H j)))
  refine ⟨a.trans (q.trans b), ?_⟩
  intro e
  exact hq (a e)

end CutNonLoopEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutSignedBondTransport

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- Intrinsic lattice isometries preserve signed bonds through Voronoi relevance. -/
theorem cutSignedBond_transport_iff
    (G : Network V E) (H : Network W F)
    (T : euclideanSpan G.intCutLattice ≃ₗᵢ[ℝ] euclideanSpan H.intCutLattice)
    (hr : ∀ v : euclideanSpan G.intCutLattice,
      IsVoronoiRelevant (intrinsicLattice H.intCutLattice) (T v) ↔
        IsVoronoiRelevant (intrinsicLattice G.intCutLattice) v)
    (f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice)
    (hf : ∀ x : G.intCutLattice,
      T (integralIntrinsicEquiv G.intCutLattice x).val =
        (integralIntrinsicEquiv H.intCutLattice (f x)).val)
    (x : G.intCutLattice) :
    IsSignedBond H (f x).val ↔ IsSignedBond G x.val := by
  rw [← cut_relevant_iff_signedBond H (f x),
    ← cut_relevant_iff_signedBond G x]
  change IsVoronoiRelevant (intrinsicLattice H.intCutLattice)
      (integralIntrinsicEquiv H.intCutLattice (f x)).val ↔
    IsVoronoiRelevant (intrinsicLattice G.intCutLattice)
      (integralIntrinsicEquiv G.intCutLattice x).val
  rw [← hf x]
  exact hr _

end CutSignedBondTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutSignedBondSupportTransport

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]

/-- Equal transported parity characters preserve the supports of corresponding signed bonds. -/
theorem cutSignedBond_support_transport_iff
    (G : Network V E) (H : Network W F)
    (f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice)
    (e : E) (j : F)
    (hp : transportedIntegralCoordinateParityCharacter f j =
      integralCoordinateParityCharacter G.intCutLattice e)
    (x : G.intCutLattice)
    (hx : IsSignedBond G x.val)
    (hy : IsSignedBond H (f x).val) :
    (f x).val j ≠ 0 ↔ x.val e ≠ 0 := by
  have hpar := (transportedIntegralCoordinateParityCharacter_eq_iff f e j).mp hp x
  have hu : UnitCoefficients x.val := by
    obtain ⟨S, _, hS⟩ := hx
    rw [hS]
    exact signedCut_values G S
  have hv : UnitCoefficients (f x).val := by
    obtain ⟨S, _, hS⟩ := hy
    rw [hS]
    exact signedCut_values H S
  have he := hu e
  have hj := hv j
  change x.val e = -1 ∨ x.val e = 0 ∨ x.val e = 1 at he
  change (f x).val j = -1 ∨ (f x).val j = 0 ∨ (f x).val j = 1 at hj
  omega

end CutSignedBondSupportTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutIntrinsicReconstruction

variable {V E W F : Type*}
variable [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype W] [Fintype F] [DecidableEq F]

/-- An intrinsic integral cut lattice isometry reconstructs non-loop edges and signed bond
supports. -/
theorem cutIntrinsicLattice_reconstruction
    (G : Network V E) (H : Network W F)
    (g : intrinsicLattice G.intCutLattice ≃ₗ[ℤ] intrinsicLattice H.intCutLattice)
    (hg : ∀ x y : intrinsicLattice G.intCutLattice,
      inner ℝ (g x).val (g y).val = inner ℝ x.val y.val) :
    ∃ (T : euclideanSpan G.intCutLattice ≃ₗᵢ[ℝ] euclideanSpan H.intCutLattice)
      (f : G.intCutLattice ≃ₗ[ℤ] H.intCutLattice)
      (p : {e : E // ¬ G.graphicMatroid.IsLoop e} ≃
        {j : F // ¬ H.graphicMatroid.IsLoop j}),
      (∀ x : intrinsicLattice G.intCutLattice, T x.val = (g x).val) ∧
      (∀ x : G.intCutLattice, integralIntrinsicEquiv H.intCutLattice (f x) =
        g (integralIntrinsicEquiv G.intCutLattice x)) ∧
      (∀ e, transportedIntegralCoordinateParityCharacter f (p e).val =
        integralCoordinateParityCharacter G.intCutLattice e.val) ∧
      (∀ x : G.intCutLattice, IsSignedBond H (f x).val ↔ IsSignedBond G x.val) ∧
      (∀ (x : G.intCutLattice), IsSignedBond G x.val →
        ∀ e, (f x).val (p e).val ≠ 0 ↔ x.val e.val ≠ 0) := by
  obtain ⟨T, hT, _, _, hm, _, _, hr, _⟩ := latticeIsometry_voronoi_transport
    (intrinsicLattice G.intCutLattice) (intrinsicLattice H.intCutLattice) g hg
  let f := (integralIntrinsicEquiv G.intCutLattice).trans
    (g.trans (integralIntrinsicEquiv H.intCutLattice).symm)
  have hfg (x : G.intCutLattice) :
      integralIntrinsicEquiv H.intCutLattice (f x) =
        g (integralIntrinsicEquiv G.intCutLattice x) := by
    simp [f]
  have hf (x : G.intCutLattice) :
      T (integralIntrinsicEquiv G.intCutLattice x).val =
        (integralIntrinsicEquiv H.intCutLattice (f x)).val := by
    rw [hfg]
    exact hT _
  obtain ⟨p, hp⟩ := cutParityCharacter_exists_nonLoopEquiv G H T hm f hf
  have hc := cutSignedBond_transport_iff G H T hr f hf
  refine ⟨T, f, p, hT, hfg, hp, hc, ?_⟩
  intro x hx e
  exact cutSignedBond_support_transport_iff G H f e.val (p e).val
    (hp e) x hx ((hc x).mpr hx)

end CutIntrinsicReconstruction

end Theorie.Reseaux

namespace Theorie.Reseaux

section CutBondSupportIdentification

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Bonds are exactly the supports of signed bonds in the integral cut lattice. -/
theorem cutBond_iff_signedBondSupport (G : Network V E) (B : Finset E) :
    IsBond G B ↔ ∃ x : G.intCutLattice, IsSignedBond G x.val ∧
      (∀ e : E, x.val e ≠ 0 ↔ e ∈ B) := by
  constructor
  · intro hB
    obtain ⟨S, hS⟩ := hB.2.1
    have hb : IsBond G (G.cutEdges S) := by
      rw [hS]
      exact hB
    refine ⟨⟨signedCut G S, signedCut_mem_intCutLattice G S⟩,
      ⟨S, hb, rfl⟩, ?_⟩
    intro e
    rw [← hS]
    exact signedCut_ne_zero_iff G S e
  · rintro ⟨x, hx, hs⟩
    obtain ⟨S, hB, hS⟩ := hx
    have heq : G.cutEdges S = B := by
      ext e
      exact (signedCut_ne_zero_iff G S e).symm.trans (by simpa only [hS] using hs e)
    rw [← heq]
    exact hB

end CutBondSupportIdentification

end Theorie.Reseaux
