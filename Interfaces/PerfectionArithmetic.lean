import Reseaux.PerfectionCurrentInterface
import Interfaces.PolarReconstruction
import Interfaces.PrimitivePotentialDenominators

/-! # Geometric consequences of B02 (6.20), qualified (6.21). -/

namespace Theorie.Pavages

open Theorie.Reseaux

variable {V U E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype U]

/-- B02 (6.20) for the actual reconstructed tiling, excluding zero
currents from its piece index type, as in the original construction. -/
theorem reconstructedTiling_isPerfect_of_irreducible (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b) (hreach : ∀ v, G.Reaches v b)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (p : V → ℝ) (q : U → ℝ) (hc : D.current q = G.current p)
    (W H : ℝ) (hW : 0 < W) (hH : 0 < H)
    (ht : p t = H) (hb : p b = 0) (hr : q r = W) (hl : q l = 0)
    {n : ℕ} (f : Fin n ≃ {e : E // G.current p e ≠ 0})
    (hloop : ∀ e, G.tail e ≠ G.head e)
    (hpar : ∀ e f, e ≠ f → G.fullCurrent t b e ≠ 0 → G.fullCurrent t b f ≠ 0 →
      ¬ (G.tail e = G.tail f ∧ G.head e = G.head f))
    (hrev : ∀ e f, e ≠ f → G.fullCurrent t b e ≠ 0 → G.fullCurrent t b f ≠ 0 →
      ¬ (G.tail e = G.head f ∧ G.head e = G.tail f))
    (hno : ∀ e f, e ≠ f → G.fullCurrent t b e ≠ 0 → G.fullCurrent t b f ≠ 0 →
      G.NoPolarPairCut t b e f)
    (hm : G.currentReduction t b = 1) :
    (reconstructedTiling G D t b r l ho p q hc W H hW hH ht hb hr hl f).IsPerfect := by
  have hup := G.isUnitCurrentPotential_of_common_potentials D t b r l hne p q W hW hb hr hl hc ho
  have hJ := G.fullCurrent_natAbs_injOn_of_irreducible t b hne hreach hloop hpar hrev hno hm
  have hi := G.current_abs_injOn_of_fullCurrent_natAbs_injOn t b hne hreach p W hW.ne' hup hJ
  apply (reconstructedTiling_isPerfect_iff G D t b r l ho p q hc W H hW hH ht hb hr hl f).mpr
  intro x y he
  exact Subtype.ext (hi x.property y.property he)

/-- Qualified B02 (6.21) for a reconstructed rectangle or square. -/
theorem reconstructedTiling_isPerfect_of_prime_completion (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b) (hreach : ∀ v, G.Reaches v b)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (p : V → ℝ) (q : U → ℝ) (hc : D.current q = G.current p)
    (W H : ℝ) (hW : 0 < W) (hH : 0 < H)
    (ht : p t = H) (hb : p b = 0) (hr : q r = W) (hl : q l = 0)
    {n : ℕ} (f : Fin n ≃ {e : E // G.current p e ≠ 0})
    (hloop : ∀ e, G.tail e ≠ G.head e)
    (hpar : ∀ e f, e ≠ f → G.fullCurrent t b e ≠ 0 → G.fullCurrent t b f ≠ 0 →
      ¬ (G.tail e = G.tail f ∧ G.head e = G.head f))
    (hrev : ∀ e f, e ≠ f → G.fullCurrent t b e ≠ 0 → G.fullCurrent t b f ≠ 0 →
      ¬ (G.tail e = G.head f ∧ G.head e = G.tail f))
    (hno : ∀ e f, e ≠ f → G.fullCurrent t b e ≠ 0 → G.fullCurrent t b f ≠ 0 →
      G.NoPolarPairCut t b e f)
    (hp : Nat.Prime ((G.addPolarEdge t b).spanningTrees t).card) :
    (reconstructedTiling G D t b r l ho p q hc W H hW hH ht hb hr hl f).IsPerfect := by
  have hF := G.twoForestCount_pos_of_access t b (fun v => Or.inr (hreach v))
  rw [G.card_polarTrees_eq_add t b hne,G.spanningTrees_eq t b] at hp
  exact reconstructedTiling_isPerfect_of_irreducible G D t b r l hne hreach ho p q hc
    W H hW hH ht hb hr hl f hloop hpar hrev hno
    (G.currentReduction_eq_one_of_prime_tree_add_forest t b hne hreach hF hp)

/-- The arithmetic injectivity criterion also applies to an existing
tiling and any compatible connected indexed electrical presentation. -/
theorem Tiling.isPerfect_of_fullCurrent_natAbs_injOn_of_network
    {W H : ℝ} {n : ℕ} (T : Tiling W H n)
    (G : Network V (Fin n)) (t b : V) (hne : t ≠ b)
    (hreach : ∀ v, G.Reaches v b) (p : V → ℝ)
    (hb : p b = 0) (hkir : ∀ v, v ≠ t → v ≠ b → G.divergence p v = 0)
    (hflux : G.divergence p t = W)
    (hcur : ∀ i, G.current p i = (T.tile i).side)
    (hJ : Set.InjOn (fun e => (G.fullCurrent t b e).natAbs)
      {e | G.fullCurrent t b e ≠ 0}) :
    T.IsPerfect := by
  have hp := T.isUnitCurrentPotential_of_network G t b p hb hkir hflux
  have hi := G.current_abs_injOn_of_fullCurrent_natAbs_injOn t b hne hreach p W
    T.width_pos.ne' hp hJ
  have hnz (i : Fin n) : G.current p i ≠ 0 := by
    rw [hcur]
    exact (T.tile i).side_pos.ne'
  change Function.Injective (fun i => (T.tile i).side)
  intro i j he
  change (T.tile i).side = (T.tile j).side at he
  apply hi (hnz i) (hnz j)
  change |G.current p i| = |G.current p j|
  rw [hcur i, hcur j, he]

#print axioms reconstructedTiling_isPerfect_of_irreducible
#print axioms reconstructedTiling_isPerfect_of_prime_completion
#print axioms Tiling.isPerfect_of_fullCurrent_natAbs_injOn_of_network

end Theorie.Pavages
