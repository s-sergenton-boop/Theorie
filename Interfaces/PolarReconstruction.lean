import Certification.HalfOpenCertificate
import Reseaux.PolarThresholdCounting
import Reseaux.PolarPotentials

/-! # Reconstruction from a pair of polar networks
An active edge determines one square; no identification of the original
vertices with geometric components is asserted. -/
open Set Theorie.Reseaux
namespace Theorie.Pavages
variable {V U E : Type*}

/-- The geometric square for a nonzero common current. -/
noncomputable def reconstructedSquare (G : Network V E) (D : Network U E)
    (p : V → ℝ) (q : U → ℝ) (e : {e : E // G.current p e ≠ 0}) : Square where
  x := min (q (D.tail e.val)) (q (D.head e.val))
  y := min (p (G.tail e.val)) (p (G.head e.val))
  side := |G.current p e.val|
  side_pos := abs_pos.mpr e.property

theorem reconstructedSquare_x_end (G : Network V E) (D : Network U E)
    (p : V → ℝ) (q : U → ℝ) (h : D.current q = G.current p)
    (e : {e : E // G.current p e ≠ 0}) :
    (reconstructedSquare G D p q e).x + (reconstructedSquare G D p q e).side =
      max (q (D.tail e.val)) (q (D.head e.val)) := by
  have he := D.max_sub_min_eq_abs_current q e.val
  rw [h] at he
  change min (q (D.tail e.val)) (q (D.head e.val)) + |G.current p e.val| = _
  linarith only [he]

theorem reconstructedSquare_y_end (G : Network V E) (D : Network U E)
    (p : V → ℝ) (q : U → ℝ) (e : {e : E // G.current p e ≠ 0}) :
    (reconstructedSquare G D p q e).y + (reconstructedSquare G D p q e).side =
      max (p (G.tail e.val)) (p (G.head e.val)) := by
  have he := G.max_sub_min_eq_abs_current p e.val
  change min (p (G.tail e.val)) (p (G.head e.val)) + |G.current p e.val| = _
  linarith only [he]

/-- The threshold predicate agrees exactly with the reconstructed half-open square. -/
theorem reconstructedSquare_halfOpen_iff (G : Network V E) (D : Network U E)
    (p : V → ℝ) (q : U → ℝ) (h : D.current q = G.current p)
    (e : {e : E // G.current p e ≠ 0}) (z : ℝ × ℝ) :
    z ∈ (reconstructedSquare G D p q e).halfOpen ↔ G.HalfOpenContains D p q z.1 z.2 e.val := by
  change (reconstructedSquare G D p q e).x ≤ z.1 ∧
    z.1 < (reconstructedSquare G D p q e).x + (reconstructedSquare G D p q e).side ∧
    (reconstructedSquare G D p q e).y ≤ z.2 ∧
    z.2 < (reconstructedSquare G D p q e).y + (reconstructedSquare G D p q e).side ↔ _
  rw [reconstructedSquare_x_end G D p q h e, reconstructedSquare_y_end G D p q e]
  change (min (q (D.tail e.val)) (q (D.head e.val)) ≤ z.1 ∧
    z.1 < max (q (D.tail e.val)) (q (D.head e.val)) ∧
    min (p (G.tail e.val)) (p (G.head e.val)) ≤ z.2 ∧
    z.2 < max (p (G.tail e.val)) (p (G.head e.val))) ↔
    (min (p (G.tail e.val)) (p (G.head e.val)) ≤ z.2 ∧
    z.2 < max (p (G.tail e.val)) (p (G.head e.val)) ∧
    min (q (D.tail e.val)) (q (D.head e.val)) ≤ z.1 ∧
    z.1 < max (q (D.tail e.val)) (q (D.head e.val)))
  tauto

variable [Fintype V] [Fintype U] [Fintype E]

/-- Reconstruction only needs orthogonal completions and compatible potentials.
The indexing equivalence omits zero-current edges but preserves all active indices. -/
noncomputable def reconstructedTiling (G : Network V E) (D : Network U E)
    (t b : V) (r l : U)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (p : V → ℝ) (q : U → ℝ) (h : D.current q = G.current p)
    (W H : ℝ) (hW : 0 < W) (hH : 0 < H)
    (ht : p t = H) (hb : p b = 0) (hr : q r = W) (hl : q l = 0)
    {n : ℕ} (f : Fin n ≃ {e : E // G.current p e ≠ 0}) : Tiling W H n := by
  have hc (z : ℝ × ℝ) : G.halfOpenCount D p q z.1 z.2 =
      (if 0 ≤ z.1 ∧ z.1 < W ∧ 0 ≤ z.2 ∧ z.2 < H then 1 else 0) :=
    G.halfOpenCount_eq D t b r l ho p q h H W hH.le hW.le ht hb hr hl z.1 z.2
  apply Tiling.ofHalfOpen (fun i => reconstructedSquare G D p q (f i)) hW hH
  · intro z i hi
    have hi' := (reconstructedSquare_halfOpen_iff G D p q h (f i) z).mp hi
    obtain ⟨hx, hx', hy, hy'⟩ :=
      G.halfOpenContains_inside_of_count D p q W H z.1 z.2 (f i).val (hc z) hi'
    exact ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
  · intro z hz
    have hz' : 0 ≤ z.1 ∧ z.1 < W ∧ 0 ≤ z.2 ∧ z.2 < H := ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
    have h1 : G.halfOpenCount D p q z.1 z.2 = 1 := by rw [hc z, ite_eq_left hz']
    obtain ⟨e, he, _⟩ := G.existsUnique_halfOpenContains_of_count_one D p q z.1 z.2 h1
    have hn : G.current p e ≠ 0 := fun hzero =>
      G.not_halfOpenContains_of_current_zero D p q z.1 z.2 e hzero he
    let a : {e : E // G.current p e ≠ 0} := ⟨e, hn⟩
    refine ⟨f.symm a, ?_⟩
    rw [f.apply_symm_apply]
    exact (reconstructedSquare_halfOpen_iff G D p q h a z).mpr he
  · intro z i j hi hj
    have hi' := (reconstructedSquare_halfOpen_iff G D p q h (f i) z).mp hi
    have hj' := (reconstructedSquare_halfOpen_iff G D p q h (f j) z).mp hj
    have hz := G.halfOpenContains_inside_of_count D p q W H z.1 z.2 (f i).val (hc z) hi'
    have h1 : G.halfOpenCount D p q z.1 z.2 = 1 := by rw [hc z, ite_eq_left hz]
    obtain ⟨e, _, he⟩ := G.existsUnique_halfOpenContains_of_count_one D p q z.1 z.2 h1
    apply f.injective
    apply Subtype.ext
    exact (he _ hi').trans (he _ hj').symm

/-- Perfectness is injectivity of absolute currents on the active edge type. -/
theorem reconstructedTiling_isPerfect_iff (G : Network V E) (D : Network U E)
    (t b : V) (r l : U)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (p : V → ℝ) (q : U → ℝ) (h : D.current q = G.current p)
    (W H : ℝ) (hW : 0 < W) (hH : 0 < H)
    (ht : p t = H) (hb : p b = 0) (hr : q r = W) (hl : q l = 0)
    {n : ℕ} (f : Fin n ≃ {e : E // G.current p e ≠ 0}) :
    (reconstructedTiling G D t b r l ho p q h W H hW hH ht hb hr hl f).IsPerfect ↔
      Function.Injective (fun e : {e : E // G.current p e ≠ 0} => |G.current p e.val|) := by
  change Function.Injective (fun i : Fin n => |G.current p (f i).val|) ↔ _
  constructor
  · intro hi a b hab
    have hh : |G.current p (f (f.symm a)).val| = |G.current p (f (f.symm b)).val| := by
      simpa only [f.apply_symm_apply] using hab
    have he := hi hh
    simpa only [f.apply_symm_apply] using congrArg f he
  · intro hi i j hij
    exact f.injective (hi hij)

/-- Existence of a closed tiling, of height one, from the dual polar data.
The active edges are explicitly in bijection with the reconstructed pieces. -/
theorem exists_tiling_of_polar_dual (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b) (hdne : r ≠ l)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b) (htb : G.Reaches t b)
    (hd : (G.addPolarEdge t b).IsIncidenceDual (D.addPolarEdge l r)) :
    ∃ (p : V → ℝ) (q : U → ℝ), G.IsUnitPotential t b p ∧
      q l = 0 ∧ q r = G.effectiveConductance t b hne hr ∧ D.current q = G.current p ∧
      ∃ (n : ℕ) (T : Tiling (G.effectiveConductance t b hne hr) 1 n)
        (f : Fin n ≃ {e : E // G.current p e ≠ 0}),
        ∀ i, T.tile i = reconstructedSquare G D p q (f i) := by
  classical
  obtain ⟨p, q, hp, hql, hqr, hpos, hc, _, _⟩ :=
    G.exists_polar_common_potentials D t b r l hne hdne hr htb hd
  let : Fintype {e : E // G.current p e ≠ 0} := Fintype.ofFinite _
  let f := (Fintype.equivFin {e : E // G.current p e ≠ 0}).symm
  have hw : 0 < G.effectiveConductance t b hne hr := by rw [← hqr]; exact hpos
  let T := reconstructedTiling G D t b r l hd.1 p q hc _ 1 hw (by norm_num) hp.1 hp.2.1 hqr hql f
  refine ⟨p, q, hp, hql, hqr, hc, _, T, f, ?_⟩
  intro i
  rfl

#print axioms reconstructedSquare
#print axioms reconstructedSquare_x_end
#print axioms reconstructedSquare_y_end
#print axioms reconstructedSquare_halfOpen_iff
#print axioms reconstructedTiling
#print axioms reconstructedTiling_isPerfect_iff
#print axioms exists_tiling_of_polar_dual
end Theorie.Pavages
