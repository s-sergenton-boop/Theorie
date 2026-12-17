import Interfaces.PolarRoundTrip
import Pavages.Scaling

/-! # Exact algebraic existence criterion at fixed dimensions and order
Only active edges count as pieces. In the existential characterization
one can choose a pair with exactly n indexed edges and no zero currents,
using the geometric duality construction for the forward implication. -/
open Theorie.Reseaux
namespace Theorie.Pavages

variable {V U E : Type*} [Fintype V] [Fintype U] [Fintype E]

/-- The order and side lengths are certified with a prescribed active-edge equivalence. -/
theorem exists_perfect_tiling_of_polar_currents (G : Network V E) (D : Network U E)
    (t b : V) (r l : U)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (p : V → ℝ) (q : U → ℝ) (hc : D.current q = G.current p)
    (W H : ℝ) (hW : 0 < W) (hH : 0 < H)
    (ht : p t = H) (hb : p b = 0) (hr : q r = W) (hl : q l = 0)
    {n : ℕ} (f : Fin n ≃ {e : E // G.current p e ≠ 0})
    (hi : Function.Injective (fun e : {e : E // G.current p e ≠ 0} => |G.current p e.val|)) :
    ∃ T : Tiling W H n, T.IsPerfect ∧ ∀ i, (T.tile i).side = |G.current p (f i).val| := by
  let T := reconstructedTiling G D t b r l ho p q hc W H hW hH ht hb hr hl f
  refine ⟨T, ?_, ?_⟩
  · exact (reconstructedTiling_isPerfect_iff G D t b r l ho p q hc W H hW hH ht hb hr hl f).mpr hi
  · intro i; rfl

/-- Electrical duality gives a perfect normalized tiling when active magnitudes differ. -/
theorem exists_perfect_tiling_of_unit_polar (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b) (htb : G.Reaches t b)
    (hd : (G.addPolarEdge t b).IsIncidenceDual (D.addPolarEdge l r))
    (p : V → ℝ) (hp : G.IsUnitPotential t b p)
    {n : ℕ} (f : Fin n ≃ {e : E // G.current p e ≠ 0})
    (hi : Function.Injective (fun e : {e : E // G.current p e ≠ 0} => |G.current p e.val|)) :
    ∃ T : Tiling (G.effectiveConductance t b hne hr) 1 n,
      T.IsPerfect ∧ ∀ i, (T.tile i).side = |G.current p (f i).val| := by
  obtain ⟨q, hql, hqr, hc⟩ := G.exists_common_potential_of_unitPotential D t b r l hne p hp hd
  have hw := G.effectiveConductance_pos t b hne hr htb
  have hq : q r = G.effectiveConductance t b hne hr :=
    hqr.trans (G.effectiveConductance_eq_of_unitPotential t b hne hr p hp).symm
  exact exists_perfect_tiling_of_polar_currents G D t b r l hd.1 p q hc _ 1 hw
    (by norm_num) hp.1 hp.2.1 hq hql f hi

/-- Rescaling the normalized construction prescribes the actual dimensions. -/
theorem exists_perfect_tiling_of_polar_ratio (G : Network V E) (D : Network U E)
    (t b : V) (r l : U) (hne : t ≠ b)
    (hr : ∀ v : V, G.Reaches v t ∨ G.Reaches v b) (htb : G.Reaches t b)
    (hd : (G.addPolarEdge t b).IsIncidenceDual (D.addPolarEdge l r))
    (p : V → ℝ) (hp : G.IsUnitPotential t b p)
    {n : ℕ} (f : Fin n ≃ {e : E // G.current p e ≠ 0})
    (hi : Function.Injective (fun e : {e : E // G.current p e ≠ 0} => |G.current p e.val|))
    (W H : ℝ) (hH : 0 < H) (hC : G.effectiveConductance t b hne hr = W / H) :
    ∃ T : Tiling W H n, T.IsPerfect := by
  obtain ⟨T, hT, _⟩ := exists_perfect_tiling_of_unit_polar G D t b r l hne hr htb hd p hp f hi
  have hW : G.effectiveConductance t b hne hr * H = W := by
    rw [hC, div_mul_cancel₀ _ hH.ne']
  have he : ∃ S : Tiling (G.effectiveConductance t b hne hr * H) (1 * H) n, S.IsPerfect :=
    ⟨T.scale H hH, (T.scale_isPerfect_iff H hH).mpr hT⟩
  have hwEq := congrArg (fun w : ℝ => ∃ S : Tiling w (1 * H) n, S.IsPerfect) hW
  have hhEq := congrArg (fun h : ℝ => ∃ S : Tiling W h n, S.IsPerfect) (one_mul H)
  exact Eq.mp (hwEq.trans hhEq) he

namespace HorizontalSides
variable {W H : ℝ} {n : ℕ} (T : Tiling W H n)

/-- Normalized geometric currents are exactly the original sides divided by height. -/
theorem split_normalized_current (i : Fin n) :
    (splitNetwork T).current (fun s => splitPotential T s / H) i = (T.tile i).side / H := by
  change splitPotential T ((splitNetwork T).tail i) / H -
    splitPotential T ((splitNetwork T).head i) / H = _
  rw [← sub_div]
  exact congrArg (fun a : ℝ => a / H) (split_current T i)

/-- None of the normalized geometric tile currents vanish. -/
theorem split_normalized_current_pos (i : Fin n) :
    0 < (splitNetwork T).current (fun s => splitPotential T s / H) i := by
  rw [split_normalized_current T i]
  exact div_pos (T.tile i).side_pos T.height_pos

/-- Perfectness is equivalent to injectivity of normalized current magnitudes. -/
theorem split_normalized_abs_current_injective_iff :
    Function.Injective (fun i : Fin n => |(splitNetwork T).current (fun s => splitPotential T s / H) i|) ↔
    T.IsPerfect := by
  constructor
  · intro hi i j hij
    apply hi
    change |(splitNetwork T).current (fun s => splitPotential T s / H) i| =
      |(splitNetwork T).current (fun s => splitPotential T s / H) j|
    rw [abs_of_pos (split_normalized_current_pos T i), abs_of_pos (split_normalized_current_pos T j),
      split_normalized_current T i, split_normalized_current T j]
    exact congrArg (fun a : ℝ => a / H) hij
  · intro h i j hij
    change |(splitNetwork T).current (fun s => splitPotential T s / H) i| =
      |(splitNetwork T).current (fun s => splitPotential T s / H) j| at hij
    rw [abs_of_pos (split_normalized_current_pos T i), abs_of_pos (split_normalized_current_pos T j),
      split_normalized_current T i, split_normalized_current T j] at hij
    apply h
    change (T.tile i).side = (T.tile j).side
    have he := congrArg (fun a : ℝ => a * H) hij
    change (T.tile i).side / H * H = (T.tile j).side / H * H at he
    simpa only [div_mul_cancel₀ _ T.height_pos.ne'] using he

end HorizontalSides

/-- Exact existence criterion: no assumption of a common planar drawing.
Both original networks are connected and the completions are incidence dual.
The existential witness can have exactly n edges, all with nonzero current.
No claim of a bijection of network representations is made. -/
theorem exists_perfect_tiling_iff_polar_networks (W H : ℝ) (n : ℕ) (hH : 0 < H) :
    (∃ T : Tiling W H n, T.IsPerfect) ↔
      ∃ (V U : Type) (fv : Fintype V) (fu : Fintype U)
        (G : Network V (Fin n)) (D : Network U (Fin n)) (t b : V) (r l : U)
        (hne : t ≠ b) (hG : ∀ a c : V, G.Reaches a c),
        letI : Fintype V := fv
        letI : Fintype U := fu
        r ≠ l ∧ (∀ a c : U, D.Reaches a c) ∧
          (G.addPolarEdge t b).IsIncidenceDual (D.addPolarEdge l r) ∧
          G.effectiveConductance t b hne (fun v => Or.inr (hG v b)) = W / H ∧
          ∃ p : V → ℝ, G.IsUnitPotential t b p ∧ (∀ e, G.current p e ≠ 0) ∧
            Function.Injective (fun e : Fin n => |G.current p e|) := by
  classical
  constructor
  · rintro ⟨T, hT⟩
    let : Finite (HorizontalSides.SplitComponent T) := HorizontalSides.finite_splitComponents T
    let : Finite (HorizontalSides.HComponent T.transpose) := HorizontalSides.finite_components T.transpose
    let fv : Fintype (HorizontalSides.SplitComponent T) := Fintype.ofFinite _
    let fu : Fintype (HorizontalSides.HComponent T.transpose) := Fintype.ofFinite _
    let : Fintype (HorizontalSides.SplitComponent T) := fv
    let : Fintype (HorizontalSides.HComponent T.transpose) := fu
    refine ⟨_, _, fv, fu, HorizontalSides.splitNetwork T, HorizontalSides.componentNetwork T.transpose,
      HorizontalSides.splitTop T, HorizontalSides.splitBottom T,
      HorizontalSides.topPole T.transpose, HorizontalSides.bottomPole T.transpose,
      HorizontalSides.splitTop_ne_splitBottom T, HorizontalSides.split_connected T, ?_⟩
    exact ⟨HorizontalSides.topPole_ne_bottomPole T.transpose,
      HorizontalSides.componentNetwork_connected T.transpose, HorizontalSides.completed_geometric_duality T,
      HorizontalSides.split_conductance_eq T, _, HorizontalSides.split_unitPotential T,
      fun e => (HorizontalSides.split_normalized_current_pos T e).ne',
      (HorizontalSides.split_normalized_abs_current_injective_iff T).mpr hT⟩
  · rintro ⟨V, U, fv, fu, G, D, t, b, r, l, hne, hG, hrest⟩
    let : Fintype V := fv
    let : Fintype U := fu
    obtain ⟨_, _, hd, hC, p, hp, hn, hi⟩ := hrest
    let f := allActiveEquiv G p hn
    have hi' : Function.Injective (fun e : {e : Fin n // G.current p e ≠ 0} => |G.current p e.val|) := by
      intro a c h
      exact Subtype.ext (hi h)
    exact exists_perfect_tiling_of_polar_ratio G D t b r l hne (fun v => Or.inr (hG v b))
      (hG t b) hd p hp f hi' W H hH hC

#print axioms exists_perfect_tiling_of_polar_currents
#print axioms exists_perfect_tiling_of_unit_polar
#print axioms exists_perfect_tiling_of_polar_ratio
#print axioms HorizontalSides.split_normalized_current
#print axioms HorizontalSides.split_normalized_current_pos
#print axioms HorizontalSides.split_normalized_abs_current_injective_iff
#print axioms exists_perfect_tiling_iff_polar_networks
end Theorie.Pavages
