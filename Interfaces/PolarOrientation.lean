import Reseaux.EdgeReorientation
import Interfaces.PolarRoundTrip

/-! # Independence of reconstructed squares from edge orientation -/
open Theorie.Reseaux
namespace Theorie.Pavages
variable {V U E : Type*}

/-- Active indices correspond by the identity on the underlying edges. -/
def reorientedActiveEquiv (G : Network V E) (m : E → Bool) (p : V → ℝ) :
    {e : E // G.current p e ≠ 0} ≃ {e : E // (G.reorient m).current p e ≠ 0} where
  toFun e := ⟨e.val, (G.reorient_active_iff m p e.val).mpr e.property⟩
  invFun e := ⟨e.val, (G.reorient_active_iff m p e.val).mp e.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem reconstructedSquare_reorient (G : Network V E) (D : Network U E)
    (m k : E → Bool) (p : V → ℝ) (q : U → ℝ) (e : {e : E // G.current p e ≠ 0}) :
    reconstructedSquare (G.reorient m) (D.reorient k) p q (reorientedActiveEquiv G m p e) =
      reconstructedSquare G D p q e := by
  apply square_eq_of_coordinates
  · change min (q ((D.reorient k).tail e.val)) (q ((D.reorient k).head e.val)) =
      min (q (D.tail e.val)) (q (D.head e.val))
    cases h : k e.val <;> simp [Network.reorient, h, min_comm]
  · change min (p ((G.reorient m).tail e.val)) (p ((G.reorient m).head e.val)) =
      min (p (G.tail e.val)) (p (G.head e.val))
    cases h : m e.val <;> simp [Network.reorient, h, min_comm]
  · exact G.reorient_abs_current m p e.val

variable [Fintype V] [Fintype U] [Fintype E]

omit [Fintype V] [Fintype U] in
/-- Joint orientation changes preserve the completed polar orthogonality. -/
theorem polarOrthogonal_reorient (G : Network V E) (D : Network U E) (m : E → Bool)
    (t b : V) (r l : U)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r)) :
    ((G.reorient m).addPolarEdge t b).IncidenceOrthogonal ((D.reorient m).addPolarEdge l r) := by
  rw [G.reorient_addPolarEdge, D.reorient_addPolarEdge]
  exact ((G.addPolarEdge t b).reorient_orthogonal_iff (D.addPolarEdge l r) _).mpr ho

/-- For a common orientation mask, all pieces of the reconstructed tiling
remain unchanged with the canonical transport of active indices. -/
theorem reconstructedTiling_reorient (G : Network V E) (D : Network U E) (m : E → Bool)
    (t b : V) (r l : U)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (p : V → ℝ) (q : U → ℝ) (hc : D.current q = G.current p)
    (W H : ℝ) (hW : 0 < W) (hH : 0 < H)
    (ht : p t = H) (hb : p b = 0) (hr : q r = W) (hl : q l = 0)
    {n : ℕ} (f : Fin n ≃ {e : E // G.current p e ≠ 0}) (i : Fin n) :
    (reconstructedTiling (G.reorient m) (D.reorient m) t b r l
      (polarOrthogonal_reorient G D m t b r l ho) p q
      ((G.reorient_common_currents D m p q).mpr hc) W H hW hH ht hb hr hl
      (f.trans (reorientedActiveEquiv G m p))).tile i =
      (reconstructedTiling G D t b r l ho p q hc W H hW hH ht hb hr hl f).tile i := by
  change reconstructedSquare (G.reorient m) (D.reorient m) p q (reorientedActiveEquiv G m p (f i)) =
    reconstructedSquare G D p q (f i)
  exact reconstructedSquare_reorient G D m m p q (f i)

end Theorie.Pavages

#print axioms Theorie.Pavages.reorientedActiveEquiv
#print axioms Theorie.Pavages.reconstructedSquare_reorient
#print axioms Theorie.Pavages.polarOrthogonal_reorient
#print axioms Theorie.Pavages.reconstructedTiling_reorient
