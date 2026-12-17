import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Fondations.IntersectionGraph

/-! # Closed horizontal segments in the real plane

The components are those of the intersection graph on the index type.
See THEOREMES.md, 034 and 035.
-/

namespace Theorie.Topologie
open Set

/-- A nonempty compact connected planar set with finitely many heights is a
closed horizontal segment, possibly a point. -/
theorem horizontal_of_finite_heights {C : Set (ℝ × ℝ)}
    (hc : IsConnected C) (hk : IsCompact C)
    (hf : (Prod.snd '' C).Finite) :
    ∃ a b h : ℝ, a ≤ b ∧ C = Icc a b ×ˢ ({h} : Set ℝ) := by
  obtain ⟨p, hp⟩ := hc.nonempty
  have hv : (Prod.snd '' C).Subsingleton :=
    (hc.image Prod.snd continuous_snd.continuousOn).isPreconnected.isDiscrete_iff_subsingleton.mp
      hf.isDiscrete
  have height (q : ℝ × ℝ) (hq : q ∈ C) : q.2 = p.2 :=
    hv (mem_image_of_mem Prod.snd hq) (mem_image_of_mem Prod.snd hp)
  have hx := hk.image continuous_fst
  have hi := eq_Icc_csInf_csSup_of_connected_bdd_closed
    (hc.image Prod.fst continuous_fst.continuousOn) hx.bddBelow hx.bddAbove hx.isClosed
  have hp' := mem_image_of_mem Prod.fst hp
  rw [hi] at hp'
  refine ⟨_, _, p.2, hp'.1.trans hp'.2, ?_⟩
  ext q
  change q ∈ C ↔ q.1 ∈ Icc (sInf (Prod.fst '' C)) (sSup (Prod.fst '' C)) ∧ q.2 = p.2
  rw [← hi]
  constructor
  · intro hq
    exact ⟨mem_image_of_mem Prod.fst hq, height q hq⟩
  · rintro ⟨⟨r, hr, hrx⟩, hqy⟩
    have he : r = q := Prod.ext hrx ((height r hr).trans hqy.symm)
    exact he ▸ hr

/-- Each component of a finite family of nonempty closed horizontal segments
has a closed horizontal segment as its union. -/
theorem horizontal_component {ι : Type*} [Finite ι] (l r y : ι → ℝ)
    (hlr : ∀ i, l i ≤ r i)
    (c : (intersectionGraph (fun i => Icc (l i) (r i) ×ˢ ({y i} : Set ℝ))).ConnectedComponent) :
    ∃ a b h : ℝ, a ≤ b ∧
      componentUnion (fun i => Icc (l i) (r i) ×ˢ ({y i} : Set ℝ)) c =
        Icc a b ×ˢ ({h} : Set ℝ) := by
  let S : ι → Set (ℝ × ℝ) := fun i => Icc (l i) (r i) ×ˢ ({y i} : Set ℝ)
  change ∃ a b h : ℝ, a ≤ b ∧ componentUnion S c = Icc a b ×ˢ ({h} : Set ℝ)
  apply horizontal_of_finite_heights
  · exact componentUnion_isConnected S
      (fun i => (isConnected_Icc (hlr i)).prod isConnected_singleton) c
  · change IsCompact (⋃ i : c.supp, S i.val)
    exact isCompact_iUnion (fun i : c.supp =>
      (show IsCompact (S i.val) from isCompact_Icc.prod isCompact_singleton))
  · apply (Set.finite_range y).subset
    rintro z ⟨q, hq, rfl⟩
    obtain ⟨i, _, hi⟩ := (mem_componentUnion S c q).mp hq
    have hy : q.2 = y i := hi.2
    exact ⟨i, hy.symm⟩

#print axioms horizontal_of_finite_heights
#print axioms horizontal_component

end Theorie.Topologie
