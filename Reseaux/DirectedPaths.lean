import Reseaux.Dirichlet

/-! # Directed accessibility by strict potential descent -/
namespace Theorie.Reseaux.Network
open Relation
variable {V E : Type*} (G : Network V E)

/-- A minimum among the vertices reachable from v has to be the sink. -/
theorem directed_to_sink [Finite V] (u : V → ℝ) (s : V)
    (hp : ∀ e, 0 < G.current u e)
    (hout : ∀ a, a ≠ s → ∃ e, G.tail e = a) (v : V) :
    ReflTransGen G.Step v s := by
  classical
  let _ := Fintype.ofFinite V
  let S := Finset.univ.filter (fun a => ReflTransGen G.Step v a)
  have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S u ⟨v, hv⟩
  have h : ReflTransGen G.Step v a := (Finset.mem_filter.mp ha).2
  by_cases he : a = s
  · subst a
    exact h
  obtain ⟨e, heq⟩ := hout a he
  have hb : G.head e ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.tail ⟨e, heq, rfl⟩⟩
  have hl := sub_pos.mp (show 0 < u (G.tail e) - u (G.head e) from hp e)
  rw [heq] at hl
  exact False.elim ((not_lt_of_ge (hmin _ hb)) hl)

/-- A maximum among the vertices from which v is reachable is the source. -/
theorem directed_from_source [Finite V] (u : V → ℝ) (s : V)
    (hp : ∀ e, 0 < G.current u e)
    (hin : ∀ a, a ≠ s → ∃ e, G.head e = a) (v : V) :
    ReflTransGen G.Step s v := by
  classical
  let _ := Fintype.ofFinite V
  let S := Finset.univ.filter (fun a => ReflTransGen G.Step a v)
  have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S u ⟨v, hv⟩
  have h : ReflTransGen G.Step a v := (Finset.mem_filter.mp ha).2
  by_cases he : a = s
  · subst a
    exact h
  obtain ⟨e, heq⟩ := hin a he
  have hb : G.tail e ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ReflTransGen.head ⟨e, rfl, heq⟩ h⟩
  have hl := sub_pos.mp (show 0 < u (G.tail e) - u (G.head e) from hp e)
  rw [heq] at hl
  exact False.elim ((not_lt_of_ge (hmax _ hb)) hl)

/-- Two directed paths ending at the same vertex give an undirected walk. -/
theorem reaches_of_common_sink {a b s : V}
    (ha : ReflTransGen G.Step a s) (hb : ReflTransGen G.Step b s) :
    G.Reaches a b := by
  have h₁ : ReflTransGen G.Adj a s := by
    refine ha.head_induction_on ReflTransGen.refl ?_
    intro x y hxy _ ih
    exact ReflTransGen.head (Or.inl hxy) ih
  have h₂ : ReflTransGen G.Adj s b := by
    refine hb.head_induction_on ReflTransGen.refl ?_
    intro x y hxy _ ih
    exact ReflTransGen.tail ih (Or.inr hxy)
  exact h₁.trans h₂

end Theorie.Reseaux.Network

#print axioms Theorie.Reseaux.Network.directed_to_sink
#print axioms Theorie.Reseaux.Network.directed_from_source
#print axioms Theorie.Reseaux.Network.reaches_of_common_sink
