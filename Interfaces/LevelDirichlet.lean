import Interfaces.LevelNetwork
import Reseaux.Dirichlet

namespace Theorie.Pavages

open Theorie.Reseaux

variable {W H : ℝ} {n : ℕ}

/-- Every level except the bottom has an edge directed downwards. -/
theorem Tiling.levelNetwork_exists_tail (T : Tiling W H n) (v : T.Level)
    (hv : v ≠ T.bottomLevel) : ∃ i : Fin n, T.levelNetwork.tail i = v := by
  classical
  have h0 : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  have hb := T.level_bounds v
  have hp : 0 < v.val := lt_of_le_of_ne hb.1 (Ne.symm h0)
  have hc (i : Fin n) : 0 < T.levelNetwork.current (Tiling.levelPotential (T := T)) i := by
    rw [T.levelNetwork_current]
    exact (T.tile i).side_pos
  by_cases hH : v.val = H
  · have he : v = T.topLevel := Subtype.ext hH
    have hd : 0 < T.levelNetwork.divergence (Tiling.levelPotential (T := T)) v := by
      rw [he, T.levelNetwork_top]
      exact T.width_pos
    exact T.levelNetwork.exists_tail_of_flux _ v hc hd.le (Or.inr hd)
  · have hd := T.levelNetwork_kirchhoff v hp (lt_of_le_of_ne hb.2 hH)
    have hm := v.property
    simp only [Tiling.levelSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hm
    rcases hm with he | he | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact (h0 he).elim
    · exact (hH he).elim
    · have he : T.levelNetwork.head i = v := Subtype.ext hi
      exact T.levelNetwork.exists_tail_of_flux _ v hc (le_of_eq hd.symm) (Or.inl ⟨i, he⟩)
    · exact ⟨i, Subtype.ext hi⟩

/-- Every vertex has a directed path to the bottom, proved by finite descent. -/
theorem Tiling.levelNetwork_directed_to_bottom (T : Tiling W H n) (v : T.Level) :
    Relation.ReflTransGen T.levelNetwork.Step v T.bottomLevel := by
  classical
  by_contra hv
  let S : Finset T.Level := Finset.univ.filter
    (fun a => ¬ Relation.ReflTransGen T.levelNetwork.Step a T.bottomLevel)
  have hvS : v ∈ S := by simp [S, hv]
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S (fun a => a.val) ⟨v, hvS⟩
  have hbad : ¬ Relation.ReflTransGen T.levelNetwork.Step a T.bottomLevel :=
    (Finset.mem_filter.mp ha).2
  have ha0 : a ≠ T.bottomLevel := by
    intro h
    apply hbad
    rw [h]
  obtain ⟨i, hi⟩ := T.levelNetwork_exists_tail a ha0
  let b := T.levelNetwork.head i
  have hlt : b.val < a.val := by
    have he := congrArg Subtype.val hi
    change (T.tile i).y + (T.tile i).side = a.val at he
    change (T.tile i).y < a.val
    linarith [(T.tile i).side_pos]
  have hgood : Relation.ReflTransGen T.levelNetwork.Step b T.bottomLevel := by
    by_contra hb
    have hbS : b ∈ S := by simp [S, hb]
    exact (not_lt_of_ge (hmin b hbS)) hlt
  exact hbad (Relation.ReflTransGen.head ⟨i, hi, rfl⟩ hgood)

/-- All vertices are in the same undirected component as the bottom. -/
theorem Tiling.levelNetwork_reaches_bottom (T : Tiling W H n) (v : T.Level) :
    T.levelNetwork.Reaches v T.bottomLevel := by
  change Relation.ReflTransGen T.levelNetwork.Adj v T.bottomLevel
  have h := T.levelNetwork_directed_to_bottom v
  refine h.head_induction_on Relation.ReflTransGen.refl ?_
  intro x y hxy _ ih
  exact Relation.ReflTransGen.head (Or.inl hxy) ih

/-- Boundary potentials and interior divergences determine the potential. -/
theorem Tiling.levelNetwork_dirichlet_unique (T : Tiling W H n)
    (u w : T.Level → ℝ)
    (h0 : u T.bottomLevel = w T.bottomLevel)
    (hH : u T.topLevel = w T.topLevel)
    (hd : ∀ v : T.Level, v ≠ T.bottomLevel → v ≠ T.topLevel →
      T.levelNetwork.divergence u v = T.levelNetwork.divergence w v) : u = w := by
  classical
  apply T.levelNetwork.dirichlet_unique ({T.bottomLevel, T.topLevel} : Set T.Level) u w
  · intro v
    exact ⟨T.bottomLevel, by simp, T.levelNetwork_reaches_bottom v⟩
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h
    · rwa [h]
    · rwa [h]
  · intro v hv
    apply hd v
    · intro h
      apply hv
      simp [h]
    · intro h
      apply hv
      simp [h]

/-- The geometric height is the unique harmonic potential with values 0,H
    at the bottom and top. -/
theorem Tiling.levelPotential_unique (T : Tiling W H n) (u : T.Level → ℝ)
    (h0 : u T.bottomLevel = 0) (hH : u T.topLevel = H)
    (hd : ∀ v : T.Level, 0 < v.val → v.val < H →
      T.levelNetwork.divergence u v = 0) :
    u = Tiling.levelPotential (T := T) := by
  apply T.levelNetwork_dirichlet_unique u (Tiling.levelPotential (T := T)) h0 hH
  intro v hv0 hvH
  have hb := T.level_bounds v
  have hne0 : v.val ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hneH : v.val ≠ H := fun h => hvH (Subtype.ext h)
  have hp := lt_of_le_of_ne hb.1 (Ne.symm hne0)
  have ht := lt_of_le_of_ne hb.2 hneH
  rw [hd v hp ht, T.levelNetwork_kirchhoff v hp ht]

#print axioms Tiling.levelNetwork_exists_tail
#print axioms Tiling.levelNetwork_directed_to_bottom
#print axioms Tiling.levelNetwork_reaches_bottom
#print axioms Tiling.levelNetwork_dirichlet_unique
#print axioms Tiling.levelPotential_unique

end Theorie.Pavages
