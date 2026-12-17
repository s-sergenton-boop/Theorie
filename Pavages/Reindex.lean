import Pavages.Primitive

/-! # Reindexing finite families of tiles -/
namespace Theorie.Pavages

variable {W H : ℝ} {m n : ℕ}

/-- Relabelling the squares along an equivalence of index types. -/
def Tiling.reindex (T : Tiling W H n) (e : Fin m ≃ Fin n) : Tiling W H m where
  width_pos := T.width_pos
  height_pos := T.height_pos
  tile := fun i => T.tile (e i)
  interiors_disjoint := by
    intro i j hij
    exact T.interiors_disjoint (e i) (e j) (fun h => hij (e.injective h))
  cover := by
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := (T.cover p).mp hp
      exact ⟨e.symm i, by simpa only [e.apply_symm_apply] using hi⟩
    · rintro ⟨i, hi⟩
      exact (T.cover p).mpr ⟨e i, hi⟩

/-- The new tile at an index is the old tile at its image. -/
@[simp] theorem Tiling.reindex_tile (T : Tiling W H n) (e : Fin m ≃ Fin n)
    (i : Fin m) : (T.reindex e).tile i = T.tile (e i) := rfl

/-- Relabelling preserves perfection in both directions. -/
theorem Tiling.reindex_isPerfect_iff (T : Tiling W H n) (e : Fin m ≃ Fin n) :
    (T.reindex e).IsPerfect ↔ T.IsPerfect := by
  constructor
  · intro h i j hij
    have hh : ((T.reindex e).tile (e.symm i)).side =
        ((T.reindex e).tile (e.symm j)).side := by
      simpa only [Tiling.reindex_tile, e.apply_symm_apply] using hij
    have he : e.symm i = e.symm j := h hh
    exact e.symm.injective he
  · intro h i j hij
    apply e.injective
    exact h (show (T.tile (e i)).side = (T.tile (e j)).side from hij)

/-- The gcd of a finite natural family is invariant under reindexing. -/
theorem gcd_univ_reindex (e : Fin m ≃ Fin n) (a : Fin n → ℕ) :
    Finset.univ.gcd (fun i => a (e i)) = Finset.univ.gcd a := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro j _
    have h := Finset.gcd_dvd (s := Finset.univ) (f := fun i : Fin m => a (e i))
      (Finset.mem_univ (e.symm j))
    simpa only [e.apply_symm_apply] using h
  · apply Finset.dvd_gcd
    intro i _
    exact Finset.gcd_dvd (Finset.mem_univ (e i))

/-- Primitivity is preserved under relabelling. -/
theorem Tiling.reindex_isPrimitive_iff (T : Tiling W H n) (e : Fin m ≃ Fin n) :
    (T.reindex e).IsPrimitive ↔ T.IsPrimitive := by
  constructor
  · rintro ⟨a, ha, hg⟩
    refine ⟨fun i => a (e.symm i), ?_, ?_⟩
    · intro i
      simpa only [Tiling.reindex_tile, e.apply_symm_apply] using ha (e.symm i)
    · rw [gcd_univ_reindex e.symm a, hg]
  · rintro ⟨a, ha, hg⟩
    refine ⟨fun i => a (e i), fun i => ha (e i), ?_⟩
    rw [gcd_univ_reindex e a, hg]

/-- Integrality is preserved under relabelling. -/
theorem Tiling.reindex_isIntegral_iff (T : Tiling W H n) (e : Fin m ≃ Fin n) :
    (T.reindex e).IsIntegral ↔ T.IsIntegral := by
  rw [(T.reindex e).isIntegral_iff_sides, T.isIntegral_iff_sides]
  constructor
  · intro h i
    obtain ⟨z, hz⟩ := h (e.symm i)
    exact ⟨z, by simpa only [Tiling.reindex_tile, e.apply_symm_apply] using hz⟩
  · intro h i
    exact h (e i)

#print axioms Tiling.reindex
#print axioms Tiling.reindex_tile
#print axioms Tiling.reindex_isPerfect_iff
#print axioms gcd_univ_reindex
#print axioms Tiling.reindex_isPrimitive_iff
#print axioms Tiling.reindex_isIntegral_iff

end Theorie.Pavages
