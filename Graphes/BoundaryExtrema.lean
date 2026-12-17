import Graphes.VertexSeparators
import Mathlib.Data.Set.Finite.Lemmas

/-! # Extreme values on the external boundary of a finite vertex set -/
namespace Theorie.Reseaux

variable {V L : Type*} [LinearOrder L] (G : SimpleGraph V)

/-- A finite nonempty set whose vertices have higher and lower neighbors has
external neighbors strictly above and below all its vertices. -/
theorem exists_boundary_extrema (f : V → L) (C : Set V)
    (hf : C.Finite) (hn : C.Nonempty)
    (hdown : ∀ c ∈ C, ∃ d, G.Adj c d ∧ f d < f c)
    (hup : ∀ c ∈ C, ∃ d, G.Adj c d ∧ f c < f d) :
    ∃ a b, a ∈ vertexBoundary G C ∧ b ∈ vertexBoundary G C ∧
      (∀ c ∈ C, f a < f c ∧ f c < f b) := by
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image C f hf hn
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image C f hf hn
  obtain ⟨a, ha, hal⟩ := hdown x hx
  obtain ⟨b, hb, hbl⟩ := hup y hy
  have haC : a ∉ C := fun h => (not_lt_of_ge (hmin a h)) hal
  have hbC : b ∉ C := fun h => (not_lt_of_ge (hmax b h)) hbl
  exact ⟨a, b, (mem_vertexBoundary G).mpr ⟨haC, x, hx, ha⟩,
    (mem_vertexBoundary G).mpr ⟨hbC, y, hy, hb⟩,
    fun c hc => ⟨lt_of_lt_of_le hal (hmin c hc), lt_of_le_of_lt (hmax c hc) hbl⟩⟩

/-- A boundary contained in at most two vertices must consist of the two
extreme neighbors, and the prescribed set contains no surplus vertex. -/
theorem boundary_eq_pair_of_card_le_two (f : V → L) (C : Set V)
    (hf : C.Finite) (hn : C.Nonempty)
    (hdown : ∀ c ∈ C, ∃ d, G.Adj c d ∧ f d < f c)
    (hup : ∀ c ∈ C, ∃ d, G.Adj c d ∧ f c < f d)
    (S : Finset V) (hS : S.card ≤ 2) (hB : vertexBoundary G C ⊆ (S : Set V)) :
    ∃ a b, f a < f b ∧ vertexBoundary G C = ({a, b} : Set V) ∧
      (S : Set V) = ({a, b} : Set V) ∧
      (∀ c ∈ C, f a < f c ∧ f c < f b) := by
  classical
  obtain ⟨a, b, ha, hb, hbounds⟩ := exists_boundary_extrema G f C hf hn hdown hup
  obtain ⟨c, hc⟩ := hn
  have hab : f a < f b := lt_trans (hbounds c hc).1 (hbounds c hc).2
  have hne : a ≠ b := fun he => (ne_of_lt hab) (congrArg f he)
  have hsub : ({a, b} : Finset V) ⊆ S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hB ha
    · exact hB hb
  have hcard : ({a, b} : Finset V).card = 2 := by simp [hne]
  have heq : ({a, b} : Finset V) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hS)
  have hset : (S : Set V) = ({a, b} : Set V) := by
    rw [← heq]
    simp
  refine ⟨a, b, hab, ?_, hset, hbounds⟩
  apply Set.Subset.antisymm
  · rw [← hset]
    exact hB
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb

end Theorie.Reseaux

#print axioms Theorie.Reseaux.exists_boundary_extrema
#print axioms Theorie.Reseaux.boundary_eq_pair_of_card_le_two
