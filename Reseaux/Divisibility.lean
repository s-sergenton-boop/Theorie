import Reseaux.Dirichlet

/-! # Integer multiples of potentials along directed paths -/
namespace Theorie.Reseaux

variable {V E : Type*}

/-- If all edge currents are integer multiples of `d`, this property
    propagates backwards from the endpoint of a directed path. -/
theorem Network.potential_multiple_of_directed_path
    (G : Network V E) (u : V → ℝ) (d : ℝ)
    (he : ∀ e : E, ∃ k : ℤ, G.current u e = d * (k : ℝ))
    {a b : V} (h : Relation.ReflTransGen G.Step a b)
    (hb : ∃ k : ℤ, u b = d * (k : ℝ)) :
    ∃ k : ℤ, u a = d * (k : ℝ) := by
  refine h.head_induction_on hb ?_
  intro x y hxy _ ih
  obtain ⟨e, hx, hy⟩ := hxy
  obtain ⟨k, hk⟩ := he e
  obtain ⟨z, hz⟩ := ih
  unfold Network.current at hk
  rw [hx, hy] at hk
  refine ⟨k + z, ?_⟩
  rw [Int.cast_add, mul_add]
  linarith

#print axioms Network.potential_multiple_of_directed_path

end Theorie.Reseaux
