import Graphes.RotationMaps

/-! # Exact finite orbit labelling certificates
A section and a forward path from each representative certify the full fibres,
not merely invariance of the labels. -/

namespace Theorie.Reseaux.PermutationOrbits

variable {A B : Type*}

/-- Forward iteration, with the exponent kept computational. -/
def forward (s : Equiv.Perm A) : ℕ → A → A
  | 0, a => a
  | k+1, a => s (forward s k a)

theorem forward_eq_pow (s : Equiv.Perm A) (k : ℕ) (a : A) :
    forward s k a = (s ^ k) a := by
  induction k with
  | zero => simp [forward]
  | succ k ih => rw [forward, ih, pow_succ', Equiv.Perm.mul_apply]

theorem forward_sameCycle (s : Equiv.Perm A) (k : ℕ) (a : A) :
    s.SameCycle a (forward s k a) := by
  rw [forward_eq_pow]
  exact (Equiv.Perm.SameCycle.refl s a).pow_right

theorem forward_invariant (s : Equiv.Perm A) (f : A → B)
    (h : ∀ a, f (s a) = f a) (k : ℕ) (a : A) :
    f (forward s k a) = f a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [forward, h, ih]

theorem invariant_of_sameCycle [Finite A] (s : Equiv.Perm A) (f : A → B)
    (h : ∀ a, f (s a) = f a) {a b : A} (hab : s.SameCycle a b) : f a = f b := by
  obtain ⟨k, hk⟩ := hab.exists_nat_pow_eq
  rw [← hk, ← forward_eq_pow]
  exact (forward_invariant s f h k a).symm

/-- A representative of every label, with a certified distance to every dart. -/
theorem labels_of_forward [Finite A] (s : Equiv.Perm A) (f : A → B)
    (rep : B → A) (dist : A → ℕ)
    (hs : ∀ a, f (s a) = f a) (hr : ∀ b, f (rep b) = b)
    (hd : ∀ a, forward s (dist a) (rep (f a)) = a) : Labels s f := by
  refine ⟨fun b => ⟨rep b, hr b⟩, ?_⟩
  intro a b
  constructor
  · intro h
    have ha := forward_sameCycle s (dist a) (rep (f a))
    have hb := forward_sameCycle s (dist b) (rep (f b))
    rw [hd a] at ha
    rw [hd b, ← h] at hb
    exact ha.symm.trans hb
  · exact invariant_of_sameCycle s f hs

/-- The representative certificate is also complete, classically, on finite types. -/
theorem labels_iff_exists_forward [Finite A] (s : Equiv.Perm A) (f : A → B) :
    Labels s f ↔ ∃ (rep : B → A) (dist : A → ℕ),
      (∀ a, f (s a) = f a) ∧ (∀ b, f (rep b) = b) ∧
      ∀ a, forward s (dist a) (rep (f a)) = a := by
  classical
  constructor
  · intro h
    let rep : B → A := fun b => Classical.choose (h.1 b)
    have hr (b : B) : f (rep b) = b := Classical.choose_spec (h.1 b)
    have he (a : A) : ∃ k : ℕ, forward s k (rep (f a)) = a := by
      have hc := (h.2 (rep (f a)) a).mp (hr (f a))
      obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
      exact ⟨k, (forward_eq_pow s k (rep (f a))).trans hk⟩
    exact ⟨rep, fun a => Classical.choose (he a), Labels.invariant s h, hr,
      fun a => Classical.choose_spec (he a)⟩
  · rintro ⟨rep, dist, hs, hr, hd⟩
    exact labels_of_forward s f rep dist hs hr hd

#print axioms Theorie.Reseaux.PermutationOrbits.forward
#print axioms Theorie.Reseaux.PermutationOrbits.forward_eq_pow
#print axioms Theorie.Reseaux.PermutationOrbits.forward_sameCycle
#print axioms Theorie.Reseaux.PermutationOrbits.forward_invariant
#print axioms Theorie.Reseaux.PermutationOrbits.invariant_of_sameCycle
#print axioms Theorie.Reseaux.PermutationOrbits.labels_of_forward
#print axioms Theorie.Reseaux.PermutationOrbits.labels_iff_exists_forward

end Theorie.Reseaux.PermutationOrbits
