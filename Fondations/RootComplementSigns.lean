import Fondations.SignedComplementaryMinors

/-! # Root complement cardinalities and deleted-position signs -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E R : Type*}
/-- The complement cardinality of a root set in a numbered vertex type. -/
theorem rootComplement_card_fin {n : ℕ} (P : Finset (Fin n)) :
    Pᶜ.card = n - P.card := by
  rw [Finset.card_compl, Fintype.card_fin]

/-- Equal root cardinalities imply equal complementary cardinalities. -/
theorem rootComplement_card_eq {n : ℕ} (P Q : Finset (Fin n))
    (hc : Q.card = P.card) : Qᶜ.card = Pᶜ.card := by
  rw [rootComplement_card_fin, rootComplement_card_fin, hc]

/-- The interior and root cardinalities recover the total vertex cardinality. -/
theorem rootComplement_card_add {n : ℕ} (P : Finset (Fin n)) :
    Pᶜ.card + P.card = n := by
  rw [rootComplement_card_fin]
  have hp : P.card ≤ n := by
    simpa only [Fintype.card_fin] using (Finset.card_le_univ P)
  omega

#print axioms rootComplement_card_fin
#print axioms rootComplement_card_eq
#print axioms rootComplement_card_add
/-- The deleted-position sign of a principal minor is positive. -/
theorem deletedPositionSign_self {n : ℕ} (P : Finset (Fin n)) :
    deletedPositionSign P P = 1 := by
  unfold deletedPositionSign
  rw [pow_add, ← pow_two, negOne_pow_sq_eq_one]

/-- The principal deleted-position sign remains one in every commutative ring. -/
theorem deletedPositionSign_self_ring
    [CommRing R] {n : ℕ} (P : Finset (Fin n)) :
    (deletedPositionSign P P : R) = 1 := by
  rw [deletedPositionSign_self, Int.cast_one]

#print axioms deletedPositionSign_self
#print axioms deletedPositionSign_self_ring
/-- The deleted-position sign is its own inverse over every commutative ring. -/
theorem deletedPositionSign_sq_ring
    [CommRing R] {n : ℕ} (P Q : Finset (Fin n)) :
    (deletedPositionSign P Q : R) ^ 2 = 1 := by
  rw [← Int.cast_pow, deletedPositionSign_sq, Int.cast_one]

#print axioms deletedPositionSign_sq_ring

end Theorie.Reseaux
