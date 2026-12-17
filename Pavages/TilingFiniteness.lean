import Interfaces.PrimitiveBounds
import Pavages.Equivalence

/-! # Finiteness of squared rectangles of fixed order

Bounded natural codes give an injection of indexed primitive tilings.
Primitive normalization gives a surjection onto the existing quotient.
Neither construction requires a canonical representative of a class.
-/

namespace Theorie.Pavages

/-- Indexed primitive tilings with a fixed number of tiles. -/
abbrev PrimitiveTilingsOfOrder (n : ℕ) :=
  {T : (Σ W : ℝ, Σ H : ℝ, Tiling W H n) // T.2.2.IsPrimitive}

/-- The finite space of bounded dimension and tile data. -/
abbrev PrimitiveTilingCode (n : ℕ) :=
  Fin (2 ^ n + 1) × Fin (2 ^ n + 1) ×
    (Fin n → Fin (2 ^ n + 1) × Fin (2 ^ n + 1) × Fin (2 ^ n + 1))

/-- The existing equivalence classes of a fixed order. -/
abbrev TilingClassesOfOrder (n : ℕ) := {q : TilingClass // q.order = n}

/-- A code records exactly the dimensions and all indexed square data. -/
def PrimitiveCodeMatches {n : ℕ} (T : PrimitiveTilingsOfOrder n)
    (c : PrimitiveTilingCode n) : Prop :=
  T.val.1 = (c.1.val : ℝ) ∧ T.val.2.1 = (c.2.1.val : ℝ) ∧
    ∀ i : Fin n,
      (T.val.2.2.tile i).x = ((c.2.2 i).1.val : ℝ) ∧
      (T.val.2.2.tile i).y = ((c.2.2 i).2.1.val : ℝ) ∧
      (T.val.2.2.tile i).side = ((c.2.2 i).2.2.val : ℝ)

/-- Every primitive tiling has a bounded code. -/
theorem exists_primitiveCode {n : ℕ} (T : PrimitiveTilingsOfOrder n) :
    ∃ c : PrimitiveTilingCode n, PrimitiveCodeMatches T c := by
  obtain ⟨w, h, hw, hh, hwu, hhu, ht⟩ :=
    T.val.2.2.exists_bounded_nat_data T.property
  have htiles : ∀ i : Fin n, ∃ d : Fin (2 ^ n + 1) × Fin (2 ^ n + 1) ×
      Fin (2 ^ n + 1),
      (T.val.2.2.tile i).x = (d.1.val : ℝ) ∧
      (T.val.2.2.tile i).y = (d.2.1.val : ℝ) ∧
      (T.val.2.2.tile i).side = (d.2.2.val : ℝ) := by
    intro i
    obtain ⟨x, y, s, hx, hy, hs, hxu, hyu, hsu⟩ := ht i
    exact ⟨⟨⟨x, by omega⟩, ⟨y, by omega⟩, ⟨s, by omega⟩⟩, hx, hy, hs⟩
  choose d hd using htiles
  refine ⟨⟨⟨w, by omega⟩, ⟨h, by omega⟩, d⟩, ?_⟩
  exact ⟨hw, hh, hd⟩

/-- A noncomputable choice of bounded code. -/
noncomputable def primitiveCode {n : ℕ} (T : PrimitiveTilingsOfOrder n) :
    PrimitiveTilingCode n := Classical.choose (exists_primitiveCode T)

/-- The chosen code represents the given tiling. -/
theorem primitiveCode_spec {n : ℕ} (T : PrimitiveTilingsOfOrder n) :
    PrimitiveCodeMatches T (primitiveCode T) :=
  Classical.choose_spec (exists_primitiveCode T)

/-- Equality of bounded codes implies equality of the indexed tilings. -/
theorem primitiveCode_injective (n : ℕ) :
    Function.Injective (@primitiveCode n) := by
  intro T U hcode
  change primitiveCode T = primitiveCode U at hcode
  have hT := primitiveCode_spec T
  have hU := primitiveCode_spec U
  rw [hcode] at hT
  unfold PrimitiveCodeMatches at hT hU
  obtain ⟨hwT, hhT, htT⟩ := hT
  obtain ⟨hwU, hhU, htU⟩ := hU
  have hw : T.val.1 = U.val.1 := hwT.trans hwU.symm
  have hh : T.val.2.1 = U.val.2.1 := hhT.trans hhU.symm
  have htiles : T.val.2.2.tile = U.val.2.2.tile := by
    funext i
    obtain ⟨hxT, hyT, hsT⟩ := htT i
    obtain ⟨hxU, hyU, hsU⟩ := htU i
    have hx := hxT.trans hxU.symm
    have hy := hyT.trans hyU.symm
    have hs := hsT.trans hsU.symm
    have sqeq (s t : Square) (hx : s.x = t.x) (hy : s.y = t.y)
        (hs : s.side = t.side) : s = t := by
      rcases s with ⟨x, y, a, ha⟩
      rcases t with ⟨x', y', a', ha'⟩
      change x = x' at hx
      change y = y' at hy
      change a = a' at hs
      subst x'
      subst y'
      subst a'
      rfl
    exact sqeq _ _ hx hy hs
  apply Subtype.ext
  rcases T with ⟨⟨w, h, t⟩, hp⟩
  rcases U with ⟨⟨w', h', u⟩, hpu⟩
  change w = w' at hw
  change h = h' at hh
  subst w'
  subst h'
  change t.tile = u.tile at htiles
  have htu : t = u := by
    rcases t with ⟨tw, th, tiles, td, tc⟩
    rcases u with ⟨uw, uh, tiles', ud, uc⟩
    change tiles = tiles' at htiles
    subst tiles'
    rfl
  cases htu
  rfl

/-- The indexed primitive tilings of a fixed order form a finite type. -/
theorem finite_primitiveTilingsOfOrder (n : ℕ) :
    Finite (PrimitiveTilingsOfOrder n) :=
  Finite.of_injective (@primitiveCode n) (primitiveCode_injective n)

/-- Send an indexed primitive tiling to its existing equivalence class. -/
def primitiveClassMap (n : ℕ) (T : PrimitiveTilingsOfOrder n) :
    TilingClassesOfOrder n :=
  ⟨TilingClass.of ⟨T.val.1, T.val.2.1, n, T.val.2.2⟩, rfl⟩

/-- Primitive normalization supplies a representative of every fixed-order class. -/
theorem primitiveClassMap_surjective (n : ℕ) :
    Function.Surjective (primitiveClassMap n) := by
  intro q
  obtain ⟨T, hT, hp⟩ := TilingClass.exists_primitive q.val
  have hn : T.order = n := calc
    T.order = (TilingClass.of T).order := rfl
    _ = q.val.order := congrArg TilingClass.order hT
    _ = n := q.property
  rcases T with ⟨w, h, m, t⟩
  change m = n at hn
  subst m
  exact ⟨⟨⟨w, h, t⟩, hp⟩, Subtype.ext hT⟩

/-- Equivalence classes of tilings of fixed order form a finite type. -/
theorem finite_tilingClassesOfOrder (n : ℕ) :
    Finite (TilingClassesOfOrder n) := by
  let : Finite (PrimitiveTilingsOfOrder n) := finite_primitiveTilingsOfOrder n
  exact Finite.of_surjective (primitiveClassMap n) (primitiveClassMap_surjective n)

/-- Exact cardinal of the code space. -/
theorem card_primitiveTilingCode (n : ℕ) :
    Fintype.card (PrimitiveTilingCode n) = (2 ^ n + 1) ^ (3 * n + 2) := by
  classical
  simp only [PrimitiveTilingCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  let N : ℕ := 2 ^ n + 1
  change N * (N * (N * (N * N)) ^ n) = N ^ (3 * n + 2)
  have h3 : N * (N * N) = N ^ 3 := by ring
  calc
    N * (N * (N * (N * N)) ^ n) = N ^ 2 * (N ^ 3) ^ n := by
      rw [h3, pow_two, mul_assoc]
    _ = N ^ (3 * n + 2) := by
      rw [← pow_mul, ← pow_add, Nat.add_comm 2 (3 * n)]

/-- An explicit upper bound on the number of indexed primitive tilings. -/
theorem card_primitiveTilingsOfOrder_le (n : ℕ) :
    Nat.card (PrimitiveTilingsOfOrder n) ≤ (2 ^ n + 1) ^ (3 * n + 2) := by
  let : Finite (PrimitiveTilingsOfOrder n) := finite_primitiveTilingsOfOrder n
  let : Fintype (PrimitiveTilingsOfOrder n) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← card_primitiveTilingCode n]
  exact Fintype.card_le_of_injective (@primitiveCode n) (primitiveCode_injective n)

/-- The number of equivalence classes is bounded by the primitive count. -/
theorem card_tilingClassesOfOrder_le_primitive (n : ℕ) :
    Nat.card (TilingClassesOfOrder n) ≤ Nat.card (PrimitiveTilingsOfOrder n) := by
  let : Finite (PrimitiveTilingsOfOrder n) := finite_primitiveTilingsOfOrder n
  let : Finite (TilingClassesOfOrder n) := finite_tilingClassesOfOrder n
  let : Fintype (PrimitiveTilingsOfOrder n) := Fintype.ofFinite _
  let : Fintype (TilingClassesOfOrder n) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (primitiveClassMap n) (primitiveClassMap_surjective n)

/-- Explicit upper bound for the number of tiling classes of fixed order. -/
theorem card_tilingClassesOfOrder_le (n : ℕ) :
    Nat.card (TilingClassesOfOrder n) ≤ (2 ^ n + 1) ^ (3 * n + 2) :=
  (card_tilingClassesOfOrder_le_primitive n).trans (card_primitiveTilingsOfOrder_le n)

#print axioms PrimitiveTilingsOfOrder
#print axioms PrimitiveTilingCode
#print axioms TilingClassesOfOrder
#print axioms PrimitiveCodeMatches
#print axioms exists_primitiveCode
#print axioms primitiveCode
#print axioms primitiveCode_spec
#print axioms primitiveCode_injective
#print axioms finite_primitiveTilingsOfOrder
#print axioms primitiveClassMap
#print axioms primitiveClassMap_surjective
#print axioms finite_tilingClassesOfOrder
#print axioms card_primitiveTilingCode
#print axioms card_primitiveTilingsOfOrder_le
#print axioms card_tilingClassesOfOrder_le_primitive
#print axioms card_tilingClassesOfOrder_le

end Theorie.Pavages
