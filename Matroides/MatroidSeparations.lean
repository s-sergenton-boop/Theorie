import Matroides.MatroidComponents

/-! # Finite-rank matroid connectivity and separations -/

namespace Theorie.Matroides

open scoped Matroid

section MatroidConnectivityRank
variable {α : Type*}

/-- Natural-valued rank of a finite-rank matroid. -/
noncomputable def matroidNatRank (M : Matroid α) [M.RankFinite] (X : Set α) : ℕ :=
  (M.eRk X).toNat

/-- Connectivity function of a finite-rank matroid. -/
noncomputable def matroidLambda (M : Matroid α) [M.RankFinite] (X : Set α) : ℕ :=
  matroidNatRank M X + matroidNatRank M (M.E \ X) - matroidNatRank M M.E

theorem matroid_eRk_ne_top_of_rankFinite (M : Matroid α) [M.RankFinite] (X : Set α) :
    M.eRk X ≠ ⊤ := by
  apply Matroid.eRk_ne_top_iff.mpr
  apply Matroid.isRkFinite_set

theorem matroidNatRank_inter_add_union_le
    (M : Matroid α) [M.RankFinite] (X Y : Set α) :
    matroidNatRank M (X ∩ Y) + matroidNatRank M (X ∪ Y) ≤
      matroidNatRank M X + matroidNatRank M Y := by
  have hn := matroid_eRk_ne_top_of_rankFinite M
  have h := ENat.toNat_le_toNat (M.eRk_inter_add_eRk_union_le X Y)
    (by simp [hn])
  simpa only [ENat.toNat_add (hn _) (hn _), matroidNatRank] using h

theorem matroidNatRank_union_le
    (M : Matroid α) [M.RankFinite] (X Y : Set α) :
    matroidNatRank M (X ∪ Y) ≤ matroidNatRank M X + matroidNatRank M Y := by
  have h := matroidNatRank_inter_add_union_le M X Y
  omega

theorem matroidNatRank_ground_le_add_compl
    (M : Matroid α) [M.RankFinite] (X : Set α) (hX : X ⊆ M.E) :
    matroidNatRank M M.E ≤ matroidNatRank M X + matroidNatRank M (M.E \ X) := by
  have h := matroidNatRank_union_le M X (M.E \ X)
  rwa [Set.union_sdiff_cancel hX] at h

theorem matroidLambda_add_rank
    (M : Matroid α) [M.RankFinite] (X : Set α) (hX : X ⊆ M.E) :
    matroidLambda M X + matroidNatRank M M.E =
      matroidNatRank M X + matroidNatRank M (M.E \ X) := by
  have h := matroidNatRank_ground_le_add_compl M X hX
  unfold matroidLambda
  omega

theorem matroidLambda_compl (M : Matroid α) [M.RankFinite] (X : Set α) (hX : X ⊆ M.E) :
    matroidLambda M (M.E \ X) = matroidLambda M X := by
  have h : M.E \ (M.E \ X) = X := by
    ext e
    simp only [Set.mem_sdiff]
    constructor
    · intro he
      by_contra hn
      exact he.2 ⟨he.1, hn⟩
    · intro he
      exact ⟨hX he, fun hn => hn.2 he⟩
  unfold matroidLambda
  rw [h, Nat.add_comm]

theorem matroidLambda_empty (M : Matroid α) [M.RankFinite] : matroidLambda M ∅ = 0 := by
  simp [matroidLambda, matroidNatRank, Matroid.eRk_empty]

theorem matroidLambda_ground (M : Matroid α) [M.RankFinite] : matroidLambda M M.E = 0 := by
  simp [matroidLambda, matroidNatRank, Matroid.eRk_empty]

theorem matroidLambda_submodular
    (M : Matroid α) [M.RankFinite] (X Y : Set α) (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    matroidLambda M (X ∩ Y) + matroidLambda M (X ∪ Y) ≤
      matroidLambda M X + matroidLambda M Y := by
  have h1 := matroidNatRank_inter_add_union_le M X Y
  have h2 := matroidNatRank_inter_add_union_le M (M.E \ X) (M.E \ Y)
  rw [Set.sdiff_inter_sdiff, ← Set.sdiff_inter] at h2
  have h3 := matroidLambda_add_rank M X hX
  have h4 := matroidLambda_add_rank M Y hY
  have h5 := matroidLambda_add_rank M (X ∩ Y) (Set.inter_subset_left.trans hX)
  have h6 := matroidLambda_add_rank M (X ∪ Y) (Set.union_subset hX hY)
  omega

#print axioms matroidNatRank
#print axioms matroidLambda
#print axioms matroid_eRk_ne_top_of_rankFinite
#print axioms matroidNatRank_inter_add_union_le
#print axioms matroidNatRank_union_le
#print axioms matroidNatRank_ground_le_add_compl
#print axioms matroidLambda_add_rank
#print axioms matroidLambda_compl
#print axioms matroidLambda_empty
#print axioms matroidLambda_ground
#print axioms matroidLambda_submodular

end MatroidConnectivityRank

end Theorie.Matroides

namespace Theorie.Matroides

open scoped Matroid

section MatroidConnectivityRankIndep
variable {α : Type*}

theorem matroidNatRank_mono (M : Matroid α) [M.RankFinite] {X Y : Set α}
    (hXY : X ⊆ Y) : matroidNatRank M X ≤ matroidNatRank M Y :=
  ENat.toNat_le_toNat (M.eRk_mono hXY) (matroid_eRk_ne_top_of_rankFinite M Y)

theorem matroidNatRank_le_ncard (M : Matroid α) [M.RankFinite] (X : Set α) (hX : X.Finite) :
    matroidNatRank M X ≤ X.ncard := by
  have hn : X.encard ≠ ⊤ := Set.encard_ne_top_iff.mpr hX
  exact ENat.toNat_le_toNat (M.eRk_le_encard X) hn

theorem matroid_indep_iff_natRank_eq_ncard (M : Matroid α) [M.RankFinite]
    (X : Set α) (hX : X.Finite) :
    M.Indep X ↔ matroidNatRank M X = X.ncard := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite hX]
  constructor
  · intro h
    exact congrArg ENat.toNat h
  · intro h
    have he := congrArg (fun n : ℕ => (n : ℕ∞)) h
    change ((M.eRk X).toNat : ℕ∞) = (X.encard.toNat : ℕ∞) at he
    rwa [ENat.natCast_toNat (matroid_eRk_ne_top_of_rankFinite M X),
      ENat.natCast_toNat (Set.encard_ne_top_iff.mpr hX)] at he

theorem matroidNatRank_add_of_disjoint_indep_union
    (M : Matroid α) [M.RankFinite] (X Y : Set α) (hd : Disjoint X Y)
    (hi : M.Indep (X ∪ Y)) :
    matroidNatRank M (X ∪ Y) = matroidNatRank M X + matroidNatRank M Y := by
  rw [(matroid_indep_iff_natRank_eq_ncard M _ (hi.finite)).mp hi,
    (matroid_indep_iff_natRank_eq_ncard M X (hi.finite.subset Set.subset_union_left)).mp
      (hi.subset Set.subset_union_left),
    (matroid_indep_iff_natRank_eq_ncard M Y (hi.finite.subset Set.subset_union_right)).mp
      (hi.subset Set.subset_union_right)]
  exact Set.ncard_union_eq hd (hi.finite.subset Set.subset_union_left)
    (hi.finite.subset Set.subset_union_right)

#print axioms matroidNatRank_mono
#print axioms matroidNatRank_le_ncard
#print axioms matroid_indep_iff_natRank_eq_ncard
#print axioms matroidNatRank_add_of_disjoint_indep_union

end MatroidConnectivityRankIndep

end Theorie.Matroides

namespace Theorie.Matroides

section MatroidRankSeparation
variable {α : Type*}

theorem matroidNatRank_additive_of_subset
    (M : Matroid α) [M.RankFinite] (X Y A B : Set α)
    (hd : Disjoint X Y) (hA : A ⊆ X) (hB : B ⊆ Y)
    (hr : matroidNatRank M (X ∪ Y) = matroidNatRank M X + matroidNatRank M Y) :
    matroidNatRank M (A ∪ B) = matroidNatRank M A + matroidNatRank M B := by
  have hi1 : (A ∪ Y) ∩ X = A := by
    ext e
    constructor
    · rintro ⟨he | he, hx⟩
      · exact he
      · exact False.elim (Set.disjoint_left.mp hd hx he)
    · intro he
      exact ⟨Or.inl he, hA he⟩
  have hu1 : (A ∪ Y) ∪ X = X ∪ Y := by
    ext e
    constructor
    · rintro ((he | he) | he)
      · exact Or.inl (hA he)
      · exact Or.inr he
      · exact Or.inl he
    · rintro (he | he)
      · exact Or.inr he
      · exact Or.inl (Or.inr he)
  have h1 := matroidNatRank_inter_add_union_le M (A ∪ Y) X
  rw [hi1, hu1, hr] at h1
  have hi2 : (A ∪ B) ∩ Y = B := by
    ext e
    constructor
    · rintro ⟨he | he, hy⟩
      · exact False.elim (Set.disjoint_left.mp hd (hA he) hy)
      · exact he
    · intro he
      exact ⟨Or.inr he, hB he⟩
  have hu2 : (A ∪ B) ∪ Y = A ∪ Y := by
    ext e
    constructor
    · rintro ((he | he) | he)
      · exact Or.inl he
      · exact Or.inr (hB he)
      · exact Or.inr he
    · rintro (he | he)
      · exact Or.inl (Or.inl he)
      · exact Or.inr he
  have h2 := matroidNatRank_inter_add_union_le M (A ∪ B) Y
  rw [hi2, hu2] at h2
  have h3 := matroidNatRank_union_le M A B
  omega

theorem matroidLambda_zero_imp_circuit_confined
    (M : Matroid α) [M.Finite] (X : Set α) (hX : X ⊆ M.E)
    (hz : matroidLambda M X = 0) (C : Set α) (hC : M.IsCircuit C) :
    C ⊆ X ∨ C ⊆ M.E \ X := by
  classical
  by_contra hn
  have hnX : ¬ C ⊆ X := fun h => hn (Or.inl h)
  have hnY : ¬ C ⊆ M.E \ X := fun h => hn (Or.inr h)
  let A := C ∩ X
  let B := C ∩ (M.E \ X)
  have hd : Disjoint X (M.E \ X) := Set.disjoint_sdiff_right
  have hAB : A ∪ B = C := by
    ext e
    constructor
    · rintro (he | he)
      · exact he.1
      · exact he.1
    · intro he
      by_cases hx : e ∈ X
      · exact Or.inl ⟨he, hx⟩
      · exact Or.inr ⟨he, hC.subset_ground he, hx⟩
  have hAs : A ⊂ C := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, ?_⟩
    intro he
    exact hnX (he ▸ (Set.inter_subset_right : A ⊆ X))
  have hBs : B ⊂ C := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, ?_⟩
    intro he
    exact hnY (he ▸ (Set.inter_subset_right : B ⊆ M.E \ X))
  have hAi := hC.ssubset_indep hAs
  have hBi := hC.ssubset_indep hBs
  have hr := matroidLambda_add_rank M X hX
  rw [hz, zero_add] at hr
  have hrU : matroidNatRank M (X ∪ (M.E \ X)) =
      matroidNatRank M X + matroidNatRank M (M.E \ X) := by
    rw [Set.union_sdiff_cancel hX]
    exact hr
  have ha := matroidNatRank_additive_of_subset M X (M.E \ X) A B hd
    Set.inter_subset_right Set.inter_subset_right hrU
  have hdAB : Disjoint A B := hd.mono Set.inter_subset_right Set.inter_subset_right
  rw [hAB, (matroid_indep_iff_natRank_eq_ncard M A
      (M.ground_finite.subset hAi.subset_ground)).mp hAi,
    (matroid_indep_iff_natRank_eq_ncard M B (M.ground_finite.subset hBi.subset_ground)).mp hBi,
    ← Set.ncard_union_eq hdAB (M.ground_finite.subset hAi.subset_ground)
      (M.ground_finite.subset hBi.subset_ground), hAB] at ha
  exact hC.not_indep ((matroid_indep_iff_natRank_eq_ncard M C
    (M.ground_finite.subset hC.subset_ground)).mpr ha)

#print axioms matroidNatRank_additive_of_subset
#print axioms matroidLambda_zero_imp_circuit_confined

end MatroidRankSeparation

end Theorie.Matroides

namespace Theorie.Matroides

section MatroidLambdaZero
variable {α : Type*}

theorem matroidLambda_zero_of_circuit_confined
    (M : Matroid α) [M.Finite] (X : Set α) (hX : X ⊆ M.E)
    (hc : ∀ C : Set α, M.IsCircuit C → C ⊆ X ∨ C ⊆ M.E \ X) :
    matroidLambda M X = 0 := by
  classical
  obtain ⟨I, hI⟩ := M.exists_isBasis X hX
  obtain ⟨J, hJ⟩ := M.exists_isBasis (M.E \ X) Set.sdiff_subset
  have hd : Disjoint X (M.E \ X) := Set.disjoint_sdiff_right
  have hdIJ : Disjoint I J := hd.mono hI.subset hJ.subset
  have hIE : I ⊆ M.E := hI.subset.trans hX
  have hJE : J ⊆ M.E := hJ.subset.trans Set.sdiff_subset
  have hU : I ∪ J ⊆ M.E := Set.union_subset hIE hJE
  have hi : M.Indep (I ∪ J) := by
    apply (Matroid.indep_iff_forall_subset_not_isCircuit hU).mpr
    intro C hCU hC
    rcases hc C hC with hCX | hCY
    · have hCI : C ⊆ I := by
        intro e he
        rcases hCU he with hei | hej
        · exact hei
        · exact False.elim (Set.disjoint_left.mp hd (hCX he) (hJ.subset hej))
      exact hC.not_indep (hI.indep.subset hCI)
    · have hCJ : C ⊆ J := by
        intro e he
        rcases hCU he with hei | hej
        · exact False.elim (Set.disjoint_left.mp hd (hI.subset hei) (hCY he))
        · exact hej
      exact hC.not_indep (hJ.indep.subset hCJ)
  have hrI : matroidNatRank M I = matroidNatRank M X :=
    congrArg ENat.toNat hI.isBasis'.eRk_eq_eRk
  have hrJ : matroidNatRank M J = matroidNatRank M (M.E \ X) :=
    congrArg ENat.toNat hJ.isBasis'.eRk_eq_eRk
  have ha := matroidNatRank_add_of_disjoint_indep_union M I J hdIJ hi
  rw [hrI, hrJ] at ha
  have hm := matroidNatRank_mono M hU
  have hl := matroidLambda_add_rank M X hX
  omega

theorem matroidLambda_zero_iff_circuit_confined
    (M : Matroid α) [M.Finite] (X : Set α) (hX : X ⊆ M.E) :
    matroidLambda M X = 0 ↔
      ∀ C : Set α, M.IsCircuit C → C ⊆ X ∨ C ⊆ M.E \ X := by
  exact ⟨matroidLambda_zero_imp_circuit_confined M X hX,
    matroidLambda_zero_of_circuit_confined M X hX⟩

#print axioms matroidLambda_zero_of_circuit_confined
#print axioms matroidLambda_zero_iff_circuit_confined

end MatroidLambdaZero

end Theorie.Matroides

namespace Theorie.Matroides

section MatroidSeparations
variable {α : Type*}

def MatroidKSeparation (M : Matroid α) [M.Finite] (k : ℕ) (X : Set α) : Prop :=
  X ⊆ M.E ∧ k ≤ X.ncard ∧ k ≤ (M.E \ X).ncard ∧ matroidLambda M X < k

def MatroidExactKSeparation (M : Matroid α) [M.Finite] (k : ℕ) (X : Set α) : Prop :=
  MatroidKSeparation M k X ∧ matroidLambda M X + 1 = k

theorem matroid_oneSeparation_iff (M : Matroid α) [M.Finite] (X : Set α) :
    MatroidKSeparation M 1 X ↔
      MatroidCircuitSeparatingPartition M X (M.E \ X) := by
  classical
  constructor
  · rintro ⟨hX, h1, h2, hl⟩
    have hz : matroidLambda M X = 0 := by omega
    refine ⟨(Set.ncard_pos (M.ground_finite.subset hX)).mp (by omega),
      (Set.ncard_pos (M.ground_finite.subset Set.sdiff_subset)).mp (by omega),
      Set.disjoint_sdiff_right, Set.union_sdiff_cancel hX, ?_⟩
    exact (matroidLambda_zero_iff_circuit_confined M X hX).mp hz
  · rintro ⟨h1, h2, _, hu, hc⟩
    have hX : X ⊆ M.E := hu ▸ Set.subset_union_left
    have hz := (matroidLambda_zero_iff_circuit_confined M X hX).mpr hc
    have hp1 := (Set.ncard_pos (M.ground_finite.subset hX)).mpr h1
    have hp2 := (Set.ncard_pos (M.ground_finite.subset Set.sdiff_subset)).mpr h2
    exact ⟨hX, by omega, by omega, by omega⟩

theorem matroid_twoSeparation_iff (M : Matroid α) [M.Finite] (X : Set α) :
    MatroidKSeparation M 2 X ↔ X ⊆ M.E ∧ 2 ≤ X.ncard ∧
      2 ≤ (M.E \ X).ncard ∧ matroidLambda M X ≤ 1 := by
  unfold MatroidKSeparation
  constructor
  · rintro ⟨hX, h1, h2, hl⟩
    exact ⟨hX, h1, h2, by omega⟩
  · rintro ⟨hX, h1, h2, hl⟩
    exact ⟨hX, h1, h2, by omega⟩

theorem matroid_exactTwoSeparation_iff (M : Matroid α) [M.Finite] (X : Set α) :
    MatroidExactKSeparation M 2 X ↔ X ⊆ M.E ∧ 2 ≤ X.ncard ∧
      2 ≤ (M.E \ X).ncard ∧ matroidLambda M X = 1 := by
  unfold MatroidExactKSeparation MatroidKSeparation
  constructor
  · rintro ⟨⟨hX, h1, h2, hl⟩, he⟩
    exact ⟨hX, h1, h2, by omega⟩
  · rintro ⟨hX, h1, h2, he⟩
    exact ⟨⟨hX, h1, h2, by omega⟩, by omega⟩

theorem matroidCircuitConnected_iff_no_oneSeparation (M : Matroid α) [M.Finite] :
    MatroidCircuitConnected M ↔ ¬ ∃ X : Set α, MatroidKSeparation M 1 X := by
  rw [matroidCircuitConnected_iff_no_separatingPartition]
  constructor
  · intro hn h
    obtain ⟨X, hX⟩ := h
    exact hn ⟨X, M.E \ X, (matroid_oneSeparation_iff M X).mp hX⟩
  · intro hn h
    obtain ⟨X, Y, h1, h2, hd, hu, hc⟩ := h
    have hY : Y = M.E \ X := by
      ext e
      constructor
      · intro he
        exact ⟨hu ▸ Or.inr he, fun hx => Set.disjoint_left.mp hd hx he⟩
      · rintro ⟨he, hnX⟩
        have heU : e ∈ X ∪ Y := hu.symm ▸ he
        exact heU.resolve_left hnX
    subst Y
    exact hn ⟨X, (matroid_oneSeparation_iff M X).mpr ⟨h1, h2, hd, hu, hc⟩⟩

theorem matroid_twoSeparation_exact_of_connected
    (M : Matroid α) [M.Finite] (hc : MatroidCircuitConnected M) (X : Set α)
    (hs : MatroidKSeparation M 2 X) : MatroidExactKSeparation M 2 X := by
  refine ⟨hs, ?_⟩
  obtain ⟨hX, h1, h2, hl⟩ := hs
  by_contra hn
  have hz : matroidLambda M X = 0 := by omega
  exact (matroidCircuitConnected_iff_no_oneSeparation M).mp hc
    ⟨X, hX, by omega, by omega, by omega⟩

#print axioms MatroidKSeparation
#print axioms MatroidExactKSeparation
#print axioms matroid_oneSeparation_iff
#print axioms matroid_twoSeparation_iff
#print axioms matroid_exactTwoSeparation_iff
#print axioms matroidCircuitConnected_iff_no_oneSeparation
#print axioms matroid_twoSeparation_exact_of_connected

end MatroidSeparations

end Theorie.Matroides
