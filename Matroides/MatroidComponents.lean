import Matroides.MatroidTransport
import Mathlib.Combinatorics.Matroid.Sum

/-! # Matroid components and connected restrictions -/

namespace Theorie.Matroides

open scoped Matroid

section MatroidConnectivity

variable {α : Type*}

/-- Two ground elements are related if equal or contained in a common circuit. -/
def SameMatroidComponent (M : Matroid α) (e f : M.E) : Prop :=
  e = f ∨ ∃ C : Set α, M.IsCircuit C ∧ e.val ∈ C ∧ f.val ∈ C

theorem sameMatroidComponent_refl (M : Matroid α) :
    ∀ e : M.E, SameMatroidComponent M e e := by
  intro e
  exact Or.inl rfl

theorem sameMatroidComponent_symm (M : Matroid α) :
    ∀ ⦃e f : M.E⦄, SameMatroidComponent M e f → SameMatroidComponent M f e := by
  intro e f h
  rcases h with h | ⟨C, hC, he, hf⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨C, hC, hf, he⟩

#print axioms SameMatroidComponent
#print axioms sameMatroidComponent_refl
#print axioms sameMatroidComponent_symm

theorem circuit_elimination_intermediate {M : Matroid α}
    {C D : Set α} {x y : α}
    (hC : M.IsCircuit C) (hD : M.IsCircuit D)
    (hxC : x ∈ C) (hxD : x ∉ D)
    (hyC : y ∈ C) (hyD : y ∈ D) :
    ∃ K : Set α, M.IsCircuit K ∧ x ∈ K ∧
      K ⊆ (C ∪ D) \ {y} ∧ (K ∩ D).Nonempty := by
  obtain ⟨K, hKs, hK, hxK⟩ := hC.strong_elimination hD hyC hyD hxC hxD
  refine ⟨K, hK, hxK, hKs, ?_⟩
  by_contra hn
  have hKC : K ⊆ C := by
    intro z hz
    rcases (hKs hz).1 with hzC | hzD
    · exact hzC
    · exact False.elim (hn ⟨z, hz, hzD⟩)
  have heq := hK.eq_of_subset_isCircuit hC hKC
  have hyK : y ∈ K := heq.symm ▸ hyC
  exact (hKs hyK).2 (Set.mem_singleton y)

#print axioms circuit_elimination_intermediate

theorem common_circuit_iff_base_exchange {M : Matroid α} {e f : α}
    (he : e ∈ M.E) (hef : e ≠ f) :
    (∃ C : Set α, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C) ↔
      ∃ B : Set α, M.IsBase B ∧ e ∉ B ∧ f ∈ B ∧
        M.IsBase (insert e B \ {f}) := by
  classical
  constructor
  · rintro ⟨C, hC, heC, hfC⟩
    obtain ⟨B, hB, hCB⟩ := (hC.sdiff_singleton_indep heC).exists_isBase_superset
    have heB : e ∉ B := by
      intro h
      apply hC.not_indep
      apply hB.indep.subset
      intro x hx
      by_cases hxe : x = e
      · exact hxe.symm ▸ h
      · exact hCB ⟨hx, by simpa using hxe⟩
    have hfB : f ∈ B := hCB ⟨hfC, by simpa using hef.symm⟩
    have hCs : C ⊆ insert e B := by
      intro x hx
      by_cases hxe : x = e
      · exact Or.inl hxe
      · exact Or.inr (hCB ⟨hx, by simpa using hxe⟩)
    have hfc := hC.eq_fundCircuit_of_subset hB.indep hCs
    have hecl : e ∈ M.closure B := by rwa [hB.closure_eq]
    have hi := (hB.indep.mem_fundCircuit_iff hecl heB).mp (hfc ▸ hfC)
    exact ⟨B, hB, heB, hfB, hB.exchange_isBase_of_indep' hfB heB hi⟩
  · rintro ⟨B, hB, heB, hfB, hswap⟩
    have hecl : e ∈ M.closure B := by rwa [hB.closure_eq]
    exact ⟨M.fundCircuit e B, hB.fundCircuit_isCircuit he heB,
      M.mem_fundCircuit e B, (hB.indep.mem_fundCircuit_iff hecl heB).mpr hswap.indep⟩

#print axioms common_circuit_iff_base_exchange

theorem common_circuit_imp_common_cocircuit {M : Matroid α} {e f : α}
    (hef : e ≠ f)
    (h : ∃ C : Set α, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C) :
    ∃ K : Set α, M.IsCocircuit K ∧ e ∈ K ∧ f ∈ K := by
  obtain ⟨C, hC, heC, hfC⟩ := h
  obtain ⟨B, hB, heB, hfB, hswap⟩ :=
    (common_circuit_iff_base_exchange (hC.subset_ground heC) hef).mp ⟨C, hC, heC, hfC⟩
  have hecl : e ∈ M.closure B := by rw [hB.closure_eq]; exact hC.subset_ground heC
  have hfF := (hB.indep.mem_fundCircuit_iff hecl heB).mpr hswap.indep
  exact ⟨M.fundCocircuit f B, Matroid.fundCocircuit_isCocircuit hfB hB,
    hB.mem_fundCocircuit_iff_mem_fundCircuit.mpr hfF, M.mem_fundCocircuit f B⟩

theorem common_circuit_iff_common_cocircuit {M : Matroid α} {e f : α}
    (hef : e ≠ f) :
    (∃ C : Set α, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C) ↔
      ∃ K : Set α, M.IsCocircuit K ∧ e ∈ K ∧ f ∈ K := by
  constructor
  · exact common_circuit_imp_common_cocircuit hef
  · intro h
    simpa only [Matroid.IsCocircuit, Matroid.dual_dual] using
      (common_circuit_imp_common_cocircuit (M := M✶) hef h)

#print axioms common_circuit_imp_common_cocircuit
#print axioms common_circuit_iff_common_cocircuit

theorem common_circuit_iff_closure_exchange {M : Matroid α} {e f : α}
    (hef : e ≠ f) :
    (∃ C : Set α, M.IsCircuit C ∧ e ∈ C ∧ f ∈ C) ↔
      ∃ X : Set α, e ∉ X ∧ f ∉ X ∧
        e ∈ M.closure (insert f X) ∧ e ∉ M.closure X := by
  classical
  constructor
  · rintro ⟨C, hC, heC, hfC⟩
    let X := C \ ({e, f} : Set α)
    have heX : e ∉ X := by simp [X]
    have hfX : f ∉ X := by simp [X]
    refine ⟨X, heX, hfX, ?_, ?_⟩
    · apply M.closure_subset_closure _ (hC.mem_closure_sdiff_singleton_of_mem heC)
      intro x hx
      by_cases hxf : x = f
      · exact Or.inl hxf
      · exact Or.inr ⟨hx.1, by simpa using And.intro hx.2 hxf⟩
    · intro hecl
      obtain ⟨D, hDs, hD, heD⟩ := Matroid.exists_isCircuit_of_mem_closure hecl heX
      have hDC : D ⊆ C := by
        intro x hx
        rcases hDs hx with h | h
        · exact h.symm ▸ heC
        · exact h.1
      have heq := hD.eq_of_subset_isCircuit hC hDC
      have hfD : f ∈ D := heq.symm ▸ hfC
      rcases hDs hfD with h | h
      · exact hef h.symm
      · exact hfX h
  · rintro ⟨X, heX, hfX, hecl, hncl⟩
    have heI : e ∉ insert f X := by simp [hef, heX]
    obtain ⟨C, hCs, hC, heC⟩ := Matroid.exists_isCircuit_of_mem_closure hecl heI
    refine ⟨C, hC, heC, ?_⟩
    by_contra hfC
    apply hncl
    apply M.closure_subset_closure _ (hC.mem_closure_sdiff_singleton_of_mem heC)
    intro x hx
    rcases hCs hx.1 with h | h
    · exact False.elim (hx.2 (by simpa using h))
    · rcases h with h | h
      · exact False.elim (hfC (h ▸ hx.1))
      · exact h

#print axioms common_circuit_iff_closure_exchange

theorem exists_common_circuit_of_inter {M : Matroid α} [M.Finite]
    {C D : Set α} {e g : α}
    (hC : M.IsCircuit C) (hD : M.IsCircuit D)
    (he : e ∈ C) (hg : g ∈ D) (hCD : (C ∩ D).Nonempty) :
    ∃ K : Set α, M.IsCircuit K ∧ e ∈ K ∧ g ∈ K := by
  classical
  suffices aux : ∀ n : ℕ, ∀ C D : Set α,
      (C ∪ D).ncard = n → M.IsCircuit C → M.IsCircuit D →
      e ∈ C → g ∈ D → (C ∩ D).Nonempty →
      ∃ K : Set α, M.IsCircuit K ∧ e ∈ K ∧ g ∈ K by
    exact aux _ C D rfl hC hD he hg hCD
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C D hn hC hD he hg hCD
    by_cases hgC : g ∈ C
    · exact ⟨C, hC, he, hgC⟩
    by_cases heD : e ∈ D
    · exact ⟨D, hD, heD, hg⟩
    obtain ⟨h, hhC, hhD⟩ := hCD
    obtain ⟨P, hPs, hP, heP⟩ := hC.strong_elimination hD hhC hhD he heD
    by_cases hgP : g ∈ P
    · exact ⟨P, hP, heP, hgP⟩
    have hhP : h ∉ P := fun hh => (hPs hh).2 (by simp)
    have hnPC : ¬ P ⊆ C := by
      intro hsub
      have heq := hP.eq_of_subset_isCircuit hC hsub
      exact hhP (heq.symm ▸ hhC)
    obtain ⟨i, hiP, hiC⟩ : ∃ i, i ∈ P ∧ i ∉ C := by
      by_contra! hnone
      exact hnPC hnone
    have hiD : i ∈ D := by
      rcases (hPs hiP).1 with hi | hi
      · exact False.elim (hiC hi)
      · exact hi
    obtain ⟨Q, hQs, hQ, hgQ⟩ := hD.strong_elimination hP hiD hiP hg hgP
    have hiQ : i ∉ Q := fun hi => (hQs hi).2 (by simp)
    have hQU : Q ⊆ C ∪ D := by
      intro x hx
      rcases (hQs hx).1 with hxD | hxP
      · exact Or.inr hxD
      · exact (hPs hxP).1
    have hnQD : ¬ Q ⊆ D := by
      intro hsub
      have heq := hQ.eq_of_subset_isCircuit hD hsub
      exact hiQ (heq.symm ▸ hiD)
    have hCQ : (C ∩ Q).Nonempty := by
      by_contra hnone
      apply hnQD
      intro x hxQ
      rcases hQU hxQ with hxC | hxD
      · exact False.elim (hnone ⟨x, hxC, hxQ⟩)
      · exact hxD
    have hsub : C ∪ Q ⊆ C ∪ D := by
      intro x hx
      rcases hx with hxC | hxQ
      · exact Or.inl hxC
      · exact hQU hxQ
    have hstrict : C ∪ Q ⊂ C ∪ D := by
      refine lt_of_le_of_ne hsub ?_
      intro heq
      have hiU : i ∈ C ∪ D := Or.inr hiD
      have hiV : i ∈ C ∪ Q := heq.symm ▸ hiU
      exact hiV.elim hiC hiQ
    have hlt : (C ∪ Q).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard hstrict
        (M.ground_finite.subset (Set.union_subset hC.subset_ground hD.subset_ground))
    exact ih _ hlt C Q rfl hC hQ he hgQ hCQ

#print axioms exists_common_circuit_of_inter

theorem sameMatroidComponent_trans (M : Matroid α) [M.Finite]
    {e f g : M.E}
    (hef : SameMatroidComponent M e f)
    (hfg : SameMatroidComponent M f g) :
    SameMatroidComponent M e g := by
  rcases hef with rfl | ⟨C, hC, heC, hfC⟩
  · exact hfg
  rcases hfg with rfl | ⟨D, hD, hfD, hgD⟩
  · exact Or.inr ⟨C, hC, heC, hfC⟩
  exact Or.inr (exists_common_circuit_of_inter hC hD heC hgD ⟨f.val, hfC, hfD⟩)

theorem sameMatroidComponent_equivalence (M : Matroid α) [M.Finite] :
    Equivalence (SameMatroidComponent M) :=
  ⟨sameMatroidComponent_refl M,
    (fun h => sameMatroidComponent_symm M h),
    (fun h₁ h₂ => sameMatroidComponent_trans M h₁ h₂)⟩

def matroidComponentSetoid (M : Matroid α) [M.Finite] : Setoid M.E where
  r := SameMatroidComponent M
  iseqv := sameMatroidComponent_equivalence M

#print axioms sameMatroidComponent_trans
#print axioms sameMatroidComponent_equivalence
#print axioms matroidComponentSetoid

def matroidComponent (M : Matroid α) (e : M.E) : Set M.E :=
  {f | SameMatroidComponent M e f}

theorem mem_matroidComponent_self (M : Matroid α) (e : M.E) :
    e ∈ matroidComponent M e :=
  sameMatroidComponent_refl M e

theorem matroidComponent_eq_iff (M : Matroid α) [M.Finite] (e f : M.E) :
    matroidComponent M e = matroidComponent M f ↔ SameMatroidComponent M e f := by
  constructor
  · intro h
    have hf := mem_matroidComponent_self M f
    rw [← h] at hf
    exact hf
  · intro hef
    ext g
    change SameMatroidComponent M e g ↔ SameMatroidComponent M f g
    exact ⟨fun heg => sameMatroidComponent_trans M (sameMatroidComponent_symm M hef) heg,
      fun hfg => sameMatroidComponent_trans M hef hfg⟩

theorem matroidComponent_eq_or_disjoint (M : Matroid α) [M.Finite] (e f : M.E) :
    matroidComponent M e = matroidComponent M f ∨
      Disjoint (matroidComponent M e) (matroidComponent M f) := by
  classical
  by_cases hef : SameMatroidComponent M e f
  · exact Or.inl ((matroidComponent_eq_iff M e f).mpr hef)
  · right
    rw [Set.disjoint_left]
    intro g heg hfg
    exact hef (sameMatroidComponent_trans M heg (sameMatroidComponent_symm M hfg))

theorem matroidComponent_quotient_eq_iff (M : Matroid α) [M.Finite] (e f : M.E) :
    Quotient.mk (matroidComponentSetoid M) e = Quotient.mk (matroidComponentSetoid M) f ↔
      SameMatroidComponent M e f :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

#print axioms matroidComponent
#print axioms mem_matroidComponent_self
#print axioms matroidComponent_eq_iff
#print axioms matroidComponent_eq_or_disjoint
#print axioms matroidComponent_quotient_eq_iff

theorem matroidComponent_cover (M : Matroid α) :
    (⋃ e : M.E, matroidComponent M e) = Set.univ := by
  ext f
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨f, mem_matroidComponent_self M f⟩

theorem circuit_subset_matroidComponent (M : Matroid α)
    {C : Set α} (hC : M.IsCircuit C) (e : M.E) (he : e.val ∈ C) :
    ∀ f : M.E, f.val ∈ C → f ∈ matroidComponent M e := by
  intro f hf
  exact Or.inr ⟨C, hC, he, hf⟩

theorem circuit_unique_matroidComponent (M : Matroid α) [M.Finite]
    {C : Set α} (hC : M.IsCircuit C) :
    ∃! S : Set M.E, (∃ e : M.E, S = matroidComponent M e) ∧
      ∀ f : M.E, f.val ∈ C → f ∈ S := by
  obtain ⟨x, hx⟩ := hC.nonempty
  let e : M.E := ⟨x, hC.subset_ground hx⟩
  refine ⟨matroidComponent M e, ⟨⟨e, rfl⟩, ?_⟩, ?_⟩
  · exact circuit_subset_matroidComponent M hC e hx
  · rintro S ⟨⟨f, rfl⟩, hS⟩
    exact (matroidComponent_eq_iff M f e).mpr (hS e hx)

theorem matroidComponent_pairwise_related (M : Matroid α) [M.Finite]
    (e : M.E) {f g : M.E}
    (hf : f ∈ matroidComponent M e) (hg : g ∈ matroidComponent M e) :
    SameMatroidComponent M f g :=
  sameMatroidComponent_trans M (sameMatroidComponent_symm M hf) hg

theorem matroidComponent_maximal (M : Matroid α) [M.Finite]
    (e : M.E) (S : Set M.E) (hsub : matroidComponent M e ⊆ S)
    (hrel : ∀ f ∈ S, ∀ g ∈ S, SameMatroidComponent M f g) :
    S = matroidComponent M e := by
  apply Set.Subset.antisymm _ hsub
  intro f hf
  exact hrel e (hsub (mem_matroidComponent_self M e)) f hf

theorem exists_matroidComponent_of_maximal (M : Matroid α) [M.Finite]
    (S : Set M.E) (hne : S.Nonempty)
    (hrel : ∀ f ∈ S, ∀ g ∈ S, SameMatroidComponent M f g)
    (hmax : ∀ T : Set M.E, S ⊆ T →
      (∀ f ∈ T, ∀ g ∈ T, SameMatroidComponent M f g) → T = S) :
    ∃ e : M.E, S = matroidComponent M e := by
  obtain ⟨e, he⟩ := hne
  refine ⟨e, (hmax (matroidComponent M e) ?_ ?_).symm⟩
  · intro f hf
    exact hrel e he f hf
  · intro f hf g hg
    exact matroidComponent_pairwise_related M e hf hg

#print axioms matroidComponent_cover
#print axioms circuit_subset_matroidComponent
#print axioms circuit_unique_matroidComponent
#print axioms matroidComponent_pairwise_related
#print axioms matroidComponent_maximal
#print axioms exists_matroidComponent_of_maximal

def MatroidCircuitConnected (M : Matroid α) : Prop :=
  ∀ e f : M.E, SameMatroidComponent M e f

def MatroidCircuitSeparatingPartition (M : Matroid α) (X Y : Set α) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = M.E ∧
    ∀ C : Set α, M.IsCircuit C → C ⊆ X ∨ C ⊆ Y

theorem matroidCircuitConnected_iff_no_separatingPartition (M : Matroid α) [M.Finite] :
    MatroidCircuitConnected M ↔
      ¬ ∃ X Y : Set α, MatroidCircuitSeparatingPartition M X Y := by
  classical
  constructor
  · rintro hc ⟨X, Y, hX, hY, hd, hu, hs⟩
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    have hxE : x ∈ M.E := hu ▸ (Or.inl hx : x ∈ X ∪ Y)
    have hyE : y ∈ M.E := hu ▸ (Or.inr hy : y ∈ X ∪ Y)
    have hdis := Set.disjoint_left.mp hd
    rcases hc ⟨x, hxE⟩ ⟨y, hyE⟩ with heq | ⟨C, hC, hxC, hyC⟩
    · have hxy : x = y := congrArg Subtype.val heq
      exact hdis hx (hxy.symm ▸ hy)
    · rcases hs C hC with hCX | hCY
      · exact hdis (hCX hyC) hy
      · exact hdis hx (hCY hxC)
  · intro hn e f
    by_contra hef
    let X : Set α := Set.image Subtype.val (matroidComponent M e)
    let Y : Set α := M.E \ X
    have hXE : X ⊆ M.E := by
      rintro x ⟨a, ha, rfl⟩
      exact a.property
    have heX : e.val ∈ X := ⟨e, mem_matroidComponent_self M e, rfl⟩
    have hfX : f.val ∉ X := by
      rintro ⟨a, ha, haf⟩
      have heq : a = f := Subtype.ext haf
      exact hef (heq ▸ ha)
    apply hn
    refine ⟨X, Y, ⟨e.val, heX⟩, ⟨f.val, f.property, hfX⟩, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      exact fun _ hx hy => hy.2 hx
    · ext x
      constructor
      · rintro (hx | hy)
        · exact hXE hx
        · exact hy.1
      · intro hx
        by_cases hxX : x ∈ X
        · exact Or.inl hxX
        · exact Or.inr ⟨hx, hxX⟩
    · intro C hC
      by_cases h : C ⊆ Y
      · exact Or.inr h
      · left
        obtain ⟨x, hxC, hxY⟩ : ∃ x, x ∈ C ∧ x ∉ Y := by
          by_contra! hh
          exact h hh
        have hxX : x ∈ X := by
          by_contra hh
          exact hxY ⟨hC.subset_ground hxC, hh⟩
        obtain ⟨a, ha, hax⟩ := hxX
        intro z hzC
        let b : M.E := ⟨z, hC.subset_ground hzC⟩
        have haC : a.val ∈ C := hax.symm ▸ hxC
        have hab : SameMatroidComponent M a b := Or.inr ⟨C, hC, haC, hzC⟩
        exact ⟨b, sameMatroidComponent_trans M ha hab, rfl⟩

#print axioms MatroidCircuitConnected
#print axioms MatroidCircuitSeparatingPartition
#print axioms matroidCircuitConnected_iff_no_separatingPartition

theorem matroid_disjointSum_restrict_iff (M : Matroid α)
    (X Y : Set α) (hd : Disjoint X Y) (hu : X ∪ Y = M.E) :
    M = (M ↾ X).disjointSum (M ↾ Y) (by simpa using hd) ↔
      ∀ C : Set α, M.IsCircuit C → C ⊆ X ∨ C ⊆ Y := by
  classical
  have hind : ∀ I : Set α,
      ((M ↾ X).disjointSum (M ↾ Y) (by simpa using hd)).Indep I ↔
        M.Indep (I ∩ X) ∧ M.Indep (I ∩ Y) ∧ I ⊆ M.E := by
    intro I
    simp [Matroid.disjointSum_indep_iff, Matroid.restrict_indep_iff,
      Set.inter_subset_right, hu]
  constructor
  · intro heq C hC
    by_contra hn
    have hnX : ¬ C ⊆ X := fun h => hn (Or.inl h)
    have hnY : ¬ C ⊆ Y := fun h => hn (Or.inr h)
    have hsX : C ∩ X ⊂ C := by
      refine lt_of_le_of_ne Set.inter_subset_left ?_
      intro h
      exact hnX (h ▸ Set.inter_subset_right)
    have hsY : C ∩ Y ⊂ C := by
      refine lt_of_le_of_ne Set.inter_subset_left ?_
      intro h
      exact hnY (h ▸ Set.inter_subset_right)
    have hi := (hind C).mpr
      ⟨hC.ssubset_indep hsX, hC.ssubset_indep hsY, hC.subset_ground⟩
    exact hC.not_indep (heq.symm ▸ hi)
  · intro hs
    apply Matroid.ext_indep
    · simpa using hu.symm
    intro I hI
    rw [hind]
    constructor
    · intro hi
      exact ⟨hi.subset Set.inter_subset_left, hi.subset Set.inter_subset_left, hI⟩
    · rintro ⟨hiX, hiY, _⟩
      apply (Matroid.indep_iff_forall_subset_not_isCircuit hI).mpr
      intro C hCI hC
      rcases hs C hC with hCX | hCY
      · exact hC.not_indep (hiX.subset (fun _ hx => ⟨hCI hx, hCX hx⟩))
      · exact hC.not_indep (hiY.subset (fun _ hx => ⟨hCI hx, hCY hx⟩))

#print axioms matroid_disjointSum_restrict_iff

def MatroidNontrivialDirectDecomposition (M : Matroid α) : Prop :=
  ∃ (N P : Matroid α) (hd : Disjoint N.E P.E),
    N.E.Nonempty ∧ P.E.Nonempty ∧ M = N.disjointSum P hd

theorem matroid_disjointSum_restrict_left (N P : Matroid α)
    (hd : Disjoint N.E P.E) :
    (N.disjointSum P hd) ↾ N.E = N := by
  refine Matroid.ext_indep ?_ ?_
  · rfl
  intro I hI
  change I ⊆ N.E at hI
  have hiN : I ∩ N.E = I := Set.inter_eq_left.mpr hI
  have hiP : I ∩ P.E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hd (hI hx.1) hx.2
  simp [Matroid.restrict_indep_iff, Matroid.disjointSum_indep_iff,
    hiN, hiP, hI, hI.trans Set.subset_union_left]

theorem matroid_disjointSum_restrict_right (N P : Matroid α)
    (hd : Disjoint N.E P.E) :
    (N.disjointSum P hd) ↾ P.E = P := by
  refine Matroid.ext_indep ?_ ?_
  · rfl
  intro I hI
  change I ⊆ P.E at hI
  have hiP : I ∩ P.E = I := Set.inter_eq_left.mpr hI
  have hiN : I ∩ N.E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hd hx.2 (hI hx.1)
  simp [Matroid.restrict_indep_iff, Matroid.disjointSum_indep_iff,
    hiN, hiP, hI, hI.trans Set.subset_union_right]

theorem matroid_nontrivialDirectDecomposition_iff (M : Matroid α) :
    MatroidNontrivialDirectDecomposition M ↔
      ∃ X Y : Set α, MatroidCircuitSeparatingPartition M X Y := by
  constructor
  · rintro ⟨N, P, hd, hN, hP, rfl⟩
    have hu : N.E ∪ P.E = (N.disjointSum P hd).E :=
      Matroid.disjointSum_ground_eq.symm
    refine ⟨N.E, P.E, hN, hP, hd, hu, ?_⟩
    apply (matroid_disjointSum_restrict_iff _ _ _ hd hu).mp
    apply Matroid.ext_indep
    · simp
    intro I hI
    simp only [Matroid.disjointSum_indep_iff, Matroid.restrict_ground_eq]
    simp [matroid_disjointSum_restrict_left N P hd, matroid_disjointSum_restrict_right N P hd]
  · rintro ⟨X, Y, hX, hY, hd, hu, hs⟩
    refine ⟨M ↾ X, M ↾ Y, hd, hX, hY, ?_⟩
    exact (matroid_disjointSum_restrict_iff M X Y hd hu).mpr hs

theorem matroidCircuitConnected_iff_indecomposable (M : Matroid α) [M.Finite] :
    MatroidCircuitConnected M ↔ ¬ MatroidNontrivialDirectDecomposition M := by
  rw [matroid_nontrivialDirectDecomposition_iff]
  exact matroidCircuitConnected_iff_no_separatingPartition M

theorem matroidCircuitConnected_of_subsingleton (M : Matroid α)
    (h : Subsingleton M.E) : MatroidCircuitConnected M := by
  intro e f
  exact Or.inl (h.elim e f)

theorem matroidCircuitConnected_of_empty_ground (M : Matroid α)
    (h : M.E = ∅) : MatroidCircuitConnected M := by
  intro e f
  have he : e.val ∈ (∅ : Set α) := h ▸ e.property
  exact False.elim he

theorem matroidCircuitConnected_of_singleton_ground (M : Matroid α)
    (a : α) (h : M.E = {a}) : MatroidCircuitConnected M := by
  intro e f
  have he : e.val ∈ ({a} : Set α) := h ▸ e.property
  have hf : f.val ∈ ({a} : Set α) := h ▸ f.property
  exact Or.inl (Subtype.ext ((Set.mem_singleton_iff.mp he).trans
    (Set.mem_singleton_iff.mp hf).symm))

#print axioms MatroidNontrivialDirectDecomposition
#print axioms matroid_disjointSum_restrict_left
#print axioms matroid_disjointSum_restrict_right
#print axioms matroid_nontrivialDirectDecomposition_iff
#print axioms matroidCircuitConnected_iff_indecomposable
#print axioms matroidCircuitConnected_of_subsingleton
#print axioms matroidCircuitConnected_of_empty_ground
#print axioms matroidCircuitConnected_of_singleton_ground

end MatroidConnectivity

end Theorie.Matroides

namespace Theorie.Matroides

open scoped Matroid

section ComponentRestrictions
variable {α : Type*}

theorem sameMatroidComponent_of_restrict_connected
    (M : Matroid α) (S : Set α) (hS : S ⊆ M.E)
    (hc : MatroidCircuitConnected (M ↾ S))
    (e f : M.E) (he : e.val ∈ S) (hf : f.val ∈ S) :
    SameMatroidComponent M e f := by
  let x : (M ↾ S).E := ⟨e.val, by simpa using he⟩
  let y : (M ↾ S).E := ⟨f.val, by simpa using hf⟩
  rcases hc x y with hxy | ⟨C, hC, hx, hy⟩
  · exact Or.inl (Subtype.ext (congrArg (fun z : (M ↾ S).E => z.val) hxy))
  · exact Or.inr ⟨C, ((Matroid.restrict_isCircuit_iff hS).mp hC).1, hx, hy⟩

def matroidComponentSupport (M : Matroid α) (e : M.E) : Set α :=
  Set.image Subtype.val (matroidComponent M e)

theorem matroidComponentSupport_subset_ground (M : Matroid α) (e : M.E) :
    matroidComponentSupport M e ⊆ M.E := by
  rintro _ ⟨f, _, rfl⟩
  exact f.property

theorem mem_matroidComponentSupport_iff (M : Matroid α) (e f : M.E) :
    f.val ∈ matroidComponentSupport M e ↔ SameMatroidComponent M e f := by
  constructor
  · rintro ⟨g, hg, hgf⟩
    have heq : g = f := Subtype.ext hgf
    exact heq ▸ hg
  · intro h
    exact ⟨f, h, rfl⟩

theorem matroid_restrict_component_connected (M : Matroid α) [M.Finite] (e : M.E) :
    MatroidCircuitConnected (M ↾ matroidComponentSupport M e) := by
  let S := matroidComponentSupport M e
  have hS := matroidComponentSupport_subset_ground M e
  intro x y
  have hx : x.val ∈ S := by simpa using x.property
  have hy : y.val ∈ S := by simpa using y.property
  let a : M.E := ⟨x.val, hS hx⟩
  let b : M.E := ⟨y.val, hS hy⟩
  have ha := (mem_matroidComponentSupport_iff M e a).mp hx
  have hb := (mem_matroidComponentSupport_iff M e b).mp hy
  have hab := sameMatroidComponent_trans M (sameMatroidComponent_symm M ha) hb
  rcases hab with hab | ⟨C, hC, hCa, hCb⟩
  · exact Or.inl (Subtype.ext (congrArg (fun z : M.E => z.val) hab))
  · have hCS : C ⊆ S := by
      intro z hz
      let c : M.E := ⟨z, hC.subset_ground hz⟩
      have hac : SameMatroidComponent M a c := Or.inr ⟨C, hC, hCa, hz⟩
      exact (mem_matroidComponentSupport_iff M e c).mpr
        (sameMatroidComponent_trans M ha hac)
    exact Or.inr ⟨C, (Matroid.restrict_isCircuit_iff hS).mpr ⟨hC, hCS⟩, hCa, hCb⟩

#print axioms sameMatroidComponent_of_restrict_connected
#print axioms matroidComponentSupport
#print axioms matroidComponentSupport_subset_ground
#print axioms mem_matroidComponentSupport_iff
#print axioms matroid_restrict_component_connected

end ComponentRestrictions

end Theorie.Matroides

namespace Theorie.Matroides

open scoped Matroid

section MaximalConnectedRestrictions
variable {α : Type*}

theorem matroidComponentSupport_nonempty (M : Matroid α) (e : M.E) :
    (matroidComponentSupport M e).Nonempty := by
  exact ⟨e.val, (mem_matroidComponentSupport_iff M e e).mpr (Or.inl rfl)⟩

theorem subset_matroidComponentSupport_of_restrict_connected
    (M : Matroid α) (S : Set α) (hS : S ⊆ M.E)
    (hc : MatroidCircuitConnected (M ↾ S))
    (e : M.E) (he : e.val ∈ S) :
    S ⊆ matroidComponentSupport M e := by
  intro f hf
  let g : M.E := ⟨f, hS hf⟩
  exact (mem_matroidComponentSupport_iff M e g).mpr
    (sameMatroidComponent_of_restrict_connected M S hS hc e g he hf)

def IsMaximalConnectedRestriction (M : Matroid α) (S : Set α) : Prop :=
  S.Nonempty ∧ S ⊆ M.E ∧ MatroidCircuitConnected (M ↾ S) ∧
    ∀ T : Set α, S ⊆ T → T ⊆ M.E →
      MatroidCircuitConnected (M ↾ T) → T = S

theorem matroidComponentSupport_isMaximalConnectedRestriction (M : Matroid α) [M.Finite] (e : M.E) :
    IsMaximalConnectedRestriction M (matroidComponentSupport M e) := by
  refine ⟨matroidComponentSupport_nonempty M e,
    matroidComponentSupport_subset_ground M e,
    matroid_restrict_component_connected M e, ?_⟩
  intro T hST hTE hc
  apply Set.Subset.antisymm _ hST
  apply subset_matroidComponentSupport_of_restrict_connected M T hTE hc e
  exact hST ((mem_matroidComponentSupport_iff M e e).mpr (Or.inl rfl))

theorem isMaximalConnectedRestriction_iff_componentSupport (M : Matroid α) [M.Finite] (S : Set α) :
    IsMaximalConnectedRestriction M S ↔
      ∃ e : M.E, S = matroidComponentSupport M e := by
  constructor
  · rintro ⟨hne, hS, hc, hmax⟩
    obtain ⟨x, hx⟩ := hne
    let e : M.E := ⟨x, hS hx⟩
    have hsub := subset_matroidComponentSupport_of_restrict_connected M S hS hc e hx
    exact ⟨e, (hmax _ hsub (matroidComponentSupport_subset_ground M e)
      (matroid_restrict_component_connected M e)).symm⟩
  · rintro ⟨e, rfl⟩
    exact matroidComponentSupport_isMaximalConnectedRestriction M e

#print axioms matroidComponentSupport_nonempty
#print axioms subset_matroidComponentSupport_of_restrict_connected
#print axioms IsMaximalConnectedRestriction
#print axioms matroidComponentSupport_isMaximalConnectedRestriction
#print axioms isMaximalConnectedRestriction_iff_componentSupport

end MaximalConnectedRestrictions

end Theorie.Matroides


namespace Theorie.Matroides

open scoped Matroid

section ElementaryComponents
variable {α : Type*}

theorem matroidComponent_eq_singleton_of_isLoop (M : Matroid α)
    (e : M.E) (he : M.IsLoop e.val) :
    matroidComponent M e = {e} := by
  ext f
  constructor
  · intro hf
    change SameMatroidComponent M e f at hf
    rcases hf with h | ⟨C, hC, heC, hfC⟩
    · exact Set.mem_singleton_iff.mpr h.symm
    · have hCE := he.eq_of_isCircuit_mem hC heC
      rw [hCE] at hfC
      exact Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hfC))
  · intro hf
    have h := Set.mem_singleton_iff.mp hf
    exact Or.inl h.symm

theorem matroidComponent_eq_singleton_of_isColoop (M : Matroid α)
    (e : M.E) (he : M.IsColoop e.val) :
    matroidComponent M e = {e} := by
  ext f
  constructor
  · intro hf
    change SameMatroidComponent M e f at hf
    rcases hf with h | ⟨C, hC, heC, _⟩
    · exact Set.mem_singleton_iff.mpr h.symm
    · exact False.elim (he.notMem_isCircuit hC heC)
  · intro hf
    exact Or.inl (Set.mem_singleton_iff.mp hf).symm

theorem matroidComponent_eq_singleton_iff (M : Matroid α) (e : M.E) :
    matroidComponent M e = {e} ↔ M.IsLoop e.val ∨ M.IsColoop e.val := by
  classical
  constructor
  · intro h
    by_cases hl : M.IsLoop e.val
    · exact Or.inl hl
    · right
      apply (Matroid.isColoop_iff_forall_notMem_isCircuit e.property).mpr
      intro C hC heC
      apply hl
      apply Matroid.singleton_isCircuit.mp
      have hCE : C = {e.val} := by
        ext x
        constructor
        · intro hx
          let f : M.E := ⟨x, hC.subset_ground hx⟩
          have hf : f ∈ matroidComponent M e := Or.inr ⟨C, hC, heC, hx⟩
          rw [h] at hf
          exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp hf))
        · intro hx
          exact (Set.mem_singleton_iff.mp hx).symm ▸ heC
      exact hCE ▸ hC
  · rintro (hl | hc)
    · exact matroidComponent_eq_singleton_of_isLoop M e hl
    · exact matroidComponent_eq_singleton_of_isColoop M e hc

#print axioms matroidComponent_eq_singleton_of_isLoop
#print axioms matroidComponent_eq_singleton_of_isColoop
#print axioms matroidComponent_eq_singleton_iff

end ElementaryComponents

section NontrivialConnectedMatroids
variable {α : Type*}

theorem matroidComponent_eq_univ_of_connected (M : Matroid α)
    (hc : MatroidCircuitConnected M) (e : M.E) :
    matroidComponent M e = Set.univ := by
  ext f
  exact ⟨fun _ => Set.mem_univ f, fun _ => hc e f⟩

theorem matroid_noLoop_noColoop_of_connected (M : Matroid α)
    (hc : MatroidCircuitConnected M) (e f : M.E) (hne : e ≠ f) :
    ¬ M.IsLoop e.val ∧ ¬ M.IsColoop e.val := by
  have hn : matroidComponent M e ≠ {e} := by
    intro h
    have hf : f ∈ matroidComponent M e := hc e f
    rw [h] at hf
    exact hne (Set.mem_singleton_iff.mp hf).symm
  constructor
  · intro hl
    exact hn ((matroidComponent_eq_singleton_iff M e).mpr (Or.inl hl))
  · intro hk
    exact hn ((matroidComponent_eq_singleton_iff M e).mpr (Or.inr hk))

#print axioms matroidComponent_eq_univ_of_connected
#print axioms matroid_noLoop_noColoop_of_connected

end NontrivialConnectedMatroids

section EmbeddingConnectedness
variable {α β : Type*}

theorem matroid_mapEmbedding_connected_iff (M : Matroid α)
    (f : α ↪ β) :
    MatroidCircuitConnected (M.mapEmbedding f) ↔ MatroidCircuitConnected M := by
  constructor
  · intro hc a b
    let x : (M.mapEmbedding f).E := ⟨f a.val, ⟨a.val, a.property, rfl⟩⟩
    let y : (M.mapEmbedding f).E := ⟨f b.val, ⟨b.val, b.property, rfl⟩⟩
    rcases hc x y with hxy | ⟨D, hD, hx, hy⟩
    · exact Or.inl (Subtype.ext (f.injective
      (congrArg (fun z : (M.mapEmbedding f).E => z.val) hxy)))
    · let C := Set.preimage f D
      have hR : D ⊆ Set.range f := hD.subset_ground.trans (Set.image_subset_range _ _)
      have hEq : Set.image f C = D := Set.image_preimage_eq_iff.mpr hR
      have hCE : C ⊆ M.E := by
        intro z hz
        obtain ⟨w, hw, heq⟩ := hD.subset_ground hz
        exact f.injective heq ▸ hw
      have hC : M.IsCircuit C :=
        (matroid_mapEmbedding_image_isCircuit_iff M f C hCE).mp (hEq.symm ▸ hD)
      exact Or.inr ⟨C, hC, hx, hy⟩
  · intro hc x y
    obtain ⟨a, ha, hax⟩ := x.property
    obtain ⟨b, hb, hby⟩ := y.property
    let u : M.E := ⟨a, ha⟩
    let v : M.E := ⟨b, hb⟩
    rcases hc u v with huv | ⟨C, hC, hu, hv⟩
    · have hab : a = b := congrArg (fun z : M.E => z.val) huv
      exact Or.inl (Subtype.ext (hax.symm.trans ((congrArg f hab).trans hby)))
    · exact Or.inr ⟨Set.image f C,
        (matroid_mapEmbedding_image_isCircuit_iff M f C hC.subset_ground).mpr hC,
        ⟨a, hu, hax⟩, ⟨b, hv, hby⟩⟩

#print axioms matroid_mapEmbedding_connected_iff

end EmbeddingConnectedness

end Theorie.Matroides
