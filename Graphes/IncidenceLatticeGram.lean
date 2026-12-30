import Graphes.FundamentalIntegralBases
import Mathlib.Analysis.InnerProductSpace.GramMatrix

noncomputable section

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators Matrix

section IntegralGram

variable {E : Type*} [Fintype E]

/-- The ambient integral dot product restricted to an integral lattice. -/
def integralLatticeBilin (L : Submodule ℤ (E → ℤ)) :
    LinearMap.BilinForm ℤ L :=
  LinearMap.BilinForm.comp (dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (E → ℤ)) L.subtype L.subtype

/-- The restricted bilinear form is the integral edgewise scalar product. -/
theorem integralLatticeBilin_apply (L : Submodule ℤ (E → ℤ)) (x y : L) :
    integralLatticeBilin L x y = ∑ e, x.val e * y.val e := by
  rfl

/-- The integral Gram matrix of an arbitrary finite integral lattice basis. -/
def integralGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) : Matrix ι ι ℤ :=
  (integralLatticeBilin L).toMatrix p

/-- Gram entries are the integral scalar products of the basis vectors. -/
theorem integralGram_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) (i j : ι) :
    integralGram p i j = ∑ e, (p i).val e * (p j).val e := by
  rw [integralGram, LinearMap.BilinForm.toMatrix_apply, integralLatticeBilin_apply]

/-- Integral Gram entries agree with the Euclidean scalar product after embedding. -/
theorem integralGram_real_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) (i j : ι) :
    (integralGram p i j : ℝ) =
      inner ℝ (integralEmbedding (p i).val) (integralEmbedding (p j).val) := by
  rw [integralGram_apply, integralEmbedding_inner]

end IntegralGram


section IntegralGramCongruence

variable {E : Type*} [Fintype E]

/-- Gram matrices transform by integral congruence under arbitrary finite basis changes. -/
theorem integralGram_change_basis {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : Submodule ℤ (E → ℤ)}
    (p : Module.Basis ι ℤ L) (q : Module.Basis κ ℤ L) :
    (p.toMatrix q)ᵀ * integralGram p * p.toMatrix q = integralGram q := by
  unfold integralGram
  exact LinearMap.BilinForm.toMatrix_mul_basis_toMatrix p q (integralLatticeBilin L)

/-- The integral Gram determinant is invariant under integral basis changes. -/
theorem integralGram_det_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p q : Module.Basis ι ℤ L) :
    (integralGram p).det = (integralGram q).det := by
  rw [← integralGram_change_basis p q, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  have h := integralBasis_toMatrix_det_sq p q
  calc
    (integralGram p).det = (integralGram p).det * 1 := by ring
    _ = (integralGram p).det * (p.toMatrix q).det ^ 2 := by rw [h]
    _ = (p.toMatrix q).det * (integralGram p).det * (p.toMatrix q).det := by ring

/-- Gram matrices are symmetric. -/
theorem integralGram_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    (integralGram p)ᵀ = integralGram p := by
  ext i j
  rw [Matrix.transpose_apply, integralGram_apply, integralGram_apply]
  apply Finset.sum_congr rfl
  intro e _
  exact mul_comm _ _

end IntegralGramCongruence


section IntegralGramIndependence

variable {E : Type*} [Fintype E]

/-- Reindexing an integral basis simultaneously reindexes both Gram indices. -/
theorem integralGram_reindex {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) (e : ι ≃ κ) :
    integralGram (p.reindex e) = (integralGram p).submatrix e.symm e.symm := by
  ext i j
  rw [Matrix.submatrix_apply, integralGram_apply, integralGram_apply]
  simp only [Module.Basis.reindex_apply]

/-- The Gram determinant is unchanged by reindexing an integral basis. -/
theorem integralGram_det_reindex {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) (e : ι ≃ κ) :
    (integralGram (p.reindex e)).det = (integralGram p).det := by
  rw [integralGram_reindex, Matrix.det_submatrix_equiv_self]

/-- The Gram determinant is independent of every finite integral basis, including its index type. -/
theorem integralGram_det_eq_general {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {L : Submodule ℤ (E → ℤ)}
    (p : Module.Basis ι ℤ L) (q : Module.Basis κ ℤ L) :
    (integralGram p).det = (integralGram q).det := by
  have hc : Fintype.card κ = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis q, ← Module.finrank_eq_card_basis p]
  let e : κ ≃ ι := Fintype.equivOfCardEq hc
  calc
    (integralGram p).det = (integralGram (q.reindex e)).det :=
      integralGram_det_eq p (q.reindex e)
    _ = (integralGram q).det := integralGram_det_reindex q e

end IntegralGramIndependence

section FundamentalGramIndependence

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The cycle Gram determinant is independent of the spanning tree and root. -/
theorem fundamentalCycleGram_det_independent (G : Network V E) (b c : V)
    (T U : Finset E) (hT : T ∈ G.spanningTrees b) (hU : U ∈ G.spanningTrees c) :
    (integralGram (fundamentalCycleBasis G b T hT)).det =
      (integralGram (fundamentalCycleBasis G c U hU)).det :=
  integralGram_det_eq_general _ _

/-- The cut Gram determinant is independent of the spanning tree and root. -/
theorem fundamentalCutGram_det_independent (G : Network V E) (b c : V)
    (T U : Finset E) (hT : T ∈ G.spanningTrees b) (hU : U ∈ G.spanningTrees c) :
    (integralGram (fundamentalCutBasis G b T hT)).det =
      (integralGram (fundamentalCutBasis G c U hU)).det :=
  integralGram_det_eq_general _ _

end FundamentalGramIndependence


section FundamentalGramExpressions

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The fundamental cycle Gram matrix is the identity plus the transpose product of H. -/
theorem fundamentalCycleGram_eq (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    integralGram (fundamentalCycleBasis G b T hT) =
      1 + (fundamentalMatrix G b T hT)ᵀ * fundamentalMatrix G b T hT := by
  classical
  ext i j
  rw [integralGram_apply, fundamentalCycleBasis_apply, fundamentalCycleBasis_apply]
  rw [← Equiv.sum_comp (treeCotreeEquiv G b T hT), Fintype.sum_sum_type]
  simp only [treeCotreeEquiv_inl, treeCotreeEquiv_inr,
    fundamentalCycleVector_tree, fundamentalCycleVector_cotree,
    neg_mul_neg, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hd : (∑ e : CotreeIndex T, (if e = i then (1 : ℤ) else 0) *
      (if e = j then 1 else 0)) = (1 : Matrix (CotreeIndex T) (CotreeIndex T) ℤ) i j := by
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  rw [hd]
  exact add_comm _ _

/-- The fundamental cut Gram matrix is the identity plus the product of H with its transpose. -/
theorem fundamentalCutGram_eq (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    integralGram (fundamentalCutBasis G b T hT) =
      1 + fundamentalMatrix G b T hT * (fundamentalMatrix G b T hT)ᵀ := by
  classical
  ext i j
  rw [integralGram_apply, fundamentalCutBasis_apply, fundamentalCutBasis_apply]
  rw [← Equiv.sum_comp (treeCotreeEquiv G b T hT), Fintype.sum_sum_type]
  simp only [treeCotreeEquiv_inl, treeCotreeEquiv_inr,
    fundamentalCutVector_tree, fundamentalCutVector_cotree,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hd : (∑ k : GroundIndex b, (if k = i then (1 : ℤ) else 0) *
      (if k = j then 1 else 0)) = (1 : Matrix (GroundIndex b) (GroundIndex b) ℤ) i j := by
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  rw [hd]

end FundamentalGramExpressions


section GramDeterminantEquality

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The fundamental cycle and cut Gram determinants coincide by the Sylvester identity. -/
theorem fundamentalGram_det_eq (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    (integralGram (fundamentalCycleBasis G b T hT)).det =
      (integralGram (fundamentalCutBasis G b T hT)).det := by
  rw [fundamentalCycleGram_eq, fundamentalCutGram_eq]
  exact Matrix.det_one_add_mul_comm (fundamentalMatrix G b T hT)ᵀ (fundamentalMatrix G b T hT)

/-- The cycle and cut Gram determinants coincide for arbitrary integral bases. -/
theorem integralCycleCutGram_det_eq {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : Network V E) (b : V) (T : Finset E) (hT : T ∈ G.spanningTrees b)
    (p : Module.Basis ι ℤ G.intCycleLattice)
    (q : Module.Basis κ ℤ G.intCutLattice) :
    (integralGram p).det = (integralGram q).det := by
  calc
    (integralGram p).det = (integralGram (fundamentalCycleBasis G b T hT)).det :=
      integralGram_det_eq_general _ _
    _ = (integralGram (fundamentalCutBasis G b T hT)).det :=
      fundamentalGram_det_eq G b T hT
    _ = (integralGram q).det := integralGram_det_eq_general _ _

end GramDeterminantEquality


section LaplacianGramFactorization

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The reduced Laplacian splits into the tree and cotree incidence Gram matrices. -/
theorem reducedLaplacian_tree_cotree_gram (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    G.reducedLaplacian {b} ℤ =
      treeIncidence G b T hT * (treeIncidence G b T hT)ᵀ +
        cotreeIncidence G b T * (cotreeIncidence G b T)ᵀ := by
  rw [G.reducedLaplacian_eq_reducedIncidence_gram]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  rw [← Equiv.sum_comp (treeCotreeEquiv G b T hT), Fintype.sum_sum_type]
  simp only [treeCotreeEquiv_inl, treeCotreeEquiv_inr,
    treeIncidence_apply, cotreeIncidence_apply]

/-- The reduced Laplacian is integrally congruent to the fundamental cut Gram matrix. -/
theorem reducedLaplacian_eq_tree_cutGram (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    G.reducedLaplacian {b} ℤ =
      treeIncidence G b T hT * integralGram (fundamentalCutBasis G b T hT) *
        (treeIncidence G b T hT)ᵀ := by
  rw [reducedLaplacian_tree_cotree_gram G b T hT, fundamentalCutGram_eq]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc (treeIncidence G b T hT),
    treeIncidence_mul_fundamentalMatrix]
  rw [Matrix.mul_assoc (cotreeIncidence G b T),
    ← Matrix.transpose_mul, treeIncidence_mul_fundamentalMatrix]

/-- Unimodularity of the tree incidence identifies the Laplacian and cut Gram determinants. -/
theorem reducedLaplacian_det_eq_cutGram_det (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    (G.reducedLaplacian {b} ℤ).det =
      (integralGram (fundamentalCutBasis G b T hT)).det := by
  rw [reducedLaplacian_eq_tree_cutGram G b T hT, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose]
  have h := treeIncidence_det_sq G b T hT
  calc
    (treeIncidence G b T hT).det * (integralGram (fundamentalCutBasis G b T hT)).det *
        (treeIncidence G b T hT).det =
      (treeIncidence G b T hT).det ^ 2 *
        (integralGram (fundamentalCutBasis G b T hT)).det := by ring
    _ = (integralGram (fundamentalCutBasis G b T hT)).det := by rw [h, one_mul]

end LaplacianGramFactorization


section GramSpanningTreeCount

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The fundamental cut Gram determinant equals the number of spanning trees. -/
theorem fundamentalCutGram_det_eq_spanningTrees (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    (integralGram (fundamentalCutBasis G b T hT)).det = ((G.spanningTrees b).card : ℤ) := by
  rw [← reducedLaplacian_det_eq_cutGram_det G b T hT]
  exact G.reducedLaplacian_singleton_det_eq_card_spanningTrees b

/-- The fundamental cycle Gram determinant equals the number of spanning trees. -/
theorem fundamentalCycleGram_det_eq_spanningTrees (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    (integralGram (fundamentalCycleBasis G b T hT)).det = ((G.spanningTrees b).card : ℤ) := by
  rw [fundamentalGram_det_eq G b T hT]
  exact fundamentalCutGram_det_eq_spanningTrees G b T hT

/-- The Gram determinant of every integral cycle basis equals the spanning tree count. -/
theorem integralCycleGram_det_eq_spanningTrees {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (G : Network V E) (b : V) (T : Finset E) (hT : T ∈ G.spanningTrees b)
    (p : Module.Basis ι ℤ G.intCycleLattice) :
    (integralGram p).det = ((G.spanningTrees b).card : ℤ) := by
  rw [integralGram_det_eq_general p (fundamentalCycleBasis G b T hT)]
  exact fundamentalCycleGram_det_eq_spanningTrees G b T hT

/-- The Gram determinant of every integral cut basis equals the spanning tree count. -/
theorem integralCutGram_det_eq_spanningTrees {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (G : Network V E) (b : V) (T : Finset E) (hT : T ∈ G.spanningTrees b)
    (p : Module.Basis ι ℤ G.intCutLattice) :
    (integralGram p).det = ((G.spanningTrees b).card : ℤ) := by
  rw [integralGram_det_eq_general p (fundamentalCutBasis G b T hT)]
  exact fundamentalCutGram_det_eq_spanningTrees G b T hT

end GramSpanningTreeCount

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {E : Type*} [Fintype E]

/-- The Gram determinant of a basis with empty index type is one. -/
theorem integralGram_det_empty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    {L : Submodule ℤ (E → ℤ)} (p : Module.Basis ι ℤ L) :
    (integralGram p).det = 1 := Matrix.det_isEmpty

end
end
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {E : Type*} [Fintype E]

/-- The Gram determinant of the zero lattice is one. -/
theorem zeroIntegralLattice_gram_det :
    (integralGram (Module.Basis.empty (⊥ : Submodule ℤ (E → ℤ)) : Module.Basis (Fin 0) ℤ (⊥ : Submodule ℤ (E → ℤ)))).det = 1 :=
  integralGram_det_empty (Module.Basis.empty (⊥ : Submodule ℤ (E → ℤ)) : Module.Basis (Fin 0) ℤ (⊥ : Submodule ℤ (E → ℤ)))

end
end
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The fundamental cut Gram matrix of a tree is the identity. -/
theorem treeIntegralCutGram_eq_one (G : Network V E) (b : V)
    (hT : Finset.univ ∈ G.spanningTrees b) :
    integralGram (fundamentalCutBasis G b Finset.univ hT) = 1 := by
  classical
  let : IsEmpty (CotreeIndex (Finset.univ : Finset E)) := ⟨fun e => e.property (Finset.mem_univ e.val)⟩
  rw [fundamentalCutGram_eq]
  ext i j
  simp [Matrix.add_apply, Matrix.mul_apply]

/-- The fundamental cut Gram determinant of a tree is one. -/
theorem treeIntegralCutGram_det (G : Network V E) (b : V)
    (hT : Finset.univ ∈ G.spanningTrees b) :
    (integralGram (fundamentalCutBasis G b Finset.univ hT)).det = 1 := by
  rw [treeIntegralCutGram_eq_one, Matrix.det_one]

end
end
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Subsingleton V] [Fintype E] [DecidableEq E]

/-- The fundamental cycle Gram matrix of a single-vertex network is the identity. -/
theorem singleVertex_cycleGram_eq_one (G : Network V E) (b : V) :
    integralGram (fundamentalCycleBasis G b ∅ (singleVertex_empty_mem_spanningTrees G b)) = 1 := by
  classical
  let : IsEmpty (GroundIndex b) := ⟨fun v => v.property (by simp [Subsingleton.elim v.val b])⟩
  rw [fundamentalCycleGram_eq]
  ext i j
  simp [Matrix.add_apply, Matrix.mul_apply]

/-- The cycle Gram determinant of a single-vertex network is one. -/
theorem singleVertex_cycleGram_det (G : Network V E) (b : V) :
    (integralGram (fundamentalCycleBasis G b ∅ (singleVertex_empty_mem_spanningTrees G b))).det = 1 := by
  rw [singleVertex_cycleGram_eq_one, Matrix.det_one]

/-- The cut Gram determinant of a single-vertex network is one. -/
theorem singleVertex_cutGram_det (G : Network V E) (b : V) :
    (integralGram (fundamentalCutBasis G b ∅ (singleVertex_empty_mem_spanningTrees G b))).det = 1 := by
  let : IsEmpty (GroundIndex b) := ⟨fun v => v.property (by simp [Subsingleton.elim v.val b])⟩
  exact integralGram_det_empty _

end
end
end Theorie.Reseaux
