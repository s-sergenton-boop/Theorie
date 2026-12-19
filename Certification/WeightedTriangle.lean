import Certification.WeightedSeriesMixed
import Graphes.BasisPolynomialMinors
import Reseaux.TransferRegression

/-! # WeightedTriangle regression certificates — IX.J.2 -/

open scoped BigOperators Matrix
namespace Theorie.Reseaux.Elementary

/-- H3. Exact weighted tree sum of the historical polar completion. -/
theorem triangle_weightedTreeSum {R : Type*} [CommRing R] (x y z : R) :
    ((seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2).weightedSpanningTreeSum 2
      (fun e => Option.elim e z (fun f => Sum.elim (fun _ => x) (fun _ => y) f)) =
      x * y + x * z + y * z := by
  classical
  rw [← Network.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
  let e : Fin 2 ≃ {v : Fin 3 // v ∉ ({2} : Finset (Fin 3))} :=
    { toFun := fun i => ⟨if i = 0 then 0 else 1, by fin_cases i <;> decide⟩
      invFun := fun v => if v.val = 0 then 0 else 1
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        intro v
        apply Subtype.ext
        rcases v with ⟨v, hv⟩
        fin_cases v
        · rfl
        · rfl
        · exact (hv (by decide)).elim }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  norm_num [e, Network.weightedReducedLaplacian, Network.weightedLaplacian_apply,
    Network.incidence, Network.addPolarEdge, seriesNetwork, Fintype.sum_option,
    Fintype.sum_sum_type, (show (2 : Fin 3) ≠ 0 from by decide),
    (show (2 : Fin 3) ≠ 1 from by decide)]
  ring

/-- H3. The three indexed edge variables give the triangle polynomial. -/
theorem triangle_treePolynomial :
    ((seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2).spanningTreePolynomial 2 =
      MvPolynomial.X (some (Sum.inl 0)) * MvPolynomial.X (some (Sum.inr 0)) +
      MvPolynomial.X (some (Sum.inl 0)) * MvPolynomial.X none +
      MvPolynomial.X (some (Sum.inr 0)) * MvPolynomial.X none := by
  unfold Network.spanningTreePolynomial
  have h : (MvPolynomial.X : Option (Fin 1 ⊕ Fin 1) → MvPolynomial (Option (Fin 1 ⊕ Fin 1)) ℤ) =
      (fun e => Option.elim e (MvPolynomial.X none)
        (fun f => Sum.elim (fun _ => MvPolynomial.X (some (Sum.inl 0)))
          (fun _ => MvPolynomial.X (some (Sum.inr 0))) f)) := by
    funext e
    cases e with
    | none => rfl
    | some f => cases f with
      | inl i => fin_cases i; rfl
      | inr i => fin_cases i; rfl
  rw [h, triangle_weightedTreeSum]
  rfl

/-- H3. Every supported monomial of the triangle has total degree two. -/
theorem triangle_treePolynomial_homogeneous
    (d : Option (Fin 1 ⊕ Fin 1) →₀ ℕ)
    (hd : d ∈ (((seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2).spanningTreePolynomial 2).support) :
    (∑ e ∈ d.support, d e) = 2 := by
  rw [Network.spanningTreePolynomial_support_degree _ _ _ hd]
  decide

#print axioms Theorie.Reseaux.Elementary.triangle_weightedTreeSum
#print axioms Theorie.Reseaux.Elementary.triangle_treePolynomial
#print axioms Theorie.Reseaux.Elementary.triangle_treePolynomial_homogeneous


/-- H3. Exact coefficients indexed by characteristic edge exponents. -/
theorem triangle_treePolynomial_coeff (A : Finset (Option (Fin 1 ⊕ Fin 1))) :
    MvPolynomial.coeff (edgeSetExponent A)
      (((seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2).spanningTreePolynomial 2) =
      if A ∈ ((seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2).spanningTrees 2
      then 1 else 0 :=
  Network.spanningTreePolynomial_coeff_edgeSet _ _ _

/-- H3. The historical triangle is connected. -/
theorem triangle_reaches_bottom :
    ∀ v, ((seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2).Reaches v 2 := by
  intro v
  fin_cases v
  · exact Relation.ReflTransGen.single (Or.inl ⟨none, rfl, rfl⟩)
  · exact Relation.ReflTransGen.single (Or.inl ⟨some (Sum.inr 0), rfl, rfl⟩)
  · exact Relation.ReflTransGen.refl

/-- H3. Deletion-contraction of the polar edge in the historical triangle. -/
theorem triangle_treePolynomial_delete_contract :
    let G := (seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2
    G.spanningTreePolynomial 2 =
      MvPolynomial.rename (Subtype.val : ↥(Finset.univ.erase (none : Option (Fin 1 ⊕ Fin 1))) → Option (Fin 1 ⊕ Fin 1))
        ((G.deleteEdge none).basisPolynomial Finset.univ) +
      MvPolynomial.X none * MvPolynomial.rename
        (Subtype.val : ↥(Finset.univ.erase (none : Option (Fin 1 ⊕ Fin 1))) → Option (Fin 1 ⊕ Fin 1))
        ((G.contractEdge none).basisPolynomial Finset.univ) := by
  classical
  dsimp only
  let G := (seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2
  have hl : G.tail none ≠ G.head none := by decide
  have hb : (G.deleteEdge none).Reaches (G.tail none) (G.head none) := by
    have h₁ : (G.deleteEdge none).Reaches 0 1 :=
      Relation.ReflTransGen.single (Or.inl ⟨⟨some (Sum.inl 0), by simp⟩, rfl, rfl⟩)
    have h₂ : (G.deleteEdge none).Reaches 1 2 :=
      Relation.ReflTransGen.single (Or.inl ⟨⟨some (Sum.inr 0), by simp⟩, rfl, rfl⟩)
    exact h₁.trans h₂
  rw [← G.basisPolynomial_univ_eq_spanningTreePolynomial 2 triangle_reaches_bottom]
  exact G.basisPolynomial_ordinary none hl hb

#print axioms Theorie.Reseaux.Elementary.triangle_treePolynomial_coeff
#print axioms Theorie.Reseaux.Elementary.triangle_reaches_bottom
#print axioms Theorie.Reseaux.Elementary.triangle_treePolynomial_delete_contract

end Theorie.Reseaux.Elementary
