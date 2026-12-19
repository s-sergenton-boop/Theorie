import Certification.WeightedTriangle

/-! # WeightedDisconnected regression certificates — IX.J.2 -/

open scoped BigOperators Matrix
namespace Theorie.Reseaux.Elementary

/-- H4. Two disjoint components, each consisting of one indexed edge. -/
def twoComponentNetwork : Network (Fin 4) (Fin 2) where
  tail e := if e = 0 then 0 else 2
  head e := if e = 0 then 1 else 3

/-- H4. The whole disconnected network has zero weighted tree sum. -/
theorem twoComponent_weightedTreeSum {R : Type*} [CommRing R] (x y : R) :
    twoComponentNetwork.weightedSpanningTreeSum 3 (fun e => if e = 0 then x else y) = 0 := by
  classical
  rw [← Network.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum]
  let e : Fin 3 ≃ {v : Fin 4 // v ∉ ({3} : Finset (Fin 4))} :=
    { toFun := fun i => ⟨if i = 0 then 0 else if i = 1 then 1 else 2, by fin_cases i <;> decide⟩
      invFun := fun v => if v.val = 0 then 0 else if v.val = 1 then 1 else 2
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        intro v
        apply Subtype.ext
        rcases v with ⟨v, hv⟩
        fin_cases v
        · rfl
        · rfl
        · rfl
        · exact (hv (by decide)).elim }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
  norm_num [e, Network.weightedReducedLaplacian, Network.weightedLaplacian_apply,
    Network.incidence, twoComponentNetwork, Fin.sum_univ_succ,
    (show (2 : Fin 4) ≠ 0 from by decide), (show (2 : Fin 4) ≠ 1 from by decide),
    (show (3 : Fin 4) ≠ 0 from by decide), (show (3 : Fin 4) ≠ 1 from by decide),
    (show (3 : Fin 4) ≠ 2 from by decide)]

/-- H4. One root in each component gives the product of both edge weights. -/
theorem twoComponent_weightedForestSum {R : Type*} [CommRing R] (x y : R) :
    twoComponentNetwork.weightedRootedForestSum {1, 3} (fun e => if e = 0 then x else y) = x * y := by
  classical
  rw [← Network.weightedReducedLaplacian_det_eq_rootedForestSum]
  let e : Fin 2 ≃ {v : Fin 4 // v ∉ ({1, 3} : Finset (Fin 4))} :=
    { toFun := fun i => ⟨if i = 0 then 0 else 2, by fin_cases i <;> decide⟩
      invFun := fun v => if v.val = 0 then 0 else 1
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by
        intro v
        apply Subtype.ext
        rcases v with ⟨v, hv⟩
        fin_cases v
        · rfl
        · exact (hv (by decide)).elim
        · rfl
        · exact (hv (by decide)).elim }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  norm_num [e, Network.weightedReducedLaplacian, Network.weightedLaplacian_apply,
    Network.incidence, twoComponentNetwork, Fin.sum_univ_succ,
    (show (2 : Fin 4) ≠ 0 from by decide), (show (2 : Fin 4) ≠ 1 from by decide),
    (show (3 : Fin 4) ≠ 0 from by decide), (show (3 : Fin 4) ≠ 2 from by decide), (show (0 : Fin 4) ≠ 2 from by decide), (show (1 : Fin 4) ≠ 2 from by decide)]

#print axioms Theorie.Reseaux.Elementary.twoComponentNetwork
#print axioms Theorie.Reseaux.Elementary.twoComponent_weightedTreeSum
#print axioms Theorie.Reseaux.Elementary.twoComponent_weightedForestSum


/-- H4. Removing either edge isolates its initial vertex. -/
theorem twoComponent_bridge (e : Fin 2) :
    ¬ (twoComponentNetwork.restrictEdges (Finset.univ.erase e)).Reaches
      (twoComponentNetwork.tail e) (twoComponentNetwork.head e) := by
  intro h
  have hi : ∀ v, (twoComponentNetwork.restrictEdges (Finset.univ.erase e)).Reaches
      (twoComponentNetwork.tail e) v → v = twoComponentNetwork.tail e := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ hs ih =>
      rcases hs with ⟨f, ht, hh⟩ | ⟨f, ht, hh⟩
      · rw [ih] at ht
        rcases f with ⟨f, hf⟩
        have hn := (Finset.mem_erase.mp hf).1
        change twoComponentNetwork.tail f = twoComponentNetwork.tail e at ht
        exfalso
        fin_cases e <;> fin_cases f <;> simp_all [twoComponentNetwork]
      · rw [ih] at hh
        rcases f with ⟨f, hf⟩
        change twoComponentNetwork.head f = twoComponentNetwork.tail e at hh
        exfalso
        fin_cases e <;> fin_cases f <;> simp_all [twoComponentNetwork]
  have he := hi _ h
  fin_cases e <;> simp_all [twoComponentNetwork]

/-- H4. Both indexed edges form a forest. -/
theorem twoComponent_univ_forest :
    twoComponentNetwork.IsEdgeForest Finset.univ := by
  intro e _
  exact twoComponent_bridge e

/-- H4. The full edge set is the unique graphic basis. -/
theorem twoComponent_edgeBases :
    twoComponentNetwork.edgeBases Finset.univ = {Finset.univ} := by
  classical
  ext T
  rw [Finset.mem_singleton, Network.mem_edgeBases_iff_maximalForest]
  constructor
  · rintro ⟨_, _, hm⟩
    apply Finset.eq_univ_of_forall
    intro e
    by_contra hn
    apply hm e (Finset.mem_univ e) hn
    apply (twoComponentNetwork.isEdgeIndependent_iff_forest _).mp
    exact ((twoComponentNetwork.isEdgeIndependent_iff_forest _).mpr
      twoComponent_univ_forest).mono (Finset.subset_univ _)
  · intro h
    subst T
    exact ⟨Finset.subset_univ _, twoComponent_univ_forest,
      fun e he hn => (hn he).elim⟩

/-- H4. The basis polynomial is the product of the two variables. -/
theorem twoComponent_basisPolynomial :
    twoComponentNetwork.basisPolynomial Finset.univ =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
  classical
  simp [Network.basisPolynomial, twoComponent_edgeBases, edgeSetWeight, Fin.prod_univ_succ]

/-- H4. The tree polynomial vanishes. -/
theorem twoComponent_treePolynomial :
    twoComponentNetwork.spanningTreePolynomial 3 = 0 := by
  unfold Network.spanningTreePolynomial
  have h : (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) =
      (fun e => if e = 0 then MvPolynomial.X 0 else MvPolynomial.X 1) := by
    funext e
    fin_cases e <;> rfl
  rw [h, twoComponent_weightedTreeSum]

/-- H4. One root per component recovers the basis polynomial. -/
theorem twoComponent_forestPolynomial :
    twoComponentNetwork.rootedForestPolynomial {1, 3} =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
  unfold Network.rootedForestPolynomial
  have h : (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ) =
      (fun e => if e = 0 then MvPolynomial.X 0 else MvPolynomial.X 1) := by
    funext e
    fin_cases e <;> rfl
  rw [h, twoComponent_weightedForestSum]
  rfl

#print axioms Theorie.Reseaux.Elementary.twoComponent_bridge
#print axioms Theorie.Reseaux.Elementary.twoComponent_univ_forest
#print axioms Theorie.Reseaux.Elementary.twoComponent_edgeBases
#print axioms Theorie.Reseaux.Elementary.twoComponent_basisPolynomial
#print axioms Theorie.Reseaux.Elementary.twoComponent_treePolynomial
#print axioms Theorie.Reseaux.Elementary.twoComponent_forestPolynomial

end Theorie.Reseaux.Elementary
