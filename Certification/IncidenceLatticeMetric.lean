import Graphes.IncidenceLatticeCovolume
import Reseaux.TransferRegression
import Reseaux.ElementaryTwoPole

namespace Theorie.Reseaux

open Theorie
open Theorie.Reseaux.Elementary
open scoped BigOperators Matrix


noncomputable section

abbrev TriangleEdge := Option (Fin 1 ⊕ Fin 1)

/-- The historical two-edge series path. -/
def metricTree : Network (Fin 3) (Fin 1 ⊕ Fin 1) :=
  seriesNetwork (Fin 1) (Fin 1)

/-- The historical polar completion of the two-edge series path. -/
def metricTriangle : Network (Fin 3) TriangleEdge :=
  (seriesNetwork (Fin 1) (Fin 1)).addPolarEdge 0 2

/-- The two path edges form the selected triangle spanning tree. -/
def metricTriangleTree : Finset TriangleEdge :=
  {some (Sum.inl 0), some (Sum.inr 0)}

/-- The four-edge cyclically oriented network. -/
def metricCycleFour : Network (Fin 4) (Fin 4) where
  tail e := e
  head e := e + 1

/-- The path obtained by removing the closing edge of the four-cycle. -/
def metricCycleFourTree : Finset (Fin 4) := {0, 1, 2}

/-- The historical triangle has exactly three spanning trees. -/
theorem metricTriangle_tree_count :
    (metricTriangle.spanningTrees 0).card = 3 :=
  triangle_completion_trivial_imperfection.1

/-- The two series edges connect all three triangle vertices to the root. -/
theorem metricTriangleTree_reaches :
    ∀ v : Fin 3, (metricTriangle.restrictEdges metricTriangleTree).Reaches v 0 := by
  intro v
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inr ⟨⟨some (Sum.inl 0), by decide⟩, rfl, rfl⟩)
  · apply Relation.ReflTransGen.tail (b := (1 : Fin 3))
    · exact Relation.ReflTransGen.single (Or.inr ⟨⟨some (Sum.inr 0), by decide⟩, rfl, rfl⟩)
    · exact Or.inr ⟨⟨some (Sum.inl 0), by decide⟩, rfl, rfl⟩

/-- The selected triangle edge set is a spanning tree. -/
theorem metricTriangleTree_mem :
    metricTriangleTree ∈ metricTriangle.spanningTrees 0 := by
  apply (metricTriangle.mem_spanningTrees_iff_reaches_card 0 metricTriangleTree).mpr
  exact ⟨metricTriangleTree_reaches, by decide⟩

end


noncomputable section

/-- The polar incidence column is the sum of the two tree incidence columns. -/
theorem metricTriangle_cotree_eq_tree_mul_one :
    cotreeIncidence metricTriangle 0 metricTriangleTree =
      treeIncidence metricTriangle 0 metricTriangleTree metricTriangleTree_mem *
        (Matrix.of fun (_ : GroundIndex (0 : Fin 3)) (_ : CotreeIndex metricTriangleTree) => (1 : ℤ)) := by
  classical
  ext i j
  rw [Matrix.mul_apply, cotreeIncidence_apply]
  simp only [Matrix.of_apply, mul_one, treeIncidence_apply]
  have hs := Equiv.sum_comp (treeIndexEquiv metricTriangle 0 metricTriangleTree metricTriangleTree_mem) (fun e : ↥metricTriangleTree => metricTriangle.reducedIncidence {0} ℤ i e.val)
  rw [hs]
  clear hs
  have hj : j.val = (none : TriangleEdge) := by
    rcases j with ⟨j, hj⟩
    fin_cases j <;> first | rfl | exact (hj (by decide)).elim
  have hj0 : j = ⟨none, by decide⟩ := Subtype.ext hj
  subst j
  have hi : i = (⟨1, by decide⟩ : GroundIndex (0 : Fin 3)) ∨ i = ⟨2, by decide⟩ := by
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact (hi (by decide)).elim
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Subtype.ext rfl)
  let a : ↥metricTriangleTree := ⟨some (Sum.inl 0), by decide⟩
  let b : ↥metricTriangleTree := ⟨some (Sum.inr 0), by decide⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Subtype.val h
    change some (Sum.inl (0 : Fin 1)) = some (Sum.inr (0 : Fin 1)) at hv
    cases hv
  have hu : (Finset.univ : Finset ↥metricTriangleTree) = {a, b} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases e with ⟨e, he⟩
    fin_cases e
    · have hn : (none : TriangleEdge) ∉ metricTriangleTree := by decide
      exact (hn he).elim
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Subtype.ext rfl)
  rw [hu, Finset.sum_pair hab]
  rcases hi with hi | hi
  · subst i
    change metricTriangle.incidence ℤ 1 none = metricTriangle.incidence ℤ 1 (some (Sum.inl 0)) + metricTriangle.incidence ℤ 1 (some (Sum.inr 0))
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [Network.incidence, metricTriangle, Network.addPolarEdge, seriesNetwork]; simp [h21]
  · subst i
    change metricTriangle.incidence ℤ 2 none = metricTriangle.incidence ℤ 2 (some (Sum.inl 0)) + metricTriangle.incidence ℤ 2 (some (Sum.inr 0))
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    norm_num [Network.incidence, metricTriangle, Network.addPolarEdge, seriesNetwork]; simp [h02, h12]

/-- Every coefficient of the triangle fundamental matrix is one. -/
theorem metricTriangle_fundamentalMatrix_eq :
    fundamentalMatrix metricTriangle 0 metricTriangleTree metricTriangleTree_mem =
      (Matrix.of fun (_ : GroundIndex (0 : Fin 3)) (_ : CotreeIndex metricTriangleTree) => (1 : ℤ)) := by
  unfold fundamentalMatrix
  rw [metricTriangle_cotree_eq_tree_mul_one, ← Matrix.mul_assoc,
    treeIncidence_inverse_mul, Matrix.one_mul]

/-- The triangle cycle Gram matrix has the single coefficient three. -/
theorem metricTriangle_cycleGram_eq :
    integralGram (fundamentalCycleBasis metricTriangle 0 metricTriangleTree metricTriangleTree_mem) =
      (Matrix.of fun (_ _ : CotreeIndex metricTriangleTree) => (3 : ℤ)) := by
  rw [fundamentalCycleGram_eq, metricTriangle_fundamentalMatrix_eq]
  ext i j
  have hc : Fintype.card (GroundIndex (0 : Fin 3)) = 2 := by decide
  have hij : i = j := by
    apply Subtype.ext
    have hi : i.val = (none : TriangleEdge) := by
      rcases i with ⟨i, hi⟩
      fin_cases i <;> first | rfl | exact (hi (by decide)).elim
    have hj : j.val = (none : TriangleEdge) := by
      rcases j with ⟨j, hj⟩
      fin_cases j <;> first | rfl | exact (hj (by decide)).elim
    exact hi.trans hj.symm
  subst j
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, hc]

/-- The triangle cut Gram matrix has diagonal two and off-diagonal one. -/
theorem metricTriangle_cutGram_eq :
    integralGram (fundamentalCutBasis metricTriangle 0 metricTriangleTree metricTriangleTree_mem) =
      (Matrix.of fun (i j : GroundIndex (0 : Fin 3)) => if i = j then (2 : ℤ) else 1) := by
  rw [fundamentalCutGram_eq, metricTriangle_fundamentalMatrix_eq]
  ext i j
  have hc : Fintype.card (CotreeIndex metricTriangleTree) = 1 := by decide
  by_cases h : i = j <;> simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, h, hc]

end


noncomputable section

/-- The triangle cycle Gram determinant is three. -/
theorem metricTriangle_cycleGram_det :
    (integralGram (fundamentalCycleBasis metricTriangle 0 metricTriangleTree metricTriangleTree_mem)).det = 3 := by
  rw [fundamentalCycleGram_det_eq_spanningTrees, metricTriangle_tree_count]
  exact Nat.cast_ofNat

/-- The triangle cut Gram determinant is three. -/
theorem metricTriangle_cutGram_det :
    (integralGram (fundamentalCutBasis metricTriangle 0 metricTriangleTree metricTriangleTree_mem)).det = 3 := by
  rw [fundamentalCutGram_det_eq_spanningTrees, metricTriangle_tree_count]
  exact Nat.cast_ofNat

/-- The geometric cycle covolume of the triangle is the square root of three. -/
theorem metricTriangle_cycleCovolume :
    geometricCovolume metricTriangle.intCycleLattice = Real.sqrt 3 := by
  rw [geometricCycleCovolume_eq_sqrt_spanningTrees metricTriangle 0 metricTriangleTree metricTriangleTree_mem, metricTriangle_tree_count]
  have h : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [h]

/-- The geometric cut covolume of the triangle is the square root of three. -/
theorem metricTriangle_cutCovolume :
    geometricCovolume metricTriangle.intCutLattice = Real.sqrt 3 := by
  rw [geometricCutCovolume_eq_sqrt_spanningTrees metricTriangle 0 metricTriangleTree metricTriangleTree_mem, metricTriangle_tree_count]
  have h : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  rw [h]

end


noncomputable section

/-- The selected three-edge path connects every vertex of the four-cycle to zero. -/
theorem metricCycleFourTree_reaches :
    ∀ v : Fin 4, (metricCycleFour.restrictEdges metricCycleFourTree).Reaches v 0 := by
  intro v
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inr ⟨⟨0, by decide⟩, rfl, rfl⟩)
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inr ⟨⟨1, by decide⟩, rfl, rfl⟩)) (Or.inr ⟨⟨0, by decide⟩, rfl, rfl⟩)
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inr ⟨⟨2, by decide⟩, rfl, rfl⟩)) (Or.inr ⟨⟨1, by decide⟩, rfl, rfl⟩)) (Or.inr ⟨⟨0, by decide⟩, rfl, rfl⟩)

/-- The selected path is a spanning tree of the four-cycle. -/
theorem metricCycleFourTree_mem :
    metricCycleFourTree ∈ metricCycleFour.spanningTrees 0 := by
  rw [Network.mem_spanningTrees_iff_reaches_card]
  exact ⟨metricCycleFourTree_reaches, by decide⟩

end


noncomputable section

/-- The closing edge is the negative sum of the three tree columns. -/
theorem metricCycleFour_cotree_eq_tree_mul_negOne :
    cotreeIncidence metricCycleFour 0 metricCycleFourTree =
      treeIncidence metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem *
        (Matrix.of fun (_ : GroundIndex (0 : Fin 4)) (_ : CotreeIndex metricCycleFourTree) => (-1 : ℤ)) := by
  classical
  ext i j
  rw [Matrix.mul_apply, cotreeIncidence_apply]
  simp only [Matrix.of_apply, mul_neg, mul_one, treeIncidence_apply]
  have hs := Equiv.sum_comp (treeIndexEquiv metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem) (fun e : ↥metricCycleFourTree => -(metricCycleFour.reducedIncidence {0} ℤ i e.val))
  rw [hs]
  clear hs
  have hj : j.val = (3 : Fin 4) := by
    rcases j with ⟨j, hj⟩
    fin_cases j <;> first | rfl | exact (hj (by decide)).elim
  rw [hj]
  let a : ↥metricCycleFourTree := ⟨0, by decide⟩
  let b : ↥metricCycleFourTree := ⟨1, by decide⟩
  let c : ↥metricCycleFourTree := ⟨2, by decide⟩
  have hab : a ≠ b := by decide
  have hac : a ≠ c := by decide
  have hbc : b ≠ c := by decide
  have hu : (Finset.univ : Finset ↥metricCycleFourTree) = {a, b, c} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases e with ⟨e, he⟩
    fin_cases e
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Or.inl (Subtype.ext rfl))
    · exact Or.inr (Or.inr (Subtype.ext rfl))
    · exact (by decide : (3 : Fin 4) ∉ metricCycleFourTree) he |>.elim
  rw [hu, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  change metricCycleFour.incidence ℤ i.val 3 = -(metricCycleFour.incidence ℤ i.val 0) + (-(metricCycleFour.incidence ℤ i.val 1) + -(metricCycleFour.incidence ℤ i.val 2))
  have hi : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact (hi (by decide)).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h0 : (0 : Fin 4) + 1 = 1 := by decide
  have h1 : (1 : Fin 4) + 1 = 2 := by decide
  have h2 : (2 : Fin 4) + 1 = 3 := by decide
  have h3 : (3 : Fin 4) + 1 = 0 := by decide
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  rcases hi with hi | hi | hi <;> rw [hi] <;> simp [Network.incidence, metricCycleFour, h0, h1, h2, h3, h01, h02, h03, h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23]

end


noncomputable section

/-- The fundamental matrix of the oriented four-cycle is constantly minus one. -/
theorem metricCycleFour_fundamentalMatrix_eq :
    fundamentalMatrix metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem =
      (Matrix.of fun (_ : GroundIndex (0 : Fin 4)) (_ : CotreeIndex metricCycleFourTree) => (-1 : ℤ)) := by
  unfold fundamentalMatrix
  rw [metricCycleFour_cotree_eq_tree_mul_negOne, ← Matrix.mul_assoc, treeIncidence_inverse_mul, Matrix.one_mul]

/-- The four-cycle cycle Gram matrix is constantly four on its singleton index. -/
theorem metricCycleFour_cycleGram_eq :
    integralGram (fundamentalCycleBasis metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem) =
      (Matrix.of fun (_ _ : CotreeIndex metricCycleFourTree) => (4 : ℤ)) := by
  rw [fundamentalCycleGram_eq, metricCycleFour_fundamentalMatrix_eq]
  ext i j
  have hc : Fintype.card (GroundIndex (0 : Fin 4)) = 3 := by decide
  have hv (e : CotreeIndex metricCycleFourTree) : e.val = (3 : Fin 4) := by
    rcases e with ⟨e, he⟩
    fin_cases e <;> first | rfl | exact (he (by decide)).elim
  have hij : i = j := Subtype.ext ((hv i).trans (hv j).symm)
  subst j
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, hc]

/-- The four-cycle cut Gram matrix has diagonal two and off-diagonal one. -/
theorem metricCycleFour_cutGram_eq :
    integralGram (fundamentalCutBasis metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem) =
      (Matrix.of fun (i j : GroundIndex (0 : Fin 4)) => if i = j then (2 : ℤ) else 1) := by
  rw [fundamentalCutGram_eq, metricCycleFour_fundamentalMatrix_eq]
  ext i j
  have hc : Fintype.card (CotreeIndex metricCycleFourTree) = 1 := by decide
  by_cases h : i = j <;> simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, h, hc]

end


noncomputable section

/-- The cycle Gram determinant of the four-cycle is four. -/
theorem metricCycleFour_cycleGram_det :
    (integralGram (fundamentalCycleBasis metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem)).det = 4 := by
  classical
  let e : CotreeIndex metricCycleFourTree := ⟨3, by decide⟩
  let : Unique (CotreeIndex metricCycleFourTree) :=
    { default := e
      uniq := fun j => by
        apply Subtype.ext
        rcases j with ⟨j, hj⟩
        fin_cases j <;> first | rfl | exact (hj (by decide)).elim }
  rw [metricCycleFour_cycleGram_eq, Matrix.det_unique]
  rfl

/-- The cut Gram determinant of the four-cycle is four. -/
theorem metricCycleFour_cutGram_det :
    (integralGram (fundamentalCutBasis metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem)).det = 4 := by
  rw [← fundamentalGram_det_eq metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem]
  exact metricCycleFour_cycleGram_det

/-- The four-cycle has exactly four spanning trees. -/
theorem metricCycleFour_tree_count :
    (metricCycleFour.spanningTrees 0).card = 4 := by
  have h := fundamentalCycleGram_det_eq_spanningTrees metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem
  rw [metricCycleFour_cycleGram_det] at h
  exact_mod_cast h.symm

/-- The geometric cycle covolume of the four-cycle is two. -/
theorem metricCycleFour_cycleCovolume :
    geometricCovolume metricCycleFour.intCycleLattice = 2 := by
  have hs := geometricCovolume_sq_eq_gram_det (fundamentalCycleBasis metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem)
  rw [metricCycleFour_cycleGram_det] at hs
  have hp := geometricCovolume_pos metricCycleFour.intCycleLattice
  norm_num at hs
  nlinarith

end


noncomputable section

/-- The geometric cut covolume of the four-cycle is two. -/
theorem metricCycleFour_cutCovolume :
    geometricCovolume metricCycleFour.intCutLattice = 2 := by
  have hs := geometricCovolume_sq_eq_gram_det (fundamentalCutBasis metricCycleFour 0 metricCycleFourTree metricCycleFourTree_mem)
  rw [metricCycleFour_cutGram_det] at hs
  have hp := geometricCovolume_pos metricCycleFour.intCutLattice
  norm_num at hs
  nlinarith

end


noncomputable section

/-- The signed three-parallel-edge dual of the triangle. -/
def metricTriangleDual : Network Bool TriangleEdge :=
  (parallelNetwork TriangleEdge).reorient (fun e => e.isNone)

/-- Every triangle vertex reaches the chosen anchor. -/
theorem metricTriangle_reaches : ∀ v : Fin 3, metricTriangle.Reaches v 0 :=
  spanningTree_reaches_original metricTriangle 0 metricTriangleTree metricTriangleTree_mem

/-- Every vertex of the signed parallel network reaches false. -/
theorem metricTriangleDual_reaches : ∀ v : Bool, metricTriangleDual.Reaches v false := by
  intro v
  cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inl ⟨some (Sum.inl 0), rfl, rfl⟩)

/-- The triangle and its signed parallel dual satisfy the complementary cardinal condition. -/
theorem metricTriangleDual_card :
    Fintype.card (Fin 3) + Fintype.card Bool = Fintype.card TriangleEdge + 2 := by
  decide

end


noncomputable section

/-- The signed incidences of the triangle and its parallel dual are integrally orthogonal. -/
theorem metricTriangleDual_orthogonal :
    metricTriangle.IncidenceOrthogonal metricTriangleDual := by
  classical
  change metricTriangle.incidence ℤ * (metricTriangleDual.incidence ℤ)ᵀ = 0
  ext v u
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [Matrix.transpose_apply]
  have hu : (Finset.univ : Finset TriangleEdge) = {none, some (Sum.inl 0), some (Sum.inr 0)} := by
    ext e
    fin_cases e <;> simp
  rw [hu, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases v <;> cases u <;> norm_num [Network.incidence, metricTriangle, metricTriangleDual, Network.reorient, parallelNetwork, Network.addPolarEdge, seriesNetwork, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]
  all_goals
    have hl : (some (Sum.inl 0) : TriangleEdge) ≠ none := by decide
    have hr : (some (Sum.inr 0) : TriangleEdge) ≠ none := by decide
    simp [hl, hr]

end


noncomputable section

/-- The triangle connectivity graph is connected. -/
theorem metricTriangle_isConnected :
    metricTriangle.connectivityGraph.Connected := by
  constructor
  intro v w
  exact (metricTriangle.connectivityGraph_reachable v 0).mpr (metricTriangle_reaches v) |>.trans ((metricTriangle.connectivityGraph_reachable w 0).mpr (metricTriangle_reaches w)).symm

/-- The signed parallel dual connectivity graph is connected. -/
theorem metricTriangleDual_isConnected :
    metricTriangleDual.connectivityGraph.Connected := by
  constructor
  intro v w
  exact (metricTriangleDual.connectivityGraph_reachable v false).mpr (metricTriangleDual_reaches v) |>.trans ((metricTriangleDual.connectivityGraph_reachable w false).mpr (metricTriangleDual_reaches w)).symm

/-- The signed three-parallel-edge network is an incidence dual of the triangle. -/
theorem metricTriangle_isIncidenceDual :
    metricTriangle.IsIncidenceDual metricTriangleDual :=
  ⟨metricTriangleDual_orthogonal, metricTriangle_isConnected, metricTriangleDual_isConnected, metricTriangleDual_card⟩

/-- Integral cut vectors of the parallel dual are exactly integral cycle vectors of the triangle. -/
theorem metricTriangleDual_intCut_eq_intCycle :
    metricTriangleDual.intCutLattice = metricTriangle.intCycleLattice :=
  metricTriangle_isIncidenceDual.intCutLattice_eq_intCycleLattice

/-- Integral cycle vectors of the parallel dual are exactly integral cut vectors of the triangle. -/
theorem metricTriangleDual_intCycle_eq_intCut :
    metricTriangleDual.intCycleLattice = metricTriangle.intCutLattice :=
  metricTriangle_isIncidenceDual.intCycleLattice_eq_intCutLattice

end


noncomputable section

/-- The Euclidean cut lattice of the dual is the Euclidean cycle lattice of the triangle. -/
theorem metricTriangleDual_euclideanCut_eq_cycle :
    euclideanCutLattice metricTriangleDual = euclideanCycleLattice metricTriangle := by
  unfold euclideanCutLattice euclideanCycleLattice
  rw [metricTriangleDual_intCut_eq_intCycle]

/-- The Euclidean cycle lattice of the dual is the Euclidean cut lattice of the triangle. -/
theorem metricTriangleDual_euclideanCycle_eq_cut :
    euclideanCycleLattice metricTriangleDual = euclideanCutLattice metricTriangle := by
  unfold euclideanCycleLattice euclideanCutLattice
  rw [metricTriangleDual_intCycle_eq_intCut]

/-- The real cut span of the dual is the real cycle span of the triangle. -/
theorem metricTriangleDual_cutSpan_eq_cycleSpan :
    euclideanCutSpan metricTriangleDual = euclideanCycleSpan metricTriangle := by
  unfold euclideanCutSpan euclideanCycleSpan
  rw [metricTriangleDual_intCut_eq_intCycle]

/-- The real cycle span of the dual is the real cut span of the triangle. -/
theorem metricTriangleDual_cycleSpan_eq_cutSpan :
    euclideanCycleSpan metricTriangleDual = euclideanCutSpan metricTriangle := by
  unfold euclideanCycleSpan euclideanCutSpan
  rw [metricTriangleDual_intCycle_eq_intCut]

/-- Geometric covolumes are preserved by the cut-cycle exchange. -/
theorem metricTriangleDual_cutCovolume_eq_cycle :
    geometricCovolume metricTriangleDual.intCutLattice = geometricCovolume metricTriangle.intCycleLattice := by
  rw [metricTriangleDual_intCut_eq_intCycle]

/-- Geometric covolumes are preserved by the cycle-cut exchange. -/
theorem metricTriangleDual_cycleCovolume_eq_cut :
    geometricCovolume metricTriangleDual.intCycleLattice = geometricCovolume metricTriangle.intCutLattice := by
  rw [metricTriangleDual_intCycle_eq_intCut]

end



noncomputable section

/-- The two-edge series path is a spanning tree on its full edge set. -/
theorem metricTree_univ_mem :
    Finset.univ ∈ metricTree.spanningTrees 0 := by
  apply (metricTree.mem_spanningTrees_iff_reaches_card 0 Finset.univ).mpr
  constructor
  · intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inr ⟨⟨Sum.inl 0, Finset.mem_univ _⟩, rfl, rfl⟩)
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inr ⟨⟨Sum.inr 0, Finset.mem_univ _⟩, rfl, rfl⟩)) (Or.inr ⟨⟨Sum.inl 0, Finset.mem_univ _⟩, rfl, rfl⟩)
  · decide

/-- The concrete series tree has zero integral cycle lattice. -/
theorem metricTree_cycleLattice_eq_bot :
    metricTree.intCycleLattice = ⊥ :=
  treeIntegralCycleLattice_eq_bot metricTree 0 metricTree_univ_mem

/-- The concrete series tree has identity fundamental cut Gram matrix. -/
theorem metricTree_cutGram_eq_one :
    integralGram (fundamentalCutBasis metricTree 0 Finset.univ metricTree_univ_mem) = 1 :=
  treeIntegralCutGram_eq_one metricTree 0 metricTree_univ_mem

/-- The concrete series tree has geometric cycle covolume one. -/
theorem metricTree_cycleCovolume :
    geometricCovolume metricTree.intCycleLattice = 1 :=
  treeGeometricCycleCovolume metricTree 0 metricTree_univ_mem

/-- The concrete series tree has geometric cut covolume one. -/
theorem metricTree_cutCovolume :
    geometricCovolume metricTree.intCutLattice = 1 :=
  treeGeometricCutCovolume metricTree 0 metricTree_univ_mem

end



end Theorie.Reseaux
