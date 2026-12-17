import Exemples.Carre112x112.Example112x112Electrical
import Reseaux.PolarTreeDuality
import Mathlib.Tactic.NormDet

/-! # Exact determinants and tree/forest counts for the square of order 21
The literal determinant tactic in the locked Mathlib uses a proved Bird algorithm.
We do not evaluate the factorial cofactor recursion of IntegerCertificates here. -/
open Theorie.Reseaux
open scoped Matrix
namespace Theorie.Pavages.Example112x112

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def hTreeInterior (i : Fin 10) : {v : Fin 11 // v ∉ ({0} : Finset (Fin 11))} :=
  ⟨i.succ, by simp⟩

def hForestInterior (i : Fin 9) : {v : Fin 11 // v ∉ ({10, 0} : Finset (Fin 11))} :=
  ⟨⟨i.val + 1, by omega⟩, by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have hh : i.val + 1 = 10 := congrArg Fin.val h
      have hi := i.isLt
      omega
    · intro h
      have hh : i.val + 1 = 0 := congrArg Fin.val h
      omega⟩

theorem hTreeInterior_bijective : Function.Bijective hTreeInterior := by
  constructor
  · change ∀ i j : Fin 10, hTreeInterior i = hTreeInterior j → i = j
    decide
  · change ∀ v : {v : Fin 11 // v ∉ ({0} : Finset (Fin 11))}, ∃ i : Fin 10, hTreeInterior i = v
    decide

theorem hForestInterior_bijective : Function.Bijective hForestInterior := by
  constructor
  · change ∀ i j : Fin 9, hForestInterior i = hForestInterior j → i = j
    decide
  · change ∀ v : {v : Fin 11 // v ∉ ({10, 0} : Finset (Fin 11))}, ∃ i : Fin 9, hForestInterior i = v
    decide

noncomputable def hTreeInteriorEquiv : Fin 10 ≃ {v : Fin 11 // v ∉ ({0} : Finset (Fin 11))} :=
  Equiv.ofBijective hTreeInterior hTreeInterior_bijective

noncomputable def hForestInteriorEquiv : Fin 9 ≃ {v : Fin 11 // v ∉ ({10, 0} : Finset (Fin 11))} :=
  Equiv.ofBijective hForestInterior hForestInterior_bijective

theorem hTreeDet_certificate :
    ( hLaplacian.submatrix (fun i => (hTreeInterior i).val)
      (fun i => (hTreeInterior i).val)).det = 37632 := by
  have he : hLaplacian.submatrix (fun i => (hTreeInterior i).val)
      (fun i => (hTreeInterior i).val) = (Matrix.of ![![3, -1, 0, 0, 0, -1, 0, 0, 0, 0],
    ![-1, 4, 0, -1, 0, -1, 0, 0, 0, 0],
    ![0, 0, 3, 0, -1, 0, -1, 0, 0, 0],
    ![0, -1, 0, 3, -1, -1, 0, 0, 0, 0],
    ![0, 0, -1, -1, 5, -1, -1, -1, 0, 0],
    ![-1, -1, 0, -1, -1, 6, 0, -1, 0, -1],
    ![0, 0, -1, 0, -1, 0, 4, -1, -1, 0],
    ![0, 0, 0, 0, -1, -1, -1, 5, -1, -1],
    ![0, 0, 0, 0, 0, 0, -1, -1, 3, -1],
    ![0, 0, 0, 0, 0, -1, 0, -1, -1, 3]] : Matrix (Fin 10) (Fin 10) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  eval_det

theorem hTreeDet : (hNetwork.reducedLaplacian {0} ℤ).det = 37632 := by
  rw [hNetwork.reducedDet_intCertificate {0} hTreeInteriorEquiv, finIntDet_eq_det]
  have he : hNetwork.intLaplacian = hLaplacian := by
    ext v w
    exact hIntLaplacian v w
  rw [he]
  exact hTreeDet_certificate

theorem hForestDet_certificate :
    ( hLaplacian.submatrix (fun i => (hForestInterior i).val)
      (fun i => (hForestInterior i).val)).det = 37632 := by
  have he : hLaplacian.submatrix (fun i => (hForestInterior i).val)
      (fun i => (hForestInterior i).val) = (Matrix.of ![![3, -1, 0, 0, 0, -1, 0, 0, 0],
    ![-1, 4, 0, -1, 0, -1, 0, 0, 0],
    ![0, 0, 3, 0, -1, 0, -1, 0, 0],
    ![0, -1, 0, 3, -1, -1, 0, 0, 0],
    ![0, 0, -1, -1, 5, -1, -1, -1, 0],
    ![-1, -1, 0, -1, -1, 6, 0, -1, 0],
    ![0, 0, -1, 0, -1, 0, 4, -1, -1],
    ![0, 0, 0, 0, -1, -1, -1, 5, -1],
    ![0, 0, 0, 0, 0, 0, -1, -1, 3]] : Matrix (Fin 9) (Fin 9) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  eval_det

theorem hForestDet : (hNetwork.reducedLaplacian {10, 0} ℤ).det = 37632 := by
  rw [hNetwork.reducedDet_intCertificate {10, 0} hForestInteriorEquiv, finIntDet_eq_det]
  have he : hNetwork.intLaplacian = hLaplacian := by
    ext v w
    exact hIntLaplacian v w
  rw [he]
  exact hForestDet_certificate

theorem hTreeCount : (hNetwork.spanningTrees 0).card = 37632 := by
  have h := hNetwork.reducedLaplacian_singleton_det_eq_card_spanningTrees 0
  rw [hTreeDet] at h
  exact_mod_cast h.symm

theorem hForestCount : (hNetwork.rootedSpanningForests {10, 0}).card = 37632 := by
  have h := hNetwork.reducedLaplacian_det_eq_card_rootedSpanningForests {10, 0}
  rw [hForestDet] at h
  exact_mod_cast h.symm

theorem hConductance_from_counts : hNetwork.effectiveConductance 10 0 (by decide) hAccess = 1 := by
  norm_num [hNetwork.effectiveConductance_eq_tree_forest_ratio 10 0 (by decide) hAccess,
    hTreeCount, hForestCount]

def vTreeInterior (i : Fin 12) : {v : Fin 13 // v ∉ ({0} : Finset (Fin 13))} :=
  ⟨i.succ, by simp⟩

def vForestInterior (i : Fin 11) : {v : Fin 13 // v ∉ ({12, 0} : Finset (Fin 13))} :=
  ⟨⟨i.val + 1, by omega⟩, by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have hh : i.val + 1 = 12 := congrArg Fin.val h
      have hi := i.isLt
      omega
    · intro h
      have hh : i.val + 1 = 0 := congrArg Fin.val h
      omega⟩

theorem vTreeInterior_bijective : Function.Bijective vTreeInterior := by
  constructor
  · change ∀ i j : Fin 12, vTreeInterior i = vTreeInterior j → i = j
    decide
  · change ∀ v : {v : Fin 13 // v ∉ ({0} : Finset (Fin 13))}, ∃ i : Fin 12, vTreeInterior i = v
    decide

theorem vForestInterior_bijective : Function.Bijective vForestInterior := by
  constructor
  · change ∀ i j : Fin 11, vForestInterior i = vForestInterior j → i = j
    decide
  · change ∀ v : {v : Fin 13 // v ∉ ({12, 0} : Finset (Fin 13))}, ∃ i : Fin 11, vForestInterior i = v
    decide

noncomputable def vTreeInteriorEquiv : Fin 12 ≃ {v : Fin 13 // v ∉ ({0} : Finset (Fin 13))} :=
  Equiv.ofBijective vTreeInterior vTreeInterior_bijective

noncomputable def vForestInteriorEquiv : Fin 11 ≃ {v : Fin 13 // v ∉ ({12, 0} : Finset (Fin 13))} :=
  Equiv.ofBijective vForestInterior vForestInterior_bijective

theorem vTreeDet_certificate :
    ( vLaplacian.submatrix (fun i => (vTreeInterior i).val)
      (fun i => (vTreeInterior i).val)).det = 37632 := by
  have he : vLaplacian.submatrix (fun i => (vTreeInterior i).val)
      (fun i => (vTreeInterior i).val) = (Matrix.of ![![3, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 3, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 3, 0, 0, -1, 0, 0, -1, 0, 0, 0],
    ![-1, 0, 0, 3, -1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 3, -1, -1, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, -1, 3, 0, -1, 0, 0, 0, 0],
    ![0, -1, 0, -1, -1, 0, 5, 0, 0, -1, 0, -1],
    ![0, 0, 0, 0, 0, -1, 0, 3, 0, -1, -1, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 3, 0, -1, -1],
    ![0, 0, 0, 0, 0, 0, -1, -1, 0, 3, 0, -1],
    ![0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 3, -1],
    ![0, 0, 0, 0, 0, 0, -1, 0, -1, -1, -1, 4]] : Matrix (Fin 12) (Fin 12) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  eval_det

theorem vTreeDet : (vNetwork.reducedLaplacian {0} ℤ).det = 37632 := by
  rw [vNetwork.reducedDet_intCertificate {0} vTreeInteriorEquiv, finIntDet_eq_det]
  have he : vNetwork.intLaplacian = vLaplacian := by
    ext v w
    exact vIntLaplacian v w
  rw [he]
  exact vTreeDet_certificate

theorem vForestDet_certificate :
    ( vLaplacian.submatrix (fun i => (vForestInterior i).val)
      (fun i => (vForestInterior i).val)).det = 37632 := by
  have he : vLaplacian.submatrix (fun i => (vForestInterior i).val)
      (fun i => (vForestInterior i).val) = (Matrix.of ![![3, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 3, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 3, 0, 0, -1, 0, 0, -1, 0, 0],
    ![-1, 0, 0, 3, -1, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 3, -1, -1, 0, 0, 0, 0],
    ![0, 0, -1, 0, -1, 3, 0, -1, 0, 0, 0],
    ![0, -1, 0, -1, -1, 0, 5, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, -1, 0, 3, 0, -1, -1],
    ![0, 0, -1, 0, 0, 0, 0, 0, 3, 0, -1],
    ![0, 0, 0, 0, 0, 0, -1, -1, 0, 3, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 3]] : Matrix (Fin 11) (Fin 11) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  eval_det

theorem vForestDet : (vNetwork.reducedLaplacian {12, 0} ℤ).det = 37632 := by
  rw [vNetwork.reducedDet_intCertificate {12, 0} vForestInteriorEquiv, finIntDet_eq_det]
  have he : vNetwork.intLaplacian = vLaplacian := by
    ext v w
    exact vIntLaplacian v w
  rw [he]
  exact vForestDet_certificate

theorem vTreeCount : (vNetwork.spanningTrees 0).card = 37632 := by
  have h := vNetwork.reducedLaplacian_singleton_det_eq_card_spanningTrees 0
  rw [vTreeDet] at h
  exact_mod_cast h.symm

theorem vForestCount : (vNetwork.rootedSpanningForests {12, 0}).card = 37632 := by
  have h := vNetwork.reducedLaplacian_det_eq_card_rootedSpanningForests {12, 0}
  rw [vForestDet] at h
  exact_mod_cast h.symm

theorem vConductance_from_counts : vNetwork.effectiveConductance 12 0 (by decide) vAccess = 1 := by
  norm_num [vNetwork.effectiveConductance_eq_tree_forest_ratio 12 0 (by decide) vAccess,
    vTreeCount, vForestCount]

/-- The extra polar edge gives the historical complexity of the completed network. -/
theorem hCompletedTreeCount : ((hNetwork.addPolarEdge 10 0).spanningTrees 10).card = 75264 := by
  rw [hNetwork.card_polarTrees_eq_add 10 0 (by decide), hNetwork.spanningTrees_eq 10 0]
  norm_num [hTreeCount, hForestCount]

theorem vCompletedTreeCount : ((vNetwork.addPolarEdge 0 12).spanningTrees 0).card = 75264 := by
  rw [vNetwork.card_polarTrees_eq_add 0 12 (by decide),
    show ({0, 12} : Finset (Fin 13)) = {12, 0} from by decide]
  norm_num [vTreeCount, vForestCount]

#print axioms Theorie.Pavages.Example112x112.hTreeInterior
#print axioms Theorie.Pavages.Example112x112.hForestInterior
#print axioms Theorie.Pavages.Example112x112.hTreeInterior_bijective
#print axioms Theorie.Pavages.Example112x112.hForestInterior_bijective
#print axioms Theorie.Pavages.Example112x112.hTreeInteriorEquiv
#print axioms Theorie.Pavages.Example112x112.hForestInteriorEquiv
#print axioms Theorie.Pavages.Example112x112.hTreeDet_certificate
#print axioms Theorie.Pavages.Example112x112.hTreeDet
#print axioms Theorie.Pavages.Example112x112.hForestDet_certificate
#print axioms Theorie.Pavages.Example112x112.hForestDet
#print axioms Theorie.Pavages.Example112x112.hTreeCount
#print axioms Theorie.Pavages.Example112x112.hForestCount
#print axioms Theorie.Pavages.Example112x112.hConductance_from_counts
#print axioms Theorie.Pavages.Example112x112.vTreeInterior
#print axioms Theorie.Pavages.Example112x112.vForestInterior
#print axioms Theorie.Pavages.Example112x112.vTreeInterior_bijective
#print axioms Theorie.Pavages.Example112x112.vForestInterior_bijective
#print axioms Theorie.Pavages.Example112x112.vTreeInteriorEquiv
#print axioms Theorie.Pavages.Example112x112.vForestInteriorEquiv
#print axioms Theorie.Pavages.Example112x112.vTreeDet_certificate
#print axioms Theorie.Pavages.Example112x112.vTreeDet
#print axioms Theorie.Pavages.Example112x112.vForestDet_certificate
#print axioms Theorie.Pavages.Example112x112.vForestDet
#print axioms Theorie.Pavages.Example112x112.vTreeCount
#print axioms Theorie.Pavages.Example112x112.vForestCount
#print axioms Theorie.Pavages.Example112x112.vConductance_from_counts

#print axioms Theorie.Pavages.Example112x112.hCompletedTreeCount
#print axioms Theorie.Pavages.Example112x112.vCompletedTreeCount

end Theorie.Pavages.Example112x112
