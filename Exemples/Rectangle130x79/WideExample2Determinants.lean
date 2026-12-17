import Exemples.Rectangle130x79.WideExample2Electrical
import Mathlib.Tactic.NormDet

open Theorie.Reseaux
open scoped Matrix

namespace Theorie.Pavages.WideExample2

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def hTreeInterior (i : Fin 5) : {v : Fin 6 // v ∉ ({0} : Finset (Fin 6))} :=
  ⟨i.succ, by simp⟩

def hForestInterior (i : Fin 4) : {v : Fin 6 // v ∉ ({5, 0} : Finset (Fin 6))} :=
  ⟨⟨i.val + 1, by omega⟩, by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have hh : i.val + 1 = 5 := congrArg Fin.val h
      have hi := i.isLt
      omega
    · intro h
      have hh : i.val + 1 = 0 := congrArg Fin.val h
      omega⟩

theorem hTreeInterior_bijective : Function.Bijective hTreeInterior := by
  constructor
  · change ∀ i j : Fin 5, hTreeInterior i = hTreeInterior j → i = j
    decide
  · change ∀ v : {v : Fin 6 // v ∉ ({0} : Finset (Fin 6))}, ∃ i : Fin 5, hTreeInterior i = v
    decide

theorem hForestInterior_bijective : Function.Bijective hForestInterior := by
  constructor
  · change ∀ i j : Fin 4, hForestInterior i = hForestInterior j → i = j
    decide
  · change ∀ v : {v : Fin 6 // v ∉ ({5, 0} : Finset (Fin 6))}, ∃ i : Fin 4, hForestInterior i = v
    decide

noncomputable def hTreeInteriorEquiv : Fin 5 ≃ {v : Fin 6 // v ∉ ({0} : Finset (Fin 6))} :=
  Equiv.ofBijective hTreeInterior hTreeInterior_bijective

noncomputable def hForestInteriorEquiv : Fin 4 ≃ {v : Fin 6 // v ∉ ({5, 0} : Finset (Fin 6))} :=
  Equiv.ofBijective hForestInterior hForestInterior_bijective

theorem hTreeDet_certificate :
    (hLaplacian.submatrix (fun i => (hTreeInterior i).val)
      (fun i => (hTreeInterior i).val)).det = 130 := by
  have he : hLaplacian.submatrix (fun i => (hTreeInterior i).val)
      (fun i => (hTreeInterior i).val) = (Matrix.of ![![3, -1, -1, 0, 0],
    ![-1, 3, 0, 0, -1],
    ![-1, 0, 4, -1, -1],
    ![0, 0, -1, 3, -1],
    ![0, -1, -1, -1, 3]] : Matrix (Fin 5) (Fin 5) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  eval_det

theorem hTreeDet : (hNetwork.reducedLaplacian {0} ℤ).det = 130 := by
  rw [hNetwork.reducedDet_intCertificate {0} hTreeInteriorEquiv, finIntDet_eq_det]
  have he : hNetwork.intLaplacian = hLaplacian := by
    ext v w
    exact hIntLaplacian v w
  rw [he]
  exact hTreeDet_certificate

theorem hForestDet_certificate :
    (hLaplacian.submatrix (fun i => (hForestInterior i).val)
      (fun i => (hForestInterior i).val)).det = 79 := by
  have he : hLaplacian.submatrix (fun i => (hForestInterior i).val)
      (fun i => (hForestInterior i).val) = (Matrix.of ![![3, -1, -1, 0],
    ![-1, 3, 0, 0],
    ![-1, 0, 4, -1],
    ![0, 0, -1, 3]] : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  eval_det

theorem hForestDet : (hNetwork.reducedLaplacian {5, 0} ℤ).det = 79 := by
  rw [hNetwork.reducedDet_intCertificate {5, 0} hForestInteriorEquiv, finIntDet_eq_det]
  have he : hNetwork.intLaplacian = hLaplacian := by
    ext v w
    exact hIntLaplacian v w
  rw [he]
  exact hForestDet_certificate

theorem hTreeCount : (hNetwork.spanningTrees 0).card = 130 := by
  have h := hNetwork.reducedLaplacian_singleton_det_eq_card_spanningTrees 0
  rw [hTreeDet] at h
  exact_mod_cast h.symm

theorem hForestCount : (hNetwork.rootedSpanningForests {5, 0}).card = 79 := by
  have h := hNetwork.reducedLaplacian_det_eq_card_rootedSpanningForests {5, 0}
  rw [hForestDet] at h
  exact_mod_cast h.symm

theorem hConductance_from_counts : hNetwork.effectiveConductance 5 0 (by decide) hAccess =
    (130 : ℝ) / 79 := by
  norm_num [hNetwork.effectiveConductance_eq_tree_forest_ratio 5 0 (by decide) hAccess,
    hTreeCount, hForestCount]

def vTreeInterior (i : Fin 6) : {v : Fin 7 // v ∉ ({0} : Finset (Fin 7))} :=
  ⟨i.succ, by simp⟩

def vForestInterior (i : Fin 5) : {v : Fin 7 // v ∉ ({6, 0} : Finset (Fin 7))} :=
  ⟨⟨i.val + 1, by omega⟩, by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro h
      have hh : i.val + 1 = 6 := congrArg Fin.val h
      have hi := i.isLt
      omega
    · intro h
      have hh : i.val + 1 = 0 := congrArg Fin.val h
      omega⟩

theorem vTreeInterior_bijective : Function.Bijective vTreeInterior := by
  constructor
  · change ∀ i j : Fin 6, vTreeInterior i = vTreeInterior j → i = j
    decide
  · change ∀ v : {v : Fin 7 // v ∉ ({0} : Finset (Fin 7))}, ∃ i : Fin 6, vTreeInterior i = v
    decide

theorem vForestInterior_bijective : Function.Bijective vForestInterior := by
  constructor
  · change ∀ i j : Fin 5, vForestInterior i = vForestInterior j → i = j
    decide
  · change ∀ v : {v : Fin 7 // v ∉ ({6, 0} : Finset (Fin 7))}, ∃ i : Fin 5, vForestInterior i = v
    decide

noncomputable def vTreeInteriorEquiv : Fin 6 ≃ {v : Fin 7 // v ∉ ({0} : Finset (Fin 7))} :=
  Equiv.ofBijective vTreeInterior vTreeInterior_bijective

noncomputable def vForestInteriorEquiv : Fin 5 ≃ {v : Fin 7 // v ∉ ({6, 0} : Finset (Fin 7))} :=
  Equiv.ofBijective vForestInterior vForestInterior_bijective

theorem vTreeDet_certificate :
    (vLaplacian.submatrix (fun i => (vTreeInterior i).val)
      (fun i => (vTreeInterior i).val)).det = 79 := by
  have he : vLaplacian.submatrix (fun i => (vTreeInterior i).val)
      (fun i => (vTreeInterior i).val) = (Matrix.of ![![3, -1, -1, 0, 0, 0],
    ![-1, 3, 0, -1, 0, 0],
    ![-1, 0, 3, -1, -1, 0],
    ![0, -1, -1, 4, -1, -1],
    ![0, 0, -1, -1, 3, -1],
    ![0, 0, 0, -1, -1, 2]] : Matrix (Fin 6) (Fin 6) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  eval_det

theorem vTreeDet : (vNetwork.reducedLaplacian {0} ℤ).det = 79 := by
  rw [vNetwork.reducedDet_intCertificate {0} vTreeInteriorEquiv, finIntDet_eq_det]
  have he : vNetwork.intLaplacian = vLaplacian := by
    ext v w
    exact vIntLaplacian v w
  rw [he]
  exact vTreeDet_certificate

theorem vForestDet_certificate :
    (vLaplacian.submatrix (fun i => (vForestInterior i).val)
      (fun i => (vForestInterior i).val)).det = 130 := by
  have he : vLaplacian.submatrix (fun i => (vForestInterior i).val)
      (fun i => (vForestInterior i).val) = (Matrix.of ![![3, -1, -1, 0, 0],
    ![-1, 3, 0, -1, 0],
    ![-1, 0, 3, -1, -1],
    ![0, -1, -1, 4, -1],
    ![0, 0, -1, -1, 3]] : Matrix (Fin 5) (Fin 5) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  eval_det

theorem vForestDet : (vNetwork.reducedLaplacian {6, 0} ℤ).det = 130 := by
  rw [vNetwork.reducedDet_intCertificate {6, 0} vForestInteriorEquiv, finIntDet_eq_det]
  have he : vNetwork.intLaplacian = vLaplacian := by
    ext v w
    exact vIntLaplacian v w
  rw [he]
  exact vForestDet_certificate

theorem vTreeCount : (vNetwork.spanningTrees 0).card = 79 := by
  have h := vNetwork.reducedLaplacian_singleton_det_eq_card_spanningTrees 0
  rw [vTreeDet] at h
  exact_mod_cast h.symm

theorem vForestCount : (vNetwork.rootedSpanningForests {6, 0}).card = 130 := by
  have h := vNetwork.reducedLaplacian_det_eq_card_rootedSpanningForests {6, 0}
  rw [vForestDet] at h
  exact_mod_cast h.symm

theorem vConductance_from_counts : vNetwork.effectiveConductance 6 0 (by decide) vAccess =
    (79 : ℝ) / 130 := by
  norm_num [vNetwork.effectiveConductance_eq_tree_forest_ratio 6 0 (by decide) vAccess,
    vTreeCount, vForestCount]

#print axioms Theorie.Pavages.WideExample2.hTreeInterior
#print axioms Theorie.Pavages.WideExample2.hForestInterior
#print axioms Theorie.Pavages.WideExample2.hTreeInterior_bijective
#print axioms Theorie.Pavages.WideExample2.hForestInterior_bijective
#print axioms Theorie.Pavages.WideExample2.hTreeInteriorEquiv
#print axioms Theorie.Pavages.WideExample2.hForestInteriorEquiv
#print axioms Theorie.Pavages.WideExample2.hTreeDet_certificate
#print axioms Theorie.Pavages.WideExample2.hTreeDet
#print axioms Theorie.Pavages.WideExample2.hForestDet_certificate
#print axioms Theorie.Pavages.WideExample2.hForestDet
#print axioms Theorie.Pavages.WideExample2.hTreeCount
#print axioms Theorie.Pavages.WideExample2.hForestCount
#print axioms Theorie.Pavages.WideExample2.hConductance_from_counts
#print axioms Theorie.Pavages.WideExample2.vTreeInterior
#print axioms Theorie.Pavages.WideExample2.vForestInterior
#print axioms Theorie.Pavages.WideExample2.vTreeInterior_bijective
#print axioms Theorie.Pavages.WideExample2.vForestInterior_bijective
#print axioms Theorie.Pavages.WideExample2.vTreeInteriorEquiv
#print axioms Theorie.Pavages.WideExample2.vForestInteriorEquiv
#print axioms Theorie.Pavages.WideExample2.vTreeDet_certificate
#print axioms Theorie.Pavages.WideExample2.vTreeDet
#print axioms Theorie.Pavages.WideExample2.vForestDet_certificate
#print axioms Theorie.Pavages.WideExample2.vForestDet
#print axioms Theorie.Pavages.WideExample2.vTreeCount
#print axioms Theorie.Pavages.WideExample2.vForestCount
#print axioms Theorie.Pavages.WideExample2.vConductance_from_counts

end Theorie.Pavages.WideExample2
