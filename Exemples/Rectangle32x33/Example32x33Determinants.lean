import Exemples.Rectangle32x33.Example32x33Electrical

/-! # Determinants and exact tree/forest counts -/
open Theorie.Reseaux
open scoped Matrix
namespace Theorie.Pavages.Example32x33

def treeInterior (i : Fin 5) : {v : Fin 6 // v ∉ ({0} : Finset (Fin 6))} :=
  ⟨i.succ, by simp⟩

def forestInterior (i : Fin 4) : {v : Fin 6 // v ∉ ({5, 0} : Finset (Fin 6))} :=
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

theorem treeInterior_bijective : Function.Bijective treeInterior := by
  constructor
  · change ∀ i j : Fin 5, treeInterior i = treeInterior j → i = j
    decide
  · change ∀ v : {v : Fin 6 // v ∉ ({0} : Finset (Fin 6))}, ∃ i : Fin 5, treeInterior i = v
    decide

theorem forestInterior_bijective : Function.Bijective forestInterior := by
  constructor
  · change ∀ i j : Fin 4, forestInterior i = forestInterior j → i = j
    decide
  · change ∀ v : {v : Fin 6 // v ∉ ({5, 0} : Finset (Fin 6))}, ∃ i : Fin 4, forestInterior i = v
    decide

noncomputable def treeInteriorEquiv : Fin 5 ≃ {v : Fin 6 // v ∉ ({0} : Finset (Fin 6))} :=
  Equiv.ofBijective treeInterior treeInterior_bijective

noncomputable def forestInteriorEquiv : Fin 4 ≃ {v : Fin 6 // v ∉ ({5, 0} : Finset (Fin 6))} :=
  Equiv.ofBijective forestInterior forestInterior_bijective

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem hTreeDet_certificate : finIntDet 5
    (hLaplacian.submatrix (fun i => (treeInterior i).val)
      (fun i => (treeInterior i).val)) = 64 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem hForestDet_certificate : finIntDet 4
    (hLaplacian.submatrix (fun i => (forestInterior i).val)
      (fun i => (forestInterior i).val)) = 66 := by decide

theorem hTreeDet : (hNetwork.reducedLaplacian {0} ℤ).det = 64 := by
  rw [hNetwork.reducedDet_intCertificate {0} treeInteriorEquiv]
  have he : hNetwork.intLaplacian = hLaplacian := by
    ext v w
    exact hIntLaplacian v w
  rw [he]
  exact hTreeDet_certificate

theorem hForestDet : (hNetwork.reducedLaplacian {5, 0} ℤ).det = 66 := by
  rw [hNetwork.reducedDet_intCertificate {5, 0} forestInteriorEquiv]
  have he : hNetwork.intLaplacian = hLaplacian := by
    ext v w
    exact hIntLaplacian v w
  rw [he]
  exact hForestDet_certificate

theorem hTreeCount : (hNetwork.spanningTrees 0).card = 64 := by
  have h := hNetwork.reducedLaplacian_singleton_det_eq_card_spanningTrees 0
  rw [hTreeDet] at h
  exact_mod_cast h.symm

theorem hForestCount : (hNetwork.rootedSpanningForests {5, 0}).card = 66 := by
  have h := hNetwork.reducedLaplacian_det_eq_card_rootedSpanningForests {5, 0}
  rw [hForestDet] at h
  exact_mod_cast h.symm

theorem hConductance_from_counts : hNetwork.effectiveConductance 5 0 (by decide) hAccess =
    (64 : ℝ) / 66 := by
  norm_num [hNetwork.effectiveConductance_eq_tree_forest_ratio 5 0 (by decide) hAccess,
    hTreeCount, hForestCount]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem vTreeDet_certificate : finIntDet 5
    (vLaplacian.submatrix (fun i => (treeInterior i).val)
      (fun i => (treeInterior i).val)) = 66 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem vForestDet_certificate : finIntDet 4
    (vLaplacian.submatrix (fun i => (forestInterior i).val)
      (fun i => (forestInterior i).val)) = 64 := by decide

theorem vTreeDet : (vNetwork.reducedLaplacian {0} ℤ).det = 66 := by
  rw [vNetwork.reducedDet_intCertificate {0} treeInteriorEquiv]
  have he : vNetwork.intLaplacian = vLaplacian := by
    ext v w
    exact vIntLaplacian v w
  rw [he]
  exact vTreeDet_certificate

theorem vForestDet : (vNetwork.reducedLaplacian {5, 0} ℤ).det = 64 := by
  rw [vNetwork.reducedDet_intCertificate {5, 0} forestInteriorEquiv]
  have he : vNetwork.intLaplacian = vLaplacian := by
    ext v w
    exact vIntLaplacian v w
  rw [he]
  exact vForestDet_certificate

theorem vTreeCount : (vNetwork.spanningTrees 0).card = 66 := by
  have h := vNetwork.reducedLaplacian_singleton_det_eq_card_spanningTrees 0
  rw [vTreeDet] at h
  exact_mod_cast h.symm

theorem vForestCount : (vNetwork.rootedSpanningForests {5, 0}).card = 64 := by
  have h := vNetwork.reducedLaplacian_det_eq_card_rootedSpanningForests {5, 0}
  rw [vForestDet] at h
  exact_mod_cast h.symm

theorem vConductance_from_counts : vNetwork.effectiveConductance 5 0 (by decide) vAccess =
    (66 : ℝ) / 64 := by
  norm_num [vNetwork.effectiveConductance_eq_tree_forest_ratio 5 0 (by decide) vAccess,
    vTreeCount, vForestCount]

#print axioms Theorie.Pavages.Example32x33.treeInterior
#print axioms Theorie.Pavages.Example32x33.forestInterior
#print axioms Theorie.Pavages.Example32x33.treeInterior_bijective
#print axioms Theorie.Pavages.Example32x33.forestInterior_bijective
#print axioms Theorie.Pavages.Example32x33.treeInteriorEquiv
#print axioms Theorie.Pavages.Example32x33.forestInteriorEquiv
#print axioms Theorie.Pavages.Example32x33.hTreeDet_certificate
#print axioms Theorie.Pavages.Example32x33.hForestDet_certificate
#print axioms Theorie.Pavages.Example32x33.hTreeDet
#print axioms Theorie.Pavages.Example32x33.hForestDet
#print axioms Theorie.Pavages.Example32x33.hTreeCount
#print axioms Theorie.Pavages.Example32x33.hForestCount
#print axioms Theorie.Pavages.Example32x33.hConductance_from_counts
#print axioms Theorie.Pavages.Example32x33.vTreeDet_certificate
#print axioms Theorie.Pavages.Example32x33.vForestDet_certificate
#print axioms Theorie.Pavages.Example32x33.vTreeDet
#print axioms Theorie.Pavages.Example32x33.vForestDet
#print axioms Theorie.Pavages.Example32x33.vTreeCount
#print axioms Theorie.Pavages.Example32x33.vForestCount
#print axioms Theorie.Pavages.Example32x33.vConductance_from_counts

end Theorie.Pavages.Example32x33
