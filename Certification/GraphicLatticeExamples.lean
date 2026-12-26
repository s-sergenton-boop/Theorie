import Graphes.GraphicDeletion
import Graphes.GraphicLatticeIndecomposability

open Theorie Theorie.Reseaux
open scoped BigOperators Matrix

namespace Theorie.Reseaux

section Loops
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem M5_loop_unit_mem_cycle (G : Network V E) (e : E)
    (hl : G.tail e = G.head e) :
    Pi.single (M := fun _ : E => ℤ) e 1 ∈ G.intCycleLattice := by
  classical
  change G.incidence ℤ *ᵥ Pi.single (M := fun _ : E => ℤ) e 1 = 0
  rw [Matrix.mulVec_single_one]
  funext v
  simp [Matrix.col, Network.incidence, hl]

omit [Fintype E] [DecidableEq E] in
theorem M5_loop_cut_coordinate_zero (G : Network V E) (e : E)
    (hl : G.tail e = G.head e) (x : E → ℤ)
    (hx : x ∈ G.intCutLattice) : x e = 0 := by
  obtain ⟨p, hp⟩ := intCut_exists_potential G x hx
  rw [hp e, hl, sub_self]

omit [Fintype V] in
theorem M5_loop_unit_norm (e : E) :
    quadraticNorm (Pi.single (M := fun _ : E => ℤ) e 1) = 1 := by
  classical
  unfold quadraticNorm
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    simp [Pi.single_eq_of_ne hf]
  · simp

end Loops


section LoopFactor
variable {V E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem M5_loop_projection_eq (e : E) (x : E → ℤ) :
    restrictVector ({e} : Set E) x =
      x e • Pi.single (M := fun _ : E => ℤ) e 1 := by
  classical
  funext f
  by_cases hf : f = e
  · subst f
    simp [restrictVector]
  · simp [restrictVector, Set.indicator, hf]

theorem M5_loop_projection_mem_cycle (G : Network V E) (e : E)
    (hl : G.tail e = G.head e) (x : E → ℤ) :
    restrictVector ({e} : Set E) x ∈ G.intCycleLattice := by
  rw [M5_loop_projection_eq]
  exact G.intCycleLattice.smul_mem (x e) (M5_loop_unit_mem_cycle G e hl)

theorem M5_loop_orthogonal_factor (G : Network V E) (e : E)
    (hl : G.tail e = G.head e) :
    supportedFactor G.intCycleLattice ({e} : Set E) ⊔
      supportedFactor G.intCycleLattice ({e} : Set E)ᶜ = G.intCycleLattice ∧
    LatticeOrthogonal (supportedFactor G.intCycleLattice ({e} : Set E))
      (supportedFactor G.intCycleLattice ({e} : Set E)ᶜ) := by
  exact ⟨supportedFactors_sup_of_stable _ _ (fun x _ => M5_loop_projection_mem_cycle G e hl x),
    supportedFactors_compl_orthogonal _ _⟩

end LoopFactor


section LoopStandardFactor
variable {V E : Type*} [Fintype E] [DecidableEq E]

theorem M5_loop_standard_factor (G : Network V E) (e : E)
    (hl : G.tail e = G.head e) (x : E → ℤ) :
    x ∈ supportedFactor G.intCycleLattice ({e} : Set E) ↔
      ∃! n : ℤ, x = n • Pi.single (M := fun _ : E => ℤ) e 1 := by
  classical
  constructor
  · intro hx
    obtain ⟨_, hs⟩ := (mem_supportedFactor _ _ _).mp hx
    have he : restrictVector ({e} : Set E) x = x := by
      funext f
      by_cases hf : f ∈ ({e} : Set E)
      · simp [restrictVector, Set.indicator, hf]
      · simp [restrictVector, Set.indicator, hf, hs f hf]
    refine ⟨x e, ?_, ?_⟩
    · change x = x e • Pi.single (M := fun _ : E => ℤ) e 1
      rw [← M5_loop_projection_eq, he]
    · intro n hn
      have hh := congrFun hn e
      simpa using hh.symm
  · rintro ⟨n, rfl, _⟩
    apply (mem_supportedFactor _ _ _).mpr
    refine ⟨G.intCycleLattice.smul_mem n (M5_loop_unit_mem_cycle G e hl), ?_⟩
    intro f hf
    have hne : f ≠ e := by simpa using hf
    simp [hne]

end LoopStandardFactor



section Examples

def M4_bridgeTriangles : Network (Fin 6) (Fin 7) where
  tail e := ![0, 1, 2, 3, 4, 5, 2] e
  head e := ![1, 2, 0, 4, 5, 3, 3] e

def M4_sharedVertexTriangles : Network (Fin 5) (Fin 6) where
  tail e := ![0, 1, 2, 0, 3, 4] e
  head e := ![1, 2, 0, 3, 4, 0] e

private theorem M4_bridgeTriangles_loopless :
    ∀ e, M4_bridgeTriangles.tail e ≠ M4_bridgeTriangles.head e := by
  decide

private theorem M4_sharedVertexTriangles_loopless :
    ∀ e, M4_sharedVertexTriangles.tail e ≠ M4_sharedVertexTriangles.head e := by
  decide

end Examples



private theorem M4_bridgeTriangles_degrees (v : Fin 6) :
    indexedDegree M4_bridgeTriangles v = ![(2 : ℤ), 2, 3, 3, 2, 2] v := by
  classical
  fin_cases v <;> norm_num [indexedDegree, restrictedDegree, M4_bridgeTriangles, Fin.sum_univ_succ]

private theorem M4_sharedVertexTriangles_degrees (v : Fin 5) :
    indexedDegree M4_sharedVertexTriangles v = ![(4 : ℤ), 2, 2, 2, 2] v := by
  classical
  fin_cases v <;> norm_num [indexedDegree, restrictedDegree, M4_sharedVertexTriangles, Fin.sum_univ_succ]

private theorem M4_bridgeTriangles_noPendant : NoPendantVertices M4_bridgeTriangles := by
  intro v
  rw [M4_bridgeTriangles_degrees]
  fin_cases v <;> decide

private theorem M4_sharedVertexTriangles_noPendant : NoPendantVertices M4_sharedVertexTriangles := by
  intro v
  rw [M4_sharedVertexTriangles_degrees]
  fin_cases v <;> decide

private theorem M4_bridgeTriangles_connected : ∀ u v : Fin 6, M4_bridgeTriangles.Reaches u v := by
  have h (e : Fin 7) : M4_bridgeTriangles.Reaches (M4_bridgeTriangles.tail e) (M4_bridgeTriangles.head e) :=
    Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
  have h01 : M4_bridgeTriangles.Reaches 0 1 := h 0
  have h12 : M4_bridgeTriangles.Reaches 1 2 := h 1
  have h23 : M4_bridgeTriangles.Reaches 2 3 := h 6
  have h34 : M4_bridgeTriangles.Reaches 3 4 := h 3
  have h45 : M4_bridgeTriangles.Reaches 4 5 := h 4
  have hr (v : Fin 6) : M4_bridgeTriangles.Reaches 0 v := by
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
    · exact ((h01.trans h12).trans h23).trans h34
    · exact (((h01.trans h12).trans h23).trans h34).trans h45
  intro u v
  exact (M4_bridgeTriangles.reaches_reverse_path (hr u)).trans (hr v)

private theorem M4_sharedVertexTriangles_connected : ∀ u v : Fin 5, M4_sharedVertexTriangles.Reaches u v := by
  have h (e : Fin 6) : M4_sharedVertexTriangles.Reaches (M4_sharedVertexTriangles.tail e) (M4_sharedVertexTriangles.head e) :=
    Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
  have h01 : M4_sharedVertexTriangles.Reaches 0 1 := h 0
  have h12 : M4_sharedVertexTriangles.Reaches 1 2 := h 1
  have h03 : M4_sharedVertexTriangles.Reaches 0 3 := h 3
  have h34 : M4_sharedVertexTriangles.Reaches 3 4 := h 4
  have hr (v : Fin 5) : M4_sharedVertexTriangles.Reaches 0 v := by
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact h01
    · exact h01.trans h12
    · exact h03
    · exact h03.trans h34
  intro u v
  exact (M4_sharedVertexTriangles.reaches_reverse_path (hr u)).trans (hr v)



theorem M4_bridge_signedCut :
    signedCut M4_bridgeTriangles {v : Fin 6 | v.val < 3} =
      Pi.single (M := fun _ : Fin 7 => ℤ) 6 1 := by
  classical
  funext e
  fin_cases e <;> norm_num [signedCut, M4_bridgeTriangles, Pi.single, Function.update]

theorem M4_bridge_coordinate_zero (x : Fin 7 → ℤ)
    (hx : x ∈ M4_bridgeTriangles.intCycleLattice) : x 6 = 0 := by
  have hy := signedCut_mem_intCutLattice M4_bridgeTriangles {v : Fin 6 | v.val < 3}
  rw [M4_bridge_signedCut] at hy
  have ho := intCycle_dot_intCut_zero M4_bridgeTriangles x _ hx hy
  simpa [dotProduct_single_one] using ho

theorem M4_bridge_outside_circuits (C : Finset (Fin 7))
    (hC : IsCircuit M4_bridgeTriangles C) : (6 : Fin 7) ∉ C := by
  intro he
  obtain ⟨u, hu, h6, _⟩ := D3_exists_signed_circuit M4_bridgeTriangles hC he
  have hz := M4_bridge_coordinate_zero u hu.1
  omega



theorem M4_bridgeTriangles_boundary :
    M4_bridgeTriangles.edgePartBoundary {e : Fin 7 | e.val < 3} = {2} := by
  classical
  ext v
  change ((∃ e : Fin 7, e.val < 3 ∧ (M4_bridgeTriangles.tail e = v ∨ M4_bridgeTriangles.head e = v)) ∧
    (∃ e : Fin 7, ¬ e.val < 3 ∧ (M4_bridgeTriangles.tail e = v ∨ M4_bridgeTriangles.head e = v))) ↔ v = 2
  fin_cases v <;> decide

theorem M4_sharedVertexTriangles_boundary :
    M4_sharedVertexTriangles.edgePartBoundary {e : Fin 6 | e.val < 3} = {0} := by
  classical
  ext v
  change ((∃ e : Fin 6, e.val < 3 ∧ (M4_sharedVertexTriangles.tail e = v ∨ M4_sharedVertexTriangles.head e = v)) ∧
    (∃ e : Fin 6, ¬ e.val < 3 ∧ (M4_sharedVertexTriangles.tail e = v ∨ M4_sharedVertexTriangles.head e = v))) ↔ v = 0
  fin_cases v <;> decide



theorem M4_bridgeTriangles_cycle_decomposable :
    IsOrthogonallyDecomposable M4_bridgeTriangles.intCycleLattice := by
  classical
  let S : Finset (Fin 7) := {0, 1, 2}
  have hS : (↑S : Set (Fin 7)) = {e : Fin 7 | e.val < 3} := by
    ext e
    fin_cases e <;> decide
  have hSc : (↑(Finset.univ \ S) : Set (Fin 7)) = (↑S : Set (Fin 7))ᶜ := by
    ext e
    simp
  have hB : M4_bridgeTriangles.edgePartBoundary (↑S : Set (Fin 7)) ⊆ {2} := by
    rw [hS, M4_bridgeTriangles_boundary]
  have hBc : M4_bridgeTriangles.edgePartBoundary (↑(Finset.univ \ S) : Set (Fin 7)) ⊆ {2} := by
    rw [hSc, M4_bridgeTriangles.edgePartBoundary_compl]
    exact hB
  have hd := minDegree_of_connected_noPendant M4_bridgeTriangles M4_bridgeTriangles_connected M4_bridgeTriangles_noPendant (by infer_instance)
  have hA := cycle_supportedFactor_ne_bot_of_separator M4_bridgeTriangles S 2 hB (by decide) hd
  have hC := cycle_supportedFactor_ne_bot_of_separator M4_bridgeTriangles (Finset.univ \ S) 2 hBc (by decide) hd
  rw [hSc] at hC
  exact ⟨_, _, hA, hC, F2_cycle_supportedFactors_sup M4_bridgeTriangles _ 2 hB, supportedFactors_compl_orthogonal _ _⟩

theorem M4_sharedVertexTriangles_cycle_decomposable :
    IsOrthogonallyDecomposable M4_sharedVertexTriangles.intCycleLattice := by
  classical
  let S : Finset (Fin 6) := {0, 1, 2}
  have hS : (↑S : Set (Fin 6)) = {e : Fin 6 | e.val < 3} := by
    ext e
    fin_cases e <;> decide
  have hSc : (↑(Finset.univ \ S) : Set (Fin 6)) = (↑S : Set (Fin 6))ᶜ := by
    ext e
    simp
  have hB : M4_sharedVertexTriangles.edgePartBoundary (↑S : Set (Fin 6)) ⊆ {0} := by
    rw [hS, M4_sharedVertexTriangles_boundary]
  have hBc : M4_sharedVertexTriangles.edgePartBoundary (↑(Finset.univ \ S) : Set (Fin 6)) ⊆ {0} := by
    rw [hSc, M4_sharedVertexTriangles.edgePartBoundary_compl]
    exact hB
  have hd := minDegree_of_connected_noPendant M4_sharedVertexTriangles M4_sharedVertexTriangles_connected M4_sharedVertexTriangles_noPendant (by infer_instance)
  have hA := cycle_supportedFactor_ne_bot_of_separator M4_sharedVertexTriangles S 0 hB (by decide) hd
  have hC := cycle_supportedFactor_ne_bot_of_separator M4_sharedVertexTriangles (Finset.univ \ S) 0 hBc (by decide) hd
  rw [hSc] at hC
  exact ⟨_, _, hA, hC, F2_cycle_supportedFactors_sup M4_sharedVertexTriangles _ 0 hB, supportedFactors_compl_orthogonal _ _⟩



theorem M4_bridge_deletion_disconnects :
    ¬ (M4_bridgeTriangles.deleteEdge 6).Reaches (M4_bridgeTriangles.tail 6) (M4_bridgeTriangles.head 6) := by
  intro hr
  have he : (6 : Fin 7) ∈ (Finset.univ : Finset (Fin 7)) := Finset.mem_univ _
  obtain ⟨x, hx, h6, _⟩ := D3_exists_normalized_circulation M4_bridgeTriangles Finset.univ 6 he hr
  have hz := M4_bridge_coordinate_zero x hx
  omega

theorem M4_bridgeTriangles_separable :
    ¬ IsNonseparable M4_bridgeTriangles M4_bridgeTriangles_loopless := by
  intro hn
  exact (F5_cycle_indecomposable_of_nonseparable M4_bridgeTriangles M4_bridgeTriangles_loopless M4_bridgeTriangles_connected hn) M4_bridgeTriangles_cycle_decomposable

theorem M4_sharedVertexTriangles_separable :
    ¬ IsNonseparable M4_sharedVertexTriangles M4_sharedVertexTriangles_loopless := by
  intro hn
  exact (F5_cycle_indecomposable_of_nonseparable M4_sharedVertexTriangles M4_sharedVertexTriangles_loopless M4_sharedVertexTriangles_connected hn) M4_sharedVertexTriangles_cycle_decomposable

theorem M4_bridgeTriangles_cut_decomposable :
    IsOrthogonallyDecomposable M4_bridgeTriangles.intCutLattice := by
  classical
  by_contra hn
  exact M4_bridgeTriangles_separable ((F4_historical_nonseparable_iff_cut_indecomposable M4_bridgeTriangles M4_bridgeTriangles_loopless M4_bridgeTriangles_connected).mpr hn)

theorem M4_sharedVertexTriangles_cut_decomposable :
    IsOrthogonallyDecomposable M4_sharedVertexTriangles.intCutLattice := by
  classical
  by_contra hn
  exact M4_sharedVertexTriangles_separable ((F4_historical_nonseparable_iff_cut_indecomposable M4_sharedVertexTriangles M4_sharedVertexTriangles_loopless M4_sharedVertexTriangles_connected).mpr hn)

theorem M4_bridgeTriangles_hasCircuitSeparatingPartition :
    ¬ HasNoCircuitSeparatingPartition M4_bridgeTriangles := by
  intro hm
  exact M4_bridgeTriangles_separable ((F6_noCircuitSeparatingPartition_iff_nonseparable M4_bridgeTriangles M4_bridgeTriangles_loopless M4_bridgeTriangles_connected M4_bridgeTriangles_noPendant).mp hm)

theorem M4_sharedVertexTriangles_hasCircuitSeparatingPartition :
    ¬ HasNoCircuitSeparatingPartition M4_sharedVertexTriangles := by
  intro hm
  exact M4_sharedVertexTriangles_separable ((F6_noCircuitSeparatingPartition_iff_nonseparable M4_sharedVertexTriangles M4_sharedVertexTriangles_loopless M4_sharedVertexTriangles_connected M4_sharedVertexTriangles_noPendant).mp hm)



section BridgeLoopSensitivity

noncomputable section

/-- Initial network: one vertex and no edges. -/
def I3_initial : Network (Fin 1) (Fin 0) where
  tail e := Fin.elim0 e
  head e := Fin.elim0 e

/-- Adjoining a new vertex and a single bridge. -/
def I3_bridge : Network (Fin 2) (Fin 1) where
  tail _ := 0
  head _ := 1

/-- Adjoining a loop at the original vertex. -/
def I3_loop : Network (Fin 1) (Fin 1) where
  tail _ := 0
  head _ := 0

theorem I3_initial_cycle : I3_initial.intCycleLattice = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  funext e
  exact Fin.elim0 e

theorem I3_initial_cut : I3_initial.intCutLattice = ⊥ :=
  singleVertex_intCutLattice_eq_bot I3_initial

theorem I3_bridge_cycle : I3_bridge.intCycleLattice = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change I3_bridge.incidence ℤ *ᵥ x = 0 at hx
  have h := congrFun hx (0 : Fin 2)
  rw [Network.incidence_mulVec] at h
  have hz : x 0 = 0 := by
    simpa [I3_bridge, Fin.sum_univ_one] using h
  change x = 0
  funext e
  fin_cases e
  exact hz

theorem I3_bridge_cut : I3_bridge.intCutLattice = ⊤ := by
  apply le_antisymm le_top
  intro x hx
  refine ⟨fun v : Fin 2 => if v = 0 then x 0 else 0, ?_⟩
  change (I3_bridge.incidence ℤ)ᵀ *ᵥ (fun v : Fin 2 => if v = 0 then x 0 else 0) = x
  funext e
  rw [Network.transpose_incidence_mulVec]
  fin_cases e
  simp [I3_bridge]

theorem I3_loop_cycle : I3_loop.intCycleLattice = ⊤ :=
  singleVertex_intCycleLattice_eq_top I3_loop

theorem I3_loop_cut : I3_loop.intCutLattice = ⊥ :=
  singleVertex_intCutLattice_eq_bot I3_loop


theorem I3_top_finrank_one :
    Module.finrank ℤ (⊤ : Submodule ℤ (Fin 1 → ℤ)) = 1 := by
  rw [finrank_top, Module.finrank_pi]
  simp

theorem I3_initial_ranks :
    Module.finrank ℤ I3_initial.intCycleLattice = 0 ∧
    Module.finrank ℤ I3_initial.intCutLattice = 0 := by
  rw [I3_initial_cycle, I3_initial_cut]
  exact ⟨zeroIntegralLattice_finrank, zeroIntegralLattice_finrank⟩

theorem I3_bridge_ranks :
    Module.finrank ℤ I3_bridge.intCycleLattice = 0 ∧
    Module.finrank ℤ I3_bridge.intCutLattice = 1 := by
  rw [I3_bridge_cycle, I3_bridge_cut]
  exact ⟨zeroIntegralLattice_finrank, I3_top_finrank_one⟩

theorem I3_loop_ranks :
    Module.finrank ℤ I3_loop.intCycleLattice = 1 ∧
    Module.finrank ℤ I3_loop.intCutLattice = 0 := by
  rw [I3_loop_cycle, I3_loop_cut]
  exact ⟨I3_top_finrank_one, zeroIntegralLattice_finrank⟩

theorem I3_bridge_loop_rank_sensitivity :
    Module.finrank ℤ I3_bridge.intCycleLattice =
      Module.finrank ℤ I3_initial.intCycleLattice ∧
    Module.finrank ℤ I3_bridge.intCutLattice =
      Module.finrank ℤ I3_initial.intCutLattice + 1 ∧
    Module.finrank ℤ I3_loop.intCycleLattice =
      Module.finrank ℤ I3_initial.intCycleLattice + 1 ∧
    Module.finrank ℤ I3_loop.intCutLattice =
      Module.finrank ℤ I3_initial.intCutLattice := by
  rw [I3_initial_ranks.1, I3_initial_ranks.2, I3_bridge_ranks.1,
    I3_bridge_ranks.2, I3_loop_ranks.1, I3_loop_ranks.2]
  decide


theorem I3_bridge_endpoints_reachable :
    I3_bridge.Reaches (I3_bridge.tail 0) (I3_bridge.head 0) := by
  apply Relation.ReflTransGen.single
  exact Or.inl ⟨0, rfl, rfl⟩

theorem I3_bridge_deletion_disconnects :
    ¬ (I3_bridge.deleteEdge 0).Reaches (I3_bridge.tail 0) (I3_bridge.head 0) := by
  have he : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
  unfold Network.deleteEdge
  rw [he, Network.reaches_empty_iff]
  change (0 : Fin 2) ≠ 1
  decide

theorem I3_loop_endpoints_eq :
    I3_loop.tail 0 = I3_loop.head 0 := rfl

/-- Explicit bridge and loop adjunctions have opposite effects on integral lattice ranks. -/
theorem I3_bridge_loop_sensitivity :
    I3_bridge.Reaches (I3_bridge.tail 0) (I3_bridge.head 0) ∧
    ¬ (I3_bridge.deleteEdge 0).Reaches (I3_bridge.tail 0) (I3_bridge.head 0) ∧
    I3_loop.tail 0 = I3_loop.head 0 ∧
    Module.finrank ℤ I3_bridge.intCycleLattice =
      Module.finrank ℤ I3_initial.intCycleLattice ∧
    Module.finrank ℤ I3_bridge.intCutLattice =
      Module.finrank ℤ I3_initial.intCutLattice + 1 ∧
    Module.finrank ℤ I3_loop.intCycleLattice =
      Module.finrank ℤ I3_initial.intCycleLattice + 1 ∧
    Module.finrank ℤ I3_loop.intCutLattice =
      Module.finrank ℤ I3_initial.intCutLattice := by
  exact ⟨I3_bridge_endpoints_reachable, I3_bridge_deletion_disconnects,
    I3_loop_endpoints_eq, I3_bridge_loop_rank_sensitivity⟩


end

end BridgeLoopSensitivity

end Theorie.Reseaux
