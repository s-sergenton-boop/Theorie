import Matroides.MatroidComponents
import Matroides.MatroidTransport

/-!
# Nonseparating cocircuits

Matroidal characterization and transport under equivalences of ground types.
-/

namespace Theorie.Reseaux

open Theorie.Matroides
open scoped Matroid

section NonseparatingCocircuits

variable {E : Type*}

def whitneyNonseparatingCocircuit (M : Matroid E) (B : Set E) : Prop :=
  M.IsCocircuit B ∧ MatroidCircuitConnected (M ＼ B)

end NonseparatingCocircuits

#print axioms whitneyNonseparatingCocircuit

section WhitneyConnectivityTransport

variable {α β : Type*}

theorem whitney_mapEquiv_connected_iff (M : Matroid α) (f : α ≃ β) :
    MatroidCircuitConnected (M.mapEquiv f) ↔ MatroidCircuitConnected M := by
  exact matroid_mapEmbedding_connected_iff M f.toEmbedding

theorem whitney_mapEquiv_delete_connected_iff (M : Matroid α)
    (f : α ≃ β) (B : Set α) :
    MatroidCircuitConnected ((M.mapEquiv f) ＼ (Set.image f B)) ↔
      MatroidCircuitConnected (M ＼ B) := by
  rw [← Matroid.mapEquiv_delete M f B]
  exact whitney_mapEquiv_connected_iff (M ＼ B) f

end WhitneyConnectivityTransport

#print axioms whitney_mapEquiv_connected_iff
#print axioms whitney_mapEquiv_delete_connected_iff
section WhitneyCocircuitTransport

variable {α β : Type*}

theorem whitney_mapEquiv_image_isCocircuit_iff (M : Matroid α)
    (f : α ≃ β) (B : Set α) (hB : B ⊆ M.E) :
    (M.mapEquiv f).IsCocircuit (Set.image f B) ↔ M.IsCocircuit B := by
  have hdual : (M.mapEquiv f)✶ = M✶.mapEquiv f := by
    simp only [Matroid.mapEquiv_eq_map, Matroid.map_dual]
  rw [Matroid.isCocircuit_def, Matroid.isCocircuit_def, hdual]
  have hd : B ⊆ M✶.E := by
    rw [Matroid.dual_ground]
    exact hB
  exact matroid_mapEmbedding_image_isCircuit_iff M✶ f.toEmbedding B hd

theorem whitney_mapEquiv_nonseparatingCocircuit_iff (M : Matroid α)
    (f : α ≃ β) (B : Set α) (hB : B ⊆ M.E) :
    whitneyNonseparatingCocircuit (M.mapEquiv f) (Set.image f B) ↔
      whitneyNonseparatingCocircuit M B := by
  unfold whitneyNonseparatingCocircuit
  rw [whitney_mapEquiv_image_isCocircuit_iff M f B hB,
    whitney_mapEquiv_delete_connected_iff M f B]

end WhitneyCocircuitTransport

#print axioms whitney_mapEquiv_image_isCocircuit_iff
#print axioms whitney_mapEquiv_nonseparatingCocircuit_iff

end Theorie.Reseaux
