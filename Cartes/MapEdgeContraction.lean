import Cartes.MapEdgeDeletion
import Graphes.GraphicDeletion
import Graphes.GraphicContraction

/-! # Edge contraction and vertex identification in rotation maps. -/


namespace Theorie.Reseaux
open PermutationOrbits

universe u

section EdgeContraction

variable {E : Type u} [Finite E]
variable (M : RotationMap E) (e : E)

noncomputable def contractEdge : RotationMap (DeletedEdge e) :=
  (deleteEdge M.dual e).dual

def NonLoopEdge : Prop :=
  M.vertexOf (e, false) ≠ M.vertexOf (e, true)

def ContractionPreservesFaces : Prop :=
  DeletionPreservesVertices M.dual e

noncomputable def lostFaceCount : ℕ := lostVertexCount e M.dual


theorem contractEdge_card_faces_general :
    Nat.card (contractEdge M e).Face + lostFaceCount M e = Nat.card M.Face := by
  have h := deleteEdge_card_vertices_general e M.dual
  simpa [contractEdge, lostFaceCount, RotationMap.Face, RotationMap.Vertex] using h

theorem lostFaceCount_eq_zero_iff :
    lostFaceCount M e = 0 ↔ ContractionPreservesFaces M e :=
  lostVertexCount_eq_zero_iff M.dual e

omit [Finite E] in theorem nonLoopEdge_dual_distinct_faces (hn : NonLoopEdge M e) :
    M.dual.faceOf (e, false) ≠ M.dual.faceOf (e, true) := by
  intro hf
  apply hn
  apply (M.vertexOf_eq_iff _ _).mpr
  have hc := (M.dual.faceOf_eq_iff _ _).mp hf
  rw [RotationMap.dual_facePerm] at hc
  exact hc

variable [DecidableEq E]

theorem contractEdge_card_vertices_general (hn : NonLoopEdge M e) :
    Nat.card (contractEdge M e).Vertex + lostFaceCount M e + 1 = Nat.card M.Vertex := by
  have h := deleteEdge_faces_distinct_general e M.dual (nonLoopEdge_dual_distinct_faces M e hn)
  simpa [contractEdge, lostFaceCount, RotationMap.Vertex, RotationMap.Face] using h

theorem contractEdge_componentCount_general (hn : NonLoopEdge M e) :
    componentCount (contractEdge M e) + lostFaceCount M e = componentCount M := by
  have h := deleteEdge_componentCount_distinct_faces_general M.dual e
    (nonLoopEdge_dual_distinct_faces M e hn)
  simpa [contractEdge, lostFaceCount, componentCount_dual] using h

theorem contractEdge_euler_general (hn : NonLoopEdge M e) :
    (contractEdge M e).eulerCharacteristic + 2 * (lostFaceCount M e : ℤ) =
      M.eulerCharacteristic := by
  have h := deleteEdge_euler_distinct_general M.dual e (nonLoopEdge_dual_distinct_faces M e hn)
  simpa [contractEdge, lostFaceCount, RotationMap.euler_dual] using h

theorem contractEdge_genus (hn : NonLoopEdge M e) :
    combinatorialGenus (contractEdge M e) = combinatorialGenus M := by
  have h := deleteEdge_genus_distinct_faces_general M.dual e
    (nonLoopEdge_dual_distinct_faces M e hn)
  simpa [contractEdge, combinatorialGenus_dual] using h

end EdgeContraction

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section NondegenerateContraction

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

omit [DecidableEq E] in theorem contractEdge_card_faces (hf : ContractionPreservesFaces M e) :
    Nat.card (contractEdge M e).Face = Nat.card M.Face := by
  have hz := (lostFaceCount_eq_zero_iff M e).mpr hf
  have h := contractEdge_card_faces_general M e
  omega

theorem contractEdge_card_vertices (hn : NonLoopEdge M e)
    (hf : ContractionPreservesFaces M e) :
    Nat.card (contractEdge M e).Vertex + 1 = Nat.card M.Vertex := by
  have hz := (lostFaceCount_eq_zero_iff M e).mpr hf
  have h := contractEdge_card_vertices_general M e hn
  omega

theorem contractEdge_componentCount (hn : NonLoopEdge M e)
    (hf : ContractionPreservesFaces M e) :
    componentCount (contractEdge M e) = componentCount M := by
  have hz := (lostFaceCount_eq_zero_iff M e).mpr hf
  have h := contractEdge_componentCount_general M e hn
  omega

theorem contractEdge_euler (hn : NonLoopEdge M e)
    (hf : ContractionPreservesFaces M e) :
    (contractEdge M e).eulerCharacteristic = M.eulerCharacteristic := by
  have hz := (lostFaceCount_eq_zero_iff M e).mpr hf
  have h := contractEdge_euler_general M e hn
  omega

theorem contractEdge_connected (hn : NonLoopEdge M e)
    (hf : ContractionPreservesFaces M e) (hc : M.DartConnected) :
    (contractEdge M e).DartConnected := by
  have he := contractEdge_componentCount M e hn hf
  have ho := componentCount_eq_one_of_connected M hc
  apply dartConnected_of_componentCount_eq_one
  omega

theorem contractEdge_planar_iff (hn : NonLoopEdge M e) :
    CombinatoriallyPlanar (contractEdge M e) ↔ CombinatoriallyPlanar M := by
  unfold CombinatoriallyPlanar
  rw [contractEdge_genus M e hn]

end NondegenerateContraction

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ContractionVertexStructure

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

def contractionRotationAux : Equiv.Perm (Dart E) :=
  swapSuccessors M.rotation (e, false) (e, true)

omit [Finite E] in theorem contractionRotationAux_eq :
    deletionFaceAux M.dual e = contractionRotationAux M e := by
  unfold deletionFaceAux contractionRotationAux
  rw [RotationMap.dual_facePerm]

theorem contractEdge_rotation_transport :
    (restrictedDartEquiv (fun f : E => f ≠ e)).permCongr (contractEdge M e).rotation =
      inducedPerm (contractionRotationAux M e) (deletionRetained e) := by
  change (restrictedDartEquiv (fun f : E => f ≠ e)).permCongr (deleteEdge M.dual e).facePerm =
    inducedPerm (contractionRotationAux M e) (deletionRetained e)
  rw [← contractionRotationAux_eq M e]
  exact deleteEdge_facePerm_transport M.dual e

noncomputable def contractEdgeVertexEquivAux :
    (contractEdge M e).Vertex ≃ RetainedOrbit (contractionRotationAux M e) (deletionRetained e) := by
  have h := contractionRotationAux_eq M e
  rw [← h]
  exact deleteEdgeFaceEquiv M.dual e

theorem contractEdge_vertex_sameCycle_iff (a b : Dart (DeletedEdge e)) :
    (contractEdge M e).rotation.SameCycle a b ↔
      (contractionRotationAux M e).SameCycle
        (restrictedDartInclusion (fun f : E => f ≠ e) a)
        (restrictedDartInclusion (fun f : E => f ≠ e) b) := by
  have h := permCongr_sameCycle_iff (restrictedDartEquiv (fun f : E => f ≠ e))
    (contractEdge M e).rotation a b
  rw [contractEdge_rotation_transport M e] at h
  exact h.symm.trans (inducedPerm_sameCycle_iff (contractionRotationAux M e)
    (deletionRetained e) (restrictedDartEquiv (fun f : E => f ≠ e) a)
    (restrictedDartEquiv (fun f : E => f ≠ e) b))

theorem contractionRotationAux_merges_endpoints (hn : NonLoopEdge M e) :
    (contractionRotationAux M e).SameCycle (e, false) (e, true) := by
  apply swapSuccessors_merge_sameCycle
  intro h
  exact hn ((M.vertexOf_eq_iff _ _).mpr h)

end ContractionVertexStructure

end Theorie.Reseaux
namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ContractedVertexCharacterization

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

theorem contractionRotationAux_merged_orbit_iff
    (hn : NonLoopEdge M e) (d : Dart E) :
    (contractionRotationAux M e).SameCycle (e, false) d ↔
      M.vertexOf (e, false) = M.vertexOf d ∨
        M.vertexOf (e, true) = M.vertexOf d := by
  have h : ¬ M.rotation.SameCycle (e, false) (e, true) :=
    fun h => hn ((M.vertexOf_eq_iff _ _).mpr h)
  unfold contractionRotationAux
  rw [swapMerge_union_iff M.rotation (e, false) (e, true) h d]
  rw [M.vertexOf_eq_iff, M.vertexOf_eq_iff]

theorem contractionRotationAux_unaffected_orbit_iff
    (d z : Dart E)
    (h₀ : M.vertexOf d ≠ M.vertexOf (e, false))
    (h₁ : M.vertexOf d ≠ M.vertexOf (e, true)) :
    (contractionRotationAux M e).SameCycle d z ↔ M.rotation.SameCycle d z := by
  unfold contractionRotationAux
  apply swapSuccessors_unaffected_sameCycle_iff
  exact ⟨fun h => h₀ ((M.vertexOf_eq_iff _ _).mpr h),
    fun h => h₁ ((M.vertexOf_eq_iff _ _).mpr h)⟩

theorem contractEdge_unaffected_vertex_iff
    (a b : Dart (DeletedEdge e))
    (h₀ : M.vertexOf (restrictedDartInclusion (fun f : E => f ≠ e) a) ≠ M.vertexOf (e, false))
    (h₁ : M.vertexOf (restrictedDartInclusion (fun f : E => f ≠ e) a) ≠ M.vertexOf (e, true)) :
    (contractEdge M e).vertexOf a = (contractEdge M e).vertexOf b ↔
      M.vertexOf (restrictedDartInclusion (fun f : E => f ≠ e) a) =
        M.vertexOf (restrictedDartInclusion (fun f : E => f ≠ e) b) := by
  rw [(contractEdge M e).vertexOf_eq_iff, contractEdge_vertex_sameCycle_iff M e]
  rw [contractionRotationAux_unaffected_orbit_iff M e _ _ h₀ h₁]
  exact (M.vertexOf_eq_iff _ _).symm

end ContractedVertexCharacterization

end Theorie.Reseaux


namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ContractionIdentification

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

def IncidentVertex (v : M.Vertex) : Prop :=
  M.toNetwork.IncidentVertex e v

theorem contractionRotationAux_incident_iff
    (hn : NonLoopEdge M e) (d : Dart E) :
    (contractionRotationAux M e).SameCycle (e, false) d ↔
      IncidentVertex M e (M.vertexOf d) := by
  rw [contractionRotationAux_merged_orbit_iff M e hn]
  unfold IncidentVertex
  constructor <;> intro h <;> rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem contractionRotationAux_sameCycle_iff
    (hn : NonLoopEdge M e) (d z : Dart E) :
    (contractionRotationAux M e).SameCycle d z ↔
      M.vertexOf d = M.vertexOf z ∨
        (IncidentVertex M e (M.vertexOf d) ∧
          IncidentVertex M e (M.vertexOf z)) := by
  classical
  by_cases hd : IncidentVertex M e (M.vertexOf d)
  · have hc := (contractionRotationAux_incident_iff M e hn d).mpr hd
    constructor
    · intro h
      exact Or.inr ⟨hd, (contractionRotationAux_incident_iff M e hn z).mp (hc.trans h)⟩
    · intro h
      have hz : IncidentVertex M e (M.vertexOf z) := by
        rcases h with h | h
        · rw [← h]
          exact hd
        · exact h.2
      exact hc.symm.trans ((contractionRotationAux_incident_iff M e hn z).mpr hz)
  · have h₀ : M.vertexOf d ≠ M.vertexOf (e, false) := fun h => hd (Or.inl h)
    have h₁ : M.vertexOf d ≠ M.vertexOf (e, true) := fun h => hd (Or.inr h)
    rw [contractionRotationAux_unaffected_orbit_iff M e d z h₀ h₁]
    rw [← M.vertexOf_eq_iff]
    simp [hd]

theorem contractEdge_vertexOf_eq_iff
    (hn : NonLoopEdge M e) (a b : Dart (DeletedEdge e)) :
    (contractEdge M e).vertexOf a = (contractEdge M e).vertexOf b ↔
      M.vertexOf (restrictedDartInclusion (fun f : E => f ≠ e) a) =
        M.vertexOf (restrictedDartInclusion (fun f : E => f ≠ e) b) ∨
      (IncidentVertex M e (M.vertexOf (restrictedDartInclusion (fun f : E => f ≠ e) a)) ∧
       IncidentVertex M e (M.vertexOf (restrictedDartInclusion (fun f : E => f ≠ e) b))) := by
  rw [(contractEdge M e).vertexOf_eq_iff, contractEdge_vertex_sameCycle_iff M e]
  exact contractionRotationAux_sameCycle_iff M e hn _ _

end ContractionIdentification

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ElementaryContraction

variable {E : Type u} [Finite E]
variable (M : RotationMap E) (e : E)

def ElementaryEdge : Prop :=
  M.rotation (e, false) = (e, false) ∧
    M.rotation (e, true) = (e, true)

omit [Finite E] in theorem elementaryEdge_facePerm (h : ElementaryEdge M e) :
    M.facePerm (e, false) = (e, true) ∧
      M.facePerm (e, true) = (e, false) := by
  constructor
  · simpa using h.2
  · simpa using h.1

omit [Finite E] in theorem nonLoopEdge_facePerm_ne_self (hn : NonLoopEdge M e) (b : Bool) :
    M.facePerm (e, b) ≠ (e, b) := by
  intro h
  apply hn
  cases b
  · have hr : M.rotation (e, true) = (e, false) := by simpa using h
    have hv := M.vertexOf_rotation (e, true)
    rw [hr] at hv
    exact hv
  · have hr : M.rotation (e, false) = (e, true) := by simpa using h
    have hv := M.vertexOf_rotation (e, false)
    rw [hr] at hv
    exact hv.symm

omit [Finite E] in theorem entirelyRemovedFace_elementary (hn : NonLoopEdge M e) (d : Dart E)
    (h : EntirelyRemovedOrbit e M.facePerm d) : ElementaryEdge M e := by
  have hd : d.1 = e := not_not.mp (h d (Equiv.Perm.SameCycle.refl _ _))
  have hs : (M.facePerm d).1 = e := not_not.mp (h _ ⟨1, by simp⟩)
  rcases d with ⟨f, b⟩
  change f = e at hd
  subst f
  have hstep : ∀ c : Bool, (M.facePerm (e, c)).1 = e →
      M.facePerm (e, c) = (e, !c) := by
    intro c hc
    have hnself := nonLoopEdge_facePerm_ne_self M e hn c
    rcases he : M.facePerm (e, c) with ⟨g, t⟩
    have hg : g = e := by simpa [he] using hc
    subst g
    cases c <;> cases t <;> simp_all
  have hb := hstep b hs
  have ht : M.facePerm.SameCycle (e, b) (e, !b) := ⟨1, by simpa using hb⟩
  have hc : (M.facePerm (e, !b)).1 = e := not_not.mp (h _ (ht.trans ⟨1, by simp⟩))
  have hother := hstep (!b) hc
  cases b
  · exact ⟨by simpa using hother, by simpa using hb⟩
  · exact ⟨by simpa using hb, by simpa using hother⟩

theorem elementaryEdge_faceOrbit_removed (h : ElementaryEdge M e) (b : Bool) :
    EntirelyRemovedOrbit e M.facePerm (e, b) := by
  have hf := elementaryEdge_facePerm M e h
  intro d hd
  obtain ⟨n, hn⟩ := hd.exists_nat_pow_eq
  have hp : ∀ k : ℕ, ((M.facePerm ^ k) (e, b)).1 = e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases he : (M.facePerm ^ k) (e, b) with ⟨f, c⟩
      have heq : f = e := by simpa [he] using ih
      subst f
      cases c
      · rw [hf.1]
      · rw [hf.2]
  rw [← hn]
  exact not_not.mpr (hp n)

end ElementaryContraction

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ContractionDomain

variable {E : Type u} [Finite E]
variable (M : RotationMap E) (e : E)

theorem contractionPreservesFaces_iff_not_elementary (hn : NonLoopEdge M e) :
    ContractionPreservesFaces M e ↔ ¬ ElementaryEdge M e := by
  classical
  constructor
  · intro hp he
    obtain ⟨d, hd, hv⟩ := hp (M.dual.vertexOf (e, false))
    have hc : M.facePerm.SameCycle (e, false) d :=
      ((M.dual.vertexOf_eq_iff _ _).mp hv).symm
    exact elementaryEdge_faceOrbit_removed M e he false d hc hd
  · intro he
    unfold ContractionPreservesFaces DeletionPreservesVertices
    intro v
    obtain ⟨d, hd⟩ := M.dual.vertexOf_surjective v
    by_contra h
    apply he
    apply entirelyRemovedFace_elementary M e hn d
    intro z hz hze
    apply h
    refine ⟨z, hze, ?_⟩
    exact ((M.dual.vertexOf_eq_iff _ _).mpr hz).symm.trans hd

theorem lostFaceCount_eq_zero_iff_not_elementary (hn : NonLoopEdge M e) :
    lostFaceCount M e = 0 ↔ ¬ ElementaryEdge M e :=
  (lostFaceCount_eq_zero_iff M e).trans (contractionPreservesFaces_iff_not_elementary M e hn)

variable [DecidableEq E]

theorem contractEdge_euler_of_not_elementary (hn : NonLoopEdge M e)
    (he : ¬ ElementaryEdge M e) :
    (contractEdge M e).eulerCharacteristic = M.eulerCharacteristic :=
  contractEdge_euler M e hn ((contractionPreservesFaces_iff_not_elementary M e hn).mpr he)

theorem contractEdge_connected_of_not_elementary (hn : NonLoopEdge M e)
    (he : ¬ ElementaryEdge M e) (hc : M.DartConnected) :
    (contractEdge M e).DartConnected :=
  contractEdge_connected M e hn ((contractionPreservesFaces_iff_not_elementary M e hn).mpr he) hc

end ContractionDomain

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section ElementaryContractionCount

variable {E : Type u} [Finite E]
variable (M : RotationMap E) (e : E)

noncomputable def elementaryLostFace (he : ElementaryEdge M e) :
    LostOrbit e M.dual.rotation := by
  refine ⟨PermutationOrbits.classOf M.dual.rotation (e, false), ?_⟩
  intro d hd
  have hc := (PermutationOrbits.classOf_eq_iff M.dual.rotation d (e, false)).mp hd
  exact elementaryEdge_faceOrbit_removed M e he false d hc.symm

theorem elementaryLostFace_unique (he : ElementaryEdge M e)
    (q : LostOrbit e M.dual.rotation) :
    q = elementaryLostFace M e he := by
  obtain ⟨d, hd⟩ := PermutationOrbits.classOf_surjective M.dual.rotation q.val
  have hde : d.1 = e := not_not.mp (q.property d hd)
  apply Subtype.ext
  change q.val = PermutationOrbits.classOf M.dual.rotation (e, false)
  rw [← hd]
  apply (PermutationOrbits.classOf_eq_iff _ _ _).mpr
  rcases d with ⟨f, b⟩
  change f = e at hde
  subst f
  cases b
  · exact Equiv.Perm.SameCycle.refl _ _
  · refine ⟨1, ?_⟩
    simpa using (elementaryEdge_facePerm M e he).2

theorem lostFaceCount_elementary (he : ElementaryEdge M e) :
    lostFaceCount M e = 1 := by
  classical
  let h : LostOrbit e M.dual.rotation ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => elementaryLostFace M e he
      left_inv := fun q => (elementaryLostFace_unique M e he q).symm
      right_inv := fun x => by cases x; rfl }
  change Nat.card (LostOrbit e M.dual.rotation) = 1
  calc
    Nat.card (LostOrbit e M.dual.rotation) = Nat.card Unit := Nat.card_congr h
    _ = 1 := by simp

theorem lostFaceCount_nonLoop_cases (hn : NonLoopEdge M e) :
    (ElementaryEdge M e → lostFaceCount M e = 1) ∧
      (¬ ElementaryEdge M e → lostFaceCount M e = 0) := by
  constructor
  · exact lostFaceCount_elementary M e
  · exact (lostFaceCount_eq_zero_iff_not_elementary M e hn).mpr

variable [DecidableEq E]

theorem contractEdge_elementary_counts (hn : NonLoopEdge M e)
    (he : ElementaryEdge M e) :
    Nat.card (contractEdge M e).Vertex + 2 = Nat.card M.Vertex ∧
    Nat.card (contractEdge M e).Face + 1 = Nat.card M.Face ∧
    componentCount (contractEdge M e) + 1 = componentCount M ∧
    (contractEdge M e).eulerCharacteristic + 2 = M.eulerCharacteristic := by
  have hl := lostFaceCount_elementary M e he
  have hv := contractEdge_card_vertices_general M e hn
  have hf := contractEdge_card_faces_general M e
  have hc := contractEdge_componentCount_general M e hn
  have hχ := contractEdge_euler_general M e hn
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

end ElementaryContractionCount

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section DeletionContractionDuality

variable {E : Type u} [Finite E]
variable (M : RotationMap E) (e : E)

@[simp] theorem contractEdge_dual :
    (contractEdge M e).dual = deleteEdge M.dual e := by
  unfold contractEdge
  exact RotationMap.dual_dual _

@[simp] theorem contractEdge_of_dual :
    contractEdge M.dual e = (deleteEdge M e).dual := by
  unfold contractEdge
  rw [RotationMap.dual_dual]

theorem deleteEdge_dual :
    (deleteEdge M e).dual = contractEdge M.dual e :=
  (contractEdge_of_dual M e).symm

theorem deleteEdge_of_dual :
    deleteEdge M.dual e = (contractEdge M e).dual :=
  (contractEdge_dual M e).symm

end DeletionContractionDuality

end Theorie.Reseaux


namespace Theorie.Reseaux
open PermutationOrbits

universe u v

section HistoricalEdgeIndices

variable {E : Type u} [Fintype E] [DecidableEq E]

def historicalEdgeEquiv (e : E) :
    DeletedEdge e ≃ ↥(Finset.univ.erase e : Finset E) :=
  Theorie.RelationalSurgery.eraseUnivEquiv e

@[simp] theorem historicalEdgeEquiv_val (e : E) (f : DeletedEdge e) :
    (historicalEdgeEquiv e f).val = f.val := rfl

end HistoricalEdgeIndices

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section HistoricalContractionLabels

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E) [DecidableEq M.Vertex]

def historicalContractDartLabel (d : Dart (DeletedEdge e)) :
    M.toNetwork.ContractVertex e :=
  M.toNetwork.contractVertex e
    (M.vertexOf (restrictedDartInclusion (fun f : E => f ≠ e) d))

def HistoricalRetainedContractVertex :=
  Set.range (historicalContractDartLabel M e)
def historicalRetainedContractLabel (d : Dart (DeletedEdge e)) :
    HistoricalRetainedContractVertex M e :=
  Set.rangeFactorization (historicalContractDartLabel M e) d
omit [Finite E] [DecidableEq E] in theorem historicalRetainedContractLabel_surjective :
    Function.Surjective (historicalRetainedContractLabel M e) := by
  intro v
  obtain ⟨d, hd⟩ := v.property
  exact ⟨d, Subtype.ext hd⟩

theorem historicalContractDartLabel_eq_iff (hn : NonLoopEdge M e)
    (a b : Dart (DeletedEdge e)) :
    historicalContractDartLabel M e a = historicalContractDartLabel M e b ↔
      (contractEdge M e).vertexOf a = (contractEdge M e).vertexOf b := by
  unfold historicalContractDartLabel
  rw [M.toNetwork.contractVertex_eq_iff e]
  rw [contractEdge_vertexOf_eq_iff M e hn]
  rfl

theorem historicalRetainedContractLabel_labels (hn : NonLoopEdge M e) :
    PermutationOrbits.Labels (contractEdge M e).rotation
      (historicalRetainedContractLabel M e) := by
  refine ⟨historicalRetainedContractLabel_surjective M e, ?_⟩
  intro a b
  constructor
  · intro h
    have hv : historicalContractDartLabel M e a = historicalContractDartLabel M e b :=
      congrArg Subtype.val h
    exact ((contractEdge M e).vertexOf_eq_iff a b).mp
      ((historicalContractDartLabel_eq_iff M e hn a b).mp hv)
  · intro h
    apply Subtype.ext
    exact (historicalContractDartLabel_eq_iff M e hn a b).mpr
      (((contractEdge M e).vertexOf_eq_iff a b).mpr h)

noncomputable def historicalContractVertexEquiv (hn : NonLoopEdge M e) :
    (contractEdge M e).Vertex ≃ HistoricalRetainedContractVertex M e :=
  PermutationOrbits.labelEquiv (contractEdge M e).rotation
    (historicalRetainedContractLabel M e) (historicalRetainedContractLabel_labels M e hn)

@[simp] theorem historicalContractVertexEquiv_vertexOf (hn : NonLoopEdge M e)
    (d : Dart (DeletedEdge e)) :
    historicalContractVertexEquiv M e hn ((contractEdge M e).vertexOf d) =
      historicalRetainedContractLabel M e d := by
  exact PermutationOrbits.labelEquiv_classOf _ _ _ d

end HistoricalContractionLabels

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section HistoricalContractionIncidence

variable {E : Type u} [Fintype E] [DecidableEq E]
variable (M : RotationMap E) (e : E) [DecidableEq M.Vertex]

noncomputable def historicalContractVertexInclusion (hn : NonLoopEdge M e) :
    (contractEdge M e).Vertex → M.toNetwork.ContractVertex e :=
  fun v => (historicalContractVertexEquiv M e hn v).val

theorem historicalContractVertexInclusion_injective (hn : NonLoopEdge M e) :
    Function.Injective (historicalContractVertexInclusion M e hn) := by
  intro a b h
  apply (historicalContractVertexEquiv M e hn).injective
  exact Subtype.ext h

@[simp] theorem historicalContractVertexInclusion_vertexOf (hn : NonLoopEdge M e)
    (d : Dart (DeletedEdge e)) :
    historicalContractVertexInclusion M e hn ((contractEdge M e).vertexOf d) =
      historicalContractDartLabel M e d := by
  unfold historicalContractVertexInclusion
  rw [historicalContractVertexEquiv_vertexOf]
  rfl

theorem historicalContract_tail (hn : NonLoopEdge M e) (f : DeletedEdge e) :
    historicalContractVertexInclusion M e hn ((contractEdge M e).toNetwork.tail f) =
      (M.toNetwork.contractEdge e).tail (historicalEdgeEquiv e f) := by
  change historicalContractVertexInclusion M e hn ((contractEdge M e).vertexOf (f, false)) =
    M.toNetwork.contractVertex e (M.vertexOf (f.val, false))
  rw [historicalContractVertexInclusion_vertexOf]
  rfl

theorem historicalContract_head (hn : NonLoopEdge M e) (f : DeletedEdge e) :
    historicalContractVertexInclusion M e hn ((contractEdge M e).toNetwork.head f) =
      (M.toNetwork.contractEdge e).head (historicalEdgeEquiv e f) := by
  change historicalContractVertexInclusion M e hn ((contractEdge M e).vertexOf (f, true)) =
    M.toNetwork.contractVertex e (M.vertexOf (f.val, true))
  rw [historicalContractVertexInclusion_vertexOf]
  rfl

theorem historicalContract_origin (hn : NonLoopEdge M e) (d : Dart (DeletedEdge e)) :
    historicalContractVertexInclusion M e hn ((contractEdge M e).toNetwork.dartOrigin d) =
      (M.toNetwork.contractEdge e).dartOrigin (historicalEdgeEquiv e d.1, d.2) := by
  rcases d with ⟨f, b⟩
  cases b
  · simpa only [Network.dartOrigin_false] using historicalContract_tail M e hn f
  · simpa only [Network.dartOrigin_true] using historicalContract_head M e hn f

theorem historicalContractVertexInclusion_range (hn : NonLoopEdge M e)
    (v : M.toNetwork.ContractVertex e) :
    (∃ q, historicalContractVertexInclusion M e hn q = v) ↔
      ∃ d : Dart (DeletedEdge e), historicalContractDartLabel M e d = v := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨d, hd⟩ := (contractEdge M e).vertexOf_surjective q
    refine ⟨d, ?_⟩
    rw [← historicalContractVertexInclusion_vertexOf M e hn d, hd, hq]
  · rintro ⟨d, hd⟩
    exact ⟨(contractEdge M e).vertexOf d,
      (historicalContractVertexInclusion_vertexOf M e hn d).trans hd⟩

end HistoricalContractionIncidence

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section HistoricalContractBijection

variable {E : Type u} [Fintype E] [DecidableEq E]
variable (M : RotationMap E) (e : E) [DecidableEq M.Vertex]

omit [DecidableEq M.Vertex] in theorem historicalContractVertex_card_eq (hn : NonLoopEdge M e)
    (he : ¬ ElementaryEdge M e) :
    Nat.card (contractEdge M e).Vertex = Nat.card (M.toNetwork.ContractVertex e) := by
  let : Finite M.Vertex := M.finite_vertex
  have h₁ := contractEdge_card_vertices M e hn
    ((contractionPreservesFaces_iff_not_elementary M e hn).mpr he)
  have h₂ := M.toNetwork.contractVertex_card e hn
  omega

theorem historicalContractVertexInclusion_surjective (hn : NonLoopEdge M e)
    (he : ¬ ElementaryEdge M e) :
    Function.Surjective (historicalContractVertexInclusion M e hn) := by
  classical
  let : Finite M.Vertex := M.finite_vertex
  let : Finite (contractEdge M e).Vertex := (contractEdge M e).finite_vertex
  let : Fintype (contractEdge M e).Vertex := Fintype.ofFinite _
  let : Fintype (M.toNetwork.ContractVertex e) := Fintype.ofFinite _
  have hc : Fintype.card (contractEdge M e).Vertex =
      Fintype.card (M.toNetwork.ContractVertex e) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact historicalContractVertex_card_eq M e hn he
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨historicalContractVertexInclusion_injective M e hn, hc⟩ |>.2

noncomputable def historicalContractFullVertexEquiv (hn : NonLoopEdge M e)
    (he : ¬ ElementaryEdge M e) :
    (contractEdge M e).Vertex ≃ M.toNetwork.ContractVertex e :=
  Equiv.ofBijective (historicalContractVertexInclusion M e hn)
    ⟨historicalContractVertexInclusion_injective M e hn,
      historicalContractVertexInclusion_surjective M e hn he⟩

theorem historicalContractFull_tail (hn : NonLoopEdge M e)
    (he : ¬ ElementaryEdge M e) (f : DeletedEdge e) :
    historicalContractFullVertexEquiv M e hn he ((contractEdge M e).toNetwork.tail f) =
      (M.toNetwork.contractEdge e).tail (historicalEdgeEquiv e f) :=
  historicalContract_tail M e hn f

theorem historicalContractFull_head (hn : NonLoopEdge M e)
    (he : ¬ ElementaryEdge M e) (f : DeletedEdge e) :
    historicalContractFullVertexEquiv M e hn he ((contractEdge M e).toNetwork.head f) =
      (M.toNetwork.contractEdge e).head (historicalEdgeEquiv e f) :=
  historicalContract_head M e hn f

end HistoricalContractBijection

end Theorie.Reseaux


namespace Theorie.Reseaux
open PermutationOrbits

universe u

section HistoricalDeletionIncidence

variable {E : Type u} [Fintype E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

theorem historicalDelete_tail (f : DeletedEdge e) :
    deleteEdgeVertexInclusion M e ((deleteEdge M e).toNetwork.tail f) =
      (M.toNetwork.deleteEdge e).tail (historicalEdgeEquiv e f) := by
  change restrictedVertexInclusion M (fun f : E => f ≠ e)
    ((restrictedMap M (fun f : E => f ≠ e)).vertexOf (f, false)) =
      M.vertexOf (f.val, false)
  rw [restrictedVertexInclusion_vertexOf]
  rfl

theorem historicalDelete_head (f : DeletedEdge e) :
    deleteEdgeVertexInclusion M e ((deleteEdge M e).toNetwork.head f) =
      (M.toNetwork.deleteEdge e).head (historicalEdgeEquiv e f) := by
  change restrictedVertexInclusion M (fun f : E => f ≠ e)
    ((restrictedMap M (fun f : E => f ≠ e)).vertexOf (f, true)) =
      M.vertexOf (f.val, true)
  rw [restrictedVertexInclusion_vertexOf]
  rfl

theorem historicalDelete_origin (d : Dart (DeletedEdge e)) :
    deleteEdgeVertexInclusion M e ((deleteEdge M e).toNetwork.dartOrigin d) =
      (M.toNetwork.deleteEdge e).dartOrigin (historicalEdgeEquiv e d.1, d.2) := by
  rcases d with ⟨f, b⟩
  cases b
  · simpa only [Network.dartOrigin_false] using historicalDelete_tail M e f
  · simpa only [Network.dartOrigin_true] using historicalDelete_head M e f

omit [DecidableEq E] in theorem historicalDeleteVertexInclusion_range (v : M.Vertex) :
    (∃ q, deleteEdgeVertexInclusion M e q = v) ↔
      ∃ d : Dart E, d.1 ≠ e ∧ M.vertexOf d = v := by
  exact restrictedVertexInclusion_range_iff M (fun f : E => f ≠ e) v

noncomputable def historicalDeleteFullVertexEquiv (hv : DeletionPreservesVertices M e) :
    (deleteEdge M e).Vertex ≃ M.Vertex :=
  Equiv.ofBijective (deleteEdgeVertexInclusion M e)
    ⟨deleteEdgeVertexInclusion_injective M e, deleteEdgeVertexInclusion_surjective M e hv⟩

theorem historicalDeleteFull_tail (hv : DeletionPreservesVertices M e) (f : DeletedEdge e) :
    historicalDeleteFullVertexEquiv M e hv ((deleteEdge M e).toNetwork.tail f) =
      (M.toNetwork.deleteEdge e).tail (historicalEdgeEquiv e f) :=
  historicalDelete_tail M e f

theorem historicalDeleteFull_head (hv : DeletionPreservesVertices M e) (f : DeletedEdge e) :
    historicalDeleteFullVertexEquiv M e hv ((deleteEdge M e).toNetwork.head f) =
      (M.toNetwork.deleteEdge e).head (historicalEdgeEquiv e f) :=
  historicalDelete_head M e f

end HistoricalDeletionIncidence

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section LoopContraction

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

def LoopEdge : Prop :=
  M.vertexOf (e, false) = M.vertexOf (e, true)

omit [Finite E] [DecidableEq E] in theorem loopEdge_dual_same_face (hl : LoopEdge M e) :
    M.dual.faceOf (e, false) = M.dual.faceOf (e, true) := by
  apply (M.dual.faceOf_eq_iff _ _).mpr
  rw [RotationMap.dual_facePerm]
  exact (M.vertexOf_eq_iff _ _).mp hl

theorem contractLoop_card_vertices_general (hl : LoopEdge M e) :
    Nat.card (contractEdge M e).Vertex + lostFaceCount M e = Nat.card M.Vertex + 1 := by
  have h := deleteEdge_faces_same_general e M.dual (loopEdge_dual_same_face M e hl)
  simpa [contractEdge, lostFaceCount, RotationMap.Vertex, RotationMap.Face] using h

theorem contractLoop_euler_general (hl : LoopEdge M e) :
    (contractEdge M e).eulerCharacteristic + 2 * (lostFaceCount M e : ℤ) =
      M.eulerCharacteristic + 2 := by
  have h := deleteEdge_euler_same_general M.dual e (loopEdge_dual_same_face M e hl)
  simpa [contractEdge, lostFaceCount, RotationMap.euler_dual] using h

theorem contractLoop_card_vertices_of_preserved_faces (hl : LoopEdge M e)
    (hf : ContractionPreservesFaces M e) :
    Nat.card (contractEdge M e).Vertex = Nat.card M.Vertex + 1 := by
  have hz := (lostFaceCount_eq_zero_iff M e).mpr hf
  have hc := contractLoop_card_vertices_general M e hl
  omega

theorem contractLoop_genus_bounds :
    combinatorialGenus (contractEdge M e) ≤ combinatorialGenus M ∧
      combinatorialGenus M ≤ combinatorialGenus (contractEdge M e) + 1 := by
  have h := deleteEdge_genus_bounds M.dual e
  simpa [contractEdge, combinatorialGenus_dual] using h

end LoopContraction

end Theorie.Reseaux

namespace Theorie.Reseaux
open PermutationOrbits

universe u

section LoopContractionObstruction

variable {E : Type u} [Finite E] [DecidableEq E]
variable (M : RotationMap E) (e : E)

theorem contractLoop_historical_card_ne (hl : LoopEdge M e)
    (hf : ContractionPreservesFaces M e) :
    Nat.card (contractEdge M e).Vertex ≠ Nat.card (M.toNetwork.ContractVertex e) := by
  have hc := contractLoop_card_vertices_of_preserved_faces M e hl hf
  have hh := M.toNetwork.contractLoopVertex_card e hl
  omega

theorem contractLoop_no_historicalVertexEquiv (hl : LoopEdge M e)
    (hf : ContractionPreservesFaces M e) :
    ¬ Nonempty ((contractEdge M e).Vertex ≃ M.toNetwork.ContractVertex e) := by
  rintro ⟨i⟩
  exact contractLoop_historical_card_ne M e hl hf (Nat.card_congr i)

end LoopContractionObstruction

end Theorie.Reseaux
