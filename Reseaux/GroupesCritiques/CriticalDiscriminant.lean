import Graphes.GraphicLatticeDiscriminant
import Reseaux.GroupesCritiques.CriticalEdgeClasses

/-!
# Critical groups and discriminant duality

Critical group identifications, opposite pairings, incidence duality and marked classes.
-/

noncomputable section

open Theorie
open scoped BigOperators Matrix

namespace Theorie.Reseaux

section CriticalDiscriminantIdentification

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def intrinsicCycleCriticalEquiv (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) :
    IntrinsicDiscriminant G.intCycleLattice ≃ₗ[ℤ] G.CriticalGroup g :=
  (intrinsicEdgeCycleDiscriminantEquiv G g hg).symm.trans (G.edgeCriticalEquiv g hg)

def intrinsicCutCriticalEquiv (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) :
    IntrinsicDiscriminant G.intCutLattice ≃ₗ[ℤ] G.CriticalGroup g :=
  (intrinsicEdgeCutDiscriminantEquiv G g hg).symm.trans (G.edgeCriticalEquiv g hg)

theorem intrinsicCycleCriticalEquiv_class (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) (z : E → ℤ) :
    intrinsicCycleCriticalEquiv G g hg
      (intrinsicDiscriminantProjection G.intCycleLattice z) =
        integerMatrixClass (G.reducedLaplacian {g} ℤ)
          (G.reducedIncidence {g} ℤ *ᵥ z) := by
  rw [← intrinsicEdgeCycleDiscriminantEquiv_class G g hg z]
  simpa [intrinsicCycleCriticalEquiv] using
    G.edgeCriticalEquiv_class g hg z

theorem intrinsicCutCriticalEquiv_class (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) (z : E → ℤ) :
    intrinsicCutCriticalEquiv G g hg
      (intrinsicDiscriminantProjection G.intCutLattice z) =
        integerMatrixClass (G.reducedLaplacian {g} ℤ)
          (G.reducedIncidence {g} ℤ *ᵥ z) := by
  rw [← intrinsicEdgeCutDiscriminantEquiv_class G g hg z]
  simpa [intrinsicCutCriticalEquiv] using
    G.edgeCriticalEquiv_class g hg z

end CriticalDiscriminantIdentification

section CriticalDiscriminantCompatibility

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem intrinsicCycleCutCritical_compatibility (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g) :
    (intrinsicCycleCutDiscriminantEquiv G g hg).trans
      (intrinsicCutCriticalEquiv G g hg) = intrinsicCycleCriticalEquiv G g hg := by
  ext a
  obtain ⟨z, rfl⟩ := intrinsicDiscriminantProjection_surjective G.intCycleLattice
    (intrinsicCycleProjection_surjective_connected G g hg) a
  rw [LinearEquiv.trans_apply, intrinsicCycleCutDiscriminantEquiv_class,
    intrinsicCutCriticalEquiv_class, intrinsicCycleCriticalEquiv_class]

end CriticalDiscriminantCompatibility

section CriticalGroundCompatibility

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem intrinsicCycleCriticalEquiv_changeGround (G : Network V E)
    (a b : V) (hc : G.connectivityGraph.Connected) :
    (intrinsicCycleCriticalEquiv G a
      (fun v => (G.connectivityGraph_reachable v a).mp (hc.preconnected v a))).trans
      (G.criticalGroupChangeGround a b hc) =
    intrinsicCycleCriticalEquiv G b
      (fun v => (G.connectivityGraph_reachable v b).mp (hc.preconnected v b)) := by
  ext x
  obtain ⟨z, rfl⟩ := intrinsicDiscriminantProjection_surjective G.intCycleLattice
    (intrinsicCycleProjection_surjective_connected G a
      (fun v => (G.connectivityGraph_reachable v a).mp (hc.preconnected v a))) x
  rw [LinearEquiv.trans_apply, intrinsicCycleCriticalEquiv_class,
    intrinsicCycleCriticalEquiv_class, ← G.edgeCriticalEquiv_class a,
    ← G.edgeCriticalEquiv_class b]
  simp [Network.criticalGroupChangeGround]
  all_goals
    intro v
    exact (G.connectivityGraph_reachable v _).mp (hc.preconnected v _)

theorem intrinsicCutCriticalEquiv_changeGround (G : Network V E)
    (a b : V) (hc : G.connectivityGraph.Connected) :
    (intrinsicCutCriticalEquiv G a
      (fun v => (G.connectivityGraph_reachable v a).mp (hc.preconnected v a))).trans
      (G.criticalGroupChangeGround a b hc) =
    intrinsicCutCriticalEquiv G b
      (fun v => (G.connectivityGraph_reachable v b).mp (hc.preconnected v b)) := by
  ext x
  obtain ⟨z, rfl⟩ := intrinsicDiscriminantProjection_surjective G.intCutLattice
    (intrinsicCutProjection_surjective_connected G a
      (fun v => (G.connectivityGraph_reachable v a).mp (hc.preconnected v a))) x
  rw [LinearEquiv.trans_apply, intrinsicCutCriticalEquiv_class,
    intrinsicCutCriticalEquiv_class, ← G.edgeCriticalEquiv_class a,
    ← G.edgeCriticalEquiv_class b]
  simp [Network.criticalGroupChangeGround]
  all_goals
    intro v
    exact (G.connectivityGraph_reachable v _).mp (hc.preconnected v _)

end CriticalGroundCompatibility

section OrthogonalPairDecomposition

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem intrinsicGraphicProjection_inner_sum (G : Network V E)
    (x y : EuclideanSpace ℝ E) :
    inner ℝ ((euclideanSpan G.intCycleLattice).starProjection x)
      ((euclideanSpan G.intCycleLattice).starProjection y) +
    inner ℝ ((euclideanSpan G.intCutLattice).starProjection x)
      ((euclideanSpan G.intCutLattice).starProjection y) = inner ℝ x y := by
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right]
  rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _),
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
  rw [← inner_add_right, intrinsicCycleProjection_eq_complement G, sub_add_cancel]
end OrthogonalPairDecomposition

section RationalPairDecomposition

variable {V E ι κ : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq V] [DecidableEq E] in
theorem intrinsicGraphicRatPair_sum (G : Network V E)
    (p : Module.Basis ι ℤ G.intCycleLattice)
    (q : Module.Basis κ ℤ G.intCutLattice) (x y : E → ℤ) :
    intrinsicDualRatPair p (intrinsicIntegralProjection G.intCycleLattice x)
      (intrinsicIntegralProjection G.intCycleLattice y) +
    intrinsicDualRatPair q (intrinsicIntegralProjection G.intCutLattice x)
      (intrinsicIntegralProjection G.intCutLattice y) =
        ((∑ e : E, x e * y e : ℤ) : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_add, intrinsicDualRatPair_cast, intrinsicDualRatPair_cast,
    Rat.cast_intCast]
  rw [← integralEmbedding_inner]
  change inner ℝ ((euclideanSpan G.intCycleLattice).starProjection (integralEmbedding x))
      ((euclideanSpan G.intCycleLattice).starProjection (integralEmbedding y)) +
    inner ℝ ((euclideanSpan G.intCutLattice).starProjection (integralEmbedding x))
      ((euclideanSpan G.intCutLattice).starProjection (integralEmbedding y)) =
        inner ℝ (integralEmbedding x) (integralEmbedding y)
  exact intrinsicGraphicProjection_inner_sum G _ _

end RationalPairDecomposition

section OppositeDiscriminantPairings

variable {V E : Type*} [Fintype V] [Fintype E]

theorem intrinsicGraphicDiscriminantPair_sum_class (G : Network V E)
    (x y : E → ℤ) :
    intrinsicDiscriminantPair G.intCycleLattice
      (intrinsicDiscriminantProjection G.intCycleLattice x)
      (intrinsicDiscriminantProjection G.intCycleLattice y) +
    intrinsicDiscriminantPair G.intCutLattice
      (intrinsicDiscriminantProjection G.intCutLattice x)
      (intrinsicDiscriminantProjection G.intCutLattice y) = 0 := by
  classical
  let p := Module.Free.chooseBasis ℤ G.intCycleLattice
  let q := Module.Free.chooseBasis ℤ G.intCutLattice
  let : Fintype (Module.Free.ChooseBasisIndex ℤ G.intCycleLattice) := Fintype.ofFinite _
  let : Fintype (Module.Free.ChooseBasisIndex ℤ G.intCutLattice) := Fintype.ofFinite _
  simp only [intrinsicDiscriminantProjection, LinearMap.comp_apply]
  rw [intrinsicDiscriminantPair_mk p, intrinsicDiscriminantPair_mk q]
  unfold intrinsicDualModPair
  rw [← AddCircle.coe_add, intrinsicGraphicRatPair_sum G p q]
  exact rationalModInteger_intCast _

variable [DecidableEq V] [DecidableEq E]

theorem intrinsicCycleCutDiscriminantPair_opposite (G : Network V E) (g : V)
    (hg : ∀ v, G.Reaches v g)
    (a b : IntrinsicDiscriminant G.intCycleLattice) :
    intrinsicDiscriminantPair G.intCycleLattice a b +
    intrinsicDiscriminantPair G.intCutLattice (intrinsicCycleCutDiscriminantEquiv G g hg a)
      (intrinsicCycleCutDiscriminantEquiv G g hg b) = 0 := by
  have hs := intrinsicDiscriminantProjection_surjective G.intCycleLattice
    (intrinsicCycleProjection_surjective_connected G g hg)
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  rw [intrinsicCycleCutDiscriminantEquiv_class, intrinsicCycleCutDiscriminantEquiv_class]
  exact intrinsicGraphicDiscriminantPair_sum_class G x y

end OppositeDiscriminantPairings

section EqualLatticeTransport

variable {E : Type*} [Fintype E]
variable {L M : Submodule ℤ (E → ℤ)}

def intrinsicDualEquivOfEq (h : L = M) :
    intrinsicDualLattice L ≃ₗ[ℤ] intrinsicDualLattice M := by
  subst M
  exact LinearEquiv.refl ℤ _

def intrinsicDiscriminantEquivOfEq (h : L = M) :
    IntrinsicDiscriminant L ≃ₗ[ℤ] IntrinsicDiscriminant M := by
  subst M
  exact LinearEquiv.refl ℤ _

theorem intrinsicDualEquivOfEq_inner (h : L = M)
    (x y : intrinsicDualLattice L) :
    inner ℝ (intrinsicDualEquivOfEq h x).val (intrinsicDualEquivOfEq h y).val =
      inner ℝ x.val y.val := by
  subst M
  rfl

theorem intrinsicDualEquivOfEq_projection (h : L = M) (z : E → ℤ) :
    intrinsicDualEquivOfEq h (intrinsicIntegralProjection L z) =
      intrinsicIntegralProjection M z := by
  subst M
  rfl

theorem intrinsicDiscriminantEquivOfEq_mk (h : L = M)
    (x : intrinsicDualLattice L) :
    intrinsicDiscriminantEquivOfEq h ((intrinsicLatticeInDual L).mkQ x) =
      (intrinsicLatticeInDual M).mkQ (intrinsicDualEquivOfEq h x) := by
  subst M
  rfl

theorem intrinsicDiscriminantEquivOfEq_projection (h : L = M) (z : E → ℤ) :
    intrinsicDiscriminantEquivOfEq h (intrinsicDiscriminantProjection L z) =
      intrinsicDiscriminantProjection M z := by
  subst M
  rfl

theorem intrinsicDiscriminantEquivOfEq_pair (h : L = M)
    (a b : IntrinsicDiscriminant L) :
    intrinsicDiscriminantPair M (intrinsicDiscriminantEquivOfEq h a)
      (intrinsicDiscriminantEquivOfEq h b) = intrinsicDiscriminantPair L a b := by
  subst M
  rfl

end EqualLatticeTransport

section IncidenceDualDiscriminants

variable {V U E : Type*} [Fintype V] [Fintype U] [Fintype E]
variable {G : Network V E} {D : Network U E}

def incidenceDualCycleCutDualEquiv (h : G.IsIncidenceDual D) :
    intrinsicDualLattice G.intCycleLattice ≃ₗ[ℤ] intrinsicDualLattice D.intCutLattice :=
  intrinsicDualEquivOfEq h.intCutLattice_eq_intCycleLattice.symm

def incidenceDualCutCycleDualEquiv (h : G.IsIncidenceDual D) :
    intrinsicDualLattice G.intCutLattice ≃ₗ[ℤ] intrinsicDualLattice D.intCycleLattice :=
  intrinsicDualEquivOfEq h.intCycleLattice_eq_intCutLattice.symm

def incidenceDualCycleCutDiscriminantEquiv (h : G.IsIncidenceDual D) :
    IntrinsicDiscriminant G.intCycleLattice ≃ₗ[ℤ] IntrinsicDiscriminant D.intCutLattice :=
  intrinsicDiscriminantEquivOfEq h.intCutLattice_eq_intCycleLattice.symm

def incidenceDualCutCycleDiscriminantEquiv (h : G.IsIncidenceDual D) :
    IntrinsicDiscriminant G.intCutLattice ≃ₗ[ℤ] IntrinsicDiscriminant D.intCycleLattice :=
  intrinsicDiscriminantEquivOfEq h.intCycleLattice_eq_intCutLattice.symm

theorem incidenceDualCycleCutDualEquiv_inner (h : G.IsIncidenceDual D)
    (x y : intrinsicDualLattice G.intCycleLattice) :
    inner ℝ (incidenceDualCycleCutDualEquiv h x).val
      (incidenceDualCycleCutDualEquiv h y).val = inner ℝ x.val y.val :=
  intrinsicDualEquivOfEq_inner _ x y

theorem incidenceDualCutCycleDualEquiv_inner (h : G.IsIncidenceDual D)
    (x y : intrinsicDualLattice G.intCutLattice) :
    inner ℝ (incidenceDualCutCycleDualEquiv h x).val
      (incidenceDualCutCycleDualEquiv h y).val = inner ℝ x.val y.val :=
  intrinsicDualEquivOfEq_inner _ x y

theorem incidenceDualCycleCutDiscriminantEquiv_pair (h : G.IsIncidenceDual D)
    (a b : IntrinsicDiscriminant G.intCycleLattice) :
    intrinsicDiscriminantPair D.intCutLattice (incidenceDualCycleCutDiscriminantEquiv h a)
      (incidenceDualCycleCutDiscriminantEquiv h b)
      = intrinsicDiscriminantPair G.intCycleLattice a b :=
  intrinsicDiscriminantEquivOfEq_pair h.intCutLattice_eq_intCycleLattice.symm a b

theorem incidenceDualCutCycleDiscriminantEquiv_pair (h : G.IsIncidenceDual D)
    (a b : IntrinsicDiscriminant G.intCutLattice) :
    intrinsicDiscriminantPair D.intCycleLattice (incidenceDualCutCycleDiscriminantEquiv h a)
      (incidenceDualCutCycleDiscriminantEquiv h b)
      = intrinsicDiscriminantPair G.intCutLattice a b :=
  intrinsicDiscriminantEquivOfEq_pair h.intCycleLattice_eq_intCutLattice.symm a b

end IncidenceDualDiscriminants

section MarkedDiscriminantClasses

variable {V U E : Type*} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E]
variable {G : Network V E} {D : Network U E}

def intrinsicDiscriminantEdgeClass (L : Submodule ℤ (E → ℤ)) (e : E) :
    IntrinsicDiscriminant L :=
  intrinsicDiscriminantProjection L (Pi.single e 1)

theorem intrinsicCycleCutDiscriminantEquiv_edgeClass (G : Network V E)
    (g : V) (hg : ∀ v, G.Reaches v g) (e : E) :
    intrinsicCycleCutDiscriminantEquiv G g hg
      (intrinsicDiscriminantEdgeClass G.intCycleLattice e) =
        intrinsicDiscriminantEdgeClass G.intCutLattice e :=
  intrinsicCycleCutDiscriminantEquiv_class G g hg _

omit [DecidableEq V] [DecidableEq U] in
theorem incidenceDualCycleCutDiscriminantEquiv_edgeClass
    (h : G.IsIncidenceDual D) (e : E) :
    incidenceDualCycleCutDiscriminantEquiv h
      (intrinsicDiscriminantEdgeClass G.intCycleLattice e) =
        intrinsicDiscriminantEdgeClass D.intCutLattice e :=
  intrinsicDiscriminantEquivOfEq_projection _ _

omit [DecidableEq V] [DecidableEq U] in
theorem incidenceDualCutCycleDiscriminantEquiv_edgeClass
    (h : G.IsIncidenceDual D) (e : E) :
    incidenceDualCutCycleDiscriminantEquiv h
      (intrinsicDiscriminantEdgeClass G.intCutLattice e) =
        intrinsicDiscriminantEdgeClass D.intCycleLattice e :=
  intrinsicDiscriminantEquivOfEq_projection _ _

theorem intrinsicCycleCriticalEquiv_edgeClass (G : Network V E)
    (g : V) (hg : ∀ v, G.Reaches v g) (e : E) :
    intrinsicCycleCriticalEquiv G g hg
      (intrinsicDiscriminantEdgeClass G.intCycleLattice e) =
        G.polarClass (G.tail e) g - G.polarClass (G.head e) g := by
  unfold intrinsicDiscriminantEdgeClass
  rw [← intrinsicEdgeCycleDiscriminantEquiv_class G g hg]
  simpa [intrinsicCycleCriticalEquiv, Network.edgeClass] using
    G.edgeCriticalEquiv_edgeClass g hg e

theorem intrinsicCutCriticalEquiv_edgeClass (G : Network V E)
    (g : V) (hg : ∀ v, G.Reaches v g) (e : E) :
    intrinsicCutCriticalEquiv G g hg
      (intrinsicDiscriminantEdgeClass G.intCutLattice e) =
        G.polarClass (G.tail e) g - G.polarClass (G.head e) g := by
  unfold intrinsicDiscriminantEdgeClass
  rw [← intrinsicEdgeCutDiscriminantEquiv_class G g hg]
  simpa [intrinsicCutCriticalEquiv, Network.edgeClass] using
    G.edgeCriticalEquiv_edgeClass g hg e

end MarkedDiscriminantClasses

section IncidenceDualCriticalCompatibility

variable {V U E : Type*} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E]
variable {G : Network V E} {D : Network U E}

theorem incidenceDualCycleCutCritical_compatibility
    (h : G.IsIncidenceDual D) (a : V) (b : U) :
    (incidenceDualCycleCutDiscriminantEquiv h).trans
      (intrinsicCutCriticalEquiv D b
        (fun v => (D.connectivityGraph_reachable v b).mp (h.2.2.1.preconnected v b))) =
    (intrinsicCycleCriticalEquiv G a
      (fun v => (G.connectivityGraph_reachable v a).mp (h.2.1.preconnected v a))).trans
      (h.criticalGroupEquiv a b) := by
  let ha : ∀ v, G.Reaches v a := fun v =>
    (G.connectivityGraph_reachable v a).mp (h.2.1.preconnected v a)
  let hb : ∀ v, D.Reaches v b := fun v =>
    (D.connectivityGraph_reachable v b).mp (h.2.2.1.preconnected v b)
  ext x
  obtain ⟨z, rfl⟩ := intrinsicDiscriminantProjection_surjective G.intCycleLattice
    (intrinsicCycleProjection_surjective_connected G a ha) x
  simp only [LinearEquiv.trans_apply]
  change intrinsicCutCriticalEquiv D b hb
    (intrinsicDiscriminantEquivOfEq h.intCutLattice_eq_intCycleLattice.symm
      (intrinsicDiscriminantProjection G.intCycleLattice z)) = _
  rw [intrinsicDiscriminantEquivOfEq_projection,
    ← intrinsicEdgeCutDiscriminantEquiv_class D b hb,
    ← intrinsicEdgeCycleDiscriminantEquiv_class G a ha]
  simp [intrinsicCutCriticalEquiv, intrinsicCycleCriticalEquiv,
    Network.IsIncidenceDual.criticalGroupEquiv]

theorem incidenceDualCutCycleCritical_compatibility
    (h : G.IsIncidenceDual D) (a : V) (b : U) :
    (incidenceDualCutCycleDiscriminantEquiv h).trans
      (intrinsicCycleCriticalEquiv D b
        (fun v => (D.connectivityGraph_reachable v b).mp (h.2.2.1.preconnected v b))) =
    (intrinsicCutCriticalEquiv G a
      (fun v => (G.connectivityGraph_reachable v a).mp (h.2.1.preconnected v a))).trans
      (h.criticalGroupEquiv a b) := by
  let ha : ∀ v, G.Reaches v a := fun v =>
    (G.connectivityGraph_reachable v a).mp (h.2.1.preconnected v a)
  let hb : ∀ v, D.Reaches v b := fun v =>
    (D.connectivityGraph_reachable v b).mp (h.2.2.1.preconnected v b)
  ext x
  obtain ⟨z, rfl⟩ := intrinsicDiscriminantProjection_surjective G.intCutLattice
    (intrinsicCutProjection_surjective_connected G a ha) x
  simp only [LinearEquiv.trans_apply]
  change intrinsicCycleCriticalEquiv D b hb
    (intrinsicDiscriminantEquivOfEq h.intCycleLattice_eq_intCutLattice.symm
      (intrinsicDiscriminantProjection G.intCutLattice z)) = _
  rw [intrinsicDiscriminantEquivOfEq_projection,
    ← intrinsicEdgeCycleDiscriminantEquiv_class D b hb,
    ← intrinsicEdgeCutDiscriminantEquiv_class G a ha]
  simp [intrinsicCycleCriticalEquiv, intrinsicCutCriticalEquiv,
    Network.IsIncidenceDual.criticalGroupEquiv]

end IncidenceDualCriticalCompatibility

end Theorie.Reseaux
