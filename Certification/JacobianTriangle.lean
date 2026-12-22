import Reseaux.GroupesCritiques.JacobianPolar
import Reseaux.GroupesCritiques.JacobianDiscriminant
import Certification.IncidenceLatticeDiscriminant

/-! # IX.K.4 — Triangle Jacobian and monodromy certificate -/

noncomputable section

open Theorie
open Theorie.Reseaux.Elementary
open scoped BigOperators Matrix

namespace Theorie.Reseaux

open TriangleDiscriminant

/-- The intrinsic Jacobian class of the common marked integral edge. -/
def triangleJacobianGenerator : Jacobian metricTriangle :=
  jacobianClass metricTriangle (incidenceDivisor metricTriangle polarUnit)

theorem triangleJacobian_card : Nat.card (Jacobian metricTriangle) = 3 := by
  rw [jacobian_card metricTriangle 0 metricTriangle_reaches, metricTriangle_tree_count]

theorem triangleJacobianGenerator_cut :
    jacobianCutDiscriminantEquiv metricTriangle 0 metricTriangle_reaches
      triangleJacobianGenerator =
        intrinsicDiscriminantEdgeClass metricTriangle.intCutLattice none := by
  rw [triangleJacobianGenerator, jacobianCutDiscriminantEquiv_incidence]
  rfl

theorem triangleJacobianGenerator_cycle :
    jacobianCycleDiscriminantEquiv metricTriangle 0 metricTriangle_reaches
      triangleJacobianGenerator =
        intrinsicDiscriminantEdgeClass metricTriangle.intCycleLattice none := by
  rw [triangleJacobianGenerator, jacobianCycleDiscriminantEquiv_incidence]
  rfl

theorem triangleJacobianGenerator_order :
    addOrderOf triangleJacobianGenerator = 3 := by
  let e := jacobianCutDiscriminantEquiv metricTriangle 0 metricTriangle_reaches
  calc
    _ = addOrderOf (e triangleJacobianGenerator) :=
      (addOrderOf_injective e.toAddMonoidHom e.injective triangleJacobianGenerator).symm
    _ = 3 := by
      change addOrderOf (jacobianCutDiscriminantEquiv metricTriangle 0
        metricTriangle_reaches triangleJacobianGenerator) = 3
      rw [triangleJacobianGenerator_cut, triangle_cutClass_order]

theorem triangleJacobian_monodromy :
    monodromyPair metricTriangle 0 metricTriangle_reaches
      triangleJacobianGenerator triangleJacobianGenerator =
        ((2 / 3 : ℚ) : RationalModInteger) := by
  rw [monodromyPair_cut, triangleJacobianGenerator_cut, triangle_cutPair]

theorem triangleJacobian_monodromy_cycle :
    monodromyPair metricTriangle 0 metricTriangle_reaches
      triangleJacobianGenerator triangleJacobianGenerator =
        -((1 / 3 : ℚ) : RationalModInteger) := by
  rw [monodromyPair_cycle, triangleJacobianGenerator_cycle, triangle_cyclePair]

theorem triangleJacobian_discriminant_correspondence :
    intrinsicCycleCutDiscriminantEquiv metricTriangle 0 metricTriangle_reaches
      (jacobianCycleDiscriminantEquiv metricTriangle 0 metricTriangle_reaches
        triangleJacobianGenerator) =
      jacobianCutDiscriminantEquiv metricTriangle 0 metricTriangle_reaches
        triangleJacobianGenerator := by
  rw [triangleJacobianGenerator_cycle, triangleJacobianGenerator_cut,
    triangle_polarClasses_correspond]

theorem triangleJacobian_pair_sum :
    intrinsicDiscriminantPair metricTriangle.intCycleLattice
      (jacobianCycleDiscriminantEquiv metricTriangle 0 metricTriangle_reaches
        triangleJacobianGenerator)
      (jacobianCycleDiscriminantEquiv metricTriangle 0 metricTriangle_reaches
        triangleJacobianGenerator) +
    monodromyPair metricTriangle 0 metricTriangle_reaches
      triangleJacobianGenerator triangleJacobianGenerator = 0 := by
  rw [monodromyPair_cycle]
  exact add_neg_cancel _

theorem triangleJacobianGenerator_polar :
    triangleJacobianGenerator =
      intrinsicPolarClass metricTriangle (metricTriangle.tail none)
        (metricTriangle.head none) := by
  unfold triangleJacobianGenerator intrinsicPolarClass
  apply congrArg (jacobianClass metricTriangle)
  apply Subtype.ext
  change metricTriangle.incidence ℤ *ᵥ polarUnit = _
  rw [polarUnit, Matrix.mulVec_single_one]
  funext v
  change Matrix.col (metricTriangle.incidence ℤ) none v =
    (if v = metricTriangle.tail none then 1 else 0) -
      (if v = metricTriangle.head none then 1 else 0)
  by_cases ht : metricTriangle.tail none = v <;>
    by_cases hh : metricTriangle.head none = v <;>
    simp [Matrix.col, Network.incidence, ht, hh, eq_comm]

theorem triangleJacobian_polar_order :
    addOrderOf (intrinsicPolarClass metricTriangle (metricTriangle.tail none)
      (metricTriangle.head none)) = 3 := by
  rw [← triangleJacobianGenerator_polar, triangleJacobianGenerator_order]

theorem triangleJacobian_polar_monodromy :
    monodromyPair metricTriangle 0 metricTriangle_reaches
      (intrinsicPolarClass metricTriangle (metricTriangle.tail none) (metricTriangle.head none))
      (intrinsicPolarClass metricTriangle (metricTriangle.tail none) (metricTriangle.head none)) =
        ((2 / 3 : ℚ) : RationalModInteger) := by
  rw [← triangleJacobianGenerator_polar, triangleJacobian_monodromy]

theorem triangleJacobian_dual_polar_transport :
    PreservesMarkedClassUpToSign
      (jacobianIncidenceDualEquiv metricTriangle_isIncidenceDual
        (metricTriangle.head none) (metricTriangleDual.head none))
      triangleJacobianGenerator
      (intrinsicPolarClass metricTriangleDual (metricTriangleDual.tail none)
        (metricTriangleDual.head none)) := by
  rw [triangleJacobianGenerator_polar]
  exact jacobianIncidenceDualEquiv_polarClass metricTriangle_isIncidenceDual
    _ _ _ _ none (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)

end Theorie.Reseaux
