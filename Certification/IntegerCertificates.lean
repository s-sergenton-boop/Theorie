import Reseaux.ForestEnumeration
import Reseaux.PolarEdgeCompletion

/-! # Exact integer certificates for finite indexed networks
Computable integer operations are related to the existing classical definitions.
No executable approximation of a real number is used. -/
open scoped BigOperators Matrix
namespace Theorie.Reseaux
variable {V E U : Type*}

/-- Integer differences across the indexed edges. -/
def Network.intCurrent (G : Network V E) (p : V → ℤ) (e : E) : ℤ :=
  p (G.tail e) - p (G.head e)

theorem Network.intCurrent_cast (G : Network V E) (p : V → ℤ) (e : E) :
    G.current (fun v => (p v : ℝ)) e = (G.intCurrent p e : ℝ) := by
  simp [Network.current, Network.intCurrent]

/-- Computable incidence with the supplied decidable equality. -/
def Network.intIncidence [DecidableEq V] (G : Network V E) : Matrix V E ℤ :=
  Matrix.of (fun v e => (if G.tail e = v then 1 else 0) - (if G.head e = v then 1 else 0))

theorem Network.intIncidence_eq [DecidableEq V] (G : Network V E) :
    G.intIncidence = G.incidence ℤ := by
  ext v e
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [Network.intIncidence, Network.incidence, ht, hh]

/-- Computable integer Gram matrix. -/
def Network.intLaplacian [DecidableEq V] [Fintype E] (G : Network V E) : Matrix V V ℤ :=
  G.intIncidence * G.intIncidenceᵀ

theorem Network.intLaplacian_eq [DecidableEq V] [Fintype E] (G : Network V E) :
    G.intLaplacian = G.laplacian ℤ := by
  rw [Network.intLaplacian, G.intIncidence_eq, Network.laplacian]

/-- Signed sum at a vertex, computed over integers. -/
def Network.intDivergence [DecidableEq V] [Fintype E] (G : Network V E)
    (p : V → ℤ) (v : V) : ℤ := (G.intIncidence *ᵥ G.intCurrent p) v

theorem Network.intDivergence_cast [DecidableEq V] [Fintype E] (G : Network V E)
    (p : V → ℤ) (v : V) :
    G.divergence (fun a => (p a : ℝ)) v = (G.intDivergence p v : ℝ) := by
  rw [← G.incidence_current_divergence]
  change (∑ e : E, G.incidence ℝ v e * G.current (fun a => (p a : ℝ)) e) = _
  unfold Network.intDivergence
  rw [G.intIncidence_eq]
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, G.intCurrent_cast]
  apply Finset.sum_congr rfl
  intro e _
  have hh := G.incidence_map (Int.castRingHom ℝ) v e
  change (G.incidence ℤ v e : ℝ) = G.incidence ℝ v e at hh
  rw [hh]

/-- Exact integer energy. -/
def Network.intEnergy [Fintype E] (G : Network V E) (p : V → ℤ) : ℤ :=
  ∑ e : E, (G.intCurrent p e)^2

theorem Network.intEnergy_cast [Fintype E] (G : Network V E) (p : V → ℤ) :
    G.energy (fun v => (p v : ℝ)) = (G.intEnergy p : ℝ) := by
  simp only [Network.energy, Network.intEnergy, G.intCurrent_cast, Int.cast_sum, Int.cast_pow]

/-- Orthogonality can be checked with the computable signed matrices. -/
theorem Network.intIncidence_orthogonal_iff [DecidableEq V] [DecidableEq U] [Fintype E]
    (G : Network V E) (D : Network U E) :
    G.intIncidence * D.intIncidenceᵀ = 0 ↔ G.IncidenceOrthogonal D := by
  simp only [G.intIncidence_eq, D.intIncidence_eq, Network.IncidenceOrthogonal]

/-- A recursive exact determinant on Fin, using expansion along row zero. -/
def finIntDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1), (-1 : ℤ)^j.val * A 0 j *
      finIntDet n (A.submatrix Fin.succ j.succAbove)

theorem finIntDet_eq_det (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    finIntDet n A = A.det := by
  induction n with
  | zero => rw [finIntDet, Matrix.det_fin_zero]
  | succ n ih =>
    rw [finIntDet, Matrix.det_succ_row_zero]
    simp only [ih]

/-- Relabel the interior before computing its determinant. -/
theorem Network.reducedDet_intCertificate [DecidableEq V] [Fintype V] [Fintype E]
    (G : Network V E) (B : Finset V) {k : ℕ} (f : Fin k ≃ {v : V // v ∉ B}) :
    (G.reducedLaplacian B ℤ).det = finIntDet k
      (G.intLaplacian.submatrix (fun i => (f i).val) (fun i => (f i).val)) := by
  rw [finIntDet_eq_det, G.intLaplacian_eq]
  exact (Matrix.det_submatrix_equiv_self f (G.reducedLaplacian B ℤ)).symm

#print axioms Theorie.Reseaux.Network.intCurrent
#print axioms Theorie.Reseaux.Network.intCurrent_cast
#print axioms Theorie.Reseaux.Network.intIncidence
#print axioms Theorie.Reseaux.Network.intIncidence_eq
#print axioms Theorie.Reseaux.Network.intLaplacian
#print axioms Theorie.Reseaux.Network.intLaplacian_eq
#print axioms Theorie.Reseaux.Network.intDivergence
#print axioms Theorie.Reseaux.Network.intDivergence_cast
#print axioms Theorie.Reseaux.Network.intEnergy
#print axioms Theorie.Reseaux.Network.intEnergy_cast
#print axioms Theorie.Reseaux.Network.intIncidence_orthogonal_iff
#print axioms Theorie.Reseaux.finIntDet
#print axioms Theorie.Reseaux.finIntDet_eq_det
#print axioms Theorie.Reseaux.Network.reducedDet_intCertificate

end Theorie.Reseaux
