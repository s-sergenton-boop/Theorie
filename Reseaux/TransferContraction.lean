import Reseaux.ElectricalRankOne
import Graphes.GraphicContraction

/-! # Quantitative Rayleigh law for contraction of an indexed edge
The unit-resistance, pair-source version of de Jong--Shokrieh (2022),
Theorem 8.2 and equation (1-1). We use the potential formulation rather
than introducing the weighted cut-space projection. -/

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem Network.contractVertex_potential_pullback (G : Network V E) (e : E)
    (u : V → ℝ) (h : u (G.tail e) = u (G.head e)) (v : V) :
    u (G.contractVertex e v).val = u v := by
  rw [G.contractVertex_val]
  by_cases hv : v = G.head e
  · rw [ite_eq_left hv, hv, h]
  · rw [ite_eq_right hv]

omit [Fintype V] in
/-- Connectivity descends, even when the deleted contracted index was a bridge. -/
theorem Network.contractEdge_reaches (G : Network V E) (e : E) (g : V)
    (hr : ∀ v, G.Reaches v g) (v : G.ContractVertex e) :
    (G.contractEdge e).Reaches v (G.contractVertex e g) := by
  let S := (Finset.univ : Finset E).erase e
  have he : insert e S = Finset.univ := Finset.insert_erase (Finset.mem_univ e)
  have h : (G.restrictEdges (insert e S)).Reaches v.val g := by
    rw [he]
    apply G.reaches_transfer_of_edgePaths (G.restrictEdges Finset.univ) _ (hr v.val)
    intro k
    exact Relation.ReflTransGen.single (Or.inl ⟨⟨k, Finset.mem_univ k⟩, rfl, rfl⟩)
  have hp := G.reaches_contract_of_reaches S e h
  rw [G.contractVertex_coe] at hp
  exact hp

/-- Discrete integration by parts is preserved for pulled-back potentials.
The deleted column makes zero contribution because its endpoints coincide. -/
theorem Network.contractEdge_sum_mul_divergence (G : Network V E) (e : E)
    (u w : G.ContractVertex e → ℝ) :
    (∑ v, w v * (G.contractEdge e).divergence u v) =
      ∑ v, w (G.contractVertex e v) *
        G.divergence (fun x => u (G.contractVertex e x)) v := by
  rw [(G.contractEdge e).sum_mul_divergence, G.sum_mul_divergence]
  let f : E → ℝ := fun k =>
    G.current (fun x => w (G.contractVertex e x)) k *
    G.current (fun x => u (G.contractVertex e x)) k
  change (∑ k : ↥(Finset.univ.erase e : Finset E), f k.val) = ∑ k : E, f k
  rw [← Finset.sum_subtype (Finset.univ.erase e) (fun k => by simp) f]
  have h := Finset.sum_erase_add (Finset.univ : Finset E) f (Finset.mem_univ e)
  have hz : f e = 0 := by
    simp [f, Network.current, G.contractVertex_endpoints e]
  rw [hz, add_zero] at h
  exact h

omit [Fintype E] [DecidableEq E] in
theorem sum_mul_pairSource (w : V → ℝ) (a b : V) :
    (∑ v, w v * pairSource ℝ a b v) = w a - w b := by
  classical
  simp [pairSource, mul_sub, Finset.sum_sub_distrib, mul_ite]

omit [DecidableEq V] [DecidableEq E] in
theorem Network.divergence_real_smul (G : Network V E) (k : ℝ) (u : V → ℝ) (v : V) :
    G.divergence (fun x => k * u x) v = k * G.divergence u v := by
  have h : G.laplacian ℝ *ᵥ (k • u) = k • (G.laplacian ℝ *ᵥ u) :=
    Matrix.mulVec_smul _ _ _
  rw [G.laplacian_mulVec_divergence, G.laplacian_mulVec_divergence] at h
  exact congrFun h v

omit [DecidableEq E] in
theorem Network.groundedTransfer_diagonal_pos (G : Network V E) (g a b : V)
    (hne : a ≠ b) (hr : ∀ v, G.Reaches v g) :
    0 < G.groundedTransfer ℝ g a b a b := by
  rw [← G.sourceTransfer_pair g a b a b]
  apply G.sourceTransfer_pos g _ (sum_pairSource ℝ a b) _ hr
  intro h
  have he := congrFun h a
  simp [pairSource, hne] at he

/-- The nonzero denominator in the short-circuit identity is the
effective resistance of the two identified endpoints. Loops are handled
separately by the zero correction convention below. -/
theorem Network.groundedTransfer_contractEdge (G : Network V E) (e : E)
    (g a b c d : V) (hr : ∀ v, G.Reaches v g) :
    (G.contractEdge e).groundedTransfer ℝ (G.contractVertex e g)
      (G.contractVertex e a) (G.contractVertex e b)
      (G.contractVertex e c) (G.contractVertex e d) =
      G.groundedTransfer ℝ g a b c d -
        G.groundedTransfer ℝ g a b (G.tail e) (G.head e) *
          G.groundedTransfer ℝ g (G.tail e) (G.head e) c d /
            G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail e) (G.head e) := by
  let x := G.tail e
  let y := G.head e
  let p := G.groundedTransferPotential g a b
  let q := G.groundedTransferPotential g x y
  let k := G.groundedTransfer ℝ g a b x y / G.groundedTransfer ℝ g x y x y
  let u : V → ℝ := fun v => p v - k * q v
  have hk : k * G.groundedTransfer ℝ g x y x y = G.groundedTransfer ℝ g a b x y := by
    by_cases hxy : x = y
    · simp only [hxy, G.groundedTransfer_self_right, mul_zero]
    · have hp := G.groundedTransfer_diagonal_pos g x y hxy hr
      exact div_mul_cancel₀ _ (ne_of_gt hp)
  have hu : u x = u y := by
    have h₁ := G.groundedTransfer_eq_difference g a b x y
    have h₂ := G.groundedTransfer_eq_difference g x y x y
    change G.groundedTransfer ℝ g a b x y = p x - p y at h₁
    change G.groundedTransfer ℝ g x y x y = q x - q y at h₂
    rw [h₁, h₂] at hk
    change p x - k * q x = p y - k * q y
    nlinarith only [hk]
  let H := G.contractEdge e
  let w : G.ContractVertex e → ℝ := fun v => u v.val
  have hpull (v : V) : w (G.contractVertex e v) = u v :=
    G.contractVertex_potential_pullback e u hu v
  have hdiv (v : V) : G.divergence u v = pairSource ℝ a b v - k * pairSource ℝ x y v := by
    change G.divergence (fun z => G.groundedTransferPotential g a b z -
      k * G.groundedTransferPotential g x y z) v = _
    rw [G.divergence_sub, G.divergence_real_smul,
      G.groundedTransferPotential_divergence g a b hr,
      G.groundedTransferPotential_divergence g x y hr]
  have hw (v : G.ContractVertex e) :
      H.divergence w v = pairSource ℝ (G.contractVertex e a) (G.contractVertex e b) v := by
    classical
    let t : G.ContractVertex e → ℝ := fun z => if z = v then 1 else 0
    have h := G.contractEdge_sum_mul_divergence e w t
    change (∑ z, t z * H.divergence w z) =
      ∑ z : V, t (G.contractVertex e z) *
        G.divergence (fun j => w (G.contractVertex e j)) z at h
    have hf : (fun j => w (G.contractVertex e j)) = u := funext hpull
    rw [hf] at h
    have hsplit : (∑ z : V, t (G.contractVertex e z) * G.divergence u z) =
        t (G.contractVertex e a) - t (G.contractVertex e b) -
          k * (t (G.contractVertex e x) - t (G.contractVertex e y)) := by
      conv_lhs => simp only [hdiv, mul_sub, Finset.sum_sub_distrib]
      have hmul : (∑ z : V, t (G.contractVertex e z) * (k * pairSource ℝ x y z)) =
          k * ∑ z : V, t (G.contractVertex e z) * pairSource ℝ x y z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      rw [hmul, sum_mul_pairSource (fun z => t (G.contractVertex e z)) a b,
        sum_mul_pairSource (fun z => t (G.contractVertex e z)) x y]
    rw [hsplit] at h
    have he : G.contractVertex e x = G.contractVertex e y := G.contractVertex_endpoints e
    rw [he, sub_self, mul_zero, sub_zero] at h
    have hs : (∑ z, t z * H.divergence w z) = H.divergence w v := by
      simp [t, ite_mul]
    rw [hs] at h
    simpa [t, pairSource, eq_comm] using h
  have hc := H.potential_difference_eq_of_divergence_eq (G.contractVertex e g)
    (G.contractEdge_reaches e g hr)
    (H.groundedTransferPotential (G.contractVertex e g)
      (G.contractVertex e a) (G.contractVertex e b)) w
    (fun v => (H.groundedTransferPotential_divergence (G.contractVertex e g)
      (G.contractVertex e a) (G.contractVertex e b) (G.contractEdge_reaches e g hr) v).trans
      (hw v).symm) (G.contractVertex e c) (G.contractVertex e d)
  rw [hpull, hpull] at hc
  change H.groundedTransfer ℝ (G.contractVertex e g) (G.contractVertex e a)
    (G.contractVertex e b) (G.contractVertex e c) (G.contractVertex e d) = _ 
  rw [H.groundedTransfer_eq_difference, hc, G.groundedTransfer_eq_difference g a b c d,
    G.groundedTransfer_eq_difference g x y c d]
  change (p c - k * q c) - (p d - k * q d) =
    (p c - p d) - G.groundedTransfer ℝ g a b x y * (q c - q d) /
      G.groundedTransfer ℝ g x y x y
  dsimp [k]
  ring

/-- Rayleigh's law in diagonal form, valid also for coincident images. -/
theorem Network.groundedTransfer_contractEdge_diagonal (G : Network V E) (e : E)
    (g a b : V) (hr : ∀ v, G.Reaches v g) :
    (G.contractEdge e).groundedTransfer ℝ (G.contractVertex e g)
      (G.contractVertex e a) (G.contractVertex e b)
      (G.contractVertex e a) (G.contractVertex e b) =
      G.groundedTransfer ℝ g a b a b -
        (G.groundedTransfer ℝ g a b (G.tail e) (G.head e)) ^ 2 /
          G.groundedTransfer ℝ g (G.tail e) (G.head e) (G.tail e) (G.head e) := by
  rw [G.groundedTransfer_contractEdge e g a b a b hr,
    G.groundedTransfer_symm ℝ g (G.tail e) (G.head e) a b, pow_two]

theorem Network.groundedTransfer_contractEdge_diagonal_le (G : Network V E) (e : E)
    (g a b : V) (hr : ∀ v, G.Reaches v g) :
    (G.contractEdge e).groundedTransfer ℝ (G.contractVertex e g)
      (G.contractVertex e a) (G.contractVertex e b)
      (G.contractVertex e a) (G.contractVertex e b) ≤ G.groundedTransfer ℝ g a b a b := by
  rw [G.groundedTransfer_contractEdge_diagonal e g a b hr]
  apply sub_le_self
  apply div_nonneg (sq_nonneg _)
  rw [G.groundedTransfer_eq_energy _ _ _ hr]
  exact G.energy_nonneg _

#print axioms Network.contractVertex_potential_pullback
#print axioms Network.contractEdge_reaches
#print axioms Network.contractEdge_sum_mul_divergence
#print axioms sum_mul_pairSource
#print axioms Network.divergence_real_smul
#print axioms Network.groundedTransfer_diagonal_pos
#print axioms Network.groundedTransfer_contractEdge
#print axioms Network.groundedTransfer_contractEdge_diagonal
#print axioms Network.groundedTransfer_contractEdge_diagonal_le

end Theorie.Reseaux
