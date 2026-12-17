import Graphes.RotationMaps

/-! # Incidence orthogonality of a rotation map and its dual
The proof is a telescoping finite sum on darts. It holds for arbitrary
rotation maps, not only maps of Euler characteristic two. -/
open scoped BigOperators Matrix
namespace Theorie.Reseaux.RotationMap
variable {E : Type*} (M : RotationMap E)

section Sum
variable [Fintype E] {R : Type*} [CommRing R]

/-- Cancellation over darts for functions constant on vertex and face cycles. -/
theorem dart_telescoping (p q : Dart E → R)
    (hp : ∀ d, p (M.rotation d) = p d)
    (hq : ∀ d, q (M.facePerm d) = q d) :
    ∑ d, p d * (q d - q (Dart.reverse d)) = 0 := by
  have hq' (d : Dart E) : q (M.rotation d) = q (Dart.reverse d) := by
    rw [← M.facePerm_reverse d, hq]
  have he : (∑ d, p d * q (Dart.reverse d)) = ∑ d, p d * q d := by
    calc
      _ = ∑ d, p (M.rotation d) * q (M.rotation d) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [hp, hq']
      _ = _ := Equiv.sum_comp M.rotation (fun d => p d * q d)
  simp only [mul_sub,Finset.sum_sub_distrib,he,sub_self]

/-- Each pair of reversed darts contributes a product of differences. -/
theorem sum_dart_differences (p q : Dart E → R) :
    (∑ d, p d * (q d - q (Dart.reverse d))) =
      ∑ e, (p (e,false)-p (e,true)) * (q (e,false)-q (e,true)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  simp only [Dart.reverse_true,Dart.reverse_false]
  ring

theorem edge_difference_orthogonal (p q : Dart E → R)
    (hp : ∀ d, p (M.rotation d) = p d)
    (hq : ∀ d, q (M.facePerm d) = q d) :
    ∑ e, (p (e,false)-p (e,true)) * (q (e,false)-q (e,true)) = 0 := by
  rw [← sum_dart_differences]
  exact M.dart_telescoping p q hp hq

end Sum

/-- A pair of label systems constant on the respective cycles suffices for
orthogonality; exact cycle fibres are not required for this implication. -/
theorem incidence_mul_transpose_eq_zero [Fintype E] {V U : Type*}
    (G : Network V E) (D : Network U E)
    (hG : ∀ d, G.dartOrigin (M.rotation d) = G.dartOrigin d)
    (hD : ∀ d, D.dartOrigin (M.facePerm d) = D.dartOrigin d)
    (R : Type*) [CommRing R] : G.incidence R * (D.incidence R)ᵀ = 0 := by
  classical
  ext v u
  let p : Dart E → R := fun d => if G.dartOrigin d = v then 1 else 0
  let q : Dart E → R := fun d => if D.dartOrigin d = u then 1 else 0
  have hp (d : Dart E) : p (M.rotation d) = p d := by simp only [p,hG]
  have hq (d : Dart E) : q (M.facePerm d) = q d := by simp only [q,hD]
  have hs := M.edge_difference_orthogonal p q hp hq
  change (∑ e, (p (e,false)-p (e,true)) * (q (e,false)-q (e,true))) = 0
  exact hs

theorem realizes_incidenceOrthogonal [Fintype E] {V U : Type*}
    {G : Network V E} {D : Network U E} (hG : M.Realizes G) (hD : M.dual.Realizes D) :
    G.IncidenceOrthogonal D :=
  M.incidence_mul_transpose_eq_zero G D (M.realizes_origin_rotation hG)
    (M.dual.realizes_origin_rotation hD) ℤ

theorem incidenceOrthogonal [Fintype E] : M.toNetwork.IncidenceOrthogonal M.dualNetwork :=
  M.realizes_incidenceOrthogonal M.realizes_toNetwork M.realizes_dualNetwork

/-- Euler characteristic is an integer; using Nat subtraction would truncate
negative values. The name does not assert the topological Euler theorem. -/
noncomputable def eulerCharacteristic : ℤ := (Nat.card M.Vertex : ℤ) - Nat.card E + Nat.card M.Face

theorem euler_dual : M.dual.eulerCharacteristic = M.eulerCharacteristic := by
  unfold eulerCharacteristic
  change (Nat.card (PermutationOrbits.Classes M.facePerm) : ℤ) - Nat.card E +
    Nat.card (PermutationOrbits.Classes M.dual.facePerm) = _
  rw [M.dual_facePerm]
  change (Nat.card M.Face : ℤ) - Nat.card E + Nat.card M.Vertex =
    (Nat.card M.Vertex : ℤ) - Nat.card E + Nat.card M.Face
  ring

theorem euler_eq_two_iff [Fintype E] [Fintype M.Vertex] [Fintype M.Face] :
    M.eulerCharacteristic = 2 ↔ Fintype.card M.Vertex + Fintype.card M.Face = Fintype.card E + 2 := by
  unfold eulerCharacteristic
  simp only [Nat.card_eq_fintype_card]
  omega

theorem euler_of_realizes {V U : Type*} {G : Network V E} {D : Network U E}
    (hG : M.Realizes G) (hD : M.dual.Realizes D) :
    M.eulerCharacteristic = (Nat.card V : ℤ) - Nat.card E + Nat.card U := by
  unfold eulerCharacteristic
  rw [M.realizes_card hG]
  have h : Nat.card M.Face = Nat.card U := M.dual.realizes_card hD
  rw [h]

/-- Precisely the algebraic condition, given connectivity of the two labelled
networks. No assertion about geometric planarity is made. -/
theorem realizes_isIncidenceDual_iff [Fintype E] {V U : Type*} [Fintype V] [Fintype U]
    {G : Network V E} {D : Network U E} (hG : M.Realizes G) (hD : M.dual.Realizes D)
    (hcG : G.connectivityGraph.Connected) (hcD : D.connectivityGraph.Connected) :
    G.IsIncidenceDual D ↔ M.eulerCharacteristic = 2 := by
  rw [M.euler_of_realizes hG hD]
  simp only [Nat.card_eq_fintype_card,Network.IsIncidenceDual]
  constructor
  · intro h
    have he := h.2.2.2
    omega
  · intro h
    exact ⟨M.realizes_incidenceOrthogonal hG hD,hcG,hcD,by omega⟩

theorem isIncidenceDual_iff_euler [Fintype E] [Fintype M.Vertex] [Fintype M.Face]
    (hcG : M.toNetwork.connectivityGraph.Connected) (hcD : M.dualNetwork.connectivityGraph.Connected) :
    M.toNetwork.IsIncidenceDual M.dualNetwork ↔ M.eulerCharacteristic = 2 :=
  M.realizes_isIncidenceDual_iff M.realizes_toNetwork M.realizes_dualNetwork hcG hcD

end Theorie.Reseaux.RotationMap

#print axioms Theorie.Reseaux.RotationMap.dart_telescoping
#print axioms Theorie.Reseaux.RotationMap.sum_dart_differences
#print axioms Theorie.Reseaux.RotationMap.edge_difference_orthogonal
#print axioms Theorie.Reseaux.RotationMap.incidence_mul_transpose_eq_zero
#print axioms Theorie.Reseaux.RotationMap.realizes_incidenceOrthogonal
#print axioms Theorie.Reseaux.RotationMap.incidenceOrthogonal
#print axioms Theorie.Reseaux.RotationMap.eulerCharacteristic
#print axioms Theorie.Reseaux.RotationMap.euler_dual
#print axioms Theorie.Reseaux.RotationMap.euler_eq_two_iff
#print axioms Theorie.Reseaux.RotationMap.euler_of_realizes
#print axioms Theorie.Reseaux.RotationMap.realizes_isIncidenceDual_iff
#print axioms Theorie.Reseaux.RotationMap.isIncidenceDual_iff_euler
