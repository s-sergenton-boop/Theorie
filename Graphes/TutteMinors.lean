import Graphes.TutteDeletionContraction

/-! # Tutte on actual minors and the ordinary, loop and coloop laws -/

open scoped BigOperators

namespace Theorie.Reseaux

variable {V E R : Type*} [DecidableEq E]

/-- Subsets of the subtype of indices of S correspond to subsets of S. -/
theorem sum_powerset_subtype [AddCommMonoid R] (S : Finset E)
    (f : Finset E → R) :
    (∑ A ∈ (Finset.univ : Finset ↥S).powerset, f (A.image Subtype.val)) =
      ∑ B ∈ S.powerset, f B := by
  classical
  refine Finset.sum_bij (fun A _ => A.image Subtype.val) ?_ ?_ ?_ ?_
  · intro A _
    apply Finset.mem_powerset.mpr
    intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    exact a.property
  · intro A _ B _ h
    ext a
    constructor
    · intro ha
      have hm := Finset.mem_image_of_mem Subtype.val ha
      rw [h] at hm
      obtain ⟨b,hb,hab⟩ := Finset.mem_image.mp hm
      have he : b = a := Subtype.ext hab
      rwa [he] at hb
    · intro hb
      have hm := Finset.mem_image_of_mem Subtype.val hb
      rw [← h] at hm
      obtain ⟨b,ha,hab⟩ := Finset.mem_image.mp hm
      have he : b = a := Subtype.ext hab
      rwa [he] at ha
  · intro B hB
    let A : Finset ↥S := Finset.univ.filter (fun a => a.val ∈ B)
    refine ⟨A,Finset.mem_powerset.mpr (Finset.subset_univ _),?_⟩
    ext b
    constructor
    · intro hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp ha).2
    · intro hb
      exact Finset.mem_image.mpr
        ⟨⟨b,Finset.mem_powerset.mp hB hb⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩
  · intro A _
    rfl

theorem Network.rankGenerating_restrictEdges_univ [CommSemiring R] (G : Network V E)
    (S : Finset E) (x y : R) :
    (G.restrictEdges S).rankGenerating Finset.univ x y = G.rankGenerating S x y := by
  classical
  unfold Network.rankGenerating
  rw [G.edgeRank_restrictEdges_univ]
  calc
    _ = ∑ A ∈ (Finset.univ : Finset ↥S).powerset,
        x ^ (G.edgeRank S - G.edgeRank (A.image Subtype.val)) *
          y ^ ((A.image Subtype.val).card - G.edgeRank (A.image Subtype.val)) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [G.edgeRank_restrictEdges,Finset.card_image_of_injective _ Subtype.val_injective]
    _ = _ := sum_powerset_subtype S (fun B : Finset E =>
      x ^ (G.edgeRank S - G.edgeRank B) * y ^ (B.card - G.edgeRank B))

theorem Network.tutteValue_restrictEdges_univ [CommRing R] (G : Network V E)
    (S : Finset E) (x y : R) :
    (G.restrictEdges S).tutteValue Finset.univ x y = G.tutteValue S x y := by
  unfold Network.tutteValue
  exact G.rankGenerating_restrictEdges_univ S _ _

variable [Fintype E]

theorem Network.tutteValue_deleteEdge [CommRing R] (G : Network V E) (e : E)
    (x y : R) : (G.deleteEdge e).tutteValue Finset.univ x y =
      G.tutteValue (Finset.univ.erase e) x y :=
  G.tutteValue_restrictEdges_univ _ x y

variable [DecidableEq V]

theorem Network.tutteValue_contractEdge [CommRing R] (G : Network V E) (e : E)
    (x y : R) : (G.contractEdge e).tutteValue Finset.univ x y =
      (G.contractNetwork e).tutteValue (Finset.univ.erase e) x y :=
  (G.contractNetwork e).tutteValue_restrictEdges_univ _ x y

variable [Fintype V]

theorem Network.tutteValue_loop [CommRing R] (G : Network V E) (e : E)
    (hl : G.tail e = G.head e) (x y : R) :
    G.tutteValue Finset.univ x y = y * (G.deleteEdge e).tutteValue Finset.univ x y := by
  rw [G.tutteValue_deleteEdge]
  unfold Network.tutteValue
  have h := G.rankGenerating_insert_loop (Finset.univ.erase e) e
    (by simp) hl (x-1) (y-1)
  rw [Finset.insert_erase (Finset.mem_univ e)] at h
  have hh : 1 + (y-1) = y := by ring
  rwa [hh] at h

theorem Network.tutteValue_bridge [CommRing R] (G : Network V E) (e : E)
    (hb : ¬ (G.deleteEdge e).Reaches (G.tail e) (G.head e)) (x y : R) :
    G.tutteValue Finset.univ x y = x * (G.contractEdge e).tutteValue Finset.univ x y := by
  have hl : G.tail e ≠ G.head e := by
    intro hh
    apply hb
    rw [hh]
    exact Relation.ReflTransGen.refl
  have h1 : G.edgeRank {e} = 1 := by rw [G.edgeRank_singleton,ite_eq_right hl]
  have hr := G.edgeRank_erase_add_one_of_bridge (Finset.mem_univ e) hb
  have hr' : G.edgeRank (insert e (Finset.univ.erase e)) =
      G.edgeRank (Finset.univ.erase e) + 1 := by
    rw [Finset.insert_erase (Finset.mem_univ e)]
    exact hr
  rw [G.tutteValue_contractEdge]
  unfold Network.tutteValue
  have h := G.rankGenerating_insert_coloop (Finset.univ.erase e) e (by simp)
    hr' h1 (x-1) (y-1)
  rw [Finset.insert_erase (Finset.mem_univ e)] at h
  have hc := (G.contractNetwork e).rankGenerating_congr G (Finset.univ.erase e)
    (fun A hA => G.contract_rank_eq_of_coloop _ e hr' h1 hA) (x-1) (y-1)
  rw [hc]
  have hh : x-1+1 = x := by ring
  rwa [hh] at h

theorem Network.tutteValue_ordinary [CommRing R] (G : Network V E) (e : E)
    (hl : G.tail e ≠ G.head e)
    (hb : (G.deleteEdge e).Reaches (G.tail e) (G.head e)) (x y : R) :
    G.tutteValue Finset.univ x y = (G.deleteEdge e).tutteValue Finset.univ x y +
      (G.contractEdge e).tutteValue Finset.univ x y := by
  have hr := (G.edgeRank_insert_eq_iff_reaches (Finset.univ.erase e) e).mpr hb
  have h1 : G.edgeRank {e} = 1 := by rw [G.edgeRank_singleton,ite_eq_right hl]
  rw [G.tutteValue_deleteEdge,G.tutteValue_contractEdge]
  unfold Network.tutteValue
  have h := G.rankGenerating_insert_ordinary (Finset.univ.erase e) e (by simp)
    hr h1 (x-1) (y-1)
  rwa [Finset.insert_erase (Finset.mem_univ e)] at h

theorem Network.tuttePolynomial_loop (G : Network V E) (e : E)
    (hl : G.tail e = G.head e) :
    G.tuttePolynomial Finset.univ =
      MvPolynomial.X 1 * (G.deleteEdge e).tuttePolynomial Finset.univ :=
  G.tutteValue_loop e hl _ _

theorem Network.tuttePolynomial_bridge (G : Network V E) (e : E)
    (hb : ¬ (G.deleteEdge e).Reaches (G.tail e) (G.head e)) :
    G.tuttePolynomial Finset.univ =
      MvPolynomial.X 0 * (G.contractEdge e).tuttePolynomial Finset.univ :=
  G.tutteValue_bridge e hb _ _

theorem Network.tuttePolynomial_ordinary (G : Network V E) (e : E)
    (hl : G.tail e ≠ G.head e)
    (hb : (G.deleteEdge e).Reaches (G.tail e) (G.head e)) :
    G.tuttePolynomial Finset.univ = (G.deleteEdge e).tuttePolynomial Finset.univ +
      (G.contractEdge e).tuttePolynomial Finset.univ :=
  G.tutteValue_ordinary e hl hb _ _

#print axioms sum_powerset_subtype
#print axioms Network.rankGenerating_restrictEdges_univ
#print axioms Network.tutteValue_restrictEdges_univ
#print axioms Network.tutteValue_deleteEdge
#print axioms Network.tutteValue_contractEdge
#print axioms Network.tutteValue_loop
#print axioms Network.tutteValue_bridge
#print axioms Network.tutteValue_ordinary
#print axioms Network.tuttePolynomial_loop
#print axioms Network.tuttePolynomial_bridge
#print axioms Network.tuttePolynomial_ordinary

end Theorie.Reseaux
