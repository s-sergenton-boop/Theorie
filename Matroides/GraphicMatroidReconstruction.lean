import Matroides.GraphicMatroidNonseparating

/-!
# Reconstruction of three-connected networks

Reconstruction of vertex equivalences and unoriented incidences from graphic matroid equivalences.
-/

namespace Theorie.Reseaux

open Theorie.Matroides
open scoped Matroid

section WhitneyStarCorrespondence

variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

theorem whitney_vertexStar_correspondence
    (G : Network V E) (H : Network W F)
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
    (f : E ≃ F) (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (v : V) :
    ∃! w : W, (whitneyVertexStar G v).map f.toEmbedding =
      whitneyVertexStar H w := by
  classical
  have hs : (whitneyVertexStar G v : Set E) ⊆ G.graphicMatroid.E := by
    rw [G.graphicMatroid_ground]
    exact Set.subset_univ _
  have hn := whitney_threeConnected_vertexStar_nonseparating G hlG hcG v
  have ht := (whitney_mapEquiv_nonseparatingCocircuit_iff
    G.graphicMatroid f (whitneyVertexStar G v : Set E) hs).mpr hn
  rw [hm] at ht
  have hmap : (↑((whitneyVertexStar G v).map f.toEmbedding) : Set F) =
      Set.image f (whitneyVertexStar G v : Set E) := by
    ext y
    change y ∈ (whitneyVertexStar G v).map f.toEmbedding ↔
      y ∈ Set.image f (whitneyVertexStar G v : Set E)
    exact Finset.mem_map
  rw [← hmap] at ht
  obtain ⟨w, hw⟩ : ∃ w : W,
      (whitneyVertexStar G v).map f.toEmbedding = whitneyVertexStar H w :=
    (whitney_threeConnected_nonseparatingCocircuit_iff H hlH hcH _).mp ht
  refine ⟨w, hw, ?_⟩
  intro z hz
  exact whitney_threeConnected_vertexStar_injective H hlH hcH
    (hz.symm.trans hw)

end WhitneyStarCorrespondence

#print axioms whitney_vertexStar_correspondence


section WhitneyVertexReconstruction

variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]
variable (G : Network V E) (H : Network W F)
variable (hlG : ∀ e : E, G.tail e ≠ G.head e)
variable (hlH : ∀ e : F, H.tail e ≠ H.head e)
variable (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
variable (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
variable (f : E ≃ F) (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)

noncomputable def whitneyVertexMap (v : V) : W :=
  Classical.choose (whitney_vertexStar_correspondence G H hlG hlH hcG hcH f hm v)

theorem whitneyVertexMap_star (v : V) :
    (whitneyVertexStar G v).map f.toEmbedding =
      whitneyVertexStar H (whitneyVertexMap G H hlG hlH hcG hcH f hm v) := by
  exact (Classical.choose_spec
    (whitney_vertexStar_correspondence G H hlG hlH hcG hcH f hm v)).1

theorem whitneyVertexMap_injective :
    Function.Injective (whitneyVertexMap G H hlG hlH hcG hcH f hm) := by
  classical
  intro v w heq
  apply whitney_threeConnected_vertexStar_injective G hlG hcG
  have hv := whitneyVertexMap_star G H hlG hlH hcG hcH f hm v
  have hw := whitneyVertexMap_star G H hlG hlH hcG hcH f hm w
  rw [heq] at hv
  have hmap := hv.trans hw.symm
  ext e
  have he : f e ∈ (whitneyVertexStar G v).map f.toEmbedding ↔
      f e ∈ (whitneyVertexStar G w).map f.toEmbedding := by rw [hmap]
  simpa using he

end WhitneyVertexReconstruction

#print axioms whitneyVertexMap
#print axioms whitneyVertexMap_star
#print axioms whitneyVertexMap_injective
section WhitneyVertexEquivalence

variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]
variable (G : Network V E) (H : Network W F)
variable (hlG : ∀ e : E, G.tail e ≠ G.head e)
variable (hlH : ∀ e : F, H.tail e ≠ H.head e)
variable (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
variable (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
variable (f : E ≃ F) (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)

theorem whitneyVertexMap_surjective :
    Function.Surjective (whitneyVertexMap G H hlG hlH hcG hcH f hm) := by
  classical
  intro w
  have hmInv := whitney_mapEquiv_symm_eq G.graphicMatroid H.graphicMatroid f hm
  let v := whitneyVertexMap H G hlH hlG hcH hcG f.symm hmInv w
  refine ⟨v, ?_⟩
  apply whitney_threeConnected_vertexStar_injective H hlH hcH
  rw [← whitneyVertexMap_star G H hlG hlH hcG hcH f hm v]
  have hv : (whitneyVertexStar H w).map f.symm.toEmbedding =
      whitneyVertexStar G v :=
    whitneyVertexMap_star H G hlH hlG hcH hcG f.symm hmInv w
  rw [← hv]
  ext e
  simp

noncomputable def whitneyVertexEquiv : V ≃ W :=
  Equiv.ofBijective (whitneyVertexMap G H hlG hlH hcG hcH f hm)
    ⟨whitneyVertexMap_injective G H hlG hlH hcG hcH f hm,
      whitneyVertexMap_surjective G H hlG hlH hcG hcH f hm⟩

theorem whitneyVertexEquiv_star (v : V) :
    (whitneyVertexStar G v).map f.toEmbedding =
      whitneyVertexStar H (whitneyVertexEquiv G H hlG hlH hcG hcH f hm v) := by
  exact whitneyVertexMap_star G H hlG hlH hcG hcH f hm v

end WhitneyVertexEquivalence

#print axioms whitneyVertexMap_surjective
#print axioms whitneyVertexEquiv
#print axioms whitneyVertexEquiv_star


section WhitneyIncidenceReconstruction

variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]
variable (G : Network V E) (H : Network W F)
variable (hlG : ∀ e : E, G.tail e ≠ G.head e)
variable (hlH : ∀ e : F, H.tail e ≠ H.head e)
variable (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
variable (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
variable (f : E ≃ F) (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)

theorem whitneyVertexEquiv_incidence (v : V) (e : E) :
    (G.tail e = v ∨ G.head e = v) ↔
      (H.tail (f e) = whitneyVertexEquiv G H hlG hlH hcG hcH f hm v ∨
       H.head (f e) = whitneyVertexEquiv G H hlG hlH hcG hcH f hm v) := by
  classical
  rw [← whitney_mem_vertexStar_iff G hlG v e,
    ← whitney_mem_vertexStar_iff H hlH _ (f e),
    ← whitneyVertexEquiv_star G H hlG hlH hcG hcH f hm v]
  simp

/-- D2: a graphic matroid isomorphism between loopless 3-connected networks
    reconstructs a vertex equivalence preserving every edge incidence. -/
theorem whitney_threeConnected_reconstruction
    (hlG : ∀ e : E, G.tail e ≠ G.head e)
    (hlH : ∀ e : F, H.tail e ≠ H.head e)
    (hcG : IsVertexConnected (G.simpleSupport hlG) 3)
    (hcH : IsVertexConnected (H.simpleSupport hlH) 3)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid) :
    ∃ g : V ≃ W, ∀ (v : V) (e : E),
      (G.tail e = v ∨ G.head e = v) ↔
        (H.tail (f e) = g v ∨ H.head (f e) = g v) := by
  exact ⟨whitneyVertexEquiv G H hlG hlH hcG hcH f hm,
    whitneyVertexEquiv_incidence G H hlG hlH hcG hcH f hm⟩

end WhitneyIncidenceReconstruction

#print axioms whitneyVertexEquiv_incidence
#print axioms whitney_threeConnected_reconstruction

end Theorie.Reseaux
