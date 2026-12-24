import Graphes.GraphicTutte
import Graphes.GraphicMinorRanks

/-! # Rank-subset deletion-contraction, including loops and coloops -/

open scoped BigOperators

namespace Theorie.Reseaux

variable {E V R : Type*} [DecidableEq E]

/-- Partition all subsets by presence of a fixed index. -/
theorem sum_powerset_insert_split [AddCommMonoid R] (S : Finset E)
    (e : E) (he : e ∉ S) (f : Finset E → R) :
    (∑ A ∈ (insert e S).powerset, f A) =
      (∑ A ∈ S.powerset, f A) + ∑ A ∈ S.powerset, f (insert e A) := by
  classical
  have h : (insert e S).powerset = S.powerset ∪ S.powerset.image (insert e) := by
    ext A
    simp only [Finset.mem_powerset,Finset.mem_union,Finset.mem_image]
    constructor
    · intro hA
      by_cases ha : e ∈ A
      · right
        refine ⟨A.erase e, ?_, Finset.insert_erase ha⟩
        intro a hmem
        obtain ⟨hne,ham⟩ := Finset.mem_erase.mp hmem
        exact (Finset.mem_insert.mp (hA ham)).resolve_left hne
      · left
        intro a ham
        exact (Finset.mem_insert.mp (hA ham)).resolve_left (fun h => ha (h ▸ ham))
    · rintro (ha | ⟨B,hB,rfl⟩)
      · exact ha.trans (Finset.subset_insert e S)
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hB ha)
  have hd : Disjoint S.powerset (S.powerset.image (insert e)) := by
    apply Finset.disjoint_left.mpr
    intro A ha hb
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hb
    exact he (Finset.mem_powerset.mp ha (Finset.mem_insert_self _ _))
  rw [h,Finset.sum_union hd]
  congr 1
  apply Finset.sum_image
  intro A hA B hB hab
  have ha : e ∉ A := fun hh => he (Finset.mem_powerset.mp hA hh)
  have hb : e ∉ B := fun hh => he (Finset.mem_powerset.mp hB hh)
  ext a
  by_cases hh : a = e
  · subst a
    simp [ha,hb]
  · have hh' := congrArg (fun C : Finset E => a ∈ C) hab
    simpa [hh] using Iff.of_eq hh'

variable [Fintype V] [DecidableEq V] [CommSemiring R]

/-- Uniform formula, with the two factors determined by ranks.
The second term contracts the endpoints but uses only indices in S. -/
theorem Network.rankGenerating_insert (G : Network V E) (S : Finset E)
    (e : E) (he : e ∉ S) (x y : R) :
    G.rankGenerating (insert e S) x y =
      x ^ (G.edgeRank (insert e S) - G.edgeRank S) * G.rankGenerating S x y +
        y ^ (1 - G.edgeRank {e}) * (G.contractNetwork e).rankGenerating S x y := by
  classical
  unfold Network.rankGenerating
  rw [sum_powerset_insert_split S e he,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro A hA
    have ha := G.edgeRank_mono (Finset.mem_powerset.mp hA)
    have hs := G.edgeRank_mono (Finset.subset_insert e S)
    have h : G.edgeRank (insert e S) - G.edgeRank A =
        (G.edgeRank (insert e S) - G.edgeRank S) + (G.edgeRank S - G.edgeRank A) := by omega
    rw [h,pow_add,mul_assoc]
  · apply Finset.sum_congr rfl
    intro A hA
    have ha := Finset.mem_powerset.mp hA
    have hne : e ∉ A := fun h => he (ha h)
    have hrS := G.contract_rank_add_singleton S e
    have hrA := G.contract_rank_add_singleton A e
    have hb := G.edgeRank_le_card {e}
    have hc := (G.contractNetwork e).edgeRank_le_card A
    have hd := (G.contractNetwork e).edgeRank_mono ha
    have h1 : G.edgeRank (insert e S) - G.edgeRank (insert e A) =
        (G.contractNetwork e).edgeRank S - (G.contractNetwork e).edgeRank A := by omega
    have h2 : (insert e A).card - G.edgeRank (insert e A) =
        (1 - G.edgeRank {e}) + (A.card - (G.contractNetwork e).edgeRank A) := by
      rw [Finset.card_insert_of_notMem hne]
      have hcard : ({e} : Finset E).card = 1 := by simp
      omega
    rw [h1,h2,pow_add]
    ac_rfl

theorem Network.contract_rank_eq_of_coloop (G : Network V E) (S : Finset E)
    (e : E) (hr : G.edgeRank (insert e S) = G.edgeRank S + 1)
    (h1 : G.edgeRank {e} = 1) {A : Finset E} (hA : A ⊆ S) :
    (G.contractNetwork e).edgeRank A = G.edgeRank A := by
  have h := G.contract_rank_add_singleton A e
  have hm := G.edgeRank_mono (Finset.subset_insert e A)
  have hu := G.edgeRank_insert_le A e
  by_cases he : G.edgeRank (insert e A) = G.edgeRank A
  · have hh := G.edgeRank_insert_eq_of_mono hA e he
    omega
  · omega

theorem Network.rankGenerating_insert_loop (G : Network V E) (S : Finset E)
    (e : E) (he : e ∉ S) (hl : G.tail e = G.head e) (x y : R) :
    G.rankGenerating (insert e S) x y = (1+y) * G.rankGenerating S x y := by
  have hr := (G.edgeRank_insert_eq_iff_reaches S e).mpr (by
    rw [hl]
    exact Relation.ReflTransGen.refl)
  have h0 : G.edgeRank {e} = 0 := by rw [G.edgeRank_singleton,ite_eq_left hl]
  have hc := (G.contractNetwork e).rankGenerating_congr G S
    (fun A _ => G.contract_rank_of_loop A e hl) x y
  rw [G.rankGenerating_insert S e he,hr,Nat.sub_self,h0,Nat.sub_zero,pow_zero,
    pow_one,one_mul,hc,add_mul,one_mul]

theorem Network.rankGenerating_insert_coloop (G : Network V E) (S : Finset E)
    (e : E) (he : e ∉ S) (hr : G.edgeRank (insert e S) = G.edgeRank S + 1)
    (h1 : G.edgeRank {e} = 1) (x y : R) :
    G.rankGenerating (insert e S) x y = (x+1) * G.rankGenerating S x y := by
  have hc := (G.contractNetwork e).rankGenerating_congr G S
    (fun A hA => G.contract_rank_eq_of_coloop S e hr h1 hA) x y
  have hd : G.edgeRank (insert e S) - G.edgeRank S = 1 := by omega
  rw [G.rankGenerating_insert S e he,hd,h1,Nat.sub_self,pow_one,pow_zero,
    one_mul,hc,add_mul,one_mul]

theorem Network.rankGenerating_insert_ordinary (G : Network V E) (S : Finset E)
    (e : E) (he : e ∉ S) (hr : G.edgeRank (insert e S) = G.edgeRank S)
    (h1 : G.edgeRank {e} = 1) (x y : R) :
    G.rankGenerating (insert e S) x y =
      G.rankGenerating S x y + (G.contractNetwork e).rankGenerating S x y := by
  simp only [G.rankGenerating_insert S e he,hr,h1,Nat.sub_self,pow_zero,one_mul]

#print axioms sum_powerset_insert_split
#print axioms Network.rankGenerating_insert
#print axioms Network.contract_rank_eq_of_coloop
#print axioms Network.rankGenerating_insert_loop
#print axioms Network.rankGenerating_insert_coloop
#print axioms Network.rankGenerating_insert_ordinary

end Theorie.Reseaux
