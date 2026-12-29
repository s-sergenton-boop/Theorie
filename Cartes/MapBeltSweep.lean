import Cartes.MapJordan

namespace Theorie.Reseaux

open PermutationOrbits

universe u

section LeftSweepInternalSuccessions

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)

include hB in
theorem beltLeftSweep_internal_getElem (i : Fin k) (n : ℕ)
    (hn : n + 1 < (beltLeftSector M B i).length) :
    beltLeftSweep M B (beltLeftSector M B i)[n] =
      (beltLeftSector M B i)[n + 1] := by
  exact formPerm_flatMap_internal_apply (List.finRange k).reverse
    (beltLeftSector M B) i (by simp) (beltLeftSweepList_nodup M B hB) n hn

include hB in
theorem beltLeftSweep_internal_rotation (i : Fin k) (n : ℕ)
    (hn : n + 1 < (beltLeftSector M B i).length) :
    beltLeftSweep M B (beltLeftSector M B i)[n] =
      M.rotation (beltLeftSector M B i)[n] := by
  rw [beltLeftSweep_internal_getElem M B hB i n hn]
  exact (tutteSector_getElem_succ M (B.alpha (beltNext i)) (B.beta i)
    (belt_sector_sameCycle M B i) n hn).symm

include hB in
theorem beltLeftSweep_agrees_rotation_of_ne_endpoint (i : Fin k) (d : Dart E)
    (hd : d ∈ beltLeftSupport M B i) (hne : d ≠ B.beta i) :
    beltLeftSweep M B d = M.rotation d := by
  change d ∈ beltLeftSector M B i at hd
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hd
  have hi : n + 1 < (beltLeftSector M B i).length := by
    by_contra hnot
    have hl : n + 1 = (beltLeftSector M B i).length := by omega
    have hend := properSector_last M (B.alpha (beltNext i)) (B.beta i)
      (belt_sector_sameCycle M B i) (belt_alpha_next_ne_beta M B i) n hl
    exact hne (he.symm.trans hend)
  rw [← he]
  exact beltLeftSweep_internal_rotation M B hB i n hi

end LeftSweepInternalSuccessions
section ReverseFinRangeJunctions

theorem reverseFinRange_adjacent_decomposition {k : ℕ}
    (j : Fin k) (hj : j.val + 1 < k) :
    ∃ p q : List (Fin k),
      (List.finRange k).reverse = p ++ [beltNext j, j] ++ q := by
  let n := k - 1 - (j.val + 1)
  have hn : n + 1 < (List.finRange k).reverse.length := by
    simp only [List.length_reverse, List.length_finRange]
    dsimp [n]
    omega
  have h₀ : n < (List.finRange k).reverse.length := by omega
  have ha : (List.finRange k).reverse[n] = beltNext j := by
    apply Fin.ext
    rw [reverseFinRange_getElem_val k n h₀]
    rw [beltNext_eq_mod]
    change k - 1 - n = (j.val + 1) % k
    rw [Nat.mod_eq_of_lt hj]
    dsimp [n]
    omega
  have hb : (List.finRange k).reverse[n + 1] = j := by
    apply Fin.ext
    rw [reverseFinRange_getElem_val k (n + 1) hn]
    dsimp [n]
    omega
  obtain ⟨p, q, hp⟩ := list_adjacent_decomposition (List.finRange k).reverse n hn
  rw [ha, hb] at hp
  exact ⟨p, q, hp⟩

end ReverseFinRangeJunctions
section LeftSweepAdjacentSectors

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable {k : ℕ} (B : Belt M k) (hB : IsAdmissibleBelt M B)

theorem beltLeftSector_length_pos (i : Fin k) :
    0 < (beltLeftSector M B i).length := by
  exact List.length_pos_iff_ne_nil.mpr (beltLeftSector_nonempty M B i)

include hB in
theorem beltLeftSweep_adjacentSector_endpoint (j : Fin k)
    (hj : j.val + 1 < k) :
    beltLeftSweep M B (B.beta (beltNext j)) =
      M.rotation (B.alpha (beltNext j)) := by
  obtain ⟨p, q, hp⟩ := reverseFinRange_adjacent_decomposition j hj
  have hlist : beltLeftSweepList M B =
      p.flatMap (beltLeftSector M B) ++
        (beltLeftSector M B (beltNext j) ++ beltLeftSector M B j) ++
        q.flatMap (beltLeftSector M B) := by
    unfold beltLeftSweepList
    rw [hp]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hnd := beltLeftSweepList_nodup M B hB
  rw [hlist] at hnd
  let n := (beltLeftSector M B (beltNext j)).length - 1
  have hn : n + 1 = (beltLeftSector M B (beltNext j)).length := by
    have hpos := beltLeftSector_length_pos M B (beltNext j)
    dsimp [n]
    omega
  have hr := beltLeftSector_length_pos M B j
  have hs := formPerm_adjacentBlocks_apply
    (p.flatMap (beltLeftSector M B))
    (beltLeftSector M B (beltNext j)) (beltLeftSector M B j)
    (q.flatMap (beltLeftSector M B)) hnd n hn hr
  have hend := properSector_last M (B.alpha (beltNext (beltNext j)))
    (B.beta (beltNext j)) (belt_sector_sameCycle M B (beltNext j))
    (belt_alpha_next_ne_beta M B (beltNext j)) n hn
  have hfirst := properSector_first M (B.alpha (beltNext j)) (B.beta j)
    (belt_sector_sameCycle M B j) (belt_alpha_next_ne_beta M B j) hr
  unfold beltLeftSweep
  rw [hlist]
  exact hend ▸ hfirst ▸ hs

end LeftSweepAdjacentSectors
section LeftSweepCircularEndpoint

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem beltLeftSweep_zero_endpoint_succ (m : ℕ)
    (B : Belt M (m + 2)) (hB : IsAdmissibleBelt M B) :
    beltLeftSweep M B (B.beta 0) = M.rotation (B.alpha 0) := by
  obtain ⟨p, hp⟩ := reverseFinRange_extreme_flatMap m (beltLeftSector M B)
  have hlist : beltLeftSweepList M B =
      beltLeftSector M B (Fin.last (m + 1)) ++ p ++ beltLeftSector M B 0 := hp
  have hnd := beltLeftSweepList_nodup M B hB
  rw [hlist] at hnd
  let n := (beltLeftSector M B 0).length - 1
  have hn : n + 1 = (beltLeftSector M B 0).length := by
    have hpos := beltLeftSector_length_pos M B 0
    dsimp [n]
    omega
  have hr := beltLeftSector_length_pos M B (Fin.last (m + 1))
  have hs := formPerm_circularBlocks_apply
    (beltLeftSector M B (Fin.last (m + 1))) p
    (beltLeftSector M B 0) hnd n hn hr
  have hend := properSector_last M (B.alpha (beltNext 0)) (B.beta 0)
    (belt_sector_sameCycle M B 0) (belt_alpha_next_ne_beta M B 0) n hn
  have hfirst := properSector_first M
    (B.alpha (beltNext (Fin.last (m + 1)))) (B.beta (Fin.last (m + 1)))
    (belt_sector_sameCycle M B (Fin.last (m + 1)))
    (belt_alpha_next_ne_beta M B (Fin.last (m + 1))) hr
  have ht : (beltLeftSector M B (Fin.last (m + 1)) ++ p ++
      beltLeftSector M B 0).formPerm (B.beta 0) =
      M.rotation (B.alpha (beltNext (Fin.last (m + 1)))) :=
    hend ▸ hfirst ▸ hs
  unfold beltLeftSweep
  rw [hlist]
  simpa only [beltNext_last_eq_zero] using ht

theorem beltLeftSweep_zero_endpoint_unit
    (B : Belt M 1) (hB : IsAdmissibleBelt M B) :
    beltLeftSweep M B (B.beta 0) = M.rotation (B.alpha 0) := by
  have hlist : beltLeftSweepList M B = beltLeftSector M B 0 := by
    unfold beltLeftSweepList
    simp [List.finRange_succ]
  have hnd := beltLeftSweepList_nodup M B hB
  rw [hlist] at hnd
  let n := (beltLeftSector M B 0).length - 1
  have hr := beltLeftSector_length_pos M B 0
  have hn : n + 1 = (beltLeftSector M B 0).length := by
    dsimp [n]
    omega
  have hs := formPerm_terminal_to_initial (beltLeftSector M B 0) hnd n hn
  have hend := properSector_last M (B.alpha (beltNext 0)) (B.beta 0)
    (belt_sector_sameCycle M B 0) (belt_alpha_next_ne_beta M B 0) n hn
  have hfirst := properSector_first M (B.alpha (beltNext 0)) (B.beta 0)
    (belt_sector_sameCycle M B 0) (belt_alpha_next_ne_beta M B 0) hr
  have he : beltNext (0 : Fin 1) = 0 := Subsingleton.elim _ _
  have ht : (beltLeftSector M B 0).formPerm (B.beta 0) =
      M.rotation (B.alpha (beltNext 0)) := hend ▸ hfirst ▸ hs
  unfold beltLeftSweep
  rw [hlist]
  simpa only [he] using ht

end LeftSweepCircularEndpoint
section LeftSweepGlobalAction

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)

theorem beltLeftSweep_zero_endpoint (m : ℕ)
    (B : Belt M (m + 1)) (hB : IsAdmissibleBelt M B) :
    beltLeftSweep M B (B.beta 0) = M.rotation (B.alpha 0) := by
  cases m with
  | zero => exact beltLeftSweep_zero_endpoint_unit M B hB
  | succ m => exact beltLeftSweep_zero_endpoint_succ M m B hB

theorem beltLeftSweep_endpoint {k : ℕ}
    (B : Belt M k) (hB : IsAdmissibleBelt M B) (i : Fin k) :
    beltLeftSweep M B (B.beta i) = M.rotation (B.alpha i) := by
  by_cases hi : i.val = 0
  · cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      have he : i = 0 := Fin.ext hi
      subst i
      exact beltLeftSweep_zero_endpoint M m B hB
  · let j : Fin k := ⟨i.val - 1, by have h := i.isLt; omega⟩
    have hj : j.val + 1 < k := by
      have h := i.isLt
      dsimp [j]
      omega
    have he : beltNext j = i := by
      apply Fin.ext
      rw [beltNext_eq_mod]
      change (j.val + 1) % k = i.val
      rw [Nat.mod_eq_of_lt hj]
      dsimp [j]
      omega
    have hs := beltLeftSweep_adjacentSector_endpoint M B hB j hj
    simpa only [he] using hs

theorem beltLeftSweep_agrees_rotation_off_endpoints {k : ℕ}
    (B : Belt M k) (hB : IsAdmissibleBelt M B) (d : Dart E)
    (hd : d ∈ beltLeftSweepSupport M B)
    (hne : ∀ i : Fin k, d ≠ B.beta i) :
    beltLeftSweep M B d = M.rotation d := by
  obtain ⟨i, hi⟩ := (mem_beltLeftSweepSupport M B d).mp hd
  exact beltLeftSweep_agrees_rotation_of_ne_endpoint M B hB i d hi (hne i)

theorem beltLeftSweep_action_on_support {k : ℕ}
    (B : Belt M k) (hB : IsAdmissibleBelt M B) (d : Dart E)
    (hd : d ∈ beltLeftSweepSupport M B) :
    (∃ i : Fin k, d = B.beta i ∧
      beltLeftSweep M B d = M.rotation (B.alpha i)) ∨
    ((∀ i : Fin k, d ≠ B.beta i) ∧
      beltLeftSweep M B d = M.rotation d) := by
  classical
  by_cases he : ∃ i : Fin k, d = B.beta i
  · obtain ⟨i, hi⟩ := he
    exact Or.inl ⟨i, hi, hi.symm ▸ beltLeftSweep_endpoint M B hB i⟩
  · have hn : ∀ i : Fin k, d ≠ B.beta i := by
      intro i hi
      exact he ⟨i, hi⟩
    exact Or.inr ⟨hn, beltLeftSweep_agrees_rotation_off_endpoints M B hB d hd hn⟩

end LeftSweepGlobalAction

end Theorie.Reseaux
