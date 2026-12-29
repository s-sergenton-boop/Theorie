import Cartes.MapFaceSubdivision
import Graphes.GraphicTreeCotree
import Graphes.MapDuality

namespace Theorie.Reseaux
universe u
section MapTreeCotree

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable [Fintype M.Vertex] [DecidableEq M.Vertex]
variable [Fintype M.Face] [DecidableEq M.Face]

theorem map_exists_cotree (hM : M.DartConnected)
    (a : M.Vertex) (b : M.Face) (T : Finset E)
    (hT : T ∈ M.toNetwork.spanningTrees a) :
    ∃ C : Finset E, C ∈ M.dualNetwork.spanningTrees b ∧ Disjoint T C := by
  have hd := (M.dual_connected_iff).mpr hM
  have hr := (M.dual.connected_iff_network_reaches M.realizes_dualNetwork).mp hd
  exact Network.IncidenceOrthogonal.exists_cotree M.toNetwork M.dualNetwork M.incidenceOrthogonal
    a b (fun v => hr.2 v b) T hT

theorem map_exists_treeCotree (hM : M.DartConnected) (a : M.Vertex) (b : M.Face) :
    ∃ T C : Finset E, T ∈ M.toNetwork.spanningTrees a ∧
      C ∈ M.dualNetwork.spanningTrees b ∧ Disjoint T C := by
  have hr := (M.connected_iff_network_reaches M.realizes_toNetwork).mp hM
  obtain ⟨T, hT⟩ := Network.exists_spanningTree_of_reaches M.toNetwork a (fun v => hr.2 v a)
  obtain ⟨C, hC, hd⟩ := map_exists_cotree M hM a b T hT
  exact ⟨T, C, hT, hC, hd⟩

structure TreeCotreeDecomposition (a : M.Vertex) (b : M.Face) where
  tree : Finset E
  cotree : Finset E
  residual : Finset E
  tree_spanning : tree ∈ M.toNetwork.spanningTrees a
  cotree_spanning : cotree ∈ M.dualNetwork.spanningTrees b
  tree_cotree_disjoint : Disjoint tree cotree
  tree_residual_disjoint : Disjoint tree residual
  cotree_residual_disjoint : Disjoint cotree residual
  covers : tree ∪ cotree ∪ residual = Finset.univ

def treeCotreeOfPair (a : M.Vertex) (b : M.Face) (T C : Finset E)
    (hT : T ∈ M.toNetwork.spanningTrees a)
    (hC : C ∈ M.dualNetwork.spanningTrees b) (hd : Disjoint T C) :
    TreeCotreeDecomposition M a b where
  tree := T
  cotree := C
  residual := (T ∪ C)ᶜ
  tree_spanning := hT
  cotree_spanning := hC
  tree_cotree_disjoint := hd
  tree_residual_disjoint := by
    rw [Finset.disjoint_left]
    intro e he hr
    exact (Finset.mem_compl.mp hr) (Finset.mem_union.mpr (Or.inl he))
  cotree_residual_disjoint := by
    rw [Finset.disjoint_left]
    intro e he hr
    exact (Finset.mem_compl.mp hr) (Finset.mem_union.mpr (Or.inr he))
  covers := by
    ext e
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto

theorem exists_treeCotreeDecomposition (hM : M.DartConnected) (a : M.Vertex) (b : M.Face) :
    Nonempty (TreeCotreeDecomposition M a b) := by
  obtain ⟨T, C, hT, hC, hd⟩ := map_exists_treeCotree M hM a b
  exact ⟨treeCotreeOfPair M a b T C hT hC hd⟩

end MapTreeCotree

end Theorie.Reseaux

namespace Theorie.Reseaux

universe u

section TreeCotreeCardinality

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable [Fintype M.Vertex] [DecidableEq M.Vertex]
variable [Fintype M.Face] [DecidableEq M.Face]
variable {a : M.Vertex} {b : M.Face}

omit [Fintype M.Face] [DecidableEq M.Face] in theorem treeCotree_card_tree (D : TreeCotreeDecomposition M a b) :
    D.tree.card + 1 = Nat.card M.Vertex := by
  have h := ((M.toNetwork.mem_spanningTrees_iff_reaches_card a D.tree).mp D.tree_spanning).2
  have hp : 0 < Fintype.card M.Vertex := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [Nat.card_eq_fintype_card]
  omega

omit [Fintype M.Vertex] [DecidableEq M.Vertex] in theorem treeCotree_card_cotree (D : TreeCotreeDecomposition M a b) :
    D.cotree.card + 1 = Nat.card M.Face := by
  have h := ((M.dualNetwork.mem_spanningTrees_iff_reaches_card b D.cotree).mp D.cotree_spanning).2
  have hp : 0 < Fintype.card M.Face := Fintype.card_pos_iff.mpr ⟨b⟩
  rw [Nat.card_eq_fintype_card]
  omega

omit [Fintype M.Vertex] [DecidableEq M.Vertex] [Fintype M.Face] [DecidableEq M.Face] in theorem treeCotree_card_partition (D : TreeCotreeDecomposition M a b) :
    D.tree.card + D.cotree.card + D.residual.card = Nat.card E := by
  classical
  have hd : Disjoint (D.tree ∪ D.cotree) D.residual := by
    rw [Finset.disjoint_left]
    intro e he hr
    rcases Finset.mem_union.mp he with ht | hc
    · exact Finset.disjoint_left.mp D.tree_residual_disjoint ht hr
    · exact Finset.disjoint_left.mp D.cotree_residual_disjoint hc hr
  have h₁ := Finset.card_union_of_disjoint D.tree_cotree_disjoint
  have h₂ := Finset.card_union_of_disjoint hd
  rw [D.covers, Finset.card_univ, h₁] at h₂
  rw [Nat.card_eq_fintype_card]
  exact h₂.symm

theorem treeCotree_residual_euler (D : TreeCotreeDecomposition M a b) :
    (D.residual.card : ℤ) = 2 - M.eulerCharacteristic := by
  have ht := treeCotree_card_tree M D
  have hc := treeCotree_card_cotree M D
  have hp := treeCotree_card_partition M D
  unfold RotationMap.eulerCharacteristic
  omega

theorem treeCotree_residual_genus (hM : M.DartConnected)
    (D : TreeCotreeDecomposition M a b) :
    D.residual.card = 2 * combinatorialGenus M := by
  have hr := treeCotree_residual_euler M D
  have he := euler_eq_two_components_sub_genus M
  rw [componentCount_eq_one_of_connected M hM] at he
  omega

end TreeCotreeCardinality

end Theorie.Reseaux

namespace Theorie.Reseaux

universe u

section PlanarTreeCotree

variable {E : Type u} [Fintype E] [DecidableEq E] (M : RotationMap E)
variable [Fintype M.Vertex] [DecidableEq M.Vertex]
variable [Fintype M.Face] [DecidableEq M.Face]
variable {a : M.Vertex} {b : M.Face}

theorem treeCotree_residual_empty_iff (hM : M.DartConnected)
    (D : TreeCotreeDecomposition M a b) :
    D.residual = ∅ ↔ CombinatoriallyPlanar M := by
  have hr := treeCotree_residual_genus M hM D
  rw [← Finset.card_eq_zero]
  unfold CombinatoriallyPlanar
  omega

theorem treeCotree_planar_complement (hM : M.DartConnected)
    (hP : CombinatoriallyPlanar M) (D : TreeCotreeDecomposition M a b) :
    D.cotree = D.treeᶜ := by
  classical
  have he := (treeCotree_residual_empty_iff M hM D).mpr hP
  have hu := D.covers
  rw [he, Finset.union_empty] at hu
  ext e
  rw [Finset.mem_compl]
  constructor
  · intro hc ht
    exact Finset.disjoint_left.mp D.tree_cotree_disjoint ht hc
  · intro ht
    have hm : e ∈ D.tree ∪ D.cotree := by rw [hu]; exact Finset.mem_univ e
    exact (Finset.mem_union.mp hm).resolve_left ht

theorem planar_tree_complement_historical (hM : M.DartConnected)
    (hP : CombinatoriallyPlanar M) (a : M.Vertex) (b : M.Face) (T : Finset E) :
    T ∈ M.toNetwork.spanningTrees a ↔ Tᶜ ∈ M.dualNetwork.spanningTrees b := by
  have hg : combinatorialGenus M = 0 := hP
  have he := euler_eq_two_components_sub_genus M
  rw [componentCount_eq_one_of_connected M hM, hg] at he
  have he₂ : M.eulerCharacteristic = 2 := by omega
  have hd := M.canonical_dual_iff.mpr ⟨hM, he₂⟩
  exact hd.mem_spanningTrees_iff_compl a b T

end PlanarTreeCotree

end Theorie.Reseaux
