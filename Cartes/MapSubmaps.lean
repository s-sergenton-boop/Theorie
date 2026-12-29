import Cartes.MapGenusRestriction
import Graphes.EdgeSeparations

namespace Theorie.Reseaux


universe u

variable {E : Type u} (M : RotationMap E)

def interiorVertices (P : Set E) : Set M.Vertex :=
  M.toNetwork.edgePartVertices P \ M.toNetwork.edgePartVertices Pᶜ

def excludedVertices (P : Set E) : Set M.Vertex :=
  M.toNetwork.edgePartVertices Pᶜ \ M.toNetwork.edgePartVertices P

theorem mem_submapVertices_iff (P : Set E) (v : M.Vertex) :
    v ∈ M.toNetwork.edgePartVertices P ↔ ∃ d : Dart E, d.1 ∈ P ∧ M.vertexOf d = v := by
  rw [M.toNetwork.mem_edgePartVertices]
  constructor
  · rintro ⟨e, he, hv⟩
    rcases hv with hv | hv
    · exact ⟨(e, false), he, hv⟩
    · exact ⟨(e, true), he, hv⟩
  · rintro ⟨⟨e, b⟩, he, hv⟩
    refine ⟨e, he, ?_⟩
    cases b
    · exact Or.inl hv
    · exact Or.inr hv

theorem submapVertices_range [Finite E] (P : Set E) :
    Set.range (restrictedVertexInclusion M (fun e => e ∈ P)) = M.toNetwork.edgePartVertices P := by
  ext v
  exact (restrictedVertexInclusion_range_iff M (fun e => e ∈ P) v).trans
    (mem_submapVertices_iff M P v).symm

theorem attachmentVertices_eq (P : Set E) :
    M.toNetwork.edgePartBoundary P = M.toNetwork.edgePartVertices P ∩ M.toNetwork.edgePartVertices Pᶜ := rfl

theorem interiorVertices_compl (P : Set E) :
    interiorVertices M Pᶜ = excludedVertices M P := by
  simp only [interiorVertices, excludedVertices, compl_compl]


section SubmapVertexTypes

variable [Finite E]

abbrev SubmapVertex (P : Set E) :=
  (restrictedMap M (fun e => e ∈ P)).Vertex

def submapInnerVertices (P : Set E) : Set (SubmapVertex M P) :=
  {v | restrictedVertexInclusion M (fun e => e ∈ P) v ∈ interiorVertices M P}

def submapOuterVertices (P : Set E) : Set (SubmapVertex M P) :=
  {v | restrictedVertexInclusion M (fun e => e ∈ P) v ∈ M.toNetwork.edgePartBoundary P}

theorem submapVertex_mem_inner_or_outer (P : Set E) (v : SubmapVertex M P) :
    v ∈ submapInnerVertices M P ∨ v ∈ submapOuterVertices M P := by
  classical
  have hv : restrictedVertexInclusion M (fun e => e ∈ P) v ∈ M.toNetwork.edgePartVertices P := by
    rw [← submapVertices_range M P]
    exact ⟨v, rfl⟩
  by_cases hc : restrictedVertexInclusion M (fun e => e ∈ P) v ∈ M.toNetwork.edgePartVertices Pᶜ
  · right
    change restrictedVertexInclusion M (fun e => e ∈ P) v ∈ M.toNetwork.edgePartBoundary P
    rw [attachmentVertices_eq]
    exact ⟨hv, hc⟩
  · exact Or.inl ⟨hv, hc⟩

theorem submapInner_outer_disjoint (P : Set E) :
    Disjoint (submapInnerVertices M P) (submapOuterVertices M P) := by
  rw [Set.disjoint_left]
  intro v hi ho
  change restrictedVertexInclusion M (fun e => e ∈ P) v ∈ interiorVertices M P at hi
  change restrictedVertexInclusion M (fun e => e ∈ P) v ∈ M.toNetwork.edgePartBoundary P at ho
  rw [attachmentVertices_eq] at ho
  exact hi.2 ho.2

theorem submapInner_outer_union (P : Set E) :
    submapInnerVertices M P ∪ submapOuterVertices M P = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  exact submapVertex_mem_inner_or_outer M P v

end SubmapVertexTypes


section OuterVertexCorrespondence

variable [Finite E]

private theorem attachmentVertices_subset_range (P : Set E) :
    M.toNetwork.edgePartBoundary P ⊆ Set.range (restrictedVertexInclusion M (fun e => e ∈ P)) := by
  rw [submapVertices_range]
  intro v hv
  exact ((attachmentVertices_eq M P) ▸ hv).1

noncomputable def outerVertexInclusion (P : Set E) :
    ↥(submapOuterVertices M P) → ↥(M.toNetwork.edgePartBoundary P) :=
  Theorie.RelationalSurgery.restrictToPreimage (restrictedVertexInclusion M (fun e => e ∈ P)) (M.toNetwork.edgePartBoundary P)

theorem outerVertexInclusion_injective (P : Set E) :
    Function.Injective (outerVertexInclusion M P) :=
  Theorie.RelationalSurgery.restrictToPreimage_injective _ _ (restrictedVertexInclusion_injective M (fun e => e ∈ P))

theorem outerVertexInclusion_surjective (P : Set E) :
    Function.Surjective (outerVertexInclusion M P) :=
  Theorie.RelationalSurgery.restrictToPreimage_surjective _ _ (attachmentVertices_subset_range M P)

noncomputable def outerVertexEquiv (P : Set E) :
    ↥(submapOuterVertices M P) ≃ ↥(M.toNetwork.edgePartBoundary P) :=
  Theorie.RelationalSurgery.restrictToPreimageEquiv _ _ (restrictedVertexInclusion_injective M (fun e => e ∈ P)) (attachmentVertices_subset_range M P)

omit [Finite E] in theorem mem_attachmentVertices_iff (P : Set E) (v : M.Vertex) :
    v ∈ M.toNetwork.edgePartBoundary P ↔
      (∃ d : Dart E, d.1 ∈ P ∧ M.vertexOf d = v) ∧
      (∃ d : Dart E, d.1 ∉ P ∧ M.vertexOf d = v) := by
  rw [attachmentVertices_eq, Set.mem_inter_iff, mem_submapVertices_iff, mem_submapVertices_iff]
  rfl

omit [Finite E] in theorem mem_interiorVertices_iff (P : Set E) (v : M.Vertex) :
    v ∈ interiorVertices M P ↔ ∀ d : Dart E, M.vertexOf d = v → d.1 ∈ P := by
  classical
  constructor
  · intro h d hd
    by_contra hn
    exact h.2 ((mem_submapVertices_iff M Pᶜ v).2 ⟨d, hn, hd⟩)
  · intro h
    obtain ⟨d, hd⟩ := M.vertexOf_surjective v
    constructor
    · exact (mem_submapVertices_iff M P v).2 ⟨d, h d hd, hd⟩
    · intro hc
      obtain ⟨a, ha, hav⟩ := (mem_submapVertices_iff M Pᶜ v).1 hc
      exact ha (h a hav)

end OuterVertexCorrespondence


section VertexSupports

def vertexSupport (v : M.Vertex) : Set (Dart E) :=
  M.vertexOf ⁻¹' ({v} : Set M.Vertex)

def retainedVertexSupport (P : Set E) (v : M.Vertex) : Set (Dart E) :=
  vertexSupport M v ∩ (Prod.fst ⁻¹' P)

theorem vertexSupport_nonempty (v : M.Vertex) :
    (vertexSupport M v).Nonempty := by
  apply Set.nonempty_preimage_iff.mpr
  obtain ⟨d, hd⟩ := M.vertexOf_surjective v
  exact ⟨v, rfl, ⟨d, hd⟩⟩

theorem retainedVertexSupport_nonempty_iff (P : Set E) (v : M.Vertex) :
    (retainedVertexSupport M P v).Nonempty ↔ v ∈ M.toNetwork.edgePartVertices P := by
  rw [mem_submapVertices_iff]
  constructor
  · rintro ⟨d, hd, hp⟩
    exact ⟨d, hp, hd⟩
  · rintro ⟨d, hp, hd⟩
    exact ⟨d, hd, hp⟩

theorem retainedVertexSupport_compl_disjoint (P : Set E) (v : M.Vertex) :
    Disjoint (retainedVertexSupport M P v) (retainedVertexSupport M Pᶜ v) := by
  change Disjoint (vertexSupport M v ∩ (Prod.fst ⁻¹' P)) (vertexSupport M v ∩ (Prod.fst ⁻¹' P)ᶜ)
  exact Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)

theorem retainedVertexSupport_compl_union (P : Set E) (v : M.Vertex) :
    retainedVertexSupport M P v ∪ retainedVertexSupport M Pᶜ v = vertexSupport M v := by
  change (vertexSupport M v ∩ (Prod.fst ⁻¹' P)) ∪ (vertexSupport M v ∩ (Prod.fst ⁻¹' P)ᶜ) = vertexSupport M v
  rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]

theorem attachmentVertices_support_iff (P : Set E) (v : M.Vertex) :
    v ∈ M.toNetwork.edgePartBoundary P ↔
      (retainedVertexSupport M P v).Nonempty ∧
      (retainedVertexSupport M Pᶜ v).Nonempty := by
  rw [attachmentVertices_eq, Set.mem_inter_iff, retainedVertexSupport_nonempty_iff, retainedVertexSupport_nonempty_iff]

theorem interiorVertices_support_eq (P : Set E) (v : M.Vertex)
    (h : v ∈ interiorVertices M P) :
    retainedVertexSupport M P v = vertexSupport M v := by
  ext d
  change M.vertexOf d = v ∧ d.1 ∈ P ↔ M.vertexOf d = v
  exact ⟨And.left, fun hd => ⟨hd, (mem_interiorVertices_iff M P v).1 h d hd⟩⟩

end VertexSupports


section InducedVertexSupports

variable [Finite E]

theorem restrictedVertex_support_eq (P : Set E) (w : SubmapVertex M P) :
    Set.image (restrictedDartInclusion (fun e => e ∈ P)) (vertexSupport (restrictedMap M (fun e => e ∈ P)) w) =
      retainedVertexSupport M P (restrictedVertexInclusion M (fun e => e ∈ P) w) := by
  have hr : Set.range (restrictedDartInclusion (fun e => e ∈ P)) = {d : Dart E | d.1 ∈ P} := by
    ext d
    constructor
    · rintro ⟨a, rfl⟩
      exact restrictedDartInclusion_mem _ a
    · intro hd
      refine ⟨(restrictedDartEquiv (fun e => e ∈ P)).symm ⟨d, hd⟩, ?_⟩
      exact congrArg Subtype.val ((restrictedDartEquiv (fun e => e ∈ P)).apply_symm_apply ⟨d, hd⟩)
  have h := Theorie.RelationalSurgery.image_fiber_eq_of_commuting
    (restrictedDartInclusion (fun e => e ∈ P))
    (restrictedVertexInclusion M (fun e => e ∈ P))
    (restrictedMap M (fun e => e ∈ P)).vertexOf M.vertexOf
    (restrictedVertexInclusion_injective M (fun e => e ∈ P))
    (fun a => (restrictedVertexInclusion_vertexOf M (fun e => e ∈ P) a).symm) w
  rw [hr] at h
  exact h

end InducedVertexSupports

def outerVertexSupports (P : Set E) : Set (Set (Dart E)) :=
  {S | ∃ v ∈ M.toNetwork.edgePartBoundary P, S = retainedVertexSupport M P v}

theorem outerVertexSupports_nonempty_support (P : Set E) {S : Set (Dart E)}
    (h : S ∈ outerVertexSupports M P) : S.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := h
  exact ((attachmentVertices_support_iff M P v).1 hv).1

theorem outerVertexSupports_subset_retained (P : Set E) {S : Set (Dart E)}
    (h : S ∈ outerVertexSupports M P) {d : Dart E} (hd : d ∈ S) : d.1 ∈ P := by
  obtain ⟨v, hv, rfl⟩ := h
  exact hd.2


section ComplementarySubmaps

def outerDarts (P : Set E) : Set (Dart E) :=
  {d | d.1 ∈ P ∧ M.vertexOf d ∈ M.toNetwork.edgePartBoundary P}

theorem mem_outerDarts_iff (P : Set E) (d : Dart E) :
    d ∈ outerDarts M P ↔ ∃ S ∈ outerVertexSupports M P, d ∈ S := by
  constructor
  · rintro ⟨hp, hv⟩
    exact ⟨retainedVertexSupport M P (M.vertexOf d), ⟨M.vertexOf d, hv, rfl⟩, rfl, hp⟩
  · rintro ⟨S, ⟨v, hv, rfl⟩, hd, hp⟩
    exact ⟨hp, hd.symm ▸ hv⟩

theorem outerDarts_eq_of_supports_eq {P Q : Set E}
    (h : outerVertexSupports M P = outerVertexSupports M Q) :
    outerDarts M P = outerDarts M Q := by
  ext d
  rw [mem_outerDarts_iff, mem_outerDarts_iff, h]

theorem attachmentVertices_eq_of_outerDarts_eq {P Q : Set E}
    (h : outerDarts M P = outerDarts M Q) :
    M.toNetwork.edgePartBoundary P = M.toNetwork.edgePartBoundary Q := by
  have aux : ∀ (A B : Set E), outerDarts M A = outerDarts M B →
      M.toNetwork.edgePartBoundary A ⊆ M.toNetwork.edgePartBoundary B := by
    intro A B hab v hv
    obtain ⟨d, hp, hd⟩ := ((mem_attachmentVertices_iff M A v).1 hv).1
    have ho : d ∈ outerDarts M A := ⟨hp, hd.symm ▸ hv⟩
    rw [hab] at ho
    exact hd ▸ ho.2
  exact Set.Subset.antisymm (aux P Q h) (aux Q P h.symm)

theorem retained_mem_iff_at_attachment {P Q : Set E}
    (h : outerDarts M P = outerDarts M Q) (d : Dart E)
    (hv : M.vertexOf d ∈ M.toNetwork.edgePartBoundary P) :
    d.1 ∈ P ↔ d.1 ∈ Q := by
  have hw : M.vertexOf d ∈ M.toNetwork.edgePartBoundary Q :=
    attachmentVertices_eq_of_outerDarts_eq M h ▸ hv
  constructor
  · intro hp
    have ho : d ∈ outerDarts M P := ⟨hp, hv⟩
    rw [h] at ho
    exact ho.1
  · intro hq
    have ho : d ∈ outerDarts M Q := ⟨hq, hw⟩
    rw [← h] at ho
    exact ho.1

end ComplementarySubmaps


section OuterDartPropagation

theorem retained_mem_iff_of_nonattachment (P : Set E) {d a : Dart E}
    (hv : M.vertexOf d = M.vertexOf a)
    (hn : M.vertexOf d ∉ M.toNetwork.edgePartBoundary P) :
    d.1 ∈ P ↔ a.1 ∈ P := by
  classical
  constructor
  · intro hd
    by_contra ha
    exact hn ((mem_attachmentVertices_iff M P (M.vertexOf d)).2
      ⟨⟨d, hd, rfl⟩, ⟨a, ha, hv.symm⟩⟩)
  · intro ha
    by_contra hd
    exact hn ((mem_attachmentVertices_iff M P (M.vertexOf d)).2
      ⟨⟨a, ha, hv.symm⟩, ⟨d, hd, rfl⟩⟩)

theorem retained_agreement_move {P Q : Set E}
    (h : outerDarts M P = outerDarts M Q) {d a : Dart E}
    (hm : M.Move d a) (hd : d.1 ∈ P ↔ d.1 ∈ Q) :
    a.1 ∈ P ↔ a.1 ∈ Q := by
  classical
  rcases hm with hr | hr
  · subst a
    by_cases hv : M.vertexOf d ∈ M.toNetwork.edgePartBoundary P
    · apply retained_mem_iff_at_attachment M h
      simpa only [RotationMap.vertexOf_rotation] using hv
    · have hq : M.vertexOf d ∉ M.toNetwork.edgePartBoundary Q := by
        rw [← attachmentVertices_eq_of_outerDarts_eq M h]
        exact hv
      have he : M.vertexOf d = M.vertexOf (M.rotation d) :=
        (M.vertexOf_rotation d).symm
      exact Theorie.RelationalSurgery.agreement_of_local_invariance
        (fun x : Dart E => x.1 ∈ P) (fun x : Dart E => x.1 ∈ Q)
        (retained_mem_iff_of_nonattachment M P he hv)
        (retained_mem_iff_of_nonattachment M Q he hq) hd
  · subst a
    simpa only [Dart.reverse_fst] using hd

theorem retained_agreement_walk {P Q : Set E}
    (h : outerDarts M P = outerDarts M Q) {d a : Dart E}
    (hw : M.Walk d a) (hd : d.1 ∈ P ↔ d.1 ∈ Q) :
    a.1 ∈ P ↔ a.1 ∈ Q :=
  Theorie.RelationalSurgery.predicate_of_walk (fun x : Dart E => x.1 ∈ P ↔ x.1 ∈ Q)
    (fun {x y} hm hh => retained_agreement_move M h (d := x) (a := y) hm hh) hw hd

end OuterDartPropagation


section SubmapUniqueness

theorem attachmentVertices_eq_empty_of_outerDarts_eq_empty (P : Set E)
    (h : outerDarts M P = ∅) : M.toNetwork.edgePartBoundary P = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨d, hp, hd⟩ := ((mem_attachmentVertices_iff M P v).1 hv).1
  have ho : d ∈ outerDarts M P := ⟨hp, hd.symm ▸ hv⟩
  rw [h] at ho
  exact ho

theorem outerDarts_univ : outerDarts M (Set.univ : Set E) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨a, ha, _⟩ := ((mem_attachmentVertices_iff M Set.univ (M.vertexOf d)).1 hd.2).2
  exact ha (Set.mem_univ a.1)

theorem submap_eq_univ_of_no_outerDarts (hc : M.DartConnected)
    {P : Set E} (hp : P.Nonempty) (ho : outerDarts M P = ∅) :
    P = Set.univ := by
  obtain ⟨e, he⟩ := hp
  have h : outerDarts M P = outerDarts M Set.univ := ho.trans (outerDarts_univ M).symm
  have hd : (e, false).1 ∈ P ↔ (e, false).1 ∈ (Set.univ : Set E) :=
    ⟨fun _ => Set.mem_univ e, fun _ => he⟩
  ext f
  exact retained_agreement_walk M h (hc.2 (e, false) (f, false)) hd

theorem submap_eq_of_outerDarts_eq (hc : M.DartConnected)
    {P Q : Set E} (hp : P.Nonempty) (hq : Q.Nonempty)
    (h : outerDarts M P = outerDarts M Q) : P = Q := by
  classical
  by_cases hn : (outerDarts M P).Nonempty
  · obtain ⟨d, hd⟩ := hn
    have hdq : d ∈ outerDarts M Q := h ▸ hd
    have ha : d.1 ∈ P ↔ d.1 ∈ Q := ⟨fun _ => hdq.1, fun _ => hd.1⟩
    ext e
    exact retained_agreement_walk M h (hc.2 d (e, false)) ha
  · have he : outerDarts M P = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact hn ⟨d, hd⟩
    exact (submap_eq_univ_of_no_outerDarts M hc hp he).trans
      (submap_eq_univ_of_no_outerDarts M hc hq (h.symm.trans he)).symm

theorem submap_eq_of_outerVertexSupports_eq (hc : M.DartConnected)
    {P Q : Set E} (hp : P.Nonempty) (hq : Q.Nonempty)
    (h : outerVertexSupports M P = outerVertexSupports M Q) : P = Q :=
  submap_eq_of_outerDarts_eq M hc hp hq (outerDarts_eq_of_supports_eq M h)

end SubmapUniqueness


section SubmapEuler

variable [Finite E]

theorem restricted_euler_component_adjusted (P : E → Prop) :
    M.eulerCharacteristic - 2 * (componentCount M : ℤ) ≤
      (restrictedMap M P).eulerCharacteristic -
        2 * (componentCount (restrictedMap M P) : ℤ) := by
  have hg := combinatorialGenus_restricted_le M P
  have hm := euler_eq_two_components_sub_genus M
  have hr := euler_eq_two_components_sub_genus (restrictedMap M P)
  omega

theorem connectedSubmap_euler_mono (P : E → Prop)
    (hm : M.DartConnected) (hp : (restrictedMap M P).DartConnected) :
    M.eulerCharacteristic ≤ (restrictedMap M P).eulerCharacteristic := by
  have h := restricted_euler_component_adjusted M P
  rw [componentCount_eq_one_of_connected M hm,
    componentCount_eq_one_of_connected (restrictedMap M P) hp] at h
  omega

theorem connectedSubmap_euler_mono_set (P : Set E)
    (hm : M.DartConnected)
    (hp : (restrictedMap M (fun e => e ∈ P)).DartConnected) :
    M.eulerCharacteristic ≤
      (restrictedMap M (fun e => e ∈ P)).eulerCharacteristic :=
  connectedSubmap_euler_mono M (fun e => e ∈ P) hm hp

end SubmapEuler

end Theorie.Reseaux
