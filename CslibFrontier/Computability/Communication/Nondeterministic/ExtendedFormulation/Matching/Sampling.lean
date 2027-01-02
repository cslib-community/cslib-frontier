/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Nondeterministic.ExtendedFormulation.Matching.Partition

/-!
# Symmetric-group transitivity and partition sampling identities

This module formalizes the permutation-transitivity, conditional extension probabilities,
compatible-partition constancy, and exact uniform-measure expectation-switching identities from
T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
(2017), `arXiv:1311.2369v4`, Section 3.2 (pp. 10-11, footnote 4) and Section 3.6 Eq. (6) (p. 16).

## Main definitions

* `mallExt`, `mallExtEx`, `uallExt`, `uallExtEx`: inclusive and exclusive matching/cut extension
  families inside `MallRespect T` and `UallRespect T`.
* `pM`, `pMEx`, `pU`, `pUEx`: conditional extension probabilities on a partition `T`.
* `compatiblePartitions`: the family `P(U, M)` of partitions compatible with `(U, M) ∈ QSet P ℓ`.
* `avgPartition`, `avgBipartiteMatching`: uniform averages over `RothvossPartition P` and
  `bipartiteMatchings T.C T.D ℓ`.

## Main results

* `exists_perm_map_cut_matching`, `exists_perm_qSet`: `Equiv.Perm (Fin P.n)` acts transitively on
  `QSet P ℓ`.
* `exists_perm_partition_bipartiteMatching`, `exists_perm_partition`: `Equiv.Perm (Fin P.n)` acts
  transitively on `(T, H)` pairs with `H ∈ bipartiteMatchings T.C T.D ℓ`.
* `card_bipartiteMatchings_const`, `card_mallExtEx_const`, `card_uallExtEx_const`,
  `card_compatiblePartitions_const`: exact cardinality constancy across orbits.
* `avg_weighted_pMEx_mul_pUEx_eq`: weighted expectation-switching identity between sampling
  `(T, H)` and sampling `(U, M) ∈ QSet P ℓ` followed by `T ∈ compatiblePartitions P U M`.
* `mu_eq_avg_pMEx_mul_pUEx`, `mu_three_eq_avg`, `mu_k_eq_avg`: exact partition-average formulas
  for `μ_3(R)` and `μ_k(R)`.

## References

* T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
  (2017), `arXiv:1311.2369v4`, Section 3.2 (pp. 10-11, footnote 4) and Section 3.6 Eq. (6) (p. 16).
* Builds on `Partition.lean` and `Polytope.lean` in this directory (Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching

section PermHelpers

private theorem isMatching_biUnion_of_pairwiseDisjoint {ι V : Type*} [DecidableEq V]
    {I : Finset ι} {M : ι → Finset (CompleteEdge V)}
    (hM : ∀ i ∈ I, IsMatching (M i))
    (hdisj : (I : Set ι).PairwiseDisjoint fun i => incidentVertices (M i)) :
    IsMatching (I.biUnion M) :=
  isMatching_iff.2 fun e₁ h₁ e₂ h₂ v hv₁ hv₂ => by
    obtain ⟨i₁, hi₁, he₁⟩ := Finset.mem_biUnion.1 h₁
    obtain ⟨i₂, hi₂, he₂⟩ := Finset.mem_biUnion.1 h₂
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hi₁ hi₂ hne)
        (mem_incidentVertices_iff.2 ⟨e₁, he₁, hv₁⟩) (mem_incidentVertices_iff.2 ⟨e₂, he₂, hv₂⟩)
    subst hi
    exact (hM i₁ hi₁).eq_of_mem he₁ he₂ hv₁ hv₂

private noncomputable def equivOfTagCardEq {α β κ : Type*} [Fintype α] [Fintype β] [DecidableEq κ]
    (t₁ : α → κ) (t₂ : β → κ)
    (h : ∀ c, Fintype.card {a : α // t₁ a = c} = Fintype.card {b : β // t₂ b = c}) :
    {e : α ≃ β // ∀ a, t₂ (e a) = t₁ a} :=
  let e : α ≃ β :=
    (Equiv.sigmaFiberEquiv t₁).symm.trans <|
      (Equiv.sigmaCongrRight fun c => Fintype.equivOfCardEq (h c)).trans <|
        Equiv.sigmaFiberEquiv t₂
  ⟨e, fun a => (Fintype.equivOfCardEq (h (t₁ a)) ⟨a, rfl⟩).prop⟩

private noncomputable def matchingEquivSigma {V : Type*} [DecidableEq V]
    {H : Finset (CompleteEdge V)} (hH : IsMatching H) :
    {v : V // v ∈ incidentVertices H} ≃ Σ e : {e // e ∈ H}, {v : V // v ∈ e.val.val} where
  toFun v :=
    let hex := mem_incidentVertices_iff.1 v.prop
    ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩,
      ⟨v.val, (Classical.choose_spec hex).2⟩⟩
  invFun p := ⟨p.2.val, mem_incidentVertices_iff.2 ⟨p.1.val, p.1.prop, p.2.prop⟩⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨e, he⟩, ⟨v, hv⟩⟩
    have hex := mem_incidentVertices_iff.1 (mem_incidentVertices_iff.2 ⟨e, he, hv⟩)
    have heq : Classical.choose hex = e :=
      hH.eq_of_mem (Classical.choose_spec hex).1 he (Classical.choose_spec hex).2 hv
    refine Sigma.ext (Subtype.ext heq) ?_
    dsimp only
    exact (Subtype.heq_iff_coe_eq fun _ => by rw [heq]).2 rfl

private noncomputable def matchingVertexEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : Finset (CompleteEdge V)} (h₁ : IsMatching H₁) (h₂ : IsMatching H₂)
    (S₁ S₂ : Finset V) (f : {e // e ∈ H₁} ≃ {e // e ∈ H₂})
    (hf : ∀ e b,
      Fintype.card {v : {v : V // v ∈ e.val.val} // decide (v.val ∈ S₁) = b} =
      Fintype.card {v : {v : V // v ∈ (f e).val.val} // decide (v.val ∈ S₂) = b}) :
    {g : {v : V // v ∈ incidentVertices H₁} ≃ {v : V // v ∈ incidentVertices H₂} //
      (∀ v, (g v).val ∈ S₂ ↔ v.val ∈ S₁) ∧
      ∀ (e : {e // e ∈ H₁}) (w : V) (hw : w ∈ e.val.val),
        (g ⟨w, mem_incidentVertices_iff.2 ⟨e.val, e.prop, hw⟩⟩).val ∈ (f e).val.val} :=
  let φ := fun e : {e // e ∈ H₁} =>
    equivOfTagCardEq (fun v : {v : V // v ∈ e.val.val} => decide (v.val ∈ S₁))
      (fun v : {v : V // v ∈ (f e).val.val} => decide (v.val ∈ S₂)) (hf e)
  let g := (matchingEquivSigma h₁).trans <|
    (Equiv.sigmaCongr f fun e => (φ e).val).trans (matchingEquivSigma h₂).symm
  ⟨g,
    fun v => by
      have hex := mem_incidentVertices_iff.1 v.prop
      have hdec := (φ ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩).prop
        ⟨v.val, (Classical.choose_spec hex).2⟩
      simpa [g, matchingEquivSigma, Equiv.sigmaCongr, decide_eq_decide] using hdec,
    fun e w hw => by
      have hex := mem_incidentVertices_iff.1 (mem_incidentVertices_iff.2 ⟨e.val, e.prop, hw⟩)
      have hsub : (⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ : {e // e ∈ H₁}) = e :=
        Subtype.ext (h₁.eq_of_mem (Classical.choose_spec hex).1 e.prop
          (Classical.choose_spec hex).2 hw)
      have hmem := ((φ ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩).val
        ⟨w, (Classical.choose_spec hex).2⟩).prop
      simpa [g, matchingEquivSigma, Equiv.sigmaCongr, hsub] using hmem⟩

private theorem mapEdges_eq_of_edge_bijection {V : Type*} {H₁ H₂ : Finset (CompleteEdge V)}
    (σ : Equiv.Perm V) (f : {e // e ∈ H₁} ≃ {e // e ∈ H₂})
    (hmem : ∀ (e : {e // e ∈ H₁}) (w : V), w ∈ e.val.val → σ w ∈ (f e).val.val) :
    mapEdges σ H₁ = H₂ := by
  have hedge (e : {e // e ∈ H₁}) : Sym2.map σ e.val.val = (f e).val.val := by
    rcases e with ⟨a, ha⟩
    induction a using CompleteEdge.ind with
    | h u v huv =>
      have hu := hmem ⟨mkEdge huv, ha⟩ u (by simp)
      have hv := hmem ⟨mkEdge huv, ha⟩ v (by simp)
      have hne : σ u ≠ σ v := σ.injective.ne huv
      rcases hf : (f ⟨mkEdge huv, ha⟩).val with ⟨s, hs⟩
      rw [hf] at hu hv
      induction s using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff] at hu hv
        simp only [mkEdge_val, Sym2.map_mk]
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact (hne (hu.trans hv.symm)).elim
        · rw [hu, hv]
        · rw [hu, hv, Sym2.eq_swap]
        · exact (hne (hu.trans hv.symm)).elim
  ext a
  rw [mem_mapEdges_iff]
  exact ⟨fun ⟨a', ha', hval⟩ =>
      (Subtype.ext (hval.symm.trans (hedge ⟨a', ha'⟩)) : a = (f ⟨a', ha'⟩).val) ▸
        (f ⟨a', ha'⟩).prop,
    fun ha => ⟨(f.symm ⟨a, ha⟩).val, (f.symm ⟨a, ha⟩).prop,
      (hedge (f.symm ⟨a, ha⟩)).trans (by simp)⟩⟩

private theorem finset_map_eq_of_mem_iff {V : Type*} (σ : Equiv.Perm V) (S₁ S₂ : Finset V)
    (h : ∀ v, σ v ∈ S₂ ↔ v ∈ S₁) : S₁.map σ.toEmbedding = S₂ := by
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ (h v).2 hv,
    fun hw => ⟨σ.symm w, (h (σ.symm w)).1 (by simpa using hw), σ.apply_symm_apply w⟩⟩

private theorem card_div_le_one {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    ((S.filter p).card : ℝ) / (S.card : ℝ) ≤ 1 := by
  by_cases h0 : S.card = 0
  · simp [h0]
  · rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_filter_le S p

private theorem exists_mem_filter_of_card_div_pos {α : Type*} {S : Finset α}
    {p : α → Prop} [DecidablePred p] (h : 0 < ((S.filter p).card : ℝ) / (S.card : ℝ)) :
    ∃ x ∈ S, p x := by
  have hne : (S.filter p).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at h
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩

private def edgeKind {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) (e : CompleteEdge V) :
    Fin 3 :=
  if e ∈ cutEdges U then 0 else if e ∈ internalEdges U then 1 else 2

private theorem card_edgeKind_fiber {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (M : Finset (CompleteEdge V)) (c : Fin 3) :
    Fintype.card {e : {e // e ∈ M} // edgeKind U e.val = c} =
      match c with
      | ⟨0, _⟩ => (M ∩ cutEdges U).card
      | ⟨1, _⟩ => (M ∩ internalEdges U).card
      | ⟨2, _⟩ => (M ∩ internalEdges (Finset.univ \ U)).card := by
  have hbij (S : Finset (CompleteEdge V)) (hS : ∀ e, edgeKind U e = c ↔ e ∈ S) :
      Fintype.card {e : {e // e ∈ M} // edgeKind U e.val = c} = (M ∩ S).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun e _ => e.val) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact Finset.mem_inter.2 ⟨e.prop, (hS _).1 he⟩
    · obtain ⟨heM, heS⟩ := Finset.mem_inter.1 he
      exact ⟨⟨e, heM⟩, by simp [(hS e).2 heS], rfl⟩
  have hiff (e : CompleteEdge V) :
      (edgeKind U e = 0 ↔ e ∈ cutEdges U) ∧
      (edgeKind U e = 1 ↔ e ∈ internalEdges U) ∧
      (edgeKind U e = 2 ↔ e ∈ internalEdges (Finset.univ \ U)) := by
    induction e using CompleteEdge.ind with
    | h u v huv =>
      simp only [edgeKind, mkEdge_mem_cutEdges_iff, mkEdge_mem_internalEdges_iff,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]
  fin_cases c
  · exact hbij _ fun e => (hiff e).1
  · exact hbij _ fun e => (hiff e).2.1
  · exact hbij _ fun e => (hiff e).2.2

private theorem card_vertex_mem_fiber {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (e : CompleteEdge V) (b : Bool) :
    Fintype.card {v : {v : V // v ∈ e.val} // decide (v.val ∈ U) = b} =
      match edgeKind U e, b with
      | ⟨0, _⟩, true => 1
      | ⟨0, _⟩, false => 1
      | ⟨1, _⟩, true => 2
      | ⟨1, _⟩, false => 0
      | ⟨2, _⟩, true => 0
      | ⟨2, _⟩, false => 2 := by
  induction e using CompleteEdge.ind with
  | h u v huv =>
    have hcard : ∀ (Q : V → Prop) [DecidablePred Q],
        Fintype.card {w : {w : V // w ∈ (mkEdge huv).val} // Q w.val} =
          (({u, v} : Finset V).filter Q).card := fun Q _ => by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun w _ => w.val) (fun w hw => ?_)
        (fun _ _ _ _ h => Subtype.ext h) (fun w hw => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_filter.2 ⟨by simpa using (mem_mkEdge_iff huv).1 w.prop, hw⟩
      · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hw
        exact ⟨⟨w, (mem_mkEdge_iff huv).2 hw.1⟩, by simp [hw.2], rfl⟩
    rw [hcard (fun w => decide (w ∈ U) = b)]
    simp only [edgeKind, mkEdge_mem_cutEdges_iff, mkEdge_mem_internalEdges_iff]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> cases b <;>
      simp [hu, hv, Finset.filter_insert, Finset.filter_singleton, Finset.card_pair huv]

/-- Any two cut-matching pairs `(U₁, M₁)` and `(U₂, M₂)` with matching cardinalities `|U₁| = |U₂|`
and `|M₁ ∩ δ(U₁)| = |M₂ ∩ δ(U₂)|` lie in the same `Equiv.Perm V`-orbit. -/
theorem exists_perm_map_cut_matching {V : Type*} [Fintype V] [DecidableEq V]
    {U₁ U₂ : Finset V} {M₁ M₂ : Finset (CompleteEdge V)}
    (hM₁ : IsPerfectMatching M₁) (hM₂ : IsPerfectMatching M₂)
    (hU : U₁.card = U₂.card) (hcut : (M₁ ∩ cutEdges U₁).card = (M₂ ∩ cutEdges U₂).card) :
    ∃ σ : Equiv.Perm V, U₁.map σ.toEmbedding = U₂ ∧ mapEdges σ M₁ = M₂ := by
  have hin : (M₁ ∩ internalEdges U₁).card = (M₂ ∩ internalEdges U₂).card := by
    have := hM₁.card_eq_two_mul_internal_add_cut U₁
    have := hM₂.card_eq_two_mul_internal_add_cut U₂
    omega
  have hout : (M₁ ∩ internalEdges (Finset.univ \ U₁)).card =
      (M₂ ∩ internalEdges (Finset.univ \ U₂)).card := by
    have h1 := hM₁.card_eq_two_mul_internal_add_cut (Finset.univ \ U₁)
    have h2 := hM₂.card_eq_two_mul_internal_add_cut (Finset.univ \ U₂)
    rw [cutEdges_compl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at h1 h2
    omega
  obtain ⟨f, hf⟩ := equivOfTagCardEq (fun e : {e // e ∈ M₁} => edgeKind U₁ e.val)
    (fun e : {e // e ∈ M₂} => edgeKind U₂ e.val) fun c => by
      rw [card_edgeKind_fiber, card_edgeKind_fiber]
      fin_cases c <;> assumption
  obtain ⟨g, hgU, hge⟩ := matchingVertexEquiv hM₁.isMatching hM₂.isMatching U₁ U₂ f fun e b => by
    rw [card_vertex_mem_fiber, card_vertex_mem_fiber, hf e]
  let eAll (M : Finset (CompleteEdge V)) (hM : IsPerfectMatching M) :
      V ≃ {v : V // v ∈ incidentVertices M} :=
    (Equiv.subtypeUnivEquiv fun v => hM.incidentVertices_eq_univ ▸ Finset.mem_univ v).symm
  let σ : Equiv.Perm V := (eAll M₁ hM₁).trans <| g.trans (eAll M₂ hM₂).symm
  refine ⟨σ, finset_map_eq_of_mem_iff σ U₁ U₂ fun v => hgU ⟨v, _⟩,
    mapEdges_eq_of_edge_bijection σ f fun e w hw => hge e w hw⟩

/-- `Equiv.Perm (Fin P.n)` acts transitively on `QSet P ℓ`. -/
theorem exists_perm_qSet {P : RothvossParams} {ℓ : ℕ}
    {p₁ p₂ : Finset (Fin P.n) × Finset (CompleteEdge (Fin P.n))}
    (h₁ : p₁ ∈ QSet P ℓ) (h₂ : p₂ ∈ QSet P ℓ) :
    ∃ σ : Equiv.Perm (Fin P.n), p₁.1.map σ.toEmbedding = p₂.1 ∧ mapEdges σ p₁.2 = p₂.2 := by
  obtain ⟨hU₁, hM₁, hc₁⟩ := mem_qSet_iff.1 h₁
  obtain ⟨hU₂, hM₂, hc₂⟩ := mem_qSet_iff.1 h₂
  exact exists_perm_map_cut_matching (mem_mall_iff.1 hM₁) (mem_mall_iff.1 hM₂)
    ((mem_uall_iff.1 hU₁).trans (mem_uall_iff.1 hU₂).symm) (hc₁.trans hc₂.symm)

end PermHelpers

section BlockHelpers

variable {P : RothvossParams}

private def block (T : RothvossPartition P) : Fin P.m ⊕ Bool ⊕ Fin P.m → Finset (Fin P.n)
  | .inl i => T.A i
  | .inr (.inl false) => T.C
  | .inr (.inl true) => T.D
  | .inr (.inr i) => T.B i

private theorem block_pairwiseDisjoint (T : RothvossPartition P) :
    Pairwise fun c₁ c₂ => Disjoint (block T c₁) (block T c₂) := by
  intro c₁ c₂ hne
  rcases c₁ with i | (b₁ | i) <;> rcases c₂ with j | (b₂ | j)
  · exact T.hA_disj fun h => hne (congrArg Sum.inl h)
  · cases b₂ <;> [exact T.hAC_disj i; exact T.hAD_disj i]
  · exact T.hAB_disj i j
  · cases b₁ <;> [exact (T.hAC_disj j).symm; exact (T.hAD_disj j).symm]
  · cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact T.hCD_disj
    · exact T.hCD_disj.symm
    · exact (hne rfl).elim
  · cases b₁ <;> [exact (T.hBC_disj j).symm; exact (T.hBD_disj j).symm]
  · exact (T.hAB_disj j i).symm
  · cases b₂ <;> [exact T.hBC_disj i; exact T.hBD_disj i]
  · exact T.hB_disj fun h => hne (congrArg (fun x => Sum.inr (Sum.inr x)) h)

private theorem exists_mem_block (T : RothvossPartition P) (v : Fin P.n) :
    ∃ c, v ∈ block T c := by
  have hv := T.union_eq_univ ▸ Finset.mem_univ v
  simp only [Finset.mem_union, T.mem_unionA_iff, T.mem_unionB_iff] at hv
  rcases hv with ((⟨i, h⟩ | h) | h) | ⟨i, h⟩
  · exact ⟨.inl i, h⟩
  · exact ⟨.inr (.inl false), h⟩
  · exact ⟨.inr (.inl true), h⟩
  · exact ⟨.inr (.inr i), h⟩

private noncomputable def blockTag (T : RothvossPartition P) (v : Fin P.n) :
    Fin P.m ⊕ Bool ⊕ Fin P.m :=
  Classical.choose (exists_mem_block T v)

private theorem blockTag_eq_iff (T : RothvossPartition P) (v : Fin P.n)
    (c : Fin P.m ⊕ Bool ⊕ Fin P.m) : blockTag T v = c ↔ v ∈ block T c := by
  refine ⟨fun h => h ▸ Classical.choose_spec (exists_mem_block T v), fun hv => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.1 (block_pairwiseDisjoint T hne)
    (Classical.choose_spec (exists_mem_block T v)) hv

private theorem internalEdges_block_subset_edges (T : RothvossPartition P)
    (c : Fin P.m ⊕ Bool ⊕ Fin P.m) : internalEdges (block T c) ⊆ T.edges := fun _ he => by
  rw [T.mem_edges_iff]
  rcases c with i | (b | i)
  · exact .inl ⟨i, he⟩
  · cases b
    · exact .inr (.inl (internalEdges_mono Finset.subset_union_left he))
    · exact .inr (.inl (internalEdges_mono Finset.subset_union_right he))
  · exact .inr (.inr ⟨i, he⟩)

end BlockHelpers

section ProbabilitiesAndMeasures

variable {P : RothvossParams}

/-- For disjoint `C, D` and `H ∈ bipartiteMatchings C D ℓ`, `|V(H) ∩ C| = ℓ` and
`|V(H) ∩ D| = ℓ`. -/
theorem card_incidentVertices_inter_bipartite {C D : Finset (Fin P.n)} (hCD : Disjoint C D)
    {ℓ : ℕ} {H : Finset (CompleteEdge (Fin P.n))} (hH : H ∈ bipartiteMatchings C D ℓ) :
    (incidentVertices H ∩ C).card = ℓ ∧ (incidentVertices H ∩ D).card = ℓ := by
  obtain ⟨hHm, hHbip, hHcard⟩ := mem_bipartiteMatchings_iff.1 hH
  have hside (S₁ S₂ : Finset (Fin P.n)) (hd : Disjoint S₁ S₂)
      (h1 : ∀ e ∈ H, ∃ u ∈ S₁, ∃ v ∈ S₂, e.val = s(u, v)) :
      (incidentVertices H ∩ S₁).card = ℓ := by
    have hpart : incidentVertices H ∩ S₁ = H.biUnion fun e => e.val.toFinset ∩ S₁ := by
      ext v
      simp only [Finset.mem_inter, mem_incidentVertices_iff, Finset.mem_biUnion, Sym2.mem_toFinset]
      exact ⟨fun ⟨⟨e, he, hve⟩, hv⟩ => ⟨e, he, hve, hv⟩,
        fun ⟨e, he, hve, hv⟩ => ⟨⟨e, he, hve⟩, hv⟩⟩
    have hdisj : (H : Set (CompleteEdge (Fin P.n))).PairwiseDisjoint fun e =>
        e.val.toFinset ∩ S₁ := fun _ h₁ _ h₂ hne =>
      (hHm.pairwiseDisjoint_toFinset h₁ h₂ hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    rw [hpart, Finset.card_biUnion hdisj]
    have hcard : ∀ e ∈ H, (e.val.toFinset ∩ S₁).card = 1 := fun e he => by
      obtain ⟨u, hu, v, hv, hval⟩ := h1 e he
      have hv1 : v ∉ S₁ := Finset.disjoint_right.1 hd hv
      have heq : e.val.toFinset ∩ S₁ = {u} := by
        ext w
        simp only [Finset.mem_inter, Sym2.mem_toFinset, hval, Sym2.mem_iff, Finset.mem_singleton]
        exact ⟨fun ⟨huv, hw⟩ => huv.resolve_right fun h => hv1 (h ▸ hw),
          fun h => ⟨.inl h, h ▸ hu⟩⟩
      rw [heq, Finset.card_singleton]
    simpa [hHcard] using Finset.sum_congr rfl hcard
  exact ⟨hside C D hCD fun e he => mem_bipartiteEdges_iff.1 (hHbip he),
    hside D C hCD.symm fun e he =>
      let ⟨u, hu, v, hv, hval⟩ := mem_bipartiteEdges_iff.1 (hHbip he)
      ⟨v, hv, u, hu, hval.trans Sym2.eq_swap⟩⟩

/-- Extensions of `H` in `MallRespect T`: `{M ∈ MallRespect T | H ⊆ M}`. -/
noncomputable def mallExt (T : RothvossPartition P) (H : Finset (CompleteEdge (Fin P.n))) :
    Finset (Finset (CompleteEdge (Fin P.n))) :=
  (MallRespect T).filter fun M => H ⊆ M

/-- Exclusive extensions of `H` in `MallRespect T`: `{M ∈ MallRespect T | M ∩ (C × D) = H}`. -/
noncomputable def mallExtEx (T : RothvossPartition P) (H : Finset (CompleteEdge (Fin P.n))) :
    Finset (Finset (CompleteEdge (Fin P.n))) :=
  (MallRespect T).filter fun M => M ∩ bipartiteEdges T.C T.D = H

/-- Extensions of `c` in `UallRespect T`: `{U ∈ UallRespect T | c ⊆ U}`. -/
def uallExt (T : RothvossPartition P) (c : Finset (Fin P.n)) : Finset (Finset (Fin P.n)) :=
  (UallRespect T).filter fun U => c ⊆ U

/-- Exclusive extensions of `c` in `UallRespect T`: `{U ∈ UallRespect T | U ∩ T.C = c}`. -/
def uallExtEx (T : RothvossPartition P) (c : Finset (Fin P.n)) : Finset (Finset (Fin P.n)) :=
  (UallRespect T).filter fun U => U ∩ T.C = c

/-- Membership in `mallExt T H`. -/
@[simp, scoped grind =]
theorem mem_mallExt_iff {T : RothvossPartition P} {H M : Finset (CompleteEdge (Fin P.n))} :
    M ∈ mallExt T H ↔ M ∈ MallRespect T ∧ H ⊆ M := by simp [mallExt]

/-- Membership in `mallExtEx T H`. -/
@[simp, scoped grind =]
theorem mem_mallExtEx_iff {T : RothvossPartition P} {H M : Finset (CompleteEdge (Fin P.n))} :
    M ∈ mallExtEx T H ↔ M ∈ MallRespect T ∧ M ∩ bipartiteEdges T.C T.D = H := by simp [mallExtEx]

/-- Membership in `uallExt T c`. -/
@[simp, scoped grind =]
theorem mem_uallExt_iff {T : RothvossPartition P} {c U : Finset (Fin P.n)} :
    U ∈ uallExt T c ↔ U ∈ UallRespect T ∧ c ⊆ U := by simp [uallExt]

/-- Membership in `uallExtEx T c`. -/
@[simp, scoped grind =]
theorem mem_uallExtEx_iff {T : RothvossPartition P} {c U : Finset (Fin P.n)} :
    U ∈ uallExtEx T c ↔ U ∈ UallRespect T ∧ U ∩ T.C = c := by simp [uallExtEx]

private theorem card_block_sdiff_bipartite (T : RothvossPartition P) {ℓ : ℕ}
    {H : Finset (CompleteEdge (Fin P.n))} (hH : H ∈ bipartiteMatchings T.C T.D ℓ)
    (c : Fin P.m ⊕ Bool ⊕ Fin P.m) :
    (block T c \ incidentVertices H).card =
      match c with
      | .inl _ => P.k - 3
      | .inr (.inl false) => P.k - ℓ
      | .inr (.inl true) => P.k - ℓ
      | .inr (.inr _) => 2 * (P.k - 3) := by
  obtain ⟨_, hHbip, _⟩ := mem_bipartiteMatchings_iff.1 hH
  obtain ⟨hVC, hVD⟩ := card_incidentVertices_inter_bipartite T.hCD_disj hH
  have hH_CD : incidentVertices H ⊆ T.C ∪ T.D := fun v hv => by
    obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv
    exact mem_internalEdges_iff.1
      (bipartiteEdges_subset_internalEdges_union T.C T.D (hHbip he)) v hve
  rcases c with i | (b | i)
  · dsimp only [block]
    rw [Finset.sdiff_eq_self_iff_disjoint.2
      ((Finset.disjoint_union_right.2 ⟨T.hAC_disj i, T.hAD_disj i⟩).mono_right hH_CD), T.hA_card i]
  · cases b
    · dsimp only [block]
      have := Finset.card_sdiff_add_card_inter T.C (incidentVertices H)
      rw [Finset.inter_comm, hVC, T.hC_card] at this
      omega
    · dsimp only [block]
      have := Finset.card_sdiff_add_card_inter T.D (incidentVertices H)
      rw [Finset.inter_comm, hVD, T.hD_card] at this
      omega
  · dsimp only [block]
    rw [Finset.sdiff_eq_self_iff_disjoint.2
      ((Finset.disjoint_union_right.2 ⟨T.hBC_disj i, T.hBD_disj i⟩).mono_right hH_CD), T.hB_card i]

/-- For every odd `ℓ ≤ P.k` and `H ∈ bipartiteMatchings T.C T.D ℓ`, `mallExtEx T H` is nonempty. -/
theorem mallExtEx_nonempty {T : RothvossPartition P} {ℓ : ℕ} (hℓ_odd : Odd ℓ)
    {H : Finset (CompleteEdge (Fin P.n))} (hH : H ∈ bipartiteMatchings T.C T.D ℓ) :
    (mallExtEx T H).Nonempty := by
  obtain ⟨hHm, hHbip, _⟩ := mem_bipartiteMatchings_iff.1 hH
  let piece (c : Fin P.m ⊕ Bool ⊕ Fin P.m) : Finset (Fin P.n) := block T c \ incidentVertices H
  have hpiece_even : ∀ c, Even (piece c).card := fun c => by
    rw [card_block_sdiff_bipartite T hH c]
    obtain ⟨a, ha⟩ := P.hk_odd
    obtain ⟨b, hb⟩ := hℓ_odd
    rcases c with _ | (side | _)
    · simpa [RothvossParams.blockSize_eq] using P.even_blockSize
    · cases side <;>
        exact ⟨a - b, by
          dsimp only
          omega⟩
    · exact ⟨P.k - 3, by
        dsimp only
        omega⟩
  choose Mp hMp_m hMp_in hMp_v using fun c => exists_isMatching_incidentVertices_eq (hpiece_even c)
  let Mrem := Finset.univ.biUnion Mp
  have hMrem_m : IsMatching Mrem :=
    isMatching_biUnion_of_pairwiseDisjoint (fun c _ => hMp_m c) fun c₁ _ c₂ _ hne => by
      change Disjoint (incidentVertices (Mp c₁)) (incidentVertices (Mp c₂))
      rw [hMp_v c₁, hMp_v c₂]
      exact (block_pairwiseDisjoint T hne).mono Finset.sdiff_subset Finset.sdiff_subset
  have hdisj_H : Disjoint (incidentVertices Mrem) (incidentVertices H) :=
    Finset.disjoint_left.2 fun v hv1 hv2 => by
      obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv1
      obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.1 he
      exact (Finset.mem_sdiff.1 (hMp_v c ▸ mem_incidentVertices_iff.2 ⟨e, hec, hve⟩)).2 hv2
  refine ⟨Mrem ∪ H, mem_mallExtEx_iff.2 ⟨mem_mallRespect_iff.2
    ⟨isPerfectMatching_iff.2 ⟨hMrem_m.union hHm hdisj_H, fun v => ?_⟩, ?_⟩, ?_⟩⟩
  · by_cases hvH : v ∈ incidentVertices H
    · obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hvH
      exact ⟨e, Finset.mem_union_right _ he, hve⟩
    · have hvp : v ∈ piece (blockTag T v) :=
        Finset.mem_sdiff.2 ⟨(blockTag_eq_iff T v _).1 rfl, hvH⟩
      obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 (hMp_v (blockTag T v) ▸ hvp)
      exact ⟨e, Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨blockTag T v, Finset.mem_univ _, he⟩), hve⟩
  · intro e he
    rcases Finset.mem_union.1 he with hrem | hH'
    · obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.1 hrem
      exact internalEdges_block_subset_edges T c (internalEdges_mono Finset.sdiff_subset
        (hMp_in c hec))
    · exact T.mem_edges_iff.2 (.inr (.inl (bipartiteEdges_subset_internalEdges_union T.C T.D
        (hHbip hH'))))
  · ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨fun ⟨he, hbip⟩ => he.resolve_left fun hrem => ?_, fun h => ⟨.inr h, hHbip h⟩⟩
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.1 hrem
    obtain ⟨u, huC, v, hvD, hval⟩ := mem_bipartiteEdges_iff.1 hbip
    have hu : u ∈ block T c :=
      Finset.sdiff_subset (mem_internalEdges_iff.1 (hMp_in c hec) u (hval ▸ Sym2.mem_mk_left u v))
    have hv : v ∈ block T c :=
      Finset.sdiff_subset (mem_internalEdges_iff.1 (hMp_in c hec) v (hval ▸ Sym2.mem_mk_right u v))
    have hc1 : c = .inr (.inl false) := ((blockTag_eq_iff T u c).2 hu).symm.trans
      ((blockTag_eq_iff T u (.inr (.inl false))).2 huC)
    have hc2 : c = .inr (.inl true) := ((blockTag_eq_iff T v c).2 hv).symm.trans
      ((blockTag_eq_iff T v (.inr (.inl true))).2 hvD)
    exact Bool.false_ne_true (Sum.inl.inj (Sum.inr.inj (hc1.symm.trans hc2)))

/-- For any `c ⊆ T.C` with `|c| = 3` or `|c| = P.k`, `uallExtEx T c` is nonempty. -/
theorem uallExtEx_nonempty {T : RothvossPartition P} {c : Finset (Fin P.n)} (hc_sub : c ⊆ T.C)
    (hc_card : c.card = 3 ∨ c.card = P.k) : (uallExtEx T c).Nonempty := by
  let s : ℕ := if c.card = 3 then P.halfM else P.halfM - 1
  have hs_le : s ≤ P.m := by
    have := P.halfM_le_m
    dsimp only [s]
    split_ifs <;> omega
  obtain ⟨I, _, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin P.m)))
    (by simpa using hs_le)
  let U := I.biUnion T.A ∪ c
  have hdisj : Disjoint (I.biUnion T.A) c := by
    rw [Finset.disjoint_biUnion_left]
    exact fun i _ => (T.hAC_disj i).mono_right hc_sub
  have hU_card : U.card = P.t := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_biUnion (fun i _ j _ hij => T.hA_disj hij)]
    simp only [T.hA_card, Finset.sum_const, smul_eq_mul, hI, RothvossParams.t_eq]
    have h1 := P.one_le_halfM
    have hk := P.hk_ge
    rcases hc_card with h3 | hk'
    · simp only [s, h3, ↓reduceIte, RothvossParams.halfM_eq]
    · have hne : P.k ≠ 3 := by omega
      simp only [s, hk', hne, ↓reduceIte, RothvossParams.halfM_eq]
      have hsub : ((P.m + 1) / 2 - 1) * (P.k - 3) + (P.k - 3) = ((P.m + 1) / 2) * (P.k - 3) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by simpa using h1)]
      omega
  refine ⟨U, mem_uallExtEx_iff.2 ⟨mem_uallRespect_iff.2 ⟨hU_card, ?_, ?_⟩, ?_⟩⟩
  · intro v hv
    rcases Finset.mem_union.1 hv with hA | hc
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hA
      exact Finset.mem_union_left _ (T.mem_unionA_iff.2 ⟨i, hi⟩)
    · exact Finset.mem_union_right _ (hc_sub hc)
  · intro i
    by_cases hi : i ∈ I
    · exact .inr fun v hv => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, hi, hv⟩)
    · left
      refine Finset.disjoint_left.2 fun v hvU hvA => ?_
      rcases Finset.mem_union.1 hvU with hIA | hvc
      · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hIA
        exact Finset.disjoint_left.1 (T.hA_disj fun (h : j = i) => hi (h ▸ hj)) hvj hvA
      · exact Finset.disjoint_left.1 (T.hAC_disj i) hvA (hc_sub hvc)
  · ext v
    simp only [U, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
    refine ⟨fun ⟨hv, hvC⟩ => hv.resolve_left fun ⟨i, _, hvi⟩ =>
      Finset.disjoint_left.1 (T.hAC_disj i) hvi hvC, fun hvc => ⟨.inr hvc, hc_sub hvc⟩⟩

/-- For a `k`-matching `F ⊆ C × D`, `V(F) ∩ C = C`. -/
theorem incidentVertices_inter_C_eq_C_of_card_k {T : RothvossPartition P}
    {F : Finset (CompleteEdge (Fin P.n))} (hF : F ∈ bipartiteMatchings T.C T.D P.k) :
    incidentVertices F ∩ T.C = T.C :=
  Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (by rw [(card_incidentVertices_inter_bipartite T.hCD_disj hF).1, T.hC_card])

/-- For a `k`-matching `F ⊆ C × D`, `mallExtEx T F = mallExt T F` (Rothvoss, Section 3.2, p. 11). -/
theorem mallExtEx_eq_mallExt_of_card_k {T : RothvossPartition P}
    {F : Finset (CompleteEdge (Fin P.n))} (hF : F ∈ bipartiteMatchings T.C T.D P.k) :
    mallExtEx T F = mallExt T F := by
  obtain ⟨_, hFbip, _⟩ := mem_bipartiteMatchings_iff.1 hF
  have hVC := incidentVertices_inter_C_eq_C_of_card_k hF
  ext M
  simp only [mem_mallExtEx_iff, mem_mallExt_iff]
  refine and_congr_right fun hM => ⟨fun h => h ▸ Finset.inter_subset_left, fun hFM => ?_⟩
  ext e
  simp only [Finset.mem_inter]
  refine ⟨fun ⟨heM, hbip⟩ => ?_, fun heF => ⟨hFM heF, hFbip heF⟩⟩
  obtain ⟨u, huC, v, _, hval⟩ := mem_bipartiteEdges_iff.1 hbip
  obtain ⟨e', he'F, hue'⟩ := mem_incidentVertices_iff.1 (Finset.mem_inter.1 (hVC.symm ▸ huC)).1
  have heq : e = e' := (mem_mallRespect_iff.1 hM).1.isMatching.eq_of_mem heM (hFM he'F)
    (hval ▸ Sym2.mem_mk_left u v) hue'
  exact heq ▸ he'F

/-- `uallExtEx T T.C = uallExt T T.C`. -/
theorem uallExtEx_C_eq_uallExt_C (T : RothvossPartition P) :
    uallExtEx T T.C = uallExt T T.C := by
  ext U
  simp only [mem_uallExtEx_iff, mem_uallExt_iff, Finset.inter_eq_right]

/-- Conditional matching probability `p_{M, T}(H) = Pr_{M ~ M_all(T)}[M ∈ ℳ | H ⊆ M]`. -/
noncomputable def pM (R : MatchingRectangle P) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : ℝ :=
  (((mallExt T H).filter (· ∈ R.matchings)).card : ℝ) / ((mallExt T H).card : ℝ)

/-- Exclusive conditional matching probability
`p_{M, T}^{ex}(H) = Pr_{M ~ M_all(T)}[M ∈ ℳ | M ∩ (C × D) = H]`. -/
noncomputable def pMEx (R : MatchingRectangle P) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : ℝ :=
  (((mallExtEx T H).filter (· ∈ R.matchings)).card : ℝ) / ((mallExtEx T H).card : ℝ)

/-- Conditional cut probability `p_{U, T}(c) = Pr_{U ~ U_all(T)}[U ∈ 𝒰 | c ⊆ U]`. -/
noncomputable def pU (R : MatchingRectangle P) (T : RothvossPartition P)
    (c : Finset (Fin P.n)) : ℝ :=
  (((uallExt T c).filter (· ∈ R.cuts)).card : ℝ) / ((uallExt T c).card : ℝ)

/-- Exclusive conditional cut probability
`p_{U, T}^{ex}(c) = Pr_{U ~ U_all(T)}[U ∈ 𝒰 | U ∩ C = c]`. -/
noncomputable def pUEx (R : MatchingRectangle P) (T : RothvossPartition P)
    (c : Finset (Fin P.n)) : ℝ :=
  (((uallExtEx T c).filter (· ∈ R.cuts)).card : ℝ) / ((uallExtEx T c).card : ℝ)

/-- Unfolding formula for `pM R T H`. -/
theorem pM_eq (R : MatchingRectangle P) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) :
    pM R T H = (((mallExt T H).filter (· ∈ R.matchings)).card : ℝ) / ((mallExt T H).card : ℝ) := by
  rfl

/-- Unfolding formula for `pMEx R T H`. -/
theorem pMEx_eq (R : MatchingRectangle P) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) :
    pMEx R T H =
      (((mallExtEx T H).filter (· ∈ R.matchings)).card : ℝ) / ((mallExtEx T H).card : ℝ) := by
  rfl

/-- Unfolding formula for `pU R T c`. -/
theorem pU_eq (R : MatchingRectangle P) (T : RothvossPartition P) (c : Finset (Fin P.n)) :
    pU R T c = (((uallExt T c).filter (· ∈ R.cuts)).card : ℝ) / ((uallExt T c).card : ℝ) := by
  rfl

/-- Unfolding formula for `pUEx R T c`. -/
theorem pUEx_eq (R : MatchingRectangle P) (T : RothvossPartition P) (c : Finset (Fin P.n)) :
    pUEx R T c =
      (((uallExtEx T c).filter (· ∈ R.cuts)).card : ℝ) / ((uallExtEx T c).card : ℝ) := by
  rfl

/-- `0 ≤ pM R T H`. -/
theorem pM_nonneg (R : MatchingRectangle P) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : 0 ≤ pM R T H := by
  unfold pM
  positivity

/-- `pM R T H ≤ 1`. -/
theorem pM_le_one (R : MatchingRectangle P) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : pM R T H ≤ 1 := card_div_le_one _ _

/-- `0 ≤ pMEx R T H`. -/
theorem pMEx_nonneg (R : MatchingRectangle P) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : 0 ≤ pMEx R T H := by
  unfold pMEx
  positivity

/-- `pMEx R T H ≤ 1`. -/
theorem pMEx_le_one (R : MatchingRectangle P) (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) : pMEx R T H ≤ 1 := card_div_le_one _ _

/-- `0 ≤ pU R T c`. -/
theorem pU_nonneg (R : MatchingRectangle P) (T : RothvossPartition P)
    (c : Finset (Fin P.n)) : 0 ≤ pU R T c := by
  unfold pU
  positivity

/-- `pU R T c ≤ 1`. -/
theorem pU_le_one (R : MatchingRectangle P) (T : RothvossPartition P)
    (c : Finset (Fin P.n)) : pU R T c ≤ 1 := card_div_le_one _ _

/-- `0 ≤ pUEx R T c`. -/
theorem pUEx_nonneg (R : MatchingRectangle P) (T : RothvossPartition P)
    (c : Finset (Fin P.n)) : 0 ≤ pUEx R T c := by
  unfold pUEx
  positivity

/-- `pUEx R T c ≤ 1`. -/
theorem pUEx_le_one (R : MatchingRectangle P) (T : RothvossPartition P)
    (c : Finset (Fin P.n)) : pUEx R T c ≤ 1 := card_div_le_one _ _

/-- For a `k`-matching `F ⊆ C × D`, `pMEx R T F = pM R T F`. -/
theorem pMEx_eq_pM_of_card_k (R : MatchingRectangle P) {T : RothvossPartition P}
    {F : Finset (CompleteEdge (Fin P.n))} (hF : F ∈ bipartiteMatchings T.C T.D P.k) :
    pMEx R T F = pM R T F := by
  simp [pMEx, pM, mallExtEx_eq_mallExt_of_card_k hF]

/-- `pUEx R T T.C = pU R T T.C`. -/
theorem pUEx_C_eq_pU_C (R : MatchingRectangle P) (T : RothvossPartition P) :
    pUEx R T T.C = pU R T T.C := by
  simp [pUEx, pU, uallExtEx_C_eq_uallExt_C]

/-- Positivity of `pM R T H` yields a witness `M ∈ mallExt T H` with `M ∈ R.matchings`. -/
theorem exists_mem_of_pM_pos {R : MatchingRectangle P} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} (h : 0 < pM R T H) :
    ∃ M ∈ mallExt T H, M ∈ R.matchings :=
  exists_mem_filter_of_card_div_pos h

/-- Positivity of `pMEx R T H` yields a witness `M ∈ mallExtEx T H` with `M ∈ R.matchings`. -/
theorem exists_mem_of_pMEx_pos {R : MatchingRectangle P} {T : RothvossPartition P}
    {H : Finset (CompleteEdge (Fin P.n))} (h : 0 < pMEx R T H) :
    ∃ M ∈ mallExtEx T H, M ∈ R.matchings :=
  exists_mem_filter_of_card_div_pos h

/-- Positivity of `pU R T c` yields a witness `U ∈ uallExt T c` with `U ∈ R.cuts`. -/
theorem exists_mem_of_pU_pos {R : MatchingRectangle P} {T : RothvossPartition P}
    {c : Finset (Fin P.n)} (h : 0 < pU R T c) :
    ∃ U ∈ uallExt T c, U ∈ R.cuts :=
  exists_mem_filter_of_card_div_pos h

/-- Positivity of `pUEx R T c` yields a witness `U ∈ uallExtEx T c` with `U ∈ R.cuts`. -/
theorem exists_mem_of_pUEx_pos {R : MatchingRectangle P} {T : RothvossPartition P}
    {c : Finset (Fin P.n)} (h : 0 < pUEx R T c) :
    ∃ U ∈ uallExtEx T c, U ∈ R.cuts :=
  exists_mem_filter_of_card_div_pos h

open scoped Classical in
/-- Compatible partitions `P(U, M)` for `(U, M) ∈ QSet P ℓ` (Rothvoss, Section 3.6, p. 16). -/
noncomputable def compatiblePartitions (P : RothvossParams) (U : Finset (Fin P.n))
    (M : Finset (CompleteEdge (Fin P.n))) : Finset (RothvossPartition P) :=
  Finset.univ.filter fun T =>
    U ∈ UallRespect T ∧ M ∈ MallRespect T ∧
      U ∩ T.C = incidentVertices (M ∩ cutEdges U) ∩ T.C ∧
      M ∩ bipartiteEdges T.C T.D = M ∩ cutEdges U

/-- Membership characterization for `compatiblePartitions P U M`. -/
@[simp, scoped grind =]
theorem mem_compatiblePartitions_iff {U : Finset (Fin P.n)}
    {M : Finset (CompleteEdge (Fin P.n))} {T : RothvossPartition P} :
    T ∈ compatiblePartitions P U M ↔
      U ∈ UallRespect T ∧ M ∈ MallRespect T ∧
        U ∩ T.C = incidentVertices (M ∩ cutEdges U) ∩ T.C ∧
        M ∩ bipartiteEdges T.C T.D = M ∩ cutEdges U := by
  classical simp [compatiblePartitions]

private theorem card_rem_blockTag_fiber (T : RothvossPartition P)
    (H : Finset (CompleteEdge (Fin P.n))) (c : Fin P.m ⊕ Bool ⊕ Fin P.m) :
    Fintype.card {v : {v : Fin P.n // v ∉ incidentVertices H} // blockTag T v.val = c} =
      (block T c \ incidentVertices H).card := by
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_) (fun _ _ _ _ h => Subtype.ext h)
    (fun v hv => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_sdiff.2 ⟨(blockTag_eq_iff T _ c).1 hv, v.prop⟩
  · obtain ⟨hvB, hvH⟩ := Finset.mem_sdiff.1 hv
    exact ⟨⟨v, hvH⟩, by simp [(blockTag_eq_iff T v c).2 hvB], rfl⟩

private theorem partition_map_eq_of_blockTag (σ : Equiv.Perm (Fin P.n))
    {T₁ T₂ : RothvossPartition P} (hσ : ∀ v, blockTag T₂ (σ v) = blockTag T₁ v) :
    T₁.map σ = T₂ := by
  have hblk (c : Fin P.m ⊕ Bool ⊕ Fin P.m) : (block T₁ c).map σ.toEmbedding = block T₂ c :=
    finset_map_eq_of_mem_iff σ _ _ fun v => by
      rw [← blockTag_eq_iff T₂, ← blockTag_eq_iff T₁, hσ]
  refine RothvossPartition.ext (funext fun i => ?_) ?_ ?_ (funext fun i => ?_)
  · rw [T₁.A_map]
    exact hblk (.inl i)
  · rw [T₁.C_map]
    exact hblk (.inr (.inl false))
  · rw [T₁.D_map]
    exact hblk (.inr (.inl true))
  · rw [T₁.B_map]
    exact hblk (.inr (.inr i))

/-- `Equiv.Perm (Fin P.n)` acts transitively on `RothvossPartition P` together with any bipartite
`ℓ`-matching `H ∈ bipartiteMatchings T.C T.D ℓ`. -/
theorem exists_perm_partition_bipartiteMatching {T₁ T₂ : RothvossPartition P} {ℓ : ℕ}
    {H₁ H₂ : Finset (CompleteEdge (Fin P.n))}
    (h₁ : H₁ ∈ bipartiteMatchings T₁.C T₁.D ℓ) (h₂ : H₂ ∈ bipartiteMatchings T₂.C T₂.D ℓ) :
    ∃ σ : Equiv.Perm (Fin P.n), T₁.map σ = T₂ ∧ mapEdges σ H₁ = H₂ := by
  obtain ⟨hH₁m, hH₁bip, hH₁c⟩ := mem_bipartiteMatchings_iff.1 h₁
  obtain ⟨hH₂m, hH₂bip, hH₂c⟩ := mem_bipartiteMatchings_iff.1 h₂
  let fH : {e // e ∈ H₁} ≃ {e // e ∈ H₂} := Fintype.equivOfCardEq (by simp [hH₁c, hH₂c])
  obtain ⟨eVH, heC, heEdge⟩ := matchingVertexEquiv hH₁m hH₂m T₁.C T₂.C fH fun e b => by
    have hc1 := bipartiteEdges_subset_cutEdges T₁.hCD_disj (hH₁bip e.prop)
    have hc2 := bipartiteEdges_subset_cutEdges T₂.hCD_disj (hH₂bip (fH e).prop)
    rw [card_vertex_mem_fiber, card_vertex_mem_fiber]
    simp [edgeKind, hc1, hc2]
  obtain ⟨eRem, heRem⟩ := equivOfTagCardEq
    (fun v : {v : Fin P.n // v ∉ incidentVertices H₁} => blockTag T₁ v.val)
    (fun v : {v : Fin P.n // v ∉ incidentVertices H₂} => blockTag T₂ v.val)
    fun c => by
      rw [card_rem_blockTag_fiber T₁ H₁ c, card_rem_blockTag_fiber T₂ H₂ c,
        card_block_sdiff_bipartite T₁ h₁ c, card_block_sdiff_bipartite T₂ h₂ c]
  let σ : Equiv.Perm (Fin P.n) :=
    (Equiv.sumCompl (· ∈ incidentVertices H₁)).symm.trans <|
      (Equiv.sumCongr eVH eRem).trans (Equiv.sumCompl (· ∈ incidentVertices H₂))
  refine ⟨σ, partition_map_eq_of_blockTag σ fun v => ?_,
    mapEdges_eq_of_edge_bijection σ fH fun e w hw => ?_⟩
  · by_cases hv : v ∈ incidentVertices H₁
    · have hσv : σ v = (eVH ⟨v, hv⟩).val := by simp [σ, Equiv.sumCompl_symm_apply_of_pos hv]
      have h1CD : v ∈ T₁.C ∪ T₁.D := by
        obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 hv
        exact mem_internalEdges_iff.1
          (bipartiteEdges_subset_internalEdges_union _ _ (hH₁bip he)) v hve
      have h2CD : σ v ∈ T₂.C ∪ T₂.D := by
        obtain ⟨e, he, hve⟩ := mem_incidentVertices_iff.1 (hσv ▸ (eVH ⟨v, hv⟩).prop)
        exact mem_internalEdges_iff.1
          (bipartiteEdges_subset_internalEdges_union _ _ (hH₂bip he)) _ hve
      have hC_iff : σ v ∈ T₂.C ↔ v ∈ T₁.C := hσv ▸ heC ⟨v, hv⟩
      rcases Finset.mem_union.1 h1CD with hC1 | hD1
      · rw [(blockTag_eq_iff T₁ v (.inr (.inl false))).2 hC1,
          (blockTag_eq_iff T₂ (σ v) (.inr (.inl false))).2 (hC_iff.2 hC1)]
      · have hD2 : σ v ∈ T₂.D := (Finset.mem_union.1 h2CD).resolve_left fun h =>
          Finset.disjoint_right.1 T₁.hCD_disj hD1 (hC_iff.1 h)
        rw [(blockTag_eq_iff T₁ v (.inr (.inl true))).2 hD1,
          (blockTag_eq_iff T₂ (σ v) (.inr (.inl true))).2 hD2]
    · have hσv : σ v = (eRem ⟨v, hv⟩).val := by simp [σ, Equiv.sumCompl_symm_apply_of_neg hv]
      rw [hσv]
      exact heRem ⟨v, hv⟩
  · have hwH : w ∈ incidentVertices H₁ := mem_incidentVertices_iff.2 ⟨e.val, e.prop, hw⟩
    have hσw : σ w = (eVH ⟨w, hwH⟩).val := by simp [σ, Equiv.sumCompl_symm_apply_of_pos hwH]
    rw [hσw]
    exact heEdge e w hw

/-- `Equiv.Perm (Fin P.n)` acts transitively on `RothvossPartition P`. -/
theorem exists_perm_partition (T₁ T₂ : RothvossPartition P) :
    ∃ σ : Equiv.Perm (Fin P.n), T₁.map σ = T₂ := by
  have h1 : (∅ : Finset (CompleteEdge (Fin P.n))) ∈ bipartiteMatchings T₁.C T₁.D 0 := by simp
  have h2 : (∅ : Finset (CompleteEdge (Fin P.n))) ∈ bipartiteMatchings T₂.C T₂.D 0 := by simp
  obtain ⟨σ, hT, _⟩ := exists_perm_partition_bipartiteMatching h1 h2
  exact ⟨σ, hT⟩

private def mapEdgesEquiv (σ : Equiv.Perm (Fin P.n)) :
    Finset (CompleteEdge (Fin P.n)) ≃ Finset (CompleteEdge (Fin P.n)) where
  toFun := mapEdges σ
  invFun := mapEdges σ.symm
  left_inv := mapEdges_symm_mapEdges σ
  right_inv := mapEdges_mapEdges_symm σ

private theorem map_mallRespect (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P)
    (M : Finset (CompleteEdge (Fin P.n))) :
    mapEdges σ M ∈ MallRespect (T.map σ) ↔ M ∈ MallRespect T := by
  simp only [mem_mallRespect_iff, isPerfectMatching_mapEdges_iff, RothvossPartition.edges_map,
    mapEdges_subset_iff]

private theorem map_uallRespect (σ : Equiv.Perm (Fin P.n)) (T : RothvossPartition P)
    (U : Finset (Fin P.n)) :
    U.map σ.toEmbedding ∈ UallRespect (T.map σ) ↔ U ∈ UallRespect T := by
  rw [mem_uallRespect_iff, mem_uallRespect_iff, RothvossPartition.unionA_map]
  simp only [RothvossPartition.A_map, RothvossPartition.C_map, Finset.card_map, ← Finset.map_union,
    Finset.map_subset_map, Finset.disjoint_map]

/-- `|bipartiteMatchings T.C T.D ℓ|` is independent of `T`. -/
theorem card_bipartiteMatchings_const (T₁ T₂ : RothvossPartition P) (ℓ : ℕ) :
    (bipartiteMatchings T₁.C T₁.D ℓ).card = (bipartiteMatchings T₂.C T₂.D ℓ).card := by
  obtain ⟨σ, rfl⟩ := exists_perm_partition T₁ T₂
  exact Finset.card_equiv (mapEdgesEquiv σ) fun H => by
    simp only [mapEdgesEquiv, Equiv.coe_fn_mk, mem_bipartiteMatchings_iff, isMatching_mapEdges_iff,
      card_mapEdges, RothvossPartition.C_map, RothvossPartition.D_map, ← mapEdges_bipartiteEdges,
      mapEdges_subset_iff]

/-- `|mallExtEx T H|` is constant across all `T` and `H ∈ bipartiteMatchings T.C T.D ℓ`. -/
theorem card_mallExtEx_const {T₁ T₂ : RothvossPartition P} {ℓ : ℕ}
    {H₁ H₂ : Finset (CompleteEdge (Fin P.n))}
    (h₁ : H₁ ∈ bipartiteMatchings T₁.C T₁.D ℓ) (h₂ : H₂ ∈ bipartiteMatchings T₂.C T₂.D ℓ) :
    (mallExtEx T₁ H₁).card = (mallExtEx T₂ H₂).card := by
  obtain ⟨σ, rfl, rfl⟩ := exists_perm_partition_bipartiteMatching h₁ h₂
  exact Finset.card_equiv (mapEdgesEquiv σ) fun M => by
    change M ∈ mallExtEx T₁ H₁ ↔ mapEdges σ M ∈ mallExtEx (T₁.map σ) (mapEdges σ H₁)
    rw [mem_mallExtEx_iff, mem_mallExtEx_iff, map_mallRespect]
    simp only [RothvossPartition.C_map, RothvossPartition.D_map, ← mapEdges_bipartiteEdges,
      ← mapEdges_inter, (mapEdges_injective σ).eq_iff]

/-- `|uallExtEx T (V(H) ∩ C)|` is constant across all `T` and `H ∈ bipartiteMatchings T.C T.D ℓ`. -/
theorem card_uallExtEx_const {T₁ T₂ : RothvossPartition P} {ℓ : ℕ}
    {H₁ H₂ : Finset (CompleteEdge (Fin P.n))}
    (h₁ : H₁ ∈ bipartiteMatchings T₁.C T₁.D ℓ) (h₂ : H₂ ∈ bipartiteMatchings T₂.C T₂.D ℓ) :
    (uallExtEx T₁ (incidentVertices H₁ ∩ T₁.C)).card =
      (uallExtEx T₂ (incidentVertices H₂ ∩ T₂.C)).card := by
  obtain ⟨σ, rfl, rfl⟩ := exists_perm_partition_bipartiteMatching h₁ h₂
  exact Finset.card_equiv (Equiv.finsetCongr σ) fun U => by
    change U ∈ uallExtEx T₁ _ ↔
      U.map σ.toEmbedding ∈ uallExtEx (T₁.map σ) (incidentVertices (mapEdges σ H₁) ∩ (T₁.map σ).C)
    rw [mem_uallExtEx_iff, mem_uallExtEx_iff, map_uallRespect]
    simp only [RothvossPartition.C_map, incidentVertices_mapEdges, ← Finset.map_inter,
      (Finset.map_injective σ.toEmbedding).eq_iff]

/-- `|compatiblePartitions P U M|` is constant across all `(U, M) ∈ QSet P ℓ`
(Rothvoss, Section 3.6, p. 16). -/
theorem card_compatiblePartitions_const {ℓ : ℕ}
    {p₁ p₂ : Finset (Fin P.n) × Finset (CompleteEdge (Fin P.n))}
    (h₁ : p₁ ∈ QSet P ℓ) (h₂ : p₂ ∈ QSet P ℓ) :
    (compatiblePartitions P p₁.1 p₁.2).card = (compatiblePartitions P p₂.1 p₂.2).card := by
  obtain ⟨σ, hU, hM⟩ := exists_perm_qSet h₁ h₂
  exact Finset.card_equiv (RothvossPartition.mapEquiv σ) fun T => by
    rw [RothvossPartition.mapEquiv_apply, ← hU, ← hM, mem_compatiblePartitions_iff,
      mem_compatiblePartitions_iff, map_uallRespect, map_mallRespect]
    simp only [RothvossPartition.C_map, RothvossPartition.D_map, ← mapEdges_cutEdges,
      ← mapEdges_bipartiteEdges, ← mapEdges_inter, incidentVertices_mapEdges, ← Finset.map_inter,
      (Finset.map_injective σ.toEmbedding).eq_iff, (mapEdges_injective σ).eq_iff]

/-- Uniform average over all ordered Rothvoss partitions `T : RothvossPartition P`. -/
noncomputable def avgPartition (P : RothvossParams) (f : RothvossPartition P → ℝ) : ℝ :=
  (∑ T : RothvossPartition P, f T) / (Fintype.card (RothvossPartition P) : ℝ)

/-- Uniform average over all bipartite `ℓ`-matchings `H ⊆ T.C × T.D`. -/
noncomputable def avgBipartiteMatching (T : RothvossPartition P) (ℓ : ℕ)
    (f : Finset (CompleteEdge (Fin P.n)) → ℝ) : ℝ :=
  (∑ H ∈ bipartiteMatchings T.C T.D ℓ, f H) / ((bipartiteMatchings T.C T.D ℓ).card : ℝ)

/-- Unfolding formula for `avgPartition P f`. -/
theorem avgPartition_eq (P : RothvossParams) (f : RothvossPartition P → ℝ) :
    avgPartition P f =
      (∑ T : RothvossPartition P, f T) / (Fintype.card (RothvossPartition P) : ℝ) := by rfl

/-- Unfolding formula for `avgBipartiteMatching T ℓ f`. -/
theorem avgBipartiteMatching_eq (T : RothvossPartition P) (ℓ : ℕ)
    (f : Finset (CompleteEdge (Fin P.n)) → ℝ) :
    avgBipartiteMatching T ℓ f =
      (∑ H ∈ bipartiteMatchings T.C T.D ℓ, f H) / ((bipartiteMatchings T.C T.D ℓ).card : ℝ) := by
  rfl

/-- Constant-function evaluation of `avgPartition`. -/
theorem avgPartition_const (P : RothvossParams) (c : ℝ) :
    avgPartition P (fun _ => c) = c := by
  have hne : (Fintype.card (RothvossPartition P) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  rw [avgPartition_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

/-- Additivity of `avgPartition`. -/
theorem avgPartition_add (P : RothvossParams) (f g : RothvossPartition P → ℝ) :
    avgPartition P (fun T => f T + g T) = avgPartition P f + avgPartition P g := by
  rw [avgPartition_eq, avgPartition_eq, avgPartition_eq, Finset.sum_add_distrib, add_div]

/-- Scalar multiplication of `avgPartition`. -/
theorem avgPartition_const_mul (P : RothvossParams) (c : ℝ) (f : RothvossPartition P → ℝ) :
    avgPartition P (fun T => c * f T) = c * avgPartition P f := by
  rw [avgPartition_eq, avgPartition_eq, ← Finset.mul_sum, mul_div_assoc]

/-- Monotonicity of `avgPartition`. -/
theorem avgPartition_mono {P : RothvossParams} {f g : RothvossPartition P → ℝ}
    (h : ∀ T, f T ≤ g T) : avgPartition P f ≤ avgPartition P g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun T _ => h T) (Nat.cast_nonneg _)

/-- Constant-function evaluation of `avgBipartiteMatching` on a nonempty matching family. -/
theorem avgBipartiteMatching_const {T : RothvossPartition P} {ℓ : ℕ}
    (hne : (bipartiteMatchings T.C T.D ℓ).Nonempty) (c : ℝ) :
    avgBipartiteMatching T ℓ (fun _ => c) = c := by
  have hpos : ((bipartiteMatchings T.C T.D ℓ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 hne.card_pos.ne'
  rw [avgBipartiteMatching_eq, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

/-- Additivity of `avgBipartiteMatching`. -/
theorem avgBipartiteMatching_add (T : RothvossPartition P) (ℓ : ℕ)
    (f g : Finset (CompleteEdge (Fin P.n)) → ℝ) :
    avgBipartiteMatching T ℓ (fun H => f H + g H) =
      avgBipartiteMatching T ℓ f + avgBipartiteMatching T ℓ g := by
  rw [avgBipartiteMatching_eq, avgBipartiteMatching_eq, avgBipartiteMatching_eq,
    Finset.sum_add_distrib, add_div]

/-- Scalar multiplication of `avgBipartiteMatching`. -/
theorem avgBipartiteMatching_const_mul (T : RothvossPartition P) (ℓ : ℕ) (c : ℝ)
    (f : Finset (CompleteEdge (Fin P.n)) → ℝ) :
    avgBipartiteMatching T ℓ (fun H => c * f H) = c * avgBipartiteMatching T ℓ f := by
  rw [avgBipartiteMatching_eq, avgBipartiteMatching_eq, ← Finset.mul_sum, mul_div_assoc]

/-- Monotonicity of `avgBipartiteMatching`. -/
theorem avgBipartiteMatching_mono {T : RothvossPartition P} {ℓ : ℕ}
    {f g : Finset (CompleteEdge (Fin P.n)) → ℝ}
    (h : ∀ H ∈ bipartiteMatchings T.C T.D ℓ, f H ≤ g H) :
    avgBipartiteMatching T ℓ f ≤ avgBipartiteMatching T ℓ g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

private theorem sum_quadruples_eq_sum_qSet {M : Type*} [AddCommMonoid M] {ℓ : ℕ}
    (g : RothvossPartition P → Finset (Fin P.n) → Finset (CompleteEdge (Fin P.n)) → M) :
    ∑ T : RothvossPartition P, ∑ H ∈ bipartiteMatchings T.C T.D ℓ,
        ∑ U ∈ uallExtEx T (incidentVertices H ∩ T.C), ∑ M ∈ mallExtEx T H, g T U M =
      ∑ p ∈ QSet P ℓ, ∑ T ∈ compatiblePartitions P p.1 p.2, g T p.1 p.2 := by
  have hLHS :
      (∑ T : RothvossPartition P, ∑ H ∈ bipartiteMatchings T.C T.D ℓ,
        ∑ U ∈ uallExtEx T (incidentVertices H ∩ T.C), ∑ M ∈ mallExtEx T H, g T U M) =
      ∑ T : RothvossPartition P, ∑ p ∈ (QSet P ℓ).filter (fun p =>
          T ∈ compatiblePartitions P p.1 p.2), g T p.1 p.2 := by
    refine Finset.sum_congr rfl fun T _ => ?_
    have hinner :
        (∑ H ∈ bipartiteMatchings T.C T.D ℓ,
          ∑ U ∈ uallExtEx T (incidentVertices H ∩ T.C), ∑ M ∈ mallExtEx T H, g T U M) =
        ∑ H ∈ bipartiteMatchings T.C T.D ℓ,
          ∑ p ∈ uallExtEx T (incidentVertices H ∩ T.C) ×ˢ mallExtEx T H, g T p.1 p.2 :=
      Finset.sum_congr rfl fun H _ =>
        (Finset.sum_product (s := uallExtEx T (incidentVertices H ∩ T.C)) (t := mallExtEx T H)
          (f := fun p => g T p.1 p.2)).symm
    rw [hinner, Finset.sum_sigma' (bipartiteMatchings T.C T.D ℓ)
      (fun H => uallExtEx T (incidentVertices H ∩ T.C) ×ˢ mallExtEx T H)
      (fun _ p => g T p.1 p.2)]
    refine Finset.sum_bij (fun x _ => x.2) (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      (fun p hp => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_sigma, Finset.mem_product, mem_uallExtEx_iff, mem_mallExtEx_iff] at hx
      obtain ⟨hH, ⟨hUR, hUC⟩, ⟨hMR, hMbip⟩⟩ := hx
      have hcut : x.2.2 ∩ cutEdges x.2.1 = x.1 :=
        inter_cutEdges_eq_of_bipartite hMR hUR (mem_bipartiteMatchings_iff.1 hH).2.1
          (hMbip ▸ Finset.inter_subset_left) hUC
      exact Finset.mem_filter.2 ⟨mem_qSet_iff.2 ⟨mem_uall_iff.2 (mem_uallRespect_iff.1 hUR).1,
        mem_mall_iff.2 (mem_mallRespect_iff.1 hMR).1,
        by rw [hcut, (mem_bipartiteMatchings_iff.1 hH).2.2]⟩,
        mem_compatiblePartitions_iff.2 ⟨hUR, hMR, by rw [hcut, hUC], by rw [hcut, hMbip]⟩⟩
    · simp only [Finset.mem_sigma, Finset.mem_product, mem_uallExtEx_iff,
        mem_mallExtEx_iff] at hx₁ hx₂
      have h1 : x₁.2.2 ∩ cutEdges x₁.2.1 = x₁.1 :=
        inter_cutEdges_eq_of_bipartite hx₁.2.2.1 hx₁.2.1.1 (mem_bipartiteMatchings_iff.1 hx₁.1).2.1
          (hx₁.2.2.2 ▸ Finset.inter_subset_left) hx₁.2.1.2
      have h2 : x₂.2.2 ∩ cutEdges x₂.2.1 = x₂.1 :=
        inter_cutEdges_eq_of_bipartite hx₂.2.2.1 hx₂.2.1.1 (mem_bipartiteMatchings_iff.1 hx₂.1).2.1
          (hx₂.2.2.2 ▸ Finset.inter_subset_left) hx₂.2.1.2
      exact Sigma.ext (by rw [← h1, ← h2, heq]) (by simp [heq])
    · obtain ⟨hpQ, hpC⟩ := Finset.mem_filter.1 hp
      obtain ⟨_, hM, hcard⟩ := mem_qSet_iff.1 hpQ
      obtain ⟨hUR, hMR, hUC, hMbip⟩ := mem_compatiblePartitions_iff.1 hpC
      refine ⟨⟨p.2 ∩ cutEdges p.1, p⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_product, mem_uallExtEx_iff, mem_mallExtEx_iff]
      exact ⟨mem_bipartiteMatchings_iff.2
        ⟨(mem_mall_iff.1 hM).isMatching.subset Finset.inter_subset_left,
          hMbip ▸ Finset.inter_subset_right, hcard⟩, ⟨hUR, hUC⟩, ⟨hMR, hMbip⟩⟩
  calc _ = ∑ T : RothvossPartition P, ∑ p ∈ QSet P ℓ,
          if T ∈ compatiblePartitions P p.1 p.2 then g T p.1 p.2 else 0 := by
        rw [hLHS]
        exact Finset.sum_congr rfl fun T _ => Finset.sum_filter _ _
    _ = ∑ p ∈ QSet P ℓ, ∑ T : RothvossPartition P,
          if T ∈ compatiblePartitions P p.1 p.2 then g T p.1 p.2 else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun p _ => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem exists_default_bipartiteMatching {ℓ : ℕ} (hℓ : ℓ = 3 ∨ ℓ = P.k) :
    Odd ℓ ∧ ℓ ≤ P.k ∧
      (bipartiteMatchings (RothvossPartition.defaultPartition P).C
        (RothvossPartition.defaultPartition P).D ℓ).Nonempty := by
  have hℓ_odd : Odd ℓ := hℓ.elim (fun h => h ▸ ⟨1, rfl⟩) (fun h => h ▸ P.hk_odd)
  have hℓ_le : ℓ ≤ P.k := hℓ.elim (fun h => h ▸ le_trans (by decide) P.hk_ge) (fun h => h.le)
  let T₀ := RothvossPartition.defaultPartition P
  exact ⟨hℓ_odd, hℓ_le,
    bipartiteMatchings_nonempty T₀.hCD_disj (T₀.hC_card ▸ hℓ_le) (T₀.hD_card ▸ hℓ_le)⟩

/-- For `ℓ ∈ {3, P.k}` and `(U, M) ∈ QSet P ℓ`, `compatiblePartitions P U M` is nonempty. -/
theorem compatiblePartitions_nonempty {ℓ : ℕ} (hℓ : ℓ = 3 ∨ ℓ = P.k)
    {U : Finset (Fin P.n)} {M : Finset (CompleteEdge (Fin P.n))} (hp : (U, M) ∈ QSet P ℓ) :
    (compatiblePartitions P U M).Nonempty := by
  let T₀ := RothvossPartition.defaultPartition P
  obtain ⟨hℓ_odd, _, H₀, hH₀⟩ := exists_default_bipartiteMatching (P := P) hℓ
  obtain ⟨M₀, hM₀⟩ := mallExtEx_nonempty hℓ_odd hH₀
  have hVC₀ := (card_incidentVertices_inter_bipartite T₀.hCD_disj hH₀).1
  obtain ⟨U₀, hU₀⟩ := uallExtEx_nonempty Finset.inter_subset_right
    (hℓ.imp (fun h => hVC₀.trans h) (fun h => hVC₀.trans h))
  obtain ⟨hUR₀, hUC₀⟩ := mem_uallExtEx_iff.1 hU₀
  obtain ⟨hMR₀, hMbip₀⟩ := mem_mallExtEx_iff.1 hM₀
  have hcut₀ : M₀ ∩ cutEdges U₀ = H₀ :=
    inter_cutEdges_eq_of_bipartite hMR₀ hUR₀ (mem_bipartiteMatchings_iff.1 hH₀).2.1
      (hMbip₀ ▸ Finset.inter_subset_left) hUC₀
  have hp₀ : (U₀, M₀) ∈ QSet P ℓ := mem_qSet_iff.2
    ⟨mem_uall_iff.2 (mem_uallRespect_iff.1 hUR₀).1,
      mem_mall_iff.2 (mem_mallRespect_iff.1 hMR₀).1,
      by rw [hcut₀, (mem_bipartiteMatchings_iff.1 hH₀).2.2]⟩
  have hT₀ : T₀ ∈ compatiblePartitions P U₀ M₀ := mem_compatiblePartitions_iff.2
    ⟨hUR₀, hMR₀, by rw [hcut₀, hUC₀], by rw [hcut₀, hMbip₀]⟩
  exact Finset.card_pos.1 ((card_compatiblePartitions_const hp₀ hp) ▸ Finset.card_pos.2 ⟨T₀, hT₀⟩)

/-- Exact quadruple-counting identity relating ordered Rothvoss partitions and bipartite
`ℓ`-matchings to `(U, M) ∈ QSet P ℓ` and `compatiblePartitions P U M`. -/
theorem card_quadruples_eq {ℓ : ℕ} {T₀ : RothvossPartition P}
    {H₀ : Finset (CompleteEdge (Fin P.n))} (hH₀ : H₀ ∈ bipartiteMatchings T₀.C T₀.D ℓ)
    {p₀ : Finset (Fin P.n) × Finset (CompleteEdge (Fin P.n))} (hp₀ : p₀ ∈ QSet P ℓ) :
    Fintype.card (RothvossPartition P) * (bipartiteMatchings T₀.C T₀.D ℓ).card *
        (uallExtEx T₀ (incidentVertices H₀ ∩ T₀.C)).card * (mallExtEx T₀ H₀).card =
      (QSet P ℓ).card * (compatiblePartitions P p₀.1 p₀.2).card := by
  have h1 := sum_quadruples_eq_sum_qSet (P := P) (ℓ := ℓ) (fun _ _ _ => (1 : ℕ))
  have hL :
      (∑ T : RothvossPartition P, ∑ H ∈ bipartiteMatchings T.C T.D ℓ,
        ∑ _U ∈ uallExtEx T (incidentVertices H ∩ T.C), ∑ _M ∈ mallExtEx T H, (1 : ℕ)) =
      Fintype.card (RothvossPartition P) * (bipartiteMatchings T₀.C T₀.D ℓ).card *
        (uallExtEx T₀ (incidentVertices H₀ ∩ T₀.C)).card * (mallExtEx T₀ H₀).card := by
    have hT (T : RothvossPartition P) :
        (∑ H ∈ bipartiteMatchings T.C T.D ℓ,
          ∑ _U ∈ uallExtEx T (incidentVertices H ∩ T.C), ∑ _M ∈ mallExtEx T H, (1 : ℕ)) =
        (bipartiteMatchings T₀.C T₀.D ℓ).card *
          ((uallExtEx T₀ (incidentVertices H₀ ∩ T₀.C)).card * (mallExtEx T₀ H₀).card) := by
      have hH : ∀ H ∈ bipartiteMatchings T.C T.D ℓ,
          (∑ _U ∈ uallExtEx T (incidentVertices H ∩ T.C), ∑ _M ∈ mallExtEx T H, (1 : ℕ)) =
          (uallExtEx T₀ (incidentVertices H₀ ∩ T₀.C)).card * (mallExtEx T₀ H₀).card :=
        fun H hH => by simp [card_mallExtEx_const hH hH₀, card_uallExtEx_const hH hH₀]
      rw [Finset.sum_congr rfl hH, Finset.sum_const, smul_eq_mul,
        card_bipartiteMatchings_const T T₀ ℓ]
    rw [Finset.sum_congr rfl fun T _ => hT T, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hR : (∑ p ∈ QSet P ℓ, ∑ _T ∈ compatiblePartitions P p.1 p.2, (1 : ℕ)) =
      (QSet P ℓ).card * (compatiblePartitions P p₀.1 p₀.2).card := by
    have hp : ∀ p ∈ QSet P ℓ, (∑ _T ∈ compatiblePartitions P p.1 p.2, (1 : ℕ)) =
        (compatiblePartitions P p₀.1 p₀.2).card := fun p hp => by
      simp [card_compatiblePartitions_const hp hp₀]
    rw [Finset.sum_congr rfl hp, Finset.sum_const, smul_eq_mul]
  linarith

private theorem sum_ext_weighted_eq (R : MatchingRectangle P)
    (w : RothvossPartition P → Finset (CompleteEdge (Fin P.n)) → ℝ)
    {T : RothvossPartition P} {ℓ : ℕ} {H : Finset (CompleteEdge (Fin P.n))}
    (hH : H ∈ bipartiteMatchings T.C T.D ℓ)
    (hMpos : 0 < (mallExtEx T H).card) (hUpos : 0 < (uallExtEx T (incidentVertices H ∩ T.C)).card) :
    (∑ U ∈ uallExtEx T (incidentVertices H ∩ T.C), ∑ M ∈ mallExtEx T H,
      (if U ∈ R.cuts ∧ M ∈ R.matchings then (1 : ℝ) else 0) * w T (M ∩ cutEdges U)) =
    ((uallExtEx T (incidentVertices H ∩ T.C)).card : ℝ) * ((mallExtEx T H).card : ℝ) *
      (w T H * pMEx R T H * pUEx R T (incidentVertices H ∩ T.C)) := by
  have hMne : ((mallExtEx T H).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hMpos.ne'
  have hUne : ((uallExtEx T (incidentVertices H ∩ T.C)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 hUpos.ne'
  calc _ = ∑ U ∈ uallExtEx T (incidentVertices H ∩ T.C), ∑ M ∈ mallExtEx T H,
          (if U ∈ R.cuts then (1 : ℝ) else 0) * (if M ∈ R.matchings then 1 else 0) * w T H :=
        Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun M hM => by
          rw [inter_cutEdges_eq_of_bipartite (mem_mallExtEx_iff.1 hM).1 (mem_uallExtEx_iff.1 hU).1
            (mem_bipartiteMatchings_iff.1 hH).2.1
            ((mem_mallExtEx_iff.1 hM).2 ▸ Finset.inter_subset_left) (mem_uallExtEx_iff.1 hU).2]
          by_cases h1 : U ∈ R.cuts <;> by_cases h2 : M ∈ R.matchings <;> simp [h1, h2]
    _ = (((uallExtEx T (incidentVertices H ∩ T.C)).filter (· ∈ R.cuts)).card : ℝ) *
          (((mallExtEx T H).filter (· ∈ R.matchings)).card : ℝ) * w T H := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_boole]
    _ = _ := by
        rw [pMEx, pUEx]
        field_simp [hMne, hUne]

/-- **Weighted expectation-switching identity** (Rothvoss, Sections 3.2 and 3.6 Eq. (6)):
for `ℓ ∈ {3, P.k}`, any rectangle `R`, and any weight `w T H`,
`E_T [E_{|H|=ℓ} [w T H * pMEx R T H * pUEx R T (V(H) ∩ C)]] =`
`E_{(U, M) ∈ Q_ℓ} [1_{(U, M) ∈ R} * E_{T ~ P(U, M)} [w T (M ∩ δ(U))]]`. -/
theorem avg_weighted_pMEx_mul_pUEx_eq {ℓ : ℕ} (hℓ : ℓ = 3 ∨ ℓ = P.k)
    (R : MatchingRectangle P)
    (w : RothvossPartition P → Finset (CompleteEdge (Fin P.n)) → ℝ) :
    avgPartition P (fun T => avgBipartiteMatching T ℓ fun H =>
      w T H * pMEx R T H * pUEx R T (incidentVertices H ∩ T.C)) =
    (∑ p ∈ QSet P ℓ,
      (if p.1 ∈ R.cuts ∧ p.2 ∈ R.matchings then (1 : ℝ) else 0) *
        ((∑ T ∈ compatiblePartitions P p.1 p.2, w T (p.2 ∩ cutEdges p.1)) /
          ((compatiblePartitions P p.1 p.2).card : ℝ))) /
      ((QSet P ℓ).card : ℝ) := by
  let T₀ := RothvossPartition.defaultPartition P
  obtain ⟨hℓ_odd, hℓ_le, H₀, hH₀⟩ := exists_default_bipartiteMatching (P := P) hℓ
  obtain ⟨p₀, hp₀⟩ := qSet_nonempty (P := P) hℓ_odd (hℓ_le.trans P.k_le_t)
  set cP : ℝ := (Fintype.card (RothvossPartition P) : ℝ)
  set cH : ℝ := ((bipartiteMatchings T₀.C T₀.D ℓ).card : ℝ)
  set cU : ℝ := ((uallExtEx T₀ (incidentVertices H₀ ∩ T₀.C)).card : ℝ)
  set cM : ℝ := ((mallExtEx T₀ H₀).card : ℝ)
  set cQ : ℝ := ((QSet P ℓ).card : ℝ)
  set cT : ℝ := ((compatiblePartitions P p₀.1 p₀.2).card : ℝ)
  have hcP : cP ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  have hcH : cH ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨H₀, hH₀⟩).ne'
  have hcQ : cQ ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨p₀, hp₀⟩).ne'
  have hcT : cT ≠ 0 := Nat.cast_ne_zero.2 (compatiblePartitions_nonempty hℓ hp₀).card_pos.ne'
  let ind (U : Finset (Fin P.n)) (M : Finset (CompleteEdge (Fin P.n))) : ℝ :=
    if U ∈ R.cuts ∧ M ∈ R.matchings then 1 else 0
  let term (T : RothvossPartition P) (H : Finset (CompleteEdge (Fin P.n))) : ℝ :=
    w T H * pMEx R T H * pUEx R T (incidentVertices H ∩ T.C)
  have hmain := sum_quadruples_eq_sum_qSet (P := P) (ℓ := ℓ) fun T U M =>
    ind U M * w T (M ∩ cutEdges U)
  have hL (T : RothvossPartition P) :
      (∑ H ∈ bipartiteMatchings T.C T.D ℓ, ∑ U ∈ uallExtEx T (incidentVertices H ∩ T.C),
        ∑ M ∈ mallExtEx T H, ind U M * w T (M ∩ cutEdges U)) =
      (cH * cU * cM) * avgBipartiteMatching T ℓ (term T) := by
    calc _ = ∑ H ∈ bipartiteMatchings T.C T.D ℓ, (cU * cM) * term T H :=
          Finset.sum_congr rfl fun H hH => by
            have hMpos := (mallExtEx_nonempty hℓ_odd hH).card_pos
            have hVC := (card_incidentVertices_inter_bipartite T.hCD_disj hH).1
            have hUpos := (uallExtEx_nonempty Finset.inter_subset_right
              (hℓ.imp (fun h => hVC.trans h) (fun h => hVC.trans h))).card_pos
            rw [sum_ext_weighted_eq R w hH hMpos hUpos,
              Nat.cast_inj.2 (card_uallExtEx_const hH hH₀),
              Nat.cast_inj.2 (card_mallExtEx_const hH hH₀)]
      _ = _ := by
          rw [← Finset.mul_sum, avgBipartiteMatching,
            Nat.cast_inj.2 (card_bipartiteMatchings_const T T₀ ℓ),
            show ((bipartiteMatchings T₀.C T₀.D ℓ).card : ℝ) = cH from rfl]
          field_simp [hcH]
  have hR : ∀ p ∈ QSet P ℓ,
      (∑ T ∈ compatiblePartitions P p.1 p.2, ind p.1 p.2 * w T (p.2 ∩ cutEdges p.1)) =
      cT * (ind p.1 p.2 * ((∑ T ∈ compatiblePartitions P p.1 p.2, w T (p.2 ∩ cutEdges p.1)) /
        ((compatiblePartitions P p.1 p.2).card : ℝ))) := fun p hp => by
    rw [← Finset.mul_sum, Nat.cast_inj.2 (card_compatiblePartitions_const hp hp₀),
      show ((compatiblePartitions P p₀.1 p₀.2).card : ℝ) = cT from rfl]
    field_simp [hcT]
  rw [Finset.sum_congr rfl fun T _ => hL T, ← Finset.mul_sum, Finset.sum_congr rfl hR,
    ← Finset.mul_sum] at hmain
  have htot : cP * cH * cU * cM = cQ * cT := by
    simpa [cP, cH, cU, cM, cQ, cT] using congrArg (Nat.cast (R := ℝ)) (card_quadruples_eq hH₀ hp₀)
  have hne : cH * cU * cM ≠ 0 := fun h =>
    mul_ne_zero hcQ hcT (by linear_combination -htot + cP * h)
  let SR : ℝ := ∑ p ∈ QSet P ℓ, ind p.1 p.2 *
    ((∑ T ∈ compatiblePartitions P p.1 p.2, w T (p.2 ∩ cutEdges p.1)) /
      ((compatiblePartitions P p.1 p.2).card : ℝ))
  change (∑ T, avgBipartiteMatching T ℓ (term T)) / cP = SR / cQ
  rw [div_eq_div_iff hcP hcQ]
  exact mul_left_cancel₀ hne (by linear_combination cQ * hmain - SR * htot)

/-- Exact partition-average formula for `μ_ℓ(R)` (`ℓ ∈ {3, P.k}`, Rothvoss, Section 3.2, p. 11). -/
theorem mu_eq_avg_pMEx_mul_pUEx {ℓ : ℕ} (hℓ : ℓ = 3 ∨ ℓ = P.k) (R : MatchingRectangle P) :
    mu P ℓ R = avgPartition P fun T => avgBipartiteMatching T ℓ fun H =>
      pMEx R T H * pUEx R T (incidentVertices H ∩ T.C) := by
  have h := avg_weighted_pMEx_mul_pUEx_eq hℓ R (fun _ _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h, mu_eq]
  congr 1
  calc (((QSet P ℓ).filter fun p => p.1 ∈ R.cuts ∧ p.2 ∈ R.matchings).card : ℝ)
      = ∑ p ∈ QSet P ℓ, if p.1 ∈ R.cuts ∧ p.2 ∈ R.matchings then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole]
    _ = ∑ p ∈ QSet P ℓ, (if p.1 ∈ R.cuts ∧ p.2 ∈ R.matchings then (1 : ℝ) else 0) *
          (((compatiblePartitions P p.1 p.2).card : ℝ) /
            ((compatiblePartitions P p.1 p.2).card : ℝ)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpos : ((compatiblePartitions P p.1 p.2).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.2 (compatiblePartitions_nonempty hℓ hp).card_pos.ne'
          rw [div_self hpos, mul_one]

/-- Exact partition-average identity for `μ_3(R)` (Rothvoss, Section 3.2, p. 11 & footnote 4). -/
theorem mu_three_eq_avg (R : MatchingRectangle P) :
    mu P 3 R = avgPartition P fun T => avgBipartiteMatching T 3 fun H =>
      pMEx R T H * pUEx R T (incidentVertices H ∩ T.C) :=
  mu_eq_avg_pMEx_mul_pUEx (.inl rfl) R

/-- Exact partition-average identity for `μ_k(R)` (Rothvoss, Section 3.2, p. 11). -/
theorem mu_k_eq_avg (R : MatchingRectangle P) :
    mu P P.k R = avgPartition P fun T => avgBipartiteMatching T P.k fun F =>
      pM R T F * pU R T T.C := by
  rw [mu_eq_avg_pMEx_mul_pUEx (.inr rfl) R]
  simp only [avgPartition_eq, avgBipartiteMatching_eq]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun F hF => ?_
  rw [pMEx_eq_pM_of_card_k R hF, incidentVertices_inter_C_eq_C_of_card_k hF, pUEx_C_eq_pU_C]

end ProbabilitiesAndMeasures

end Cslib.Communication.Nondeterministic.ExtendedFormulation.Matching
