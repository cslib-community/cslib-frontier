/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.CanonicalPaths
public import CslibFrontier.Probability.MarkovChain.Matching.AlternatingPaths
public import CslibFrontier.Probability.MarkovChain.Matching.MonomerDimer

/-!
# Canonical path construction for the monomer-dimer Markov chain (Jerrum and Sinclair, 1989)

This module constructs the deterministic canonical paths of [JerrumSinclair1989], Section 4
(pp. 1164-1166), between any two matchings `I, F : GraphMatching G` of a finite simple graph `G`
equipped with a linear order on `V`. Building on
`CslibFrontier.Probability.MarkovChain.Matching.AlternatingPaths`, it defines
`orderedNontrivSymmDiffComps`, `unwindFFirstSets`, `unwindCompSets`, and
`monomerDimerCanonicalPath`, and proves walk connectivity (`isWalk_monomerDimerCanonicalPath`),
simplicity (`nodup_monomerDimerCanonicalPath`), the length bound `≤ min |V| |E|`
(`length_monomerDimerCanonicalPath_le`), and step classification (`canonicalPath_step_spec`).

## Main definitions

* `Cslib.Probability.MarkovChain.orderedNontrivSymmDiffComps`,
  `Cslib.Probability.MarkovChain.unwindFFirstSets`,
  `Cslib.Probability.MarkovChain.unwindCompSets`,
  `Cslib.Probability.MarkovChain.monomerDimerCanonicalPath`,
  `Cslib.Probability.MarkovChain.CanonicalPathStepSpec`.

## Main results

* `Cslib.Probability.MarkovChain.isWalk_monomerDimerCanonicalPath`,
  `Cslib.Probability.MarkovChain.nodup_monomerDimerCanonicalPath`,
  `Cslib.Probability.MarkovChain.length_monomerDimerCanonicalPath_le`,
  `Cslib.Probability.MarkovChain.canonicalPath_step_spec`.

## References

* [M. Jerrum and A. Sinclair, *Approximating the Permanent*][JerrumSinclair1989], Section 4
  (pp. 1164-1166).
-/

public section

open scoped symmDiff

namespace Cslib.Probability.MarkovChain

open Finset SimpleGraph Cslib.Combinatorics.HamiltonianAndGallai

/-! ### Walk, matching, and ordered-component utilities -/

section Utilities

variable {V : Type*} [DecidableEq V]

/-- Even-indexed consecutive edges `s(w_0, w_1), s(w_2, w_3), ...` of a vertex list. -/
@[expose] def altEvenEdges : List V → Finset (Sym2 V)
  | u :: v :: rest => insert s(u, v) (altEvenEdges rest)
  | _ => ∅

/-- Odd-indexed consecutive edges `s(w_1, w_2), s(w_3, w_4), ...` of a vertex list. -/
@[expose] def altOddEdges : List V → Finset (Sym2 V)
  | _ :: v :: w :: rest => insert s(v, w) (altOddEdges (w :: rest))
  | _ => ∅

/-- `listEdges vs` decomposes into its even-indexed and odd-indexed edges. -/
theorem listEdges_eq_even_union_odd :
    ∀ (vs : List V), listEdges vs = altEvenEdges vs ∪ altOddEdges vs
  | [] => by simp [listEdges, altEvenEdges, altOddEdges]
  | [_] => by simp [listEdges, altEvenEdges, altOddEdges]
  | [_, _] => by simp [listEdges, altEvenEdges, altOddEdges]
  | u :: v :: w :: rest => by
    have ih := listEdges_eq_even_union_odd (w :: rest)
    simp only [listEdges, altEvenEdges, altOddEdges, ih]
    ext e
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto

/-- Every vertex of an edge in `altEvenEdges vs` lies in `vs`. -/
theorem altEvenEdges_subset_mem {vs : List V} {e : Sym2 V} (he : e ∈ altEvenEdges vs) :
    ∀ v ∈ e, v ∈ vs := by
  match vs with
  | [] | [_] => simp [altEvenEdges] at he
  | u :: v :: rest =>
    simp only [altEvenEdges, Finset.mem_insert] at he
    rcases he with rfl | h
    · intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · intro x hx
      exact List.mem_cons_of_mem u (List.mem_cons_of_mem v (altEvenEdges_subset_mem h x hx))

/-- Every vertex of an edge in `altOddEdges vs` lies in `vs.tail`. -/
theorem altOddEdges_subset_tail {vs : List V} {e : Sym2 V} (he : e ∈ altOddEdges vs) :
    ∀ v ∈ e, v ∈ vs.tail := by
  match vs with
  | [] | [_] | [_, _] => simp [altOddEdges] at he
  | _ :: v :: w :: rest =>
    simp only [altOddEdges, Finset.mem_insert] at he
    rcases he with rfl | h
    · intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · intro x hx
      exact List.mem_cons_of_mem v (List.mem_cons_of_mem w (altOddEdges_subset_tail h x hx))

/-- Even and odd edges of an `F`-first alternating list lie in `F \ I` and `I \ F` respectively. -/
theorem altEven_odd_subset_of_isAltVertexList {I F : Finset (Sym2 V)} :
    ∀ {ws : List V}, IsAltVertexList I F false ws →
      altEvenEdges ws ⊆ F \ I ∧ altOddEdges ws ⊆ I \ F
  | [], _ => ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | [_], _ => ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | [_, _], ⟨huv, _⟩ => ⟨Finset.singleton_subset_iff.mpr huv, Finset.empty_subset _⟩
  | _ :: _ :: _ :: _, ⟨huv, hvw, hrest⟩ => by
    have ⟨he, ho⟩ := altEven_odd_subset_of_isAltVertexList hrest
    exact ⟨Finset.insert_subset_iff.mpr ⟨huv, he⟩, Finset.insert_subset_iff.mpr ⟨hvw, ho⟩⟩

private theorem isWalk_append {S : Type*} {es₁ es₂ : List (S × S)} {x y z : S}
    (h1 : IsWalk es₁ x y) (h2 : IsWalk es₂ y z) : IsWalk (es₁ ++ es₂) x z := by
  induction es₁ generalizing x with
  | nil => exact h1 ▸ h2
  | cons e rest ih => exact ⟨h1.1, ih h1.2⟩

/-- Union of two vertex-disjoint edge matchings is an edge matching. -/
theorem isEdgeMatching_union_disjoint [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset (Sym2 V)} (hA : IsEdgeMatching G A) (hB : IsEdgeMatching G B)
    (hdisj : ∀ e₁ ∈ A, ∀ e₂ ∈ B, ∀ v, v ∈ e₁ → v ∉ e₂) :
    IsEdgeMatching G (A ∪ B) := by
  refine ⟨Finset.union_subset hA.1 hB.1, fun e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩ => ?_⟩
  rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
  · exact hA.2 e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
  · exact hdisj e₁ h1 e₂ h2 v hv1 hv2
  · exact hdisj e₂ h2 e₁ h1 v hv2 hv1
  · exact hB.2 e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩

/-- Nontrivial connected components (`2 ≤ Q.card`) of the graph with edge set `D`, ordered by
their minimum vertex. -/
def orderedNontrivSymmDiffComps [Fintype V] [LinearOrder V] (D : Finset (Sym2 V)) :
    List (Finset V) :=
  let nontriv := (symmDiffCompsOf D).filter fun Q => 2 ≤ Q.card
  let mins : Finset V := nontriv.attach.image fun ⟨Q, hQ⟩ =>
    Q.min' (Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_filter.mp hQ).2))
  (mins.sort (· ≤ ·)).map fun v => (nontriv.filter fun Q => v ∈ Q).biUnion id

/-- `orderedNontrivSymmDiffComps D` is duplicate-free and contains precisely the connected
components of `fromEdgeSet D` with at least two vertices. -/
theorem orderedNontrivSymmDiffComps_spec [Fintype V] [LinearOrder V] (D : Finset (Sym2 V)) :
    (orderedNontrivSymmDiffComps D).Nodup ∧
    ∀ Q, Q ∈ orderedNontrivSymmDiffComps D ↔ Q ∈ symmDiffCompsOf D ∧ 2 ≤ Q.card := by
  set nontriv := (symmDiffCompsOf D).filter fun Q => 2 ≤ Q.card
  set mins : Finset V := nontriv.attach.image fun ⟨Q, hQ⟩ =>
    Q.min' (Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_filter.mp hQ).2))
  have hgen : ∀ (Q : Finset V) (hQ : Q ∈ nontriv),
      (nontriv.filter fun K => Q.min' (Finset.card_pos.mp
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_filter.mp hQ).2)) ∈ K).biUnion id =
      Q := by
    intro Q hQ
    have hfil : (nontriv.filter fun K => Q.min' (Finset.card_pos.mp
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_filter.mp hQ).2)) ∈ K) = {Q} := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hKn, hminK⟩ => ?_, ?_⟩
      · by_contra hne
        exact Finset.disjoint_left.mp
          (symmDiffCompsOf_pairwiseDisjoint (Finset.mem_filter.mp hKn).1
            (Finset.mem_filter.mp hQ).1 hne)
          hminK (Finset.min'_mem Q _)
      · rintro rfl
        exact ⟨hQ, Finset.min'_mem _ _⟩
    rw [hfil, Finset.singleton_biUnion]
    rfl
  refine ⟨?_, fun Q => ?_⟩
  · refine (mins.sort_nodup (· ≤ ·)).map_on fun v₁ hv1 v₂ hv2 heq => ?_
    obtain ⟨⟨Q₁, hQ1⟩, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hv1)
    obtain ⟨⟨Q₂, hQ2⟩, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hv2)
    have hQeq : Q₁ = Q₂ := (hgen Q₁ hQ1).symm.trans (heq.trans (hgen Q₂ hQ2))
    subst hQeq
    rfl
  · simp only [orderedNontrivSymmDiffComps, List.mem_map, Finset.mem_sort]
    refine ⟨?_, fun ⟨hQc, h2⟩ => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨⟨Q', hQ'⟩, _, rfl⟩ := Finset.mem_image.mp hv
      rw [hgen Q' hQ']
      exact Finset.mem_filter.mp hQ'
    · have hQnt : Q ∈ nontriv := Finset.mem_filter.mpr ⟨hQc, h2⟩
      exact ⟨Q.min' (Finset.card_pos.mp (by omega)),
        Finset.mem_image.mpr ⟨⟨Q, hQnt⟩, Finset.mem_attach _ _, rfl⟩, hgen Q hQnt⟩

/-- Every edge in `I ∆ F` lies in `edgesWithin (I ∆ F) Q` for some component `Q` in
`orderedNontrivSymmDiffComps (I ∆ F)`. -/
theorem exists_comp_of_mem_symmDiff [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {e : Sym2 V} (he : e ∈ symmDiff I F) :
    ∃ Q ∈ orderedNontrivSymmDiffComps (symmDiff I F), e ∈ edgesWithin (symmDiff I F) Q := by
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := (Finset.mem_symmDiff.mp he).elim
    (fun h => G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hI.1 h.1)))
    (fun h => G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hF.1 h.1)))
  obtain ⟨Q, hQc, h2, huQ, hvQ⟩ := exists_symmDiffCompsOf_of_mem he huv
  refine ⟨Q, ((orderedNontrivSymmDiffComps_spec (symmDiff I F)).2 Q).mpr ⟨hQc, h2⟩, ?_⟩
  simp only [edgesWithin, Finset.mem_filter, he, true_and, Sym2.mem_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨huQ, hvQ⟩

end Utilities

/-! ### `F`-first alternating-path unwinding -/

section UnwindFFirst

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unwind an `F`-first alternating vertex sequence `[w₀, w₁, ..., w_m]` starting from edge set
`M`: triples `(w₀, w₁, w₂)` execute a Type 0 shift replacing `s(w₁, w₂)` with `s(w₀, w₁)`, and a
final pair `[w₀, w₁]` executes a Type 2 addition of `s(w₀, w₁)`. -/
@[expose] def unwindFFirstSets (M : Finset (Sym2 V)) :
    List V → List (Finset (Sym2 V) × Finset (Sym2 V))
  | w₀ :: w₁ :: w₂ :: rest =>
    let M' := insert s(w₀, w₁) (M.erase s(w₁, w₂))
    (M, M') :: unwindFFirstSets M' (w₂ :: rest)
  | [w₀, w₁] => [(M, insert s(w₀, w₁) M)]
  | _ => []

omit [Fintype V] in
private theorem mem_of_mem_listEdges {l : List V} {e : Sym2 V} (he : e ∈ listEdges l)
    {v : V} (hv : v ∈ e) : v ∈ l := by
  obtain ⟨i, hi, rfl⟩ := mem_listEdges_iff.mp he
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact List.getElem_mem (by omega)

omit [Fintype V] in
private theorem head_edges_notMem_tail {w₀ w₁ w₂ : V} {rest : List V}
    (hnd : (w₀ :: w₁ :: w₂ :: rest).Nodup) :
    s(w₀, w₁) ≠ s(w₁, w₂) ∧ s(w₁, w₂) ∉ listEdges (w₂ :: rest) ∧
    s(w₀, w₁) ∉ listEdges (w₂ :: rest) := by
  have hnd0 := List.nodup_cons.mp hnd
  have hnd1 := List.nodup_cons.mp hnd0.2
  exact ⟨fun h => by rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left w₀ w₁) with rfl | rfl <;>
      simp at hnd0,
    fun hm => hnd1.1 (mem_of_mem_listEdges hm (Sym2.mem_mk_left w₁ w₂)),
    fun hm => hnd1.1 (mem_of_mem_listEdges hm (Sym2.mem_mk_right w₀ w₁))⟩

private theorem unwindFFirstSets_head_shift {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F M : Finset (Sym2 V)} (hF : IsEdgeMatching G F)
    {w₀ w₁ w₂ : V} {rest : List V} (hnd : (w₀ :: w₁ :: w₂ :: rest).Nodup)
    (halt : IsAltVertexList I F false (w₀ :: w₁ :: w₂ :: rest)) (hM : IsEdgeMatching G M)
    (hodd : altOddEdges (w₀ :: w₁ :: w₂ :: rest) ⊆ M)
    (hdisj : ∀ e ∈ M \ altOddEdges (w₀ :: w₁ :: w₂ :: rest),
      ∀ v ∈ w₀ :: w₁ :: w₂ :: rest, v ∉ e) :
    let M' := insert s(w₀, w₁) (M.erase s(w₁, w₂))
    s(w₀, w₁) ∉ M ∧ s(w₁, w₂) ∈ M ∧ incidentMatchingEdges M s(w₀, w₁) = {s(w₁, w₂)} ∧
    IsEdgeMatching G M' ∧ altOddEdges (w₂ :: rest) ⊆ M' ∧
    (∀ f ∈ M' \ altOddEdges (w₂ :: rest), ∀ v ∈ w₂ :: rest, v ∉ f) ∧
    symmDiff M' (listEdges (w₂ :: rest)) = symmDiff M (listEdges (w₀ :: w₁ :: w₂ :: rest)) := by
  have h01G : s(w₀, w₁) ∈ G.edgeFinset := hF.1 (Finset.mem_sdiff.mp halt.1).1
  have h12M : s(w₁, w₂) ∈ M := hodd (by simp [altOddEdges])
  have hnd0 := List.nodup_cons.mp hnd
  have hnd1 := List.nodup_cons.mp hnd0.2
  have ⟨h01_ne_12, h12_not_tail, h01_not_tail⟩ := head_edges_notMem_tail hnd
  have h0_free : ∀ f ∈ M, w₀ ∉ f := fun f hfM h0f => by
    by_cases hf : f ∈ altOddEdges (w₀ :: w₁ :: w₂ :: rest)
    · exact hnd0.1 (altOddEdges_subset_tail hf w₀ h0f)
    · exact hdisj f (Finset.mem_sdiff.mpr ⟨hfM, hf⟩) w₀ (by simp) h0f
  have hinc : incidentMatchingEdges M s(w₀, w₁) = {s(w₁, w₂)} := by
    ext f
    simp only [mem_incidentMatchingEdges, Finset.mem_singleton]
    refine ⟨fun ⟨hfM, v, hv01, hvf⟩ => ?_,
      fun h => h ▸ ⟨h12M, w₁, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩⟩
    rcases Sym2.mem_iff.mp hv01 with hvw | hvw
    · exact (h0_free f hfM (hvw ▸ hvf)).elim
    · by_contra hne
      exact hM.2 f hfM s(w₁, w₂) h12M hne w₁ ⟨hvw ▸ hvf, Sym2.mem_mk_left _ _⟩
  have h01_notM : s(w₀, w₁) ∉ M := fun hm => h0_free _ hm (Sym2.mem_mk_left _ _)
  set M' := insert s(w₀, w₁) (M.erase s(w₁, w₂))
  have hM' : IsEdgeMatching G M' := by
    have hEq : (shiftMatching ⟨M, hM⟩ h01G hinc).val = M' := shiftMatching_val ⟨M, hM⟩ h01G hinc
    exact hEq ▸ (shiftMatching ⟨M, hM⟩ h01G hinc).property
  have hodd_tail : altOddEdges (w₂ :: rest) ⊆ M' := fun f hf =>
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun h => h12_not_tail (h ▸ listEdges_eq_even_union_odd (w₂ :: rest) ▸
        Finset.mem_union_right _ hf), hodd (Finset.mem_insert_of_mem hf)⟩)
  have hdisj_tail : ∀ f ∈ M' \ altOddEdges (w₂ :: rest), ∀ v ∈ w₂ :: rest, v ∉ f := by
    intro f hf v hv hvf
    obtain ⟨hfM', hf_not⟩ := Finset.mem_sdiff.mp hf
    rcases Finset.mem_insert.mp hfM' with rfl | hfer
    · rcases Sym2.mem_iff.mp hvf with rfl | rfl
      · exact hnd0.1 (List.mem_cons_of_mem w₁ hv)
      · exact hnd1.1 hv
    · obtain ⟨hne12, hfM⟩ := Finset.mem_erase.mp hfer
      exact hdisj f (Finset.mem_sdiff.mpr ⟨hfM, by simp [altOddEdges, hne12, hf_not]⟩)
        v (by simp [hv]) hvf
  have hsd_eq : symmDiff M' (listEdges (w₂ :: rest)) =
      symmDiff M (listEdges (w₀ :: w₁ :: w₂ :: rest)) := by
    ext f
    simp only [M', listEdges, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : f = s(w₀, w₁)
    · simp [h1, h01_notM, h01_ne_12, h01_not_tail]
    · by_cases h2 : f = s(w₁, w₂)
      · simp [h2, h12M, h01_ne_12.symm, h12_not_tail]
      · simp [h1, h2]
  exact ⟨h01_notM, h12M, hinc, hM', hodd_tail, hdisj_tail, hsd_eq⟩

omit [Fintype V] in
private theorem symmDiff_listEdges_shift_eq_altEvenEdges {I F M : Finset (Sym2 V)}
    {w₀ w₁ w₂ : V} {rest : List V} (hnd : (w₀ :: w₁ :: w₂ :: rest).Nodup)
    (halt : IsAltVertexList I F false (w₀ :: w₁ :: w₂ :: rest))
    (hodd : altOddEdges (w₀ :: w₁ :: w₂ :: rest) ⊆ M)
    (hdisj : ∀ e ∈ M \ altOddEdges (w₀ :: w₁ :: w₂ :: rest),
      ∀ v ∈ w₀ :: w₁ :: w₂ :: rest, v ∉ e) :
    let M' := insert s(w₀, w₁) (M.erase s(w₁, w₂))
    symmDiff (listEdges (w₀ :: w₁ :: w₂ :: rest))
      ((M ∪ M') ∩ listEdges (w₀ :: w₁ :: w₂ :: rest)) = altEvenEdges (w₂ :: rest) := by
  have h12M : s(w₁, w₂) ∈ M := hodd (by simp [altOddEdges])
  have ⟨_, h12_not_tail, h01_not_tail⟩ := head_edges_notMem_tail hnd
  have hev_disj : ∀ f ∈ altEvenEdges (w₂ :: rest), f ∉ altOddEdges (w₂ :: rest) := fun f h1 h2 =>
    (Finset.mem_sdiff.mp ((altEven_odd_subset_of_isAltVertexList halt.2.2).1 h1)).2
      (Finset.mem_sdiff.mp ((altEven_odd_subset_of_isAltVertexList halt.2.2).2 h2)).1
  ext f
  have hM_inter : f ∈ M ∧ f ∈ listEdges (w₂ :: rest) ↔ f ∈ altOddEdges (w₂ :: rest) := by
    refine ⟨fun ⟨hfM, hfl⟩ => by_contra fun hnot => ?_, fun h => ⟨hodd (Finset.mem_insert_of_mem h),
      listEdges_eq_even_union_odd (w₂ :: rest) ▸ Finset.mem_union_right _ h⟩⟩
    obtain ⟨i, hi, heq⟩ := mem_listEdges_iff.mp hfl
    exact hdisj f (Finset.mem_sdiff.mpr ⟨hfM,
      Finset.mem_insert.not.mpr (not_or.mpr ⟨fun h => h12_not_tail (h ▸ hfl), hnot⟩)⟩)
      ((w₂ :: rest)[i]) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.getElem_mem (by omega)))) (heq ▸ Sym2.mem_mk_left _ _)
  simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union,
    Finset.mem_insert, Finset.mem_erase, listEdges]
  have hnot_ev (e : Sym2 V) (he : e ∉ listEdges (w₂ :: rest)) : e ∉ altEvenEdges (w₂ :: rest) :=
    fun h => he (listEdges_eq_even_union_odd (w₂ :: rest) ▸ Finset.mem_union_left _ h)
  by_cases h1 : f = s(w₀, w₁)
  · simp [h1, h01_not_tail, hnot_ev _ h01_not_tail]
  · by_cases h2 : f = s(w₁, w₂)
    · simp [h2, h12M, h12_not_tail, hnot_ev _ h12_not_tail]
    · rw [listEdges_eq_even_union_odd (w₂ :: rest)] at hM_inter ⊢
      have := hev_disj f
      simp only [Finset.mem_union] at hM_inter ⊢
      grind

private theorem isEdgeMatching_insert_disjoint_listEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {I S : Finset (Sym2 V)} (hI : IsEdgeMatching G I) {u v : V} {l : List V}
    (hu : u ∉ l) (huvI : s(u, v) ∈ I) (hS : IsEdgeMatching G S) (hsub : S ⊆ listEdges l)
    (hv_free : ∀ f ∈ S, v ∉ f) :
    IsEdgeMatching G (insert s(u, v) S) := by
  refine isEdgeMatching_union_disjoint (A := {s(u, v)})
    ⟨Finset.singleton_subset_iff.mpr (hI.1 huvI), fun _ h1 _ h2 hne =>
      (hne ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)).elim⟩
    hS fun e₁ he₁ e₂ he₂ x hx1 hx2 => ?_
  rw [Finset.mem_singleton.mp he₁] at hx1
  rcases Sym2.mem_iff.mp hx1 with rfl | rfl
  · exact hu (mem_of_mem_listEdges (hsub he₂) hx2)
  · exact hv_free e₂ he₂ hx2

private theorem unwindFFirstSets_lift_comp {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I)
    {w₀ w₁ w₂ : V} {rest : List V} (hnd : (w₀ :: w₁ :: w₂ :: rest).Nodup)
    (h12I : s(w₁, w₂) ∈ I \ F) {A B M' : Finset (Sym2 V)}
    (hM' : M' = insert s(w₀, w₁) (M'.erase s(w₀, w₁)) ∧ s(w₁, w₂) ∉ M')
    (htout : ∀ e ∉ listEdges (w₂ :: rest), (e ∈ A ↔ e ∈ M') ∧ (e ∈ B ↔ e ∈ M'))
    (hmatch_t : IsEdgeMatching G
      (symmDiff (listEdges (w₂ :: rest)) ((A ∪ B) ∩ listEdges (w₂ :: rest))))
    (hw2_free : ∀ f ∈ symmDiff (listEdges (w₂ :: rest)) ((A ∪ B) ∩ listEdges (w₂ :: rest)),
      w₂ ∉ f) :
    IsEdgeMatching G (symmDiff (listEdges (w₀ :: w₁ :: w₂ :: rest))
        ((A ∪ B) ∩ listEdges (w₀ :: w₁ :: w₂ :: rest))) ∧
      ∀ f ∈ symmDiff (listEdges (w₀ :: w₁ :: w₂ :: rest))
        ((A ∪ B) ∩ listEdges (w₀ :: w₁ :: w₂ :: rest)), w₀ ∉ f := by
  have hnd0 := List.nodup_cons.mp hnd
  have hnd1 := List.nodup_cons.mp hnd0.2
  have ⟨h01_ne_12, h12_not_tail, h01_not_tail⟩ := head_edges_notMem_tail hnd
  have h01_in : s(w₀, w₁) ∈ A ∪ B :=
    Finset.mem_union_left _ ((htout _ h01_not_tail).1.mpr (hM'.1 ▸ Finset.mem_insert_self _ _))
  have h12_not : s(w₁, w₂) ∉ A ∪ B := fun h =>
    (Finset.mem_union.mp h).elim (fun h1 => hM'.2 ((htout _ h12_not_tail).1.mp h1))
      (fun h2 => hM'.2 ((htout _ h12_not_tail).2.mp h2))
  have hbig : symmDiff (listEdges (w₀ :: w₁ :: w₂ :: rest))
      ((A ∪ B) ∩ listEdges (w₀ :: w₁ :: w₂ :: rest)) =
      insert s(w₁, w₂) (symmDiff (listEdges (w₂ :: rest)) ((A ∪ B) ∩ listEdges (w₂ :: rest))) := by
    ext f
    simp only [listEdges, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_insert]
    by_cases h1 : f = s(w₀, w₁)
    · simp [h1, h01_in, h01_ne_12, h01_not_tail]
    · by_cases h2 : f = s(w₁, w₂)
      · simp [h2, h12_not, h12_not_tail]
      · simp [h1, h2]
  have hsub_list : symmDiff (listEdges (w₂ :: rest)) ((A ∪ B) ∩ listEdges (w₂ :: rest)) ⊆
      listEdges (w₂ :: rest) := fun _ hf =>
    (Finset.mem_symmDiff.mp hf).elim (fun h => h.1) (fun h => (Finset.mem_inter.mp h.1).2)
  rw [hbig]
  refine ⟨isEdgeMatching_insert_disjoint_listEdges hI hnd1.1 (Finset.mem_sdiff.mp h12I).1
      hmatch_t hsub_list hw2_free, fun f hf hw0 => ?_⟩
  rcases Finset.mem_insert.mp hf with rfl | hf'
  · rcases Sym2.mem_iff.mp hw0 with rfl | rfl <;> simp at hnd0
  · exact hnd0.1 (List.mem_cons_of_mem w₁ (mem_of_mem_listEdges (hsub_list hf') hw0))

private theorem unwindFFirstSets_pair_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F M : Finset (Sym2 V)} (hF : IsEdgeMatching G F) {w₀ w₁ : V}
    (halt : IsAltVertexList I F false [w₀, w₁]) (hM : IsEdgeMatching G M)
    (hdisj : ∀ e ∈ M \ altOddEdges [w₀, w₁], ∀ v ∈ [w₀, w₁], v ∉ e) :
    s(w₀, w₁) ∉ M ∧ incidentMatchingEdges M s(w₀, w₁) = ∅ ∧
    IsEdgeMatching G (insert s(w₀, w₁) M) ∧
    symmDiff M (listEdges [w₀, w₁]) = insert s(w₀, w₁) M := by
  have h01G : s(w₀, w₁) ∈ G.edgeFinset := hF.1 (Finset.mem_sdiff.mp halt.1).1
  have hinc : incidentMatchingEdges M s(w₀, w₁) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨hfM, v, hv01, hvf⟩ := mem_incidentMatchingEdges.mp hf
    have hf' : f ∈ M \ altOddEdges [w₀, w₁] := by simp [altOddEdges, hfM]
    rcases Sym2.mem_iff.mp hv01 with hvw | hvw
    · exact hdisj f hf' w₀ (by simp) (hvw ▸ hvf)
    · exact hdisj f hf' w₁ (by simp) (hvw ▸ hvf)
  have hnot : s(w₀, w₁) ∉ M := fun hm =>
    (Finset.singleton_nonempty _).ne_empty
      ((incidentMatchingEdges_of_mem ⟨M, hM⟩ hm).symm.trans hinc)
  have hsd : symmDiff M (listEdges [w₀, w₁]) = insert s(w₀, w₁) M := by
    ext f
    simp only [listEdges, Finset.mem_symmDiff, Finset.mem_insert, Finset.notMem_empty, or_false]
    grind
  have hM' : IsEdgeMatching G (insert s(w₀, w₁) M) :=
    insertMatching_val ⟨M, hM⟩ h01G hinc ▸ (insertMatching ⟨M, hM⟩ h01G hinc).property
  exact ⟨hnot, hinc, hM', hsd⟩

/-- Walk connectivity, matching preservation, and exact Type 2 / Type 0 step classification for
`unwindFFirstSets`. -/
theorem isWalk_unwindFFirstSets {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hF : IsEdgeMatching G F) :
    ∀ (ws : List V) (M : Finset (Sym2 V)),
      ws.Nodup → IsAltVertexList I F false ws → IsEdgeMatching G M →
      altOddEdges ws ⊆ M →
      (∀ e ∈ M \ altOddEdges ws, ∀ v ∈ ws, v ∉ e) →
      IsWalk (unwindFFirstSets M ws) M (symmDiff M (listEdges ws)) ∧
      ∀ t ∈ unwindFFirstSets M ws,
        IsEdgeMatching G t.1 ∧ IsEdgeMatching G t.2 ∧
        (∀ e, e ∉ listEdges ws → (e ∈ t.1 ↔ e ∈ M) ∧ (e ∈ t.2 ↔ e ∈ M)) ∧
        ((∃ e ∈ altEvenEdges ws, e ∉ t.1 ∧ incidentMatchingEdges t.1 e = ∅ ∧
            t.2 = insert e t.1 ∧ t.2 = symmDiff M (listEdges ws)) ∨
         (∃ r, ∃ hr : r + 2 < ws.length,
            let e := s(ws[r], ws[r + 1])
            let e' := s(ws[r + 1], ws[r + 2])
            e ∈ altEvenEdges ws ∧ e' ∈ altOddEdges ws ∧ e ∉ t.1 ∧ e' ∈ t.1 ∧
            incidentMatchingEdges t.1 e = {e'} ∧ t.2 = insert e (t.1.erase e')))
  | [], M, _, _, _, _, _ | [_], M, _, _, _, _, _ =>
      ⟨by simp only [unwindFFirstSets, listEdges, isWalk_nil, ← Finset.bot_eq_empty, symmDiff_bot],
        fun _ h => by simp [unwindFFirstSets] at h⟩
  | [w₀, w₁], M, _, halt, hM, _, hdisj => by
    have ⟨hnot, hinc, hM', hsd⟩ := unwindFFirstSets_pair_spec hF halt hM hdisj
    refine ⟨by simp [unwindFFirstSets, hsd], fun t ht => ?_⟩
    obtain rfl := List.mem_singleton.mp ht
    refine ⟨hM, hM', fun f hf => ⟨Iff.rfl, by
        simp only [listEdges, Finset.mem_insert, Finset.notMem_empty, or_false] at hf
        simp [hf]⟩,
      Or.inl ⟨s(w₀, w₁), by simp [altEvenEdges], hnot, hinc, rfl, hsd.symm⟩⟩
  | w₀ :: w₁ :: w₂ :: rest, M, hnd, halt, hM, hodd, hdisj => by
    have ⟨h01_notM, h12M, hinc, hM', hodd_t, hdisj_t, hsd_eq⟩ :=
      unwindFFirstSets_head_shift hF hnd halt hM hodd hdisj
    set M' := insert s(w₀, w₁) (M.erase s(w₁, w₂))
    have ⟨hwalk_t, hsteps_t⟩ := isWalk_unwindFFirstSets hF (w₂ :: rest) M'
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2 halt.2.2 hM' hodd_t hdisj_t
    refine ⟨⟨rfl, hsd_eq ▸ hwalk_t⟩, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · refine ⟨hM, hM', fun f hf => ⟨Iff.rfl, by
          simp only [listEdges, Finset.mem_insert, not_or] at hf
          simp [hf.1, hf.2.1]⟩,
        Or.inr ⟨0, by simp, by simp [altEvenEdges], by simp [altOddEdges], h01_notM, h12M, hinc,
          rfl⟩⟩
    · obtain ⟨ht1, ht2, htout, htcase⟩ := hsteps_t t ht'
      refine ⟨ht1, ht2, fun e he => by
          simp only [listEdges, Finset.mem_insert, not_or] at he
          have ⟨h1, h2⟩ := htout e he.2.2
          simp only [M', Finset.mem_insert, Finset.mem_erase, he.1, he.2.1, false_or, true_and,
            ne_eq, not_false_eq_true] at h1 h2
          exact ⟨h1, h2⟩, ?_⟩
      rcases htcase with ⟨e, he, hnot, hinc_e, ht2_eq, hend⟩ |
        ⟨r, hr, he, he', hnot, hmem', hinc_e, ht2_eq⟩
      · exact Or.inl ⟨e, Finset.mem_insert_of_mem he, hnot, hinc_e, ht2_eq, hend.trans hsd_eq⟩
      · exact Or.inr ⟨r + 2, by simpa using hr, Finset.mem_insert_of_mem he,
          Finset.mem_insert_of_mem he', hnot, hmem', hinc_e, ht2_eq⟩

/-- Local complementary matching property for every Type 0 transition along `unwindFFirstSets`:
the complement of `(t.1 ∪ t.2)` inside `listEdges ws` is a valid edge matching of `G` leaving
`ws[0]` unmatched. -/
theorem unwindFFirstSets_comp_matching {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F) :
    ∀ (ws : List V) (M : Finset (Sym2 V)),
      ws.Nodup → IsAltVertexList I F false ws → IsEdgeMatching G M →
      altOddEdges ws ⊆ M →
      (∀ e ∈ M \ altOddEdges ws, ∀ v ∈ ws, v ∉ e) →
      ∀ t ∈ unwindFFirstSets M ws, (t.1 \ t.2).Nonempty →
        IsEdgeMatching G (symmDiff (listEdges ws) ((t.1 ∪ t.2) ∩ listEdges ws)) ∧
        ∀ (hpos : 0 < ws.length) (f : Sym2 V),
          f ∈ symmDiff (listEdges ws) ((t.1 ∪ t.2) ∩ listEdges ws) → ws[0]'hpos ∉ f
  | [], _, _, _, _, _, _, _, ht, _ => by simp [unwindFFirstSets] at ht
  | [_], _, _, _, _, _, _, _, ht, _ => by simp [unwindFFirstSets] at ht
  | [w₀, w₁], M, _, _, _, _, _, t, ht, hsd => by
    simp only [unwindFFirstSets, List.mem_singleton] at ht
    subst ht
    obtain ⟨f, hf⟩ := hsd
    exact absurd (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hf).1) (Finset.mem_sdiff.mp hf).2
  | w₀ :: w₁ :: w₂ :: rest, M, hnd, halt, hM, hodd, hdisj, t, ht, hsd => by
    have ⟨_, _, _, hM', hodd_t, hdisj_t, _⟩ :=
      unwindFFirstSets_head_shift hF hnd halt hM hodd hdisj
    set M' := insert s(w₀, w₁) (M.erase s(w₁, w₂))
    have hnd0 := List.nodup_cons.mp hnd
    have hnd1 := List.nodup_cons.mp hnd0.2
    rcases List.mem_cons.mp ht with rfl | ht'
    · have hinter := symmDiff_listEdges_shift_eq_altEvenEdges hnd halt hodd hdisj
      refine ⟨hinter ▸ edgeMatching_subset hF
          ((altEven_odd_subset_of_isAltVertexList halt.2.2).1.trans Finset.sdiff_subset),
        fun _ f hf hw0 => hnd0.1 (List.mem_cons_of_mem w₁
          (altEvenEdges_subset_mem (hinter ▸ hf) w₀ hw0))⟩
    · have ⟨_, hsteps_t⟩ := isWalk_unwindFFirstSets hF (w₂ :: rest) M' hnd1.2 halt.2.2 hM'
        hodd_t hdisj_t
      have ⟨hmatch_t, hw2_free⟩ := unwindFFirstSets_comp_matching hI hF (w₂ :: rest) M' hnd1.2
        halt.2.2 hM' hodd_t hdisj_t t ht' hsd
      have h01_ne_12 : s(w₀, w₁) ≠ s(w₁, w₂) := fun h => by
        rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left w₀ w₁) with rfl | rfl <;> simp at hnd0
      have hM'p : M' = insert s(w₀, w₁) (M'.erase s(w₀, w₁)) ∧ s(w₁, w₂) ∉ M' :=
        ⟨(Finset.insert_erase (Finset.mem_insert_self _ _)).symm, by simp [M', h01_ne_12.symm]⟩
      have ⟨hbm, hw0_free⟩ := unwindFFirstSets_lift_comp hI hnd halt.2.1 hM'p (hsteps_t t ht').2.2.1
        hmatch_t (fun f hf => hw2_free (by simp) f hf)
      exact ⟨hbm, fun _ f hf => hw0_free f hf⟩

end UnwindFFirst

/-! ### Component unwinding, canonical path definition, simplicity, and length bound -/

section CanonicalPathDef

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Flipping `M` along all edges of `I ∆ F` inside component `Q`. -/
@[expose] def flipCompSet (I F : Finset (Sym2 V)) (Q : Finset V) (M : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  symmDiff M (edgesWithin (symmDiff I F) Q)

/-- Canonical unwinding of a single nontrivial component `Q` of `I ∆ F` starting from `M`. -/
def unwindCompSets (I F : Finset (Sym2 V)) (Q : Finset V) (M : Finset (Sym2 V)) :
    List (Finset (Sym2 V) × Finset (Sym2 V)) :=
  match symmDiffCompVertices I F Q with
  | v₀ :: v₁ :: rest =>
    if symmDiffCompEndpoints I F Q = ∅ then
      (M, M.erase s(v₀, v₁)) :: unwindFFirstSets (M.erase s(v₀, v₁)) (v₁ :: rest ++ [v₀])
    else if s(v₀, v₁) ∈ I then
      (M, M.erase s(v₀, v₁)) :: unwindFFirstSets (M.erase s(v₀, v₁)) (v₁ :: rest)
    else
      unwindFFirstSets M (v₀ :: v₁ :: rest)
  | _ => []

/-- Unfolding equation for `unwindCompSets`. -/
theorem unwindCompSets_eq (I F : Finset (Sym2 V)) (Q : Finset V) (M : Finset (Sym2 V)) :
    unwindCompSets I F Q M =
      match symmDiffCompVertices I F Q with
      | v₀ :: v₁ :: rest =>
        if symmDiffCompEndpoints I F Q = ∅ then
          (M, M.erase s(v₀, v₁)) :: unwindFFirstSets (M.erase s(v₀, v₁)) (v₁ :: rest ++ [v₀])
        else if s(v₀, v₁) ∈ I then
          (M, M.erase s(v₀, v₁)) :: unwindFFirstSets (M.erase s(v₀, v₁)) (v₁ :: rest)
        else
          unwindFFirstSets M (v₀ :: v₁ :: rest)
      | _ => [] := by
  rfl

private def unwindCompList (I F : Finset (Sym2 V)) :
    List (Finset V) → Finset (Sym2 V) → List (Finset (Sym2 V) × Finset (Sym2 V))
  | [], _ => []
  | Q :: Qs, M => unwindCompSets I F Q M ++ unwindCompList I F Qs (flipCompSet I F Q M)

omit [LinearOrder V] in
/-- Coerce an edge finset into `GraphMatching G`, falling back to `emptyMatching G`. -/
def toGraphMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) : GraphMatching G :=
  if h : IsEdgeMatching G M then ⟨M, h⟩ else emptyMatching G

omit [LinearOrder V] in
/-- Value projection of `toGraphMatching` on valid edge matchings. -/
@[simp, scoped grind =]
theorem toGraphMatching_val {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (h : IsEdgeMatching G M) : (toGraphMatching G M).val = M := by
  rw [toGraphMatching, dite_eq_left h]

/-- The deterministic JS89 canonical path from `I` to `F` ([JerrumSinclair1989], Section 4,
pp. 1164-1166). -/
def monomerDimerCanonicalPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (I F : GraphMatching G) : List (GraphMatching G × GraphMatching G) :=
  (unwindCompList I.val F.val (orderedNontrivSymmDiffComps (symmDiff I.val F.val)) I.val).map
    fun t => (toGraphMatching G t.1, toGraphMatching G t.2)

/-- The canonical path from any matching to itself is empty. -/
@[simp, scoped grind =]
theorem monomerDimerCanonicalPath_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : GraphMatching G) : monomerDimerCanonicalPath G I I = [] := by
  have hnil : orderedNontrivSymmDiffComps (symmDiff I.val I.val) = [] := by
    cases h : orderedNontrivSymmDiffComps (symmDiff I.val I.val) with
    | nil => rfl
    | cons Q Qs =>
      have ⟨hQc, h2⟩ := ((orderedNontrivSymmDiffComps_spec _).2 Q).mp (h ▸ List.mem_cons_self)
      rw [symmDiff_self] at hQc
      have h1 := symmDiffCompsOf_empty_card_le_one hQc
      omega
  rw [monomerDimerCanonicalPath, hnil, unwindCompList, List.map_nil]

/-- Open-path vs. even-cycle metadata for a Type 0 shift transition along `ps`. -/
@[expose] def ShiftStepKind (G : SimpleGraph V) [DecidableRel G.Adj]
    (I F : Finset (Sym2 V)) (Q : Finset V) (A B : Finset (Sym2 V))
    (ps : List V) (hne : ps ≠ []) : Prop :=
  ((symmDiffCompEndpoints I F Q).Nonempty ∧ listEdges ps = edgesWithin (symmDiff I F) Q ∧
    ps.head hne < ps.getLast hne ∧
    IsEdgeMatching G (symmDiff (edgesWithin (symmDiff I F) Q)
      ((A ∪ B) ∩ edgesWithin (symmDiff I F) Q))) ∨
  (symmDiffCompEndpoints I F Q = ∅ ∧
    let e₀ := s(ps.getLast hne, ps.head hne)
    e₀ ∈ edgesWithin (I \ F) Q ∧ e₀ ∉ A ∪ B ∧
    (∃ v₀ v₁ rest, symmDiffCompVertices I F Q = v₀ :: v₁ :: rest ∧ e₀ = s(v₀, v₁)) ∧
    listEdges ps = (edgesWithin (symmDiff I F) Q).erase e₀ ∧
    ps.getLast hne < ps.head hne ∧
    IsEdgeMatching G (symmDiff (listEdges ps) ((A ∪ B) ∩ listEdges ps)))

/-- Step-level classification of every transition `(A, B)` occurring while unwinding component `Q`
of `I ∆ F` starting from `M₀`. -/
structure CanonicalPathStepSpec (G : SimpleGraph V) [DecidableRel G.Adj]
    (I F : Finset (Sym2 V)) (Q : Finset V) (M₀ A B : Finset (Sym2 V)) : Prop where
  /-- Source state `A` is a valid edge matching of `G`. -/
  matchA : IsEdgeMatching G A
  /-- Target state `B` is a valid edge matching of `G`. -/
  matchB : IsEdgeMatching G B
  /-- Edges outside component `Q` agree with `M₀` in both `A` and `B`. -/
  outside : ∀ e ∉ edgesWithin (symmDiff I F) Q, (e ∈ A ↔ e ∈ M₀) ∧ (e ∈ B ↔ e ∈ M₀)
  /-- Exact Type 1 (remove), Type 2 (add), or Type 0 (open-path or cycle shift) description. -/
  kind :
    (∃ e ∈ edgesWithin (I \ F) Q, e ∈ A ∧ B = A.erase e ∧ A = M₀) ∨
    (∃ e ∈ edgesWithin (F \ I) Q, e ∉ A ∧ incidentMatchingEdges A e = ∅ ∧
      B = insert e A ∧ B = flipCompSet I F Q M₀) ∨
    (∃ ps : List V, ∃ (hne : ps ≠ []), ∃ r, ∃ hr : r + 2 < ps.length,
      let e := s(ps[r], ps[r + 1])
      let e' := s(ps[r + 1], ps[r + 2])
      ps.Nodup ∧ ps.toFinset = Q ∧ e ∈ edgesWithin (F \ I) Q ∧ e' ∈ edgesWithin (I \ F) Q ∧
      e ∉ A ∧ e' ∈ A ∧ incidentMatchingEdges A e = {e'} ∧ B = insert e (A.erase e') ∧
      ShiftStepKind G I F Q A B ps hne)

omit [LinearOrder V] in
/-- Appending a disjoint component `Q` to a component-flip `biUnion` equals flipping along `Q`. -/
theorem symmDiff_biUnion_insert_eq {A D₀ : Finset (Sym2 V)} {D : Finset (Finset V)} {Q : Finset V}
    (hD : D ⊆ symmDiffCompsOf D₀) (hQ : Q ∈ symmDiffCompsOf D₀) (hQD : Q ∉ D) :
    symmDiff (symmDiff A (D.biUnion fun Q' => edgesWithin D₀ Q')) (edgesWithin D₀ Q) =
      symmDiff A ((insert Q D).biUnion fun Q' => edgesWithin D₀ Q') := by
  ext e
  simp only [Finset.mem_symmDiff, Finset.mem_biUnion, Finset.mem_insert]
  have hdisjQ : ∀ Q' ∈ D, e ∈ edgesWithin D₀ Q' → e ∉ edgesWithin D₀ Q := fun Q' hQ' h1 h2 => by
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v => ⟨u, v, rfl⟩) e
    exact Finset.disjoint_left.mp
      (symmDiffCompsOf_pairwiseDisjoint (hD hQ') hQ (fun h => hQD (h ▸ hQ')))
      ((Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left _ _))
      ((Finset.mem_filter.mp h2).2 u (Sym2.mem_mk_left _ _))
  grind

omit [LinearOrder V] in
/-- Flipping any subset `S` of components of `I ∆ F` preserves both matchings `I` and `F`. -/
theorem flipComps_isEdgeMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {S : Finset (Finset V)} (hS : S ⊆ symmDiffCompsOf (symmDiff I F)) :
    IsEdgeMatching G (symmDiff I (S.biUnion fun Q => edgesWithin (symmDiff I F) Q)) ∧
    IsEdgeMatching G (symmDiff F (S.biUnion fun Q => edgesWithin (symmDiff I F) Q)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, ← Finset.bot_eq_empty, symmDiff_bot, symmDiff_bot]
    exact ⟨hI, hF⟩
  | @insert K S hKS ih =>
    have hKc : K ∈ symmDiffCompsOf (symmDiff I F) := hS (Finset.mem_insert_self K S)
    have hS' : S ⊆ symmDiffCompsOf (symmDiff I F) := (Finset.subset_insert K S).trans hS
    obtain ⟨h1, h2⟩ := ih hS'
    have hsd_eq : symmDiff (symmDiff I (S.biUnion fun Q => edgesWithin (symmDiff I F) Q))
        (symmDiff F (S.biUnion fun Q => edgesWithin (symmDiff I F) Q)) = symmDiff I F := by
      ext e
      simp only [Finset.mem_symmDiff]
      grind
    have hfl := symmDiffCompsOf_flip h1 h2 (hsd_eq.symm ▸ hKc)
    have hbi : (insert K S).biUnion (fun Q => edgesWithin (symmDiff I F) Q) =
        symmDiff (S.biUnion fun Q => edgesWithin (symmDiff I F) Q)
          (edgesWithin (symmDiff I F) K) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_symmDiff]
      have hdisj : ∀ Q ∈ S, e ∈ edgesWithin (symmDiff I F) Q →
          e ∉ edgesWithin (symmDiff I F) K := fun Q hQ he1 he2 => by
        obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v => ⟨u, v, rfl⟩) e
        exact Finset.disjoint_left.mp
          (symmDiffCompsOf_pairwiseDisjoint (hS' hQ) hKc (fun h => hKS (h ▸ hQ)))
          ((Finset.mem_filter.mp he1).2 u (Sym2.mem_mk_left _ _))
          ((Finset.mem_filter.mp he2).2 u (Sym2.mem_mk_left _ _))
      grind
    rw [hbi, ← symmDiff_assoc, ← symmDiff_assoc]
    exact ⟨by simpa [hsd_eq] using hfl.1, by simpa [hsd_eq] using hfl.2⟩

omit [LinearOrder V] in
/-- After flipping a set `D` of components disjoint from `Q`, the resulting matching contains
`edgesWithin (I \ F) Q` and has no other edge incident to any vertex of `Q`. -/
theorem not_touch_of_flipComps_sdiff {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {D : Finset (Finset V)} (hD : D ⊆ symmDiffCompsOf (symmDiff I F))
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F)) (h2 : 2 ≤ Q.card) (hQD : Q ∉ D) :
    let M := symmDiff I (D.biUnion fun Q' => edgesWithin (symmDiff I F) Q')
    edgesWithin (I \ F) Q ⊆ M ∧ ∀ e ∈ M \ edgesWithin (I \ F) Q, ∀ v ∈ Q, v ∉ e := by
  have hdisjD : ∀ Q' ∈ D, ∀ e ∈ edgesWithin (symmDiff I F) Q', ∀ v ∈ Q, v ∉ e :=
    fun Q' hQ' e he v hvQ hve => Finset.disjoint_left.mp
      (symmDiffCompsOf_pairwiseDisjoint hQ (hD hQ') (fun h => hQD (h ▸ hQ')))
      hvQ ((Finset.mem_filter.mp he).2 v hve)
  refine ⟨fun e he => ?_, fun e he v hvQ hve => ?_⟩
  · obtain ⟨heIF, heQ⟩ := Finset.mem_filter.mp he
    refine Finset.mem_symmDiff.mpr (Or.inl ⟨(Finset.mem_sdiff.mp heIF).1, fun hbi => ?_⟩)
    obtain ⟨Q', hQ'D, heQ'⟩ := Finset.mem_biUnion.mp hbi
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v => ⟨u, v, rfl⟩) e
    exact hdisjD Q' hQ'D s(u, v) heQ' u (heQ u (Sym2.mem_mk_left _ _)) (Sym2.mem_mk_left _ _)
  · obtain ⟨heM, henot⟩ := Finset.mem_sdiff.mp he
    by_cases hsd : e ∈ symmDiff I F
    · have heQ : ∀ x ∈ e, x ∈ Q := by
        induction e using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := (Finset.mem_symmDiff.mp hsd).elim
          (fun h => G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hI.1 h.1)))
          (fun h => G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hF.1 h.1)))
        intro z hz
        rcases Sym2.mem_iff.mp hve with rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hvQ
        · exact symmDiffCompsOf_closed hQ hvQ hsd hxy
        · exact symmDiffCompsOf_closed hQ hvQ (by simpa [Sym2.eq_swap] using hsd) hxy.symm
        · exact hvQ
      have hnotD : e ∉ D.biUnion fun Q' => edgesWithin (symmDiff I F) Q' := fun hbi => by
        obtain ⟨Q', hQ'D, heQ'⟩ := Finset.mem_biUnion.mp hbi
        exact hdisjD Q' hQ'D e heQ' v hvQ hve
      have heI : e ∈ I :=
        (Finset.mem_symmDiff.mp heM).elim (fun h => h.1) (fun h => (hnotD h.1).elim)
      have heNotF : e ∉ F :=
        (Finset.mem_symmDiff.mp hsd).elim (fun h => h.2) (fun h => (h.2 heI).elim)
      exact henot (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heI, heNotF⟩, heQ⟩)
    · have heIF : e ∈ I ∧ e ∈ F := by
        rcases Finset.mem_symmDiff.mp heM with ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨h, by_contra fun hn => hsd (Finset.mem_symmDiff.mpr (Or.inl ⟨h, hn⟩))⟩
        · obtain ⟨_, _, heQ'⟩ := Finset.mem_biUnion.mp h
          exact (hsd (Finset.mem_filter.mp heQ').1).elim
      obtain ⟨w, hwQ, hvw⟩ := Finset.exists_mem_ne (show 1 < Q.card by omega) v
      obtain ⟨u, hadj⟩ := (symmDiffCompsOf_connected hQ hvQ hwQ).nonempty_neighborSet_left
        (fun h => hvw (congrArg Subtype.val h).symm)
      have hsd' : s(v, u.val) ∈ symmDiff I F := by
        simpa [symmDiffGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_symmDiff,
          Set.mem_symmDiff] using hadj.1
      rcases Finset.mem_symmDiff.mp hsd' with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact hI.2 e heIF.1 s(v, u.val) h1 (fun h => h2' (h ▸ heIF.2)) v ⟨hve, Sym2.mem_mk_left _ _⟩
      · exact hF.2 e heIF.2 s(v, u.val) h1 (fun h => h2' (h ▸ heIF.1)) v ⟨hve, Sym2.mem_mk_left _ _⟩

omit [Fintype V] [LinearOrder V] in
private theorem isAltVertexList_append_closing {I F : Finset (Sym2 V)} {v₀ : V} :
    ∀ (l : List V) (b : Bool) (hl : l ≠ []), IsAltVertexList I F b l →
      (if (l.length - 1) % 2 = 0 then s(l.getLast hl, v₀) ∈ (if b then I \ F else F \ I)
        else s(l.getLast hl, v₀) ∈ (if !b then I \ F else F \ I)) →
      IsAltVertexList I F b (l ++ [v₀])
  | [], _, hl, _, _ => (hl rfl).elim
  | [a], b, _, _, hlast => by cases b <;> simpa [IsAltVertexList] using hlast
  | a :: c :: r, b, _, hl, hlast => by
    have hstep : IsAltVertexList I F (!b) ((c :: r) ++ [v₀]) := by
      refine isAltVertexList_append_closing (c :: r) (!b) (List.cons_ne_nil _ _) ?_ ?_
      · cases b <;> exact hl.2
      · simp only [List.length_cons, Nat.add_sub_cancel, Bool.not_not] at hlast ⊢
        split_ifs at hlast ⊢ <;> first | exact hlast | omega
    cases b <;> exact ⟨hl.1, hstep⟩

private theorem symmDiffCompVertices_cycle_rot_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : symmDiffCompEndpoints I F Q = ∅) (h2 : 2 ≤ Q.card) :
    ∃ v₀ v₁ rest,
      symmDiffCompVertices I F Q = v₀ :: v₁ :: rest ∧
      let ws := v₁ :: rest ++ [v₀]
      ws.Nodup ∧ ws.toFinset = Q ∧ IsAltVertexList I F false ws ∧
      s(v₀, v₁) ∈ edgesWithin (I \ F) Q ∧ s(v₀, v₁) ∉ listEdges ws ∧
      v₀ < v₁ ∧ edgesWithin (symmDiff I F) Q = insert s(v₀, v₁) (listEdges ws) := by
  obtain ⟨hnd, h4, hev, halt, htoFin, hne, hhd, hret⟩ :=
    symmDiffCompVertices_cycle_spec hI hF hQ hE h2
  obtain ⟨v₀, tl, hcv1⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨v₁, rest, hcv2⟩ := List.exists_cons_of_ne_nil (l := tl) fun h => by simp [hcv1, h] at h4
  have hcv : symmDiffCompVertices I F Q = v₀ :: v₁ :: rest := hcv1.trans (congrArg _ hcv2)
  rw [hcv] at htoFin
  have hnd0 := List.nodup_cons.mp (hcv ▸ hnd)
  have hrest_ne : rest ≠ [] := fun h => by simp [hcv, h] at h4
  have hgl_mem : (v₁ :: rest).getLast (List.cons_ne_nil _ _) ∈ rest :=
    List.getLast_cons hrest_ne ▸ List.getLast_mem hrest_ne
  have h01_not_ws : s(v₀, v₁) ∉ listEdges (v₁ :: rest ++ [v₀]) := by
    rw [listEdges_append_singleton (v₁ :: rest) (List.cons_ne_nil _ _) v₀, Finset.mem_insert,
      not_or]
    exact ⟨fun h => (Sym2.eq_iff.mp h).elim
        (fun h1 => hnd0.1 (List.mem_cons_of_mem v₁ (h1.1 ▸ hgl_mem)))
        (fun h2' => (List.nodup_cons.mp hnd0.2).1 (h2'.2 ▸ hgl_mem)),
      fun hm => hnd0.1 (mem_of_mem_listEdges hm (Sym2.mem_mk_left v₀ v₁))⟩
  have hmin : Q.min' (Finset.card_pos.mp (by omega)) = v₀ := by simpa [hcv] using hhd.symm
  have hodd : rest.length % 2 = 0 := Nat.even_iff.mp (by simpa [hcv, Nat.even_add_one] using hev)
  exact ⟨v₀, v₁, rest, hcv,
    List.nodup_append.mpr ⟨hnd0.2, List.nodup_singleton v₀, fun x hx y hy h =>
      hnd0.1 ((h.trans (List.mem_singleton.mp hy)) ▸ hx)⟩,
    Finset.ext fun _ => by
      simp only [← htoFin, List.mem_toFinset, (List.perm_append_singleton v₀ _).mem_iff],
    isAltVertexList_append_closing (v₁ :: rest) false (List.cons_ne_nil _ _) (hcv ▸ halt).2 (by
      simpa [List.length_cons, hodd, hcv, List.getLast_cons, hmin] using hret),
    Finset.mem_filter.mpr ⟨(hcv ▸ halt).1, fun x hx => htoFin ▸ List.mem_toFinset.mpr
      (by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp)⟩,
    h01_not_ws,
    lt_of_le_of_ne (hmin ▸ Finset.min'_le Q v₁ (htoFin ▸ List.mem_toFinset.mpr (by simp)))
      (fun h => hnd0.1 (h ▸ List.mem_cons_self)),
    edgesWithin_eq_listEdges_cycle hI hF hQ hE h2 hcv⟩

omit [LinearOrder V] in
private theorem altOddEdges_subset_and_disj
    {I F M₁ : Finset (Sym2 V)} {Q : Finset V} {ws : List V}
    (hws_fin : ∀ v ∈ ws, v ∈ Q) (hws_alt : IsAltVertexList I F false ws)
    (hsubI : ∀ e ∈ edgesWithin (I \ F) Q, e ∈ listEdges ws → e ∈ M₁)
    (hmem_ws : ∀ e ∈ M₁, e ∈ edgesWithin (I \ F) Q → e ∈ listEdges ws)
    (hdisj : ∀ e ∈ M₁ \ edgesWithin (I \ F) Q, ∀ v ∈ Q, v ∉ e) :
    altOddEdges ws ⊆ M₁ ∧ ∀ e ∈ M₁ \ altOddEdges ws, ∀ v ∈ ws, v ∉ e := by
  refine ⟨fun e he => hsubI e (Finset.mem_filter.mpr
      ⟨(altEven_odd_subset_of_isAltVertexList hws_alt).2 he, fun x hx =>
        hws_fin x (List.mem_of_mem_tail (altOddEdges_subset_tail he x hx))⟩)
      (listEdges_eq_even_union_odd ws ▸ Finset.mem_union_right _ he),
    fun e he v hv hve => ?_⟩
  obtain ⟨heM₁, henot⟩ := Finset.mem_sdiff.mp he
  by_cases heQ : e ∈ edgesWithin (I \ F) Q
  · have hews := listEdges_eq_even_union_odd ws ▸ hmem_ws e heM₁ heQ
    exact (Finset.mem_sdiff.mp ((altEven_odd_subset_of_isAltVertexList hws_alt).1
      ((Finset.mem_union.mp hews).resolve_right henot))).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1).1
  · exact hdisj e (Finset.mem_sdiff.mpr ⟨heM₁, heQ⟩) v (hws_fin v hv) hve

omit [LinearOrder V] in
private theorem flipCompSet_eq_of_erase_insert
    {I F M₀ : Finset (Sym2 V)} {Q : Finset V} {e₀ : Sym2 V} {ws : List V}
    (he₀M₀ : e₀ ∈ M₀) (he₀_not : e₀ ∉ listEdges ws)
    (hEQ : edgesWithin (symmDiff I F) Q = insert e₀ (listEdges ws)) :
    symmDiff (M₀.erase e₀) (listEdges ws) = flipCompSet I F Q M₀ := by
  ext e
  simp only [flipCompSet, hEQ, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
  by_cases h1 : e = e₀
  · simp [h1, he₀M₀, he₀_not]
  · simp [h1]

private theorem canonicalPathStepSpec_of_unwindFFirst {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F M₀ M₁ : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} {ws : List V} (hws_nd : ws.Nodup) (hws_alt : IsAltVertexList I F false ws)
    (hwsQ : ∀ v ∈ ws, v ∈ Q) (hM₁ : IsEdgeMatching G M₁) (hodd : altOddEdges ws ⊆ M₁)
    (hdisj : ∀ e ∈ M₁ \ altOddEdges ws, ∀ v ∈ ws, v ∉ e)
    (hflip : symmDiff M₁ (listEdges ws) = flipCompSet I F Q M₀)
    (hout_lift : ∀ {A B : Finset (Sym2 V)},
      (∀ e ∉ listEdges ws, (e ∈ A ↔ e ∈ M₁) ∧ (e ∈ B ↔ e ∈ M₁)) →
      ∀ e ∉ edgesWithin (symmDiff I F) Q, (e ∈ A ↔ e ∈ M₀) ∧ (e ∈ B ↔ e ∈ M₀))
    (hshift : ∀ {A B : Finset (Sym2 V)} {r : ℕ} (hr : r + 2 < ws.length),
      (∀ e ∉ listEdges ws, (e ∈ A ↔ e ∈ M₁) ∧ (e ∈ B ↔ e ∈ M₁)) →
      IsEdgeMatching G (symmDiff (listEdges ws) ((A ∪ B) ∩ listEdges ws)) →
      (∀ (hpos : 0 < ws.length) (f : Sym2 V),
        f ∈ symmDiff (listEdges ws) ((A ∪ B) ∩ listEdges ws) → ws[0]'hpos ∉ f) →
      ∃ (ps : List V) (hne : ps ≠ []) (r' : ℕ) (hr' : r' + 2 < ps.length),
        ps.Nodup ∧ ps.toFinset = Q ∧
        s(ps[r'], ps[r' + 1]) = s(ws[r], ws[r + 1]) ∧
        s(ps[r' + 1], ps[r' + 2]) = s(ws[r + 1], ws[r + 2]) ∧
        ShiftStepKind G I F Q A B ps hne) :
    IsWalk (unwindFFirstSets M₁ ws) M₁ (flipCompSet I F Q M₀) ∧
    ∀ t ∈ unwindFFirstSets M₁ ws, CanonicalPathStepSpec G I F Q M₀ t.1 t.2 := by
  have ⟨hwalk1, hsteps1⟩ := isWalk_unwindFFirstSets hF ws M₁ hws_nd hws_alt hM₁ hodd hdisj
  have hcomp1 := unwindFFirstSets_comp_matching hI hF ws M₁ hws_nd hws_alt hM₁ hodd hdisj
  refine ⟨hflip ▸ hwalk1, fun t ht => ?_⟩
  obtain ⟨ht1, ht2, htout, htkind⟩ := hsteps1 t ht
  refine ⟨ht1, ht2, hout_lift htout, ?_⟩
  rcases htkind with ⟨e, he, hnot, hinc, ht2_eq, hend⟩ |
    ⟨r, hr, he, he', hnot, hmem', hinc, ht2_eq⟩
  · exact Or.inr (Or.inl ⟨e, Finset.mem_filter.mpr
      ⟨(altEven_odd_subset_of_isAltVertexList hws_alt).1 he, fun x hx =>
        hwsQ x (altEvenEdges_subset_mem he x hx)⟩,
      hnot, hinc, ht2_eq, hend.trans hflip⟩)
  · have ⟨hcm, hfree⟩ := hcomp1 t ht ⟨s(ws[r + 1], ws[r + 2]), Finset.mem_sdiff.mpr ⟨hmem', by
      rw [ht2_eq, Finset.mem_insert, not_or]
      exact ⟨fun h => hnot (h ▸ hmem'), Finset.notMem_erase _ _⟩⟩⟩
    obtain ⟨ps, hne, r', hr', hps_nd, hps_fin, he_eq, he'_eq, hkind⟩ :=
      hshift hr htout hcm hfree
    exact Or.inr (Or.inr ⟨ps, hne, r', hr', hps_nd, hps_fin,
      he_eq ▸ Finset.mem_filter.mpr ⟨(altEven_odd_subset_of_isAltVertexList hws_alt).1 he,
        fun x hx => hwsQ x (altEvenEdges_subset_mem he x hx)⟩,
      he'_eq ▸ Finset.mem_filter.mpr ⟨(altEven_odd_subset_of_isAltVertexList hws_alt).2 he',
        fun x hx => hwsQ x (List.mem_of_mem_tail (altOddEdges_subset_tail he' x hx))⟩,
      he_eq ▸ hnot, he'_eq ▸ hmem', he_eq ▸ he'_eq ▸ hinc, he_eq ▸ he'_eq ▸ ht2_eq, hkind⟩)

private theorem unwindCompSets_cons_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F M₀ : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} {e₀ : Sym2 V} {ws : List V} (hws_nd : ws.Nodup)
    (hws_alt : IsAltVertexList I F false ws) (hwsQ : ∀ v ∈ ws, v ∈ Q)
    (he₀Q : e₀ ∈ edgesWithin (I \ F) Q) (he₀_not : e₀ ∉ listEdges ws)
    (hEQ : edgesWithin (symmDiff I F) Q = insert e₀ (listEdges ws))
    (hM₀ : IsEdgeMatching G M₀) (hsubI : edgesWithin (I \ F) Q ⊆ M₀)
    (hdisj : ∀ e ∈ M₀ \ edgesWithin (I \ F) Q, ∀ v ∈ Q, v ∉ e)
    (hshift : ∀ {A B : Finset (Sym2 V)} {r : ℕ} (hr : r + 2 < ws.length),
      e₀ ∉ A ∪ B →
      IsEdgeMatching G (symmDiff (listEdges ws) ((A ∪ B) ∩ listEdges ws)) →
      (∀ (hpos : 0 < ws.length) (f : Sym2 V),
        f ∈ symmDiff (listEdges ws) ((A ∪ B) ∩ listEdges ws) → ws[0]'hpos ∉ f) →
      ∃ (ps : List V) (hne : ps ≠ []) (r' : ℕ) (hr' : r' + 2 < ps.length),
        ps.Nodup ∧ ps.toFinset = Q ∧
        s(ps[r'], ps[r' + 1]) = s(ws[r], ws[r + 1]) ∧
        s(ps[r' + 1], ps[r' + 2]) = s(ws[r + 1], ws[r + 2]) ∧
        ShiftStepKind G I F Q A B ps hne) :
    IsWalk ((M₀, M₀.erase e₀) :: unwindFFirstSets (M₀.erase e₀) ws) M₀ (flipCompSet I F Q M₀) ∧
    ∀ t ∈ (M₀, M₀.erase e₀) :: unwindFFirstSets (M₀.erase e₀) ws,
      CanonicalPathStepSpec G I F Q M₀ t.1 t.2 := by
  have he₀M₀ : e₀ ∈ M₀ := hsubI he₀Q
  have hM₁ : IsEdgeMatching G (M₀.erase e₀) := edgeMatching_subset hM₀ (Finset.erase_subset _ _)
  have ⟨hodd₁, hdisj₁⟩ := altOddEdges_subset_and_disj hwsQ hws_alt
    (fun e he hews => Finset.mem_erase.mpr ⟨fun h : e = e₀ => he₀_not (h ▸ hews), hsubI he⟩)
    (fun e heM₁ heQ => (Finset.mem_insert.mp (hEQ ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1)),
        (Finset.mem_filter.mp heQ).2⟩)).resolve_left (Finset.mem_erase.mp heM₁).1)
    (fun e he => hdisj e (Finset.mem_sdiff.mpr
      ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2⟩))
  have ⟨hwalk1, hsteps1⟩ := canonicalPathStepSpec_of_unwindFFirst hI hF hws_nd hws_alt hwsQ
    hM₁ hodd₁ hdisj₁ (flipCompSet_eq_of_erase_insert he₀M₀ he₀_not hEQ) (fun htout e he => by
      rw [hEQ, Finset.mem_insert, not_or] at he
      have ⟨h1, h2'⟩ := htout e he.2
      simp only [Finset.mem_erase, he.1, ne_eq, not_false_eq_true, true_and] at h1 h2'
      exact ⟨h1, h2'⟩)
    (fun hr htout hcm hfree => hshift hr (fun h => (Finset.mem_union.mp h).elim
      (fun h1 => Finset.notMem_erase _ _ ((htout _ he₀_not).1.mp h1))
      (fun h2' => Finset.notMem_erase _ _ ((htout _ he₀_not).2.mp h2'))) hcm hfree)
  refine ⟨⟨rfl, hwalk1⟩, fun t ht => ?_⟩
  rcases List.mem_cons.mp ht with rfl | ht'
  · exact ⟨hM₀, hM₁, fun e he => ⟨Iff.rfl, by
      simp [show e ≠ e₀ from fun h => he (h ▸ hEQ ▸ Finset.mem_insert_self _ _)]⟩,
      Or.inl ⟨e₀, he₀Q, he₀M₀, rfl, rfl⟩⟩
  · exact hsteps1 t ht'

private theorem unwindCompSets_cycle_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F M₀ : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : symmDiffCompEndpoints I F Q = ∅) (h2 : 2 ≤ Q.card)
    (hM₀ : IsEdgeMatching G M₀) (hsubI : edgesWithin (I \ F) Q ⊆ M₀)
    (hdisj : ∀ e ∈ M₀ \ edgesWithin (I \ F) Q, ∀ v ∈ Q, v ∉ e) :
    IsWalk (unwindCompSets I F Q M₀) M₀ (flipCompSet I F Q M₀) ∧
    ∀ t ∈ unwindCompSets I F Q M₀, CanonicalPathStepSpec G I F Q M₀ t.1 t.2 := by
  obtain ⟨v₀, v₁, rest, hcv, hws_nd, hws_fin, hws_alt, h01Q, h01_not_ws, hlt, hEQ⟩ :=
    symmDiffCompVertices_cycle_rot_spec hI hF hQ hE h2
  set ws := v₁ :: rest ++ [v₀]
  rw [show unwindCompSets I F Q M₀ =
      (M₀, M₀.erase s(v₀, v₁)) :: unwindFFirstSets (M₀.erase s(v₀, v₁)) ws by
    simp [unwindCompSets, hcv, hE, ws]]
  refine unwindCompSets_cons_spec hI hF hws_nd hws_alt
    (fun v hv => hws_fin ▸ List.mem_toFinset.mpr hv) h01Q h01_not_ws hEQ hM₀ hsubI hdisj
    fun {A B r} hr h01_not_AB hcm _ =>
      ⟨ws, List.cons_ne_nil _ _, r, hr, hws_nd, hws_fin, rfl, rfl,
        Or.inr ⟨hE, by simpa [ws] using h01Q, by simpa [ws] using h01_not_AB,
          ⟨v₀, v₁, rest, hcv, by simp [ws]⟩,
          by simpa [ws, hEQ] using (Finset.erase_insert h01_not_ws).symm,
          by simpa [ws] using hlt, hcm⟩⟩

private theorem unwindCompSets_openPath_I_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F M₀ : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F))
    (hE : (symmDiffCompEndpoints I F Q).Nonempty)
    {v₀ v₁ : V} {rest : List V} (hcv : symmDiffCompVertices I F Q = v₀ :: v₁ :: rest)
    (h01I : s(v₀, v₁) ∈ I) (hM₀ : IsEdgeMatching G M₀) (hsubI : edgesWithin (I \ F) Q ⊆ M₀)
    (hdisj : ∀ e ∈ M₀ \ edgesWithin (I \ F) Q, ∀ v ∈ Q, v ∉ e) :
    IsWalk (unwindCompSets I F Q M₀) M₀ (flipCompSet I F Q M₀) ∧
    ∀ t ∈ unwindCompSets I F Q M₀, CanonicalPathStepSpec G I F Q M₀ t.1 t.2 := by
  obtain ⟨hnd, _, htoFin, _, _, hlt, u₀, u₁, ur, hcv', halt'⟩ :=
    symmDiffCompVertices_openPath_spec hI hF hQ hE
  have hEQ := edgesWithin_eq_listEdges_path hI hF hQ hE
  obtain ⟨rfl, rfl, rfl⟩ : v₀ = u₀ ∧ v₁ = u₁ ∧ rest = ur := by simpa [hcv] using hcv'
  have halt : IsAltVertexList I F true (v₀ :: v₁ :: rest) := by simpa [hcv, h01I] using halt'
  have hnd0 := List.nodup_cons.mp (hcv ▸ hnd)
  have hEQ' : edgesWithin (symmDiff I F) Q = insert s(v₀, v₁) (listEdges (v₁ :: rest)) := by
    simpa only [hcv, listEdges] using hEQ
  have h01_not_ws : s(v₀, v₁) ∉ listEdges (v₁ :: rest) := fun hm =>
    hnd0.1 (mem_of_mem_listEdges hm (Sym2.mem_mk_left v₀ v₁))
  rw [show unwindCompSets I F Q M₀ =
      (M₀, M₀.erase s(v₀, v₁)) :: unwindFFirstSets (M₀.erase s(v₀, v₁)) (v₁ :: rest) by
    simp [unwindCompSets, hcv, hE.ne_empty, h01I]]
  refine unwindCompSets_cons_spec hI hF hnd0.2 halt.2
    (fun v hv => htoFin ▸ List.mem_toFinset.mpr (hcv.symm ▸ List.mem_cons_of_mem v₀ hv))
    (Finset.mem_filter.mpr ⟨halt.1, fun x hx => htoFin ▸ List.mem_toFinset.mpr
      (by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [hcv])⟩)
    h01_not_ws hEQ' hM₀ hsubI hdisj fun {A B r} hr h01_not_AB hcm hfree => ?_
  have hbig : symmDiff (edgesWithin (symmDiff I F) Q) ((A ∪ B) ∩ edgesWithin (symmDiff I F) Q) =
      insert s(v₀, v₁) (symmDiff (listEdges (v₁ :: rest)) ((A ∪ B) ∩ listEdges (v₁ :: rest))) := by
    ext f
    simp only [hEQ', Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_insert]
    by_cases hf : f = s(v₀, v₁) <;> simp [hf, h01_not_AB, h01_not_ws]
  exact ⟨v₀ :: v₁ :: rest, List.cons_ne_nil _ _, r + 1, Nat.succ_lt_succ hr, hcv ▸ hnd,
    hcv ▸ htoFin, rfl, rfl, Or.inl ⟨hE, (hcv ▸ hEQ).symm, by simpa [hcv] using hlt,
      hbig ▸ isEdgeMatching_insert_disjoint_listEdges hI hnd0.1 h01I hcm
        (fun _ hf => (Finset.mem_symmDiff.mp hf).elim (fun h => h.1)
          (fun h => (Finset.mem_inter.mp h.1).2)) (fun f hf => hfree (by simp) f hf)⟩⟩

/-- Walk connectivity and step specification for unwinding any nontrivial component `Q` of
`I ∆ F`. -/
theorem unwindCompSets_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F M₀ : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff I F)) (h2 : 2 ≤ Q.card)
    (hM₀ : IsEdgeMatching G M₀) (hsubI : edgesWithin (I \ F) Q ⊆ M₀)
    (hdisj : ∀ e ∈ M₀ \ edgesWithin (I \ F) Q, ∀ v ∈ Q, v ∉ e) :
    IsWalk (unwindCompSets I F Q M₀) M₀ (flipCompSet I F Q M₀) ∧
    ∀ t ∈ unwindCompSets I F Q M₀, CanonicalPathStepSpec G I F Q M₀ t.1 t.2 := by
  by_cases hE : (symmDiffCompEndpoints I F Q).Nonempty
  · obtain ⟨hnd, _, htoFin, hne, _, hlt, v₀, v₁, rest, hcv, halt'⟩ :=
      symmDiffCompVertices_openPath_spec hI hF hQ hE
    by_cases h01I : s(v₀, v₁) ∈ I
    · exact unwindCompSets_openPath_I_spec hI hF hQ hE hcv h01I hM₀ hsubI hdisj
    · have halt : IsAltVertexList I F false (symmDiffCompVertices I F Q) := by
        simpa [h01I] using halt'
      have hEQ := edgesWithin_eq_listEdges_path hI hF hQ hE
      set vs := symmDiffCompVertices I F Q
      have ⟨hodd, hdisj'⟩ := altOddEdges_subset_and_disj
        (fun v hv => htoFin ▸ List.mem_toFinset.mpr hv) halt (fun e he _ => hsubI he)
        (fun e _ heQ => hEQ ▸ Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr
          (Or.inl (Finset.mem_sdiff.mp (Finset.mem_filter.mp heQ).1)),
          (Finset.mem_filter.mp heQ).2⟩) hdisj
      rw [show unwindCompSets I F Q M₀ = unwindFFirstSets M₀ vs by
        simp [unwindCompSets, hcv, hE.ne_empty, h01I, vs]]
      exact canonicalPathStepSpec_of_unwindFFirst hI hF hnd halt
        (fun v hv => htoFin ▸ List.mem_toFinset.mpr hv) hM₀ hodd hdisj'
        (by simp [flipCompSet, hEQ]) (fun htout e he => htout e (hEQ ▸ he))
        fun {A B r} hr _ hcm _ =>
          ⟨vs, hne, r, hr, hnd, htoFin, rfl, rfl,
            Or.inl ⟨hE, hEQ.symm, hlt, by simpa [hEQ] using hcm⟩⟩
  · exact unwindCompSets_cycle_spec hI hF hQ (Finset.not_nonempty_iff_eq_empty.mp hE) h2 hM₀
      hsubI hdisj

private theorem unwindCompList_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : Finset (Sym2 V)} (hI : IsEdgeMatching G I) (hF : IsEdgeMatching G F) :
    ∀ (Qs : List (Finset V)) (D : Finset (Finset V)),
      D ⊆ symmDiffCompsOf (symmDiff I F) → Qs.Nodup →
      (∀ Q ∈ Qs, Q ∈ symmDiffCompsOf (symmDiff I F) ∧ 2 ≤ Q.card ∧ Q ∉ D) →
      let M := symmDiff I (D.biUnion fun Q => edgesWithin (symmDiff I F) Q)
      IsWalk (unwindCompList I F Qs M) M
        (symmDiff I ((D ∪ Qs.toFinset).biUnion fun Q => edgesWithin (symmDiff I F) Q)) ∧
      ∀ t ∈ unwindCompList I F Qs M,
        ∃ pref Q suff, Qs = pref ++ Q :: suff ∧
          CanonicalPathStepSpec G I F Q
            (symmDiff I ((D ∪ pref.toFinset).biUnion fun Q' => edgesWithin (symmDiff I F) Q'))
            t.1 t.2
  | [], D, _, _, _ => ⟨by simp [unwindCompList], fun _ h => by simp [unwindCompList] at h⟩
  | Q :: Qs, D, hD, hnd, hall => by
    have hnd0 := List.nodup_cons.mp hnd
    have ⟨hQc, h2, hQD⟩ := hall Q List.mem_cons_self
    set M := symmDiff I (D.biUnion fun Q' => edgesWithin (symmDiff I F) Q')
    have hM := (flipComps_isEdgeMatching hI hF hD).1
    have ⟨hsubI, hdisj⟩ := not_touch_of_flipComps_sdiff hI hF hD hQc h2 hQD
    have ⟨hw1, hs1⟩ := unwindCompSets_spec hI hF hQc h2 hM hsubI hdisj
    have hD' : insert Q D ⊆ symmDiffCompsOf (symmDiff I F) :=
      Finset.insert_subset_iff.mpr ⟨hQc, hD⟩
    have hflip_bi : flipCompSet I F Q M =
        symmDiff I ((insert Q D).biUnion fun Q' => edgesWithin (symmDiff I F) Q') :=
      symmDiff_biUnion_insert_eq hD hQc hQD
    have ⟨hw2, hs2⟩ := unwindCompList_spec hI hF Qs (insert Q D) hD' hnd0.2 fun K hK => by
      have ⟨hKc, h2K, hKD⟩ := hall K (List.mem_cons_of_mem Q hK)
      exact ⟨hKc, h2K, fun h => (Finset.mem_insert.mp h).elim (fun heq => hnd0.1 (heq ▸ hK)) hKD⟩
    have hunion : insert Q D ∪ Qs.toFinset = D ∪ (Q :: Qs).toFinset := by
      ext K
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [← hflip_bi, hunion] at hw2
    refine ⟨isWalk_append hw1 hw2, fun t ht => ?_⟩
    rcases List.mem_append.mp ht with h1 | h2'
    · exact ⟨[], Q, Qs, rfl, by simpa [M] using hs1 t h1⟩
    · rw [hflip_bi] at h2'
      obtain ⟨pref, K, suff, hsplit, hspec⟩ := hs2 t h2'
      have hun : insert Q D ∪ pref.toFinset = D ∪ (Q :: pref).toFinset := by
        ext X
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      exact ⟨Q :: pref, K, suff, by simp [hsplit], by simpa [hun] using hspec⟩

private theorem unwindCompList_ordered_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (I F : GraphMatching G) :
    let Qs := orderedNontrivSymmDiffComps (symmDiff I.val F.val)
    IsWalk (unwindCompList I.val F.val Qs I.val) I.val F.val ∧
    ∀ t ∈ unwindCompList I.val F.val Qs I.val,
      ∃ pref Q suff, Qs = pref ++ Q :: suff ∧
        CanonicalPathStepSpec G I.val F.val Q
          (symmDiff I.val (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q'))
          t.1 t.2 := by
  have ⟨hnd, hmem⟩ := orderedNontrivSymmDiffComps_spec (symmDiff I.val F.val)
  have ⟨hw, hs⟩ := unwindCompList_spec I.property F.property
    (orderedNontrivSymmDiffComps (symmDiff I.val F.val)) ∅ (Finset.empty_subset _) hnd
    (fun Q hQ => ⟨((hmem Q).mp hQ).1, ((hmem Q).mp hQ).2, Finset.notMem_empty Q⟩)
  have hI0 : symmDiff I.val
      ((∅ : Finset (Finset V)).biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q') =
      I.val := by
    rw [Finset.biUnion_empty, ← Finset.bot_eq_empty, symmDiff_bot]
  have hcov : ((∅ ∪ (orderedNontrivSymmDiffComps (symmDiff I.val F.val)).toFinset).biUnion
      fun Q => edgesWithin (symmDiff I.val F.val) Q) = symmDiff I.val F.val := by
    ext e
    simp only [Finset.empty_union, Finset.mem_biUnion, List.mem_toFinset]
    exact ⟨fun ⟨_, _, he⟩ => (Finset.mem_filter.mp he).1,
      fun he => exists_comp_of_mem_symmDiff I.property F.property he⟩
  have hend : symmDiff I.val
      ((∅ ∪ (orderedNontrivSymmDiffComps (symmDiff I.val F.val)).toFinset).biUnion
        fun Q => edgesWithin (symmDiff I.val F.val) Q) = F.val := by
    rw [hcov, symmDiff_symmDiff_cancel_left]
  rw [hI0, hend] at hw
  rw [hI0] at hs
  refine ⟨hw, fun t ht => ?_⟩
  obtain ⟨pref, Q, suff, hsplit, hspec⟩ := hs t ht
  simp only [Finset.empty_union] at hspec
  exact ⟨pref, Q, suff, hsplit, hspec⟩

/-- Exact component-prefix and step-type classification for every transition `t` on
`monomerDimerCanonicalPath G I F`. -/
theorem canonicalPath_step_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : GraphMatching G} {t : GraphMatching G × GraphMatching G}
    (ht : t ∈ monomerDimerCanonicalPath G I F) :
    ∃ pref Q suff,
      orderedNontrivSymmDiffComps (symmDiff I.val F.val) = pref ++ Q :: suff ∧
      Q ∈ symmDiffCompsOf (symmDiff I.val F.val) ∧ 2 ≤ Q.card ∧
      pref.toFinset ⊆ symmDiffCompsOf (symmDiff I.val F.val) ∧ Q ∉ pref.toFinset ∧
      CanonicalPathStepSpec G I.val F.val Q
        (symmDiff I.val (pref.toFinset.biUnion fun Q' => edgesWithin (symmDiff I.val F.val) Q'))
        t.1.val t.2.val := by
  obtain ⟨u, hu, htu⟩ := List.mem_map.mp ht
  have ⟨hnd, hmem⟩ := orderedNontrivSymmDiffComps_spec (symmDiff I.val F.val)
  obtain ⟨pref, Q, suff, hsplit, hspec⟩ := (unwindCompList_ordered_spec I F).2 u hu
  have hQmem : Q ∈ orderedNontrivSymmDiffComps (symmDiff I.val F.val) := by
    rw [hsplit]
    simp
  have hsub : pref.toFinset ⊆ symmDiffCompsOf (symmDiff I.val F.val) := fun K hK =>
    ((hmem K).mp (hsplit.symm ▸ List.mem_append_left _ (List.mem_toFinset.mp hK))).1
  have hQnot : Q ∉ pref.toFinset := fun h => by
    rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 Q (List.mem_toFinset.mp h) Q List.mem_cons_self rfl
  rw [← htu]
  exact ⟨pref, Q, suff, hsplit, ((hmem Q).mp hQmem).1, ((hmem Q).mp hQmem).2, hsub, hQnot, by
    simpa [toGraphMatching_val hspec.matchA, toGraphMatching_val hspec.matchB] using hspec⟩

/-- `monomerDimerCanonicalPath G I F` is a valid directed walk from `I` to `F`. -/
theorem isWalk_monomerDimerCanonicalPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (I F : GraphMatching G) : IsWalk (monomerDimerCanonicalPath G I F) I F := by
  have hmap : ∀ (es : List (Finset (Sym2 V) × Finset (Sym2 V))) (a b : Finset (Sym2 V)),
      IsWalk es a b →
      IsWalk (es.map fun t => (toGraphMatching G t.1, toGraphMatching G t.2))
        (toGraphMatching G a) (toGraphMatching G b) := by
    intro es
    induction es with
    | nil => exact fun _ _ h => congrArg (toGraphMatching G) h
    | cons e rest ih => exact fun _ _ ⟨h1, h2⟩ => ⟨congrArg (toGraphMatching G) h1, ih e.2 _ h2⟩
  have hwalk := hmap _ I.val F.val (unwindCompList_ordered_spec I F).1
  rwa [Subtype.ext (toGraphMatching_val I.property),
    Subtype.ext (toGraphMatching_val F.property)] at hwalk

private def lyapunov (I F M : Finset (Sym2 V)) : ℕ :=
  ((I \ F) \ M).card + (M ∩ (F \ I)).card

omit [Fintype V] [LinearOrder V] in
private theorem lyapunov_erase {I F M : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ I \ F) (heM : e ∈ M) : lyapunov I F (M.erase e) = lyapunov I F M + 1 := by
  have h1 : (I \ F) \ M.erase e = insert e ((I \ F) \ M) := by
    ext f
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    grind
  have h2 : M.erase e ∩ (F \ I) = M ∩ (F \ I) := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff]
    grind
  have hnot : e ∉ (I \ F) \ M := fun h => (Finset.mem_sdiff.mp h).2 heM
  simp only [lyapunov, h1, h2, Finset.card_insert_of_notMem hnot]
  omega

omit [Fintype V] [LinearOrder V] in
private theorem lyapunov_insert {I F M : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ F \ I) (heM : e ∉ M) : lyapunov I F (insert e M) = lyapunov I F M + 1 := by
  have h1 : (I \ F) \ insert e M = (I \ F) \ M := by
    ext f
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    grind
  have h2 : insert e M ∩ (F \ I) = insert e (M ∩ (F \ I)) := by
    ext f
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff]
    grind
  have hnot : e ∉ M ∩ (F \ I) := fun h => heM (Finset.mem_inter.mp h).1
  simp only [lyapunov, h1, h2, Finset.card_insert_of_notMem hnot]
  omega

private theorem lyapunov_strict_of_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {I F : GraphMatching G} {t : GraphMatching G × GraphMatching G}
    (ht : t ∈ monomerDimerCanonicalPath G I F) :
    lyapunov I.val F.val t.1.val + 1 ≤ lyapunov I.val F.val t.2.val := by
  obtain ⟨_, Q, _, _, _, _, _, _, hspec⟩ := canonicalPath_step_spec ht
  rcases hspec.kind with ⟨e, heQ, heA, hB, _⟩ | ⟨e, heQ, henot, _, hB, _⟩ |
    ⟨ps, _, r, _, _, _, heQ, he'Q, henot, he'A, _, hB, _⟩
  · rw [hB, lyapunov_erase (Finset.mem_filter.mp heQ).1 heA]
  · rw [hB, lyapunov_insert (Finset.mem_filter.mp heQ).1 henot]
  · have hnot' : s(ps[r], ps[r + 1]) ∉ t.1.val.erase s(ps[r + 1], ps[r + 2]) :=
      fun h => henot (Finset.mem_of_mem_erase h)
    rw [hB, lyapunov_insert (Finset.mem_filter.mp heQ).1 hnot',
      lyapunov_erase (Finset.mem_filter.mp he'Q).1 he'A]
    omega

private theorem nodup_and_length_of_lyapunov {S : Type*} {φ : S → ℕ} :
    ∀ {es : List (S × S)} {x y : S}, IsWalk es x y → (∀ e ∈ es, φ e.1 + 1 ≤ φ e.2) →
      es.Nodup ∧ es.length + φ x ≤ φ y ∧ ∀ e ∈ es, φ x ≤ φ e.1
  | [], x, y, hwalk, _ => by
    have hxy : x = y := by simpa [IsWalk] using hwalk
    exact ⟨List.nodup_nil, by simp [hxy], fun _ h => by simp at h⟩
  | (u, v) :: rest, x, y, ⟨hxu, htail⟩, hinc => by
    subst hxu
    have hstep : φ u + 1 ≤ φ v := hinc (u, v) List.mem_cons_self
    have ⟨hnd, hlen, hge⟩ := nodup_and_length_of_lyapunov htail
      (fun e he => hinc e (List.mem_cons_of_mem _ he))
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => by
        have := hge (u, v) hmem
        dsimp only at this
        omega, hnd⟩, by
      simp only [List.length_cons]
      omega, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he'
    · exact le_rfl
    · have := hge e he'
      omega

/-- Every canonical path `monomerDimerCanonicalPath G I F` is simple (contains no repeated
transitions). -/
theorem nodup_monomerDimerCanonicalPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (I F : GraphMatching G) : (monomerDimerCanonicalPath G I F).Nodup :=
  (nodup_and_length_of_lyapunov (φ := fun M : GraphMatching G => lyapunov I.val F.val M.val)
    (isWalk_monomerDimerCanonicalPath G I F) (fun _ ht => lyapunov_strict_of_step ht)).1

/-- Every canonical path has length at most `min (Fintype.card V) G.edgeFinset.card`. -/
theorem length_monomerDimerCanonicalPath_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (I F : GraphMatching G) :
    (monomerDimerCanonicalPath G I F).length ≤ min (Fintype.card V) G.edgeFinset.card := by
  have hlen := (nodup_and_length_of_lyapunov
    (φ := fun M : GraphMatching G => lyapunov I.val F.val M.val)
    (isWalk_monomerDimerCanonicalPath G I F) (fun _ ht => lyapunov_strict_of_step ht)).2.1
  have h0 : lyapunov I.val F.val I.val = 0 := by
    have h1 : (I.val \ F.val) \ I.val = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr Finset.sdiff_subset
    have h2 : I.val ∩ (F.val \ I.val) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right
    simp [lyapunov, h1, h2]
  have hF : lyapunov I.val F.val F.val = (symmDiff I.val F.val).card := by
    have h1 : (I.val \ F.val) \ F.val = I.val \ F.val := Finset.sdiff_idem I.val F.val
    have h2 : F.val ∩ (F.val \ I.val) = F.val \ I.val :=
      Finset.inter_eq_right.mpr Finset.sdiff_subset
    rw [lyapunov, h1, h2, symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hleE : (symmDiff I.val F.val).card ≤ G.edgeFinset.card :=
    Finset.card_le_card fun e he => (Finset.mem_symmDiff.mp he).elim
      (fun h => I.property.1 h.1) (fun h => F.property.1 h.1)
  have hleV : (symmDiff I.val F.val).card ≤ Fintype.card V := by
    have h2I := matchedFinset_card_eq_two_mul I.property ▸ Finset.card_le_univ (matchedFinset I.val)
    have h2F := matchedFinset_card_eq_two_mul F.property ▸ Finset.card_le_univ (matchedFinset F.val)
    have hcard_le : (symmDiff I.val F.val).card ≤ I.val.card + F.val.card :=
      (symmDiff_def I.val F.val ▸ Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_le_card Finset.sdiff_subset))
    omega
  rw [h0, hF] at hlen
  exact le_min (by omega) (by omega)

end CanonicalPathDef

end Cslib.Probability.MarkovChain
