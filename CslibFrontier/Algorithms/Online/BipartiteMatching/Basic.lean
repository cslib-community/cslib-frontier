/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Online bipartite matching: model, greedy `1/2`-competitiveness, and deterministic hardness

This module formalizes the online bipartite matching model of Karp, Vazirani, and Vazirani
[KarpVaziraniVazirani1990]. A finite set `L` of offline vertices is known in advance; online
vertices arrive sequentially, each revealing its neighborhood `N : Finset L` upon arrival. An
online algorithm must irrevocably match the arriving vertex to an unmatched neighbor or leave it
unmatched, without seeing future arrivals.

## Model and conventions

* **Arrival sequences (`arrivals : List (Finset L)`):** the `j`-th arriving online vertex
  (`j : Fin arrivals.length`) has offline neighborhood `arrivals[j]`, inducing the bipartite graph
  `graphOfArrivals arrivals : L × Fin arrivals.length → Bool`, reusing the matching predicate
  `Cslib.Algorithms.Lean.MaxFlow.IsMatching`.
* **Deterministic online algorithms (`DetAlg L`):** a rule `choose hist matched N : Option L`
  depending only on the prefix of revealed neighborhoods `hist`, the already-matched offline
  vertices `matched`, and the current neighborhood `N`. Admissibility is enforced by `onlineStep`
  (an invalid choice leaves the arriving vertex unmatched), so every `A : DetAlg L` produces a
  valid matching (`DetAlg.isMatching_runMatching`) whose prefix decisions are independent of
  future arrivals (`DetAlg.runChoices_append`).
* **Randomized online algorithms against an oblivious adversary (`RandAlg L`):** discrete
  (countably supported) probability distributions `PMF (DetAlg L)` over deterministic online
  algorithms, evaluated by expected matching size `RandAlg.expectedMatchingSize` on a fixed
  arrival sequence.

## Main definitions

* `Cslib.Algorithms.Online.BipartiteMatching.graphOfArrivals`: bipartite graph indicator induced
  by an arrival sequence.
* `Cslib.Algorithms.Online.BipartiteMatching.IsMaximalMatching`: maximal matchings in a bipartite
  graph.
* `Cslib.Algorithms.Online.BipartiteMatching.onlineStep`, `DetAlg`, `DetAlg.runChoices`,
  `DetAlg.matchedLeft`, `DetAlg.runMatching`: deterministic online matching algorithms and their
  executions.
* `Cslib.Algorithms.Online.BipartiteMatching.DetAlg.IsGreedy`: greedy deterministic online
  matching algorithms.
* `Cslib.Algorithms.Online.BipartiteMatching.RandAlg`, `RandAlg.expectedMatchingSize`: randomized
  online matching algorithms against an oblivious adversary.

## Main results

* `Cslib.Algorithms.Online.BipartiteMatching.card_le_two_mul_of_isMaximalMatching`: every maximal
  matching has cardinality at least half of every matching (`|M'| ≤ 2 |M|`).
* `Cslib.Algorithms.Online.BipartiteMatching.DetAlg.isMaximalMatching_runMatching_of_isGreedy` and
  `DetAlg.card_le_two_mul_runMatching_of_isGreedy`: every greedy deterministic online algorithm
  produces a maximal matching and achieves competitive ratio `1/2`.
* `Cslib.Algorithms.Online.BipartiteMatching.exists_det_half_witness`,
  `exists_det_half_witness_mul`, and `not_det_competitive_of_gt_half`: no deterministic online
  matching algorithm beats ratio `1/2` (even with an arbitrary additive slack), witnessed on an
  adaptive `2 + 2` graph and its `k`-fold disjoint union.
* `Cslib.Algorithms.Online.BipartiteMatching.RandAlg.exists_expectedMatchingSize_le`: the easy
  direction of Yao's minimax principle [Yao1977] for expected matching size.

## References

* [R. M. Karp, U. V. Vazirani, and V. V. Vazirani, *An Optimal Algorithm for On-line Bipartite
  Matching*][KarpVaziraniVazirani1990]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

open scoped ENNReal

public section

namespace Cslib.Algorithms.Online.BipartiteMatching

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Arrival sequences and maximal matchings -/

section GraphAndMaximal

variable {L R : Type*}

/-- The bipartite graph on `L × Fin arrivals.length` whose `j`-th online vertex has offline
neighborhood `arrivals[j]`. -/
@[expose] def graphOfArrivals [DecidableEq L] (arrivals : List (Finset L)) :
    L × Fin arrivals.length → Bool
  | (u, j) => decide (u ∈ arrivals[j.val])

/-- `M` is a maximal matching in `G` if `M` is a matching and every edge of `G` shares an endpoint
with some edge in `M`. -/
@[expose] def IsMaximalMatching (G : L × R → Bool) (M : Finset (L × R)) : Prop :=
  IsMatching G M ∧ ∀ u v, G (u, v) = true → (∃ v', (u, v') ∈ M) ∨ (∃ u', (u', v) ∈ M)

private theorem isMatching_injOn_fst {G : L × R → Bool} {M : Finset (L × R)}
    (hM : IsMatching G M) : Set.InjOn Prod.fst (M : Set (L × R)) := by
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (rfl : u₁ = u₂)
  exact Prod.ext rfl (hM.2.1 u₁ v₁ v₂ h₁ h₂)

private theorem isMatching_injOn_snd {G : L × R → Bool} {M : Finset (L × R)}
    (hM : IsMatching G M) : Set.InjOn Prod.snd (M : Set (L × R)) := by
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (rfl : v₁ = v₂)
  exact Prod.ext (hM.2.2 u₁ u₂ v₁ h₁ h₂) rfl

private theorem card_filter_mem_image_le {α : Type*} [DecidableEq α]
    (M M' : Finset (L × R)) (proj : L × R → α)
    (hinj : Set.InjOn proj (M' : Set (L × R))) :
    (M'.filter (fun e => proj e ∈ M.image proj)).card ≤ M.card := by
  classical
  calc (M'.filter (fun e => proj e ∈ M.image proj)).card
      = ((M'.filter (fun e => proj e ∈ M.image proj)).image proj).card :=
        (Finset.card_image_of_injOn (hinj.mono fun _ he => (Finset.mem_filter.mp he).1)).symm
    _ ≤ (M.image proj).card :=
        Finset.card_le_card fun _ hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp he).2
    _ ≤ M.card := Finset.card_image_le

/-- Every maximal matching in a bipartite graph has size at least half of every matching. -/
theorem card_le_two_mul_of_isMaximalMatching
    {G : L × R → Bool} {M M' : Finset (L × R)}
    (hM' : IsMatching G M') (hM : IsMaximalMatching G M) :
    M'.card ≤ 2 * M.card := by
  classical
  have hsub : M' ⊆ M'.filter (fun e => e.1 ∈ M.image Prod.fst) ∪
      M'.filter (fun e => e.2 ∈ M.image Prod.snd) := by
    intro ⟨u, v⟩ huv
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hM.2 u v (hM'.1 (u, v) huv) with ⟨v', hv'⟩ | ⟨u', hu'⟩
    · exact Or.inl ⟨huv, Finset.mem_image.mpr ⟨(u, v'), hv', rfl⟩⟩
    · exact Or.inr ⟨huv, Finset.mem_image.mpr ⟨(u', v), hu', rfl⟩⟩
  have hleft : (M'.filter (fun e => e.1 ∈ M.image Prod.fst)).card ≤ M.card :=
    card_filter_mem_image_le M M' Prod.fst (isMatching_injOn_fst hM')
  have hright : (M'.filter (fun e => e.2 ∈ M.image Prod.snd)).card ≤ M.card :=
    card_filter_mem_image_le M M' Prod.snd (isMatching_injOn_snd hM')
  calc M'.card
      ≤ (M'.filter (fun e => e.1 ∈ M.image Prod.fst) ∪
          M'.filter (fun e => e.2 ∈ M.image Prod.snd)).card := Finset.card_le_card hsub
    _ ≤ (M'.filter (fun e => e.1 ∈ M.image Prod.fst)).card +
          (M'.filter (fun e => e.2 ∈ M.image Prod.snd)).card := Finset.card_union_le _ _
    _ ≤ M.card + M.card := Nat.add_le_add hleft hright
    _ = 2 * M.card := (two_mul M.card).symm

end GraphAndMaximal

/-! ### Deterministic online matching algorithms -/

section Deterministic

variable {L : Type*}

/-- Admissible online matching step: match the arriving vertex to `u` if `choice = some u` with
`u ∈ N` and `u ∉ matched`; otherwise leave it unmatched. -/
@[expose] def onlineStep [DecidableEq L] (matched N : Finset L) : Option L → Option L
  | some u => if u ∈ N ∧ u ∉ matched then some u else none
  | none => none

theorem onlineStep_eq_some_iff [DecidableEq L] {matched N : Finset L} {o : Option L} {u : L} :
    onlineStep matched N o = some u ↔ o = some u ∧ u ∈ N ∧ u ∉ matched := by
  cases o with
  | none => simp [onlineStep]
  | some w =>
    by_cases hw : w = u
    · subst hw
      simp [onlineStep]
    · simp [onlineStep, hw]

/-- Update the set of matched offline vertices after an admissible step choice `c`. -/
@[expose] def updateMatched [DecidableEq L] (matched : Finset L) : Option L → Finset L
  | some u => insert u matched
  | none => matched

/-- A deterministic online bipartite matching algorithm on offline vertex set `L`. At each step,
given the list `hist` of previously revealed neighborhoods, the set `matched` of already-matched
offline vertices, and the newly arrived vertex's neighborhood `N`, `choose hist matched N` selects
an offline vertex to match (or `none` to leave the arriving vertex unmatched). -/
structure DetAlg (L : Type*) where
  /-- Choice rule for the newly arrived online vertex. -/
  choose : List (Finset L) → Finset L → Finset L → Option L

namespace DetAlg

variable [DecidableEq L] (A : DetAlg L)

/-- Execute `A` from history `hist` and already-matched offline set `matched` on the remaining
arrival sequence, returning the per-arrival match choices (`some u` or `none`). -/
@[expose] def runChoicesFrom : List (Finset L) → Finset L → List (Finset L) → List (Option L)
  | _, _, [] => []
  | hist, matched, N :: rest =>
    let c := onlineStep matched N (A.choose hist matched N)
    c :: runChoicesFrom (hist ++ [N]) (updateMatched matched c) rest

/-- The list of per-arrival match choices made by `A` on `arrivals`. -/
@[expose] def runChoices (arrivals : List (Finset L)) : List (Option L) :=
  A.runChoicesFrom [] ∅ arrivals

/-- The set of matched offline vertices after running `A` from `(hist, matched)` on `rest`. -/
@[expose] def matchedLeftFrom : List (Finset L) → Finset L → List (Finset L) → Finset L
  | _, matched, [] => matched
  | hist, matched, N :: rest =>
    let c := onlineStep matched N (A.choose hist matched N)
    matchedLeftFrom (hist ++ [N]) (updateMatched matched c) rest

/-- The set of offline vertices matched by `A` on `arrivals`. -/
@[expose] def matchedLeft (arrivals : List (Finset L)) : Finset L :=
  A.matchedLeftFrom [] ∅ arrivals

@[simp] theorem runChoices_nil : A.runChoices [] = [] := rfl

@[simp] theorem matchedLeft_nil : A.matchedLeft [] = ∅ := rfl

@[simp] theorem length_runChoicesFrom (hist : List (Finset L)) (matched : Finset L)
    (rest : List (Finset L)) :
    (A.runChoicesFrom hist matched rest).length = rest.length := by
  induction rest generalizing hist matched with
  | nil => rfl
  | cons N rest ih => simp [runChoicesFrom, ih]

@[simp] theorem length_runChoices (arrivals : List (Finset L)) :
    (A.runChoices arrivals).length = arrivals.length :=
  A.length_runChoicesFrom [] ∅ arrivals

theorem runChoicesFrom_append (hist : List (Finset L)) (matched : Finset L)
    (a₁ a₂ : List (Finset L)) :
    A.runChoicesFrom hist matched (a₁ ++ a₂) =
      A.runChoicesFrom hist matched a₁ ++
        A.runChoicesFrom (hist ++ a₁) (A.matchedLeftFrom hist matched a₁) a₂ := by
  induction a₁ generalizing hist matched with
  | nil => simp [runChoicesFrom, matchedLeftFrom]
  | cons N rest ih =>
    simp only [List.cons_append, runChoicesFrom, matchedLeftFrom, ih, List.append_assoc,
      List.nil_append]

/-- **Online causality:** the choices of `A` on `a₁ ++ a₂` extend its choices on `a₁` without
depending on `a₂`. -/
theorem runChoices_append (a₁ a₂ : List (Finset L)) :
    A.runChoices (a₁ ++ a₂) = A.runChoices a₁ ++ A.runChoicesFrom a₁ (A.matchedLeft a₁) a₂ := by
  simpa [runChoices, matchedLeft] using A.runChoicesFrom_append [] ∅ a₁ a₂

theorem matchedLeftFrom_append (hist : List (Finset L)) (matched : Finset L)
    (a₁ a₂ : List (Finset L)) :
    A.matchedLeftFrom hist matched (a₁ ++ a₂) =
      A.matchedLeftFrom (hist ++ a₁) (A.matchedLeftFrom hist matched a₁) a₂ := by
  induction a₁ generalizing hist matched with
  | nil => simp [matchedLeftFrom]
  | cons N rest ih =>
    simp only [List.cons_append, matchedLeftFrom, ih, List.append_assoc, List.nil_append]

theorem matchedLeft_append (a₁ a₂ : List (Finset L)) :
    A.matchedLeft (a₁ ++ a₂) = A.matchedLeftFrom a₁ (A.matchedLeft a₁) a₂ := by
  simpa [matchedLeft] using A.matchedLeftFrom_append [] ∅ a₁ a₂

theorem subset_matchedLeftFrom (hist : List (Finset L)) (matched : Finset L)
    (rest : List (Finset L)) :
    matched ⊆ A.matchedLeftFrom hist matched rest := by
  induction rest generalizing hist matched with
  | nil => exact Finset.Subset.rfl
  | cons N rest ih =>
    simp only [matchedLeftFrom]
    refine Finset.Subset.trans ?_ (ih _ _)
    cases onlineStep matched N (A.choose hist matched N) with
    | none => exact Finset.Subset.rfl
    | some u => exact Finset.subset_insert u matched

theorem mem_matchedLeftFrom_iff (hist : List (Finset L)) (matched : Finset L)
    (rest : List (Finset L)) (u : L) :
    u ∈ A.matchedLeftFrom hist matched rest ↔
      u ∈ matched ∨ some u ∈ A.runChoicesFrom hist matched rest := by
  induction rest generalizing hist matched with
  | nil => simp [matchedLeftFrom, runChoicesFrom]
  | cons N rest ih =>
    simp only [matchedLeftFrom, runChoicesFrom, List.mem_cons, ih]
    cases h : onlineStep matched N (A.choose hist matched N) with
    | none => simp [updateMatched]
    | some w =>
      simp only [updateMatched, Finset.mem_insert, Option.some.injEq]
      tauto

theorem mem_matchedLeft_iff (arrivals : List (Finset L)) (u : L) :
    u ∈ A.matchedLeft arrivals ↔ some u ∈ A.runChoices arrivals := by
  simpa [matchedLeft, runChoices] using A.mem_matchedLeftFrom_iff [] ∅ arrivals u

/-- Matched offline vertices grow monotonically with prefixes of the arrival sequence. -/
theorem matchedLeft_take_subset (arrivals : List (Finset L)) (i : ℕ) :
    A.matchedLeft (arrivals.take i) ⊆ A.matchedLeft arrivals := by
  have hsub := A.subset_matchedLeftFrom (arrivals.take i) (A.matchedLeft (arrivals.take i))
    (arrivals.drop i)
  rwa [← A.matchedLeft_append, List.take_append_drop] at hsub

/-- The `i`-th match choice of `A` on `arrivals` is the admissible online step from the state
after `arrivals.take i`. -/
theorem runChoices_getElem (arrivals : List (Finset L)) {i : ℕ} (hi : i < arrivals.length) :
    (A.runChoices arrivals)[i]'(by simp [hi]) =
      onlineStep (A.matchedLeft (arrivals.take i)) arrivals[i]
        (A.choose (arrivals.take i) (A.matchedLeft (arrivals.take i)) arrivals[i]) := by
  have hsplit : arrivals = arrivals.take i ++ arrivals[i] :: arrivals.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlen : (A.runChoices (arrivals.take i)).length = i := by
    rw [A.length_runChoices, List.length_take, Nat.min_eq_left hi.le]
  have happ : A.runChoices arrivals =
      A.runChoices (arrivals.take i) ++
        onlineStep (A.matchedLeft (arrivals.take i)) arrivals[i]
          (A.choose (arrivals.take i) (A.matchedLeft (arrivals.take i)) arrivals[i]) ::
          A.runChoicesFrom (arrivals.take i ++ [arrivals[i]])
            (updateMatched (A.matchedLeft (arrivals.take i))
              (onlineStep (A.matchedLeft (arrivals.take i)) arrivals[i]
                (A.choose (arrivals.take i) (A.matchedLeft (arrivals.take i)) arrivals[i])))
            (arrivals.drop (i + 1)) := by
    conv_lhs => rw [hsplit]
    rw [A.runChoices_append, runChoicesFrom]
  have hle : (A.runChoices (arrivals.take i)).length ≤ i := hlen.le
  simp only [happ, List.getElem_append_right hle, hlen, Nat.sub_self, List.getElem_cons_zero]

/-- The matching (set of `(offline, online)` edges) produced by `A` on `arrivals`. -/
@[expose] def runMatching (arrivals : List (Finset L)) : Finset (L × Fin arrivals.length) :=
  Finset.univ.biUnion fun j : Fin arrivals.length =>
    match (A.runChoices arrivals)[j.val]'(by simp [j.isLt]) with
    | some u => {(u, j)}
    | none => ∅

theorem mem_runMatching_iff (arrivals : List (Finset L)) (u : L) (j : Fin arrivals.length) :
    (u, j) ∈ A.runMatching arrivals ↔
      (A.runChoices arrivals)[j.val]'(by simp [j.isLt]) = some u := by
  simp only [runMatching, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j', hj'⟩ => ?_, fun h => ⟨j, by simp [h]⟩⟩
  cases h : (A.runChoices arrivals)[j'.val]'(by simp [j'.isLt]) with
  | none => simp [h] at hj'
  | some w =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp (by simpa [h] using hj'))
    exact h

/-- Every deterministic online matching algorithm produces a valid matching on every arrival
sequence. -/
theorem isMatching_runMatching (arrivals : List (Finset L)) :
    IsMatching (graphOfArrivals arrivals) (A.runMatching arrivals) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, j⟩ huj
    rw [mem_runMatching_iff, A.runChoices_getElem arrivals j.isLt, onlineStep_eq_some_iff] at huj
    simpa [graphOfArrivals] using huj.2.1
  · intro u j₁ j₂ h₁ h₂
    by_contra hne
    wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
    · exact this j₂ j₁ h₂ h₁ (Ne.symm hne) (by omega)
    rw [mem_runMatching_iff] at h₁ h₂
    have hnot : u ∉ A.matchedLeft (arrivals.take j₂.val) :=
      (onlineStep_eq_some_iff.mp ((A.runChoices_getElem arrivals j₂.isLt).symm.trans h₂)).2.2
    have hlen : (A.runChoices (arrivals.take j₂.val)).length = j₂.val := by
      rw [A.length_runChoices, List.length_take, Nat.min_eq_left j₂.isLt.le]
    have happ : A.runChoices arrivals =
        A.runChoices (arrivals.take j₂.val) ++
          A.runChoicesFrom (arrivals.take j₂.val) (A.matchedLeft (arrivals.take j₂.val))
            (arrivals.drop j₂.val) := by
      conv_lhs => rw [← List.take_append_drop j₂.val arrivals]
      exact A.runChoices_append _ _
    have hlt' : j₁.val < (A.runChoices (arrivals.take j₂.val)).length := by omega
    simp only [happ, List.getElem_append_left hlt'] at h₁
    exact hnot ((A.mem_matchedLeft_iff _ u).mpr (h₁ ▸ List.getElem_mem hlt'))
  · intro u₁ u₂ j h₁ h₂
    rw [mem_runMatching_iff] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)

theorem image_fst_runMatching (arrivals : List (Finset L)) :
    (A.runMatching arrivals).image Prod.fst = A.matchedLeft arrivals := by
  ext u
  rw [Finset.mem_image, mem_matchedLeft_iff, List.mem_iff_getElem]
  constructor
  · rintro ⟨⟨u', j⟩, hj, rfl⟩
    rw [mem_runMatching_iff] at hj
    exact ⟨j.val, by simp [j.isLt], hj⟩
  · rintro ⟨i, hi, hui⟩
    have hi' : i < arrivals.length := by simpa using hi
    exact ⟨(u, ⟨i, hi'⟩), (A.mem_runMatching_iff arrivals u ⟨i, hi'⟩).mpr hui, rfl⟩

/-- The cardinality of `A.runMatching arrivals` equals the number of matched offline vertices. -/
theorem card_runMatching_eq_card_matchedLeft (arrivals : List (Finset L)) :
    (A.runMatching arrivals).card = (A.matchedLeft arrivals).card := by
  rw [← image_fst_runMatching,
    Finset.card_image_of_injOn (isMatching_injOn_fst (A.isMatching_runMatching arrivals))]

private theorem card_filter_isSome_eq_countP {α : Type*} (l : List (Option α)) :
    (Finset.univ.filter fun j : Fin l.length => l[j.val].isSome).card =
      l.countP Option.isSome := by
  induction l with
  | nil => simp
  | cons o os ih =>
    rw [List.countP_cons, ← ih, Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert,
      Finset.filter_map]
    simp only [Function.comp_def, Function.Embedding.coeFn_mk, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    split_ifs with ho
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
    · rw [Finset.card_map]
      omega

/-- The cardinality of `A.runMatching arrivals` equals the sum of match indicators over arrivals. -/
theorem card_runMatching_eq_sum (arrivals : List (Finset L)) :
    (A.runMatching arrivals).card =
      ∑ j : Fin arrivals.length,
        if ((A.runChoices arrivals)[j.val]'(by simp [j.isLt])).isSome then 1 else 0 := by
  have himg : (A.runMatching arrivals).image Prod.snd =
      Finset.univ.filter fun j : Fin arrivals.length =>
        ((A.runChoices arrivals)[j.val]'(by simp [j.isLt])).isSome := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨u, _, hmem, rfl⟩
      rw [mem_runMatching_iff] at hmem
      simp [hmem]
    · intro hsome
      cases h : (A.runChoices arrivals)[j.val]'(by simp [j.isLt]) with
      | none => simp [h] at hsome
      | some u =>
        exact ⟨u, j, (A.mem_runMatching_iff arrivals u j).mpr h, rfl⟩
  rw [← Finset.card_image_of_injOn (isMatching_injOn_snd (A.isMatching_runMatching arrivals)), himg]
  simp [Finset.sum_boole]

/-- The cardinality of `A.runMatching arrivals` equals the number of online vertices matched. -/
theorem card_runMatching_eq_countP (arrivals : List (Finset L)) :
    (A.runMatching arrivals).card = (A.runChoices arrivals).countP Option.isSome := by
  rw [card_runMatching_eq_sum, ← card_filter_isSome_eq_countP]
  simp only [Finset.sum_boole, Nat.cast_id]
  have hlen : (A.runChoices arrivals).length = arrivals.length := A.length_runChoices arrivals
  refine Finset.card_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    exact ⟨⟨j.val, by omega⟩, by simpa using hj, Fin.ext rfl⟩

theorem card_runMatching_le_length (arrivals : List (Finset L)) :
    (A.runMatching arrivals).card ≤ arrivals.length := by
  rw [card_runMatching_eq_countP, ← length_runChoices A arrivals]
  exact List.countP_le_length

/-- A deterministic online matching algorithm is *greedy* if it matches every arriving vertex that
has at least one unmatched neighbor. -/
@[expose] def IsGreedy (A : DetAlg L) : Prop :=
  ∀ hist matched N, (∃ u ∈ N, u ∉ matched) →
    ∃ u ∈ N, u ∉ matched ∧ A.choose hist matched N = some u

/-- Every greedy deterministic online matching algorithm produces a maximal matching. -/
theorem isMaximalMatching_runMatching_of_isGreedy (hA : A.IsGreedy) (arrivals : List (Finset L)) :
    IsMaximalMatching (graphOfArrivals arrivals) (A.runMatching arrivals) := by
  refine ⟨A.isMatching_runMatching arrivals, ?_⟩
  intro u j huj
  simp only [graphOfArrivals, decide_eq_true_eq] at huj
  by_cases hu : u ∈ A.matchedLeft arrivals
  · rw [← A.image_fst_runMatching] at hu
    obtain ⟨⟨u', j'⟩, hmem, rfl⟩ := Finset.mem_image.mp hu
    exact Or.inl ⟨j', hmem⟩
  · right
    have hu_pre : u ∉ A.matchedLeft (arrivals.take j.val) :=
      fun hmem => hu (A.matchedLeft_take_subset arrivals j.val hmem)
    obtain ⟨w, hwN, hwm, hchoose⟩ :=
      hA (arrivals.take j.val) (A.matchedLeft (arrivals.take j.val))
        arrivals[j.val] ⟨u, huj, hu_pre⟩
    refine ⟨w, (A.mem_runMatching_iff arrivals w j).mpr ?_⟩
    rw [A.runChoices_getElem arrivals j.isLt]
    exact onlineStep_eq_some_iff.mpr ⟨hchoose, hwN, hwm⟩

/-- **Greedy `1/2`-competitiveness:** every greedy deterministic online matching algorithm
produces a matching of size at least half of every matching in the graph. -/
theorem card_le_two_mul_runMatching_of_isGreedy (hA : A.IsGreedy) (arrivals : List (Finset L))
    {M : Finset (L × Fin arrivals.length)} (hM : IsMatching (graphOfArrivals arrivals) M) :
    M.card ≤ 2 * (A.runMatching arrivals).card :=
  card_le_two_mul_of_isMaximalMatching hM (A.isMaximalMatching_runMatching_of_isGreedy hA arrivals)

end DetAlg

end Deterministic

/-! ### Deterministic `1/2` impossibility -/

section DeterministicLowerBound

private def pairVertex (k : ℕ) (i : Fin k) (b : Bool) : Fin (2 * k) :=
  ⟨2 * i.val + if b then 1 else 0, by cases b <;> dsimp <;> omega⟩

/-- Second arrival neighborhood in the `i`-th gadget of `detHardPrefix`: repeats the vertex `A`
matched on the first arrival `{2i, 2i + 1}`, or falls back to `2i` if `A` left it unmatched. -/
private def detHardSecond (k : ℕ) (A : DetAlg (Fin (2 * k)))
    (pref : List (Finset (Fin (2 * k)))) (i : Fin k) : Finset (Fin (2 * k)) :=
  let u₀ := pairVertex k i false
  let u₁ := pairVertex k i true
  match onlineStep (A.matchedLeft pref) {u₀, u₁}
      (A.choose pref (A.matchedLeft pref) {u₀, u₁}) with
  | some u => {u}
  | none => {u₀}

/-- Adaptive `k`-gadget adversarial construction on `Fin (2 * k)`: builds `m` pairs of arrivals
for `0 ≤ i < m`, each pair touching only `{2i, 2i + 1}`, matching at most `1` edge per pair while
admitting a matching of size `2 * m`. -/
private def detHardPrefix (k : ℕ) (A : DetAlg (Fin (2 * k))) :
    (m : ℕ) → m ≤ k → List (Finset (Fin (2 * k)))
  | 0, _ => []
  | m + 1, hm =>
    let pref := detHardPrefix k A m (Nat.le_of_succ_le hm)
    pref ++ [{pairVertex k ⟨m, hm⟩ false, pairVertex k ⟨m, hm⟩ true},
      detHardSecond k A pref ⟨m, hm⟩]

private theorem length_detHardPrefix (k : ℕ) (A : DetAlg (Fin (2 * k))) (m : ℕ) (hm : m ≤ k) :
    (detHardPrefix k A m hm).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [detHardPrefix, List.length_append, List.length_cons, List.length_nil]
    rw [ih (Nat.le_of_succ_le hm)]
    omega

private theorem isMatching_insert {L R : Type*} [DecidableEq L] [DecidableEq R]
    {G : L × R → Bool} {M : Finset (L × R)} {a : L} {j : R}
    (hM : IsMatching G M) (hG : G (a, j) = true)
    (hfree : ∀ e ∈ M, e.1 ≠ a ∧ e.2 ≠ j) :
    IsMatching G (insert (a, j) M) ∧ (insert (a, j) M).card = M.card + 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, Finset.card_insert_of_notMem fun h => (hfree (a, j) h).1 rfl⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hG
    · exact hM.1 e he
  · intro u v₁ v₂ h₁ h₂
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨hu, rfl⟩ | h₂
    · rfl
    · exact ((hfree _ h₂).1 rfl).elim
    · exact ((hfree _ h₁).1 hu).elim
    · exact hM.2.1 u v₁ v₂ h₁ h₂
  · intro u₁ u₂ v h₁ h₂
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨rfl, hv⟩ | h₂
    · rfl
    · exact ((hfree _ h₂).2 rfl).elim
    · exact ((hfree _ h₁).2 hv).elim
    · exact hM.2.2 u₁ u₂ v h₁ h₂

private theorem isMatching_lift_append {L : Type*} [DecidableEq L]
    (pref tail : List (Finset L)) {M : Finset (L × Fin pref.length)}
    (hM : IsMatching (graphOfArrivals pref) M) :
    ∃ M' : Finset (L × Fin (pref ++ tail).length),
      IsMatching (graphOfArrivals (pref ++ tail)) M' ∧
      M'.card = M.card ∧
      ∀ e ∈ M', (∃ j : Fin pref.length, (e.1, j) ∈ M) ∧ e.2.val < pref.length := by
  let lift : L × Fin pref.length → L × Fin (pref ++ tail).length :=
    Prod.map id (Fin.castLE (by simp))
  have hlift_inj : Function.Injective lift :=
    Function.injective_id.prodMap (Fin.castLE_injective _)
  refine ⟨M.image lift, ⟨?_, ?_, ?_⟩, Finset.card_image_of_injective M hlift_inj, ?_⟩
  · intro e he
    obtain ⟨⟨u, j⟩, hj, rfl⟩ := Finset.mem_image.mp he
    simp only [lift, Prod.map_apply, id_eq, graphOfArrivals, decide_eq_true_eq,
      Fin.val_castLE, List.getElem_append_left j.isLt]
    simpa [graphOfArrivals] using hM.1 (u, j) hj
  · intro u v₁ v₂ h₁ h₂
    obtain ⟨⟨u₁, j₁⟩, hj₁, heq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨u₂, j₂⟩, hj₂, heq₂⟩ := Finset.mem_image.mp h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂
    exact congrArg (Fin.castLE _) (hM.2.1 _ j₁ j₂ hj₁ hj₂)
  · intro u₁ u₂ v h₁ h₂
    obtain ⟨⟨a₁, j₁⟩, hj₁, heq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨a₂, j₂⟩, hj₂, heq₂⟩ := Finset.mem_image.mp h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
    obtain ⟨rfl, hv⟩ := Prod.mk.inj heq₂
    exact hM.2.2 a₁ a₂ j₁ hj₁ (Fin.castLE_injective _ hv ▸ hj₂)
  · intro e he
    obtain ⟨⟨u, j⟩, hj, rfl⟩ := Finset.mem_image.mp he
    exact ⟨⟨j, hj⟩, j.isLt⟩

private theorem detHardPrefix_card_le (k : ℕ) (A : DetAlg (Fin (2 * k))) (m : ℕ) (hm : m ≤ k) :
    (A.runMatching (detHardPrefix k A m hm)).card ≤ m := by
  rw [DetAlg.card_runMatching_eq_countP]
  induction m with
  | zero => simp [detHardPrefix]
  | succ m ih =>
    set pref := detHardPrefix k A m (Nat.le_of_succ_le hm)
    set N₀ : Finset (Fin (2 * k)) := {pairVertex k ⟨m, hm⟩ false, pairVertex k ⟨m, hm⟩ true}
    set N₁ := detHardSecond k A pref ⟨m, hm⟩
    change (A.runChoices (pref ++ [N₀, N₁])).countP Option.isSome ≤ m + 1
    rw [A.runChoices_append, List.countP_append]
    have htail :
        (A.runChoicesFrom pref (A.matchedLeft pref) [N₀, N₁]).countP Option.isSome ≤ 1 := by
      simp only [DetAlg.runChoicesFrom, List.countP_cons, List.countP_nil, zero_add]
      cases hc : onlineStep (A.matchedLeft pref) N₀ (A.choose pref (A.matchedLeft pref) N₀) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs <;> omega
      | some u =>
        have hnone : onlineStep (updateMatched (A.matchedLeft pref) (some u)) N₁
            (A.choose (pref ++ [N₀]) (updateMatched (A.matchedLeft pref) (some u)) N₁) = none := by
          refine Option.eq_none_iff_forall_not_mem.mpr fun w hw => ?_
          obtain ⟨-, hwN₁, hwm⟩ := onlineStep_eq_some_iff.mp hw
          simp only [N₁, detHardSecond, N₀, hc, Finset.mem_singleton, updateMatched,
            Finset.mem_insert] at hwN₁ hwm
          exact hwm (Or.inl hwN₁)
        simp [hnone]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le hm)) htail

private theorem detHardPrefix_exists_matching (k : ℕ) (A : DetAlg (Fin (2 * k)))
    (m : ℕ) (hm : m ≤ k) :
    ∃ M : Finset (Fin (2 * k) × Fin (detHardPrefix k A m hm).length),
      IsMatching (graphOfArrivals (detHardPrefix k A m hm)) M ∧
      M.card = 2 * m ∧
      ∀ e ∈ M, e.1.val < 2 * m := by
  induction m with
  | zero =>
    refine ⟨∅, ⟨by simp, by simp, by simp⟩, rfl, by simp⟩
  | succ m ih =>
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    set pref := detHardPrefix k A m hm'
    obtain ⟨M₀, hM₀, hcard₀, hlt₀⟩ := ih hm'
    set u₀ := pairVertex k ⟨m, hm⟩ false
    set u₁ := pairVertex k ⟨m, hm⟩ true
    set N₁ := detHardSecond k A pref ⟨m, hm⟩
    have hlen_pref : pref.length = 2 * m := length_detHardPrefix k A m hm'
    obtain ⟨M₀', hM₀', hM₀'_card, hM₀'_mem⟩ := isMatching_lift_append pref [{u₀, u₁}, N₁] hM₀
    have hu₀ : u₀.val = 2 * m := rfl
    have hu₁ : u₁.val = 2 * m + 1 := rfl
    have hne : u₀ ≠ u₁ := fun h => (Nat.lt_succ_self (2 * m)).ne (congrArg Fin.val h)
    have hpair : ∃ a₀ a₁ : Fin (2 * k),
        a₀ ∈ ({u₀, u₁} : Finset (Fin (2 * k))) ∧ a₁ ∈ N₁ ∧ a₀ ≠ a₁ ∧
          (2 * m ≤ a₀.val ∧ a₀.val < 2 * (m + 1)) ∧ (2 * m ≤ a₁.val ∧ a₁.val < 2 * (m + 1)) := by
      dsimp only [N₁, detHardSecond]
      cases hc : onlineStep (A.matchedLeft pref) {u₀, u₁}
          (A.choose pref (A.matchedLeft pref) {u₀, u₁}) with
      | none => exact ⟨u₁, u₀, by simp, Finset.mem_singleton_self _, hne.symm, by omega, by omega⟩
      | some u =>
        rcases Finset.mem_insert.mp (onlineStep_eq_some_iff.mp hc).2.1 with rfl | hu
        · exact ⟨u₁, u₀, by simp, Finset.mem_singleton_self _, hne.symm, by omega, by omega⟩
        · obtain rfl := Finset.mem_singleton.mp hu
          exact ⟨u₀, u₁, by simp, Finset.mem_singleton_self _, hne, by omega, by omega⟩
    obtain ⟨a₀, a₁, ha₀N₀, ha₁N₁, hne_a, ⟨ha₀_ge, ha₀_lt⟩, ⟨ha₁_ge, ha₁_lt⟩⟩ := hpair
    let j₀ : Fin (pref ++ [{u₀, u₁}, N₁]).length := ⟨2 * m, by simp [hlen_pref]⟩
    let j₁ : Fin (pref ++ [{u₀, u₁}, N₁]).length := ⟨2 * m + 1, by simp [hlen_pref]⟩
    have hM₀'_lt {e} (he : e ∈ M₀') : e.1.val < 2 * m ∧ e.2.val < 2 * m := by
      obtain ⟨⟨j, hj⟩, he2⟩ := hM₀'_mem e he
      exact ⟨hlt₀ (e.1, j) hj, by omega⟩
    have hfree {a : Fin (2 * k)} {j : Fin (pref ++ [{u₀, u₁}, N₁]).length}
        (ha : 2 * m ≤ a.val) (hj : 2 * m ≤ j.val) {e} (he : e ∈ M₀') : e.1 ≠ a ∧ e.2 ≠ j := by
      obtain ⟨h1, h2⟩ := hM₀'_lt he
      exact ⟨fun h => (h1.trans_le ha).ne (congrArg Fin.val h),
        fun h => (h2.trans_le hj).ne (congrArg Fin.val h)⟩
    have hG₁ : graphOfArrivals (pref ++ [{u₀, u₁}, N₁]) (a₁, j₁) = true := by
      simp only [graphOfArrivals, decide_eq_true_eq, j₁]
      rw [List.getElem_append_right (by omega : pref.length ≤ 2 * m + 1)]
      simpa [hlen_pref] using ha₁N₁
    have hG₀ : graphOfArrivals (pref ++ [{u₀, u₁}, N₁]) (a₀, j₀) = true := by
      simp only [graphOfArrivals, decide_eq_true_eq, j₀]
      rw [List.getElem_append_right (by omega : pref.length ≤ 2 * m)]
      simpa [hlen_pref] using ha₀N₀
    obtain ⟨hM₁, hcard₁⟩ := isMatching_insert hM₀' hG₁ fun _ => hfree ha₁_ge (Nat.le_succ _)
    obtain ⟨hM₂, hcard₂⟩ := isMatching_insert hM₁ hG₀ fun e he => by
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨hne_a.symm, fun h => (Nat.lt_succ_self (2 * m)).ne' (congrArg Fin.val h)⟩
      · exact hfree ha₀_ge le_rfl he
    change ∃ M : Finset (Fin (2 * k) × Fin (pref ++ [{u₀, u₁}, N₁]).length),
      IsMatching (graphOfArrivals (pref ++ [{u₀, u₁}, N₁])) M ∧
      M.card = 2 * (m + 1) ∧ ∀ e ∈ M, e.1.val < 2 * (m + 1)
    refine ⟨insert (a₀, j₀) (insert (a₁, j₁) M₀'), hM₂, by omega, ?_⟩
    intro e he
    simp only [Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · exact ha₀_lt
    · exact ha₁_lt
    · exact (hM₀'_lt he).1.trans (by omega)

/-- **`2k + 2k` deterministic lower bound:** for every `k` and every deterministic online algorithm
on `Fin (2 * k)`, there is an arrival sequence admitting a perfect matching of size `2 * k` on
which the algorithm matches at most `k` edges. -/
theorem exists_det_half_witness_mul (k : ℕ) (A : DetAlg (Fin (2 * k))) :
    ∃ arrivals : List (Finset (Fin (2 * k))),
      arrivals.length = 2 * k ∧
      (∃ M, IsMatching (graphOfArrivals arrivals) M ∧ M.card = 2 * k) ∧
      (A.runMatching arrivals).card ≤ k := by
  obtain ⟨M, hM, hcard, _⟩ := detHardPrefix_exists_matching k A k le_rfl
  exact ⟨detHardPrefix k A k le_rfl, length_detHardPrefix k A k le_rfl, ⟨M, hM, hcard⟩,
    detHardPrefix_card_le k A k le_rfl⟩

/-- **Tight `1/2` deterministic lower bound on a `2 + 2` graph** [KarpVaziraniVazirani1990]:
for every deterministic online matching algorithm on `Fin 2`, there is a 2-arrival sequence
admitting a perfect matching of size `2` on which the algorithm matches at most `1` edge. -/
theorem exists_det_half_witness (A : DetAlg (Fin 2)) :
    ∃ arrivals : List (Finset (Fin 2)),
      arrivals.length = 2 ∧
      (∃ M, IsMatching (graphOfArrivals arrivals) M ∧ M.card = 2) ∧
      (A.runMatching arrivals).card ≤ 1 :=
  exists_det_half_witness_mul 1 A

/-- No deterministic online matching algorithm achieves competitive ratio strictly above `1/2`,
even with an arbitrary additive slack `b`. -/
theorem not_det_competitive_of_gt_half {c : ℝ} (hc : (1 / 2 : ℝ) < c) (b : ℝ) :
    ∃ k : ℕ, ∀ A : DetAlg (Fin (2 * k)),
      ∃ (arrivals : List (Finset (Fin (2 * k)))) (M : Finset (Fin (2 * k) × Fin arrivals.length)),
        IsMatching (graphOfArrivals arrivals) M ∧
        ((A.runMatching arrivals).card : ℝ) < c * (M.card : ℝ) - b := by
  have hpos : 0 < 2 * c - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (b / (2 * c - 1))
  refine ⟨k, fun A => ?_⟩
  obtain ⟨arrivals, _, ⟨M, hM, hcard⟩, hle⟩ := exists_det_half_witness_mul k A
  refine ⟨arrivals, M, hM, ?_⟩
  have hbk : b < (2 * c - 1) * (k : ℝ) := by
    have := (div_lt_iff₀ hpos).mp hk
    linarith
  have hle' : ((A.runMatching arrivals).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
  have hcard' : (M.card : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hcard
  have hmul : c * (M.card : ℝ) = 2 * c * (k : ℝ) := by rw [hcard']; ring
  linarith

end DeterministicLowerBound

/-! ### Randomized online matching algorithms and Yao's principle -/

section Randomized

variable {L : Type*}

/-- A randomized online matching algorithm against an oblivious adversary: a discrete (countably
supported) probability distribution over deterministic online matching algorithms. -/
abbrev RandAlg (L : Type*) : Type _ := PMF (DetAlg L)

namespace RandAlg

variable [DecidableEq L]

/-- Expected matching size of `μ : RandAlg L` on a fixed arrival sequence `arrivals`. -/
noncomputable def expectedMatchingSize (μ : RandAlg L) (arrivals : List (Finset L)) :
    ℝ :=
  ∑' A, (μ A).toReal * ((A.runMatching arrivals).card : ℝ)

private theorem expectedMatchingSize_eq_toReal_tsum (μ : RandAlg L) (arrivals : List (Finset L)) :
    expectedMatchingSize μ arrivals =
      (∑' A, μ A * ((A.runMatching arrivals).card : ℝ≥0∞)).toReal := by
  have hfin : ∀ A, μ A * ((A.runMatching arrivals).card : ℝ≥0∞) ≠ ∞ := fun A =>
    ENNReal.mul_ne_top (PMF.apply_ne_top μ A) (ENNReal.natCast_ne_top _)
  rw [ENNReal.tsum_toReal_eq hfin]
  refine tsum_congr fun A => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]

theorem expectedMatchingSize_nonneg (μ : RandAlg L) (arrivals : List (Finset L)) :
    0 ≤ expectedMatchingSize μ arrivals :=
  tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

@[simp] theorem expectedMatchingSize_pure (A : DetAlg L) (arrivals : List (Finset L)) :
    expectedMatchingSize (PMF.pure A) arrivals = (A.runMatching arrivals).card :=
  Probability.PMF.tsum_pure_toReal_mul A fun A' => (A'.runMatching arrivals).card

/-- Expected matching size of a randomized algorithm drawn by mapping a finite distribution `ν`. -/
theorem expectedMatchingSize_map {α : Type*} [Fintype α] (ν : PMF α) (f : α → DetAlg L)
    (arrivals : List (Finset L)) :
    expectedMatchingSize (ν.map f) arrivals =
      ∑ a, (ν a).toReal * (((f a).runMatching arrivals).card : ℝ) :=
  Cslib.Probability.PMF.tsum_toReal_map_mul_natCast ν f fun A => (A.runMatching arrivals).card

/-- Expected matching size of a uniformly sampled finite family of deterministic algorithms. -/
theorem expectedMatchingSize_map_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α]
    (f : α → DetAlg L) (arrivals : List (Finset L)) :
    expectedMatchingSize ((Cslib.Probability.PMF.uniformOfFintype α).map f) arrivals =
      (∑ a : α, (((f a).runMatching arrivals).card : ℝ)) / (Fintype.card α : ℝ) := by
  rw [expectedMatchingSize_map, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]

/-- **Yao's principle** [Yao1977] for expected matching size: if under an input distribution `ν`
over arrival sequences, every deterministic online algorithm has expected matching size at most
`B`, then every randomized online algorithm has some instance in the support of `ν` on which its
expected matching size is at most `B`. -/
theorem exists_expectedMatchingSize_le {ι : Type*} [Fintype ι] (ν : PMF ι)
    (arrivals : ι → List (Finset L)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ A : DetAlg L,
      ∑ i : ι, (ν i).toReal * ((A.runMatching (arrivals i)).card : ℝ) ≤ B)
    (μ : RandAlg L) :
    ∃ i ∈ ν.support, expectedMatchingSize μ (arrivals i) ≤ B := by
  obtain ⟨i, hi, hle⟩ := Cslib.Probability.PMF.exists_mem_support_tsum_mul_le ν μ
    (fun i A => ((A.runMatching (arrivals i)).card : ℝ≥0∞)) (ε := ENNReal.ofReal B) fun A _ => by
      have hA := h A
      rw [tsum_fintype]
      have hsum_ne_top :
          (∑ i : ι, ν i * ((A.runMatching (arrivals i)).card : ℝ≥0∞)) ≠ ∞ :=
        ENNReal.sum_ne_top.mpr fun i _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top ν i) (ENNReal.natCast_ne_top _)
      rw [← ENNReal.ofReal_toReal hsum_ne_top, ENNReal.ofReal_le_ofReal_iff hB,
        ENNReal.toReal_sum fun i _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top ν i) (ENNReal.natCast_ne_top _)]
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using hA
  refine ⟨i, hi, ?_⟩
  rw [expectedMatchingSize_eq_toReal_tsum]
  exact ENNReal.toReal_le_of_le_ofReal hB hle

end RandAlg

end Randomized

end Cslib.Algorithms.Online.BipartiteMatching
