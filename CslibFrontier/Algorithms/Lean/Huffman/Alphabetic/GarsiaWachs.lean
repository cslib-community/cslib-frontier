/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.Basic

/-!
# Garsia–Wachs Algorithm for Optimal Alphabetic Binary Trees

This module implements the **Garsia–Wachs (1977)** two-phase algorithm (`garsiaWachs`) for
constructing an optimal alphabetic binary `CodeTree α` on any nonempty leaf sequence `xs : List α`
with nonnegative weights `w : α → β` over an ordered cancellative additive commutative monoid `β`
(`ℕ`, `ℤ`, `ℚ`, `ℝ`, ...), and proves its exact optimality (`garsiaWachs_spec`,
`isAlphabeticOptimal_garsiaWachs`) via a self-contained algebraic level-cut and tree-surgery proof
following the two-phase Garsia–Wachs framework ([GarsiaWachs1977], [Kingston1988], [Filliatre2008]).

## Algorithm overview

1. **Phase 1 (`gwStep`, `gwPhase1`):** starting from indexed leaves `[(leaf 0, w xs[0]), ...]`,
   repeatedly locate the leftmost locally minimal adjacent pair `(x, y)` (the smallest index `k`
   with `k + 2 = m` or `w_k ≤ w_{k+2}`), combine `(x, y)` into `branch x y` of weight
   `w_k + w_{k+1}`, and reinsert it immediately after the rightmost element to its left with
   weight `≥ w_k + w_{k+1}` (or at the front if none exists). This performs exact `n - 1` merges
   (`gwPhase1Merges_eq`).
2. **Depth extraction (`extractDepths`, `gwDepths`):** read off the per-index leaf depth `d_i` of
   every leaf `i < n` from `t₁.leafDepths` in a single linear pass over `t₁.leafDepths`.
3. **Phase 2 (`buildFromDepths` from `Alphabetic.Basic`):** reconstruct the unique alphabetic
   `CodeTree α` whose left-to-right leaves are `xs` and whose leaf depths are `[d_0, ..., d_{n-1}]`
   in exact `2 * n - 1` `pushMerge` steps (`buildFromDepths_steps_eq`).

## Complexity accounting (pure functional list implementation)

This module proves pure structural operation counts of the functional Lean implementation and makes
no machine-level Word-RAM or Turing-machine running-time claim:
* **Phase 1 (`gwPhase1`):** performs exact `n - 1` merges (`gwPhase1Merges_eq`) and at most
  `(n - 1) * (n - 2)` weight comparisons (`gwPhase1Comparisons_le`) in this pure-list formulation
  (quadratic in the worst case, matching Filliâtre's functional list implementation; achieving
  `O(n log n)` total operations requires storing the 2-decreasing prefix in a balanced tree or
  priority queue as in [GarsiaWachs1977] and [Kingston1988]).
* **Phase 2 (`buildFromDepths`):** performs exact `2 * n - 1` `pushMerge` calls (`n - 1` sibling
  merges), proved in `Alphabetic.Basic` (`buildFromDepths_steps_eq`).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.gwFind`, `gwReinsert`, `gwStep`, `gwPhase1`: Phase 1
  locally-minimal pair search, reinsertion, combine step, and merge loop.
* `Cslib.Algorithms.Lean.Huffman.gwPhase1Merges`, `gwPhase1Comparisons`: exact merge and weight
  comparison counts of Phase 1.
* `Cslib.Algorithms.Lean.Huffman.extractDepths`, `gwDepths`: linear-pass depth extraction from the
  Phase 1 tree.
* `Cslib.Algorithms.Lean.Huffman.garsiaWachs`: end-to-end two-phase Garsia–Wachs algorithm.

## Main results

* `Cslib.Algorithms.Lean.Huffman.gwPhase1Merges_eq`, `gwPhase1Comparisons_le`: exact `n - 1`
  merges and `≤ (n - 1) * (n - 2)` weight comparisons for pure-list Phase 1.
* `Cslib.Algorithms.Lean.Huffman.garsiaWachs_spec`: Phase 2 always succeeds on Phase 1's depths
  for any nonempty `xs` with nonnegative weights, preserving exact leaves `t.leaves = xs`, exact
  per-leaf depths `t.leafDepths = ds`, and achieving `IsAlphabeticOptimal w xs t`.
* `Cslib.Algorithms.Lean.Huffman.isAlphabeticOptimal_garsiaWachs`: optimality corollary for
  `garsiaWachs w xs = some t`.
* `Cslib.Algorithms.Lean.Huffman.weightedPathLength_garsiaWachs_eq_optCost`: exact agreement with
  `OptimalBST.optCost (OptimalBST.knuthWeight (fun _ => 0) q) 0 n`.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Kingston1988] Jeffrey H. Kingston, *A New Proof of the Garsia–Wachs Algorithm*, Journal of
  Algorithms 9(1), pp. 129–136, 1988.
* [Filliatre2008] Jean-Christophe Filliâtre, *A Functional Implementation of the Garsia–Wachs
  Algorithm (Functional Pearl)*, ACM SIGPLAN Workshop on ML, pp. 91–96, 2008.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

open Cslib.Algorithms.Lean.OptimalBST

/-! ## Phase 1: Combine leftmost locally minimal pair and reinsert -/

/-- Scan `rest` left-to-right for the leftmost locally minimal adjacent pair `(x, y)` (the first
index where `rest = [x, y]` or `x.wt ≤ z.wt` for the element `z` immediately after `y`). Returns
`(revPrefix, x, y, suffix)` with `revPrefix.reverse ++ [x, y] ++ suffix = acc.reverse ++ rest`. -/
@[expose] def gwFind {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)] :
    List (WeightedTree γ β) → List (WeightedTree γ β) →
      Option (List (WeightedTree γ β) × WeightedTree γ β × WeightedTree γ β ×
        List (WeightedTree γ β))
  | acc, [x, y] => some (acc, x, y, [])
  | acc, x :: y :: z :: rest =>
    if x.wt ≤ z.wt then
      some (acc, x, y, z :: rest)
    else
      gwFind (x :: acc) (y :: z :: rest)
  | _, _ => none

/-- Scan leftward through reversed prefix `revPre` to reinsert `m` immediately after the rightmost
element with weight `≥ m.wt`. Returns `(leftPrefix, skipped)`. -/
@[expose] def gwReinsert {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (m : WeightedTree γ β) :
    List (WeightedTree γ β) → List (WeightedTree γ β) →
      List (WeightedTree γ β) × List (WeightedTree γ β)
  | [], skipped => ([], skipped)
  | u :: revPre, skipped =>
    if m.wt ≤ u.wt then
      ((u :: revPre).reverse, skipped)
    else
      gwReinsert m revPre (u :: skipped)

/-- One Phase 1 combine-and-reinsert step of Garsia–Wachs on a forest `F` of length `≥ 2`. -/
@[expose] def gwStep {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (F : List (WeightedTree γ β)) : Option (List (WeightedTree γ β)) :=
  match gwFind [] F with
  | none => none
  | some (revPre, x, y, suf) =>
    let m : WeightedTree γ β := ⟨.branch x.tree y.tree, x.wt + y.wt⟩
    let res := gwReinsert m revPre []
    some (res.1 ++ m :: res.2 ++ suf)

/-- Fuel-driven Phase 1 loop of Garsia–Wachs (structurally recursive for kernel reduction). -/
@[expose] def gwPhase1Fuel {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)] :
    ℕ → List (WeightedTree γ β) → Option (CodeTree γ)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [e] => some e.tree
  | fuel + 1, F@(_ :: _ :: _) =>
    match gwStep F with
    | none => none
    | some F' => gwPhase1Fuel fuel F'

/-- Phase 1 of Garsia–Wachs: repeatedly combine the leftmost locally minimal pair and reinsert
until a single `CodeTree γ` remains. -/
@[expose] def gwPhase1 {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (F : List (WeightedTree γ β)) : Option (CodeTree γ) :=
  gwPhase1Fuel F.length F

/-- Exact number of `≤` weight comparisons performed by `gwFind`. -/
private def gwFindComps {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)] :
    List (WeightedTree γ β) → ℕ
  | x :: y :: z :: rest =>
    if x.wt ≤ z.wt then 1 else 1 + gwFindComps (y :: z :: rest)
  | _ => 0

/-- Exact number of `≤` weight comparisons performed by `gwReinsert`. -/
private def gwReinsertComps {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (m : WeightedTree γ β) : List (WeightedTree γ β) → ℕ
  | [] => 0
  | u :: revPre => if m.wt ≤ u.wt then 1 else 1 + gwReinsertComps m revPre

/-- Exact number of `≤` weight comparisons performed by a single `gwStep F`. -/
private def gwStepComps {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (F : List (WeightedTree γ β)) : ℕ :=
  match gwFind [] F with
  | none => 0
  | some (revPre, x, y, _) =>
    let m : WeightedTree γ β := ⟨.branch x.tree y.tree, x.wt + y.wt⟩
    gwFindComps F + gwReinsertComps m revPre

private def gwPhase1MergesFuel {γ β : Type*} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] : ℕ → List (WeightedTree γ β) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [_] => 0
  | fuel + 1, F@(_ :: _ :: _) =>
    match gwStep F with
    | none => 0
    | some F' => 1 + gwPhase1MergesFuel fuel F'

/-- Exact number of combine-and-reinsert merges performed by `gwPhase1 F`. -/
def gwPhase1Merges {γ β : Type*} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] (F : List (WeightedTree γ β)) : ℕ :=
  gwPhase1MergesFuel F.length F

private def gwPhase1CompsFuel {γ β : Type*} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] : ℕ → List (WeightedTree γ β) → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [_] => 0
  | fuel + 1, F@(_ :: _ :: _) =>
    match gwStep F with
    | none => 0
    | some F' => gwStepComps F + gwPhase1CompsFuel fuel F'

/-- Exact number of `≤` weight comparisons performed by pure-list `gwPhase1 F`. -/
def gwPhase1Comparisons {γ β : Type*} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] (F : List (WeightedTree γ β)) : ℕ :=
  gwPhase1CompsFuel F.length F

/-- Extract per-index leaf depths `[d_0, ..., d_{n-1}]` from a Phase 1 `CodeTree ℕ` in a single
linear pass over `t.leafDepths`. -/
@[expose] def extractDepths (n : ℕ) (t : CodeTree ℕ) : List ℕ :=
  (t.leafDepths.foldl (fun arr p => arr.setIfInBounds p.1 p.2) (Array.replicate n 0)).toList

/-- Phase 1 depth assignment of Garsia–Wachs for symbol list `xs` and weight function `w`:
pairs each symbol `xs[i]` with the depth of leaf `i` in the Phase 1 tree. -/
@[expose] def gwDepths {α β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (w : α → β) (xs : List α) : Option (List (α × ℕ)) :=
  (gwPhase1 (xs.mapIdx fun i a => ⟨.leaf i, w a⟩)).map fun t₁ =>
    xs.zip (extractDepths xs.length t₁)

/-- **Garsia–Wachs (1977) algorithm** for optimal alphabetic binary trees: runs Phase 1 on indexed
leaves, extracts per-leaf depths in one linear pass, and reconstructs the unique alphabetic
`CodeTree α` via Phase 2 (`buildFromDepths`). -/
@[expose] def garsiaWachs {α β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (w : α → β) (xs : List α) : Option (CodeTree α) :=
  (gwDepths w xs).bind buildFromDepths

/-! ## Phase 1 structural lemmas, operation bounds, and parametricity -/

private theorem gwFind_length_eq {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    {acc rest revPre suf : List (WeightedTree γ β)} {x y : WeightedTree γ β}
    (h : gwFind acc rest = some (revPre, x, y, suf)) :
    acc.length ≤ revPre.length ∧ revPre.length + 2 + suf.length = acc.length + rest.length := by
  induction rest generalizing acc with
  | nil => simp [gwFind] at h
  | cons a t ih =>
    cases t with
    | nil => simp [gwFind] at h
    | cons b t' =>
      cases t' with
      | nil =>
        simp only [gwFind, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp
      | cons c cs =>
        simp only [gwFind] at h
        split_ifs at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simp; omega
        · obtain ⟨h1, h2⟩ := ih h
          simp only [List.length_cons] at h1 h2 ⊢
          omega

private theorem gwFind_spec {γ β : Type*} [LinearOrder β]
    (acc rest : List (WeightedTree γ β)) (h2 : 2 ≤ rest.length) :
    ∃ revPre x y suf,
      gwFind acc rest = some (revPre, x, y, suf) ∧
      revPre.reverse ++ x :: y :: suf = acc.reverse ++ rest ∧
      (∀ i (hi : i + 2 < (revPre.reverse.drop acc.length ++ [x, y]).length),
        ((revPre.reverse.drop acc.length ++ [x, y])[i + 2]'hi).wt <
          ((revPre.reverse.drop acc.length ++ [x, y])[i]'(by omega)).wt) ∧
      (∀ z zs, suf = z :: zs → x.wt ≤ z.wt) := by
  induction rest generalizing acc with
  | nil => simp at h2
  | cons a t ih =>
    cases t with
    | nil => simp at h2
    | cons b t' =>
      cases t' with
      | nil =>
        refine ⟨acc, a, b, [], rfl, by simp, ?_, fun _ _ h => nomatch h⟩
        intro i hi
        simp at hi
      | cons c cs =>
        simp only [gwFind]
        split_ifs with hle
        · refine ⟨acc, a, b, c :: cs, rfl, by simp, ?_, ?_⟩
          · intro i hi
            simp at hi
          · intro z zs h
            exact (List.cons.inj h).1 ▸ hle
        · have hlt : c.wt < a.wt := lt_of_not_ge hle
          obtain ⟨revPre, x, y, suf, hfind, hcat, h2dec, hsuf⟩ := ih (a :: acc) (by simp)
          have hlen_ge : acc.length + 1 ≤ revPre.length := (gwFind_length_eq hfind).1
          have hcat_acc : revPre.reverse ++ (x :: y :: suf) =
              (acc.reverse ++ [a]) ++ (b :: c :: cs) := by
            simpa [List.reverse_cons, List.append_assoc] using hcat
          have htake : revPre.reverse.take (acc.length + 1) = acc.reverse ++ [a] := by
            have ht := congrArg (List.take (acc.length + 1)) hcat_acc
            rw [List.take_append_of_le_length (by simp; omega),
              List.take_left' (by simp)] at ht
            exact ht
          have hrev_split : revPre.reverse =
              acc.reverse ++ a :: revPre.reverse.drop (acc.length + 1) := by
            have := List.take_append_drop (acc.length + 1) revPre.reverse
            rw [htake] at this
            simpa [List.append_assoc] using this.symm
          have hdrop_eq : revPre.reverse.drop acc.length ++ [x, y] =
              a :: (revPre.reverse.drop (acc.length + 1) ++ [x, y]) := by
            conv_lhs => rw [hrev_split]
            simp
          have hhead_eq : (revPre.reverse.drop (acc.length + 1) ++ [x, y]).take 2 = [b, c] := by
            have hcat' : revPre.reverse.drop (acc.length + 1) ++ (x :: y :: suf) =
                b :: c :: cs := by
              have h1 := congrArg (List.drop (acc.length + 1)) hcat_acc
              have h2' : (acc.reverse ++ [a]).length = acc.length + 1 := by simp
              rwa [List.drop_append_of_le_length (by simp; omega), List.drop_left' h2'] at h1
            cases htail : revPre.reverse.drop (acc.length + 1) with
            | nil =>
              rw [htail, List.nil_append] at hcat'
              rcases hcat' with ⟨rfl, rfl, _⟩; rfl
            | cons d ds =>
              rw [htail] at hcat'
              cases ds with
              | nil =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcat'
                rcases hcat' with ⟨rfl, rfl, _⟩; rfl
              | cons e es =>
                simp only [List.cons_append, List.cons.injEq] at hcat'
                rcases hcat' with ⟨rfl, rfl, _⟩; rfl
          refine ⟨revPre, x, y, suf, hfind, by simpa [List.append_assoc] using hcat, ?_, hsuf⟩
          intro i hi
          have hgoal : ((a :: (revPre.reverse.drop (acc.length + 1) ++ [x, y]))[i + 2]'(by
                rw [← hdrop_eq]; exact hi)).wt <
              ((a :: (revPre.reverse.drop (acc.length + 1) ++ [x, y]))[i]'(by
                rw [← hdrop_eq]; omega)).wt := by
            cases i with
            | zero =>
              have h2nd : ((revPre.reverse.drop (acc.length + 1) ++ [x, y])[1]'(by
                  rw [hdrop_eq, List.length_cons] at hi; omega)) = c := by
                have hget := congrArg (fun l => l[1]?) hhead_eq
                simp only [List.getElem?_take, show 1 < 2 by omega, ↓reduceIte,
                  List.getElem?_cons_succ, List.getElem?_cons_zero] at hget
                rw [List.getElem?_eq_getElem (by rw [hdrop_eq, List.length_cons] at hi; omega)]
                  at hget
                exact Option.some.inj hget
              simpa [h2nd] using hlt
            | succ j =>
              simp only [List.getElem_cons_succ]
              have hlen_acc : (a :: acc).length = acc.length + 1 := rfl
              exact h2dec j (by rw [hdrop_eq, List.length_cons] at hi; simpa [hlen_acc] using hi)
          have hcast : ∀ {L₁ L₂ : List (WeightedTree γ β)} (hL : L₁ = L₂) (k : ℕ)
              (hk₁ : k < L₁.length) (hk₂ : k < L₂.length), L₁[k]'hk₁ = L₂[k]'hk₂ := by
            rintro L₁ _ rfl _ _ _; rfl
          rwa [hcast hdrop_eq (i + 2) hi _, hcast hdrop_eq i (by omega) _]

private theorem gwReinsert_spec {γ β : Type*} [LinearOrder β]
    (m : WeightedTree γ β) (revPre skipped : List (WeightedTree γ β))
    (hskip : ∀ b ∈ skipped, b.wt < m.wt) :
    let res := gwReinsert m revPre skipped
    res.1 ++ res.2 = revPre.reverse ++ skipped ∧
      (∀ ha : res.1 ≠ [], m.wt ≤ (res.1.getLast ha).wt) ∧
      (∀ b ∈ res.2, b.wt < m.wt) := by
  induction revPre generalizing skipped with
  | nil =>
    exact ⟨by simp [gwReinsert], fun ha => absurd rfl ha, hskip⟩
  | cons u revPre ih =>
    simp only [gwReinsert]
    split_ifs with hle
    · refine ⟨by simp [List.append_assoc], fun ha => ?_, hskip⟩
      have hlast : (u :: revPre).reverse.getLast ha = u := by
        simp [List.reverse_cons]
      simpa [hlast] using hle
    · have hult : u.wt < m.wt := lt_of_not_ge hle
      have hskip' : ∀ b ∈ u :: skipped, b.wt < m.wt := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        exacts [hult, hskip b hb']
      obtain ⟨hcat, hlast, hlt⟩ := ih (u :: skipped) hskip'
      exact ⟨by simpa [List.append_assoc] using hcat, hlast, hlt⟩

private theorem gwStep_spec {γ β : Type*} [Add β] [LinearOrder β]
    {F : List (WeightedTree γ β)} (h2 : 2 ≤ F.length) :
    ∃ A B suf x y,
      F = A ++ B ++ [x, y] ++ suf ∧
      gwStep F = some (A ++ ⟨.branch x.tree y.tree, x.wt + y.wt⟩ :: B ++ suf) ∧
      (∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
        ((A ++ B ++ [x, y])[i + 2]'hi).wt < ((A ++ B ++ [x, y])[i]'(by omega)).wt) ∧
      (∀ z zs, suf = z :: zs → x.wt ≤ z.wt) ∧
      (∀ ha : A ≠ [], x.wt + y.wt ≤ (A.getLast ha).wt) ∧
      (∀ b ∈ B, b.wt < x.wt + y.wt) := by
  obtain ⟨revPre, x, y, suf, hfind, hcat, h2dec, hsuf⟩ := gwFind_spec [] F h2
  let m : WeightedTree γ β := ⟨.branch x.tree y.tree, x.wt + y.wt⟩
  have hre := gwReinsert_spec m revPre [] (fun _ h => nomatch h)
  rcases hres : gwReinsert m revPre [] with ⟨A, B⟩
  rw [hres] at hre
  obtain ⟨hAB, hlast, hBlt⟩ := hre
  simp only [List.append_nil] at hAB
  have hF : F = A ++ B ++ [x, y] ++ suf := by
    simpa [hAB, List.append_assoc] using hcat.symm
  refine ⟨A, B, suf, x, y, hF, ?_, ?_, hsuf, hlast, hBlt⟩
  · simp [gwStep, hfind, m, hres]
  · intro i hi
    have hAB' : A ++ B ++ [x, y] =
        revPre.reverse.drop ([] : List (WeightedTree γ β)).length ++ [x, y] := by
      simp [hAB]
    have hcast : ∀ {L₁ L₂ : List (WeightedTree γ β)} (hL : L₁ = L₂) (k : ℕ)
        (hk₁ : k < L₁.length) (hk₂ : k < L₂.length), L₁[k]'hk₁ = L₂[k]'hk₂ := by
      rintro L₁ _ rfl _ _ _; rfl
    rw [hcast hAB' (i + 2) hi (by rw [← hAB']; exact hi),
      hcast hAB' i (by omega) (by rw [← hAB']; omega)]
    exact h2dec i _

private theorem gwStep_length {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    {F F' : List (WeightedTree γ β)} (h : gwStep F = some F') :
    F'.length + 1 = F.length := by
  have hre_len : ∀ (m : WeightedTree γ β) (revPre skipped : List (WeightedTree γ β)),
      (gwReinsert m revPre skipped).1.length + (gwReinsert m revPre skipped).2.length =
        revPre.length + skipped.length := by
    intro m revPre
    induction revPre with
    | nil => intro skipped; simp [gwReinsert]
    | cons u revPre ih =>
      intro skipped
      simp only [gwReinsert]
      split_ifs
      · simp
      · have := ih (u :: skipped)
        simp only [List.length_cons] at this ⊢
        omega
  unfold gwStep at h
  rcases hfind : gwFind [] F with _ | ⟨revPre, x, y, suf⟩
  · simp [hfind] at h
  · simp only [hfind, Option.some.injEq] at h
    subst h
    have h1 := (gwFind_length_eq hfind).2
    have h2 := hre_len ⟨.branch x.tree y.tree, x.wt + y.wt⟩ revPre []
    simp only [List.length_append, List.length_cons, List.length_nil, add_zero, zero_add] at h1 h2 ⊢
    omega

private theorem gwFindComps_le {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (F : List (WeightedTree γ β)) : gwFindComps F ≤ F.length - 2 := by
  induction F with
  | nil => simp [gwFindComps]
  | cons a t ih =>
    cases t with
    | nil => simp [gwFindComps]
    | cons b t' =>
      cases t' with
      | nil => simp [gwFindComps]
      | cons c cs =>
        simp only [gwFindComps]
        split_ifs
        · simp
        · simp only [List.length_cons] at ih ⊢
          omega

private theorem gwReinsertComps_le {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (m : WeightedTree γ β) (revPre : List (WeightedTree γ β)) :
    gwReinsertComps m revPre ≤ revPre.length := by
  induction revPre with
  | nil => simp [gwReinsertComps]
  | cons u revPre ih =>
    simp only [gwReinsertComps]
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem gwStepComps_le {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (F : List (WeightedTree γ β)) : gwStepComps F ≤ 2 * (F.length - 2) := by
  unfold gwStepComps
  rcases hfind : gwFind [] F with _ | ⟨revPre, x, y, suf⟩
  · exact Nat.zero_le _
  · dsimp only
    have hlen_rev : revPre.length ≤ F.length - 2 := by
      have h := (gwFind_length_eq hfind).2
      simp only [List.length_nil, zero_add] at h
      omega
    have h1 := gwFindComps_le F
    have h2 := gwReinsertComps_le ⟨.branch x.tree y.tree, x.wt + y.wt⟩ revPre
    omega

private theorem gwPhase1Fuel_congr {γ β : Type*} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] :
    ∀ (f₁ f₂ : ℕ) (F : List (WeightedTree γ β)), F.length ≤ f₁ → F.length ≤ f₂ →
      gwPhase1Fuel f₁ F = gwPhase1Fuel f₂ F
  | 0, f₂, F, h₁, _ => by
    have hnil : F = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h₁)
    cases f₂ <;> simp [hnil, gwPhase1Fuel]
  | f₁ + 1, 0, F, _, h₂ => by
    have hnil : F = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h₂)
    simp [hnil, gwPhase1Fuel]
  | f₁ + 1, f₂ + 1, [], _, _ => rfl
  | f₁ + 1, f₂ + 1, [_], _, _ => rfl
  | f₁ + 1, f₂ + 1, a :: b :: rest, h₁, h₂ => by
    simp only [gwPhase1Fuel]
    rcases hs : gwStep (a :: b :: rest) with _ | F'
    · rfl
    · have hlen := gwStep_length hs
      exact gwPhase1Fuel_congr f₁ f₂ F' (by omega) (by omega)

private theorem gwPhase1_step {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    {a b : WeightedTree γ β} {rest F' : List (WeightedTree γ β)}
    (hs : gwStep (a :: b :: rest) = some F') :
    gwPhase1 (a :: b :: rest) = gwPhase1 F' := by
  have hlen := gwStep_length hs
  unfold gwPhase1
  simp only [List.length_cons, gwPhase1Fuel, hs]
  exact gwPhase1Fuel_congr (rest.length + 1) F'.length F'
    (by simp only [List.length_cons] at hlen; omega) le_rfl

/-- Exact merge count of Phase 1: on any nonempty forest `F`, `gwPhase1` performs exact
`F.length - 1` combine-and-reinsert merges. -/
theorem gwPhase1Merges_eq {γ β : Type*} [Add β] [LinearOrder β]
    {F : List (WeightedTree γ β)} (hne : F ≠ []) :
    gwPhase1Merges F = F.length - 1 := by
  suffices h : ∀ (fuel : ℕ) (G : List (WeightedTree γ β)),
      G ≠ [] → G.length ≤ fuel → gwPhase1MergesFuel fuel G = G.length - 1 from
    h F.length F hne le_rfl
  intro fuel
  induction fuel with
  | zero => intro G hne hle; exact absurd (List.length_eq_zero_iff.mp (by omega)) hne
  | succ fuel ih =>
    intro G hne hle
    rcases G with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact absurd rfl hne
    · simp [gwPhase1MergesFuel]
    · obtain ⟨A, B, suf, x, y, _, hstep, _, _, _, _⟩ := gwStep_spec (F := a :: b :: rest) (by simp)
      set F' := A ++ ⟨.branch x.tree y.tree, x.wt + y.wt⟩ :: B ++ suf
      simp only [gwPhase1MergesFuel, hstep]
      have hlen := gwStep_length hstep
      have hne' : F' ≠ [] :=
        List.ne_nil_of_length_pos (by simp only [List.length_cons] at hlen; omega)
      rw [ih F' hne' (by omega)]
      simp only [List.length_cons] at hlen ⊢
      omega

/-- Honest comparison bound for pure-list Phase 1: on any forest `F`, `gwPhase1` performs at most
`(F.length - 1) * (F.length - 2)` weight comparisons (quadratic in the worst case for plain lists;
see module docstring). -/
theorem gwPhase1Comparisons_le {γ β : Type*} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] (F : List (WeightedTree γ β)) :
    gwPhase1Comparisons F ≤ (F.length - 1) * (F.length - 2) := by
  suffices h : ∀ (fuel : ℕ) (G : List (WeightedTree γ β)),
      G.length ≤ fuel → gwPhase1CompsFuel fuel G ≤ (G.length - 1) * (G.length - 2) from
    h F.length F le_rfl
  intro fuel
  induction fuel with
  | zero => intro G _; simp [gwPhase1CompsFuel]
  | succ fuel ih =>
    intro G hle
    rcases G with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [gwPhase1CompsFuel]
    · simp [gwPhase1CompsFuel]
    · simp only [gwPhase1CompsFuel]
      rcases hs : gwStep (a :: b :: rest) with _ | F'
      · exact Nat.zero_le _
      · dsimp only
        have hlen := gwStep_length hs
        have hstep := gwStepComps_le (a :: b :: rest)
        have hih := ih F' (by omega)
        set m := rest.length
        have hF' : F'.length = m + 1 := by simp only [List.length_cons] at hlen; omega
        rw [hF'] at hih
        have hG : (a :: b :: rest).length = m + 2 := by simp [m]
        rw [hG] at hstep ⊢
        have hs1 : m + 2 - 1 = m + 1 := by omega
        have hs2 : m + 2 - 2 = m := by omega
        have hs3 : m + 1 - 1 = m := by omega
        have hs4 : m + 1 - 2 = m - 1 := by omega
        rw [hs2] at hstep
        rw [hs1, hs2]
        rw [hs3, hs4] at hih
        have hmul : 2 * m + m * (m - 1) ≤ (m + 1) * m := by
          cases m with
          | zero => simp
          | succ k =>
            have hk : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
            rw [hk]
            nlinarith
        omega

/-! ## Parametricity of Phase 1 under weight-preserving leaf substitution -/

private def substTree {γ₁ γ₂ : Type*} (φ : γ₁ → CodeTree γ₂) (t : CodeTree γ₁) : CodeTree γ₂ :=
  (t.map φ).join

private theorem substTree_branch {γ₁ γ₂ : Type*} (φ : γ₁ → CodeTree γ₂) (l r : CodeTree γ₁) :
    substTree φ (.branch l r) = .branch (substTree φ l) (substTree φ r) := rfl

private def mapForest {γ₁ γ₂ β : Type*} (φ : γ₁ → CodeTree γ₂)
    (F : List (WeightedTree γ₁ β)) : List (WeightedTree γ₂ β) :=
  F.map fun e => ⟨substTree φ e.tree, e.wt⟩

private theorem gwFind_mapForest {γ₁ γ₂ β : Type*} [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] (φ : γ₁ → CodeTree γ₂)
    (acc rest : List (WeightedTree γ₁ β)) :
    gwFind (mapForest φ acc) (mapForest φ rest) =
      (gwFind acc rest).map fun (rp, x, y, sf) =>
        (mapForest φ rp, ⟨substTree φ x.tree, x.wt⟩, ⟨substTree φ y.tree, y.wt⟩,
          mapForest φ sf) := by
  induction rest generalizing acc with
  | nil => simp [mapForest, gwFind]
  | cons a t ih =>
    cases t with
    | nil => simp [mapForest, gwFind]
    | cons b t' =>
      cases t' with
      | nil => simp [mapForest, gwFind]
      | cons c cs =>
        simp only [mapForest, List.map_cons, gwFind]
        split_ifs
        · rfl
        · simpa [mapForest] using ih (a :: acc)

private theorem gwReinsert_mapForest {γ₁ γ₂ β : Type*} [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] (φ : γ₁ → CodeTree γ₂)
    (m : WeightedTree γ₁ β) (revPre skipped : List (WeightedTree γ₁ β)) :
    gwReinsert ⟨substTree φ m.tree, m.wt⟩ (mapForest φ revPre) (mapForest φ skipped) =
      let res := gwReinsert m revPre skipped
      (mapForest φ res.1, mapForest φ res.2) := by
  induction revPre generalizing skipped with
  | nil => simp [mapForest, gwReinsert]
  | cons u revPre ih =>
    simp only [mapForest, List.map_cons, gwReinsert]
    split_ifs
    · simp [List.map_reverse]
    · simpa [mapForest] using ih (u :: skipped)

private theorem gwStep_mapForest {γ₁ γ₂ β : Type*} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] (φ : γ₁ → CodeTree γ₂)
    (F : List (WeightedTree γ₁ β)) :
    gwStep (mapForest φ F) = (gwStep F).map (mapForest φ) := by
  unfold gwStep
  rw [show ([] : List (WeightedTree γ₂ β)) = mapForest φ [] from rfl, gwFind_mapForest]
  rcases gwFind [] F with _ | ⟨rp, x, y, sf⟩
  · rfl
  · dsimp only [Option.map_some]
    let m : WeightedTree γ₁ β := ⟨.branch x.tree y.tree, x.wt + y.wt⟩
    have hre := gwReinsert_mapForest φ m rp []
    simp only [mapForest, List.map_nil] at hre
    change some ((gwReinsert ⟨substTree φ m.tree, m.wt⟩ (mapForest φ rp) []).1 ++
        ⟨substTree φ m.tree, m.wt⟩ ::
          (gwReinsert ⟨substTree φ m.tree, m.wt⟩ (mapForest φ rp) []).2 ++
        mapForest φ sf) =
      some (mapForest φ ((gwReinsert m rp []).1 ++ m :: (gwReinsert m rp []).2 ++ sf))
    simp only [mapForest]
    rw [hre]
    simp

private theorem gwPhase1_mapForest {γ₁ γ₂ β : Type*} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] (φ : γ₁ → CodeTree γ₂)
    (F : List (WeightedTree γ₁ β)) :
    gwPhase1 (mapForest φ F) = (gwPhase1 F).map (substTree φ) := by
  suffices h : ∀ (fuel : ℕ) (G : List (WeightedTree γ₁ β)),
      gwPhase1Fuel fuel (mapForest φ G) = (gwPhase1Fuel fuel G).map (substTree φ) by
    simpa [gwPhase1, mapForest] using h F.length F
  intro fuel
  induction fuel with
  | zero => intro G; rfl
  | succ fuel ih =>
    intro G
    rcases G with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rfl
    · rfl
    · simp only [mapForest, List.map_cons, gwPhase1Fuel]
      have hs := gwStep_mapForest φ (a :: b :: rest)
      simp only [mapForest, List.map_cons] at hs
      rw [hs]
      rcases gwStep (a :: b :: rest) with _ | G'
      · rfl
      · simpa [mapForest] using ih G'

/-! ## Depth extraction specification -/

private theorem size_foldl_setIfInBounds (L : List (ℕ × ℕ)) (arr : Array ℕ) :
    (L.foldl (fun a p => a.setIfInBounds p.1 p.2) arr).size = arr.size := by
  induction L generalizing arr with
  | nil => rfl
  | cons p L ih => simp [ih, Array.size_setIfInBounds]

private theorem length_extractDepths (n : ℕ) (t : CodeTree ℕ) :
    (extractDepths n t).length = n := by
  simp [extractDepths, size_foldl_setIfInBounds]

private theorem getElem?_foldl_setIfInBounds_of_notMem {L : List (ℕ × ℕ)} {arr : Array ℕ} {i : ℕ}
    (hnot : i ∉ L.map Prod.fst) :
    (L.foldl (fun a p => a.setIfInBounds p.1 p.2) arr)[i]? = arr[i]? := by
  induction L generalizing arr with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rw [List.foldl_cons, ih hnot.2]
    by_cases hp : p.1 < arr.size
    · by_cases hi : i < arr.size
      · rw [Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds]; exact hi),
          Array.getElem?_eq_getElem hi]
        congr 1
        simp [Array.setIfInBounds, hp, Array.getElem_set, Ne.symm hnot.1]
      · rw [Array.getElem?_eq_none (by rw [Array.size_setIfInBounds]; omega),
          Array.getElem?_eq_none (by omega)]
    · simp [Array.setIfInBounds, hp]

private theorem getElem_extractDepths_of_mem {n i d : ℕ} {t : CodeTree ℕ}
    (hnodup : t.leaves.Nodup) (hmem : (i, d) ∈ t.leafDepths) (hi : i < n) :
    (extractDepths n t)[i]'(by rw [length_extractDepths]; exact hi) = d := by
  have hfold : ∀ (L : List (ℕ × ℕ)) (arr : Array ℕ), arr.size = n →
      (L.map Prod.fst).Nodup → (i, d) ∈ L →
      (L.foldl (fun a p => a.setIfInBounds p.1 p.2) arr)[i]? = some d := by
    intro L
    induction L with
    | nil => intro _ _ _ h; cases h
    | cons p L ih =>
      intro arr hsz hnd hm
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [List.foldl_cons, getElem?_foldl_setIfInBounds_of_notMem hnd.1,
          Array.getElem?_eq_getElem (by rw [Array.size_setIfInBounds, hsz]; exact hi)]
        simp
      · exact ih (arr.setIfInBounds p.1 p.2) (by rw [Array.size_setIfInBounds, hsz]) hnd.2 hm'
  have hq := hfold t.leafDepths (Array.replicate n 0) (by simp)
    (by rwa [CodeTree.map_fst_leafDepths]) hmem
  have hlist : (extractDepths n t)[i]? = some d := by
    simpa [extractDepths] using hq
  rw [List.getElem?_eq_getElem (by rw [length_extractDepths]; exact hi)] at hlist
  exact Option.some.inj hlist

private theorem leafDepths_substTree {γ₁ γ₂ : Type*} (φ : γ₁ → CodeTree γ₂) (t : CodeTree γ₁) :
    (substTree φ t).leafDepths =
      (t.leafDepths.map fun p => (φ p.1).leafDepths.map fun q => (q.1, q.2 + p.2)).flatten := by
  induction t with
  | leaf a => simp [substTree, CodeTree.map, CodeTree.join, CodeTree.leafDepths]
  | branch l r ihl ihr =>
    rw [substTree_branch, CodeTree.leafDepths, ihl, ihr]
    simp only [CodeTree.leafDepths, List.map_append, List.flatten_append, List.map_flatten,
      List.map_map, Function.comp_def]
    congr 1

/-! ## Tree-surgery engine: `cutAtDepth`, uniform-depth slice replacement, and pair shifts -/

/-- Sequence of root-to-leaf depths of `t` in left-to-right order. -/
private def depths {α : Type*} (t : CodeTree α) : List ℕ :=
  t.leafDepths.map Prod.snd

private theorem length_depths {α : Type*} (t : CodeTree α) :
    (depths t).length = t.leaves.length := by
  rw [depths, List.length_map, ← CodeTree.map_fst_leafDepths, List.length_map]

private theorem depths_join {α : Type*} (S : CodeTree (CodeTree α)) :
    depths S.join = (S.leafDepths.map fun p => (depths p.1).map (· + p.2)).flatten := by
  induction S with
  | leaf t => simp [CodeTree.join, depths, CodeTree.leafDepths]
  | branch l r ihl ihr =>
    have hshift (T : CodeTree (CodeTree α)) :
        ((T.join.leafDepths.map fun p => (p.1, p.2 + 1)).map Prod.snd) =
          (depths T.join).map (· + 1) := by
      simp [depths, List.map_map, Function.comp_def]
    rw [CodeTree.join, depths, CodeTree.leafDepths, List.map_append, hshift l, hshift r, ihl, ihr]
    simp only [CodeTree.leafDepths, List.map_append, List.flatten_append, List.map_flatten,
      List.map_map, Function.comp_def]
    congr 1

/-- Replace the leaves of `t` left-to-right by `xs` (when `xs.length = t.leaves.length`). -/
private def replaceLeaves {α γ : Type*} :
    (t : CodeTree α) → (xs : List γ) → xs.length = t.leaves.length → CodeTree γ
  | .leaf _, [a], _ => .leaf a
  | .leaf _, [], h => absurd h (by simp)
  | .leaf _, _ :: _ :: _, h => absurd h (by simp)
  | .branch l r, xs, h =>
    .branch
      (replaceLeaves l (xs.take l.leaves.length) (by
        simp only [CodeTree.leaves_branch, List.length_append] at h
        simp only [List.length_take]; omega))
      (replaceLeaves r (xs.drop l.leaves.length) (by
        simp only [CodeTree.leaves_branch, List.length_append] at h
        simp only [List.length_drop]; omega))

private theorem leaves_replaceLeaves {α γ : Type*} (t : CodeTree α) (xs : List γ)
    (h : xs.length = t.leaves.length) :
    (replaceLeaves t xs h).leaves = xs := by
  induction t generalizing xs with
  | leaf _ =>
    rcases xs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp [replaceLeaves] at h ⊢
  | branch l r ihl ihr =>
    simp only [replaceLeaves, CodeTree.leaves_branch, ihl, ihr, List.take_append_drop]

private theorem leafDepths_replaceLeaves {α γ : Type*} (t : CodeTree α) (xs : List γ)
    (h : xs.length = t.leaves.length) :
    (replaceLeaves t xs h).leafDepths = xs.zip (depths t) := by
  induction t generalizing xs with
  | leaf _ =>
    rcases xs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp [replaceLeaves, depths, CodeTree.leafDepths] at h ⊢
  | branch l r ihl ihr =>
    simp only [replaceLeaves, CodeTree.leafDepths, ihl, ihr, depths, List.map_append]
    have hmap_succ : ∀ L : List (α × ℕ),
        (L.map fun p => (p.1, p.2 + 1)).map Prod.snd = (L.map Prod.snd).map (· + 1) := fun L => by
      simp [List.map_map, Function.comp_def]
    rw [hmap_succ, hmap_succ]
    have hlen₁ : (xs.take l.leaves.length).length =
        ((l.leafDepths.map Prod.snd).map (· + 1)).length := by
      simp only [CodeTree.leaves_branch, List.length_append] at h
      have hl : l.leaves.length = l.leafDepths.length := by
        rw [← CodeTree.map_fst_leafDepths, List.length_map]
      simp only [List.length_take, List.length_map]
      omega
    conv_rhs => rw [← List.take_append_drop l.leaves.length xs]
    rw [List.zip_append hlen₁]
    simp [List.zip_map_right, List.map_map, Function.comp_def, Prod.map_def]

/-- Cut `t` at depth `d`: every node at depth `d` becomes a leaf subtree in the returned skeleton,
while any leaf already at depth `< d` remains `.leaf (.leaf a)`. -/
private def cutAtDepth {α : Type*} : ℕ → CodeTree α → CodeTree (CodeTree α)
  | 0, t => .leaf t
  | _ + 1, .leaf a => .leaf (.leaf a)
  | d + 1, .branch l r => .branch (cutAtDepth d l) (cutAtDepth d r)

private theorem join_cutAtDepth {α : Type*} (d : ℕ) (t : CodeTree α) :
    (cutAtDepth d t).join = t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | leaf _ => rfl
    | branch l r => simp [cutAtDepth, CodeTree.join, ih]

private theorem cutAtDepth_spec {α : Type*} (d : ℕ) (t : CodeTree α) :
    ∀ p ∈ (cutAtDepth d t).leafDepths, p.2 ≤ d ∧ (p.2 < d → ∃ a, p.1 = .leaf a) := by
  induction d generalizing t with
  | zero =>
    intro p hp
    simp only [cutAtDepth, CodeTree.leafDepths, List.mem_singleton] at hp
    subst hp
    exact ⟨le_rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ d ih =>
    cases t with
    | leaf a =>
      intro p hp
      simp only [cutAtDepth, CodeTree.leafDepths, List.mem_singleton] at hp
      subst hp
      exact ⟨Nat.zero_le _, fun _ => ⟨a, rfl⟩⟩
    | branch l r =>
      intro p hp
      simp only [cutAtDepth, CodeTree.leafDepths, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨hle, hlt⟩ := ih l q hq
        exact ⟨Nat.succ_le_succ hle, fun h => hlt (Nat.lt_of_succ_lt_succ h)⟩
      · obtain ⟨hle, hlt⟩ := ih r q hq
        exact ⟨Nat.succ_le_succ hle, fun h => hlt (Nat.lt_of_succ_lt_succ h)⟩

/-- Total cost of `S.join` written directly as a sum over `S.leafDepths`. -/
private theorem weightedPathLength_join_eq_sum {α β : Type*} [AddCommMonoid β]
    (w : α → β) (S : CodeTree (CodeTree α)) :
    S.join.weightedPathLength w =
      (S.leafDepths.map fun p => p.2 • p.1.weight w + p.1.weightedPathLength w).sum := by
  rw [CodeTree.weightedPathLength_join, CodeTree.weightedPathLength_eq_sum_leafDepths,
    ← CodeTree.map_fst_leafDepths S, List.map_map, Function.comp_def, List.sum_map_add]

/-- Workhorse uniform-depth slice replacement: given a skeleton `S` whose `leafDepths` decomposes
as `ldP ++ U.map (·, d) ++ ldQ`, replacing `U` by any list `V` of the same length preserves the
depth `d` of every replaced slot and yields exact formulas for leaves, depths, and cost. -/
private theorem replaceUniformSlice {β : Type*} [AddCommMonoid β]
    (S : CodeTree (CodeTree β)) (ldP ldQ : List (CodeTree β × ℕ))
    (U V : List (CodeTree β)) (d : ℕ)
    (hld : S.leafDepths = ldP ++ U.map (fun u => (u, d)) ++ ldQ)
    (hlen : V.length = U.length) :
    ∃ T' : CodeTree β,
      T'.leaves =
        (ldP.map fun p => p.1.leaves).flatten ++
          (V.map CodeTree.leaves).flatten ++
          (ldQ.map fun p => p.1.leaves).flatten ∧
      depths T' =
        (ldP.map fun p => (depths p.1).map (· + p.2)).flatten ++
          (V.map fun v => (depths v).map (· + d)).flatten ++
          (ldQ.map fun p => (depths p.1).map (· + p.2)).flatten ∧
      T'.weightedPathLength id =
        (ldP.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum +
          (d • (V.map (CodeTree.weight id)).sum + (V.map (CodeTree.weightedPathLength id)).sum) +
          (ldQ.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum ∧
      S.join.weightedPathLength id =
        (ldP.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum +
          (d • (U.map (CodeTree.weight id)).sum + (U.map (CodeTree.weightedPathLength id)).sum) +
          (ldQ.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum := by
  let xs : List (CodeTree β) := ldP.map Prod.fst ++ V ++ ldQ.map Prod.fst
  have hxs_len : xs.length = S.leaves.length := by
    rw [← CodeTree.map_fst_leafDepths S, hld]
    simp [xs, hlen]
  let S' := replaceLeaves S xs hxs_len
  have hS'_ld : S'.leafDepths = ldP ++ V.map (fun v => (v, d)) ++ ldQ := by
    rw [leafDepths_replaceLeaves]
    have hds : depths S = ldP.map Prod.snd ++ List.replicate U.length d ++ ldQ.map Prod.snd := by
      simp [depths, hld, List.map_map, Function.comp_def, List.map_const']
    have hzip_self (L : List (CodeTree β × ℕ)) : (L.map Prod.fst).zip (L.map Prod.snd) = L := by
      rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    have hzip_rep : V.zip (List.replicate U.length d) = V.map (fun v => (v, d)) := by
      rw [← hlen]
      clear hds hxs_len hld hlen xs S' S ldP ldQ U
      induction V with
      | nil => rfl
      | cons v vs ih => simp [List.replicate_succ, ih]
    rw [hds, show xs = ldP.map Prod.fst ++ (V ++ ldQ.map Prod.fst) by simp [xs, List.append_assoc],
      List.append_assoc, List.zip_append (by simp), List.zip_append (by simp [hlen]),
      hzip_self ldP, hzip_self ldQ, hzip_rep, ← List.append_assoc]
  have hmid_sum (W : List (CodeTree β)) :
      ((W.map fun u => (u, d)).map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum =
        d • (W.map (CodeTree.weight id)).sum + (W.map (CodeTree.weightedPathLength id)).sum := by
    simp only [List.map_map, Function.comp_def, List.sum_map_add]
    congr 1
    induction W with
    | nil => simp
    | cons u us ih => simp [ih]
  refine ⟨S'.join, ?_, ?_, ?_, ?_⟩
  · rw [CodeTree.leaves_join, ← CodeTree.map_fst_leafDepths S', hS'_ld]
    simp [List.map_append, List.flatten_append, List.map_map, Function.comp_def]
  · rw [depths_join, hS'_ld]
    simp [List.map_append, List.flatten_append, List.map_map, Function.comp_def]
  · rw [weightedPathLength_join_eq_sum id S', hS'_ld]
    simp only [List.map_append, List.sum_append, hmid_sum]
  · rw [weightedPathLength_join_eq_sum id S, hld]
    simp only [List.map_append, List.sum_append, hmid_sum]

/-! ## Pair-shift algebra (used for B1, B2, and Claim A1) -/

/-- Shift `x` rightwards through pairs `[(l₁, r₁), ..., (lₛ, rₛ)]`, returning
`([branch x l₁, branch r₁ l₂, ..., branch r_{s-1} lₛ], rₛ)`. -/
private def pairShiftRight {α : Type*} (x : CodeTree α) :
    List (CodeTree α × CodeTree α) → List (CodeTree α) × CodeTree α
  | [] => ([], x)
  | (l, r) :: ps =>
    let res := pairShiftRight r ps
    (.branch x l :: res.1, res.2)

private theorem pairShiftRight_spec {β : Type*} [AddCommMonoid β] (x : CodeTree β)
    (ps : List (CodeTree β × CodeTree β)) :
    let res := pairShiftRight x ps
    res.1.length = ps.length ∧
      (res.1.map CodeTree.leaves).flatten ++ res.2.leaves =
        x.leaves ++ (ps.map fun p => (CodeTree.branch p.1 p.2).leaves).flatten ∧
      (res.1.map (CodeTree.weightedPathLength id)).sum + res.2.weightedPathLength id +
          res.2.weight id =
        x.weightedPathLength id + x.weight id +
          (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum := by
  induction ps generalizing x with
  | nil => simp [pairShiftRight]
  | cons p ps ih =>
    rcases p with ⟨l, r⟩
    obtain ⟨hlen, hleaves, hwpl⟩ := ih r
    refine ⟨by simp [pairShiftRight, hlen], by
        simp only [pairShiftRight, List.map_cons, List.flatten_cons, CodeTree.leaves_branch,
          List.append_assoc, hleaves], ?_⟩
    simp only [pairShiftRight, List.map_cons, List.sum_cons, CodeTree.weightedPathLength_branch]
    have h := congrArg (· + (x.weightedPathLength id + l.weightedPathLength id +
      (x.weight id + l.weight id))) hwpl
    calc x.weightedPathLength id + l.weightedPathLength id + (x.weight id + l.weight id) +
            ((pairShiftRight r ps).1.map (CodeTree.weightedPathLength id)).sum +
            (pairShiftRight r ps).2.weightedPathLength id + (pairShiftRight r ps).2.weight id
        = ((pairShiftRight r ps).1.map (CodeTree.weightedPathLength id)).sum +
            (pairShiftRight r ps).2.weightedPathLength id + (pairShiftRight r ps).2.weight id +
            (x.weightedPathLength id + l.weightedPathLength id + (x.weight id + l.weight id)) := by
          ac_rfl
      _ = r.weightedPathLength id + r.weight id +
            (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum +
            (x.weightedPathLength id + l.weightedPathLength id + (x.weight id + l.weight id)) := h
      _ = x.weightedPathLength id + x.weight id +
            (l.weightedPathLength id + r.weightedPathLength id + (l.weight id + r.weight id) +
              (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum) := by
          ac_rfl

/-- Dual leftward shift through pairs `[(l₁, r₁), ..., (lₛ, rₛ)]` ending at `y`, returning
`(l₁, [branch r₁ l₂, ..., branch rₛ y])`. -/
private def pairShiftLeft {α : Type*} :
    List (CodeTree α × CodeTree α) → CodeTree α → CodeTree α × List (CodeTree α)
  | [], y => (y, [])
  | (l, r) :: ps, y =>
    let res := pairShiftLeft ps y
    (l, .branch r res.1 :: res.2)

private theorem pairShiftLeft_spec {β : Type*} [AddCommMonoid β]
    (ps : List (CodeTree β × CodeTree β)) (y : CodeTree β) :
    let res := pairShiftLeft ps y
    res.2.length = ps.length ∧
      res.1.leaves ++ (res.2.map CodeTree.leaves).flatten =
        (ps.map fun p => (CodeTree.branch p.1 p.2).leaves).flatten ++ y.leaves ∧
      res.1.weightedPathLength id + res.1.weight id +
          (res.2.map (CodeTree.weightedPathLength id)).sum =
        (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum +
          y.weightedPathLength id + y.weight id := by
  induction ps with
  | nil => simp [pairShiftLeft]
  | cons p ps ih =>
    rcases p with ⟨l, r⟩
    obtain ⟨hlen, hleaves, hwpl⟩ := ih
    refine ⟨by simp [pairShiftLeft, hlen], by
        simp only [pairShiftLeft, List.map_cons, List.flatten_cons, CodeTree.leaves_branch,
          List.append_assoc, hleaves], ?_⟩
    simp only [pairShiftLeft, List.map_cons, List.sum_cons, CodeTree.weightedPathLength_branch]
    have h := congrArg (· + (l.weightedPathLength id + r.weightedPathLength id +
      (l.weight id + r.weight id))) hwpl
    calc l.weightedPathLength id + l.weight id +
            (r.weightedPathLength id + (pairShiftLeft ps y).1.weightedPathLength id +
              (r.weight id + (pairShiftLeft ps y).1.weight id) +
              ((pairShiftLeft ps y).2.map (CodeTree.weightedPathLength id)).sum)
        = (pairShiftLeft ps y).1.weightedPathLength id + (pairShiftLeft ps y).1.weight id +
            ((pairShiftLeft ps y).2.map (CodeTree.weightedPathLength id)).sum +
            (l.weightedPathLength id + r.weightedPathLength id + (l.weight id + r.weight id)) := by
          ac_rfl
      _ = (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum +
            y.weightedPathLength id + y.weight id +
            (l.weightedPathLength id + r.weightedPathLength id + (l.weight id + r.weight id)) := h
      _ = l.weightedPathLength id + r.weightedPathLength id + (l.weight id + r.weight id) +
            (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum +
            y.weightedPathLength id + y.weight id := by
          ac_rfl

private theorem list_sum_nonneg {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {L : List β} (hnn : ∀ x ∈ L, 0 ≤ x) : 0 ≤ L.sum := by
  induction L with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact add_nonneg (hnn x List.mem_cons_self)
      (ih fun y hy => hnn y (List.mem_cons_of_mem _ hy))

private theorem le_sum_of_mem_nonneg {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {L : List β} {a : β} (hnn : ∀ x ∈ L, 0 ≤ x) (ha : a ∈ L) :
    a ≤ L.sum := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hxs := list_sum_nonneg (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
      simpa using add_le_add le_rfl hxs
    · have hx : 0 ≤ x := hnn x List.mem_cons_self
      have hle := ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) hmem
      simpa using add_le_add hx hle

/-- Tree-split lemma (`splitInsert_le`): for any `U : CodeTree β` whose leaves split into
nonempty parts `X ++ Y` with `0 ≤` all weights and `z ≤ X.getLast hX`, there exist `U_L, U_R` with
`U_L.leaves = X`, `U_R.leaves = z :: Y`, and `U_L.wpl + U_R.wpl ≤ U.wpl`. -/
private theorem splitInsert_le {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    (U : CodeTree β) {X Y : List β} (z : β)
    (hXY : U.leaves = X ++ Y) (hX : X ≠ []) (hY : Y ≠ [])
    (hnonneg : ∀ a ∈ U.leaves, 0 ≤ a) (hz : z ≤ X.getLast hX) :
    ∃ U_L U_R : CodeTree β,
      U_L.leaves = X ∧ U_R.leaves = z :: Y ∧
      U_L.weightedPathLength id + U_R.weightedPathLength id ≤ U.weightedPathLength id := by
  induction U generalizing X Y with
  | leaf a =>
    have h1 := congrArg List.length hXY
    have h2 := List.length_pos_of_ne_nil hX
    have h3 := List.length_pos_of_ne_nil hY
    simp only [CodeTree.leaves_leaf, List.length_singleton, List.length_append] at h1
    omega
  | branch A B ihA ihB =>
    simp only [CodeTree.leaves_branch] at hXY
    have hnnA : ∀ a ∈ A.leaves, 0 ≤ a := fun a ha =>
      hnonneg a (CodeTree.leaves_branch A B ▸ List.mem_append_left _ ha)
    have hnnB : ∀ a ∈ B.leaves, 0 ≤ a := fun a ha =>
      hnonneg a (CodeTree.leaves_branch A B ▸ List.mem_append_right _ ha)
    have hnnX : ∀ a ∈ X, 0 ≤ a := fun a ha =>
      hnonneg a (CodeTree.leaves_branch A B ▸ hXY ▸ List.mem_append_left _ ha)
    have hz_sum : z ≤ X.sum := hz.trans (le_sum_of_mem_nonneg hnnX (List.getLast_mem hX))
    rcases lt_trichotomy X.length A.leaves.length with hlt | heq | hgt
    · have hA_split : A.leaves = X ++ (A.leaves.drop X.length) := by
        have ht := congrArg (List.take X.length) hXY
        rw [List.take_append_of_le_length (le_of_lt hlt), List.take_left] at ht
        simpa [ht] using (List.take_append_drop X.length A.leaves).symm
      set Y₁ := A.leaves.drop X.length
      have hY₁_ne : Y₁ ≠ [] :=
        List.ne_nil_of_length_pos (by simp only [Y₁, List.length_drop]; omega)
      have hY_eq : Y = Y₁ ++ B.leaves := by
        have hd := congrArg (List.drop X.length) hXY
        rw [List.drop_append_of_le_length (le_of_lt hlt), List.drop_left] at hd
        exact hd.symm
      obtain ⟨A_L, A_R, hAL, hAR, hAwpl⟩ := ihA hA_split hX hY₁_ne hnnA hz
      refine ⟨A_L, .branch A_R B, hAL, by simp [hAR, hY_eq], ?_⟩
      have hAR_wt : A_R.weight id ≤ A.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hAR, hA_split,
          List.map_id, List.map_id, List.sum_cons, List.sum_append]
        exact add_le_add hz_sum le_rfl
      simp only [CodeTree.weightedPathLength_branch]
      calc A_L.weightedPathLength id +
              (A_R.weightedPathLength id + B.weightedPathLength id + (A_R.weight id + B.weight id))
          = (A_L.weightedPathLength id + A_R.weightedPathLength id) + B.weightedPathLength id +
              (A_R.weight id + B.weight id) := by ac_rfl
        _ ≤ A.weightedPathLength id + B.weightedPathLength id + (A.weight id + B.weight id) :=
            add_le_add (add_le_add hAwpl le_rfl) (add_le_add hAR_wt le_rfl)
    · have ⟨hXA, hYB⟩ := List.append_inj hXY.symm heq
      refine ⟨A, .branch (.leaf z) B, hXA.symm, by simp [hYB], ?_⟩
      have hzA : z ≤ A.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, ← hXA, List.map_id]
        exact hz_sum
      simp only [CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
        CodeTree.weight_leaf, zero_add]
      calc A.weightedPathLength id + (B.weightedPathLength id + (z + B.weight id))
          = A.weightedPathLength id + B.weightedPathLength id + (z + B.weight id) := by ac_rfl
        _ ≤ A.weightedPathLength id + B.weightedPathLength id + (A.weight id + B.weight id) :=
            add_le_add le_rfl (add_le_add hzA le_rfl)
    · set X₂ := X.drop A.leaves.length
      have hX_split : X = A.leaves ++ X₂ := by
        have ht := congrArg (List.take A.leaves.length) hXY
        rw [List.take_left, List.take_append_of_le_length (le_of_lt hgt)] at ht
        exact (List.take_append_drop A.leaves.length X).symm.trans (congrArg (· ++ X₂) ht.symm)
      have hB_split : B.leaves = X₂ ++ Y := by
        have hd := congrArg (List.drop A.leaves.length) hXY
        rw [List.drop_left, List.drop_append_of_le_length (le_of_lt hgt)] at hd
        exact hd
      have hX₂_ne : X₂ ≠ [] :=
        List.ne_nil_of_length_pos (by simp only [X₂, List.length_drop]; omega)
      have hz₂ : z ≤ X₂.getLast hX₂_ne := by
        have hlast : X.getLast hX = X₂.getLast hX₂_ne := by
          have h1 : (A.leaves ++ X₂).getLast (by simp [hX₂_ne]) = X₂.getLast hX₂_ne :=
            List.getLast_append_right hX₂_ne
          exact (by simp [hX_split] : X.getLast hX = (A.leaves ++ X₂).getLast _).trans h1
        exact hlast ▸ hz
      obtain ⟨B_L, B_R, hBL, hBR, hBwpl⟩ := ihB hB_split hX₂_ne hY hnnB hz₂
      refine ⟨.branch A B_L, B_R, by simp [hBL, hX_split], hBR, ?_⟩
      have hBL_wt : B_L.weight id ≤ B.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hBL, hB_split,
          List.map_id, List.map_id, List.sum_append]
        have hYnn := list_sum_nonneg fun y hy => hnnB y (hB_split ▸ List.mem_append_right _ hy)
        simpa using add_le_add le_rfl hYnn
      simp only [CodeTree.weightedPathLength_branch]
      calc A.weightedPathLength id + B_L.weightedPathLength id + (A.weight id + B_L.weight id) +
              B_R.weightedPathLength id
          = A.weightedPathLength id + (B_L.weightedPathLength id + B_R.weightedPathLength id) +
              (A.weight id + B_L.weight id) := by ac_rfl
        _ ≤ A.weightedPathLength id + B.weightedPathLength id + (A.weight id + B.weight id) :=
            add_le_add (add_le_add le_rfl hBwpl) (add_le_add le_rfl hBL_wt)

/-! ## Block slicing over `cutAtDepth` skeletons -/

private def flatLeaves {α : Type*} (L : List (CodeTree α × ℕ)) : List α :=
  (L.map fun p => p.1.leaves).flatten

private def flatDepths {α : Type*} (L : List (CodeTree α × ℕ)) : List ℕ :=
  (L.map fun p => (depths p.1).map (· + p.2)).flatten

private theorem flatLeaves_nil {α : Type*} : flatLeaves ([] : List (CodeTree α × ℕ)) = [] := rfl

private theorem flatLeaves_cons {α : Type*} (p : CodeTree α × ℕ) (L : List (CodeTree α × ℕ)) :
    flatLeaves (p :: L) = p.1.leaves ++ flatLeaves L := rfl

private theorem flatLeaves_append {α : Type*} (L₁ L₂ : List (CodeTree α × ℕ)) :
    flatLeaves (L₁ ++ L₂) = flatLeaves L₁ ++ flatLeaves L₂ := by
  simp [flatLeaves, List.map_append, List.flatten_append]

private theorem flatDepths_cons {α : Type*} (p : CodeTree α × ℕ) (L : List (CodeTree α × ℕ)) :
    flatDepths (p :: L) = (depths p.1).map (· + p.2) ++ flatDepths L := rfl

private theorem flatDepths_append {α : Type*} (L₁ L₂ : List (CodeTree α × ℕ)) :
    flatDepths (L₁ ++ L₂) = flatDepths L₁ ++ flatDepths L₂ := by
  simp [flatDepths, List.map_append, List.flatten_append]

private theorem length_flatDepths {α : Type*} (L : List (CodeTree α × ℕ)) :
    (flatDepths L).length = (flatLeaves L).length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp [flatDepths_cons, flatLeaves_cons, List.length_append, length_depths, ih]

private theorem depths_eq_flatDepths_cutAtDepth {α : Type*} (d : ℕ) (T : CodeTree α) :
    depths T = flatDepths (cutAtDepth d T).leafDepths := by
  conv_lhs => rw [← join_cutAtDepth d T]
  rw [depths_join]; rfl

/-- Locate the unique block in `L` covering leaf index `idx`. -/
private theorem sliceAtPos {α : Type*} (L : List (CodeTree α × ℕ)) {idx : ℕ}
    (hidx : idx < (flatLeaves L).length) :
    ∃ L₁ p L₂,
      L = L₁ ++ p :: L₂ ∧
      (flatLeaves L₁).length ≤ idx ∧
      idx < (flatLeaves L₁).length + p.1.leaves.length := by
  induction L generalizing idx with
  | nil => simp [flatLeaves] at hidx
  | cons p L ih =>
    rw [flatLeaves_cons, List.length_append] at hidx
    by_cases hlt : idx < p.1.leaves.length
    · exact ⟨[], p, L, rfl, Nat.zero_le _, by simpa [flatLeaves_nil] using hlt⟩
    · obtain ⟨L₁, q, L₂, hL, hlo, hhi⟩ := ih (idx := idx - p.1.leaves.length) (by omega)
      refine ⟨p :: L₁, q, L₂, by simp [hL], ?_, ?_⟩
      · rw [flatLeaves_cons, List.length_append]; omega
      · rw [flatLeaves_cons, List.length_append]; omega

/-- Slice `L` into `ldP ++ mid ++ ldQ` spanning leaf indices `[lo, hi]`. -/
private theorem sliceRange {α : Type*} (L : List (CodeTree α × ℕ)) {lo hi : ℕ}
    (hlohi : lo ≤ hi) (hhi : hi < (flatLeaves L).length) :
    ∃ ldP mid ldQ,
      L = ldP ++ mid ++ ldQ ∧
      mid ≠ [] ∧
      (∃ u₁ rest, mid = u₁ :: rest ∧
        (flatLeaves ldP).length ≤ lo ∧ lo < (flatLeaves ldP).length + u₁.1.leaves.length) ∧
      (∃ init u₂, mid = init ++ [u₂] ∧
        (flatLeaves (ldP ++ init)).length ≤ hi ∧
        hi < (flatLeaves (ldP ++ mid)).length) := by
  obtain ⟨L₁, p₁, R₁, hL₁, hlo₁, hlo₂⟩ := sliceAtPos L (lt_of_le_of_lt hlohi hhi)
  by_cases hsame : hi < (flatLeaves L₁).length + p₁.1.leaves.length
  · refine ⟨L₁, [p₁], R₁, by simpa using hL₁, List.cons_ne_nil _ _,
      ⟨p₁, [], rfl, hlo₁, hlo₂⟩,
      ⟨[], p₁, rfl, by simpa using hlo₁.trans hlohi, by
        simpa [flatLeaves_append, flatLeaves_cons, flatLeaves_nil] using hsame⟩⟩
  · have hhiR : hi - ((flatLeaves L₁).length + p₁.1.leaves.length) < (flatLeaves R₁).length := by
      rw [hL₁, flatLeaves_append, flatLeaves_cons, List.length_append, List.length_append] at hhi
      omega
    obtain ⟨M, p₂, L₂, hR₁, hhi₁, hhi₂⟩ := sliceAtPos R₁ hhiR
    refine ⟨L₁, p₁ :: (M ++ [p₂]), L₂, ?_, List.cons_ne_nil _ _,
      ⟨p₁, M ++ [p₂], rfl, hlo₁, hlo₂⟩,
      ⟨p₁ :: M, p₂, by simp, ?_, ?_⟩⟩
    · rw [hL₁, hR₁]; simp [List.append_assoc]
    · simp only [flatLeaves_append, flatLeaves_cons, List.length_append]
      omega
    · simp only [flatLeaves_append, flatLeaves_cons, flatLeaves_nil, List.length_append,
        List.length_nil, add_zero]
      omega

/-- Every block in `mid` from `sliceRange` has depth `d` when `L = (cutAtDepth d T).leafDepths`
and every leaf in `[lo, hi]` has depth `≥ d` in `T`. -/
private theorem cutAtDepth_slice_depth_eq {α : Type*} (d : ℕ) (T : CodeTree α)
    {ldP mid ldQ : List (CodeTree α × ℕ)} {lo hi : ℕ}
    (hL : (cutAtDepth d T).leafDepths = ldP ++ mid ++ ldQ)
    (hlo₁ : ∀ u₁ rest, mid = u₁ :: rest → lo < (flatLeaves ldP).length + u₁.1.leaves.length)
    (hhi₁ : ∀ init u₂, mid = init ++ [u₂] → (flatLeaves (ldP ++ init)).length ≤ hi)
    (hge : ∀ p (hp : p < (depths T).length), lo ≤ p → p ≤ hi → d ≤ (depths T)[p]'hp) :
    ∀ q ∈ mid, q.2 = d := by
  have hT_depths : depths T = flatDepths (ldP ++ mid ++ ldQ) := by
    rw [depths_eq_flatDepths_cutAtDepth d T, hL]
  intro q hq
  rcases List.append_of_mem hq with ⟨m₁, m₂, rfl⟩
  have hmem_cut : q ∈ (cutAtDepth d T).leafDepths := by
    rw [hL]; simp
  obtain ⟨hle_d, hlt_d⟩ := cutAtDepth_spec d T q hmem_cut
  by_contra hne
  have hlt : q.2 < d := Nat.lt_of_le_of_ne hle_d hne
  obtain ⟨a, hq_leaf⟩ := hlt_d hlt
  let pos := (flatLeaves (ldP ++ m₁)).length
  have hpos_lt_T : pos < (depths T).length := by
    rw [hT_depths, length_flatDepths]
    simp only [pos, flatLeaves_append, flatLeaves_cons, List.length_append, hq_leaf,
      CodeTree.leaves_leaf, List.length_singleton]
    omega
  have hpos_ge_lo : lo ≤ pos := by
    cases m₁ with
    | nil =>
      have h1 := hlo₁ q m₂ rfl
      simp only [hq_leaf, CodeTree.leaves_leaf, List.length_singleton] at h1
      simp only [pos, List.append_nil]
      omega
    | cons u₁ m₁' =>
      have h1 := hlo₁ u₁ (m₁' ++ q :: m₂) rfl
      simp only [pos, flatLeaves_append, flatLeaves_cons, List.length_append]
      omega
  have hpos_le_hi : pos ≤ hi := by
    cases m₂ with
    | nil =>
      have h1 := hhi₁ m₁ q (by simp)
      simpa [pos] using h1
    | cons v m₂' =>
      have hne_m₂ : v :: m₂' ≠ [] := List.cons_ne_nil _ _
      have hsplit_m₂ : v :: m₂' = (v :: m₂').dropLast ++ [(v :: m₂').getLast hne_m₂] :=
        (List.dropLast_append_getLast hne_m₂).symm
      have h1 := hhi₁ (m₁ ++ q :: (v :: m₂').dropLast) ((v :: m₂').getLast hne_m₂) (by
        rw [List.append_assoc, List.cons_append, ← hsplit_m₂])
      simp only [pos, flatLeaves_append, flatLeaves_cons, List.length_append] at h1 ⊢
      omega
  have hd_ge := hge pos hpos_lt_T hpos_ge_lo hpos_le_hi
  have hd_eq : (depths T)[pos]'hpos_lt_T = q.2 := by
    have hsplit_d : depths T =
        flatDepths (ldP ++ m₁) ++ ((depths q.1).map (· + q.2)) ++ flatDepths (m₂ ++ ldQ) := by
      rw [hT_depths]
      simp only [flatDepths_append, flatDepths_cons, List.append_assoc]
    have hpos_eq : pos = (flatDepths (ldP ++ m₁)).length := (length_flatDepths _).symm
    have hq_d : (depths q.1).map (· + q.2) = [q.2] := by
      simp [hq_leaf, depths, CodeTree.leafDepths]
    have hget : (depths T)[pos]? = some q.2 := by
      rw [hsplit_d, hq_d, hpos_eq, List.append_assoc, List.getElem?_append_right le_rfl,
        Nat.sub_self]
      rfl
    rw [List.getElem?_eq_getElem hpos_lt_T] at hget
    exact Option.some.inj hget
  omega

/-- If every leaf of block `u` (at depth `d` in `cutAtDepth d T`) has depth `> d` in `T`, then
`u` is a `.branch`, not a `.leaf`. -/
private theorem isBranch_of_cutAtDepth_gt {α : Type*} {d : ℕ} {T : CodeTree α}
    {ldP ldQ : List (CodeTree α × ℕ)} {u : CodeTree α}
    (hL : (cutAtDepth d T).leafDepths = ldP ++ (u, d) :: ldQ)
    (hgt : ∀ j (hj : j < u.leaves.length),
      d < (depths T)[(flatLeaves ldP).length + j]'(by
        rw [depths_eq_flatDepths_cutAtDepth d T, hL, length_flatDepths, flatLeaves_append,
          flatLeaves_cons, List.length_append, List.length_append]
        dsimp only
        omega)) :
    ∃ l r, u = .branch l r := by
  cases u with
  | branch l r => exact ⟨l, r, rfl⟩
  | leaf a =>
    have h1 := hgt 0 (by simp)
    have hT_d : depths T = flatDepths ldP ++ [d] ++ flatDepths ldQ := by
      rw [depths_eq_flatDepths_cutAtDepth d T, hL, flatDepths_append, flatDepths_cons]
      simp [depths, CodeTree.leafDepths, List.append_assoc]
    have hlen_T : (flatLeaves ldP).length + 0 < (depths T).length := by
      rw [hT_d, List.length_append, List.length_append, length_flatDepths]
      simp; omega
    have hget : (depths T)[(flatLeaves ldP).length + 0]? = some d := by
      rw [hT_d, Nat.add_zero, ← length_flatDepths ldP, List.append_assoc,
        List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    rw [List.getElem?_eq_getElem hlen_T] at hget
    have heq := Option.some.inj hget
    omega

/-- Convert a list of trees that are all `.branch`es into a list of child pairs. -/
private theorem exists_branch_pairs {α : Type*} {L : List (CodeTree α)}
    (h : ∀ u ∈ L, ∃ l r, u = .branch l r) :
    ∃ ps : List (CodeTree α × CodeTree α), L = ps.map fun p => .branch p.1 p.2 := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons u us ih =>
    obtain ⟨l, r, rfl⟩ := h u List.mem_cons_self
    obtain ⟨ps, rfl⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    exact ⟨(l, r) :: ps, rfl⟩

/-- Replacing a uniform-depth slice `U` of `cutAtDepth d T` by a same-length, same-leaf-order
slice `V` with strictly smaller total `weightedPathLength` contradicts `IsAlphabeticOptimal`. -/
private theorem contradiction_of_uniform_slice_wpl_lt {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {ws : List β} {T : CodeTree β} (hopt : IsAlphabeticOptimal id ws T)
    {d : ℕ} {ldP ldQ : List (CodeTree β × ℕ)} {U V : List (CodeTree β)}
    (hld : (cutAtDepth d T).leafDepths = ldP ++ U.map (·, d) ++ ldQ)
    (hV_len : V.length = U.length)
    (hV_leaves : (V.map CodeTree.leaves).flatten = (U.map CodeTree.leaves).flatten)
    (hlt_wpl : (V.map (CodeTree.weightedPathLength id)).sum <
      (U.map (CodeTree.weightedPathLength id)).sum) : False := by
  have hT_leaves : T.leaves =
      flatLeaves ldP ++ (U.map CodeTree.leaves).flatten ++ flatLeaves ldQ := by
    rw [← join_cutAtDepth d T, CodeTree.leaves_join, ← CodeTree.map_fst_leafDepths, hld]
    simp [flatLeaves, List.map_append, List.flatten_append, List.map_map, Function.comp_def]
  have hwt_eq : (V.map (CodeTree.weight id)).sum = (U.map (CodeTree.weight id)).sum := by
    have hsum : ∀ (W : List (CodeTree β)),
        (W.map (CodeTree.weight id)).sum = (W.map CodeTree.leaves).flatten.sum := by
      intro W; induction W with
      | nil => simp
      | cons t ts ih => simp [ih, CodeTree.weight_eq_sum_leaves]
    rw [hsum V, hsum U, hV_leaves]
  obtain ⟨T', hT'_leaves, _, hT'_cost, hT_cost⟩ :=
    replaceUniformSlice (cutAtDepth d T) ldP ldQ U V d hld hV_len
  rw [join_cutAtDepth] at hT_cost
  have hT'_ws : T'.leaves = ws := by
    rw [hT'_leaves, hV_leaves]
    simpa only [flatLeaves] using hT_leaves.symm.trans hopt.1
  have hT'_lt : T'.weightedPathLength id < T.weightedPathLength id := by
    rw [hT'_cost, hT_cost, hwt_eq]
    exact add_lt_add_left (add_lt_add_right (add_lt_add_right hlt_wpl _) _) _
  exact not_le_of_gt hT'_lt (hopt.2 T' hT'_ws)

/-- **Shared rightward-shift contradiction lemma** (drives both Part B2 and Claim A1): in an optimal
alphabetic tree `T` on `ws`, a uniform-depth slice `v :: branches ++ [branch L R]` cannot have
`v.weight < R.weight`, nor `L = branch P_L P_R` with `v.weight < L.weight`. -/
private theorem shiftRight_contradiction {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {ws : List β} {T : CodeTree β} (hopt : IsAlphabeticOptimal id ws T)
    {d : ℕ} {ldP ldQ : List (CodeTree β × ℕ)}
    {v L R : CodeTree β} {ps : List (CodeTree β × CodeTree β)}
    (hld : (cutAtDepth d T).leafDepths =
      ldP ++ ((v :: ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
        [CodeTree.branch L R]).map (·, d)) ++ ldQ)
    (himp : v.weight id < R.weight id ∨
      ∃ P_L P_R, L = .branch P_L P_R ∧ v.weight id < L.weight id) : False := by
  rcases himp with hR_gt | ⟨P_L, P_R, rfl, hL_gt⟩
  · let ps' := ps ++ [(L, R)]
    obtain ⟨hlen, hleaves, hwpl⟩ := pairShiftRight_spec v ps'
    let U := v :: ps.map (fun p => CodeTree.branch p.1 p.2) ++ [.branch L R]
    let V := (pairShiftRight v ps').1 ++ [(pairShiftRight v ps').2]
    have hlast : (pairShiftRight v ps').2 = R := by
      have hgo : ∀ (x : CodeTree β) (qs : List (CodeTree β × CodeTree β)),
          (pairShiftRight x (qs ++ [(L, R)])).2 = R := by
        intro x qs; induction qs generalizing x with
        | nil => rfl
        | cons q qs ih => exact ih q.2
      exact hgo v ps
    have hV_len : V.length = U.length := by simp [V, U, ps', hlen]
    have hV_leaves : (V.map CodeTree.leaves).flatten = (U.map CodeTree.leaves).flatten := by
      simpa [V, U, ps', List.map_append, List.flatten_append, List.map_map, Function.comp_def]
        using hleaves
    have hU_wpl : (U.map (CodeTree.weightedPathLength id)).sum =
        v.weightedPathLength id +
          (ps'.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum := by
      simp [U, ps', List.map_append, List.sum_append, List.map_map, Function.comp_def]
    have hV_wpl : (V.map (CodeTree.weightedPathLength id)).sum =
        ((pairShiftRight v ps').1.map (CodeTree.weightedPathLength id)).sum +
          (pairShiftRight v ps').2.weightedPathLength id := by
      simp [V, List.map_append, List.sum_append]
    have hlt_wpl : (V.map (CodeTree.weightedPathLength id)).sum <
        (U.map (CodeTree.weightedPathLength id)).sum := by
      have h1 : (V.map (CodeTree.weightedPathLength id)).sum + R.weight id =
          (U.map (CodeTree.weightedPathLength id)).sum + v.weight id := by
        rw [hV_wpl, hU_wpl, ← hlast, hwpl]
        ac_rfl
      have h2 : (V.map (CodeTree.weightedPathLength id)).sum + v.weight id <
          (V.map (CodeTree.weightedPathLength id)).sum + R.weight id :=
        add_lt_add_right hR_gt _
      rw [h1] at h2
      exact lt_of_add_lt_add_right h2
    exact contradiction_of_uniform_slice_wpl_lt hopt hld hV_len hV_leaves hlt_wpl
  · obtain ⟨hlen, hleaves, hwpl⟩ := pairShiftRight_spec v ps
    let res := pairShiftRight v ps
    let U := v :: ps.map (fun p => CodeTree.branch p.1 p.2) ++ [.branch (.branch P_L P_R) R]
    let V := res.1 ++ [.branch res.2 P_L, .branch P_R R]
    have hV_len : V.length = U.length := by simp [V, U, res, hlen]
    have hV_leaves : (V.map CodeTree.leaves).flatten = (U.map CodeTree.leaves).flatten := by
      simp only [V, U, res, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
        List.map_nil, List.flatten_nil, List.append_nil, CodeTree.leaves_branch, List.map_map,
        Function.comp_def]
      calc (List.map CodeTree.leaves (pairShiftRight v ps).1).flatten ++
              (((pairShiftRight v ps).2.leaves ++ P_L.leaves) ++ (P_R.leaves ++ R.leaves))
          = ((List.map CodeTree.leaves (pairShiftRight v ps).1).flatten ++
              (pairShiftRight v ps).2.leaves) ++ (P_L.leaves ++ P_R.leaves ++ R.leaves) := by
            simp [List.append_assoc]
        _ = (v.leaves ++ (List.map (fun p => (CodeTree.branch p.1 p.2).leaves) ps).flatten) ++
              (P_L.leaves ++ P_R.leaves ++ R.leaves) := by rw [hleaves]
        _ = v.leaves ++ (List.map (fun x => x.1.leaves ++ x.2.leaves) ps).flatten ++
              (P_L.leaves ++ P_R.leaves ++ R.leaves) := by simp [List.append_assoc]
    have h1 : (V.map (CodeTree.weightedPathLength id)).sum + (P_L.weight id + P_R.weight id) =
        (U.map (CodeTree.weightedPathLength id)).sum + v.weight id := by
      simp only [V, U, res, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, add_zero, CodeTree.weightedPathLength_branch,
        CodeTree.weight_branch, List.map_map, Function.comp_def]
      have h := congrArg (· + (P_L.weightedPathLength id + P_R.weightedPathLength id +
        R.weightedPathLength id + (P_L.weight id + P_R.weight id) +
        (P_L.weight id + P_R.weight id + R.weight id))) hwpl
      calc ((pairShiftRight v ps).1.map (CodeTree.weightedPathLength id)).sum +
              ((pairShiftRight v ps).2.weightedPathLength id + P_L.weightedPathLength id +
                ((pairShiftRight v ps).2.weight id + P_L.weight id) +
                (P_R.weightedPathLength id + R.weightedPathLength id +
                  (P_R.weight id + R.weight id))) + (P_L.weight id + P_R.weight id)
          = ((pairShiftRight v ps).1.map (CodeTree.weightedPathLength id)).sum +
              (pairShiftRight v ps).2.weightedPathLength id + (pairShiftRight v ps).2.weight id +
              (P_L.weightedPathLength id + P_R.weightedPathLength id + R.weightedPathLength id +
                (P_L.weight id + P_R.weight id) +
                (P_L.weight id + P_R.weight id + R.weight id)) := by
            ac_rfl
        _ = v.weightedPathLength id + v.weight id +
              (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum +
              (P_L.weightedPathLength id + P_R.weightedPathLength id + R.weightedPathLength id +
                (P_L.weight id + P_R.weight id) +
                (P_L.weight id + P_R.weight id + R.weight id)) := h
        _ = v.weightedPathLength id +
              (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum +
              (P_L.weightedPathLength id + P_R.weightedPathLength id +
                (P_L.weight id + P_R.weight id) + R.weightedPathLength id +
                (P_L.weight id + P_R.weight id + R.weight id)) + v.weight id := by
            ac_rfl
        _ = _ := rfl
    have h2 : (V.map (CodeTree.weightedPathLength id)).sum + v.weight id <
        (V.map (CodeTree.weightedPathLength id)).sum + (P_L.weight id + P_R.weight id) :=
      add_lt_add_right (by simpa [CodeTree.weight_branch] using hL_gt) _
    rw [h1] at h2
    exact contradiction_of_uniform_slice_wpl_lt hopt hld hV_len hV_leaves
      (lt_of_add_lt_add_right h2)

/-- **Shared leftward-shift contradiction lemma** (drives Part B1): dual of
`shiftRight_contradiction` using `pairShiftLeft`. -/
private theorem shiftLeft_contradiction {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {ws : List β} {T : CodeTree β} (hopt : IsAlphabeticOptimal id ws T)
    {d : ℕ} {ldP ldQ : List (CodeTree β × ℕ)}
    {L R v : CodeTree β} {ps : List (CodeTree β × CodeTree β)}
    (hld : (cutAtDepth d T).leafDepths =
      ldP ++ ((CodeTree.branch L R ::
        ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
        [v]).map (·, d)) ++ ldQ)
    (himp : v.weight id < L.weight id ∨
      ∃ L' R', R = .branch L' R' ∧ v.weight id < R.weight id) : False := by
  rcases himp with hL_gt | ⟨L', R', rfl, hR_gt⟩
  · let ps' := (L, R) :: ps
    obtain ⟨hlen, hleaves, hwpl⟩ := pairShiftLeft_spec ps' v
    let U := .branch L R :: ps.map (fun p => CodeTree.branch p.1 p.2) ++ [v]
    let V := (pairShiftLeft ps' v).1 :: (pairShiftLeft ps' v).2
    have hV_len : V.length = U.length := by simp [V, U, ps', hlen]
    have hV_leaves : (V.map CodeTree.leaves).flatten = (U.map CodeTree.leaves).flatten := by
      simpa [V, U, ps', List.map_append, List.flatten_append, List.map_map, Function.comp_def]
        using hleaves
    have h1 : (V.map (CodeTree.weightedPathLength id)).sum + L.weight id =
        (U.map (CodeTree.weightedPathLength id)).sum + v.weight id := by
      have hfirst : (pairShiftLeft ps' v).1 = L := rfl
      simp only [V, U, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        List.map_nil, List.sum_nil, add_zero, List.map_map, Function.comp_def]
      rw [← hfirst]
      have hwpl' : (pairShiftLeft ps' v).1.weightedPathLength id +
            ((pairShiftLeft ps' v).2.map (CodeTree.weightedPathLength id)).sum +
            (pairShiftLeft ps' v).1.weight id =
          (CodeTree.branch L R).weightedPathLength id +
            (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum +
            v.weightedPathLength id + v.weight id := by
        simpa [ps', add_assoc, add_comm, add_left_comm] using hwpl
      exact hwpl'
    have h2 : (V.map (CodeTree.weightedPathLength id)).sum + v.weight id <
        (V.map (CodeTree.weightedPathLength id)).sum + L.weight id :=
      add_lt_add_right hL_gt _
    rw [h1] at h2
    exact contradiction_of_uniform_slice_wpl_lt hopt hld hV_len hV_leaves
      (lt_of_add_lt_add_right h2)
  · obtain ⟨hlen, hleaves, hwpl⟩ := pairShiftLeft_spec ps v
    let res := pairShiftLeft ps v
    let U := .branch L (.branch L' R') :: ps.map (fun p => CodeTree.branch p.1 p.2) ++ [v]
    let V := .branch L L' :: .branch R' res.1 :: res.2
    have hV_len : V.length = U.length := by simp [V, U, res, hlen]
    have hV_leaves : (V.map CodeTree.leaves).flatten = (U.map CodeTree.leaves).flatten := by
      simp only [V, U, res, List.map_cons, List.flatten_cons, List.map_append, List.flatten_append,
        List.map_nil, List.flatten_nil, List.append_nil, CodeTree.leaves_branch, List.map_map,
        Function.comp_def]
      calc (L.leaves ++ L'.leaves) ++ ((R'.leaves ++ (pairShiftLeft ps v).1.leaves) ++
              (List.map CodeTree.leaves (pairShiftLeft ps v).2).flatten)
          = (L.leaves ++ (L'.leaves ++ R'.leaves)) ++
              ((pairShiftLeft ps v).1.leaves ++
                (List.map CodeTree.leaves (pairShiftLeft ps v).2).flatten) := by
            simp [List.append_assoc]
        _ = (L.leaves ++ (L'.leaves ++ R'.leaves)) ++
              ((List.map (fun p => (CodeTree.branch p.1 p.2).leaves) ps).flatten ++ v.leaves) := by
            rw [hleaves]
        _ = (L.leaves ++ (L'.leaves ++ R'.leaves)) ++
              (List.map (fun x => x.1.leaves ++ x.2.leaves) ps).flatten ++ v.leaves := by
            simp [List.append_assoc]
    have h1 : (V.map (CodeTree.weightedPathLength id)).sum + (L'.weight id + R'.weight id) =
        (U.map (CodeTree.weightedPathLength id)).sum + v.weight id := by
      simp only [V, U, res, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        List.map_nil, List.sum_nil, add_zero, CodeTree.weightedPathLength_branch,
        CodeTree.weight_branch, List.map_map, Function.comp_def]
      have h := congrArg (· + (L.weightedPathLength id + L'.weightedPathLength id +
        R'.weightedPathLength id + (L'.weight id + R'.weight id) +
        (L.weight id + (L'.weight id + R'.weight id)))) hwpl
      calc L.weightedPathLength id + L'.weightedPathLength id + (L.weight id + L'.weight id) +
              (R'.weightedPathLength id + (pairShiftLeft ps v).1.weightedPathLength id +
                (R'.weight id + (pairShiftLeft ps v).1.weight id) +
                ((pairShiftLeft ps v).2.map (CodeTree.weightedPathLength id)).sum) +
              (L'.weight id + R'.weight id)
          = (pairShiftLeft ps v).1.weightedPathLength id + (pairShiftLeft ps v).1.weight id +
              ((pairShiftLeft ps v).2.map (CodeTree.weightedPathLength id)).sum +
              (L.weightedPathLength id + L'.weightedPathLength id + R'.weightedPathLength id +
                (L'.weight id + R'.weight id) + (L.weight id + (L'.weight id + R'.weight id))) := by
            ac_rfl
        _ = (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum +
              v.weightedPathLength id + v.weight id +
              (L.weightedPathLength id + L'.weightedPathLength id + R'.weightedPathLength id +
                (L'.weight id + R'.weight id) + (L.weight id + (L'.weight id + R'.weight id))) := h
        _ = L.weightedPathLength id +
              (L'.weightedPathLength id + R'.weightedPathLength id +
                (L'.weight id + R'.weight id)) +
              (L.weight id + (L'.weight id + R'.weight id)) +
              (ps.map fun p => (CodeTree.branch p.1 p.2).weightedPathLength id).sum +
              v.weightedPathLength id + v.weight id := by
            ac_rfl
        _ = _ := rfl
    have h2 : (V.map (CodeTree.weightedPathLength id)).sum + v.weight id <
        (V.map (CodeTree.weightedPathLength id)).sum + (L'.weight id + R'.weight id) :=
      add_lt_add_right (by simpa [CodeTree.weight_branch] using hR_gt) _
    rw [h1] at h2
    exact contradiction_of_uniform_slice_wpl_lt hopt hld hV_len hV_leaves
      (lt_of_add_lt_add_right h2)

/-! ## Step A0: Equalizing depths of an adjacent locally minimal pair -/

private theorem depths_branch {α : Type*} (l r : CodeTree α) :
    depths (.branch l r) = (depths l).map (· + 1) ++ (depths r).map (· + 1) := by
  have hshift (u : CodeTree α) :
      ((u.leafDepths.map fun p => (p.1, p.2 + 1)).map Prod.snd) = (depths u).map (· + 1) := by
    simp [depths, List.map_map, Function.comp_def]
  rw [depths, CodeTree.leafDepths, List.map_append, hshift, hshift]

private theorem getElem_depths_branch_left {α : Type*} (l r : CodeTree α) {i : ℕ}
    (hi : i < l.leaves.length)
    (hbr : i < (depths (.branch l r)).length := by
      rw [length_depths, CodeTree.leaves_branch, List.length_append]; omega) :
    (depths (.branch l r))[i]'hbr = (depths l)[i]'(by rw [length_depths]; exact hi) + 1 := by
  have hq : (depths (.branch l r))[i]? =
      some ((depths l)[i]'(by rw [length_depths]; exact hi) + 1) := by
    rw [depths_branch,
      List.getElem?_append_left (by rw [List.length_map, length_depths]; exact hi),
      List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; exact hi),
      List.getElem_map]
  rw [List.getElem?_eq_getElem hbr] at hq
  exact Option.some.inj hq

private theorem getElem_depths_branch_right {α : Type*} (l r : CodeTree α) {i : ℕ}
    (hge : l.leaves.length ≤ i) (hi : i - l.leaves.length < r.leaves.length)
    (hbr : i < (depths (.branch l r)).length := by
      rw [length_depths, CodeTree.leaves_branch, List.length_append]; omega) :
    (depths (.branch l r))[i]'hbr =
      (depths r)[i - l.leaves.length]'(by rw [length_depths]; exact hi) + 1 := by
  have hlen_l : ((depths l).map (· + 1)).length = l.leaves.length := by
    rw [List.length_map, length_depths]
  have hq : (depths (.branch l r))[i]? =
      some ((depths r)[i - l.leaves.length]'(by rw [length_depths]; exact hi) + 1) := by
    rw [depths_branch, List.getElem?_append_right (by omega), hlen_l,
      List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; exact hi),
      List.getElem_map]
  rw [List.getElem?_eq_getElem hbr] at hq
  exact Option.some.inj hq

private theorem getElem_leaves_branch_left {α : Type*} (l r : CodeTree α) {i : ℕ}
    (hi : i < l.leaves.length)
    (hbr : i < (CodeTree.branch l r).leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]; omega) :
    (CodeTree.branch l r).leaves[i]'hbr = l.leaves[i]'hi := by
  have hq : (CodeTree.branch l r).leaves[i]? = some (l.leaves[i]'hi) := by
    rw [CodeTree.leaves_branch, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rw [List.getElem?_eq_getElem hbr] at hq
  exact Option.some.inj hq

private theorem getElem_leaves_branch_right {α : Type*} (l r : CodeTree α) {i : ℕ}
    (hge : l.leaves.length ≤ i) (hi : i - l.leaves.length < r.leaves.length)
    (hbr : i < (CodeTree.branch l r).leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]; omega) :
    (CodeTree.branch l r).leaves[i]'hbr = r.leaves[i - l.leaves.length]'hi := by
  have hq : (CodeTree.branch l r).leaves[i]? = some (r.leaves[i - l.leaves.length]'hi) := by
    rw [CodeTree.leaves_branch, List.getElem?_append_right hge, List.getElem?_eq_getElem hi]
  rw [List.getElem?_eq_getElem hbr] at hq
  exact Option.some.inj hq

private def mirror {α : Type*} : CodeTree α → CodeTree α
  | .leaf a => .leaf a
  | .branch l r => .branch (mirror r) (mirror l)

private theorem leaves_mirror {α : Type*} (t : CodeTree α) :
    (mirror t).leaves = t.leaves.reverse := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr => simp [mirror, ihl, ihr]

private theorem depths_mirror {α : Type*} (t : CodeTree α) :
    depths (mirror t) = (depths t).reverse := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr =>
    rw [mirror, depths_branch, depths_branch, ihl, ihr]
    simp [List.map_reverse]

private theorem weight_mirror {α β : Type*} [AddCommMonoid β] (w : α → β) (t : CodeTree α) :
    (mirror t).weight w = t.weight w := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr => simp [mirror, ihl, ihr, add_comm]

private theorem weightedPathLength_mirror {α β : Type*} [AddCommMonoid β]
    (w : α → β) (t : CodeTree α) :
    (mirror t).weightedPathLength w = t.weightedPathLength w := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr =>
    simp only [mirror, CodeTree.weightedPathLength_branch, ihl, ihr, weight_mirror]
    ac_rfl

private theorem pos_of_mem_depths_of_two_le {α : Type*} {t : CodeTree α}
    (h2 : 2 ≤ t.leaves.length) {d : ℕ} (hd : d ∈ depths t) : 1 ≤ d := by
  cases t with
  | leaf _ => simp at h2
  | branch l r =>
    simp only [depths_branch, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega

/-- Graft a new leaf `y` as the right sibling of the rightmost leaf of `t`. -/
private def graftRightmost {α : Type*} (y : α) : CodeTree α → CodeTree α
  | .leaf a => .branch (.leaf a) (.leaf y)
  | .branch l r => .branch l (graftRightmost y r)

private theorem graftRightmost_spec {β : Type*} [AddCommMonoid β] (t : CodeTree β) (y : β) :
    let d := (depths t)[t.leaves.length - 1]'(by
      rw [length_depths]; have := t.one_le_length_leaves; omega)
    let x := t.leaves[t.leaves.length - 1]'(by have := t.one_le_length_leaves; omega)
    (graftRightmost y t).leaves = t.leaves ++ [y] ∧
      depths (graftRightmost y t) = (depths t).dropLast ++ [d + 1, d + 1] ∧
      (graftRightmost y t).weight id = t.weight id + y ∧
      (graftRightmost y t).weightedPathLength id =
        t.weightedPathLength id + (d + 1) • y + x := by
  induction t with
  | leaf a =>
    simp [graftRightmost, depths, CodeTree.leafDepths, add_comm]
  | branch l r _ ihr =>
    obtain ⟨hr_l, hr_d, hr_wt, hr_wpl⟩ := ihr
    have h1r := r.one_le_length_leaves
    have hd_eq : (depths (.branch l r))[(CodeTree.branch l r).leaves.length - 1]'(by
          rw [length_depths]; have := (CodeTree.branch l r).one_le_length_leaves; omega) =
        (depths r)[r.leaves.length - 1]'(by rw [length_depths]; omega) + 1 := by
      have hlen_l : ((depths l).map (· + 1)).length = l.leaves.length := by
        rw [List.length_map, length_depths]
      have hq : (depths (.branch l r))[(CodeTree.branch l r).leaves.length - 1]? =
          some ((depths r)[r.leaves.length - 1]'(by rw [length_depths]; omega) + 1) := by
        rw [depths_branch, CodeTree.leaves_branch, List.length_append,
          List.getElem?_append_right (by rw [hlen_l]; omega), hlen_l,
          List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; omega),
          List.getElem_map]
        congr 3; omega
      rw [List.getElem?_eq_getElem (by rw [length_depths]; simp; omega)] at hq
      exact Option.some.inj hq
    have hx_eq : (CodeTree.branch l r).leaves[(CodeTree.branch l r).leaves.length - 1]'(by
          have := (CodeTree.branch l r).one_le_length_leaves; omega) =
        r.leaves[r.leaves.length - 1]'(by omega) := by
      have hq : (CodeTree.branch l r).leaves[(CodeTree.branch l r).leaves.length - 1]? =
          some (r.leaves[r.leaves.length - 1]'(by omega)) := by
        rw [CodeTree.leaves_branch, List.length_append,
          List.getElem?_append_right (by omega),
          List.getElem?_eq_getElem (by omega)]
        congr 2; omega
      rw [List.getElem?_eq_getElem (by simp; omega)] at hq
      exact Option.some.inj hq
    refine ⟨by simp [graftRightmost, hr_l], ?_, by simp [graftRightmost, hr_wt, add_assoc], ?_⟩
    · rw [hd_eq, graftRightmost, depths_branch, depths_branch, hr_d, List.map_append,
        List.map_cons, List.map_cons, List.map_nil]
      have hne_r : (depths r).map (· + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_map, length_depths]; omega)
      rw [List.dropLast_append_of_ne_nil hne_r, List.map_dropLast, List.append_assoc]
    · rw [graftRightmost, CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_branch,
        hr_wpl, hr_wt, hd_eq, hx_eq]
      simp only [add_nsmul, one_nsmul]
      ac_rfl

/-- Delete the leftmost leaf of a non-leaf tree `t = branch l r`, replacing `branch (leaf y) S`
with `S`. -/
private def deleteLeftmost {α : Type*} : CodeTree α → CodeTree α
  | .leaf a => .leaf a
  | .branch (.leaf _) r => r
  | .branch (.branch l₁ l₂) r => .branch (deleteLeftmost (.branch l₁ l₂)) r

private theorem deleteLeftmost_spec {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] (t : CodeTree β) (h2 : 2 ≤ t.leaves.length)
    (hnn : ∀ a ∈ t.leaves, 0 ≤ a) :
    let d := (depths t)[0]'(by rw [length_depths]; omega)
    let y := t.leaves[0]'(by omega)
    let c := t.leaves[1]'(by omega)
    ∃ S_wt : β,
      c ≤ S_wt ∧
      (deleteLeftmost t).leaves = t.leaves.tail ∧
      (deleteLeftmost t).weight id + y = t.weight id ∧
      t.weightedPathLength id = (deleteLeftmost t).weightedPathLength id + d • y + S_wt := by
  induction t with
  | leaf _ => simp at h2
  | branch l r ihl _ =>
    cases l with
    | leaf y =>
      have hr_nn : ∀ a ∈ r.leaves, 0 ≤ a := fun a ha =>
        hnn a (CodeTree.leaves_branch _ _ ▸ List.mem_append_right _ ha)
      have h1r := r.one_le_length_leaves
      have hc_mem : r.leaves[0]'(by omega) ∈ r.leaves := List.getElem_mem _
      have hc_le : r.leaves[0]'(by omega) ≤ r.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, List.map_id]
        exact le_sum_of_mem_nonneg hr_nn hc_mem
      have hd0 :
          (depths (.branch (.leaf y) r))[0]'(by rw [length_depths]; simp) = 1 := rfl
      have hy0 : (CodeTree.branch (.leaf y) r).leaves[0]'(by simp) = y := rfl
      refine ⟨r.weight id, ?_, by simp [deleteLeftmost], ?_, ?_⟩
      · simpa [CodeTree.leaves_branch, CodeTree.leaves_leaf] using hc_le
      · simp [deleteLeftmost, add_comm]
      · rw [deleteLeftmost, CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
          CodeTree.weight_leaf, zero_add, hd0, one_nsmul, id_eq]
        change r.weightedPathLength id + (y + r.weight id) =
          r.weightedPathLength id + y + r.weight id
        ac_rfl
    | branch l₁ l₂ =>
      set L : CodeTree β := .branch l₁ l₂
      have h2l : 2 ≤ L.leaves.length := CodeTree.two_le_length_leaves_of_branch l₁ l₂
      have hl_nn : ∀ a ∈ L.leaves, 0 ≤ a := fun a ha =>
        hnn a (CodeTree.leaves_branch _ _ ▸ List.mem_append_left _ ha)
      obtain ⟨S_wt, hc_le, hl_leaves, hl_wt, hl_wpl⟩ := ihl h2l hl_nn
      have hlen_br : (CodeTree.branch L r).leaves.length = L.leaves.length + r.leaves.length := by
        rw [CodeTree.leaves_branch, List.length_append]
      have hd0 :
          (depths (.branch L r))[0]'(by rw [length_depths, hlen_br]; omega) =
          (depths L)[0]'(by rw [length_depths]; omega) + 1 := by
        have hq : (depths (.branch L r))[0]? =
            some ((depths L)[0]'(by rw [length_depths]; omega) + 1) := by
          rw [depths_branch,
            List.getElem?_append_left (by rw [List.length_map, length_depths]; omega),
            List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; omega),
            List.getElem_map]
        rw [List.getElem?_eq_getElem (by rw [length_depths, hlen_br]; omega)] at hq
        exact Option.some.inj hq
      have hy0 : (CodeTree.branch L r).leaves[0]'(by rw [hlen_br]; omega) =
          L.leaves[0]'(by omega) := by
        have hq : (CodeTree.branch L r).leaves[0]? = some (L.leaves[0]'(by omega)) := by
          rw [CodeTree.leaves_branch, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega)]
        rw [List.getElem?_eq_getElem (by rw [hlen_br]; omega)] at hq
        exact Option.some.inj hq
      have hc1 : (CodeTree.branch L r).leaves[1]'(by rw [hlen_br]; omega) =
          L.leaves[1]'(by omega) := by
        have hq : (CodeTree.branch L r).leaves[1]? = some (L.leaves[1]'(by omega)) := by
          rw [CodeTree.leaves_branch, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega)]
        rw [List.getElem?_eq_getElem (by rw [hlen_br]; omega)] at hq
        exact Option.some.inj hq
      refine ⟨S_wt, hc1 ▸ hc_le, ?_, ?_, ?_⟩
      · have hne_L : L.leaves ≠ [] := List.ne_nil_of_length_pos (by omega)
        change (CodeTree.branch (deleteLeftmost L) r).leaves = (CodeTree.branch L r).leaves.tail
        rw [CodeTree.leaves_branch, CodeTree.leaves_branch, hl_leaves,
          List.tail_append_of_ne_nil hne_L]
      · change (CodeTree.branch (deleteLeftmost L) r).weight id +
            (CodeTree.branch L r).leaves[0]'(by rw [hlen_br]; omega) =
            (CodeTree.branch L r).weight id
        rw [CodeTree.weight_branch, CodeTree.weight_branch, hy0]
        calc (deleteLeftmost L).weight id + r.weight id + L.leaves[0]
            = ((deleteLeftmost L).weight id + L.leaves[0]) + r.weight id := by ac_rfl
          _ = L.weight id + r.weight id := by rw [hl_wt]
      · change (CodeTree.branch L r).weightedPathLength id =
            (CodeTree.branch (deleteLeftmost L) r).weightedPathLength id +
              ((depths (.branch L r))[0]'(by rw [length_depths, hlen_br]; omega)) •
                (CodeTree.branch L r).leaves[0]'(by rw [hlen_br]; omega) + S_wt
        rw [hd0, hy0, CodeTree.weightedPathLength_branch id L r,
          CodeTree.weightedPathLength_branch id (deleteLeftmost L) r,
          hl_wpl, ← hl_wt, succ_nsmul]
        ac_rfl

/-- If adjacent leaves `k, k + 1` satisfy `depths[k] < depths[k + 1]` and
`ws[k] ≤ ws[k + 2]` (whenever `k + 2 < ws.length`), there is a tree `t'` with the same leaves,
`t'.wpl ≤ t.wpl`, and `(depths t')[k]? = (depths t')[k + 1]?`. -/
private theorem levelRight_le {β : Type*} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    (t : CodeTree β) {k : ℕ} (hk : k + 1 < t.leaves.length)
    (hnn : ∀ a ∈ t.leaves, 0 ≤ a)
    (hlt : (depths t)[k]'(by rw [length_depths]; omega) <
      (depths t)[k + 1]'(by rw [length_depths]; omega))
    (hle : ∀ h2 : k + 2 < t.leaves.length, t.leaves[k]'(by omega) ≤ t.leaves[k + 2]'h2) :
    ∃ t' : CodeTree β,
      t'.leaves = t.leaves ∧
      t'.weightedPathLength id ≤ t.weightedPathLength id ∧
      (depths t')[k]? = (depths t')[k + 1]? := by
  induction t generalizing k with
  | leaf _ => simp at hk
  | branch l r ihl ihr =>
    have hnn_l : ∀ a ∈ l.leaves, 0 ≤ a := fun a ha =>
      hnn a (CodeTree.leaves_branch l r ▸ List.mem_append_left _ ha)
    have hnn_r : ∀ a ∈ r.leaves, 0 ≤ a := fun a ha =>
      hnn a (CodeTree.leaves_branch l r ▸ List.mem_append_right _ ha)
    have hlen_l : ((depths l).map (· + 1)).length = l.leaves.length := by
      rw [List.length_map, length_depths]
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    rcases lt_trichotomy (k + 1) l.leaves.length with hlt_m | heq_m | hgt_m
    · -- Both `k` and `k + 1` lie inside `l`
      have hlt_l : (depths l)[k]'(by rw [length_depths]; omega) <
          (depths l)[k + 1]'(by rw [length_depths]; omega) := by
        rw [getElem_depths_branch_left l r (by omega),
          getElem_depths_branch_left l r (by omega)] at hlt
        omega
      have hle_l : ∀ h2 : k + 2 < l.leaves.length,
          l.leaves[k]'(by omega) ≤ l.leaves[k + 2]'h2 := by
        intro h2
        have h' := hle (by rw [hlen_br]; omega)
        rwa [getElem_leaves_branch_left l r (by omega), getElem_leaves_branch_left l r h2] at h'
      obtain ⟨l', hl'_leaves, hl'_wpl, hl'_eq⟩ := ihl hlt_m hnn_l hlt_l hle_l
      refine ⟨.branch l' r, by simp [hl'_leaves], ?_, ?_⟩
      · have hwt : l'.weight id = l.weight id := by
          rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hl'_leaves]
        simp only [CodeTree.weightedPathLength_branch, hwt]
        exact add_le_add (add_le_add hl'_wpl le_rfl) le_rfl
      · have hlen_l' : ((depths l').map (· + 1)).length = l.leaves.length := by
          rw [List.length_map, length_depths, hl'_leaves]
        rw [depths_branch, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_map, hl'_eq]
    · -- `k` is the rightmost leaf of `l`, `k + 1` is the leftmost leaf of `r`
      have h1l := l.one_le_length_leaves
      have h1r := r.one_le_length_leaves
      have hd_k : (depths (.branch l r))[k]'(by rw [length_depths, hlen_br]; omega) =
          (depths l)[l.leaves.length - 1]'(by rw [length_depths]; omega) + 1 := by
        rw [getElem_depths_branch_left l r (by omega)]; congr 2; omega
      have hd_k1 : (depths (.branch l r))[k + 1]'(by rw [length_depths, hlen_br]; omega) =
          (depths r)[0]'(by rw [length_depths]; omega) + 1 := by
        rw [getElem_depths_branch_right l r (by omega) (by omega)]; congr 2; omega
      have hlt_lr : (depths l)[l.leaves.length - 1]'(by rw [length_depths]; omega) <
          (depths r)[0]'(by rw [length_depths]; omega) := by
        rw [hd_k, hd_k1] at hlt; omega
      have h2r : 2 ≤ r.leaves.length := by
        cases r with
        | leaf _ => simp [depths, CodeTree.leafDepths] at hlt_lr
        | branch r₁ r₂ => exact CodeTree.two_le_length_leaves_of_branch r₁ r₂
      set y := r.leaves[0]'(by omega)
      set l' := graftRightmost y l
      set r' := deleteLeftmost r
      obtain ⟨hl'_leaves, hl'_depths, hl'_wt, hl'_wpl⟩ := graftRightmost_spec l y
      obtain ⟨S_wt, hc_le, hr'_leaves, hr'_wt, hr'_wpl⟩ := deleteLeftmost_spec r h2r hnn_r
      have hx_le_c : l.leaves[l.leaves.length - 1]'(by omega) ≤ r.leaves[1]'(by omega) := by
        have h' := hle (by rw [hlen_br]; omega)
        rw [getElem_leaves_branch_left l r (by omega),
          getElem_leaves_branch_right l r (by omega) (by omega)] at h'
        convert h' using 2 <;> omega
      have hx_le_S : l.leaves[l.leaves.length - 1]'(by omega) ≤ S_wt := hx_le_c.trans hc_le
      have hy_nn : 0 ≤ y := hnn_r y (List.getElem_mem _)
      have hleaves_eq : (CodeTree.branch l' r').leaves = (CodeTree.branch l r).leaves := by
        rw [CodeTree.leaves_branch, CodeTree.leaves_branch, hl'_leaves, hr'_leaves,
          List.append_assoc]
        congr 1
        have hcons : y :: r.leaves.tail = r.leaves := by
          cases hr : r.leaves with
          | nil => simp [hr] at h2r
          | cons a as => simp [y, hr]
        simpa only [List.singleton_append] using hcons
      refine ⟨.branch l' r', hleaves_eq, ?_, ?_⟩
      · have hwt_eq : l'.weight id + r'.weight id = l.weight id + r.weight id := by
          change (graftRightmost y l).weight id + (deleteLeftmost r).weight id =
            l.weight id + r.weight id
          rw [hl'_wt, ← hr'_wt]
          change l.weight id + r.leaves[0] + (deleteLeftmost r).weight id =
            l.weight id + ((deleteLeftmost r).weight id + r.leaves[0])
          ac_rfl
        have hnsmul : ((depths l)[l.leaves.length - 1]'(by rw [length_depths]; omega) + 1) • y ≤
            ((depths r)[0]'(by rw [length_depths]; omega)) • y :=
          nsmul_le_nsmul_left hy_nn (by omega)
        rw [CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_branch, hwt_eq,
          hl'_wpl, hr'_wpl]
        have hle_inner :
            l.weightedPathLength id +
              ((depths l)[l.leaves.length - 1]'(by rw [length_depths]; omega) + 1) • y +
              l.leaves[l.leaves.length - 1]'(by omega) + r'.weightedPathLength id ≤
            l.weightedPathLength id +
              (r'.weightedPathLength id +
                ((depths r)[0]'(by rw [length_depths]; omega)) • y + S_wt) := by
          have hadd := add_le_add hnsmul hx_le_S
          have hadd2 :=
            add_le_add (le_refl (l.weightedPathLength id + r'.weightedPathLength id)) hadd
          calc l.weightedPathLength id +
                  ((depths l)[l.leaves.length - 1]'(by rw [length_depths]; omega) + 1) • y +
                  l.leaves[l.leaves.length - 1]'(by omega) + r'.weightedPathLength id
              = l.weightedPathLength id + r'.weightedPathLength id +
                  (((depths l)[l.leaves.length - 1]'(by rw [length_depths]; omega) + 1) • y +
                    l.leaves[l.leaves.length - 1]'(by omega)) := by ac_rfl
            _ ≤ l.weightedPathLength id + r'.weightedPathLength id +
                  (((depths r)[0]'(by rw [length_depths]; omega)) • y + S_wt) := hadd2
            _ = l.weightedPathLength id +
                  (r'.weightedPathLength id +
                    ((depths r)[0]'(by rw [length_depths]; omega)) • y + S_wt) := by ac_rfl
        exact add_le_add hle_inner le_rfl
      · set dl := (depths l)[l.leaves.length - 1]'(by rw [length_depths]; omega)
        have hlen_dl : (depths l).dropLast.length = k := by
          rw [List.length_dropLast, length_depths]; omega
        have hl'_d' : (depths l').map (· + 1) =
            ((depths l).dropLast.map (· + 1)) ++ [dl + 2, dl + 2] := by
          rw [hl'_depths, List.map_append]; rfl
        have h1 : (depths (.branch l' r'))[k]? = some (dl + 2) := by
          rw [depths_branch, hl'_d', List.append_assoc,
            List.getElem?_append_right (by rw [List.length_map, hlen_dl]),
            List.length_map, hlen_dl, Nat.sub_self]
          rfl
        have h2 : (depths (.branch l' r'))[k + 1]? = some (dl + 2) := by
          rw [depths_branch, hl'_d', List.append_assoc,
            List.getElem?_append_right (by rw [List.length_map, hlen_dl]; omega),
            List.length_map, hlen_dl, Nat.add_sub_cancel_left]
          rfl
        rw [h1, h2]
    · -- Both `k` and `k + 1` lie inside `r`
      let k' := k - l.leaves.length
      have hk' : k' + 1 < r.leaves.length := by omega
      have hlt_r : (depths r)[k']'(by rw [length_depths]; omega) <
          (depths r)[k' + 1]'(by rw [length_depths]; omega) := by
        rw [getElem_depths_branch_right l r (by omega) (by omega),
          getElem_depths_branch_right l r (by omega) (by omega)] at hlt
        have heq1 : k + 1 - l.leaves.length = k' + 1 := by omega
        simp only [heq1] at hlt
        change (depths r)[k']'(by rw [length_depths]; omega) + 1 <
          (depths r)[k' + 1]'(by rw [length_depths]; omega) + 1 at hlt
        omega
      have hle_r : ∀ h2 : k' + 2 < r.leaves.length,
          r.leaves[k']'(by omega) ≤ r.leaves[k' + 2]'h2 := by
        intro h2
        have h' := hle (by rw [hlen_br]; omega)
        rw [getElem_leaves_branch_right l r (by omega) (by omega),
          getElem_leaves_branch_right l r (by omega) (by omega)] at h'
        convert h' using 2; omega
      obtain ⟨r', hr'_leaves, hr'_wpl, hr'_eq⟩ := ihr hk' hnn_r hlt_r hle_r
      refine ⟨.branch l r', by simp [hr'_leaves], ?_, ?_⟩
      · have hwt : r'.weight id = r.weight id := by
          rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hr'_leaves]
        simp only [CodeTree.weightedPathLength_branch, hwt]
        exact add_le_add (add_le_add le_rfl hr'_wpl) le_rfl
      · rw [depths_branch, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega), hlen_l, List.getElem?_map, List.getElem?_map]
        have heq_idx : k + 1 - l.leaves.length = k' + 1 := by omega
        rw [heq_idx, hr'_eq]

/-- **Step A0**: given an optimal alphabetic tree `T` on `ws` and an index `k` with
`k + 1 < ws.length`, `k + 2 < ws.length → ws[k] ≤ ws[k + 2]`, and
`0 < k → ws[k + 1] ≤ ws[k - 1]`, there exists an optimal alphabetic tree `T₁` on `ws` whose leaves
at `k` and `k + 1` have equal depth `d' + 1`. -/
private theorem exists_equal_depth_optimal {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {ws : List β} {T : CodeTree β} (hopt : IsAlphabeticOptimal id ws T)
    (hnn : ∀ a ∈ ws, 0 ≤ a) {k : ℕ} (hk : k + 1 < ws.length)
    (hright : ∀ h2 : k + 2 < ws.length, ws[k]'(by omega) ≤ ws[k + 2]'h2)
    (hleft : ∀ h1 : 0 < k, ws[k + 1]'hk ≤ ws[k - 1]'(by omega)) :
    ∃ T₁ : CodeTree β, IsAlphabeticOptimal id ws T₁ ∧ ∃ d' : ℕ,
      (depths T₁)[k]? = some (d' + 1) ∧ (depths T₁)[k + 1]? = some (d' + 1) := by
  have hT_leaves : T.leaves = ws := hopt.1
  have hT_len : T.leaves.length = ws.length := by rw [hT_leaves]
  have hmk : ∀ T₁ : CodeTree β, T₁.leaves = ws →
      T₁.weightedPathLength id ≤ T.weightedPathLength id →
      (depths T₁)[k]? = (depths T₁)[k + 1]? →
      ∃ T₁' : CodeTree β, IsAlphabeticOptimal id ws T₁' ∧ ∃ d' : ℕ,
        (depths T₁')[k]? = some (d' + 1) ∧ (depths T₁')[k + 1]? = some (d' + 1) := by
    intro T₁ hL hW hE
    have hopt₁ : IsAlphabeticOptimal id ws T₁ :=
      ⟨hL, fun t' ht' => hW.trans (hopt.2 t' ht')⟩
    have hpos : 1 ≤ (depths T₁)[k]'(by rw [length_depths, hL]; omega) :=
      pos_of_mem_depths_of_two_le (by rw [hL]; omega) (List.getElem_mem _)
    have hqk : (depths T₁)[k]? =
        some (((depths T₁)[k]'(by rw [length_depths, hL]; omega) - 1) + 1) := by
      rw [List.getElem?_eq_getElem (by rw [length_depths, hL]; omega)]
      congr 1; omega
    exact ⟨T₁, hopt₁, (depths T₁)[k]'(by rw [length_depths, hL]; omega) - 1, hqk, hE.symm.trans hqk⟩
  rcases lt_trichotomy
      ((depths T)[k]'(by rw [length_depths, hT_len]; omega))
      ((depths T)[k + 1]'(by rw [length_depths, hT_len]; omega)) with hlt | heq | hgt
  · have hle_T : ∀ h2 : k + 2 < T.leaves.length, T.leaves[k]'(by omega) ≤ T.leaves[k + 2]'h2 := by
      intro h2
      have h' := hright (by omega)
      simpa only [hT_leaves] using h'
    obtain ⟨T₁, hL, hW, hE⟩ :=
      levelRight_le T (by omega) (hT_leaves ▸ hnn) hlt hle_T
    exact hmk T₁ (hL.trans hT_leaves) hW hE
  · refine hmk T hT_leaves le_rfl ?_
    rw [List.getElem?_eq_getElem (by rw [length_depths, hT_len]; omega),
      List.getElem?_eq_getElem (by rw [length_depths, hT_len]; omega), heq]
  · let M := mirror T
    have hM_leaves : M.leaves = ws.reverse := by rw [leaves_mirror, hT_leaves]
    have hM_depths : depths M = (depths T).reverse := depths_mirror T
    have hM_len : M.leaves.length = ws.length := by rw [hM_leaves, List.length_reverse]
    let m := ws.length - 2 - k
    have hm : m + 1 < M.leaves.length := by omega
    have hlt_M : (depths M)[m]'(by rw [length_depths, hM_len]; omega) <
        (depths M)[m + 1]'(by rw [length_depths, hM_len]; omega) := by
      have h1 : (depths M)[m]'(by rw [length_depths, hM_len]; omega) =
          (depths T)[k + 1]'(by rw [length_depths, hT_len]; omega) := by
        have hq : (depths M)[m]? =
            some ((depths T)[k + 1]'(by rw [length_depths, hT_len]; omega)) := by
          rw [hM_depths,
            List.getElem?_eq_getElem (by rw [List.length_reverse, length_depths, hT_len]; omega),
            List.getElem_reverse]
          congr 2; rw [length_depths, hT_len]; omega
        rw [List.getElem?_eq_getElem (by rw [length_depths, hM_len]; omega)] at hq
        exact Option.some.inj hq
      have h2 : (depths M)[m + 1]'(by rw [length_depths, hM_len]; omega) =
          (depths T)[k]'(by rw [length_depths, hT_len]; omega) := by
        have hq : (depths M)[m + 1]? =
            some ((depths T)[k]'(by rw [length_depths, hT_len]; omega)) := by
          rw [hM_depths,
            List.getElem?_eq_getElem (by rw [List.length_reverse, length_depths, hT_len]; omega),
            List.getElem_reverse]
          congr 2; rw [length_depths, hT_len]; omega
        rw [List.getElem?_eq_getElem (by rw [length_depths, hM_len]; omega)] at hq
        exact Option.some.inj hq
      rw [h1, h2]; exact hgt
    have hle_M : ∀ h2 : m + 2 < M.leaves.length, M.leaves[m]'(by omega) ≤ M.leaves[m + 2]'h2 := by
      intro h2
      have h1 : M.leaves[m]'(by omega) = ws[k + 1]'hk := by
        have hq : M.leaves[m]? = some (ws[k + 1]'hk) := by
          rw [hM_leaves, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
            List.getElem_reverse]
          congr 2; omega
        rw [List.getElem?_eq_getElem (by omega)] at hq
        exact Option.some.inj hq
      have h2' : M.leaves[m + 2]'h2 = ws[k - 1]'(by omega) := by
        have hq : M.leaves[m + 2]? = some (ws[k - 1]'(by omega)) := by
          rw [hM_leaves, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
            List.getElem_reverse]
          congr 2; omega
        rw [List.getElem?_eq_getElem h2] at hq
        exact Option.some.inj hq
      rw [h1, h2']
      exact hleft (by omega)
    have hM_nn : ∀ a ∈ M.leaves, 0 ≤ a := by
      intro a ha; rw [hM_leaves, List.mem_reverse] at ha; exact hnn a ha
    obtain ⟨M', hM'_leaves, hM'_wpl, hM'_eq⟩ := levelRight_le M hm hM_nn hlt_M hle_M
    let T₁ := mirror M'
    have hT₁_leaves : T₁.leaves = ws := by
      rw [leaves_mirror, hM'_leaves, hM_leaves, List.reverse_reverse]
    have hT₁_wpl : T₁.weightedPathLength id ≤ T.weightedPathLength id := by
      calc T₁.weightedPathLength id = M'.weightedPathLength id := weightedPathLength_mirror id M'
        _ ≤ M.weightedPathLength id := hM'_wpl
        _ = T.weightedPathLength id := weightedPathLength_mirror id T
    have hT₁_eq : (depths T₁)[k]? = (depths T₁)[k + 1]? := by
      have hM'_len : (depths M').length = ws.length := by rw [length_depths, hM'_leaves, hM_len]
      have h1 : (depths T₁)[k]? = (depths M')[m + 1]? := by
        rw [depths_mirror, List.getElem?_eq_getElem (by rw [List.length_reverse, hM'_len]; omega),
          List.getElem_reverse, List.getElem?_eq_getElem (by omega)]
        congr 2; omega
      have h2 : (depths T₁)[k + 1]? = (depths M')[m]? := by
        rw [depths_mirror, List.getElem?_eq_getElem (by rw [List.length_reverse, hM'_len]; omega),
          List.getElem_reverse, List.getElem?_eq_getElem (by omega)]
        congr 2; omega
      rw [h1, h2, hM'_eq]
    exact hmk T₁ hT₁_leaves hT₁_wpl hT₁_eq

/-! ## Helpers for Claim A1, Theorem A, and Theorem B -/

private theorem exists_map_pair_of_snd_eq {α : Type*} (L : List (CodeTree α × ℕ)) (d : ℕ)
    (h : ∀ q ∈ L, q.2 = d) :
    ∃ U : List (CodeTree α), L = U.map (·, d) := by
  refine ⟨L.map Prod.fst, ?_⟩
  induction L with
  | nil => rfl
  | cons q qs ih =>
    have hq : q.2 = d := h q List.mem_cons_self
    have hqs := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    cases q with
    | mk u n =>
      dsimp only at hq
      subst hq
      simp only [List.map_cons]
      exact congrArg (List.cons (u, n)) hqs

private theorem flatLeaves_map_pair {α : Type*} (U : List (CodeTree α)) (d : ℕ) :
    flatLeaves (U.map (·, d)) = (U.map CodeTree.leaves).flatten := by
  simp [flatLeaves, List.map_map, Function.comp_def]

private theorem leaves_eq_flatLeaves_cutAtDepth {α : Type*} (d : ℕ) (T : CodeTree α) :
    T.leaves = flatLeaves (cutAtDepth d T).leafDepths := by
  conv_lhs => rw [← join_cutAtDepth d T]
  rw [CodeTree.leaves_join, ← CodeTree.map_fst_leafDepths (cutAtDepth d T)]
  simp only [flatLeaves, List.map_map, Function.comp_def]

private theorem depths_getElem_of_cutAtDepth {α : Type*} {d : ℕ} {T : CodeTree α}
    {ldP ldQ : List (CodeTree α × ℕ)} {u : CodeTree α} {du : ℕ}
    (hL : (cutAtDepth d T).leafDepths = ldP ++ (u, du) :: ldQ)
    {j : ℕ} (hj : j < u.leaves.length) :
    (depths T)[(flatLeaves ldP).length + j]? =
      some ((depths u)[j]'(by rw [length_depths]; exact hj) + du) := by
  rw [depths_eq_flatDepths_cutAtDepth d T, hL, flatDepths_append, flatDepths_cons,
    List.getElem?_append_right (by rw [length_flatDepths]; omega), length_flatDepths,
    Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [List.length_map, length_depths]; exact hj),
    List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; exact hj),
    List.getElem_map]

private theorem leaves_getElem_of_cutAtDepth {α : Type*} {d : ℕ} {T : CodeTree α}
    {ldP ldQ : List (CodeTree α × ℕ)} {u : CodeTree α} {du : ℕ}
    (hL : (cutAtDepth d T).leafDepths = ldP ++ (u, du) :: ldQ)
    {j : ℕ} (hj : j < u.leaves.length) :
    T.leaves[(flatLeaves ldP).length + j]? = some (u.leaves[j]'hj) := by
  rw [leaves_eq_flatLeaves_cutAtDepth d T, hL, flatLeaves_append, flatLeaves_cons,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

private theorem getElem_add_next_le_sum {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {L : List β} (hnn : ∀ a ∈ L, 0 ≤ a)
    {j : ℕ} (hj : j + 1 < L.length) :
    L[j]'(by omega) + L[j + 1]'hj ≤ L.sum := by
  have hsplit : L = L.take j ++ L[j]'(by omega) :: L[j + 1]'hj :: L.drop (j + 2) := by
    conv_lhs => rw [← List.take_append_drop j L]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj]
  have hnn_take : 0 ≤ (L.take j).sum :=
    list_sum_nonneg fun a ha => hnn a (List.mem_of_mem_take ha)
  have hnn_drop : 0 ≤ (L.drop (j + 2)).sum :=
    list_sum_nonneg fun a ha => hnn a (List.mem_of_mem_drop ha)
  conv_rhs => rw [hsplit]
  simp only [List.sum_append, List.sum_cons]
  have h1 : (0 : β) + (L[j]'(by omega) + (L[j + 1]'hj + 0)) ≤
      (L.take j).sum + (L[j]'(by omega) + (L[j + 1]'hj + (L.drop (j + 2)).sum)) :=
    add_le_add hnn_take (add_le_add le_rfl (add_le_add le_rfl hnn_drop))
  simpa only [zero_add, add_zero, add_assoc] using h1

private theorem eq_leaf_of_depth_zero {α : Type*} {u : CodeTree α} {j : ℕ}
    (hj : j < u.leaves.length) (hd : (depths u)[j]'(by rw [length_depths]; exact hj) = 0) :
    u = .leaf (u.leaves[j]'hj) ∧ j = 0 := by
  cases u with
  | leaf a =>
    simp only [CodeTree.leaves_leaf, List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨rfl, rfl⟩
  | branch l r =>
    have hpos := pos_of_mem_depths_of_two_le (CodeTree.two_le_length_leaves_of_branch l r)
      (List.getElem_mem (by rw [length_depths]; exact hj))
    omega

/-- Combined `sliceRange` and `cutAtDepth_slice_depth_eq`: slice `(cutAtDepth d T).leafDepths`
across `[lo, hi]` when every leaf in `[lo, hi]` has depth `≥ d` in `T`. -/
private theorem cutAtDepth_sliceRange_uniform {α : Type*} (d : ℕ) (T : CodeTree α)
    {lo hi : ℕ} (hlohi : lo ≤ hi) (hhi : hi < T.leaves.length)
    (hge : ∀ q (hq : q < (depths T).length), lo ≤ q → q ≤ hi → d ≤ (depths T)[q]'hq) :
    ∃ ldP mid ldQ,
      (cutAtDepth d T).leafDepths = ldP ++ mid ++ ldQ ∧
      mid ≠ [] ∧
      (∀ q ∈ mid, q.2 = d) ∧
      (∃ u₁ rest, mid = u₁ :: rest ∧
        (flatLeaves ldP).length ≤ lo ∧ lo < (flatLeaves ldP).length + u₁.1.leaves.length) ∧
      (∃ init u₂, mid = init ++ [u₂] ∧
        (flatLeaves (ldP ++ init)).length ≤ hi ∧
        hi < (flatLeaves (ldP ++ mid)).length) := by
  have hhi_fl : hi < (flatLeaves (cutAtDepth d T).leafDepths).length := by
    rwa [← leaves_eq_flatLeaves_cutAtDepth]
  obtain ⟨ldP, mid, ldQ, hld, hmid_ne, ⟨u₁, rest, hmid_eq₁, hlo₁, hlo₂⟩,
      ⟨init, u₂, hmid_eq₂, hhi₁, hhi₂⟩⟩ :=
    sliceRange (cutAtDepth d T).leafDepths hlohi hhi_fl
  have hall_d : ∀ q ∈ mid, q.2 = d := by
    refine cutAtDepth_slice_depth_eq d T hld ?_ ?_ hge
    · intro a b hab
      rw [hmid_eq₁, List.cons.injEq] at hab
      rw [← hab.1]; exact hlo₂
    · intro a b hab
      have hlen : a.length = init.length := by
        have := congrArg List.length (hab.symm.trans hmid_eq₂)
        simp only [List.length_append, List.length_singleton] at this; omega
      have ha : a = init := (List.append_inj (hab.symm.trans hmid_eq₂) hlen).1
      rw [ha]; exact hhi₁
  exact ⟨ldP, mid, ldQ, hld, hmid_ne, hall_d,
    ⟨u₁, rest, hmid_eq₁, hlo₁, hlo₂⟩, ⟨init, u₂, hmid_eq₂, hhi₁, hhi₂⟩⟩

/-- If block `(u, d)` in `cutAtDepth d T` covers leaf index `idx`, where `T` has depth `d` and
leaf value `val`, then `u = .leaf val` and the prefix before `(u, d)` has exactly `idx` leaves. -/
private theorem cutAtDepth_leaf_of_depth_eq {α : Type*} {d : ℕ} {T : CodeTree α}
    {pre post : List (CodeTree α × ℕ)} {u : CodeTree α} {idx : ℕ} {val : α}
    (hsplit : (cutAtDepth d T).leafDepths = pre ++ (u, d) :: post)
    (hlo : (flatLeaves pre).length ≤ idx)
    (hhi : idx < (flatLeaves pre).length + u.leaves.length)
    (hd : (depths T)[idx]? = some d)
    (hval : T.leaves[idx]? = some val) :
    u = .leaf val ∧ (flatLeaves pre).length = idx := by
  have hj : idx - (flatLeaves pre).length < u.leaves.length := by omega
  have hidx : (flatLeaves pre).length + (idx - (flatLeaves pre).length) = idx := by omega
  have hd_u := depths_getElem_of_cutAtDepth hsplit hj
  rw [hidx, hd] at hd_u
  have hd_rel :
      (depths u)[idx - (flatLeaves pre).length]'(by rw [length_depths]; exact hj) = 0 := by
    have := Option.some.inj hd_u; omega
  obtain ⟨hleaf, hsub0⟩ := eq_leaf_of_depth_zero hj hd_rel
  have hl_u := leaves_getElem_of_cutAtDepth hsplit hj
  rw [hidx, hval] at hl_u
  exact ⟨(Option.some.inj hl_u) ▸ hleaf, by omega⟩

/-- If the rightmost block `.branch L R` of a uniform-depth rightward-shift slice covers leaf `idx`
at relative depth `≥ 2`, and every multi-leaf subtree inside `.branch L R` covering `idx` has
weight `> v`, then `shiftRight_contradiction` yields `False`. -/
private theorem shiftRight_contradiction_of_deep_branch {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {ws : List β} {T : CodeTree β} (hopt : IsAlphabeticOptimal id ws T)
    {d : ℕ} {ldP ldQ pre₂ post₂ : List (CodeTree β × ℕ)}
    {v : β} {L R : CodeTree β} {ps : List (CodeTree β × CodeTree β)}
    (hld_fmt : (cutAtDepth d T).leafDepths =
      ldP ++ ((CodeTree.leaf v ::
        ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
        [CodeTree.branch L R]).map (·, d)) ++ ldQ)
    (hsplit_u₂ : (cutAtDepth d T).leafDepths = pre₂ ++ (CodeTree.branch L R, d) :: post₂)
    {idx : ℕ} (hs₂_le : (flatLeaves pre₂).length ≤ idx)
    (hidx_rel : idx - (flatLeaves pre₂).length < (CodeTree.branch L R).leaves.length)
    (hd_ge : 2 ≤ (depths (.branch L R))[idx - (flatLeaves pre₂).length]'(by
      rw [length_depths]; exact hidx_rel))
    (hsub_gt : ∀ (S : CodeTree β) (pos : ℕ),
      (∀ j (hj : j < S.leaves.length), ws[pos + j]? = some (S.leaves[j]'hj)) →
      (flatLeaves pre₂).length ≤ pos → pos ≤ idx → idx < pos + S.leaves.length →
      2 ≤ S.leaves.length → v < S.weight id) : False := by
  set s₂ := (flatLeaves pre₂).length
  have hT_leaves : T.leaves = ws := hopt.1
  have hL_get : ∀ j (hj : j < L.leaves.length), ws[s₂ + j]? = some (L.leaves[j]'hj) := by
    intro j hj
    have hj' : j < (CodeTree.branch L R).leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]; omega
    have hq := leaves_getElem_of_cutAtDepth hsplit_u₂ hj'
    rw [hT_leaves] at hq
    simpa [CodeTree.leaves_branch, List.getElem_append_left hj] using hq
  have hR_get : ∀ j (hj : j < R.leaves.length),
      ws[(s₂ + L.leaves.length) + j]? = some (R.leaves[j]'hj) := by
    intro j hj
    have hj' : L.leaves.length + j < (CodeTree.branch L R).leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]; omega
    have hq := leaves_getElem_of_cutAtDepth hsplit_u₂ hj'
    rw [hT_leaves] at hq
    simpa [add_assoc, CodeTree.leaves_branch, List.getElem_append_right (by omega)] using hq
  refine shiftRight_contradiction hopt hld_fmt ?_
  by_cases hinL : idx - s₂ < L.leaves.length
  · right
    have hdL : 1 ≤ (depths L)[idx - s₂]'(by rw [length_depths]; exact hinL) := by
      rw [getElem_depths_branch_left L R hinL] at hd_ge; omega
    cases hL : L with
    | leaf _ =>
      simp only [hL, depths, CodeTree.leafDepths, List.map_singleton, List.getElem_singleton] at hdL
      omega
    | branch P_L P_R =>
      refine ⟨P_L, P_R, rfl, ?_⟩
      simpa [CodeTree.weight_leaf, ← hL] using
        hsub_gt L s₂ hL_get le_rfl (by omega) (by omega)
          (hL ▸ CodeTree.two_le_length_leaves_of_branch P_L P_R)
  · left
    have hidx_sub_R : idx - s₂ - L.leaves.length < R.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append] at hidx_rel; omega
    have hdR :
        1 ≤ (depths R)[idx - s₂ - L.leaves.length]'(by rw [length_depths]; exact hidx_sub_R) := by
      rw [getElem_depths_branch_right L R (by omega) hidx_sub_R] at hd_ge; omega
    have h2R : 2 ≤ R.leaves.length := by
      cases hR : R with
      | leaf _ =>
        simp only [hR, depths, CodeTree.leafDepths, List.map_singleton,
          List.getElem_singleton] at hdR
        omega
      | branch R₁ R₂ => exact CodeTree.two_le_length_leaves_of_branch R₁ R₂
    simpa [CodeTree.weight_leaf] using
      hsub_gt R (s₂ + L.leaves.length) hR_get (by omega) (by omega) (by omega) h2R

private theorem eq_branch_leaf_leaf_of_adj_depth_one {α : Type*} {u : CodeTree α} {j : ℕ}
    (hj : j + 1 < u.leaves.length)
    (hd0 : (depths u)[j]'(by rw [length_depths]; omega) = 1)
    (hd1 : (depths u)[j + 1]'(by rw [length_depths]; exact hj) = 1) :
    j = 0 ∧ u = .branch (.leaf (u.leaves[j]'(by omega))) (.leaf (u.leaves[j + 1]'hj)) := by
  cases u with
  | leaf _ => simp at hj
  | branch l r =>
    have h1l := l.one_le_length_leaves
    have h1r := r.one_le_length_leaves
    have hlen_l : ((depths l).map (· + 1)).length = l.leaves.length := by
      rw [List.length_map, length_depths]
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    rcases lt_trichotomy (j + 1) l.leaves.length with hlt | heq | hgt
    · have hpos := pos_of_mem_depths_of_two_le (by omega)
        (List.getElem_mem (l := depths l) (n := j) (by rw [length_depths]; omega))
      have hq : (depths (.branch l r))[j]? =
          some ((depths l)[j]'(by rw [length_depths]; omega) + 1) := by
        rw [depths_branch, List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), List.getElem_map]
      rw [List.getElem?_eq_getElem (by rw [length_depths, hlen_br]; omega), hd0] at hq
      have := Option.some.inj hq; omega
    · have hdl : (depths l)[j]'(by rw [length_depths]; omega) = 0 := by
        have hq : (depths (.branch l r))[j]? =
            some ((depths l)[j]'(by rw [length_depths]; omega) + 1) := by
          rw [depths_branch, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega), List.getElem_map]
        rw [List.getElem?_eq_getElem (by rw [length_depths, hlen_br]; omega), hd0] at hq
        have := Option.some.inj hq; omega
      have hdr : (depths r)[0]'(by rw [length_depths]; omega) = 0 := by
        have hq : (depths (.branch l r))[j + 1]? =
            some ((depths r)[0]'(by rw [length_depths]; omega) + 1) := by
          rw [depths_branch, List.getElem?_append_right (by omega), hlen_l,
            List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; omega),
            List.getElem_map]
          congr 3; omega
        rw [List.getElem?_eq_getElem (by rw [length_depths, hlen_br]; omega), hd1] at hq
        have := Option.some.inj hq; omega
      obtain ⟨hl, hj0⟩ := eq_leaf_of_depth_zero (by omega) hdl
      obtain ⟨hr, _⟩ := eq_leaf_of_depth_zero (by omega) hdr
      subst hj0
      cases l with
      | branch _ _ => simp at hl
      | leaf a =>
        cases r with
        | branch _ _ => simp at hr
        | leaf b => exact ⟨rfl, rfl⟩
    · have hpos := pos_of_mem_depths_of_two_le (by omega)
        (List.getElem_mem (l := depths r) (n := j - l.leaves.length)
          (by rw [length_depths]; omega))
      have hq : (depths (.branch l r))[j]? =
          some ((depths r)[j - l.leaves.length]'(by rw [length_depths]; omega) + 1) := by
        rw [depths_branch, List.getElem?_append_right (by omega), hlen_l,
          List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; omega),
          List.getElem_map]
      rw [List.getElem?_eq_getElem (by rw [length_depths, hlen_br]; omega), hd0] at hq
      have := Option.some.inj hq; omega

private theorem eq_branch_leaf_right_of_first_depth_one {α : Type*} {u : CodeTree α}
    (hd0 : (depths u)[0]'(by rw [length_depths]; have := u.one_le_length_leaves; omega) = 1) :
    ∃ r : CodeTree α,
      u = .branch (.leaf (u.leaves[0]'(by have := u.one_le_length_leaves; omega))) r := by
  cases u with
  | leaf _ => simp [depths, CodeTree.leafDepths] at hd0
  | branch l r =>
    have h1l := l.one_le_length_leaves
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    have hdl : (depths l)[0]'(by rw [length_depths]; omega) = 0 := by
      have hq : (depths (.branch l r))[0]? =
          some ((depths l)[0]'(by rw [length_depths]; omega) + 1) := by
        rw [depths_branch,
          List.getElem?_append_left (by rw [List.length_map, length_depths]; omega),
          List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; omega),
          List.getElem_map]
      rw [List.getElem?_eq_getElem (by rw [length_depths, hlen_br]; omega), hd0] at hq
      have := Option.some.inj hq; omega
    obtain ⟨hl, _⟩ := eq_leaf_of_depth_zero (by omega) hdl
    cases l with
    | branch _ _ => simp at hl
    | leaf a => exact ⟨r, rfl⟩

private theorem eq_branch_left_leaf_of_last_depth_one {α : Type*} {u : CodeTree α}
    (hd : (depths u)[u.leaves.length - 1]'(by
      rw [length_depths]; have := u.one_le_length_leaves; omega) = 1) :
    ∃ l : CodeTree α,
      u = .branch l
        (.leaf (u.leaves[u.leaves.length - 1]'(by have := u.one_le_length_leaves; omega))) := by
  cases u with
  | leaf _ => simp [depths, CodeTree.leafDepths] at hd
  | branch l r =>
    have h1r := r.one_le_length_leaves
    have hlen_l : ((depths l).map (· + 1)).length = l.leaves.length := by
      rw [List.length_map, length_depths]
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    have hdr : (depths r)[r.leaves.length - 1]'(by rw [length_depths]; omega) = 0 := by
      have hq : (depths (.branch l r))[(CodeTree.branch l r).leaves.length - 1]? =
          some ((depths r)[r.leaves.length - 1]'(by rw [length_depths]; omega) + 1) := by
        rw [depths_branch, hlen_br,
          List.getElem?_append_right (by rw [hlen_l]; omega), hlen_l,
          List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; omega),
          List.getElem_map]
        congr 3; omega
      rw [List.getElem?_eq_getElem (by rw [length_depths, hlen_br]; omega), hd] at hq
      have := Option.some.inj hq; omega
    obtain ⟨hr, hr0⟩ := eq_leaf_of_depth_zero (by omega) hdr
    have hrlen : r.leaves.length = 1 := by omega
    refine ⟨l, ?_⟩
    conv_lhs => rw [hr]
    have hlast : (CodeTree.branch l r).leaves[(CodeTree.branch l r).leaves.length - 1]'(by
          rw [hlen_br]; omega) = r.leaves[r.leaves.length - 1]'(by omega) := by
      have hq : (CodeTree.branch l r).leaves[(CodeTree.branch l r).leaves.length - 1]? =
          some (r.leaves[r.leaves.length - 1]'(by omega)) := by
        rw [CodeTree.leaves_branch, List.length_append,
          List.getElem?_append_right (by omega), List.getElem?_eq_getElem (by omega)]
        congr 2; omega
      rw [List.getElem?_eq_getElem (by rw [hlen_br]; omega)] at hq
      exact Option.some.inj hq
    rw [hlast]

/-- In a strictly 2-decreasing list `P` ending in `[x, y]`, every index `i < P.length - 2` is
strictly greater than the terminal element of the same parity (`x` or `y`). -/
private theorem twoDec_gt_tail {β : Type*} [Preorder β] {P : List β}
    (h2dec : ∀ i (hi : i + 2 < P.length), P[i + 2]'hi < P[i]'(by omega))
    {i : ℕ} (hi : i + 2 < P.length) :
    ((P.length - 1 - i) % 2 = 0 → P[P.length - 1]'(by omega) < P[i]'(by omega)) ∧
    ((P.length - 1 - i) % 2 = 1 → P[P.length - 2]'(by omega) < P[i]'(by omega)) := by
  induction hn : P.length - 1 - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    constructor
    · intro hpar
      by_cases h2 : i + 2 = P.length - 1
      · have hlt := h2dec i hi
        have heq : P[i + 2]'hi = P[P.length - 1]'(by omega) := by congr 1
        rwa [← heq]
      · have hi2 : i + 2 + 2 < P.length := by omega
        have hstep := (ih (P.length - 1 - (i + 2)) (by omega) hi2 rfl).1 (by omega)
        exact hstep.trans (h2dec i hi)
    · intro hpar
      by_cases h2 : i + 2 = P.length - 2
      · have hlt := h2dec i hi
        have heq : P[i + 2]'hi = P[P.length - 2]'(by omega) := by congr 1
        rwa [← heq]
      · have hi2 : i + 2 + 2 < P.length := by omega
        have hstep := (ih (P.length - 1 - (i + 2)) (by omega) hi2 rfl).2 (by omega)
        exact hstep.trans (h2dec i hi)

/-- In a strictly 2-decreasing list `P = Q ++ [x, y]`, any adjacent pair `(P[i], P[i + 1])` with
`i + 1 < Q.length` has sum strictly greater than `x + y`. -/
private theorem twoDec_adj_sum_gt {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β] {Q : List β} {x y : β}
    (h2dec : ∀ i (hi : i + 2 < (Q ++ [x, y]).length),
      (Q ++ [x, y])[i + 2]'hi < (Q ++ [x, y])[i]'(by omega))
    {i : ℕ} (hi : i + 1 < Q.length) :
    x + y < Q[i]'(by omega) + Q[i + 1]'hi := by
  set P := Q ++ [x, y]
  have hPlen : P.length = Q.length + 2 := by simp [P]
  have hP_x : P[P.length - 2]'(by omega) = x := by
    have hq : P[P.length - 2]? = some x := by
      rw [show P = Q ++ [x, y] from rfl, hPlen,
        List.getElem?_append_right (by omega)]
      have : Q.length + 2 - 2 - Q.length = 0 := by omega
      rw [this]; rfl
    rw [List.getElem?_eq_getElem (by omega)] at hq
    exact Option.some.inj hq
  have hP_y : P[P.length - 1]'(by omega) = y := by
    have hq : P[P.length - 1]? = some y := by
      rw [show P = Q ++ [x, y] from rfl, hPlen,
        List.getElem?_append_right (by omega)]
      have : Q.length + 2 - 1 - Q.length = 1 := by omega
      rw [this]; rfl
    rw [List.getElem?_eq_getElem (by omega)] at hq
    exact Option.some.inj hq
  have hPi : P[i]'(by rw [hPlen]; omega) = Q[i]'(by omega) := by
    simp [P, List.getElem_append_left (by omega : i < Q.length)]
  have hPi1 : P[i + 1]'(by rw [hPlen]; omega) = Q[i + 1]'hi := by
    simp [P, List.getElem_append_left hi]
  have hi2 : i + 2 < P.length := by rw [hPlen]; omega
  have hi3 : i + 1 + 2 < P.length := by rw [hPlen]; omega
  have h1 := twoDec_gt_tail (P := P) h2dec (i := i) hi2
  have h2 := twoDec_gt_tail (P := P) h2dec (i := i + 1) hi3
  by_cases hpar : (P.length - 1 - i) % 2 = 0
  · have hy_lt : y < Q[i]'(by omega) := by simpa only [hP_y, hPi] using h1.1 hpar
    have hx_lt : x < Q[i + 1]'hi := by
      simpa only [hP_x, hPi1] using h2.2 (by rw [hPlen] at hpar ⊢; omega)
    calc x + y = y + x := add_comm x y
      _ < Q[i]'(by omega) + Q[i + 1]'hi := add_lt_add hy_lt hx_lt
  · have hx_lt : x < Q[i]'(by omega) := by simpa only [hP_x, hPi] using h1.2 (by omega)
    have hy_lt : y < Q[i + 1]'hi := by
      simpa only [hP_y, hPi1] using h2.1 (by rw [hPlen] at hpar ⊢; omega)
    exact add_lt_add hx_lt hy_lt

/-! ## Claim A1 and Theorem A (`opt(W') + (x + y) ≤ opt(W)`) -/

/-- **Claim A1**: in an optimal alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C` where `x` and
`y` have depth `d' + 1`, every leaf in `B` has depth `≥ d'`. -/
private theorem depth_ge_of_optimal_W {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {A B C : List β} {x y : β} {T : CodeTree β} {d' : ℕ}
    (hopt : IsAlphabeticOptimal id (A ++ B ++ [x, y] ++ C) T)
    (hnn : ∀ a ∈ A ++ B ++ [x, y] ++ C, 0 ≤ a)
    (h2dec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
      (A ++ B ++ [x, y])[i + 2]'hi < (A ++ B ++ [x, y])[i]'(by omega))
    (hB : ∀ b ∈ B, b < x + y)
    (hdk : (depths T)[A.length + B.length]? = some (d' + 1)) :
    ∀ p (hp : p < (depths T).length),
      A.length ≤ p → p < A.length + B.length → d' ≤ (depths T)[p]'hp := by
  set W := A ++ B ++ [x, y] ++ C
  set k := A.length + B.length
  have hT_leaves : T.leaves = W := hopt.1
  have hW_len : W.length = k + 2 + C.length := by simp [W, k]; omega
  have hT_dlen : (depths T).length = W.length := by rw [length_depths, hT_leaves]
  by_contra hnot
  push Not at hnot
  -- Pick the rightmost `p ∈ [A.length, k - 1]` with `(depths T)[p] < d'`
  have hex : ∃ n : ℕ, n < B.length ∧
      ∃ hlt : A.length + (B.length - 1 - n) < (depths T).length,
        (depths T)[A.length + (B.length - 1 - n)]'hlt < d' := by
    obtain ⟨p, hp, hlo, hhi, hlt⟩ := hnot
    refine ⟨B.length - 1 - (p - A.length), by omega, by omega, ?_⟩
    convert hlt using 2; omega
  let n₀ := Nat.find hex
  have hn₀ := Nat.find_spec hex
  set p := A.length + (B.length - 1 - n₀)
  have hp_lt : p < (depths T).length := hn₀.2.1
  set d := (depths T)[p]'hp_lt
  have hd_lt : d < d' := hn₀.2.2
  have hp_lo : A.length ≤ p := by omega
  have hp_hi : p < k := by have := hn₀.1; omega
  have hp_W : p < W.length := by omega
  have hge_after : ∀ q (hq : q < (depths T).length), p < q → q < k → d' ≤ (depths T)[q]'hq := by
    intro q hq hgt hlt
    by_contra hq_lt
    push Not at hq_lt
    have hlt_n₀ : B.length - 1 - (q - A.length) < n₀ := by omega
    have hspec := Nat.find_min hex hlt_n₀
    apply hspec
    refine ⟨by omega, by omega, ?_⟩
    convert hq_lt using 2; omega
  -- Every index in `[p, k]` has depth `≥ d`
  have hge_range : ∀ q (hq : q < (depths T).length), p ≤ q → q ≤ k → d ≤ (depths T)[q]'hq := by
    intro q hq hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · rcases eq_or_lt_of_le hhi with rfl | hlt
      · rw [List.getElem?_eq_getElem hq] at hdk
        have := Option.some.inj hdk; omega
      · exact le_of_lt (lt_of_lt_of_le hd_lt (hge_after q hq hgt hlt))
  -- Slice `cutAtDepth d T` on `[p, k]`
  obtain ⟨ldP, mid, ldQ, hld, hmid_ne, hall_d, ⟨u₁, rest, hmid_eq₁, hlo₁, hlo₂⟩,
      ⟨init, u₂, hmid_eq₂, hhi₁, hhi₂⟩⟩ :=
    cutAtDepth_sliceRange_uniform d T (le_of_lt hp_hi) (by rw [hT_leaves]; omega) hge_range
  have hu₁_d : u₁.2 = d := hall_d u₁ (hmid_eq₁ ▸ List.mem_cons_self)
  have hu₂_d : u₂.2 = d := hall_d u₂ (hmid_eq₂ ▸ List.mem_append_right _ List.mem_cons_self)
  -- `u₁` is `.leaf W[p]`
  have hu₁_leaf : u₁.1 = .leaf (W[p]'hp_W) ∧ (flatLeaves ldP).length = p :=
    cutAtDepth_leaf_of_depth_eq (d := d) (post := rest ++ ldQ)
      (by rw [hld, hmid_eq₁, show u₁ = (u₁.1, d) from Prod.ext rfl hu₁_d]; simp [List.append_assoc])
      hlo₁ hlo₂ (List.getElem?_eq_getElem hp_lt)
      (by rw [hT_leaves, List.getElem?_eq_getElem hp_W])
  -- Since `p < k`, `u₁` does not cover `k`, so `rest ≠ []` and `mid = u₁ :: inner ++ [u₂]`
  have hrest_ne : rest ≠ [] := by
    intro hnil
    rw [hmid_eq₁, hnil] at hhi₂
    simp only [flatLeaves_append, flatLeaves_cons, flatLeaves_nil, List.length_append,
      List.length_nil, add_zero, hu₁_leaf.1, CodeTree.leaves_leaf, List.length_singleton,
      hu₁_leaf.2] at hhi₂
    omega
  set inner := rest.dropLast
  have hrest_split : rest = inner ++ [u₂] := by
    have h1 : u₁ :: rest = init ++ [u₂] := hmid_eq₁.symm.trans hmid_eq₂
    have h2 : rest = rest.dropLast ++ [rest.getLast hrest_ne] :=
      (List.dropLast_append_getLast hrest_ne).symm
    have hlast : rest.getLast hrest_ne = u₂ := by
      have h3 := congrArg List.getLast? h1
      simpa [List.getLast?_cons, List.getLast?_eq_some_getLast hrest_ne] using h3
    rw [← hlast]; exact h2
  have hinit_eq : init = u₁ :: inner := by
    have h1 : (u₁ :: inner) ++ [u₂] = init ++ [u₂] := by
      simpa [List.cons_append, ← hrest_split] using hmid_eq₁.symm.trans hmid_eq₂
    exact (List.append_inj_left' h1 rfl).symm
  -- Every block in `inner` has depth `d` and is a `.branch`
  have hinner_d : ∀ q ∈ inner, q.2 = d := fun q hq =>
    hall_d q (by rw [hmid_eq₁, hrest_split]; simp [hq])
  obtain ⟨U_in, hU_in⟩ := exists_map_pair_of_snd_eq inner d hinner_d
  have hinner_br : ∀ u ∈ U_in, ∃ l r, u = .branch l r := by
    intro u hu
    rcases List.append_of_mem hu with ⟨U₁, U₂, rfl⟩
    have hsplit : (cutAtDepth d T).leafDepths =
        (ldP ++ u₁ :: U₁.map (·, d)) ++ (u, d) :: (U₂.map (·, d) ++ u₂ :: ldQ) := by
      rw [hld, hmid_eq₁, hrest_split, hU_in]
      simp [List.map_append, List.append_assoc]
    refine isBranch_of_cutAtDepth_gt hsplit ?_
    intro j hj
    set pos := (flatLeaves (ldP ++ u₁ :: U₁.map (·, d))).length + j
    have hpos_gt_p : p < pos := by
      simp only [pos, flatLeaves_append, flatLeaves_cons, List.length_append, hu₁_leaf.1,
        CodeTree.leaves_leaf, List.length_singleton, hu₁_leaf.2]
      omega
    have hpos_lt_k : pos < k := by
      have hlen_init : (flatLeaves (ldP ++ init)).length ≤ k := hhi₁
      rw [hinit_eq, hU_in] at hlen_init
      simp only [pos, flatLeaves_append, flatLeaves_cons, List.map_append, List.map_cons,
        List.length_append] at hlen_init ⊢
      omega
    exact lt_of_lt_of_le hd_lt (hge_after pos _ hpos_gt_p hpos_lt_k)
  obtain ⟨ps, hps⟩ := exists_branch_pairs hinner_br
  -- `u₂` covers `k` which has depth `d' + 1 ≥ d + 2`, so `u₂ = .branch L R`
  cases u₂ with
  | mk u₂t u₂d =>
    dsimp only at hu₂_d
    subst hu₂_d
    have hsplit_u₂ : (cutAtDepth d T).leafDepths = (ldP ++ init) ++ (u₂t, d) :: ldQ := by
      rw [hld, hmid_eq₂]; simp [List.append_assoc]
    set s₂ := (flatLeaves (ldP ++ init)).length
    have hk_rel : k - s₂ < u₂t.leaves.length := by
      rw [hmid_eq₂, flatLeaves_append, flatLeaves_append, flatLeaves_cons, flatLeaves_nil,
        List.append_nil, List.length_append, List.length_append] at hhi₂
      dsimp only at hhi₂
      simp only [s₂, flatLeaves_append, List.length_append] at hhi₁ ⊢
      omega
    have hdk_rel : (depths u₂t)[k - s₂]'(by rw [length_depths]; exact hk_rel) = d' + 1 - d := by
      have hq := depths_getElem_of_cutAtDepth hsplit_u₂ hk_rel
      have hidx : s₂ + (k - s₂) = k := by omega
      rw [hidx, hdk] at hq
      have := Option.some.inj hq; omega
    cases u₂t with
    | leaf _ =>
      simp only [depths, CodeTree.leafDepths, List.map_singleton, List.getElem_singleton] at hdk_rel
      omega
    | branch L R =>
      -- Helper: any subtree `S` starting at `sS` with `sS ≤ k < sS + S.leaves.length` and
      -- `2 ≤ S.leaves.length` has `W[p] < S.weight id`.
      have hsub_gt : ∀ (S : CodeTree β) (sS : ℕ),
          (∀ j (hj : j < S.leaves.length), W[sS + j]? = some (S.leaves[j]'hj)) →
          sS ≤ k → k < sS + S.leaves.length → 2 ≤ S.leaves.length →
          W[p]'hp_W < S.weight id := by
        intro S sS hS_get hsS_le hsS_lt h2S
        have hS_nn : ∀ a ∈ S.leaves, 0 ≤ a := by
          intro a ha
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
          have hq := hS_get j hj
          have hlt_W : sS + j < W.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hq
            exact nomatch hq
          rw [List.getElem?_eq_getElem hlt_W] at hq
          rw [← Option.some.inj hq]
          exact hnn _ (List.getElem_mem _)
        have hWp_lt : W[p]'hp_W < x + y := by
          have hmem : W[p]'hp_W = B[p - A.length]'(by omega) := by
            have hq : W[p]? = some (B[p - A.length]'(by omega)) := by
              simp only [W, List.append_assoc]
              rw [List.getElem?_append_right (by omega),
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            rw [List.getElem?_eq_getElem hp_W] at hq
            exact Option.some.inj hq
          rw [hmem]; exact hB _ (List.getElem_mem _)
        have hWk : W[k]'(by omega) = x := by
          have hq : W[k]? = some x := by
            rw [show W = (A ++ B) ++ [x, y] ++ C by simp [W, List.append_assoc],
              List.append_assoc, List.getElem?_append_right (by simp [k])]
            simp [k]
          rw [List.getElem?_eq_getElem (by omega)] at hq
          exact Option.some.inj hq
        have hWk1 : W[k + 1]'(by omega) = y := by
          have hq : W[k + 1]? = some y := by
            rw [show W = (A ++ B) ++ [x, y] ++ C by simp [W, List.append_assoc],
              List.append_assoc, List.getElem?_append_right (by simp [k])]
            have : k + 1 - (A ++ B).length = 1 := by simp [k]
            rw [this]; rfl
          rw [List.getElem?_eq_getElem (by omega)] at hq
          exact Option.some.inj hq
        rw [CodeTree.weight_eq_sum_leaves, List.map_id]
        by_cases hk1_in : k + 1 < sS + S.leaves.length
        · have hj : (k - sS) + 1 < S.leaves.length := by omega
          have hsum := getElem_add_next_le_sum hS_nn hj
          have h0 : S.leaves[k - sS]'(by omega) = x := by
            have hq := hS_get (k - sS) (by omega)
            have hidx : sS + (k - sS) = k := by omega
            rw [hidx, List.getElem?_eq_getElem (by omega), hWk] at hq
            exact (Option.some.inj hq).symm
          have h1 : S.leaves[(k - sS) + 1]'hj = y := by
            have hq := hS_get ((k - sS) + 1) hj
            have hidx : sS + ((k - sS) + 1) = k + 1 := by omega
            rw [hidx, List.getElem?_eq_getElem (by omega), hWk1] at hq
            exact (Option.some.inj hq).symm
          rw [h0, h1] at hsum
          exact lt_of_lt_of_le hWp_lt hsum
        · have hj : (k - 1 - sS) + 1 < S.leaves.length := by omega
          have hsum := getElem_add_next_le_sum hS_nn hj
          have h0 : S.leaves[k - 1 - sS]'(by omega) = W[k - 1]'(by omega) := by
            have hq := hS_get (k - 1 - sS) (by omega)
            have hidx : sS + (k - 1 - sS) = k - 1 := by omega
            rw [hidx, List.getElem?_eq_getElem (by omega)] at hq
            exact (Option.some.inj hq).symm
          have h1 : S.leaves[(k - 1 - sS) + 1]'hj = x := by
            have hq := hS_get ((k - 1 - sS) + 1) hj
            have hidx : sS + ((k - 1 - sS) + 1) = k := by omega
            rw [hidx, List.getElem?_eq_getElem (by omega), hWk] at hq
            exact (Option.some.inj hq).symm
          have hy_lt : y < W[k - 1]'(by omega) := by
            have hdec := h2dec (k - 1) (by simp [k]; omega)
            have hP1 : (A ++ B ++ [x, y])[k - 1 + 2]'(by simp [k]; omega) = y := by
              have hq : (A ++ B ++ [x, y])[k - 1 + 2]? = some y := by
                rw [List.getElem?_append_right (by simp [k]; omega)]
                have : k - 1 + 2 - (A ++ B).length = 1 := by simp [k]; omega
                rw [this]; rfl
              rw [List.getElem?_eq_getElem (by simp [k]; omega)] at hq
              exact Option.some.inj hq
            have hP0 : (A ++ B ++ [x, y])[k - 1]'(by simp [k]; omega) = W[k - 1]'(by omega) := by
              have hq : W[k - 1]? = some ((A ++ B ++ [x, y])[k - 1]'(by simp [k]; omega)) := by
                rw [show W = (A ++ B ++ [x, y]) ++ C from rfl,
                  List.getElem?_append_left (by simp [k]; omega),
                  List.getElem?_eq_getElem (by simp [k]; omega)]
              rw [List.getElem?_eq_getElem (by omega)] at hq
              exact (Option.some.inj hq).symm
            rwa [hP1, hP0] at hdec
          rw [h0, h1] at hsum
          have hxy_lt : x + y < W[k - 1]'(by omega) + x := by
            calc x + y = y + x := add_comm x y
              _ < W[k - 1]'(by omega) + x := add_lt_add_left hy_lt x
          exact (hWp_lt.trans hxy_lt).trans_le hsum
      have hld_fmt : (cutAtDepth d T).leafDepths =
          ldP ++ ((CodeTree.leaf (W[p]'hp_W) ::
            ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
            [CodeTree.branch L R]).map (·, d)) ++ ldQ := by
        have hu₁_eq : u₁ = (.leaf (W[p]'hp_W), d) := Prod.ext hu₁_leaf.1 hu₁_d
        rw [hld, hmid_eq₁, hrest_split, hU_in, hps, hu₁_eq]
        simp [List.map_append, List.map_cons, List.append_assoc]
      exact shiftRight_contradiction_of_deep_branch hopt hld_fmt hsplit_u₂ hhi₁ hk_rel
        (by rw [hdk_rel]; omega) fun S pos hget _ hpos_le hk_lt h2S =>
          hsub_gt S pos hget hpos_le hk_lt h2S

/-- **Theorem A**: given an optimal alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C`, there
exists an alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C` with
`T'.weightedPathLength id + (x + y) ≤ T.weightedPathLength id`. -/
private theorem exists_reduced_add_le {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {A B C : List β} {x y : β} {T₀ : CodeTree β}
    (hopt₀ : IsAlphabeticOptimal id (A ++ B ++ [x, y] ++ C) T₀)
    (hnn : ∀ a ∈ A ++ B ++ [x, y] ++ C, 0 ≤ a)
    (h2dec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
      (A ++ B ++ [x, y])[i + 2]'hi < (A ++ B ++ [x, y])[i]'(by omega))
    (hC : ∀ c cs, C = c :: cs → x ≤ c)
    (hA : ∀ ha : A ≠ [], x + y ≤ A.getLast ha)
    (hB : ∀ b ∈ B, b < x + y) :
    ∃ T' : CodeTree β,
      T'.leaves = A ++ [x + y] ++ B ++ C ∧
      T'.weightedPathLength id + (x + y) ≤ T₀.weightedPathLength id := by
  set W := A ++ B ++ [x, y] ++ C
  set W' := A ++ [x + y] ++ B ++ C
  set k := A.length + B.length
  set z := x + y
  have hW_len : W.length = k + 2 + C.length := by simp [W, k]; omega
  -- Step A0: equalize depths of `k` and `k + 1`
  have hright : ∀ h2 : k + 2 < W.length, W[k]'(by omega) ≤ W[k + 2]'h2 := by
    intro h2
    have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases List.exists_cons_of_ne_nil hC_ne with ⟨c, cs, hC_eq⟩
    have hWk : W[k]'(by omega) = x := by
      have hq : W[k]? = some x := by
        rw [show W = (A ++ B) ++ [x, y] ++ C by simp [W, List.append_assoc],
          List.append_assoc, List.getElem?_append_right (by simp [k])]
        simp [k]
      rw [List.getElem?_eq_getElem (by omega)] at hq
      exact Option.some.inj hq
    have hWk2 : W[k + 2]'h2 = c := by
      have hq : W[k + 2]? = some c := by
        rw [show W = (A ++ B ++ [x, y]) ++ C from rfl, hC_eq,
          List.getElem?_append_right (by simp [k]; omega)]
        have : k + 2 - (A ++ B ++ [x, y]).length = 0 := by simp [k]; omega
        rw [this]; rfl
      rw [List.getElem?_eq_getElem h2] at hq
      exact Option.some.inj hq
    rw [hWk, hWk2]; exact hC c cs hC_eq
  have hleft : ∀ h1 : 0 < k, W[k + 1]'(by omega) ≤ W[k - 1]'(by omega) := by
    intro h1
    have hdec := h2dec (k - 1) (by simp [k]; omega)
    have hP1 : (A ++ B ++ [x, y])[k - 1 + 2]'(by simp [k]; omega) = W[k + 1]'(by omega) := by
      have hq : W[k + 1]? = some ((A ++ B ++ [x, y])[k - 1 + 2]'(by simp [k]; omega)) := by
        rw [show W = (A ++ B ++ [x, y]) ++ C from rfl,
          List.getElem?_append_left (by simp [k]; omega),
          List.getElem?_eq_getElem (by simp [k]; omega)]
        congr 2; omega
      rw [List.getElem?_eq_getElem (by omega)] at hq
      exact (Option.some.inj hq).symm
    have hP0 : (A ++ B ++ [x, y])[k - 1]'(by simp [k]; omega) = W[k - 1]'(by omega) := by
      have hq : W[k - 1]? = some ((A ++ B ++ [x, y])[k - 1]'(by simp [k]; omega)) := by
        rw [show W = (A ++ B ++ [x, y]) ++ C from rfl,
          List.getElem?_append_left (by simp [k]; omega),
          List.getElem?_eq_getElem (by simp [k]; omega)]
      rw [List.getElem?_eq_getElem (by omega)] at hq
      exact (Option.some.inj hq).symm
    rw [hP1, hP0] at hdec
    exact le_of_lt hdec
  obtain ⟨T, hopt, d', hdk, hdk1⟩ :=
    exists_equal_depth_optimal hopt₀ hnn (k := k) (by omega) hright hleft
  have hT_cost_le : T.weightedPathLength id ≤ T₀.weightedPathLength id := hopt.2 T₀ hopt₀.1
  -- Claim A1: every leaf in `[A.length, k + 1]` has depth `≥ d'`
  have hA1 := depth_ge_of_optimal_W hopt hnn h2dec hB hdk
  have hge_all : ∀ p (hp : p < (depths T).length),
      A.length ≤ p → p ≤ k + 1 → d' ≤ (depths T)[p]'hp := by
    intro p hp hlo hhi
    by_cases hlt : p < k
    · exact hA1 p hp hlo hlt
    · rcases (by omega : p = k ∨ p = k + 1) with rfl | rfl
      · rw [List.getElem?_eq_getElem hp] at hdk; have := Option.some.inj hdk; omega
      · rw [List.getElem?_eq_getElem hp] at hdk1; have := Option.some.inj hdk1; omega
  -- Slice `cutAtDepth d' T` on `[A.length, k + 1]`
  have hT_leaves : T.leaves = W := hopt.1
  have hk1_lt_fl : k + 1 < (flatLeaves (cutAtDepth d' T).leafDepths).length := by
    rw [← leaves_eq_flatLeaves_cutAtDepth, hT_leaves]; omega
  obtain ⟨ldP, mid, ldQ, hld, hmid_ne, ⟨u₁, rest, hmid_eq₁, hlo₁, hlo₂⟩,
      ⟨init, u₂, hmid_eq₂, hhi₁, hhi₂⟩⟩ :=
    sliceRange (cutAtDepth d' T).leafDepths (by omega : A.length ≤ k + 1) hk1_lt_fl
  have hall_d : ∀ q ∈ mid, q.2 = d' := by
    refine cutAtDepth_slice_depth_eq d' T hld ?_ ?_ hge_all
    · intro a b hab
      rw [hmid_eq₁, List.cons.injEq] at hab
      rw [← hab.1]; exact hlo₂
    · intro a b hab
      have hlen : a.length = init.length := by
        have := congrArg List.length (hab.symm.trans hmid_eq₂)
        simp only [List.length_append, List.length_singleton] at this; omega
      have ha : a = init := (List.append_inj (hab.symm.trans hmid_eq₂) hlen).1
      rw [ha]; exact hhi₁
  obtain ⟨U, hU⟩ := exists_map_pair_of_snd_eq mid d' hall_d
  have hld_U : (cutAtDepth d' T).leafDepths = ldP ++ U.map (·, d') ++ ldQ := by rw [hld, hU]
  -- Relate `flatLeaves ldP`, `(U.map leaves).flatten`, `flatLeaves ldQ` to `A, B, x, y, C`
  set sP := (flatLeaves ldP).length
  have hW_eq : flatLeaves ldP ++ (U.map CodeTree.leaves).flatten ++ flatLeaves ldQ = W := by
    rw [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth d' T, hld_U,
      flatLeaves_append, flatLeaves_append, flatLeaves_map_pair]
  have hldP_eq : flatLeaves ldP = A.take sP := by
    have h1 := congrArg (List.take sP) hW_eq
    rw [List.append_assoc, List.take_left] at h1
    simpa [W, List.append_assoc, List.take_append_of_le_length hlo₁] using h1
  set X := A.drop sP
  have hA_split : A = flatLeaves ldP ++ X := by
    rw [hldP_eq]; exact (List.take_append_drop sP A).symm
  have hX_len : X.length = A.length - sP := List.length_drop
  have hU_len_ge : k + 2 - sP ≤ (U.map CodeTree.leaves).flatten.length := by
    rw [hU, flatLeaves_append, flatLeaves_map_pair, List.length_append] at hhi₂
    omega
  set rLen := sP + (U.map CodeTree.leaves).flatten.length - (k + 2)
  set Y_C := C.take rLen
  have hC_split : C = Y_C ++ flatLeaves ldQ := by
    have h1 := congrArg (List.drop (sP + (U.map CodeTree.leaves).flatten.length)) hW_eq
    rw [show sP + (U.map CodeTree.leaves).flatten.length =
        (flatLeaves ldP ++ (U.map CodeTree.leaves).flatten).length from
      (List.length_append ..).symm] at h1
    rw [List.drop_left, List.length_append] at h1
    have hW_split : W = (A ++ B ++ [x, y]) ++ C := rfl
    have hpre_len : (A ++ B ++ [x, y]).length = k + 2 := by simp [k]; omega
    have h2 : W.drop (sP + (U.map CodeTree.leaves).flatten.length) = C.drop rLen := by
      rw [hW_split, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpre_len]
    change flatLeaves ldQ = W.drop (sP + (U.map CodeTree.leaves).flatten.length) at h1
    rw [h2] at h1
    rw [h1]; exact (List.take_append_drop rLen C).symm
  have hU_flat : (U.map CodeTree.leaves).flatten = X ++ B ++ [x, y] ++ Y_C := by
    have h1 : flatLeaves ldP ++ ((U.map CodeTree.leaves).flatten ++ flatLeaves ldQ) =
        flatLeaves ldP ++ ((X ++ B ++ [x, y] ++ Y_C) ++ flatLeaves ldQ) := by
      calc flatLeaves ldP ++ ((U.map CodeTree.leaves).flatten ++ flatLeaves ldQ)
          = W := by rw [← List.append_assoc]; exact hW_eq
        _ = (flatLeaves ldP ++ X) ++ B ++ [x, y] ++ (Y_C ++ flatLeaves ldQ) := by
          simp only [W, ← hA_split, ← hC_split]
        _ = flatLeaves ldP ++ ((X ++ B ++ [x, y] ++ Y_C) ++ flatLeaves ldQ) := by
          simp only [List.append_assoc]
    have h2 := List.append_cancel_left h1
    exact List.append_cancel_right h2
  -- Common builder: any `V` of length `U.length` with leaves `X ++ [z] ++ B ++ Y_C` and
  -- `sum wpl V + z ≤ sum wpl U` finishes Theorem A.
  have hfinish : ∀ (V : List (CodeTree β)),
      V.length = U.length →
      (V.map CodeTree.leaves).flatten = X ++ [z] ++ B ++ Y_C →
      (V.map (CodeTree.weightedPathLength id)).sum + z ≤
        (U.map (CodeTree.weightedPathLength id)).sum →
      ∃ T' : CodeTree β,
        T'.leaves = W' ∧ T'.weightedPathLength id + z ≤ T₀.weightedPathLength id := by
    intro V hV_len hV_flat hV_wpl
    obtain ⟨T', hT'_leaves, _, hT'_cost, hT_cost⟩ :=
      replaceUniformSlice (cutAtDepth d' T) ldP ldQ U V d' hld_U hV_len
    rw [join_cutAtDepth] at hT_cost
    have hsum_wt : ∀ (L : List (CodeTree β)),
        (L.map (CodeTree.weight id)).sum = (L.map CodeTree.leaves).flatten.sum := by
      intro L; induction L with
      | nil => simp
      | cons t ts ih => simp [ih, CodeTree.weight_eq_sum_leaves]
    have hwt_eq : (V.map (CodeTree.weight id)).sum = (U.map (CodeTree.weight id)).sum := by
      rw [hsum_wt, hsum_wt, hV_flat, hU_flat]
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, z]
      ac_rfl
    refine ⟨T', ?_, ?_⟩
    · calc T'.leaves = flatLeaves ldP ++ (V.map CodeTree.leaves).flatten ++ flatLeaves ldQ := by
            simpa only [flatLeaves] using hT'_leaves
        _ = flatLeaves ldP ++ (X ++ [z] ++ B ++ Y_C) ++ flatLeaves ldQ := by rw [hV_flat]
        _ = (flatLeaves ldP ++ X) ++ [z] ++ B ++ (Y_C ++ flatLeaves ldQ) := by
            simp only [List.append_assoc]
        _ = W' := by rw [← hA_split, ← hC_split]
    · have hle_T : T'.weightedPathLength id + z ≤ T.weightedPathLength id := by
        rw [hT'_cost, hT_cost, hwt_eq]
        set P_s := (ldP.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum
        set Q_s := (ldQ.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum
        calc P_s + (d' • (U.map (CodeTree.weight id)).sum +
              (V.map (CodeTree.weightedPathLength id)).sum) + Q_s + z
            = P_s + (d' • (U.map (CodeTree.weight id)).sum +
                ((V.map (CodeTree.weightedPathLength id)).sum + z)) + Q_s := by ac_rfl
          _ ≤ P_s + (d' • (U.map (CodeTree.weight id)).sum +
                (U.map (CodeTree.weightedPathLength id)).sum) + Q_s :=
              add_le_add (add_le_add le_rfl (add_le_add le_rfl hV_wpl)) le_rfl
      exact hle_T.trans hT_cost_le
  -- Helper: nonnegativity of leaves in any member of `U`
  have hU_nn : ∀ u ∈ U, ∀ a ∈ u.leaves, 0 ≤ a := by
    intro u hu a ha
    have ha_W : a ∈ W := by
      rw [← hW_eq]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatten.mpr ⟨u.leaves, List.mem_map_of_mem hu, ha⟩))
    exact hnn a ha_W
  -- Helper: if `X ≠ []`, then `z ≤ X.getLast`
  have hz_X : ∀ hX : X ≠ [], z ≤ X.getLast hX := by
    intro hX
    have hX_pos : 0 < X.length := List.length_pos_iff.mpr hX
    have hAne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : X.getLast hX = A.getLast hAne := by
      have h1 : (flatLeaves ldP ++ X).getLast (by simp [hX]) = X.getLast hX :=
        List.getLast_append_right hX
      exact h1.symm.trans (by simp [← hA_split])
    rw [hlast]; exact hA hAne
  -- Helper for splitting `u₁` when `sP < A.length` and `U_rest` covers `X ++ B` (for Left-Type 2)
  have hsplit_head : ∀ (u₀ : CodeTree β) (U_tail : List (CodeTree β)) (M : List β),
      u₀ ∈ U →
      u₀.leaves ++ (U_tail.map CodeTree.leaves).flatten = X ++ M →
      X ≠ [] → X.length < u₀.leaves.length →
      ∃ u_L u_R : CodeTree β,
        u_L.leaves ++ u_R.leaves ++ (U_tail.map CodeTree.leaves).flatten = X ++ [z] ++ M ∧
        u_L.weightedPathLength id + u_R.weightedPathLength id ≤ u₀.weightedPathLength id := by
    intro u₀ U_tail M hu₀ hflat hX_ne hX_lt
    set Y := u₀.leaves.drop X.length
    have hu₀_eq : u₀.leaves = X ++ Y := by
      have ht := congrArg (List.take X.length) hflat
      rw [List.take_append_of_le_length (le_of_lt hX_lt), List.take_left] at ht
      exact (List.take_append_drop X.length u₀.leaves).symm.trans (congrArg (· ++ Y) ht)
    have hY_ne : Y ≠ [] := List.ne_nil_of_length_pos (by simp [Y]; omega)
    obtain ⟨u_L, u_R, huL, huR, hwpl⟩ :=
      splitInsert_le u₀ z hu₀_eq hX_ne hY_ne (hU_nn u₀ hu₀) (hz_X hX_ne)
    refine ⟨u_L, u_R, ?_, hwpl⟩
    have hYM : Y ++ (U_tail.map CodeTree.leaves).flatten = M := by
      have h1 : X ++ (Y ++ (U_tail.map CodeTree.leaves).flatten) = X ++ M := by
        simpa [hu₀_eq, List.append_assoc] using hflat
      exact List.append_cancel_left h1
    rw [huL, huR, List.append_assoc, List.cons_append, ← List.singleton_append,
      List.append_assoc, hYM]
  -- Decompose `U = U_init ++ [u_last]` matching `mid = init ++ [u₂]`
  have hU_ne : U ≠ [] := by
    intro hnil; rw [hnil] at hU; exact hmid_ne hU
  set U_init := U.dropLast
  set u_last := U.getLast hU_ne
  have hU_split : U = U_init ++ [u_last] := (List.dropLast_append_getLast hU_ne).symm
  have hinit_map : init = U_init.map (·, d') ∧ u₂ = (u_last, d') := by
    have h1 : init ++ [u₂] = U_init.map (·, d') ++ [(u_last, d')] := by
      calc init ++ [u₂] = mid := hmid_eq₂.symm
        _ = (U_init ++ [u_last]).map (·, d') := by rw [hU, ← hU_split]
        _ = U_init.map (·, d') ++ [(u_last, d')] := by simp
    exact ⟨List.append_inj_left' h1 rfl, List.singleton_inj.mp (List.append_inj_right' h1 rfl)⟩
  set s_last := (flatLeaves (ldP ++ init)).length
  have hs_last_eq : s_last = sP + (U_init.map CodeTree.leaves).flatten.length := by
    simp [s_last, sP, hinit_map.1, flatLeaves_append, flatLeaves_map_pair]
  have hsplit_last : (cutAtDepth d' T).leafDepths = (ldP ++ init) ++ (u_last, d') :: ldQ := by
    rw [hld, hmid_eq₂, hinit_map.2]; simp [List.append_assoc]
  have hk1_rel : k + 1 - s_last < u_last.leaves.length := by
    have h1 := hhi₂
    rw [hmid_eq₂, flatLeaves_append, flatLeaves_append, flatLeaves_cons, flatLeaves_nil,
      List.append_nil, List.length_append, List.length_append, hinit_map.2] at h1
    dsimp only at h1
    simp only [s_last, flatLeaves_append, List.length_append] at hhi₁ ⊢
    omega
  have hdk1_rel : (depths u_last)[k + 1 - s_last]'(by rw [length_depths]; exact hk1_rel) = 1 := by
    have hq := depths_getElem_of_cutAtDepth hsplit_last hk1_rel
    have hidx : s_last + (k + 1 - s_last) = k + 1 := by omega
    rw [hidx, hdk1] at hq
    have := Option.some.inj hq; omega
  -- Split into Right-Type 1 (`s_last ≤ k`) vs Right-Type 2 (`s_last = k + 1`)
  by_cases hRT1 : s_last ≤ k
  · -- **Right-Type 1**: both `k` and `k + 1` lie inside `u_last`
    have hk_rel : k - s_last < u_last.leaves.length := by omega
    have hdk_rel : (depths u_last)[k - s_last]'(by rw [length_depths]; exact hk_rel) = 1 := by
      have hq := depths_getElem_of_cutAtDepth hsplit_last hk_rel
      have hidx : s_last + (k - s_last) = k := by omega
      rw [hidx, hdk] at hq
      have := Option.some.inj hq; omega
    have hstep : k - s_last + 1 = k + 1 - s_last := by omega
    obtain ⟨hj0, hu_last_eq⟩ := eq_branch_leaf_leaf_of_adj_depth_one
      (j := k - s_last) (by omega) hdk_rel (by simpa only [hstep] using hdk1_rel)
    have hs_last_k : s_last = k := by omega
    have hlk : u_last.leaves[k - s_last]'(by omega) = x := by
      have hq := leaves_getElem_of_cutAtDepth hsplit_last hk_rel
      have hidx : s_last + (k - s_last) = k := by omega
      rw [hidx, hT_leaves] at hq
      have hWk : W[k]? = some x := by
        rw [show W = (A ++ B) ++ [x, y] ++ C by simp [W, List.append_assoc],
          List.append_assoc, List.getElem?_append_right (by simp [k])]
        simp [k]
      rw [hWk] at hq; exact (Option.some.inj hq).symm
    have hlk1 : u_last.leaves[k - s_last + 1]'(by omega) = y := by
      have hq := leaves_getElem_of_cutAtDepth hsplit_last
        (by omega : k - s_last + 1 < u_last.leaves.length)
      have hidx : s_last + (k - s_last + 1) = k + 1 := by omega
      rw [hidx, hT_leaves] at hq
      have hWk1 : W[k + 1]? = some y := by
        rw [show W = (A ++ B) ++ [x, y] ++ C by simp [W, List.append_assoc],
          List.append_assoc, List.getElem?_append_right (by simp [k])]
        have : k + 1 - (A ++ B).length = 1 := by simp [k]
        rw [this]; rfl
      rw [hWk1] at hq; exact (Option.some.inj hq).symm
    have hu_xy : u_last = .branch (.leaf x) (.leaf y) := by rwa [hlk, hlk1] at hu_last_eq
    have hYC_nil : Y_C = [] := by
      have hU_len : (U.map CodeTree.leaves).flatten.length = k + 2 - sP := by
        rw [hU_split, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, List.length_append, hu_xy]
        simp only [CodeTree.leaves_branch, CodeTree.leaves_leaf, List.length_append,
          List.length_singleton]
        omega
      have hr0 : rLen = 0 := by omega
      simp [Y_C, hr0]
    have hUinit_flat : (U_init.map CodeTree.leaves).flatten = X ++ B := by
      have h1 : (U_init.map CodeTree.leaves).flatten ++ [x, y] = (X ++ B) ++ [x, y] := by
        have h2 := hU_flat
        rw [hU_split, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, hu_xy, hYC_nil, List.append_nil] at h2
        simpa [List.append_assoc] using h2
      exact List.append_cancel_right h1
    have hU_wpl : (U.map (CodeTree.weightedPathLength id)).sum =
        (U_init.map (CodeTree.weightedPathLength id)).sum + z := by
      rw [hU_split, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hu_xy]
      simp [z]
    by_cases hLT1 : sP = A.length
    · -- Left-Type 1 (`X = []`)
      have hX_nil : X = [] := List.length_eq_zero_iff.mp (by omega)
      refine hfinish (.leaf z :: U_init) (by rw [hU_split]; simp) ?_ ?_
      · simp [hUinit_flat, hX_nil, hYC_nil]
      · rw [hU_wpl]; simp
    · -- Left-Type 2 (`sP < A.length`, so `X ≠ []`)
      have hX_ne : X ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hUinit_ne : U_init ≠ [] := by
        intro hnil
        rw [hnil, List.map_nil, List.flatten_nil] at hUinit_flat
        have : X.length = 0 := by
          have := congrArg List.length hUinit_flat; simp at this; omega
        exact hX_ne (List.length_eq_zero_iff.mp this)
      rcases List.exists_cons_of_ne_nil hUinit_ne with ⟨u₀, U_mid, hUinit_eq⟩
      have hu₀_mem : u₀ ∈ U := by rw [hU_split, hUinit_eq]; simp
      have hu₀_eq_u₁ : u₀ = u₁.1 := by
        have h1 : (u₀, d') :: (U_mid ++ [u_last]).map (·, d') = u₁ :: rest := by
          have h2 : U.map (·, d') = u₁ :: rest := hU.symm.trans hmid_eq₁
          rwa [hU_split, hUinit_eq, List.cons_append, List.map_cons] at h2
        exact congrArg Prod.fst (List.cons.inj h1).1
      have hX_lt : X.length < u₀.leaves.length := by rw [hu₀_eq_u₁]; omega
      obtain ⟨u_L, u_R, hLR_flat, hLR_wpl⟩ :=
        hsplit_head u₀ U_mid B hu₀_mem (by simpa [hUinit_eq] using hUinit_flat) hX_ne hX_lt
      refine hfinish (u_L :: u_R :: U_mid) (by rw [hU_split, hUinit_eq]; simp) ?_ ?_
      · simp only [List.map_cons, List.flatten_cons, hYC_nil, List.append_nil]
        simpa [List.append_assoc] using hLR_flat
      · rw [hU_wpl, hUinit_eq]
        simp only [List.map_cons, List.sum_cons]
        calc u_L.weightedPathLength id + (u_R.weightedPathLength id +
                (U_mid.map (CodeTree.weightedPathLength id)).sum) + z
            = (u_L.weightedPathLength id + u_R.weightedPathLength id) +
                (U_mid.map (CodeTree.weightedPathLength id)).sum + z := by ac_rfl
          _ ≤ u₀.weightedPathLength id +
                (U_mid.map (CodeTree.weightedPathLength id)).sum + z :=
              add_le_add (add_le_add hLR_wpl le_rfl) le_rfl
  · -- **Right-Type 2**: `s_last = k + 1`
    have hs_last_k1 : s_last = k + 1 := by omega
    have hdk1_0 : (depths u_last)[0]'(by
        rw [length_depths]; have := u_last.one_le_length_leaves; omega) = 1 := by
      have : k + 1 - s_last = 0 := by omega
      simpa only [this] using hdk1_rel
    obtain ⟨R_y, hu_last_br⟩ := eq_branch_leaf_right_of_first_depth_one hdk1_0
    have hly : u_last.leaves[0]'(by have := u_last.one_le_length_leaves; omega) = y := by
      have hq := leaves_getElem_of_cutAtDepth hsplit_last (j := 0)
        (by have := u_last.one_le_length_leaves; omega)
      change T.leaves[s_last + 0]? = some (u_last.leaves[0]'(by
        have := u_last.one_le_length_leaves; omega)) at hq
      rw [Nat.add_zero, hs_last_k1, hT_leaves] at hq
      have hWk1 : W[k + 1]? = some y := by
        rw [show W = (A ++ B) ++ [x, y] ++ C by simp [W, List.append_assoc],
          List.append_assoc, List.getElem?_append_right (by simp [k])]
        have : k + 1 - (A ++ B).length = 1 := by simp [k]
        rw [this]; rfl
      rw [hWk1] at hq; exact (Option.some.inj hq).symm
    have hu_y : u_last = .branch (.leaf y) R_y := by rwa [hly] at hu_last_br
    -- `U_init ≠ []`, split as `U_pre ++ [u_x]`
    have hUinit_ne : U_init ≠ [] := by
      intro hnil
      rw [hnil, List.map_nil, List.flatten_nil, List.length_nil, add_zero] at hs_last_eq
      omega
    set U_pre := U_init.dropLast
    set u_x := U_init.getLast hUinit_ne
    have hUinit_split : U_init = U_pre ++ [u_x] := (List.dropLast_append_getLast hUinit_ne).symm
    have hU_split2 : U = U_pre ++ [u_x, u_last] := by
      rw [hU_split, hUinit_split, List.append_assoc]; rfl
    have hsplit_ux : (cutAtDepth d' T).leafDepths =
        (ldP ++ U_pre.map (·, d')) ++ (u_x, d') :: ((u_last, d') :: ldQ) := by
      rw [hld_U, hU_split2]; simp [List.map_append, List.append_assoc]
    set s_x := (flatLeaves (ldP ++ U_pre.map (·, d'))).length
    have hux_end : s_x + u_x.leaves.length = k + 1 := by
      have h1 : s_last = s_x + u_x.leaves.length := by
        rw [hs_last_eq, hUinit_split, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, List.length_append]
        simp [s_x, sP, flatLeaves_append, flatLeaves_map_pair, Nat.add_assoc]
      omega
    have hux_len_pos := u_x.one_le_length_leaves
    have hdk_ux : (depths u_x)[u_x.leaves.length - 1]'(by rw [length_depths]; omega) = 1 := by
      have hq := depths_getElem_of_cutAtDepth hsplit_ux (j := u_x.leaves.length - 1) (by omega)
      have hidx : s_x + (u_x.leaves.length - 1) = k := by omega
      rw [hidx, hdk] at hq
      have := Option.some.inj hq; omega
    obtain ⟨L_x, hux_br⟩ := eq_branch_left_leaf_of_last_depth_one hdk_ux
    have hlx : u_x.leaves[u_x.leaves.length - 1]'(by omega) = x := by
      have hq := leaves_getElem_of_cutAtDepth hsplit_ux (j := u_x.leaves.length - 1) (by omega)
      have hidx : s_x + (u_x.leaves.length - 1) = k := by omega
      rw [hidx, hT_leaves] at hq
      have hWk : W[k]? = some x := by
        rw [show W = (A ++ B) ++ [x, y] ++ C by simp [W, List.append_assoc],
          List.append_assoc, List.getElem?_append_right (by simp [k])]
        simp [k]
      rw [hWk] at hq; exact (Option.some.inj hq).symm
    have hu_x : u_x = .branch L_x (.leaf x) := by rwa [hlx] at hux_br
    -- Decompose `hU_flat` into `U_pre ++ [L_x]` = `X ++ B` and `R_y.leaves = Y_C`
    have hL_flat : (U.map CodeTree.leaves).flatten =
        ((U_pre.map CodeTree.leaves).flatten ++ L_x.leaves ++ [x, y]) ++ R_y.leaves := by
      rw [hU_split2, List.map_append, List.flatten_append, List.map_cons, List.map_singleton,
        List.flatten_cons, List.flatten_singleton, hu_x, hu_y]
      simp [List.append_assoc]
    have hlen_l : ((U_pre.map CodeTree.leaves).flatten ++ L_x.leaves ++ [x, y]).length =
        (X ++ B ++ [x, y]).length := by
      have h2 : s_x = sP + (U_pre.map CodeTree.leaves).flatten.length := by
        simp [s_x, sP, flatLeaves_append, flatLeaves_map_pair]
      rw [hu_x, CodeTree.leaves_branch, CodeTree.leaves_leaf, List.length_append,
        List.length_singleton] at hux_end
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hsplit_eq : ((U_pre.map CodeTree.leaves).flatten ++ L_x.leaves ++ [x, y]) ++ R_y.leaves =
        (X ++ B ++ [x, y]) ++ Y_C := hL_flat.symm.trans hU_flat
    have hpair_inj := List.append_inj hsplit_eq hlen_l
    have hRy_eq : R_y.leaves = Y_C := hpair_inj.2
    have hpre_Lx_flat : (U_pre.map CodeTree.leaves).flatten ++ L_x.leaves = X ++ B :=
      List.append_cancel_right hpair_inj.1
    have hU_wpl : (U.map (CodeTree.weightedPathLength id)).sum =
        (U_pre.map (CodeTree.weightedPathLength id)).sum +
          (CodeTree.branch L_x R_y).weightedPathLength id + z := by
      rw [hU_split2, List.map_append, List.sum_append, List.map_cons, List.map_singleton,
        List.sum_cons, List.sum_singleton, hu_x, hu_y]
      simp only [CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
        CodeTree.weight_leaf, zero_add, add_zero, id_eq, z]
      ac_rfl
    by_cases hLT1 : sP = A.length
    · -- Left-Type 1 (`X = []`)
      have hX_nil : X = [] := List.length_eq_zero_iff.mp (by omega)
      refine hfinish (.leaf z :: U_pre ++ [.branch L_x R_y])
        (by rw [hU_split2]; simp) ?_ ?_
      · simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
          List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
          List.nil_append, CodeTree.leaves_leaf, CodeTree.leaves_branch, hRy_eq]
        calc z :: ((U_pre.map CodeTree.leaves).flatten ++ (L_x.leaves ++ Y_C))
            = [z] ++ (((U_pre.map CodeTree.leaves).flatten ++ L_x.leaves) ++ Y_C) := by
              simp [List.append_assoc]
          _ = X ++ [z] ++ B ++ Y_C := by rw [hpre_Lx_flat, hX_nil]; simp
      · rw [hU_wpl]
        simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
          List.sum_cons, List.sum_append, List.sum_nil, CodeTree.weightedPathLength_leaf,
          zero_add, add_zero]
        exact le_rfl
    · -- Left-Type 2 (`sP < A.length`, so `X ≠ []`)
      have hX_ne : X ≠ [] := List.ne_nil_of_length_pos (by omega)
      cases hUpre : U_pre with
      | cons u₀ U_mid =>
        -- Left-Type 2a (`U_pre = u₀ :: U_mid`)
        have hu₀_mem : u₀ ∈ U := by rw [hU_split2, hUpre]; simp
        have hu₀_eq_u₁ : u₀ = u₁.1 := by
          have h1 : (u₀, d') :: (U_mid ++ [u_x, u_last]).map (·, d') = u₁ :: rest := by
            have h2 : U.map (·, d') = u₁ :: rest := hU.symm.trans hmid_eq₁
            rwa [hU_split2, hUpre, List.cons_append, List.map_cons] at h2
          exact congrArg Prod.fst (List.cons.inj h1).1
        have hX_lt : X.length < u₀.leaves.length := by rw [hu₀_eq_u₁]; omega
        have hflat_pre : u₀.leaves ++ ((U_mid ++ [L_x]).map CodeTree.leaves).flatten = X ++ B := by
          rw [hUpre] at hpre_Lx_flat
          simpa [List.map_append, List.flatten_append, List.append_assoc] using hpre_Lx_flat
        obtain ⟨u_L, u_R, hLR_flat, hLR_wpl⟩ :=
          hsplit_head u₀ (U_mid ++ [L_x]) B hu₀_mem hflat_pre hX_ne hX_lt
        refine hfinish (u_L :: u_R :: U_mid ++ [.branch L_x R_y])
          (by rw [hU_split2, hUpre]; simp) ?_ ?_
        · simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
            List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
            CodeTree.leaves_branch, hRy_eq]
          simp only [List.map_append, List.flatten_append, List.map_singleton,
            List.flatten_singleton] at hLR_flat
          calc u_L.leaves ++ (u_R.leaves ++ ((U_mid.map CodeTree.leaves).flatten ++
                  (L_x.leaves ++ Y_C)))
              = (u_L.leaves ++ u_R.leaves ++ ((U_mid.map CodeTree.leaves).flatten ++ L_x.leaves)) ++
                  Y_C := by simp only [List.append_assoc]
            _ = (X ++ [z] ++ B) ++ Y_C := by rw [hLR_flat]
        · rw [hU_wpl, hUpre]
          simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
            List.sum_cons, List.sum_append, List.sum_nil, add_zero]
          calc u_L.weightedPathLength id + (u_R.weightedPathLength id +
                  ((U_mid.map (CodeTree.weightedPathLength id)).sum +
                    (CodeTree.branch L_x R_y).weightedPathLength id)) + z
              = (u_L.weightedPathLength id + u_R.weightedPathLength id) +
                  (U_mid.map (CodeTree.weightedPathLength id)).sum +
                  (CodeTree.branch L_x R_y).weightedPathLength id + z := by ac_rfl
            _ ≤ u₀.weightedPathLength id +
                  (U_mid.map (CodeTree.weightedPathLength id)).sum +
                  (CodeTree.branch L_x R_y).weightedPathLength id + z :=
                add_le_add (add_le_add (add_le_add hLR_wpl le_rfl) le_rfl) le_rfl
            _ = (u₀.weightedPathLength id +
                  (U_mid.map (CodeTree.weightedPathLength id)).sum) +
                  (CodeTree.branch L_x R_y).weightedPathLength id + z := by ac_rfl
      | nil =>
        -- Left-Type 2b (`U = [branch L_x (leaf x), branch (leaf y) R_y]`, `L_x.leaves = X ++ B`)
        have hLx_flat : L_x.leaves = X ++ B := by simpa [hUpre] using hpre_Lx_flat
        have hLx_nn : ∀ a ∈ L_x.leaves, 0 ≤ a := by
          intro a ha
          have hux_mem : u_x ∈ U := by rw [hU_split2, hUpre]; simp
          exact hU_nn u_x hux_mem a
            (by rw [hu_x, CodeTree.leaves_branch]; exact List.mem_append_left _ ha)
        have hX_nn : ∀ a ∈ X, 0 ≤ a := fun a ha => hLx_nn a (hLx_flat ▸ List.mem_append_left _ ha)
        have hz_le_Xsum : z ≤ X.sum :=
          (hz_X hX_ne).trans (le_sum_of_mem_nonneg hX_nn (List.getLast_mem hX_ne))
        cases hB_nil : B with
        | nil =>
          have hLx_X : L_x.leaves = X := by simpa [hB_nil] using hLx_flat
          have hz_le_Lx : z ≤ L_x.weight id := by
            rw [CodeTree.weight_eq_sum_leaves, List.map_id, hLx_X]; exact hz_le_Xsum
          refine hfinish [L_x, .branch (.leaf z) R_y] (by rw [hU_split2, hUpre]; rfl) ?_ ?_
          · simp [hLx_X, hRy_eq, hB_nil]
          · rw [hU_wpl, hUpre]
            simp only [List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons,
              add_zero, CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
              CodeTree.weight_leaf, id_eq]
            calc L_x.weightedPathLength id + (R_y.weightedPathLength id + (z + R_y.weight id)) + z
                = L_x.weightedPathLength id + R_y.weightedPathLength id +
                    (z + R_y.weight id) + z := by ac_rfl
              _ ≤ L_x.weightedPathLength id + R_y.weightedPathLength id +
                    (L_x.weight id + R_y.weight id) + z :=
                  add_le_add (add_le_add le_rfl (add_le_add hz_le_Lx le_rfl)) le_rfl
        | cons b bs =>
          have hB_ne : B ≠ [] := by rw [hB_nil]; exact List.cons_ne_nil _ _
          obtain ⟨L_L, L_R, hLL, hLR, hLwpl⟩ :=
            splitInsert_le L_x z hLx_flat hX_ne hB_ne hLx_nn (hz_X hX_ne)
          have hLR_wt : L_R.weight id ≤ L_x.weight id := by
            rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hLR, hLx_flat,
              List.map_id, List.map_id, List.sum_cons, List.sum_append]
            exact add_le_add hz_le_Xsum le_rfl
          refine hfinish [L_L, .branch L_R R_y] (by rw [hU_split2, hUpre]; rfl) ?_ ?_
          · simp [hLL, hLR, hRy_eq, List.append_assoc]
          · rw [hU_wpl, hUpre]
            simp only [List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons,
              add_zero, CodeTree.weightedPathLength_branch]
            calc L_L.weightedPathLength id + (L_R.weightedPathLength id +
                    R_y.weightedPathLength id + (L_R.weight id + R_y.weight id)) + z
                = (L_L.weightedPathLength id + L_R.weightedPathLength id) +
                    R_y.weightedPathLength id + (L_R.weight id + R_y.weight id) + z := by ac_rfl
              _ ≤ L_x.weightedPathLength id + R_y.weightedPathLength id +
                    (L_x.weight id + R_y.weight id) + z :=
                  add_le_add (add_le_add (add_le_add hLwpl le_rfl)
                    (add_le_add hLR_wt le_rfl)) le_rfl

/-! ## Theorem B: Depth bounds on `W'` and lifting `T'` back to `W` -/

private theorem split_last_leaf {α : Type*} :
    ∀ (L : List (CodeTree α)), (∃ a, CodeTree.leaf a ∈ L) →
      ∃ L₁ a L₂, L = L₁ ++ .leaf a :: L₂ ∧ ∀ u ∈ L₂, ∃ l r, u = .branch l r
  | [], ⟨_, h⟩ => nomatch h
  | u :: us, h => by
    by_cases hex : ∃ a, CodeTree.leaf a ∈ us
    · obtain ⟨L₁, a, L₂, hEq, hbr⟩ := split_last_leaf us hex
      exact ⟨u :: L₁, a, L₂, by simp [hEq], hbr⟩
    · cases u with
      | branch l r =>
        obtain ⟨a, ha⟩ := h
        rcases List.mem_cons.mp ha with h0 | ha'
        · exact nomatch h0
        · exact absurd ⟨a, ha'⟩ hex
      | leaf a =>
        refine ⟨[], a, us, rfl, ?_⟩
        intro v hv
        cases v with
        | leaf b => exact absurd ⟨b, hv⟩ hex
        | branch l r => exact ⟨l, r, rfl⟩

private theorem eq_branch_leaf_right_of_nonlast_depth_one {α : Type*} {u : CodeTree α} {j : ℕ}
    (hj : j + 1 < u.leaves.length)
    (hd : (depths u)[j]'(by rw [length_depths]; omega) = 1) :
    j = 0 ∧ ∃ r : CodeTree α,
      u = .branch (.leaf (u.leaves[0]'(by omega))) r := by
  cases u with
  | leaf _ => simp at hj
  | branch l r =>
    have h1l := l.one_le_length_leaves
    have hlen_l : ((depths l).map (· + 1)).length = l.leaves.length := by
      rw [List.length_map, length_depths]
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    by_cases hlt : j < l.leaves.length
    · have hdl : (depths l)[j]'(by rw [length_depths]; exact hlt) = 0 := by
        have hq : (depths (.branch l r))[j]? =
            some ((depths l)[j]'(by rw [length_depths]; exact hlt) + 1) := by
          rw [depths_branch, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega), List.getElem_map]
        rw [List.getElem?_eq_getElem (by rw [length_depths, hlen_br]; omega), hd] at hq
        have := Option.some.inj hq; omega
      obtain ⟨hl, hj0⟩ := eq_leaf_of_depth_zero hlt hdl
      subst hj0
      cases l with
      | branch _ _ => simp at hl
      | leaf a => exact ⟨rfl, r, rfl⟩
    · have h2r : 2 ≤ r.leaves.length := by omega
      have hpos := pos_of_mem_depths_of_two_le h2r
        (List.getElem_mem (l := depths r) (n := j - l.leaves.length)
          (by rw [length_depths]; omega))
      have hq : (depths (.branch l r))[j]? =
          some ((depths r)[j - l.leaves.length]'(by rw [length_depths]; omega) + 1) := by
        rw [depths_branch, List.getElem?_append_right (by omega), hlen_l,
          List.getElem?_eq_getElem (by rw [List.length_map, length_depths]; omega),
          List.getElem_map]
      rw [List.getElem?_eq_getElem (by rw [length_depths, hlen_br]; omega), hd] at hq
      have := Option.some.inj hq; omega

/-- **Part B1**: in an optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`, every leaf
in `B` has depth `≥ d_z` (the depth of `x + y`). -/
private theorem depth_le_of_optimal_W' {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {A B C : List β} {x y : β} {T' : CodeTree β}
    (hopt : IsAlphabeticOptimal id (A ++ [x + y] ++ B ++ C) T')
    (hnn : ∀ a ∈ A ++ [x + y] ++ B ++ C, 0 ≤ a)
    (hA : ∀ ha : A ≠ [], x + y ≤ A.getLast ha)
    (hB : ∀ b ∈ B, b < x + y) :
    let dz := (depths T')[A.length]'(by rw [length_depths, hopt.1]; simp)
    ∀ p (hp : p < (depths T').length),
      A.length < p → p ≤ A.length + B.length → dz ≤ (depths T')[p]'hp := by
  dsimp only
  set W' := A ++ [x + y] ++ B ++ C
  set z := x + y
  have hT_leaves : T'.leaves = W' := hopt.1
  have hW'_len : W'.length = A.length + 1 + B.length + C.length := by simp [W']; omega
  have hT_dlen : (depths T').length = W'.length := by rw [length_depths, hT_leaves]
  have ha_lt : A.length < (depths T').length := by omega
  set dz := (depths T')[A.length]'ha_lt
  by_contra hnot
  push Not at hnot
  have hex : ∃ n : ℕ, n < B.length ∧
      ∃ hlt : A.length + 1 + n < (depths T').length,
        (depths T')[A.length + 1 + n]'hlt < dz := by
    obtain ⟨p, hp, hlo, hhi, hlt⟩ := hnot
    refine ⟨p - (A.length + 1), by omega, by omega, ?_⟩
    convert hlt using 2; omega
  let n₀ := Nat.find hex
  have hn₀ := Nat.find_spec hex
  set p := A.length + 1 + n₀
  have hp_lt : p < (depths T').length := hn₀.2.1
  set d := (depths T')[p]'hp_lt
  have hd_lt : d < dz := hn₀.2.2
  have hp_lo : A.length < p := by omega
  have hp_hi : p ≤ A.length + B.length := by have := hn₀.1; omega
  have hp_W' : p < W'.length := by omega
  have hge_before : ∀ q (hq : q < (depths T').length), A.length ≤ q → q < p →
      dz ≤ (depths T')[q]'hq := by
    intro q hq hlo hlt
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · by_contra hq_lt
      push Not at hq_lt
      have hlt_n₀ : q - (A.length + 1) < n₀ := by omega
      apply Nat.find_min hex hlt_n₀
      refine ⟨by omega, by omega, ?_⟩
      convert hq_lt using 2; omega
  have hge_range : ∀ q (hq : q < (depths T').length), A.length ≤ q → q ≤ p →
      d ≤ (depths T')[q]'hq := by
    intro q hq hlo hhi
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le hd_lt (hge_before q hq hlo hlt))
  -- Slice `cutAtDepth d T'` on `[A.length, p]`
  obtain ⟨ldP, mid, ldQ, hld, hmid_ne, hall_d, ⟨u₁, rest, hmid_eq₁, hlo₁, hlo₂⟩,
      ⟨init, u₂, hmid_eq₂, hhi₁, hhi₂⟩⟩ :=
    cutAtDepth_sliceRange_uniform d T' (le_of_lt hp_lo) (by rw [hT_leaves]; omega) hge_range
  have hu₁_d : u₁.2 = d := hall_d u₁ (hmid_eq₁ ▸ List.mem_cons_self)
  have hu₂_d : u₂.2 = d := hall_d u₂ (hmid_eq₂ ▸ List.mem_append_right _ List.mem_cons_self)
  -- `u₂` covers `p`, which has depth `d`, so `u₂.1 = .leaf W'[p]`
  have hu₂_leaf : u₂.1 = .leaf (W'[p]'hp_W') ∧ (flatLeaves (ldP ++ init)).length = p := by
    refine cutAtDepth_leaf_of_depth_eq (d := d) (post := ldQ)
      (by rw [hld, hmid_eq₂, show u₂ = (u₂.1, d) from Prod.ext rfl hu₂_d]; simp [List.append_assoc])
      hhi₁ ?_ (List.getElem?_eq_getElem hp_lt) (by rw [hT_leaves, List.getElem?_eq_getElem hp_W'])
    rw [hmid_eq₂, flatLeaves_append, flatLeaves_append, flatLeaves_cons, flatLeaves_nil,
      List.append_nil, List.length_append, List.length_append] at hhi₂
    simp only [flatLeaves_append, List.length_append]
    omega
  -- Since `A.length < p` and `(flatLeaves (ldP ++ init)).length = p`, `init ≠ []`
  have hinit_ne : init ≠ [] := by
    intro hnil
    have hlen_p : (flatLeaves ldP).length = p := by simpa [hnil] using hu₂_leaf.2
    omega
  set inner := init.tail
  have hinit_split : init = u₁ :: inner := by
    have h1 : u₁ :: rest = init ++ [u₂] := hmid_eq₁.symm.trans hmid_eq₂
    rcases List.exists_cons_of_ne_nil hinit_ne with ⟨a, as, hEq⟩
    rw [hEq, List.cons_append, List.cons.injEq] at h1
    simp [inner, hEq, h1.1]
  have hmid_split : mid = u₁ :: inner ++ [u₂] := by
    rw [hmid_eq₂, hinit_split, List.cons_append]
  -- Every block in `inner` has depth `d` and is a `.branch`
  have hinner_d : ∀ q ∈ inner, q.2 = d := fun q hq =>
    hall_d q (by rw [hmid_split]; simp [hq])
  obtain ⟨U_in, hU_in⟩ := exists_map_pair_of_snd_eq inner d hinner_d
  have hinner_br : ∀ u ∈ U_in, ∃ l r, u = .branch l r := by
    intro u hu
    rcases List.append_of_mem hu with ⟨U₁, U₂, rfl⟩
    have hsplit : (cutAtDepth d T').leafDepths =
        (ldP ++ u₁ :: U₁.map (·, d)) ++ (u, d) :: (U₂.map (·, d) ++ u₂ :: ldQ) := by
      rw [hld, hmid_split, hU_in]; simp [List.map_append, List.append_assoc]
    refine isBranch_of_cutAtDepth_gt hsplit ?_
    intro j hj
    set pos := (flatLeaves (ldP ++ u₁ :: U₁.map (·, d))).length + j
    have hpos_gt : A.length < pos := by
      simp only [pos, flatLeaves_append, flatLeaves_cons, List.length_append]
      omega
    have hpos_lt : pos < p := by
      have hlen_p := hu₂_leaf.2
      rw [hinit_split, hU_in] at hlen_p
      simp only [pos, flatLeaves_append, flatLeaves_cons, List.map_append, List.map_cons,
        List.length_append] at hlen_p ⊢
      omega
    exact lt_of_lt_of_le hd_lt (hge_before pos _ (le_of_lt hpos_gt) hpos_lt)
  obtain ⟨ps, hps⟩ := exists_branch_pairs hinner_br
  -- `W'[p] < z`
  have hWp_lt : W'[p]'hp_W' < z := by
    have hmem : W'[p]'hp_W' = B[p - (A.length + 1)]'(by omega) := by
      have hq : W'[p]? = some (B[p - (A.length + 1)]'(by omega)) := by
        rw [show W' = (A ++ [z]) ++ (B ++ C) by simp [W', z, List.append_assoc],
          List.getElem?_append_right (by simp; omega),
          show (A ++ [z]).length = A.length + 1 by simp,
          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      rw [List.getElem?_eq_getElem hp_W'] at hq
      exact Option.some.inj hq
    rw [hmem]; exact hB _ (List.getElem_mem _)
  -- `u₁` covers `A.length` which has depth `dz > d`, so `u₁ = (.branch L R, d)`
  cases u₁ with
  | mk u₁t u₁d =>
    dsimp only at hu₁_d hlo₂
    subst hu₁_d
    have hsplit_u₁ : (cutAtDepth d T').leafDepths = ldP ++ (u₁t, d) :: (rest ++ ldQ) := by
      rw [hld, hmid_eq₁]; simp [List.append_assoc]
    set s₁ := (flatLeaves ldP).length
    have ha_rel : A.length - s₁ < u₁t.leaves.length := by omega
    have hda_rel : (depths u₁t)[A.length - s₁]'(by rw [length_depths]; exact ha_rel) = dz - d := by
      have hq := depths_getElem_of_cutAtDepth hsplit_u₁ ha_rel
      have hidx : s₁ + (A.length - s₁) = A.length := by omega
      rw [hidx, List.getElem?_eq_getElem ha_lt] at hq
      have := Option.some.inj hq; omega
    cases u₁t with
    | leaf _ =>
      simp only [depths, CodeTree.leafDepths, List.map_singleton, List.getElem_singleton] at hda_rel
      omega
    | branch L R =>
      have hld_fmt : (cutAtDepth d T').leafDepths =
          ldP ++ ((CodeTree.branch L R ::
            ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
            [CodeTree.leaf (W'[p]'hp_W')]).map (·, d)) ++ ldQ := by
        have hu₂_eq : u₂ = (.leaf (W'[p]'hp_W'), d) := Prod.ext hu₂_leaf.1 hu₂_d
        rw [hld, hmid_split, hU_in, hps, hu₂_eq]
        simp [List.map_append, List.map_cons, List.append_assoc]
      have hW'_a : W'[A.length]? = some z := by
        rw [show W' = A ++ ([z] ++ B ++ C) by simp [W', z, List.append_assoc],
          List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have hL_nn : ∀ a ∈ L.leaves, 0 ≤ a := by
        intro a ha
        have ha_W' : a ∈ W' := by
          rw [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth d T', hsplit_u₁,
            flatLeaves_append, flatLeaves_cons]
          exact List.mem_append_right _ (List.mem_append_left _
            (by rw [CodeTree.leaves_branch]; exact List.mem_append_left _ ha))
        exact hnn a ha_W'
      have hR_nn : ∀ a ∈ R.leaves, 0 ≤ a := by
        intro a ha
        have ha_W' : a ∈ W' := by
          rw [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth d T', hsplit_u₁,
            flatLeaves_append, flatLeaves_cons]
          exact List.mem_append_right _ (List.mem_append_left _
            (by rw [CodeTree.leaves_branch]; exact List.mem_append_right _ ha))
        exact hnn a ha_W'
      refine shiftLeft_contradiction hopt hld_fmt ?_
      by_cases hinL : A.length - s₁ < L.leaves.length
      · left
        have hz_L : L.leaves[A.length - s₁]'hinL = z := by
          have hq := leaves_getElem_of_cutAtDepth hsplit_u₁ ha_rel
          have hidx : s₁ + (A.length - s₁) = A.length := by omega
          rw [hidx, hT_leaves, hW'_a] at hq
          have hval := Option.some.inj hq
          simpa [CodeTree.leaves_branch, List.getElem_append_left hinL] using hval.symm
        have hz_le_L : z ≤ L.weight id := by
          rw [CodeTree.weight_eq_sum_leaves, List.map_id]
          exact le_sum_of_mem_nonneg hL_nn (hz_L ▸ List.getElem_mem hinL)
        simpa [CodeTree.weight_leaf] using lt_of_lt_of_le hWp_lt hz_le_L
      · cases hR : R with
        | branch P_L P_R =>
          right
          refine ⟨P_L, P_R, rfl, ?_⟩
          have hidxR :
              A.length - s₁ - L.leaves.length < (CodeTree.branch P_L P_R).leaves.length := by
            rw [CodeTree.leaves_branch, hR, List.length_append] at ha_rel; omega
          have hz_R :
              (CodeTree.branch P_L P_R).leaves[A.length - s₁ - L.leaves.length]'hidxR = z := by
            have hq := leaves_getElem_of_cutAtDepth hsplit_u₁ ha_rel
            have hidx : s₁ + (A.length - s₁) = A.length := by omega
            rw [hidx, hT_leaves, hW'_a] at hq
            have hval : (CodeTree.branch L R).leaves[A.length - s₁]'ha_rel = z :=
              (Option.some.inj hq).symm
            have hlen_LR :
                (CodeTree.branch L R).leaves.length = L.leaves.length + R.leaves.length := by
              rw [CodeTree.leaves_branch, List.length_append]
            have h1 : (CodeTree.branch L R).leaves[A.length - s₁]'ha_rel =
                R.leaves[A.length - s₁ - L.leaves.length]'(by omega) := by
              have hq' : (CodeTree.branch L R).leaves[A.length - s₁]? =
                  some (R.leaves[A.length - s₁ - L.leaves.length]'(by omega)) := by
                rw [CodeTree.leaves_branch, List.getElem?_append_right (by omega),
                  List.getElem?_eq_getElem (by omega)]
              rw [List.getElem?_eq_getElem ha_rel] at hq'
              exact Option.some.inj hq'
            rw [h1] at hval
            simpa only [hR] using hval
          have hz_le_R : z ≤ (CodeTree.branch P_L P_R).weight id := by
            rw [CodeTree.weight_eq_sum_leaves, List.map_id]
            exact le_sum_of_mem_nonneg (hR ▸ hR_nn) (hz_R ▸ List.getElem_mem hidxR)
          simpa [CodeTree.weight_leaf] using lt_of_lt_of_le hWp_lt hz_le_R
        | leaf r_val =>
          left
          have h1L := L.one_le_length_leaves
          rw [CodeTree.leaves_branch, hR, CodeTree.leaves_leaf, List.length_append,
            List.length_singleton] at ha_rel
          have hA_eq : s₁ + L.leaves.length = A.length := by omega
          have hAne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlast_L : L.leaves[L.leaves.length - 1]'(by omega) = A.getLast hAne := by
            have hq := leaves_getElem_of_cutAtDepth hsplit_u₁ (j := L.leaves.length - 1)
              (by rw [CodeTree.leaves_branch, List.length_append]; omega)
            have hidx : s₁ + (L.leaves.length - 1) = A.length - 1 := by omega
            rw [hidx, hT_leaves] at hq
            have hWA : W'[A.length - 1]? = some (A.getLast hAne) := by
              rw [show W' = A ++ ([z] ++ B ++ C) by simp [W', z, List.append_assoc],
                List.getElem?_append_left (by omega),
                List.getElem?_eq_getElem (by omega), List.getLast_eq_getElem]
            rw [hWA] at hq
            have hval := Option.some.inj hq
            have hLlt : L.leaves.length - 1 < L.leaves.length := by omega
            simpa [CodeTree.leaves_branch, List.getElem_append_left hLlt] using hval.symm
          have hz_le_L : z ≤ L.weight id := by
            rw [CodeTree.weight_eq_sum_leaves, List.map_id]
            exact (hA hAne).trans
              (le_sum_of_mem_nonneg hL_nn (hlast_L ▸ List.getElem_mem (by omega)))
          simpa [CodeTree.weight_leaf] using lt_of_lt_of_le hWp_lt hz_le_L

/-- **Part B2**: in an optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`, every leaf
in `B` has depth `≤ d_z + 1`. -/
private theorem depth_le_succ_of_optimal_W' {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {A B C : List β} {x y : β} {T' : CodeTree β}
    (hopt : IsAlphabeticOptimal id (A ++ [x + y] ++ B ++ C) T')
    (hnn : ∀ a ∈ A ++ [x + y] ++ B ++ C, 0 ≤ a)
    (h2dec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
      (A ++ B ++ [x, y])[i + 2]'hi < (A ++ B ++ [x, y])[i]'(by omega))
    (hC : ∀ c cs, C = c :: cs → x ≤ c)
    (hA : ∀ ha : A ≠ [], x + y ≤ A.getLast ha)
    (hB : ∀ b ∈ B, b < x + y) :
    let dz := (depths T')[A.length]'(by rw [length_depths, hopt.1]; simp)
    ∀ p (hp : p < (depths T').length),
      A.length < p → p ≤ A.length + B.length → (depths T')[p]'hp ≤ dz + 1 := by
  dsimp only
  set W' := A ++ [x + y] ++ B ++ C
  set z := x + y
  have hT_leaves : T'.leaves = W' := hopt.1
  have hW'_len : W'.length = A.length + 1 + B.length + C.length := by simp [W']; omega
  have hT_dlen : (depths T').length = W'.length := by rw [length_depths, hT_leaves]
  have ha_lt : A.length < (depths T').length := by omega
  set dz := (depths T')[A.length]'ha_lt
  have hB1 := depth_le_of_optimal_W' hopt hnn hA hB
  intro p hp hp_lo hp_hi
  by_contra hnot
  have hdp_ge : dz + 2 ≤ (depths T')[p]'hp := by omega
  -- Every index in `[A.length, p]` has depth `≥ dz`
  have hge_range : ∀ q (hq : q < (depths T').length), A.length ≤ q → q ≤ p →
      dz ≤ (depths T')[q]'hq := by
    intro q hq hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · exact hB1 q hq hgt (hhi.trans hp_hi)
  -- Slice `cutAtDepth dz T'` on `[A.length, p]`
  obtain ⟨ldP, mid, ldQ, hld, hmid_ne, hall_d, ⟨u₁, rest, hmid_eq₁, hlo₁, hlo₂⟩,
      ⟨init, u₂, hmid_eq₂, hhi₁, hhi₂⟩⟩ :=
    cutAtDepth_sliceRange_uniform dz T' (le_of_lt hp_lo) (by rw [hT_leaves]; omega) hge_range
  have hu₁_d : u₁.2 = dz := hall_d u₁ (hmid_eq₁ ▸ List.mem_cons_self)
  have hu₂_d : u₂.2 = dz := hall_d u₂ (hmid_eq₂ ▸ List.mem_append_right _ List.mem_cons_self)
  -- `u₁` is `.leaf z` at position `A.length`
  have hu₁_leaf : u₁.1 = .leaf z ∧ (flatLeaves ldP).length = A.length :=
    cutAtDepth_leaf_of_depth_eq (d := dz) (post := rest ++ ldQ)
      (by
        rw [hld, hmid_eq₁, show u₁ = (u₁.1, dz) from Prod.ext rfl hu₁_d]
        simp [List.append_assoc])
      hlo₁ hlo₂ (List.getElem?_eq_getElem ha_lt) (by
        rw [hT_leaves, show W' = A ++ ([z] ++ B ++ C) by simp [W', z, List.append_assoc],
          List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)
  -- Since `A.length < p`, `init ≠ []` and starts with `u₁ = (.leaf z, dz)`
  have hinit_ne : init ≠ [] := by
    intro hnil
    rw [hmid_eq₂, hnil, List.nil_append] at hmid_eq₁
    have hu₁_eq_u₂ : u₁ = u₂ := (List.cons.inj hmid_eq₁).1.symm
    have hlen : (flatLeaves (ldP ++ mid)).length = A.length + 1 := by
      rw [hmid_eq₂, hnil, List.nil_append, flatLeaves_append, flatLeaves_cons, flatLeaves_nil,
        List.append_nil, List.length_append, ← hu₁_eq_u₂, hu₁_leaf.1, CodeTree.leaves_leaf,
        List.length_singleton, hu₁_leaf.2]
    omega
  have hinit_d : ∀ q ∈ init, q.2 = dz := fun q hq =>
    hall_d q (hmid_eq₂ ▸ List.mem_append_left _ hq)
  obtain ⟨U_init, hU_init⟩ := exists_map_pair_of_snd_eq init dz hinit_d
  have hleaf_mem : CodeTree.leaf z ∈ U_init := by
    have h1 : u₁ :: rest = U_init.map (·, dz) ++ [u₂] := by
      rw [← hU_init]; exact hmid_eq₁.symm.trans hmid_eq₂
    cases hU : U_init with
    | nil =>
      rw [hU, List.map_nil] at hU_init; exact absurd hU_init hinit_ne
    | cons u₀ us =>
      rw [hU, List.map_cons, List.cons_append, List.cons.injEq] at h1
      have : u₀ = .leaf z := by
        have := congrArg Prod.fst h1.1.symm; dsimp only at this; rw [this, hu₁_leaf.1]
      rw [this]; exact List.mem_cons_self
  -- Split `U_init` at its rightmost `.leaf v`
  obtain ⟨U₁, v, U₂, hU_split, hU₂_br⟩ := split_last_leaf U_init ⟨z, hleaf_mem⟩
  obtain ⟨ps, hps⟩ := exists_branch_pairs hU₂_br
  -- `v ≤ z` since `v` is at index `q_v ∈ [A.length, p - 1] ⊆ [A.length, A.length + B.length]`
  have hv_le_z : v ≤ z := by
    have hsplit_v : (cutAtDepth dz T').leafDepths =
        (ldP ++ U₁.map (·, dz)) ++ (.leaf v, dz) :: (U₂.map (·, dz) ++ u₂ :: ldQ) := by
      rw [hld, hmid_eq₂, hU_init, hU_split]
      simp [List.map_append, List.map_cons, List.append_assoc]
    set qv := (flatLeaves (ldP ++ U₁.map (·, dz))).length
    have hqv_lo : A.length ≤ qv := by
      simp only [qv, flatLeaves_append, List.length_append, hu₁_leaf.2]; omega
    have hqv_lt : qv < p := by
      have hlen_init : (flatLeaves (ldP ++ init)).length ≤ p := hhi₁
      rw [hU_init, hU_split] at hlen_init
      simp only [qv, flatLeaves_append, List.map_append, List.map_cons, flatLeaves_cons,
        CodeTree.leaves_leaf, List.length_append, List.length_singleton] at hlen_init ⊢
      omega
    have hq := leaves_getElem_of_cutAtDepth hsplit_v (j := 0) (by simp)
    rw [Nat.add_zero, hT_leaves] at hq
    change W'[qv]? = some v at hq
    rcases eq_or_lt_of_le hqv_lo with heq | hgt
    · have hWa : W'[A.length]? = some z := by
        rw [show W' = A ++ ([z] ++ B ++ C) by simp [W', z, List.append_assoc],
          List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      rw [← heq, hWa] at hq
      have := Option.some.inj hq
      exact le_of_eq this.symm
    · have hWB : W'[qv]? = some (B[qv - (A.length + 1)]'(by omega)) := by
        rw [show W' = (A ++ [z]) ++ (B ++ C) by simp [W', z, List.append_assoc],
          List.getElem?_append_right (by simp; omega),
          show (A ++ [z]).length = A.length + 1 by simp,
          List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      rw [hWB] at hq
      have hval := Option.some.inj hq
      exact le_of_lt (hval ▸ hB _ (List.getElem_mem _))
  -- Inspect `u₂`: starts at `s₂ ≥ A.length + 1`, covers `p` at depth `≥ dz + 2`
  cases u₂ with
  | mk u₂t u₂d =>
    dsimp only at hu₂_d
    subst hu₂_d
    have hsplit_u₂ : (cutAtDepth dz T').leafDepths = (ldP ++ init) ++ (u₂t, dz) :: ldQ := by
      rw [hld, hmid_eq₂]; simp [List.append_assoc]
    set s₂ := (flatLeaves (ldP ++ init)).length
    have hs₂_ge : A.length + 1 ≤ s₂ := by
      have h1 : (flatLeaves init).length ≥ 1 := by
        rw [hU_init, hU_split, flatLeaves_map_pair, List.map_append, List.map_cons,
          List.flatten_append, List.flatten_cons, CodeTree.leaves_leaf, List.length_append,
          List.length_append, List.length_singleton]
        omega
      simp only [s₂, flatLeaves_append, List.length_append, hu₁_leaf.2]
      omega
    have hp_rel : p - s₂ < u₂t.leaves.length := by
      rw [hmid_eq₂, flatLeaves_append, flatLeaves_append, flatLeaves_cons, flatLeaves_nil,
        List.append_nil, List.length_append, List.length_append] at hhi₂
      dsimp only at hhi₂
      simp only [s₂, flatLeaves_append, List.length_append] at hhi₁ ⊢
      omega
    have hdp_rel : 2 ≤ (depths u₂t)[p - s₂]'(by rw [length_depths]; exact hp_rel) := by
      have hq := depths_getElem_of_cutAtDepth hsplit_u₂ hp_rel
      have hidx : s₂ + (p - s₂) = p := by omega
      rw [hidx, List.getElem?_eq_getElem hp] at hq
      have := Option.some.inj hq; omega
    cases u₂t with
    | leaf _ =>
      simp only [depths, CodeTree.leafDepths, List.map_singleton, List.getElem_singleton] at hdp_rel
      omega
    | branch L R =>
      -- Any pair `(W'[q], W'[q + 1])` with `A.length + 1 ≤ q`, `q ≤ A.length + B.length`,
      -- `q + 1 < W'.length` has `z < W'[q] + W'[q + 1]`.
      have hadj_gt : ∀ q (hq : q + 1 < W'.length), A.length + 1 ≤ q → q ≤ A.length + B.length →
          z < W'[q]'(by omega) + W'[q + 1]'hq := by
        intro q hq hlo hhi
        by_cases hlt_end : q < A.length + B.length
        · have hj : (A.length + (q - (A.length + 1))) + 1 < (A ++ B).length := by simp; omega
          have hsum := twoDec_adj_sum_gt (Q := A ++ B) (by simpa [List.append_assoc] using h2dec) hj
          have h0 : W'[q]'(by omega) = (A ++ B)[A.length + (q - (A.length + 1))]'(by omega) := by
            have h1 : W'[q]? = some (B[q - (A.length + 1)]'(by omega)) := by
              rw [show W' = (A ++ [z]) ++ (B ++ C) by simp [W', z, List.append_assoc],
                List.getElem?_append_right (by simp; omega),
                show (A ++ [z]).length = A.length + 1 by simp,
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            have h2 : (A ++ B)[A.length + (q - (A.length + 1))]? =
                some (B[q - (A.length + 1)]'(by omega)) := by
              rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
                List.getElem?_eq_getElem (by omega)]
            rw [List.getElem?_eq_getElem (by omega)] at h1 h2
            exact Option.some.inj (h1.trans h2.symm)
          have h1' : W'[q + 1]'hq = (A ++ B)[A.length + (q - (A.length + 1)) + 1]'hj := by
            have h1 : W'[q + 1]? = some (B[q - (A.length + 1) + 1]'(by omega)) := by
              rw [show W' = (A ++ [z]) ++ (B ++ C) by simp [W', z, List.append_assoc],
                List.getElem?_append_right (by simp; omega),
                show (A ++ [z]).length = A.length + 1 by simp,
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
              congr 2; omega
            have h2 : (A ++ B)[A.length + (q - (A.length + 1)) + 1]? =
                some (B[q - (A.length + 1) + 1]'(by omega)) := by
              rw [List.getElem?_append_right (by omega),
                List.getElem?_eq_getElem (by omega)]
              congr 2; omega
            rw [List.getElem?_eq_getElem hq] at h1
            rw [List.getElem?_eq_getElem hj] at h2
            exact Option.some.inj (h1.trans h2.symm)
          rw [h0, h1']; exact hsum
        · have hq_eq : q = A.length + B.length := by omega
          have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
          rcases List.exists_cons_of_ne_nil hC_ne with ⟨c, cs, hC_eq⟩
          have hx_le_c : x ≤ c := hC c cs hC_eq
          have hWq :
              W'[q]'(by omega) = (A ++ B ++ [x, y])[A.length + B.length - 1]'(by simp; omega) := by
            have h1 : W'[q]? = some (B[B.length - 1]'(by omega)) := by
              rw [show W' = (A ++ [z]) ++ (B ++ C) by simp [W', z, List.append_assoc],
                List.getElem?_append_right (by simp; omega),
                show (A ++ [z]).length = A.length + 1 by simp,
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
              congr 2; omega
            have h2 : (A ++ B ++ [x, y])[A.length + B.length - 1]? =
                some (B[B.length - 1]'(by omega)) := by
              rw [List.getElem?_append_left (by simp; omega),
                List.getElem?_append_right (by omega),
                List.getElem?_eq_getElem (by omega)]
              congr 2; omega
            rw [List.getElem?_eq_getElem (by omega)] at h1
            rw [List.getElem?_eq_getElem (by simp; omega)] at h2
            exact Option.some.inj (h1.trans h2.symm)
          have hWq1 : W'[q + 1]'hq = c := by
            have h1 : W'[q + 1]? = some c := by
              rw [show W' = (A ++ [z] ++ B) ++ C from rfl, hC_eq,
                List.getElem?_append_right (by simp; omega)]
              have : q + 1 - (A ++ [z] ++ B).length = 0 := by simp; omega
              rw [this]; rfl
            rw [List.getElem?_eq_getElem hq] at h1
            exact Option.some.inj h1
          have hy_lt : y < (A ++ B ++ [x, y])[A.length + B.length - 1]'(by simp; omega) := by
            have hdec := h2dec (A.length + B.length - 1) (by simp; omega)
            have hPy : (A ++ B ++ [x, y])[A.length + B.length - 1 + 2]'(by simp; omega) = y := by
              have h1 : (A ++ B ++ [x, y])[A.length + B.length - 1 + 2]? = some y := by
                rw [List.getElem?_append_right (by simp; omega)]
                have : A.length + B.length - 1 + 2 - (A ++ B).length = 1 := by simp; omega
                rw [this]; rfl
              rw [List.getElem?_eq_getElem (by simp; omega)] at h1
              exact Option.some.inj h1
            rwa [hPy] at hdec
          rw [hWq, hWq1]
          calc z = y + x := add_comm x y
            _ < (A ++ B ++ [x, y])[A.length + B.length - 1]'(by simp; omega) + c :=
              add_lt_add_of_lt_of_le hy_lt hx_le_c
      -- Helper: any subtree `S` at `sS ≥ A.length + 1` covering `p` with `2 ≤ S.leaves.length`
      -- satisfies `v < S.weight id`.
      have hsub_gt : ∀ (S : CodeTree β) (sS : ℕ),
          (∀ j (hj : j < S.leaves.length), W'[sS + j]? = some (S.leaves[j]'hj)) →
          A.length + 1 ≤ sS → sS ≤ p → p < sS + S.leaves.length → 2 ≤ S.leaves.length →
          v < S.weight id := by
        intro S sS hS_get hsS_lo hsS_le hsS_lt h2S
        have hS_nn : ∀ a ∈ S.leaves, 0 ≤ a := by
          intro a ha
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
          have hq := hS_get j hj
          have hlt_W : sS + j < W'.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hq
            exact nomatch hq
          rw [List.getElem?_eq_getElem hlt_W] at hq
          rw [← Option.some.inj hq]
          exact hnn _ (List.getElem_mem _)
        rw [CodeTree.weight_eq_sum_leaves, List.map_id]
        by_cases hp1_in : p + 1 < sS + S.leaves.length
        · have hj : (p - sS) + 1 < S.leaves.length := by omega
          have hsum := getElem_add_next_le_sum hS_nn hj
          have hp1_lt_W : p + 1 < W'.length := by
            have hq := hS_get ((p - sS) + 1) hj
            by_contra hge
            have hidx : sS + ((p - sS) + 1) = p + 1 := by omega
            rw [hidx, List.getElem?_eq_none (by omega)] at hq
            exact nomatch hq
          have h0 : S.leaves[p - sS]'(by omega) = W'[p]'(by omega) := by
            have hq := hS_get (p - sS) (by omega)
            have hidx : sS + (p - sS) = p := by omega
            rw [hidx, List.getElem?_eq_getElem (by omega)] at hq
            exact (Option.some.inj hq).symm
          have h1 : S.leaves[(p - sS) + 1]'hj = W'[p + 1]'hp1_lt_W := by
            have hq := hS_get ((p - sS) + 1) hj
            have hidx : sS + ((p - sS) + 1) = p + 1 := by omega
            rw [hidx, List.getElem?_eq_getElem hp1_lt_W] at hq
            exact (Option.some.inj hq).symm
          rw [h0, h1] at hsum
          exact lt_of_le_of_lt hv_le_z (hadj_gt p hp1_lt_W (by omega) hp_hi) |>.trans_le hsum
        · have hj : (p - 1 - sS) + 1 < S.leaves.length := by omega
          have hsum := getElem_add_next_le_sum hS_nn hj
          have h0 : S.leaves[p - 1 - sS]'(by omega) = W'[p - 1]'(by omega) := by
            have hq := hS_get (p - 1 - sS) (by omega)
            have hidx : sS + (p - 1 - sS) = p - 1 := by omega
            rw [hidx, List.getElem?_eq_getElem (by omega)] at hq
            exact (Option.some.inj hq).symm
          have h1 : S.leaves[(p - 1 - sS) + 1]'hj = W'[p]'(by omega) := by
            have hq := hS_get ((p - 1 - sS) + 1) hj
            have hidx : sS + ((p - 1 - sS) + 1) = p := by omega
            rw [hidx, List.getElem?_eq_getElem (by omega)] at hq
            exact (Option.some.inj hq).symm
          rw [h0, h1] at hsum
          have hp_sub : p - 1 + 1 = p := by omega
          have hgt := hadj_gt (p - 1) (by omega) (by omega) (by omega)
          have hgt' : z < W'[p - 1]'(by omega) + W'[p]'(by omega) := by
            simpa only [hp_sub] using hgt
          exact (lt_of_le_of_lt hv_le_z hgt').trans_le hsum
      -- Format `leafDepths` for `shiftRight_contradiction_of_deep_branch`
      have hld_fmt : (cutAtDepth dz T').leafDepths =
          (ldP ++ U₁.map (·, dz)) ++ ((CodeTree.leaf v ::
            ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
            [CodeTree.branch L R]).map (·, dz)) ++ ldQ := by
        rw [hld, hmid_eq₂, hU_init, hU_split, hps]
        simp [List.map_append, List.map_cons, List.append_assoc]
      exact shiftRight_contradiction_of_deep_branch hopt hld_fmt hsplit_u₂ hhi₁ hp_rel
        hdp_rel fun S pos hget hpos_s₂ hpos_le hp_lt h2S =>
          hsub_gt S pos hget (hs₂_ge.trans hpos_s₂) hpos_le hp_lt h2S

/-- **Part B3**: any optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C` lifts to an
alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C` preserving the depths of `A`, `B`, `C`,
placing `x` and `y` at depth `d_z + 1`, and having cost `T'.wpl + (x + y)`. -/
private theorem exists_lift_of_optimal {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {A B C : List β} {x y : β} {T' : CodeTree β}
    (hopt : IsAlphabeticOptimal id (A ++ [x + y] ++ B ++ C) T')
    (hnn : ∀ a ∈ A ++ [x + y] ++ B ++ C, 0 ≤ a)
    (h2dec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
      (A ++ B ++ [x, y])[i + 2]'hi < (A ++ B ++ [x, y])[i]'(by omega))
    (hC : ∀ c cs, C = c :: cs → x ≤ c)
    (hA : ∀ ha : A ≠ [], x + y ≤ A.getLast ha)
    (hB : ∀ b ∈ B, b < x + y) :
    let dz := (depths T')[A.length]'(by rw [length_depths, hopt.1]; simp)
    ∃ T : CodeTree β,
      T.leaves = A ++ B ++ [x, y] ++ C ∧
      depths T =
        (depths T').take A.length ++
        ((depths T').drop (A.length + 1)).take B.length ++
        [dz + 1, dz + 1] ++
        (depths T').drop (A.length + 1 + B.length) ∧
      T.weightedPathLength id = T'.weightedPathLength id + (x + y) := by
  dsimp only
  set W' := A ++ [x + y] ++ B ++ C
  set z := x + y
  have hT_leaves : T'.leaves = W' := hopt.1
  have hW'_len : W'.length = A.length + 1 + B.length + C.length := by simp [W']; omega
  have hT_dlen : (depths T').length = W'.length := by rw [length_depths, hT_leaves]
  have ha_lt : A.length < (depths T').length := by omega
  set dz := (depths T')[A.length]'ha_lt
  have hB1 := depth_le_of_optimal_W' hopt hnn hA hB
  have hB2 := depth_le_succ_of_optimal_W' hopt hnn h2dec hC hA hB
  have hge_range : ∀ q (hq : q < (depths T').length), A.length ≤ q → q ≤ A.length + B.length →
      dz ≤ (depths T')[q]'hq := by
    intro q hq hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · exact hB1 q hq hgt hhi
  -- Slice `cutAtDepth dz T'` on `[A.length, A.length + B.length]`
  obtain ⟨ldP, mid, ldQ, hld, hmid_ne, hall_d, ⟨u₁, rest, hmid_eq₁, hlo₁, hlo₂⟩,
      ⟨init, u₂, hmid_eq₂, hhi₁, hhi₂⟩⟩ :=
    cutAtDepth_sliceRange_uniform dz T' (Nat.le_add_right A.length B.length)
      (by rw [hT_leaves]; omega) hge_range
  obtain ⟨U, hU⟩ := exists_map_pair_of_snd_eq mid dz hall_d
  have hld_U : (cutAtDepth dz T').leafDepths = ldP ++ U.map (·, dz) ++ ldQ := by rw [hld, hU]
  have hu₁_d : u₁.2 = dz := hall_d u₁ (hmid_eq₁ ▸ List.mem_cons_self)
  -- `u₁ = (.leaf z, dz)` and `(flatLeaves ldP).length = A.length`
  have hu₁_leaf : u₁.1 = .leaf z ∧ (flatLeaves ldP).length = A.length :=
    cutAtDepth_leaf_of_depth_eq (d := dz) (post := rest ++ ldQ)
      (by
        rw [hld, hmid_eq₁, show u₁ = (u₁.1, dz) from Prod.ext rfl hu₁_d]
        simp [List.append_assoc])
      hlo₁ hlo₂ (List.getElem?_eq_getElem ha_lt) (by
        rw [hT_leaves, show W' = A ++ ([z] ++ B ++ C) by simp [W', z, List.append_assoc],
          List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)
  have hU_cons : ∃ U_rest, U = .leaf z :: U_rest := by
    cases hU_eq : U with
    | nil => rw [hU_eq, List.map_nil] at hU; exact absurd hU hmid_ne
    | cons u₀ U_rest =>
      have h1 : (u₀, dz) :: U_rest.map (·, dz) = u₁ :: rest := by
        have h2 := hU.symm.trans hmid_eq₁
        rwa [hU_eq, List.map_cons] at h2
      have hu₀ : u₀ = .leaf z := by
        have := congrArg Prod.fst (List.cons.inj h1).1; dsimp only at this; rw [this, hu₁_leaf.1]
      exact ⟨U_rest, by rw [hu₀]⟩
  obtain ⟨U_rest, hU_rest⟩ := hU_cons
  -- `flatLeaves ldP = A`, `flatDepths ldP = (depths T').take A.length`, and `T'` depth split
  have hW'_eq :
      flatLeaves ldP ++ (z :: (U_rest.map CodeTree.leaves).flatten) ++ flatLeaves ldQ = W' := by
    rw [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth dz T', hld_U, hU_rest,
      flatLeaves_append, flatLeaves_append, flatLeaves_map_pair]
    simp
  have hldP_leaves : flatLeaves ldP = A := by
    have h1 := congrArg (List.take A.length) hW'_eq
    rw [List.append_assoc, ← hu₁_leaf.2, List.take_left] at h1
    have h2 : W'.take A.length = A := by
      rw [show W' = A ++ ([z] ++ B ++ C) by simp [W', z, List.append_assoc], List.take_left]
    rw [hu₁_leaf.2, h2] at h1
    exact h1
  have hT'_depths : depths T' =
      flatDepths ldP ++ (dz :: (U_rest.map fun u => (depths u).map (· + dz)).flatten) ++
        flatDepths ldQ := by
    rw [depths_eq_flatDepths_cutAtDepth dz T', hld_U, hU_rest, flatDepths_append, flatDepths_append]
    simp [flatDepths, depths, CodeTree.leafDepths, List.map_map, Function.comp_def]
  have hldP_dlen : (flatDepths ldP).length = A.length := by
    rw [length_flatDepths, hu₁_leaf.2]
  have hldP_depths : flatDepths ldP = (depths T').take A.length := by
    rw [hT'_depths, List.append_assoc, ← hldP_dlen, List.take_left]
  have hrest_leaves : (U_rest.map CodeTree.leaves).flatten ++ flatLeaves ldQ = B ++ C := by
    have h1 : A ++ (z :: ((U_rest.map CodeTree.leaves).flatten ++ flatLeaves ldQ)) =
        A ++ (z :: (B ++ C)) := by
      calc A ++ (z :: ((U_rest.map CodeTree.leaves).flatten ++ flatLeaves ldQ))
          = flatLeaves ldP ++ (z :: (U_rest.map CodeTree.leaves).flatten) ++ flatLeaves ldQ := by
            rw [hldP_leaves]; simp [List.append_assoc]
        _ = W' := hW'_eq
        _ = A ++ (z :: (B ++ C)) := by simp [W', z, List.append_assoc]
    exact List.cons.inj (List.append_cancel_left h1) |>.2
  have hrest_depths :
      (U_rest.map fun u => (depths u).map (· + dz)).flatten ++ flatDepths ldQ =
        (depths T').drop (A.length + 1) := by
    have h1 : depths T' = (flatDepths ldP ++ [dz]) ++
        ((U_rest.map fun u => (depths u).map (· + dz)).flatten ++ flatDepths ldQ) := by
      rw [hT'_depths]; simp [List.append_assoc]
    rw [h1, show A.length + 1 = (flatDepths ldP ++ [dz]).length by simp [hldP_dlen], List.drop_left]
  have hlen_Urest_d :
      (U_rest.map fun u => (depths u).map (· + dz)).flatten.length =
        (U_rest.map CodeTree.leaves).flatten.length := by
    have h := length_flatDepths (U_rest.map (·, dz))
    simpa [flatDepths, flatLeaves, List.map_map, Function.comp_def] using h
  -- Case 1: `B = []` vs Case 2: `B ≠ []`
  by_cases hB_nil : B = []
  · have hU_rest_nil : U_rest = [] := by
      cases hU_r : U_rest with
      | nil => rfl
      | cons v vs =>
        have hlen_init : (flatLeaves (ldP ++ init)).length ≤ A.length := by
          simpa [hB_nil] using hhi₁
        have hmid_len : mid.length ≥ 2 := by rw [hU, hU_rest, hU_r]; simp
        have hinit_ne : init ≠ [] := by
          intro hnil; rw [hmid_eq₂, hnil] at hmid_len; simp at hmid_len
        have hinit_head : init.head hinit_ne = u₁ := by
          have h1 := hmid_eq₁.symm.trans hmid_eq₂
          rcases List.exists_cons_of_ne_nil hinit_ne with ⟨a, as, hEq⟩
          rw [hEq, List.cons_append, List.cons.injEq] at h1
          simp [hEq, h1.1]
        rcases List.exists_cons_of_ne_nil hinit_ne with ⟨a, as, hEq⟩
        have ha_u₁ : a = u₁ := by simpa [hEq] using hinit_head
        rw [hEq, ha_u₁, flatLeaves_append, flatLeaves_cons, List.length_append, List.length_append,
          hu₁_leaf.1, CodeTree.leaves_leaf, List.length_singleton, hu₁_leaf.2] at hlen_init
        omega
    have hU_eq : U = [.leaf z] := by rw [hU_rest, hU_rest_nil]
    have hldQ_leaves : flatLeaves ldQ = C := by simpa [hU_rest_nil, hB_nil] using hrest_leaves
    have hldQ_depths : flatDepths ldQ = (depths T').drop (A.length + 1) := by
      simpa [hU_rest_nil] using hrest_depths
    obtain ⟨T, hT_l, hT_d, hT_c, hT'_c⟩ :=
      replaceUniformSlice (cutAtDepth dz T') ldP ldQ [.leaf z] [.branch (.leaf x) (.leaf y)] dz
        (hU_eq ▸ hld_U) rfl
    rw [join_cutAtDepth] at hT'_c
    refine ⟨T, ?_, ?_, ?_⟩
    · calc T.leaves = flatLeaves ldP ++ [x, y] ++ flatLeaves ldQ := by simpa [flatLeaves] using hT_l
        _ = A ++ B ++ [x, y] ++ C := by rw [hldP_leaves, hldQ_leaves, hB_nil]; simp
    · calc depths T = flatDepths ldP ++ [dz + 1, dz + 1] ++ flatDepths ldQ := by
            simpa [flatDepths, depths, CodeTree.leafDepths, Nat.add_comm 1 dz] using hT_d
        _ = (depths T').take A.length ++ ((depths T').drop (A.length + 1)).take B.length ++
              [dz + 1, dz + 1] ++ (depths T').drop (A.length + 1 + B.length) := by
            rw [hldP_depths, hldQ_depths, hB_nil]; simp
    · rw [hT_c, hT'_c]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        CodeTree.weight_branch, CodeTree.weight_leaf, CodeTree.weightedPathLength_branch,
        CodeTree.weightedPathLength_leaf, zero_add, id_eq, z]
      ac_rfl
  · have hB_pos : 0 < B.length := List.length_pos_iff.mpr hB_nil
    -- Since `B ≠ []`, `U_rest ≠ []`; split `U_rest = U_in ++ [u_last]`
    have hU_rest_ne : U_rest ≠ [] := by
      intro hnil
      rw [hU, hU_rest, hnil, flatLeaves_append, flatLeaves_map_pair] at hhi₂
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, CodeTree.leaves_leaf, List.length_append, List.length_singleton,
        hu₁_leaf.2] at hhi₂
      omega
    set U_in := U_rest.dropLast
    set u_last := U_rest.getLast hU_rest_ne
    have hU_rest_split : U_rest = U_in ++ [u_last] := (List.dropLast_append_getLast hU_rest_ne).symm
    have hU_len_ge : B.length ≤ (U_rest.map CodeTree.leaves).flatten.length := by
      rw [hU, hU_rest, flatLeaves_append, flatLeaves_map_pair] at hhi₂
      simp only [List.map_cons, List.flatten_cons, CodeTree.leaves_leaf, List.singleton_append,
        List.length_append, List.length_cons, hu₁_leaf.2] at hhi₂
      omega
    -- Check whether `U_rest` ends right at `A.length + B.length` or extends into `C`
    by_cases hExact : (U_rest.map CodeTree.leaves).flatten.length = B.length
    · -- Subcase 2a: `(U_rest.map leaves).flatten = B`
      have hUrest_B : (U_rest.map CodeTree.leaves).flatten = B := by
        have h1 := congrArg (List.take B.length) hrest_leaves
        rwa [← hExact, List.take_left, hExact, List.take_left] at h1
      have hldQ_C : flatLeaves ldQ = C := by
        rw [hUrest_B] at hrest_leaves; exact List.append_cancel_left hrest_leaves
      have hUrest_dlen_eq :
          (U_rest.map fun u => (depths u).map (· + dz)).flatten.length = B.length := by omega
      have hUrest_d :
          (U_rest.map fun u => (depths u).map (· + dz)).flatten =
            ((depths T').drop (A.length + 1)).take B.length := by
        have h1 := congrArg (List.take B.length) hrest_depths
        rwa [← hUrest_dlen_eq, List.take_left, hUrest_dlen_eq] at h1
      have hldQ_d : flatDepths ldQ = (depths T').drop (A.length + 1 + B.length) := by
        have h1 := congrArg (List.drop B.length) hrest_depths
        rw [← hUrest_dlen_eq, List.drop_left, hUrest_dlen_eq, List.drop_drop] at h1
        simpa [Nat.add_comm] using h1
      obtain ⟨T, hT_l, hT_d, hT_c, hT'_c⟩ :=
        replaceUniformSlice (cutAtDepth dz T') ldP ldQ (.leaf z :: U_rest)
          (U_rest ++ [.branch (.leaf x) (.leaf y)]) dz (hU_rest ▸ hld_U) (by simp)
      rw [join_cutAtDepth] at hT'_c
      refine ⟨T, ?_, ?_, ?_⟩
      · have hT_l' : T.leaves = flatLeaves ldP ++
            ((U_rest.map CodeTree.leaves).flatten ++ [x, y]) ++ flatLeaves ldQ := by
          simpa [flatLeaves, List.map_append, List.flatten_append] using hT_l
        calc T.leaves = flatLeaves ldP ++ ((U_rest.map CodeTree.leaves).flatten ++ [x, y]) ++
              flatLeaves ldQ := hT_l'
          _ = A ++ B ++ [x, y] ++ C := by
            rw [hldP_leaves, hUrest_B, hldQ_C]; simp [List.append_assoc]
      · have hT_d' : depths T = flatDepths ldP ++
            ((U_rest.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1, dz + 1]) ++
            flatDepths ldQ := by
          simpa [flatDepths, depths, CodeTree.leafDepths, List.map_append, List.flatten_append,
            Nat.add_comm 1 dz] using hT_d
        calc depths T = flatDepths ldP ++
              ((U_rest.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1, dz + 1]) ++
              flatDepths ldQ := hT_d'
          _ = _ := by rw [hldP_depths, hUrest_d, hldQ_d]; simp [List.append_assoc]
      · rw [hT_c, hT'_c]
        have hwt_eq :
            ((U_rest ++ [CodeTree.branch (.leaf x) (.leaf y)]).map (CodeTree.weight id)).sum =
            ((CodeTree.leaf z :: U_rest).map (CodeTree.weight id)).sum := by
          simp [z, add_comm]
        rw [hwt_eq]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, CodeTree.weightedPathLength_branch,
          CodeTree.weightedPathLength_leaf, CodeTree.weight_leaf, zero_add, id_eq]
        ac_rfl
    · -- Subcase 2b: `B.length < (U_rest.map leaves).flatten.length`, so `u_last` extends into `C`
      have hinit_map : init = (.leaf z :: U_in).map (·, dz) ∧ u₂ = (u_last, dz) := by
        have h1 : init ++ [u₂] = (.leaf z :: U_in).map (·, dz) ++ [(u_last, dz)] := by
          calc init ++ [u₂] = mid := hmid_eq₂.symm
            _ = (.leaf z :: (U_in ++ [u_last])).map (·, dz) := by
              rw [hU, hU_rest, hU_rest_split]
            _ = (.leaf z :: U_in).map (·, dz) ++ [(u_last, dz)] := by simp
        exact ⟨List.append_inj_left' h1 rfl, List.singleton_inj.mp (List.append_inj_right' h1 rfl)⟩
      set s_last := (flatLeaves (ldP ++ init)).length
      have hs_last_eq : s_last = A.length + 1 + (U_in.map CodeTree.leaves).flatten.length := by
        simp only [s_last, hinit_map.1, flatLeaves_append, flatLeaves_cons, flatLeaves_map_pair,
          List.map_cons, CodeTree.leaves_leaf, List.length_append, List.length_singleton,
          hu₁_leaf.2]
        omega
      have hsplit_last : (cutAtDepth dz T').leafDepths = (ldP ++ init) ++ (u_last, dz) :: ldQ := by
        rw [hld, hmid_eq₂, hinit_map.2]; simp [List.append_assoc]
      have hlast_pos_lt : A.length + B.length - s_last + 1 < u_last.leaves.length := by
        have htot : (U_rest.map CodeTree.leaves).flatten.length =
            (U_in.map CodeTree.leaves).flatten.length + u_last.leaves.length := by
          rw [hU_rest_split, List.map_append, List.flatten_append, List.map_singleton,
            List.flatten_singleton, List.length_append]
        change s_last ≤ A.length + B.length at hhi₁
        omega
      have hd_last_le :
          (depths u_last)[A.length + B.length - s_last]'(by rw [length_depths]; omega) ≤ 1 := by
        have hq := depths_getElem_of_cutAtDepth hsplit_last
          (j := A.length + B.length - s_last) (by omega)
        have hidx : s_last + (A.length + B.length - s_last) = A.length + B.length := by omega
        rw [hidx, List.getElem?_eq_getElem (by omega)] at hq
        have hle := hB2 (A.length + B.length) (by omega) (by omega) le_rfl
        have := Option.some.inj hq; omega
      have hd_last_pos :
          1 ≤ (depths u_last)[A.length + B.length - s_last]'(by rw [length_depths]; omega) :=
        pos_of_mem_depths_of_two_le (by omega) (List.getElem_mem _)
      have hd_last_eq1 :
          (depths u_last)[A.length + B.length - s_last]'(by rw [length_depths]; omega) = 1 := by
        omega
      obtain ⟨hj0, R, hu_last_eq⟩ :=
        eq_branch_leaf_right_of_nonlast_depth_one hlast_pos_lt hd_last_eq1
      set b_last := u_last.leaves[0]'(by omega)
      have hs_last_val : s_last = A.length + B.length := by omega
      have hUin_len : (U_in.map CodeTree.leaves).flatten.length = B.length - 1 := by omega
      have hUin_dlen :
          (U_in.map fun u => (depths u).map (· + dz)).flatten.length = B.length - 1 := by
        have h := length_flatDepths (U_in.map (·, dz))
        simpa [flatDepths, flatLeaves, List.map_map, Function.comp_def, hUin_len] using h
      -- Relate `U_in`, `b_last`, `R` to `B` and `C`
      have hrest_leaves2 :
          ((U_in.map CodeTree.leaves).flatten ++ [b_last]) ++ (R.leaves ++ flatLeaves ldQ) =
            B ++ C := by
        rw [hU_rest_split, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, hu_last_eq] at hrest_leaves
        simpa [List.append_assoc] using hrest_leaves
      have hlen_B_part : ((U_in.map CodeTree.leaves).flatten ++ [b_last]).length = B.length := by
        simp [hUin_len]; omega
      have hBC_inj := List.append_inj hrest_leaves2 hlen_B_part
      have hB_part : (U_in.map CodeTree.leaves).flatten ++ [b_last] = B := hBC_inj.1
      have hC_part : R.leaves ++ flatLeaves ldQ = C := hBC_inj.2
      have hrest_depths2 :
          ((U_in.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1]) ++
            ((depths R).map (· + (dz + 1)) ++ flatDepths ldQ) =
          (depths T').drop (A.length + 1) := by
        rw [hU_rest_split, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, hu_last_eq] at hrest_depths
        have hR_shift :
            (depths (.branch (.leaf b_last) R)).map (· + dz) =
              (dz + 1) :: (depths R).map (· + (dz + 1)) := by
          rw [depths_branch, List.map_append, List.map_map, List.map_map]
          simp only [depths, CodeTree.leafDepths, List.cons_append,
            List.nil_append, List.map_cons, List.map_nil, zero_add, Function.comp_def]
          congr 1
          · omega
          · apply List.map_congr_left; intro d _; omega
        rw [hR_shift] at hrest_depths
        simpa [List.append_assoc] using hrest_depths
      have hlen_Bd_part :
          ((U_in.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1]).length = B.length := by
        simp [hUin_dlen]; omega
      have hBd_eq :
          (U_in.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1] =
            ((depths T').drop (A.length + 1)).take B.length := by
        have h1 := congrArg (List.take B.length) hrest_depths2
        rwa [← hlen_Bd_part, List.take_left, hlen_Bd_part] at h1
      have hCd_eq :
          (depths R).map (· + (dz + 1)) ++ flatDepths ldQ =
            (depths T').drop (A.length + 1 + B.length) := by
        have h1 := congrArg (List.drop B.length) hrest_depths2
        rw [← hlen_Bd_part, List.drop_left, hlen_Bd_part, List.drop_drop] at h1
        simpa [Nat.add_comm] using h1
      -- Replace `.leaf z :: U_in ++ [.branch (.leaf b_last) R]` with
      -- `U_in ++ [.branch (.leaf b_last) (.leaf x), .branch (.leaf y) R]`
      have hU_eq2 : U = .leaf z :: U_in ++ [.branch (.leaf b_last) R] := by
        rw [hU_rest, hU_rest_split, hu_last_eq]; rfl
      obtain ⟨T, hT_l, hT_d, hT_c, hT'_c⟩ :=
        replaceUniformSlice (cutAtDepth dz T') ldP ldQ
          (.leaf z :: U_in ++ [.branch (.leaf b_last) R])
          (U_in ++ [.branch (.leaf b_last) (.leaf x), .branch (.leaf y) R])
          dz (hU_eq2 ▸ hld_U) (by simp)
      rw [join_cutAtDepth] at hT'_c
      refine ⟨T, ?_, ?_, ?_⟩
      · have hV_l :
            ((U_in ++ [CodeTree.branch (.leaf b_last) (.leaf x), CodeTree.branch (.leaf y) R]).map
              CodeTree.leaves).flatten = B ++ [x, y] ++ R.leaves := by
          simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
            List.flatten_cons, List.flatten_nil, List.append_nil, CodeTree.leaves_branch,
            CodeTree.leaves_leaf]
          rw [← hB_part]; simp [List.append_assoc]
        calc T.leaves = flatLeaves ldP ++ (B ++ [x, y] ++ R.leaves) ++ flatLeaves ldQ := by
              rw [← hV_l]; simpa [flatLeaves] using hT_l
          _ = A ++ B ++ [x, y] ++ (R.leaves ++ flatLeaves ldQ) := by
              rw [hldP_leaves]; simp [List.append_assoc]
          _ = A ++ B ++ [x, y] ++ C := by rw [hC_part]
      · have hV_d :
            ((U_in ++ [CodeTree.branch (.leaf b_last) (.leaf x), CodeTree.branch (.leaf y) R]).map
              fun v => (depths v).map (· + dz)).flatten =
              ((U_in.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1]) ++
                [dz + 1, dz + 1] ++ (depths R).map (· + (dz + 1)) := by
          have h1 : (depths (.branch (.leaf b_last) (.leaf x))).map (· + dz) =
              [dz + 1, dz + 1] := by
            simp [depths, CodeTree.leafDepths, Nat.add_comm 1 dz]
          have h2 : (depths (.branch (.leaf y) R)).map (· + dz) =
              (dz + 1) :: (depths R).map (· + (dz + 1)) := by
            rw [depths_branch, List.map_append, List.map_map, List.map_map]
            simp only [depths, CodeTree.leafDepths, List.cons_append,
              List.nil_append, List.map_cons, List.map_nil, zero_add, Function.comp_def]
            congr 1
            · omega
            · apply List.map_congr_left; intro d _; omega
          simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
            List.flatten_cons, List.flatten_nil, List.append_nil, h1, h2]
          simp [List.append_assoc]
        have hT_d' : depths T = flatDepths ldP ++
            (((U_in.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1]) ++
              [dz + 1, dz + 1] ++ (depths R).map (· + (dz + 1))) ++
            flatDepths ldQ := by
          rw [← hV_d]; simpa [flatDepths] using hT_d
        calc depths T = flatDepths ldP ++
              (((U_in.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1]) ++
                [dz + 1, dz + 1] ++ (depths R).map (· + (dz + 1))) ++
              flatDepths ldQ := hT_d'
          _ = flatDepths ldP ++ ((depths T').drop (A.length + 1)).take B.length ++
                [dz + 1, dz + 1] ++ ((depths R).map (· + (dz + 1)) ++ flatDepths ldQ) := by
            rw [hBd_eq]; simp [List.append_assoc]
          _ = _ := by rw [hldP_depths, hCd_eq]
      · rw [hT_c, hT'_c]
        have hwt_eq :
            ((U_in ++ [CodeTree.branch (.leaf b_last) (.leaf x), CodeTree.branch (.leaf y) R]).map
              (CodeTree.weight id)).sum =
            ((CodeTree.leaf z :: U_in ++ [CodeTree.branch (.leaf b_last) R]).map
              (CodeTree.weight id)).sum := by
          simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
            List.sum_cons, List.sum_append, List.sum_nil, add_zero,
            CodeTree.weight_branch, CodeTree.weight_leaf, id_eq, z]
          ac_rfl
        rw [hwt_eq]
        simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
          List.sum_cons, List.sum_append, List.sum_nil, add_zero,
          CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
          CodeTree.weight_leaf, zero_add, id_eq]
        ac_rfl

/-! ## Main optimality induction and public headlines -/

private theorem nodup_flatten_map {α γ : Type*} {L : List α} {f : α → List γ}
    (hL : L.Nodup) (hf : ∀ x ∈ L, (f x).Nodup)
    (hdisj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (L.map f).flatten.Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons] at hL
    simp only [List.map_cons, List.flatten_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self,
      ih hL.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy hne =>
          hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne),
      ?_⟩
    intro z hza z' hz_as hEq
    subst hEq
    rw [List.mem_flatten] at hz_as
    obtain ⟨ys, hys, hz_ys⟩ := hz_as
    rw [List.mem_map] at hys
    obtain ⟨b, hb, rfl⟩ := hys
    have hne : a ≠ b := fun h => hL.1 (h ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hne z hza hz_ys

private theorem mem_leaves_iff_exists_leafDepths {α : Type*} {t : CodeTree α} {a : α} :
    a ∈ t.leaves ↔ ∃ d, (a, d) ∈ t.leafDepths := by
  rw [← CodeTree.map_fst_leafDepths t, List.mem_map]
  constructor
  · rintro ⟨⟨x, d⟩, hmem, rfl⟩; exact ⟨d, hmem⟩
  · rintro ⟨d, hmem⟩; exact ⟨(a, d), hmem, rfl⟩

/-- Strong induction on weight-list length: Phase 1 produces a tree `t₁` on leaf indices
`0, …, ws.length - 1` whose extracted depth profile matches an optimal alphabetic `CodeTree β`
for `ws`. -/
private theorem gwPhase1_optimal_weights {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β] :
    ∀ (n : ℕ) (ws : List β), ws.length = n → ws ≠ [] → (∀ a ∈ ws, 0 ≤ a) →
      ∃ t₁ : CodeTree ℕ,
        gwPhase1 (ws.mapIdx fun i b => ⟨.leaf i, b⟩) = some t₁ ∧
        t₁.leaves.Nodup ∧
        (∀ i, i ∈ t₁.leaves ↔ i < ws.length) ∧
        ∃ T : CodeTree β,
          IsAlphabeticOptimal id ws T ∧
          depths T = extractDepths ws.length t₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ws hlen hne hnn
    rcases ws with _ | ⟨w₀, ws_tail⟩
    · exact absurd rfl hne
    rcases ws_tail with _ | ⟨w₁, ws_rest⟩
    · -- Base case: single weight `[w₀]`
      refine ⟨.leaf 0, rfl, by simp, fun i => by simp, .leaf w₀, ⟨rfl, ?_⟩, rfl⟩
      intro t' ht'
      cases t' with
      | leaf a => simp
      | branch l r =>
        have h2 := CodeTree.two_le_length_leaves_of_branch l r
        have h1 : (CodeTree.branch l r).leaves.length = 1 := by rw [ht']; rfl
        omega
    · -- Inductive step: `2 ≤ ws.length`
      set ws := w₀ :: w₁ :: ws_rest
      set F : List (WeightedTree ℕ β) := ws.mapIdx fun i b => ⟨.leaf i, b⟩
      have hF_len : F.length = ws.length := List.length_mapIdx
      have hF_2 : 2 ≤ F.length := by rw [hF_len]; simp [ws]
      obtain ⟨FA, FB, FC, fx, fy, hF_eq, hstep, h2decF, hCF, hAF, hBF⟩ := gwStep_spec hF_2
      set A := FA.map WeightedTree.wt
      set B := FB.map WeightedTree.wt
      set C := FC.map WeightedTree.wt
      set x := fx.wt
      set y := fy.wt
      set a := A.length
      set b := B.length
      set k := a + b
      have hFA_len : FA.length = a := (List.length_map ..).symm
      have hFB_len : FB.length = b := (List.length_map ..).symm
      have hFC_len : FC.length = C.length := (List.length_map ..).symm
      have hF_wt : F.map WeightedTree.wt = ws := by
        apply List.ext_getElem (by simp [F])
        intro i hi _
        simp [F]
      have hws_eq : ws = A ++ B ++ [x, y] ++ C := by
        calc ws = F.map WeightedTree.wt := hF_wt.symm
          _ = A ++ B ++ [x, y] ++ C := by
            rw [hF_eq]; simp [A, B, C, x, y, List.map_append]
      have hws_len : ws.length = k + 2 + C.length := by
        rw [hws_eq]; simp [k, a, b]; omega
      -- Transfer the `gwStep_spec` properties to `A, B, C, x, y`
      have h2dec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
          (A ++ B ++ [x, y])[i + 2]'hi < (A ++ B ++ [x, y])[i]'(by omega) := by
        intro i hi
        have hmap : (FA ++ FB ++ [fx, fy]).map WeightedTree.wt = A ++ B ++ [x, y] := by
          simp [A, B, x, y, List.map_append]
        have hi' : i + 2 < (FA ++ FB ++ [fx, fy]).length := by
          rw [← List.length_map (f := WeightedTree.wt), hmap]; exact hi
        have h := h2decF i hi'
        have h1 : (A ++ B ++ [x, y])[i + 2]'hi = ((FA ++ FB ++ [fx, fy])[i + 2]'hi').wt := by
          have hq : (A ++ B ++ [x, y])[i + 2]? =
              some ((FA ++ FB ++ [fx, fy])[i + 2]'hi').wt := by
            rw [← hmap, List.getElem?_map, List.getElem?_eq_getElem hi']; rfl
          rw [List.getElem?_eq_getElem hi] at hq; exact Option.some.inj hq
        have h0 : (A ++ B ++ [x, y])[i]'(by omega) = ((FA ++ FB ++ [fx, fy])[i]'(by omega)).wt := by
          have hq : (A ++ B ++ [x, y])[i]? =
              some ((FA ++ FB ++ [fx, fy])[i]'(by omega)).wt := by
            rw [← hmap, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
          rw [List.getElem?_eq_getElem (by omega)] at hq; exact Option.some.inj hq
        rwa [h1, h0]
      have hC : ∀ c cs, C = c :: cs → x ≤ c := by
        intro c cs hC_eq
        cases hFC : FC with
        | nil => simp [C, hFC] at hC_eq
        | cons fc fcs =>
          have h1 : fc.wt = c := by
            have : fc.wt :: fcs.map WeightedTree.wt = c :: cs := by simpa [C, hFC] using hC_eq
            exact (List.cons.inj this).1
          rw [← h1]; exact hCF fc fcs hFC
      have hA : ∀ ha : A ≠ [], x + y ≤ A.getLast ha := by
        intro ha
        have hFA_ne : FA ≠ [] := fun h => ha (by simp [A, h])
        have hlast : A.getLast ha = (FA.getLast hFA_ne).wt :=
          List.getLast_map (f := WeightedTree.wt) (by simpa [A] using ha)
        rw [hlast]; exact hAF hFA_ne
      have hB : ∀ w ∈ B, w < x + y := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        exact hBF u hu
      -- Build the reduced weight list `ws' = A ++ [x + y] ++ B ++ C` and apply IH
      set ws' := A ++ [x + y] ++ B ++ C
      have hws'_len : ws'.length = k + 1 + C.length := by simp [ws', k, a, b]; omega
      have hws'_lt : ws'.length < n := by omega
      have hws'_ne : ws' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hws'_nn : ∀ w ∈ ws', 0 ≤ w := by
        intro w hw
        simp only [ws', List.mem_append, List.mem_singleton] at hw
        rcases hw with ((hw | rfl) | hw) | hw
        · exact hnn w (by rw [hws_eq]; simp [hw])
        · have hx_nn : 0 ≤ x := hnn x (by rw [hws_eq]; simp)
          have hy_nn : 0 ≤ y := hnn y (by rw [hws_eq]; simp)
          exact add_nonneg hx_nn hy_nn
        · exact hnn w (by rw [hws_eq]; simp [hw])
        · exact hnn w (by rw [hws_eq]; simp [hw])
      obtain ⟨t₁', ht₁'_p1, ht₁'_nd, ht₁'_mem, T', hT'_opt, hT'_depths⟩ :=
        ih ws'.length hws'_lt ws' rfl hws'_ne hws'_nn
      -- Build the explicit leaf substitution `φ : ℕ → CodeTree ℕ` linking `F_ws'` to `F'`
      let φ : ℕ → CodeTree ℕ := fun i =>
        if i < a then .leaf i
        else if i = a then .branch (.leaf k) (.leaf (k + 1))
        else if i ≤ k then .leaf (i - 1)
        else .leaf (i + 1)
      set F_ws' : List (WeightedTree ℕ β) := ws'.mapIdx fun i b => ⟨.leaf i, b⟩
      set F' : List (WeightedTree ℕ β) := FA ++ ⟨.branch fx.tree fy.tree, x + y⟩ :: FB ++ FC
      have hF_get : ∀ j (hj : j < F.length), F[j]'hj = ⟨.leaf j, ws[j]'(by omega)⟩ := by
        intro j hj; simp [F]
      have hfx_eq : fx = ⟨.leaf k, x⟩ := by
        have hkF : k < F.length := by omega
        have h1 : F[k]'hkF = fx := by
          have hq : F[k]? = some fx := by
            rw [hF_eq, show FA ++ FB ++ [fx, fy] ++ FC = (FA ++ FB) ++ ([fx, fy] ++ FC) by
              simp [List.append_assoc], List.getElem?_append_right (by simp [hFA_len, hFB_len, k])]
            simp [hFA_len, hFB_len, k]
          rw [List.getElem?_eq_getElem hkF] at hq; exact Option.some.inj hq
        have h2 := hF_get k hkF
        rw [h1] at h2
        have htree : fx.tree = .leaf k := congrArg WeightedTree.tree h2
        cases fx with
        | mk fxt fxw => dsimp only [x] at htree ⊢; rw [htree]
      have hfy_eq : fy = ⟨.leaf (k + 1), y⟩ := by
        have hk1F : k + 1 < F.length := by omega
        have h1 : F[k + 1]'hk1F = fy := by
          have hq : F[k + 1]? = some fy := by
            rw [hF_eq, show FA ++ FB ++ [fx, fy] ++ FC = (FA ++ FB) ++ ([fx, fy] ++ FC) by
              simp [List.append_assoc],
              List.getElem?_append_right (by simp [hFA_len, hFB_len, k])]
            have : k + 1 - (FA ++ FB).length = 1 := by simp [hFA_len, hFB_len, k]
            rw [this]; rfl
          rw [List.getElem?_eq_getElem hk1F] at hq; exact Option.some.inj hq
        have h2 := hF_get (k + 1) hk1F
        rw [h1] at h2
        have htree : fy.tree = .leaf (k + 1) := congrArg WeightedTree.tree h2
        cases fy with
        | mk fyt fyw => dsimp only [y] at htree ⊢; rw [htree]
      have hmap_eq : mapForest φ F_ws' = F' := by
        have hlen_m : (mapForest φ F_ws').length = F'.length := by
          simp [mapForest, F_ws', F', hws'_len, hFA_len, hFB_len, hFC_len, k]; omega
        apply List.ext_getElem hlen_m
        intro i hi₁ hi₂
        have hi_ws' : i < ws'.length := by simpa [mapForest, F_ws'] using hi₁
        have hlhs : (mapForest φ F_ws')[i]'hi₁ = ⟨φ i, ws'[i]'hi_ws'⟩ := by
          simp [mapForest, F_ws', substTree, CodeTree.map, CodeTree.join]
        rw [hlhs]
        by_cases hlt_a : i < a
        · have hφ : φ i = .leaf i := by simp [φ, hlt_a]
          have hFA_i : FA[i]'(by omega) = F[i]'(by omega) := by
            have hq : F[i]? = some (FA[i]'(by omega)) := by
              rw [hF_eq, List.append_assoc, List.append_assoc,
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            rw [List.getElem?_eq_getElem (by omega)] at hq; exact (Option.some.inj hq).symm
          have hF'_i : F'[i]'hi₂ = FA[i]'(by omega) := by
            have hq : F'[i]? = some (FA[i]'(by omega)) := by
              rw [show F' = FA ++ (⟨.branch fx.tree fy.tree, x + y⟩ :: FB ++ FC) by
                simp [F', List.append_assoc],
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            rw [List.getElem?_eq_getElem hi₂] at hq; exact Option.some.inj hq
          have hws'_i : ws'[i]'hi_ws' = ws[i]'(by omega) := by
            have h1 : ws'[i]? = some (A[i]'(by omega)) := by
              rw [show ws' = A ++ ([x + y] ++ B ++ C) by simp [ws', List.append_assoc],
                List.getElem?_append_left hlt_a, List.getElem?_eq_getElem hlt_a]
            have h2 : ws[i]? = some (A[i]'(by omega)) := by
              rw [hws_eq, List.append_assoc, List.append_assoc,
                List.getElem?_append_left hlt_a, List.getElem?_eq_getElem hlt_a]
            rw [List.getElem?_eq_getElem hi_ws'] at h1
            rw [List.getElem?_eq_getElem (by omega)] at h2
            exact Option.some.inj (h1.trans h2.symm)
          rw [hφ, hF'_i, hFA_i, hF_get i (by omega), hws'_i]
        · by_cases heq_a : i = a
          · subst heq_a
            have hφ : φ a = .branch (.leaf k) (.leaf (k + 1)) := by simp [φ]
            have hF'_a : F'[a]'hi₂ = ⟨.branch fx.tree fy.tree, x + y⟩ := by
              have hq : F'[a]? = some ⟨.branch fx.tree fy.tree, x + y⟩ := by
                rw [show F' = FA ++ (⟨.branch fx.tree fy.tree, x + y⟩ :: FB ++ FC) by
                  simp [F', List.append_assoc],
                  List.getElem?_append_right (by omega), hFA_len, Nat.sub_self]
                rfl
              rw [List.getElem?_eq_getElem hi₂] at hq; exact Option.some.inj hq
            have hws'_a : ws'[a]'hi_ws' = x + y := by
              have hq : ws'[a]? = some (x + y) := by
                rw [show ws' = A ++ ([x + y] ++ B ++ C) by simp [ws', List.append_assoc],
                  List.getElem?_append_right le_rfl, Nat.sub_self]
                rfl
              rw [List.getElem?_eq_getElem hi_ws'] at hq; exact Option.some.inj hq
            rw [hφ, hF'_a, hws'_a, hfx_eq, hfy_eq]
          · by_cases hle_k : i ≤ k
            · have hφ : φ i = .leaf (i - 1) := by simp [φ, hlt_a, heq_a, hle_k]
              have hj : i - (a + 1) < FB.length := by omega
              have hFB_j : FB[i - (a + 1)]'hj = F[i - 1]'(by omega) := by
                have hq : F[i - 1]? = some (FB[i - (a + 1)]'hj) := by
                  rw [hF_eq, List.append_assoc, List.append_assoc,
                    List.getElem?_append_right (by omega),
                    List.getElem?_append_left (by omega),
                    List.getElem?_eq_getElem (by omega)]
                  congr 2; omega
                rw [List.getElem?_eq_getElem (by omega)] at hq; exact (Option.some.inj hq).symm
              have hF'_i : F'[i]'hi₂ = FB[i - (a + 1)]'hj := by
                let m : WeightedTree ℕ β := ⟨.branch fx.tree fy.tree, x + y⟩
                have hm_len : (FA ++ [m]).length = a + 1 := by simp [hFA_len]
                have hq : F'[i]? = some (FB[i - (a + 1)]'hj) := by
                  rw [show F' = (FA ++ [m]) ++ (FB ++ FC) by simp [F', m, List.append_assoc],
                    List.getElem?_append_right (by omega), hm_len,
                    List.getElem?_append_left (by omega), List.getElem?_eq_getElem hj]
                rw [List.getElem?_eq_getElem hi₂] at hq; exact Option.some.inj hq
              have hws'_i : ws'[i]'hi_ws' = ws[i - 1]'(by omega) := by
                have h1 : ws'[i]? = some (B[i - (a + 1)]'(by omega)) := by
                  rw [show ws' = (A ++ [x + y]) ++ (B ++ C) by simp [ws', List.append_assoc],
                    List.getElem?_append_right (by simp; omega),
                    show (A ++ [x + y]).length = a + 1 by simp [a],
                    List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
                have h2 : ws[i - 1]? = some (B[i - (a + 1)]'(by omega)) := by
                  rw [hws_eq, List.append_assoc, List.append_assoc,
                    List.getElem?_append_right (by omega),
                    List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
                  congr 2; omega
                rw [List.getElem?_eq_getElem hi_ws'] at h1
                rw [List.getElem?_eq_getElem (by omega)] at h2
                exact Option.some.inj (h1.trans h2.symm)
              rw [hφ, hF'_i, hFB_j, hF_get (i - 1) (by omega), hws'_i]
            · have hφ : φ i = .leaf (i + 1) := by simp [φ, hlt_a, heq_a, hle_k]
              have hj : i - (k + 1) < FC.length := by omega
              have hFC_j : FC[i - (k + 1)]'hj = F[i + 1]'(by omega) := by
                have hq : F[i + 1]? = some (FC[i - (k + 1)]'hj) := by
                  rw [hF_eq, List.getElem?_append_right (by simp [hFA_len, hFB_len]; omega),
                    List.getElem?_eq_getElem (by simp [hFA_len, hFB_len]; omega)]
                  congr 2; simp [hFA_len, hFB_len, k]; omega
                rw [List.getElem?_eq_getElem (by omega)] at hq; exact (Option.some.inj hq).symm
              have hF'_i : F'[i]'hi₂ = FC[i - (k + 1)]'hj := by
                have hq : F'[i]? = some (FC[i - (k + 1)]'hj) := by
                  rw [show F' = (FA ++ ⟨.branch fx.tree fy.tree, x + y⟩ :: FB) ++ FC by
                    simp [F', List.append_assoc],
                    List.getElem?_append_right (by simp [hFA_len, hFB_len]; omega),
                    List.getElem?_eq_getElem (by simp [hFA_len, hFB_len]; omega)]
                  congr 2; simp [hFA_len, hFB_len, k]; omega
                rw [List.getElem?_eq_getElem hi₂] at hq; exact Option.some.inj hq
              have hws'_i : ws'[i]'hi_ws' = ws[i + 1]'(by omega) := by
                have h1 : ws'[i]? = some (C[i - (k + 1)]'(by omega)) := by
                  rw [show ws' = (A ++ [x + y] ++ B) ++ C from rfl,
                    List.getElem?_append_right (by simp; omega),
                    List.getElem?_eq_getElem (by simp; omega)]
                  congr 2; simp [k, a, b]; omega
                have h2 : ws[i + 1]? = some (C[i - (k + 1)]'(by omega)) := by
                  rw [hws_eq, List.getElem?_append_right (by simp; omega),
                    List.getElem?_eq_getElem (by simp; omega)]
                  congr 2; simp [k, a, b]; omega
                rw [List.getElem?_eq_getElem hi_ws'] at h1
                rw [List.getElem?_eq_getElem (by omega)] at h2
                exact Option.some.inj (h1.trans h2.symm)
              rw [hφ, hF'_i, hFC_j, hF_get (i + 1) (by omega), hws'_i]
      -- Compute `gwPhase1 F = some (substTree φ t₁')`
      set t₁ := substTree φ t₁'
      have ht₁_p1 : gwPhase1 F = some t₁ := by
        have hF_cons : ∃ f₀ f₁ frest, F = f₀ :: f₁ :: frest := by
          rcases hF_c : F with _ | ⟨f₀, _ | ⟨f₁, frest⟩⟩
          · simp [hF_c] at hF_2
          · simp [hF_c] at hF_2
          · exact ⟨f₀, f₁, frest, rfl⟩
        obtain ⟨f₀, f₁, frest, hF_c⟩ := hF_cons
        rw [hF_c, gwPhase1_step (hF_c ▸ hstep), ← hmap_eq, gwPhase1_mapForest, ht₁'_p1]
        rfl
      -- Check `t₁.leaves.Nodup` and `∀ j, j ∈ t₁.leaves ↔ j < ws.length`
      have ht₁_leaves : t₁.leaves = (t₁'.leaves.map fun i => (φ i).leaves).flatten := by
        dsimp only [t₁]
        rw [substTree, CodeTree.leaves_join, CodeTree.leaves_map, List.map_map]; rfl
      have ht₁_nd : t₁.leaves.Nodup := by
        rw [ht₁_leaves]
        refine nodup_flatten_map ht₁'_nd ?_ ?_
        · intro i _
          simp only [φ]
          split_ifs <;> simp
        · intro i hi j hj hne z hzi hzj
          have hi_lt : i < ws'.length := (ht₁'_mem i).mp hi
          have hj_lt : j < ws'.length := (ht₁'_mem j).mp hj
          simp only [φ] at hzi hzj
          split_ifs at hzi <;> split_ifs at hzj <;>
            simp only [CodeTree.leaves_leaf, CodeTree.leaves_branch, List.mem_singleton,
              List.mem_append] at hzi hzj <;> omega
      have ht₁_mem : ∀ j, j ∈ t₁.leaves ↔ j < ws.length := by
        intro j
        rw [ht₁_leaves, List.mem_flatten]
        constructor
        · rintro ⟨ys, hys, hj⟩
          rw [List.mem_map] at hys
          obtain ⟨i, hi, rfl⟩ := hys
          have hi_lt : i < ws'.length := (ht₁'_mem i).mp hi
          simp only [φ] at hj
          split_ifs at hj <;>
            simp only [CodeTree.leaves_leaf, CodeTree.leaves_branch, List.mem_singleton,
              List.mem_append] at hj <;> omega
        · intro hj
          by_cases h1 : j < a
          · refine ⟨(φ j).leaves, List.mem_map_of_mem ((ht₁'_mem j).mpr (by omega)), ?_⟩
            simp [φ, h1]
          · by_cases h2 : j < k
            · refine ⟨(φ (j + 1)).leaves,
                List.mem_map_of_mem ((ht₁'_mem (j + 1)).mpr (by omega)), ?_⟩
              have hna : ¬ j + 1 < a := by omega
              have hne : j + 1 ≠ a := by omega
              have hle : j + 1 ≤ k := by omega
              simp [φ, hna, hne, hle]
            · by_cases h3 : j = k ∨ j = k + 1
              · refine ⟨(φ a).leaves, List.mem_map_of_mem ((ht₁'_mem a).mpr (by omega)), ?_⟩
                rcases h3 with rfl | rfl <;> simp [φ]
              · refine ⟨(φ (j - 1)).leaves,
                  List.mem_map_of_mem ((ht₁'_mem (j - 1)).mpr (by omega)), ?_⟩
                have hna : ¬ j - 1 < a := by omega
                have hne : j - 1 ≠ a := by omega
                have hgt : ¬ j - 1 ≤ k := by omega
                have hsub : j - 1 + 1 = j := by omega
                simp [φ, hna, hne, hgt, hsub]
      -- Lift `T'` via Theorem B (`exists_lift_of_optimal`)
      obtain ⟨T, hT_leaves, hT_depths_eq, hT_wpl⟩ :=
        exists_lift_of_optimal hT'_opt hws'_nn h2dec hC hA hB
      -- Prove `IsAlphabeticOptimal id ws T` using Theorem A + `exists_isAlphabeticOptimal`
      have hT_opt : IsAlphabeticOptimal id ws T := by
        refine ⟨hws_eq.symm ▸ hT_leaves, fun t_any ht_any => ?_⟩
        obtain ⟨T_opt, hopt_opt⟩ := exists_isAlphabeticOptimal id (xs := ws) hne
        have hopt_le : T_opt.weightedPathLength id ≤ t_any.weightedPathLength id :=
          hopt_opt.2 t_any ht_any
        obtain ⟨T'_cand, hT'_cand_leaves, hT'_cand_le⟩ :=
          exists_reduced_add_le (hws_eq ▸ hopt_opt) (hws_eq ▸ hnn) h2dec hC hA hB
        have hT'_le : T'.weightedPathLength id ≤ T'_cand.weightedPathLength id :=
          hT'_opt.2 T'_cand hT'_cand_leaves
        calc T.weightedPathLength id = T'.weightedPathLength id + (x + y) := hT_wpl
          _ ≤ T'_cand.weightedPathLength id + (x + y) := add_le_add hT'_le le_rfl
          _ ≤ T_opt.weightedPathLength id := hT'_cand_le
          _ ≤ t_any.weightedPathLength id := hopt_le
      -- Prove `depths T = extractDepths ws.length t₁` element-by-element
      have hT_depths : depths T = extractDepths ws.length t₁ := by
        have hT_dlen : (depths T).length = ws.length := by
          rw [length_depths, hT_leaves, hws_eq]
        have hT'_dlen : (depths T').length = ws'.length := by
          rw [length_depths, hT'_opt.1]
        apply List.ext_getElem (by rw [hT_dlen, length_extractDepths])
        intro j hj₁ hj₂
        have hj : j < ws.length := by omega
        -- Helper: if `(j, δ) ∈ (φ i).leafDepths` for some `i < ws'.length`, then
        -- `(extractDepths ws.length t₁)[j] = δ + (depths T')[i]`.
        have hextract_val : ∀ (i δ : ℕ) (hi : i < ws'.length),
            (j, δ) ∈ (φ i).leafDepths →
            (extractDepths ws.length t₁)[j]'hj₂ =
              δ + (depths T')[i]'(by omega) := by
          intro i δ hi hmem_φ
          obtain ⟨d_i, hd_i⟩ := mem_leaves_iff_exists_leafDepths.mp ((ht₁'_mem i).mpr hi)
          have hdi_eq : (depths T')[i]'(by omega) = d_i := by
            have h1 := getElem_extractDepths_of_mem ht₁'_nd hd_i hi
            have h2 : (depths T')[i]? = (extractDepths ws'.length t₁')[i]? := by rw [hT'_depths]
            rw [List.getElem?_eq_getElem (by omega),
              List.getElem?_eq_getElem (by rw [length_extractDepths]; exact hi)] at h2
            exact (Option.some.inj h2).trans h1
          have hmem_t₁ : (j, δ + d_i) ∈ t₁.leafDepths := by
            rw [leafDepths_substTree, List.mem_flatten]
            exact ⟨(φ i).leafDepths.map fun q => (q.1, q.2 + d_i),
              List.mem_map.mpr ⟨(i, d_i), hd_i, rfl⟩,
              List.mem_map.mpr ⟨(j, δ), hmem_φ, rfl⟩⟩
          rw [hdi_eq]
          exact getElem_extractDepths_of_mem ht₁_nd hmem_t₁ hj
        -- Helper to read `(depths T)[j]` from `hT_depths_eq`
        set dz := (depths T')[A.length]'(by omega)
        have hlen1 : ((depths T').take A.length).length = a := by
          simp [hT'_dlen, hws'_len, a]; omega
        have hlen2 : (((depths T').drop (A.length + 1)).take B.length).length = b := by
          simp [hT'_dlen, hws'_len, k, a, b]; omega
        by_cases h1 : j < a
        · have hlhs : (depths T)[j]'hj₁ = (depths T')[j]'(by omega) := by
            have hq : (depths T)[j]? = some ((depths T')[j]'(by omega)) := by
              rw [hT_depths_eq, List.append_assoc, List.append_assoc,
                List.getElem?_append_left (by omega),
                List.getElem?_eq_getElem (by omega), List.getElem_take]
            rw [List.getElem?_eq_getElem hj₁] at hq; exact Option.some.inj hq
          have hrhs := hextract_val j 0 (by omega) (by simp [φ, h1, CodeTree.leafDepths])
          rw [hlhs, hrhs, zero_add]
        · by_cases h2 : j < k
          · have hlhs : (depths T)[j]'hj₁ = (depths T')[j + 1]'(by omega) := by
              have hq : (depths T)[j]? = some ((depths T')[j + 1]'(by omega)) := by
                rw [hT_depths_eq, List.append_assoc, List.append_assoc,
                  List.getElem?_append_right (by omega), hlen1,
                  List.getElem?_append_left (by omega),
                  List.getElem?_eq_getElem (by omega), List.getElem_take, List.getElem_drop]
                congr 2; omega
              rw [List.getElem?_eq_getElem hj₁] at hq; exact Option.some.inj hq
            have hrhs := hextract_val (j + 1) 0 (by omega) (by
              have hna : ¬ j + 1 < a := by omega
              have hne : j + 1 ≠ a := by omega
              have hle : j + 1 ≤ k := by omega
              simp [φ, hna, hne, hle, CodeTree.leafDepths])
            rw [hlhs, hrhs, zero_add]
          · by_cases h3 : j = k
            · subst h3
              have hlhs : (depths T)[k]'hj₁ = dz + 1 := by
                have hlen12 :
                    ((depths T').take A.length ++
                      ((depths T').drop (A.length + 1)).take B.length).length = k := by
                  rw [List.length_append, hlen1, hlen2]
                have hq : (depths T)[k]? = some (dz + 1) := by
                  rw [hT_depths_eq, List.append_assoc,
                    List.getElem?_append_right (by omega), hlen12, Nat.sub_self]
                  rfl
                rw [List.getElem?_eq_getElem hj₁] at hq; exact Option.some.inj hq
              have hrhs := hextract_val a 1 (by omega) (by simp [φ, CodeTree.leafDepths])
              rw [hlhs, hrhs, Nat.add_comm]
            · by_cases h4 : j = k + 1
              · subst h4
                have hlhs : (depths T)[k + 1]'hj₁ = dz + 1 := by
                  have hlen12 :
                      ((depths T').take A.length ++
                        ((depths T').drop (A.length + 1)).take B.length).length = k := by
                    rw [List.length_append, hlen1, hlen2]
                  have hq : (depths T)[k + 1]? = some (dz + 1) := by
                    rw [hT_depths_eq, List.append_assoc,
                      List.getElem?_append_right (by omega), hlen12, Nat.add_sub_cancel_left]
                    rfl
                  rw [List.getElem?_eq_getElem hj₁] at hq; exact Option.some.inj hq
                have hrhs := hextract_val a 1 (by omega) (by simp [φ, CodeTree.leafDepths])
                rw [hlhs, hrhs, Nat.add_comm]
              · have hlhs : (depths T)[j]'hj₁ = (depths T')[j - 1]'(by omega) := by
                  have hlen123 :
                      ((depths T').take A.length ++
                        ((depths T').drop (A.length + 1)).take B.length ++
                        [dz + 1, dz + 1]).length = k + 2 := by
                    rw [List.length_append, List.length_append, hlen1, hlen2]; rfl
                  have hq : (depths T)[j]? = some ((depths T')[j - 1]'(by omega)) := by
                    rw [hT_depths_eq,
                      List.getElem?_append_right (by omega), hlen123,
                      List.getElem?_eq_getElem
                        (by rw [List.length_drop, hT'_dlen, hws'_len]; omega),
                      List.getElem_drop]
                    congr 2; omega
                  rw [List.getElem?_eq_getElem hj₁] at hq; exact Option.some.inj hq
                have hrhs := hextract_val (j - 1) 0 (by omega) (by
                  have hna : ¬ j - 1 < a := by omega
                  have hne : j - 1 ≠ a := by omega
                  have hgt : ¬ j - 1 ≤ k := by omega
                  have hsub : j - 1 + 1 = j := by omega
                  simp [φ, hna, hne, hgt, hsub, CodeTree.leafDepths])
                rw [hlhs, hrhs, zero_add]
      exact ⟨t₁, ht₁_p1, ht₁_nd, ht₁_mem, T, hT_opt, hT_depths⟩

/-- **Garsia–Wachs (1977) full specification**: for every nonempty symbol list `xs` and nonnegative
weight function `w`, Phase 1 produces a realizable depth assignment `ds = gwDepths w xs`, Phase 2
(`buildFromDepths`) succeeds and reconstructs an alphabetic tree `t = garsiaWachs w xs` preserving
exact left-to-right leaf order (`t.leaves = xs`) and exact per-leaf depths (`t.leafDepths = ds`),
and `t` is optimal among all alphabetic binary trees on `xs`. -/
theorem garsiaWachs_spec {α β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (w : α → β) {xs : List α} (hne : xs ≠ []) (hw : ∀ a ∈ xs, 0 ≤ w a) :
    ∃ ds t,
      gwDepths w xs = some ds ∧
      garsiaWachs w xs = some t ∧
      t.leaves = xs ∧
      t.leafDepths = ds ∧
      IsAlphabeticOptimal w xs t := by
  set ws := xs.map w
  have hws_ne : ws ≠ [] := by simp [ws, hne]
  have hws_nn : ∀ b ∈ ws, 0 ≤ b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hw a ha
  obtain ⟨t₁, ht₁_p1, _, _, T, hT_opt, hT_depths⟩ :=
    gwPhase1_optimal_weights ws.length ws rfl hws_ne hws_nn
  have hmapIdx_eq : (xs.mapIdx fun i a => (⟨.leaf i, w a⟩ : WeightedTree ℕ β)) =
      (ws.mapIdx fun i b => (⟨.leaf i, b⟩ : WeightedTree ℕ β)) := by
    apply List.ext_getElem (by simp [ws])
    intro i hi₁ hi₂
    simp [ws]
  have hgwD : gwDepths w xs = some (xs.zip (extractDepths xs.length t₁)) := by
    unfold gwDepths
    rw [hmapIdx_eq, ht₁_p1]
    rfl
  have hlen_T : xs.length = T.leaves.length := by rw [hT_opt.1]; simp [ws]
  let t : CodeTree α := replaceLeaves T xs hlen_T
  have ht_leaves : t.leaves = xs := leaves_replaceLeaves T xs hlen_T
  have ht_ld : t.leafDepths = xs.zip (extractDepths xs.length t₁) := by
    rw [leafDepths_replaceLeaves T xs hlen_T, hT_depths, show ws.length = xs.length by simp [ws]]
  have hbuild : buildFromDepths (xs.zip (extractDepths xs.length t₁)) = some t :=
    buildFromDepths_eq_some_iff.mpr ht_ld
  have hgw : garsiaWachs w xs = some t := by
    unfold garsiaWachs
    rw [hgwD, Option.bind_some, hbuild]
  have hwpl_map : ∀ (u : CodeTree α), (u.map w).weightedPathLength id = u.weightedPathLength w := by
    intro u
    induction u with
    | leaf a => rfl
    | branch l r ihl ihr =>
      simp [CodeTree.map, CodeTree.weightedPathLength_branch, CodeTree.weight_map _ (fun _ => rfl),
        ihl, ihr]
  have ht_wpl : t.weightedPathLength w = T.weightedPathLength id := by
    have hmap_T : t.map w = T := by
      have hgo : ∀ (u : CodeTree β) (ys : List α) (h : ys.length = u.leaves.length),
          ys.map w = u.leaves → (replaceLeaves u ys h).map w = u := by
        intro u
        induction u with
        | leaf b =>
          intro ys h hmap
          rcases ys with _ | ⟨a, _ | ⟨_, _⟩⟩
          · simp at h
          · simp only [replaceLeaves, CodeTree.map]
            simp only [CodeTree.leaves_leaf, List.map_cons, List.map_nil, List.cons.injEq] at hmap
            rw [hmap.1]
          · simp at h
        | branch l r ihl ihr =>
          intro ys h hmap
          simp only [CodeTree.leaves_branch, List.length_append] at h
          have htake_len : (ys.take l.leaves.length).length = l.leaves.length := by simp; omega
          have hdrop_len : (ys.drop l.leaves.length).length = r.leaves.length := by simp; omega
          have hsplit : (ys.take l.leaves.length).map w ++ (ys.drop l.leaves.length).map w =
              l.leaves ++ r.leaves := by
            rw [← List.map_append, List.take_append_drop, hmap]; rfl
          have hinj := List.append_inj hsplit (by simp; omega)
          simp only [replaceLeaves, CodeTree.map]
          rw [ihl _ htake_len hinj.1, ihr _ hdrop_len hinj.2]
      exact hgo T xs hlen_T hT_opt.1.symm
    rw [← hwpl_map t, hmap_T]
  have ht_opt : IsAlphabeticOptimal w xs t := by
    refine ⟨ht_leaves, fun t' ht' => ?_⟩
    rw [ht_wpl, ← hwpl_map t']
    exact hT_opt.2 (t'.map w) (by rw [CodeTree.leaves_map, ht'])
  exact ⟨xs.zip (extractDepths xs.length t₁), t, hgwD, hgw, ht_leaves, ht_ld, ht_opt⟩

/-- **Exact optimality of Garsia–Wachs**: whenever `garsiaWachs w xs = some t` for nonnegative
weights `w`, `t` is an optimal alphabetic binary tree for `(w, xs)`. -/
theorem isAlphabeticOptimal_garsiaWachs {α β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {w : α → β} {xs : List α} {t : CodeTree α}
    (h : garsiaWachs w xs = some t) (hw : ∀ a ∈ xs, 0 ≤ w a) :
    IsAlphabeticOptimal w xs t := by
  cases xs with
  | nil => simp [garsiaWachs, gwDepths, gwPhase1, gwPhase1Fuel] at h
  | cons a as =>
    obtain ⟨_, t', _, hgw, _, _, hopt⟩ := garsiaWachs_spec w (List.cons_ne_nil a as) hw
    rw [hgw, Option.some.injEq] at h
    exact h ▸ hopt

/-- **End-to-end bridge to `OptimalBST.optCost`**: for every nonnegative leaf-weight sequence
`q : ℕ → β`, `garsiaWachs q (List.range (n + 1))` succeeds and attains exact minimum cost
`OptimalBST.optCost (OptimalBST.knuthWeight (fun _ => 0) q) 0 n`. -/
theorem weightedPathLength_garsiaWachs_eq_optCost {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (q : ℕ → β) (n : ℕ) (hq : ∀ i ≤ n, 0 ≤ q i) :
    ∃ t : CodeTree ℕ,
      garsiaWachs q (List.range (n + 1)) = some t ∧
      t.weightedPathLength q =
        OptimalBST.optCost (OptimalBST.knuthWeight (fun _ => 0) q) 0 n := by
  have hne : List.range (n + 1) ≠ [] := List.ne_nil_of_length_pos (by simp)
  have hnn : ∀ i ∈ List.range (n + 1), 0 ≤ q i := by
    intro i hi; rw [List.mem_range] at hi; exact hq i (by omega)
  obtain ⟨_, t, _, hgw, _, _, hopt⟩ := garsiaWachs_spec q hne hnn
  exact ⟨t, hgw, weightedPathLength_eq_optCost_of_isAlphabeticOptimal q n hopt⟩

end Cslib.Algorithms.Lean.Huffman
