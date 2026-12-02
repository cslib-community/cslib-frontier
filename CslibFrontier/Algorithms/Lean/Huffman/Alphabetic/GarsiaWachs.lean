/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Nodup

/-!
# Pure-List Two-Phase Garsia–Wachs Algorithm (Milestone Step Toward `#9320`)

This module is an unregistered milestone step toward `#9320`: it implements a pure-list two-phase
Garsia–Wachs algorithm (`garsiaWachs`) after [GarsiaWachs1977], [Kingston1988], and
[Filliatre2008] for constructing an optimal alphabetic binary `CodeTree α` on any nonempty leaf
sequence `xs : List α` with nonnegative weights `w : α → β` over an ordered cancellative additive
commutative monoid `β` (`ℕ`, `ℤ`, `ℚ`, `ℝ`, ...), and proves exact alphabetic optimality
(`garsiaWachs_spec`, `isAlphabeticOptimal_garsiaWachs`) together with pure-list operation counts.

It is not yet the registered cited endpoint of `#9320`: primary-source verification/registration of
[GarsiaWachs1977] / [Kingston1988] / [Filliatre2008] and an `O(n log n)` balanced-tree / Word-RAM
Phase 1 implementation remain open on `#9320`.

## Algorithm overview

1. **Phase 1 (`gwPhase1`):** starting from indexed leaves `[(leaf 0, w xs[0]), ...]`, repeatedly
   locate the leftmost locally minimal adjacent pair `(x, y)` (the smallest index `k` with
   `k + 2 = m` or `w_k ≤ w_{k+2}`), combine `(x, y)` into `branch x y` of weight `w_k + w_{k+1}`,
   and reinsert it immediately after the rightmost element to its left with weight
   `≥ w_k + w_{k+1}` (or at the front if none exists). This performs exact `n - 1` merges
   (`gwPhase1Merges_eq`).
2. **Depth extraction (`gwDepths`):** read off the per-index leaf depth `d_i` of every leaf
   `i < n` from `t₁.leafDepths` in a single linear pass over `t₁.leafDepths`.
3. **Phase 2 (`buildFromDepths` from `Alphabetic.Basic`):** reconstruct the unique alphabetic
   `CodeTree α` whose left-to-right leaves are `xs` and whose leaf depths are `[d_0, ..., d_{n-1}]`
   in exact `2 * n - 1` `pushMerge` calls (`buildFromDepths_steps_eq`).

## Complexity accounting (pure functional list implementation)

This module proves pure structural operation counts of the functional Lean implementation and makes
no machine-level Word-RAM or Turing-machine running-time claim:
* **Phase 1 (`gwPhase1`):** performs exact `n - 1` merges (`gwPhase1Merges_eq`) and at most
  `(n - 1) * (n - 2)` weight comparisons (`gwPhase1Comparisons_le`) in this pure-list formulation
  (quadratic in the worst case, matching Filliâtre's functional list architecture; achieving
  `O(n log n)` total operations requires storing the 2-decreasing prefix in a balanced tree or
  priority queue and remains open on `#9320`).
* **Phase 2 (`buildFromDepths`):** performs exact `2 * n - 1` `pushMerge` calls (`n - 1` sibling
  merges), proved in `Alphabetic.Basic` (`buildFromDepths_steps_eq`).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.gwPhase1`: Phase 1 combine-and-reinsert merge loop.
* `Cslib.Algorithms.Lean.Huffman.gwPhase1Merges`, `gwPhase1Comparisons`: exact merge and weight
  comparison counts of Phase 1.
* `Cslib.Algorithms.Lean.Huffman.gwDepths`: Phase 1 per-leaf depth assignment for `(w, xs)`.
* `Cslib.Algorithms.Lean.Huffman.garsiaWachs`: end-to-end pure-list two-phase Garsia–Wachs
  algorithm.

## Main results

* `Cslib.Algorithms.Lean.Huffman.gwPhase1Merges_eq`, `gwPhase1Comparisons_le`: exact `n - 1`
  merges and `≤ (n - 1) * (n - 2)` weight comparisons for pure-list Phase 1.
* `Cslib.Algorithms.Lean.Huffman.garsiaWachs_spec`: step theorem proving that Phase 2 always
  succeeds on Phase 1's depths for any nonempty `xs` with nonnegative weights, preserving exact
  leaves `t.leaves = xs`, exact per-leaf depths `t.leafDepths = ds`, and achieving
  `IsAlphabeticOptimal w xs t`.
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
private def gwFind {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)] :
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
private def gwReinsert {γ β : Type*} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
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
private def gwStep {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (F : List (WeightedTree γ β)) : Option (List (WeightedTree γ β)) :=
  match gwFind [] F with
  | none => none
  | some (revPre, x, y, suf) =>
    let m : WeightedTree γ β := ⟨.branch x.tree y.tree, x.wt + y.wt⟩
    let res := gwReinsert m revPre []
    some (res.1 ++ m :: res.2 ++ suf)

/-- Fuel-driven Phase 1 loop of Garsia–Wachs. -/
private def gwPhase1Fuel {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)] :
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
def gwPhase1 {γ β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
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
private def extractDepths (n : ℕ) (t : CodeTree ℕ) : List ℕ :=
  (t.leafDepths.foldl (fun arr p => arr.setIfInBounds p.1 p.2) (Array.replicate n 0)).toList

/-- Phase 1 depth assignment of the pure-list Garsia–Wachs algorithm for symbol list `xs` and
weight function `w`: pairs each symbol `xs[i]` with the depth of leaf `i` in the Phase 1 tree. -/
def gwDepths {α β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (w : α → β) (xs : List α) : Option (List (α × ℕ)) :=
  (gwPhase1 (xs.mapIdx fun i a => ⟨.leaf i, w a⟩)).map fun t₁ =>
    xs.zip (extractDepths xs.length t₁)

/-- Pure-list two-phase Garsia–Wachs algorithm (step toward `#9320`, after [GarsiaWachs1977] and
[Filliatre2008]): runs Phase 1 on indexed leaves, extracts per-leaf depths in one linear pass, and
reconstructs the unique alphabetic `CodeTree α` via Phase 2 (`buildFromDepths`). -/
def garsiaWachs {α β : Type*} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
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
    rcases t with _ | ⟨b, _ | ⟨c, cs⟩⟩
    · simp at h2
    · exact ⟨acc, a, b, [], rfl, by simp, fun i hi => by simp at hi, fun _ _ h => nomatch h⟩
    · simp only [gwFind]
      split_ifs with hle
      · exact ⟨acc, a, b, c :: cs, rfl, by simp, fun i hi => by simp at hi,
          fun z zs h => (List.cons.inj h).1 ▸ hle⟩
      · have hlt : c.wt < a.wt := lt_of_not_ge hle
        obtain ⟨revPre, x, y, suf, hfind, hcat, h2dec, hsuf⟩ := ih (a :: acc) (by simp)
        have hlen_ge : acc.length + 1 ≤ revPre.length := (gwFind_length_eq hfind).1
        have hcat_acc : revPre.reverse ++ (x :: y :: suf) =
            (acc.reverse ++ [a]) ++ (b :: c :: cs) := by
          simpa [List.reverse_cons, List.append_assoc] using hcat
        have htake : revPre.reverse.take (acc.length + 1) = acc.reverse ++ [a] := by
          have ht := congrArg (List.take (acc.length + 1)) hcat_acc
          rwa [List.take_append_of_le_length (by simp; omega), List.take_left' (by simp)] at ht
        have hdrop_eq : revPre.reverse.drop acc.length ++ [x, y] =
            a :: (revPre.reverse.drop (acc.length + 1) ++ [x, y]) := by
          have hrev := List.take_append_drop (acc.length + 1) revPre.reverse
          rw [htake] at hrev
          conv_lhs => rw [← hrev, List.append_assoc]
          simp
        have hcat' : (revPre.reverse.drop (acc.length + 1) ++ [x, y]) ++ suf = b :: c :: cs := by
          have h1 := congrArg (List.drop (acc.length + 1)) hcat_acc
          rw [List.drop_append_of_le_length (by simp; omega), List.drop_left' (by simp)] at h1
          simpa [List.append_assoc] using h1
        have hhead_eq : (revPre.reverse.drop (acc.length + 1) ++ [x, y]).take 2 = [b, c] := by
          have h1 := congrArg (List.take 2) hcat'
          rwa [List.take_append_of_le_length (by simp)] at h1
        refine ⟨revPre, x, y, suf, hfind, by simpa [List.append_assoc] using hcat, ?_, hsuf⟩
        intro i hi
        simp only [hdrop_eq] at hi ⊢
        cases i with
        | zero =>
          have h2nd : (revPre.reverse.drop (acc.length + 1) ++ [x, y])[1]'(by
              simp only [List.length_cons] at hi; omega) = c := by
            have hget := congrArg (·[1]?) hhead_eq
            rw [List.getElem?_take_of_lt (by omega),
              List.getElem?_eq_getElem (by simp only [List.length_cons] at hi; omega)] at hget
            exact Option.some.inj hget
          simpa [h2nd] using hlt
        | succ j =>
          exact h2dec j (by simp only [List.length_cons] at hi ⊢; omega)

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
    · exact ⟨by simp [List.append_assoc], fun ha => by simpa [List.reverse_cons] using hle, hskip⟩
    · have hskip' : ∀ b ∈ u :: skipped, b.wt < m.wt := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        exacts [lt_of_not_ge hle, hskip b hb']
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
  refine ⟨A, B, suf, x, y, by simpa [hAB, List.append_assoc] using hcat.symm,
    by simp [gwStep, hfind, m, hres], ?_, hsuf, hlast, hBlt⟩
  intro i hi
  have hAB' : A ++ B ++ [x, y] =
      revPre.reverse.drop ([] : List (WeightedTree γ β)).length ++ [x, y] := by simp [hAB]
  simp only [hAB'] at hi ⊢
  exact h2dec i hi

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
        have hG : (a :: b :: rest).length = m + 2 := rfl
        rw [hF'] at hih
        rw [hG] at hstep ⊢
        rw [show m + 2 - 2 = m by omega] at hstep ⊢
        rw [show m + 2 - 1 = m + 1 by omega]
        rw [show m + 1 - 1 = m by omega] at hih
        rcases hm : m with _ | k
        · simp [hm] at hstep hih ⊢; omega
        · rw [hm, show k + 1 + 1 - 2 = k by omega] at hih
          rw [hm] at hstep
          nlinarith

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

private theorem depths_branch {α : Type*} (l r : CodeTree α) :
    depths (.branch l r) = (depths l).map (· + 1) ++ (depths r).map (· + 1) := by
  simp [depths, CodeTree.leafDepths, List.map_map, Function.comp_def]

private theorem depths_join {α : Type*} (S : CodeTree (CodeTree α)) :
    depths S.join = (S.leafDepths.map fun p => (depths p.1).map (· + p.2)).flatten := by
  induction S with
  | leaf t => simp [CodeTree.join, depths, CodeTree.leafDepths]
  | branch l r ihl ihr =>
    rw [CodeTree.join, depths_branch, ihl, ihr]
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
    simp only [pairShiftRight, List.map_cons, List.sum_cons]
    rw [CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_branch]
    have h := congrArg (· + (x.weightedPathLength id + l.weightedPathLength id +
      (x.weight id + l.weight id))) hwpl
    rw [show x.weightedPathLength id + l.weightedPathLength id + (x.weight id + l.weight id) +
        ((pairShiftRight r ps).1.map (CodeTree.weightedPathLength id)).sum +
        (pairShiftRight r ps).2.weightedPathLength id + (pairShiftRight r ps).2.weight id =
      ((pairShiftRight r ps).1.map (CodeTree.weightedPathLength id)).sum +
        (pairShiftRight r ps).2.weightedPathLength id + (pairShiftRight r ps).2.weight id +
        (x.weightedPathLength id + l.weightedPathLength id + (x.weight id + l.weight id)) by ac_rfl,
      h]
    ac_rfl

/-- Mirror reflection of a `CodeTree`, swapping left and right subtrees recursively. -/
private def mirror {α : Type*} : CodeTree α → CodeTree α
  | .leaf a => .leaf a
  | .branch l r => .branch (mirror r) (mirror l)

private theorem mirror_mirror {α : Type*} (t : CodeTree α) : mirror (mirror t) = t := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [mirror, ihl, ihr]

private theorem leafDepths_mirror {α : Type*} (t : CodeTree α) :
    (mirror t).leafDepths = t.leafDepths.reverse := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [mirror, CodeTree.leafDepths, ihl, ihr, List.map_reverse]

private theorem leafDepths_map {α γ : Type*} (f : α → γ) (t : CodeTree α) :
    (t.map f).leafDepths = t.leafDepths.map fun p => (f p.1, p.2) := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr =>
    simp [CodeTree.map, CodeTree.leafDepths, ihl, ihr, List.map_map, Function.comp_def]

private theorem leaves_mirror {α : Type*} (t : CodeTree α) :
    (mirror t).leaves = t.leaves.reverse := by
  rw [← CodeTree.map_fst_leafDepths, leafDepths_mirror, List.map_reverse,
    CodeTree.map_fst_leafDepths]

private theorem depths_mirror {α : Type*} (t : CodeTree α) :
    depths (mirror t) = (depths t).reverse := by
  simp [depths, leafDepths_mirror]

private theorem weight_mirror {α β : Type*} [AddCommMonoid β] (w : α → β) (t : CodeTree α) :
    (mirror t).weight w = t.weight w := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [mirror, ihl, ihr, add_comm]

private theorem weightedPathLength_mirror {α β : Type*} [AddCommMonoid β]
    (w : α → β) (t : CodeTree α) :
    (mirror t).weightedPathLength w = t.weightedPathLength w := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr =>
    simp only [mirror, CodeTree.weightedPathLength_branch, ihl, ihr, weight_mirror]
    ac_rfl

private theorem isAlphabeticOptimal_mirror {α β : Type*} [AddCommMonoid β] [LE β]
    {w : α → β} {xs : List α} {T : CodeTree α} (hopt : IsAlphabeticOptimal w xs T) :
    IsAlphabeticOptimal w xs.reverse (mirror T) := by
  refine ⟨by rw [leaves_mirror, hopt.1], fun t' ht' => ?_⟩
  rw [weightedPathLength_mirror, ← weightedPathLength_mirror w t']
  exact hopt.2 (mirror t') (by rw [leaves_mirror, ht', List.reverse_reverse])

private theorem cutAtDepth_mirror {α : Type*} (d : ℕ) (t : CodeTree α) :
    cutAtDepth d (mirror t) = mirror ((cutAtDepth d t).map mirror) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | leaf _ => rfl
    | branch l r => simp [mirror, cutAtDepth, CodeTree.map, ih]

private theorem leafDepths_cutAtDepth_mirror {α : Type*} (d : ℕ) (t : CodeTree α) :
    (cutAtDepth d (mirror t)).leafDepths =
      ((cutAtDepth d t).leafDepths.map fun p => (mirror p.1, p.2)).reverse := by
  rw [cutAtDepth_mirror, leafDepths_mirror, leafDepths_map]

/-- Tree-split lemma (`splitInsert_le`): for any `U : CodeTree β` whose leaves split into `X ++ Y`
with `X ≠ []`, `0 ≤` all weights, and `z ≤ X.getLast hX`, there exist `U_L, U_R` with
`U_L.leaves = X`, `U_R.leaves = z :: Y`, and `U_L.wpl + U_R.wpl ≤ U.wpl`. -/
private theorem splitInsert_le {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    (U : CodeTree β) {X Y : List β} (z : β)
    (hXY : U.leaves = X ++ Y) (hX : X ≠ [])
    (hnonneg : ∀ a ∈ U.leaves, 0 ≤ a) (hz : z ≤ X.getLast hX) :
    ∃ U_L U_R : CodeTree β,
      U_L.leaves = X ∧ U_R.leaves = z :: Y ∧
      U_L.weightedPathLength id + U_R.weightedPathLength id ≤ U.weightedPathLength id := by
  by_cases hY : Y = []
  · subst hY
    exact ⟨U, .leaf z, by simpa using hXY, rfl, by simp⟩
  · induction U generalizing X Y with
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
      have hz_sum : z ≤ X.sum := hz.trans (List.single_le_sum hnnX _ (List.getLast_mem hX))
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
        obtain ⟨A_L, A_R, hAL, hAR, hAwpl⟩ := ihA hA_split hX hnnA hz hY₁_ne
        refine ⟨A_L, .branch A_R B, hAL, by simp [hAR, hY_eq], ?_⟩
        have hAR_wt : A_R.weight id ≤ A.weight id := by
          rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hAR, hA_split,
            List.map_id, List.map_id, List.sum_cons, List.sum_append]
          exact add_le_add hz_sum le_rfl
        simp only [CodeTree.weightedPathLength_branch]
        have hle := add_le_add (add_le_add hAwpl (le_refl (B.weightedPathLength id)))
          (add_le_add hAR_wt (le_refl (B.weight id)))
        simpa only [add_assoc, add_comm, add_left_comm] using hle
      · have ⟨hXA, hYB⟩ := List.append_inj hXY.symm heq
        refine ⟨A, .branch (.leaf z) B, hXA.symm, by simp [hYB], ?_⟩
        have hzA : z ≤ A.weight id := by
          rw [CodeTree.weight_eq_sum_leaves, ← hXA, List.map_id]
          exact hz_sum
        simp only [CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
          CodeTree.weight_leaf, zero_add, id_eq]
        have hle := add_le_add (le_refl (A.weightedPathLength id + B.weightedPathLength id))
          (add_le_add hzA (le_refl (B.weight id)))
        simpa only [add_assoc, add_comm, add_left_comm] using hle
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
        obtain ⟨B_L, B_R, hBL, hBR, hBwpl⟩ := ihB hB_split hX₂_ne hnnB hz₂ hY
        refine ⟨.branch A B_L, B_R, by simp [hBL, hX_split], hBR, ?_⟩
        have hBL_wt : B_L.weight id ≤ B.weight id := by
          rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hBL, hB_split,
            List.map_id, List.map_id, List.sum_append]
          have hYnn := List.sum_nonneg fun y hy => hnnB y (hB_split ▸ List.mem_append_right _ hy)
          simpa using add_le_add le_rfl hYnn
        simp only [CodeTree.weightedPathLength_branch]
        have hle := add_le_add (add_le_add (le_refl (A.weightedPathLength id)) hBwpl)
          (add_le_add (le_refl (A.weight id)) hBL_wt)
        simpa only [add_assoc, add_comm, add_left_comm] using hle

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
  have hget := depths_getElem_of_cutAtDepth (d := d) (T := T) (ldP := ldP ++ m₁) (ldQ := m₂ ++ ldQ)
    (u := .leaf a) (du := q.2)
    (by rw [hL, show q = (.leaf a, q.2) from Prod.ext hq_leaf rfl]; simp [List.append_assoc])
    (j := 0) (by simp)
  rw [Nat.add_zero, List.getElem?_eq_getElem hpos_lt_T] at hget
  have := Option.some.inj hget
  rw [show (depths (.leaf a))[0]'(by simp [depths, CodeTree.leafDepths]) = 0 from rfl,
    zero_add] at this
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
    have hget := depths_getElem_of_cutAtDepth hL (j := 0) (by simp)
    rw [List.getElem?_eq_getElem (by
      rw [depths_eq_flatDepths_cutAtDepth d T, hL, length_flatDepths, flatLeaves_append,
        flatLeaves_cons, List.length_append, List.length_append]
      simp)] at hget
    have := Option.some.inj hget
    rw [show (depths (.leaf a))[0]'(by simp [depths, CodeTree.leafDepths]) = 0 from rfl,
      zero_add] at this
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

private theorem sum_weight_eq_sum_flatten_leaves {β : Type*} [AddCommMonoid β]
    (L : List (CodeTree β)) :
    (L.map (CodeTree.weight id)).sum = (L.map CodeTree.leaves).flatten.sum := by
  induction L with
  | nil => simp
  | cons t ts ih => simp [ih, CodeTree.weight_eq_sum_leaves]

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
    rw [sum_weight_eq_sum_flatten_leaves V, sum_weight_eq_sum_flatten_leaves U, hV_leaves]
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
  have hlt_of_eq : ∀ {a b c d' : β}, a + b = c + d' → d' < b → a < c := fun {a _ _ _} h hlt =>
    lt_of_add_lt_add_right (h ▸ add_lt_add_right hlt a)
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
    have h1 : (V.map (CodeTree.weightedPathLength id)).sum + R.weight id =
        (U.map (CodeTree.weightedPathLength id)).sum + v.weight id := by
      simp only [V, U, ps', List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, add_zero, List.map_map, Function.comp_def] at hwpl ⊢
      have hlast' : (pairShiftRight v (ps ++ [(L, R)])).2 = R := hlast
      rw [hlast'] at hwpl ⊢
      rw [hwpl]; ac_rfl
    exact contradiction_of_uniform_slice_wpl_lt hopt hld (by simp [V, ps', hlen])
      (by simpa [V, U, ps', List.map_append, List.flatten_append, List.map_map,
        Function.comp_def] using hleaves)
      (hlt_of_eq h1 hR_gt)
  · obtain ⟨hlen, hleaves, hwpl⟩ := pairShiftRight_spec v ps
    let res := pairShiftRight v ps
    let U := v :: ps.map (fun p => CodeTree.branch p.1 p.2) ++ [.branch (.branch P_L P_R) R]
    let V := res.1 ++ [.branch res.2 P_L, .branch P_R R]
    have hV_leaves : (V.map CodeTree.leaves).flatten = (U.map CodeTree.leaves).flatten := by
      simp only [V, U, res, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
        List.map_nil, List.flatten_nil, List.append_nil, CodeTree.leaves_branch, List.map_map,
        Function.comp_def]
      simp only [← List.append_assoc]
      rw [hleaves]
      simp [List.append_assoc]
    have h1 : (V.map (CodeTree.weightedPathLength id)).sum + (P_L.weight id + P_R.weight id) =
        (U.map (CodeTree.weightedPathLength id)).sum + v.weight id := by
      simp only [V, U, res, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, add_zero, CodeTree.weightedPathLength_branch,
        CodeTree.weight_branch, List.map_map, Function.comp_def] at hwpl ⊢
      set s1 := ((pairShiftRight v ps).1.map (CodeTree.weightedPathLength id)).sum
      set w2 := (pairShiftRight v ps).2.weightedPathLength id
      set wt2 := (pairShiftRight v ps).2.weight id
      set extra := P_L.weightedPathLength id + P_R.weightedPathLength id + R.weightedPathLength id +
        (P_L.weight id + P_R.weight id) + (P_L.weight id + P_R.weight id + R.weight id)
      have h := congrArg (· + extra) hwpl
      rw [show s1 + (w2 + P_L.weightedPathLength id + (wt2 + P_L.weight id) +
          (P_R.weightedPathLength id + R.weightedPathLength id + (P_R.weight id + R.weight id))) +
          (P_L.weight id + P_R.weight id) = s1 + w2 + wt2 + extra by dsimp only [extra]; ac_rfl, h]
      dsimp only [extra]; ac_rfl
    exact contradiction_of_uniform_slice_wpl_lt hopt hld (by simp [V, res, hlen]) hV_leaves
      (hlt_of_eq h1 (by simpa [CodeTree.weight_branch] using hL_gt))

/-- **Shared leftward-shift contradiction lemma** (drives Part B1): dual of
`shiftRight_contradiction` via `mirror`. -/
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
  have hld' : (cutAtDepth d (mirror T)).leafDepths =
      (ldQ.map fun p => (mirror p.1, p.2)).reverse ++
        ((mirror v ::
          (ps.reverse.map fun p => (mirror p.2, mirror p.1)).map
            (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
          [CodeTree.branch (mirror R) (mirror L)]).map (·, d)) ++
        (ldP.map fun p => (mirror p.1, p.2)).reverse := by
    rw [leafDepths_cutAtDepth_mirror, hld]
    simp [mirror, List.map_reverse, List.map_map, Function.comp_def, List.append_assoc]
  refine shiftRight_contradiction (isAlphabeticOptimal_mirror hopt) hld' ?_
  rcases himp with hL_gt | ⟨L', R', rfl, hR_gt⟩
  · left; simpa [weight_mirror] using hL_gt
  · right; exact ⟨mirror R', mirror L', rfl, by simpa [weight_mirror] using hR_gt⟩

/-! ## Step A0: Equalizing depths of an adjacent locally minimal pair -/

private theorem getElem_depths_branch_left {α : Type*} (l r : CodeTree α) {i : ℕ}
    (hi : i < l.leaves.length)
    (hbr : i < (depths (.branch l r)).length := by
      rw [length_depths, CodeTree.leaves_branch, List.length_append]; omega) :
    (depths (.branch l r))[i]'hbr = (depths l)[i]'(by rw [length_depths]; exact hi) + 1 := by
  simp only [depths_branch]
  rw [List.getElem_append_left (by rw [List.length_map, length_depths]; exact hi), List.getElem_map]

private theorem getElem_depths_branch_right {α : Type*} (l r : CodeTree α) {i : ℕ}
    (hge : l.leaves.length ≤ i) (hi : i - l.leaves.length < r.leaves.length)
    (hbr : i < (depths (.branch l r)).length := by
      rw [length_depths, CodeTree.leaves_branch, List.length_append]; omega) :
    (depths (.branch l r))[i]'hbr =
      (depths r)[i - l.leaves.length]'(by rw [length_depths]; exact hi) + 1 := by
  simp only [depths_branch]
  rw [List.getElem_append_right (by rw [List.length_map, length_depths]; exact hge),
    List.getElem_map]
  simp only [List.length_map, length_depths]

private theorem getElem_leaves_branch_left {α : Type*} (l r : CodeTree α) {i : ℕ}
    (hi : i < l.leaves.length)
    (hbr : i < (CodeTree.branch l r).leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]; omega) :
    (CodeTree.branch l r).leaves[i]'hbr = l.leaves[i]'hi := by
  simp only [CodeTree.leaves_branch, List.getElem_append_left hi]

private theorem getElem_leaves_branch_right {α : Type*} (l r : CodeTree α) {i : ℕ}
    (hge : l.leaves.length ≤ i) (hi : i - l.leaves.length < r.leaves.length)
    (hbr : i < (CodeTree.branch l r).leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]; omega) :
    (CodeTree.branch l r).leaves[i]'hbr = r.leaves[i - l.leaves.length]'hi := by
  simp only [CodeTree.leaves_branch, List.getElem_append_right hge]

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
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    have hsub :
        (CodeTree.branch l r).leaves.length - 1 - l.leaves.length = r.leaves.length - 1 := by
      omega
    have hd_eq : (depths (.branch l r))[(CodeTree.branch l r).leaves.length - 1]'(by
          rw [length_depths]; have := (CodeTree.branch l r).one_le_length_leaves; omega) =
        (depths r)[r.leaves.length - 1]'(by rw [length_depths]; omega) + 1 := by
      rw [getElem_depths_branch_right l r (by omega) (by omega)]; simp only [hsub]
    have hx_eq : (CodeTree.branch l r).leaves[(CodeTree.branch l r).leaves.length - 1]'(by
          have := (CodeTree.branch l r).one_le_length_leaves; omega) =
        r.leaves[r.leaves.length - 1]'(by omega) := by
      rw [getElem_leaves_branch_right l r (by omega) (by omega)]; simp only [hsub]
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
      have hc_le : r.leaves[0]'(by omega) ≤ r.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, List.map_id]
        exact List.single_le_sum hr_nn _ (List.getElem_mem _)
      refine ⟨r.weight id, by simpa [CodeTree.leaves_branch, CodeTree.leaves_leaf] using hc_le,
        by simp [deleteLeftmost], by simp [deleteLeftmost, add_comm], ?_⟩
      simp only [deleteLeftmost, CodeTree.weightedPathLength_branch,
        CodeTree.weightedPathLength_leaf, CodeTree.weight_leaf, zero_add, id_eq, depths,
        CodeTree.leafDepths, List.map_append, List.map_cons, List.map_nil, List.cons_append,
        List.getElem_cons_zero, one_nsmul, CodeTree.leaves_branch, CodeTree.leaves_leaf]
      ac_rfl
    | branch l₁ l₂ =>
      set L : CodeTree β := .branch l₁ l₂
      have h2l : 2 ≤ L.leaves.length := CodeTree.two_le_length_leaves_of_branch l₁ l₂
      have hl_nn : ∀ a ∈ L.leaves, 0 ≤ a := fun a ha =>
        hnn a (CodeTree.leaves_branch _ _ ▸ List.mem_append_left _ ha)
      obtain ⟨S_wt, hc_le, hl_leaves, hl_wt, hl_wpl⟩ := ihl h2l hl_nn
      have hdl : deleteLeftmost (.branch L r) = .branch (deleteLeftmost L) r := rfl
      have hlen_br : (CodeTree.branch L r).leaves.length = L.leaves.length + r.leaves.length := by
        rw [CodeTree.leaves_branch, List.length_append]
      have hd0 : (depths (.branch L r))[0]'(by rw [length_depths, hlen_br]; omega) =
          (depths L)[0]'(by rw [length_depths]; omega) + 1 :=
        getElem_depths_branch_left L r (by omega)
      have hy0 : (CodeTree.branch L r).leaves[0]'(by rw [hlen_br]; omega) =
          L.leaves[0]'(by omega) := getElem_leaves_branch_left L r (by omega)
      have hc1 : (CodeTree.branch L r).leaves[1]'(by rw [hlen_br]; omega) =
          L.leaves[1]'(by omega) := getElem_leaves_branch_left L r (by omega)
      change ∃ S_wt, (CodeTree.branch L r).leaves[1]'(by rw [hlen_br]; omega) ≤ S_wt ∧
        (deleteLeftmost (.branch L r)).leaves = (CodeTree.branch L r).leaves.tail ∧
        (deleteLeftmost (.branch L r)).weight id +
          (CodeTree.branch L r).leaves[0]'(by rw [hlen_br]; omega) =
            (CodeTree.branch L r).weight id ∧
        (CodeTree.branch L r).weightedPathLength id =
          (deleteLeftmost (.branch L r)).weightedPathLength id +
            ((depths (.branch L r))[0]'(by rw [length_depths, hlen_br]; omega)) •
              (CodeTree.branch L r).leaves[0]'(by rw [hlen_br]; omega) + S_wt
      refine ⟨S_wt, hc1 ▸ hc_le, ?_, ?_, ?_⟩
      · rw [hdl, CodeTree.leaves_branch, CodeTree.leaves_branch, hl_leaves,
          List.tail_append_of_ne_nil (List.ne_nil_of_length_pos (by omega))]
      · rw [hdl, CodeTree.weight_branch, CodeTree.weight_branch, hy0, ← hl_wt]; ac_rfl
      · rw [hdl, hd0, hy0, CodeTree.weightedPathLength_branch id L r,
          CodeTree.weightedPathLength_branch id (deleteLeftmost L) r, hl_wpl, ← hl_wt, succ_nsmul]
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
    · have hlt_l : (depths l)[k]'(by rw [length_depths]; omega) <
          (depths l)[k + 1]'(by rw [length_depths]; omega) := by
        rw [getElem_depths_branch_left l r (by omega),
          getElem_depths_branch_left l r (by omega)] at hlt; omega
      have hle_l : ∀ h2 : k + 2 < l.leaves.length, l.leaves[k]'(by omega) ≤ l.leaves[k + 2]'h2 := by
        intro h2; have h' := hle (by rw [hlen_br]; omega)
        rwa [getElem_leaves_branch_left l r (by omega), getElem_leaves_branch_left l r h2] at h'
      obtain ⟨l', hl'_leaves, hl'_wpl, hl'_eq⟩ := ihl hlt_m hnn_l hlt_l hle_l
      have hwt : l'.weight id = l.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hl'_leaves]
      have hlen_l' : ((depths l').map (· + 1)).length = l.leaves.length := by
        rw [List.length_map, length_depths, hl'_leaves]
      refine ⟨.branch l' r, by simp [hl'_leaves], by
        simp only [CodeTree.weightedPathLength_branch, hwt]
        exact add_le_add (add_le_add hl'_wpl le_rfl) le_rfl, by
        rw [depths_branch, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_map, hl'_eq]⟩
    · have h1l := l.one_le_length_leaves
      have h1r := r.one_le_length_leaves
      set dl := (depths l)[l.leaves.length - 1]'(by rw [length_depths]; omega)
      set dr := (depths r)[0]'(by rw [length_depths]; omega)
      have hlt_lr : dl < dr := by
        rw [getElem_depths_branch_left l r (by omega),
          getElem_depths_branch_right l r (by omega) (by omega)] at hlt
        have hk0 : k = l.leaves.length - 1 := by omega
        have hk1 : k + 1 - l.leaves.length = 0 := by omega
        simp only [hk1] at hlt
        simp only [hk0] at hlt
        exact Nat.lt_of_succ_lt_succ hlt
      have h2r : 2 ≤ r.leaves.length := by
        cases r with
        | leaf _ => simp [dr, depths, CodeTree.leafDepths] at hlt_lr
        | branch r₁ r₂ => exact CodeTree.two_le_length_leaves_of_branch r₁ r₂
      set y := r.leaves[0]'(by omega)
      set l' := graftRightmost y l
      set r' := deleteLeftmost r
      obtain ⟨hl'_leaves, hl'_depths, hl'_wt, hl'_wpl⟩ := graftRightmost_spec l y
      obtain ⟨S_wt, hc_le, hr'_leaves, hr'_wt, hr'_wpl⟩ := deleteLeftmost_spec r h2r hnn_r
      have hx_le_S : l.leaves[l.leaves.length - 1]'(by omega) ≤ S_wt := by
        have h' := hle (by rw [hlen_br]; omega)
        rw [getElem_leaves_branch_left l r (by omega),
          getElem_leaves_branch_right l r (by omega) (by omega)] at h'
        have hx_le_c : l.leaves[l.leaves.length - 1]'(by omega) ≤ r.leaves[1]'(by omega) := by
          convert h' using 2 <;> omega
        exact hx_le_c.trans hc_le
      have hleaves_eq : (CodeTree.branch l' r').leaves = (CodeTree.branch l r).leaves := by
        rw [CodeTree.leaves_branch, CodeTree.leaves_branch, hl'_leaves, hr'_leaves,
          List.append_assoc, List.singleton_append]
        cases hr : r.leaves with
        | nil => simp [hr] at h2r
        | cons a as => simp [y, hr]
      refine ⟨.branch l' r', hleaves_eq, ?_, ?_⟩
      · have hwt_eq : l'.weight id + r'.weight id = l.weight id + r.weight id := by
          change (graftRightmost y l).weight id + (deleteLeftmost r).weight id =
            l.weight id + r.weight id
          rw [hl'_wt, ← hr'_wt]; dsimp only [y]; ac_rfl
        have hnsmul : (dl + 1) • y ≤ dr • y :=
          nsmul_le_nsmul_left (hnn_r y (List.getElem_mem _)) (by omega)
        rw [CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_branch, hwt_eq,
          hl'_wpl, hr'_wpl]
        have hsum : l.weightedPathLength id + r'.weightedPathLength id +
              ((dl + 1) • y + l.leaves[l.leaves.length - 1]'(by omega)) ≤
            l.weightedPathLength id + r'.weightedPathLength id + (dr • y + S_wt) :=
          add_le_add le_rfl (add_le_add hnsmul hx_le_S)
        refine add_le_add ?_ le_rfl
        simpa only [add_assoc, add_comm, add_left_comm] using hsum
      · have hlen_dl : ((depths l).dropLast.map (· + 1)).length = k := by
          rw [List.length_map, List.length_dropLast, length_depths]; omega
        have hl'_d' : (depths l').map (· + 1) =
            ((depths l).dropLast.map (· + 1)) ++ [dl + 2, dl + 2] := by
          rw [hl'_depths, List.map_append]; rfl
        have h1 : (depths (.branch l' r'))[k]? = some (dl + 2) := by
          rw [depths_branch, hl'_d', List.append_assoc,
            List.getElem?_append_right (by omega), hlen_dl, Nat.sub_self]; rfl
        have h2 : (depths (.branch l' r'))[k + 1]? = some (dl + 2) := by
          rw [depths_branch, hl'_d', List.append_assoc,
            List.getElem?_append_right (by omega), hlen_dl, Nat.add_sub_cancel_left]; rfl
        rw [h1, h2]
    · set k' := k - l.leaves.length
      have hk' : k' + 1 < r.leaves.length := by omega
      have hlt_r : (depths r)[k']'(by rw [length_depths]; omega) <
          (depths r)[k' + 1]'(by rw [length_depths]; omega) := by
        rw [getElem_depths_branch_right l r (by omega) (by omega),
          getElem_depths_branch_right l r (by omega) (by omega)] at hlt
        simp only [show k + 1 - l.leaves.length = k' + 1 by omega] at hlt
        exact Nat.lt_of_succ_lt_succ hlt
      have hle_r : ∀ h2 : k' + 2 < r.leaves.length,
          r.leaves[k']'(by omega) ≤ r.leaves[k' + 2]'h2 := by
        intro h2; have h' := hle (by rw [hlen_br]; omega)
        rw [getElem_leaves_branch_right l r (by omega) (by omega),
          getElem_leaves_branch_right l r (by omega) (by omega)] at h'
        convert h' using 2; omega
      obtain ⟨r', hr'_leaves, hr'_wpl, hr'_eq⟩ := ihr hk' hnn_r hlt_r hle_r
      have hwt : r'.weight id = r.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hr'_leaves]
      refine ⟨.branch l r', by simp [hr'_leaves], by
        simp only [CodeTree.weightedPathLength_branch, hwt]
        exact add_le_add (add_le_add le_rfl hr'_wpl) le_rfl, by
        rw [depths_branch, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega), hlen_l, List.getElem?_map, List.getElem?_map,
          show k + 1 - l.leaves.length = k' + 1 by omega, hr'_eq]⟩

private theorem getElem_mirror_depths {α : Type*} (t : CodeTree α) {i : ℕ}
    (hi : i < (depths (mirror t)).length) :
    (depths (mirror t))[i]'hi =
      (depths t)[t.leaves.length - 1 - i]'(by
        rw [length_depths] at hi ⊢; rw [leaves_mirror, List.length_reverse] at hi; omega) := by
  simp only [depths_mirror, List.getElem_reverse, length_depths]

private theorem getElem_mirror_leaves {α : Type*} (t : CodeTree α) {i : ℕ}
    (hi : i < (mirror t).leaves.length) :
    (mirror t).leaves[i]'hi =
      t.leaves[t.leaves.length - 1 - i]'(by
        rw [leaves_mirror, List.length_reverse] at hi; omega) := by
  simp only [leaves_mirror, List.getElem_reverse]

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
    have hpos : 1 ≤ (depths T₁)[k]'(by rw [length_depths, hL]; omega) :=
      pos_of_mem_depths_of_two_le (by rw [hL]; omega) (List.getElem_mem _)
    have hqk : (depths T₁)[k]? =
        some (((depths T₁)[k]'(by rw [length_depths, hL]; omega) - 1) + 1) := by
      rw [List.getElem?_eq_getElem (by rw [length_depths, hL]; omega)]; congr 1; omega
    exact ⟨T₁, ⟨hL, fun t' ht' => hW.trans (hopt.2 t' ht')⟩,
      (depths T₁)[k]'(by rw [length_depths, hL]; omega) - 1, hqk, hE.symm.trans hqk⟩
  rcases lt_trichotomy
      ((depths T)[k]'(by rw [length_depths, hT_len]; omega))
      ((depths T)[k + 1]'(by rw [length_depths, hT_len]; omega)) with hlt | heq | hgt
  · obtain ⟨T₁, hL, hW, hE⟩ := levelRight_le T (by omega) (hT_leaves ▸ hnn) hlt
      (fun h2 => by simpa only [hT_leaves] using hright (by omega))
    exact hmk T₁ (hL.trans hT_leaves) hW hE
  · refine hmk T hT_leaves le_rfl ?_
    rw [List.getElem?_eq_getElem (by rw [length_depths, hT_len]; omega),
      List.getElem?_eq_getElem (by rw [length_depths, hT_len]; omega), heq]
  · let M := mirror T
    have hM_leaves : M.leaves = ws.reverse := by rw [leaves_mirror, hT_leaves]
    have hM_len : M.leaves.length = ws.length := by rw [hM_leaves, List.length_reverse]
    let m := ws.length - 2 - k
    have hlt_M : (depths M)[m]'(by rw [length_depths, hM_len]; omega) <
        (depths M)[m + 1]'(by rw [length_depths, hM_len]; omega) := by
      rw [getElem_mirror_depths, getElem_mirror_depths]
      simpa only [show T.leaves.length - 1 - m = k + 1 by omega,
        show T.leaves.length - 1 - (m + 1) = k by omega] using hgt
    have hle_M : ∀ h2 : m + 2 < M.leaves.length, M.leaves[m]'(by omega) ≤ M.leaves[m + 2]'h2 := by
      intro h2
      rw [getElem_mirror_leaves, getElem_mirror_leaves]
      have h' := hleft (by omega)
      convert h' using 1 <;> simp only [hT_leaves] <;> congr 1 <;> omega
    have hM_nn : ∀ a ∈ M.leaves, 0 ≤ a := fun a ha =>
      hnn a (List.mem_reverse.mp (hM_leaves ▸ ha))
    obtain ⟨M', hM'_leaves, hM'_wpl, hM'_eq⟩ := levelRight_le M (by omega) hM_nn hlt_M hle_M
    let T₁ := mirror M'
    have hT₁_leaves : T₁.leaves = ws := by
      rw [leaves_mirror, hM'_leaves, hM_leaves, List.reverse_reverse]
    have hT₁_wpl : T₁.weightedPathLength id ≤ T.weightedPathLength id := by
      simpa [T₁, M, weightedPathLength_mirror] using hM'_wpl
    have hM'_len : M'.leaves.length = ws.length := by rw [hM'_leaves, hM_len]
    have hT₁_eq : (depths T₁)[k]? = (depths T₁)[k + 1]? := by
      rw [List.getElem?_eq_getElem (by rw [length_depths, hT₁_leaves]; omega),
        List.getElem?_eq_getElem (by rw [length_depths, hT₁_leaves]; omega),
        getElem_mirror_depths, getElem_mirror_depths]
      have h1 : (depths M')[M'.leaves.length - 1 - k]? =
          (depths M')[M'.leaves.length - 1 - (k + 1)]? := by
        simpa only [show M'.leaves.length - 1 - k = m + 1 by omega,
          show M'.leaves.length - 1 - (k + 1) = m by omega] using hM'_eq.symm
      rw [List.getElem?_eq_getElem (by rw [length_depths]; omega),
        List.getElem?_eq_getElem (by rw [length_depths]; omega)] at h1
      exact h1
    exact hmk T₁ hT₁_leaves hT₁_wpl hT₁_eq

/-! ## Helpers for Claim A1, Theorem A, and Theorem B -/

private theorem exists_map_pair_of_snd_eq {α : Type*} (L : List (CodeTree α × ℕ)) (d : ℕ)
    (h : ∀ q ∈ L, q.2 = d) :
    ∃ U : List (CodeTree α), L = U.map (·, d) :=
  ⟨L.map Prod.fst, by
    rw [List.map_map]; conv_lhs => rw [← List.map_id L]
    exact List.map_congr_left fun q hq => Prod.ext rfl (h q hq)⟩

private theorem flatLeaves_map_pair {α : Type*} (U : List (CodeTree α)) (d : ℕ) :
    flatLeaves (U.map (·, d)) = (U.map CodeTree.leaves).flatten := by
  simp [flatLeaves, List.map_map, Function.comp_def]

private theorem getElem_add_next_le_sum {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {L : List β} (hnn : ∀ a ∈ L, 0 ≤ a)
    {j : ℕ} (hj : j + 1 < L.length) :
    L[j]'(by omega) + L[j + 1]'hj ≤ L.sum := by
  have hsplit : L = L.take j ++ L[j]'(by omega) :: L[j + 1]'hj :: L.drop (j + 2) := by
    conv_lhs => rw [← List.take_append_drop j L]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj]
  have hnn_take : 0 ≤ (L.take j).sum :=
    List.sum_nonneg fun a ha => hnn a (List.mem_of_mem_take ha)
  have hnn_drop : 0 ≤ (L.drop (j + 2)).sum :=
    List.sum_nonneg fun a ha => hnn a (List.mem_of_mem_drop ha)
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

/-- Combined `sliceRange`, `cutAtDepth_slice_depth_eq`, and `exists_map_pair_of_snd_eq`: slice
`(cutAtDepth d T).leafDepths` across `[lo, hi]` as `ldP ++ U.map (·, d) ++ ldQ` when every leaf in
`[lo, hi]` has depth `≥ d` in `T`. -/
private theorem cutAtDepth_sliceRange_uniform {α : Type*} (d : ℕ) (T : CodeTree α)
    {lo hi : ℕ} (hlohi : lo ≤ hi) (hhi : hi < T.leaves.length)
    (hge : ∀ q (hq : q < (depths T).length), lo ≤ q → q ≤ hi → d ≤ (depths T)[q]'hq) :
    ∃ ldP ldQ : List (CodeTree α × ℕ), ∃ U : List (CodeTree α),
      (cutAtDepth d T).leafDepths = ldP ++ U.map (·, d) ++ ldQ ∧
      ∃ hU : U ≠ [],
        (flatLeaves ldP).length ≤ lo ∧
        lo < (flatLeaves ldP).length + (U.head hU).leaves.length ∧
        (flatLeaves ldP).length + (U.dropLast.map CodeTree.leaves).flatten.length ≤ hi ∧
        hi < (flatLeaves ldP).length + (U.map CodeTree.leaves).flatten.length := by
  have hhi_fl : hi < (flatLeaves (cutAtDepth d T).leafDepths).length := by
    rwa [← leaves_eq_flatLeaves_cutAtDepth]
  obtain ⟨ldP, mid, ldQ, hld, hmid_ne, ⟨u₁, rest, hmid_eq₁, hlo₁, hlo₂⟩,
      ⟨init, u₂, hmid_eq₂, hhi₁, hhi₂⟩⟩ :=
    sliceRange (cutAtDepth d T).leafDepths hlohi hhi_fl
  have hall_d : ∀ q ∈ mid, q.2 = d := by
    refine cutAtDepth_slice_depth_eq d T hld ?_ ?_ hge
    · intro a b hab; rw [hmid_eq₁, List.cons.injEq] at hab; rw [← hab.1]; exact hlo₂
    · intro a b hab
      have hlen : a.length = init.length := by
        have := congrArg List.length (hab.symm.trans hmid_eq₂)
        simp only [List.length_append, List.length_singleton] at this; omega
      rw [(List.append_inj (hab.symm.trans hmid_eq₂) hlen).1]; exact hhi₁
  obtain ⟨U, hU_eq⟩ := exists_map_pair_of_snd_eq mid d hall_d
  have hU : U ≠ [] := fun h => hmid_ne (by simp [hU_eq, h])
  have hhead : (U.head hU, d) = u₁ := by
    have h2 : U.map (·, d) = u₁ :: rest := hU_eq.symm.trans hmid_eq₁
    rw [← List.cons_head_tail hU, List.map_cons] at h2
    exact (List.cons.inj h2).1
  have hdrop : U.dropLast.map (·, d) = init := by
    have h1 : U.map (·, d) = init ++ [u₂] := hU_eq.symm.trans hmid_eq₂
    rw [← List.dropLast_append_getLast hU, List.map_append, List.map_singleton] at h1
    exact List.append_inj_left' h1 rfl
  refine ⟨ldP, ldQ, U, hU_eq ▸ hld, hU, hlo₁, ?_, ?_, ?_⟩
  · simpa [← hhead] using hlo₂
  · rw [← hdrop, flatLeaves_append, flatLeaves_map_pair, List.length_append] at hhi₁; exact hhi₁
  · rw [hU_eq, flatLeaves_append, flatLeaves_map_pair, List.length_append] at hhi₂; exact hhi₂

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

/-- Specialization of `cutAtDepth_sliceRange_uniform` when the left endpoint `lo` has exact depth
`d` and value `val`, so the uniform slice starts with `.leaf val` and
`(flatLeaves ldP).length = lo`. -/
private theorem cutAtDepth_sliceRange_from_leaf {α : Type*} (d : ℕ) (T : CodeTree α)
    {lo hi : ℕ} {val : α} (hlohi : lo ≤ hi) (hhi : hi < T.leaves.length)
    (hge : ∀ q (hq : q < (depths T).length), lo ≤ q → q ≤ hi → d ≤ (depths T)[q]'hq)
    (hd_lo : (depths T)[lo]? = some d) (hval_lo : T.leaves[lo]? = some val) :
    ∃ ldP ldQ : List (CodeTree α × ℕ), ∃ U_rest : List (CodeTree α),
      (cutAtDepth d T).leafDepths = ldP ++ (.leaf val :: U_rest).map (·, d) ++ ldQ ∧
      (flatLeaves ldP).length = lo ∧
      lo + ((CodeTree.leaf val :: U_rest).dropLast.map CodeTree.leaves).flatten.length ≤ hi ∧
      hi < lo + 1 + (U_rest.map CodeTree.leaves).flatten.length := by
  obtain ⟨ldP, ldQ, U, hld, hU, hlo₁, hlo₂, hhi₁, hhi₂⟩ :=
    cutAtDepth_sliceRange_uniform d T hlohi hhi hge
  rcases List.exists_cons_of_ne_nil hU with ⟨u₁, U_rest, rfl⟩
  obtain ⟨rfl, hldP_len⟩ := cutAtDepth_leaf_of_depth_eq (d := d) (u := u₁)
    (post := U_rest.map (·, d) ++ ldQ) (by rw [hld]; simp [List.append_assoc])
    hlo₁ (by simpa using hlo₂) hd_lo hval_lo
  refine ⟨ldP, ldQ, U_rest, hld, hldP_len, by rwa [← hldP_len], ?_⟩
  simp only [List.map_cons, List.flatten_cons, CodeTree.leaves_leaf, List.length_append,
    List.length_singleton, hldP_len] at hhi₂
  omega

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

private theorem eq_branch_leaf_right_of_nonlast_depth_one {α : Type*} {u : CodeTree α} {j : ℕ}
    (hj : j + 1 < u.leaves.length)
    (hd : (depths u)[j]'(by rw [length_depths]; omega) = 1) :
    j = 0 ∧ ∃ r : CodeTree α,
      u = .branch (.leaf (u.leaves[0]'(by omega))) r := by
  cases u with
  | leaf _ => simp at hj
  | branch l r =>
    have h1l := l.one_le_length_leaves
    have hlen_br : (CodeTree.branch l r).leaves.length = l.leaves.length + r.leaves.length := by
      rw [CodeTree.leaves_branch, List.length_append]
    by_cases hlt : j < l.leaves.length
    · have hdl : (depths l)[j]'(by rw [length_depths]; exact hlt) = 0 := by
        rw [getElem_depths_branch_left l r hlt] at hd; omega
      obtain ⟨hl, hj0⟩ := eq_leaf_of_depth_zero hlt hdl
      subst hj0
      cases l with
      | branch _ _ => simp at hl
      | leaf a => exact ⟨rfl, r, rfl⟩
    · have hpos := pos_of_mem_depths_of_two_le (by omega : 2 ≤ r.leaves.length)
        (List.getElem_mem (l := depths r) (n := j - l.leaves.length)
          (by rw [length_depths]; omega))
      rw [getElem_depths_branch_right l r (by omega) (by omega)] at hd
      omega

private theorem eq_branch_leaf_leaf_of_adj_depth_one {α : Type*} {u : CodeTree α} {j : ℕ}
    (hj : j + 1 < u.leaves.length)
    (hd0 : (depths u)[j]'(by rw [length_depths]; omega) = 1)
    (hd1 : (depths u)[j + 1]'(by rw [length_depths]; exact hj) = 1) :
    j = 0 ∧ u = .branch (.leaf (u.leaves[j]'(by omega))) (.leaf (u.leaves[j + 1]'hj)) := by
  obtain ⟨rfl, r, hu⟩ := eq_branch_leaf_right_of_nonlast_depth_one hj hd0
  set a := u.leaves[0]'(by omega)
  have h1r := r.one_le_length_leaves
  have hdr : (depths r)[0]'(by rw [length_depths]; omega) = 0 := by
    simp only [hu] at hd1
    rw [getElem_depths_branch_right (.leaf a) r (by simp) (by simp; omega)
      (hbr := by rw [length_depths, CodeTree.leaves_branch, CodeTree.leaves_leaf,
        List.length_append, List.length_singleton]; omega)] at hd1
    simp only [CodeTree.leaves_leaf, List.length_singleton, Nat.sub_self] at hd1
    omega
  obtain ⟨hr, _⟩ := eq_leaf_of_depth_zero (by omega) hdr
  refine ⟨rfl, ?_⟩
  have h1 : u.leaves[1]'hj = r.leaves[0]'(by omega) := by
    simp only [hu, CodeTree.leaves_branch, CodeTree.leaves_leaf, List.cons_append, List.nil_append,
      List.getElem_cons_succ]
  rw [h1, ← hr]
  exact hu

private theorem eq_branch_leaf_right_of_first_depth_one {α : Type*} {u : CodeTree α}
    (hd0 : (depths u)[0]'(by rw [length_depths]; have := u.one_le_length_leaves; omega) = 1) :
    ∃ r : CodeTree α,
      u = .branch (.leaf (u.leaves[0]'(by have := u.one_le_length_leaves; omega))) r := by
  have h2u : 1 < u.leaves.length := by
    cases u with
    | leaf _ => simp [depths, CodeTree.leafDepths] at hd0
    | branch l r => have := CodeTree.two_le_length_leaves_of_branch l r; omega
  exact (eq_branch_leaf_right_of_nonlast_depth_one h2u hd0).2

private theorem eq_branch_left_leaf_of_last_depth_one {α : Type*} {u : CodeTree α}
    (hd : (depths u)[u.leaves.length - 1]'(by
      rw [length_depths]; have := u.one_le_length_leaves; omega) = 1) :
    ∃ l : CodeTree α,
      u = .branch l
        (.leaf (u.leaves[u.leaves.length - 1]'(by have := u.one_le_length_leaves; omega))) := by
  have h1u := u.one_le_length_leaves
  have hd0 : (depths (mirror u))[0]'(by
      rw [length_depths, leaves_mirror, List.length_reverse]; omega) = 1 := by
    rw [getElem_mirror_depths]; simpa using hd
  obtain ⟨r, hr⟩ := eq_branch_leaf_right_of_first_depth_one hd0
  refine ⟨mirror r, ?_⟩
  have hu := congrArg mirror hr
  rw [mirror_mirror, mirror, mirror, getElem_mirror_leaves] at hu
  simpa using hu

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
      · convert h2dec i hi using 2; exact h2.symm
      · exact ((ih (P.length - 1 - (i + 2)) (by omega) (by omega) rfl).1 (by omega)).trans
          (h2dec i hi)
    · intro hpar
      by_cases h2 : i + 2 = P.length - 2
      · convert h2dec i hi using 2; exact h2.symm
      · exact ((ih (P.length - 1 - (i + 2)) (by omega) (by omega) rfl).2 (by omega)).trans
          (h2dec i hi)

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
    simp only [P, hPlen, List.getElem_append_right (by omega : Q.length ≤ Q.length + 2 - 2)]
    simp
  have hP_y : P[P.length - 1]'(by omega) = y := by
    simp only [P, hPlen, List.getElem_append_right (by omega : Q.length ≤ Q.length + 2 - 1)]
    simp
  have hPi : P[i]'(by omega) = Q[i]'(by omega) := List.getElem_append_left (by omega)
  have hPi1 : P[i + 1]'(by omega) = Q[i + 1]'hi := List.getElem_append_left hi
  have h1 := twoDec_gt_tail (P := P) h2dec (i := i) (by omega)
  have h2 := twoDec_gt_tail (P := P) h2dec (i := i + 1) (by omega)
  by_cases hpar : (P.length - 1 - i) % 2 = 0
  · have hy_lt : y < Q[i]'(by omega) := by simpa only [hP_y, hPi] using h1.1 hpar
    have hx_lt : x < Q[i + 1]'hi := by simpa only [hP_x, hPi1] using h2.2 (by omega)
    simpa only [add_comm x y] using add_lt_add hy_lt hx_lt
  · have hx_lt : x < Q[i]'(by omega) := by simpa only [hP_x, hPi] using h1.2 (by omega)
    have hy_lt : y < Q[i + 1]'hi := by simpa only [hP_y, hPi1] using h2.1 (by omega)
    exact add_lt_add hx_lt hy_lt

/-! ## Shared split accessors, extremal indices, and `GWSplit` context -/

private theorem exists_first_in_range {P : ℕ → Prop} {a b : ℕ}
    (h : ∃ p, a ≤ p ∧ p < b ∧ P p) :
    ∃ p, a ≤ p ∧ p < b ∧ P p ∧ ∀ q, a ≤ q → q < p → ¬ P q := by
  classical
  have hex : ∃ n, n < b - a ∧ P (a + n) := by
    obtain ⟨p, hlo, hhi, hp⟩ := h
    exact ⟨p - a, by omega, by rwa [show a + (p - a) = p by omega]⟩
  have hspec := Nat.find_spec hex
  refine ⟨a + Nat.find hex, by omega, by omega, hspec.2, fun q hlo hlt hq => ?_⟩
  exact Nat.find_min hex (by omega : q - a < Nat.find hex)
    ⟨by omega, by rwa [show a + (q - a) = q by omega]⟩

private theorem exists_last_in_range {P : ℕ → Prop} {a b : ℕ}
    (h : ∃ p, a ≤ p ∧ p < b ∧ P p) :
    ∃ p, a ≤ p ∧ p < b ∧ P p ∧ ∀ q, p < q → q < b → ¬ P q := by
  classical
  have hex : ∃ n, n < b - a ∧ P (b - 1 - n) := by
    obtain ⟨p, hlo, hhi, hp⟩ := h
    exact ⟨b - 1 - p, by omega, by rwa [show b - 1 - (b - 1 - p) = p by omega]⟩
  have hspec := Nat.find_spec hex
  refine ⟨b - 1 - Nat.find hex, by omega, by omega, hspec.2, fun q hgt hlt hq => ?_⟩
  exact Nat.find_min hex (by omega : b - 1 - q < Nat.find hex)
    ⟨by omega, by rwa [show b - 1 - (b - 1 - q) = q by omega]⟩

private theorem getElem_splice2_A {α : Type*} {A B C : List α} {x y : α} {i : ℕ}
    (h : i < A.length) (hi : i < (A ++ B ++ [x, y] ++ C).length := by simp; omega) :
    (A ++ B ++ [x, y] ++ C)[i]'hi = A[i]'h := by
  simp only [List.append_assoc, List.getElem_append_left h]

private theorem getElem_splice2_B {α : Type*} {A B C : List α} {x y : α} {i : ℕ}
    (hlo : A.length ≤ i) (hhi : i < A.length + B.length)
    (hi : i < (A ++ B ++ [x, y] ++ C).length := by simp; omega) :
    (A ++ B ++ [x, y] ++ C)[i]'hi = B[i - A.length]'(by omega) := by
  simp only [List.append_assoc]
  rw [List.getElem_append_right hlo, List.getElem_append_left (by omega)]

private theorem getElem_splice2_x {α : Type*} {A B C : List α} {x y : α}
    (hi : A.length + B.length < (A ++ B ++ [x, y] ++ C).length := by simp; omega) :
    (A ++ B ++ [x, y] ++ C)[A.length + B.length]'hi = x := by
  simp only [List.append_assoc (A ++ B)]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem getElem_splice2_y {α : Type*} {A B C : List α} {x y : α}
    (hi : A.length + B.length + 1 < (A ++ B ++ [x, y] ++ C).length := by simp; omega) :
    (A ++ B ++ [x, y] ++ C)[A.length + B.length + 1]'hi = y := by
  simp only [List.append_assoc (A ++ B)]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem getElem_splice2_C {α : Type*} {A B C : List α} {x y : α} {i : ℕ}
    (hlo : A.length + B.length + 2 ≤ i)
    (hhi : i - (A.length + B.length + 2) < C.length)
    (hi : i < (A ++ B ++ [x, y] ++ C).length := by simp; omega) :
    (A ++ B ++ [x, y] ++ C)[i]'hi = C[i - (A.length + B.length + 2)]'hhi := by
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

private theorem getElem_splice1_A {α : Type*} {A B C : List α} {z : α} {i : ℕ}
    (h : i < A.length) (hi : i < (A ++ [z] ++ B ++ C).length := by simp; omega) :
    (A ++ [z] ++ B ++ C)[i]'hi = A[i]'h := by
  simp only [List.append_assoc, List.getElem_append_left h]

private theorem getElem_splice1_z {α : Type*} {A B C : List α} {z : α}
    (hi : A.length < (A ++ [z] ++ B ++ C).length := by simp; omega) :
    (A ++ [z] ++ B ++ C)[A.length]'hi = z := by
  simp only [List.append_assoc]
  rw [List.getElem_append_right le_rfl]
  simp

private theorem getElem_splice1_B {α : Type*} {A B C : List α} {z : α} {i : ℕ}
    (hlo : A.length < i) (hhi : i ≤ A.length + B.length)
    (hi : i < (A ++ [z] ++ B ++ C).length := by simp; omega) :
    (A ++ [z] ++ B ++ C)[i]'hi = B[i - (A.length + 1)]'(by omega) := by
  simp only [List.append_assoc (A ++ [z])]
  rw [List.getElem_append_right (by simp; omega),
    List.getElem_append_left (by simp; omega)]
  congr 1; simp

private theorem getElem_splice1_C {α : Type*} {A B C : List α} {z : α} {i : ℕ}
    (hlo : A.length + 1 + B.length ≤ i)
    (hhi : i - (A.length + 1 + B.length) < C.length)
    (hi : i < (A ++ [z] ++ B ++ C).length := by simp; omega) :
    (A ++ [z] ++ B ++ C)[i]'hi = C[i - (A.length + 1 + B.length)]'hhi := by
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

/-- Bundled Garsia–Wachs critical-pair split `W = A ++ B ++ [x, y] ++ C` and
`W' = A ++ [x + y] ++ B ++ C` together with the Phase 1 invariants. -/
private structure GWSplit (β : Type*) [AddCommMonoid β] [LinearOrder β] where
  A : List β
  B : List β
  C : List β
  x : β
  y : β
  hnn : ∀ a ∈ A ++ B ++ [x, y] ++ C, 0 ≤ a
  h2dec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
    (A ++ B ++ [x, y])[i + 2]'hi < (A ++ B ++ [x, y])[i]'(by omega)
  hC : ∀ c cs, C = c :: cs → x ≤ c
  hA : ∀ ha : A ≠ [], x + y ≤ A.getLast ha
  hB : ∀ b ∈ B, b < x + y

private abbrev GWSplit.W {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β) : List β :=
  s.A ++ s.B ++ [s.x, s.y] ++ s.C

private abbrev GWSplit.W' {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β) : List β :=
  s.A ++ [s.x + s.y] ++ s.B ++ s.C

private abbrev GWSplit.z {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β) : β :=
  s.x + s.y

private theorem GWSplit.length_W {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β) :
    s.W.length = s.A.length + s.B.length + 2 + s.C.length := by
  simp; omega

private theorem GWSplit.length_W' {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β) :
    s.W'.length = s.A.length + 1 + s.B.length + s.C.length := by
  simp; omega

private theorem GWSplit.hnn' {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    (s : GWSplit β) : ∀ a ∈ s.W', 0 ≤ a := by
  intro a ha
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with ((ha | rfl) | ha) | ha
  · exact s.hnn a (by simp [ha])
  · exact add_nonneg (s.hnn s.x (by simp)) (s.hnn s.y (by simp))
  · exact s.hnn a (by simp [ha])
  · exact s.hnn a (by simp [ha])

private theorem GWSplit.W_getElem_k {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β)
    (hi : s.A.length + s.B.length < s.W.length := by rw [s.length_W]; omega) :
    s.W[s.A.length + s.B.length]'hi = s.x :=
  getElem_splice2_x hi

private theorem GWSplit.W_getElem_k1 {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β)
    (hi : s.A.length + s.B.length + 1 < s.W.length := by rw [s.length_W]; omega) :
    s.W[s.A.length + s.B.length + 1]'hi = s.y :=
  getElem_splice2_y hi

private theorem GWSplit.W_getElem?_k {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β) :
    s.W[s.A.length + s.B.length]? = some s.x := by
  rw [List.getElem?_eq_getElem (by rw [s.length_W]; omega), s.W_getElem_k]

private theorem GWSplit.W_getElem?_k1 {β : Type*} [AddCommMonoid β] [LinearOrder β]
    (s : GWSplit β) : s.W[s.A.length + s.B.length + 1]? = some s.y := by
  rw [List.getElem?_eq_getElem (by rw [s.length_W]; omega), s.W_getElem_k1]

private theorem GWSplit.W'_getElem?_a {β : Type*} [AddCommMonoid β] [LinearOrder β]
    (s : GWSplit β) : s.W'[s.A.length]? = some s.z := by
  rw [List.getElem?_eq_getElem (by rw [s.length_W']; omega)]
  exact congrArg some (getElem_splice1_z _)

private theorem GWSplit.W_lt_z_of_B {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β)
    {p : ℕ} (hlo : s.A.length ≤ p) (hhi : p < s.A.length + s.B.length)
    (hp : p < s.W.length := by rw [s.length_W]; omega) : s.W[p]'hp < s.z := by
  rw [getElem_splice2_B hlo hhi hp]
  exact s.hB _ (List.getElem_mem _)

private theorem GWSplit.W'_lt_z_of_B {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β)
    {p : ℕ} (hlo : s.A.length < p) (hhi : p ≤ s.A.length + s.B.length)
    (hp : p < s.W'.length := by rw [s.length_W']; omega) : s.W'[p]'hp < s.z := by
  rw [getElem_splice1_B hlo hhi hp]
  exact s.hB _ (List.getElem_mem _)

private theorem GWSplit.W_k_le_k2 {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β)
    (h2 : s.A.length + s.B.length + 2 < s.W.length) :
    s.W[s.A.length + s.B.length]'(by omega) ≤ s.W[s.A.length + s.B.length + 2]'h2 := by
  have hC_ne : s.C ≠ [] := List.ne_nil_of_length_pos (by have := s.length_W; omega)
  rcases List.exists_cons_of_ne_nil hC_ne with ⟨c, cs, hC_eq⟩
  rw [s.W_getElem_k, getElem_splice2_C le_rfl (by rw [s.length_W] at h2; omega) h2]
  simpa [hC_eq] using s.hC c cs hC_eq

private theorem GWSplit.y_lt_W_prev {β : Type*} [AddCommMonoid β] [LinearOrder β] (s : GWSplit β)
    (h1 : 0 < s.A.length + s.B.length)
    (hp : s.A.length + s.B.length - 1 < s.W.length := by rw [s.length_W]; omega) :
    s.y < s.W[s.A.length + s.B.length - 1]'hp := by
  have hdec := s.h2dec (s.A.length + s.B.length - 1) (by simp; omega)
  have hP1 : (s.A ++ s.B ++ [s.x, s.y])[s.A.length + s.B.length - 1 + 2]'(by simp; omega) =
      s.y := by
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append]
    simp [show s.A.length + s.B.length - 1 + 2 - (s.A.length + s.B.length) = 1 by omega]
  have hP0 : (s.A ++ s.B ++ [s.x, s.y])[s.A.length + s.B.length - 1]'(by simp; omega) =
      s.W[s.A.length + s.B.length - 1]'hp :=
    (List.getElem_append_left (by simp; omega)).symm
  rwa [hP1, hP0] at hdec

private theorem GWSplit.W'_adj_sum_gt {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β] (s : GWSplit β)
    {q : ℕ} (hq : q + 1 < s.W'.length) (hlo : s.A.length + 1 ≤ q)
    (hhi : q ≤ s.A.length + s.B.length) :
    s.z < s.W'[q]'(by omega) + s.W'[q + 1]'hq := by
  have hW'_len := s.length_W'
  by_cases hlt : q < s.A.length + s.B.length
  · have hj : (s.A.length + (q - (s.A.length + 1))) + 1 < (s.A ++ s.B).length := by simp; omega
    have hsum := twoDec_adj_sum_gt (Q := s.A ++ s.B) (by simpa [List.append_assoc] using s.h2dec) hj
    have h0 : s.W'[q]'(by omega) =
        (s.A ++ s.B)[s.A.length + (q - (s.A.length + 1))]'(by omega) := by
      rw [getElem_splice1_B (by omega) hhi, List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
    have h1 : s.W'[q + 1]'hq = (s.A ++ s.B)[s.A.length + (q - (s.A.length + 1)) + 1]'hj := by
      rw [getElem_splice1_B (by omega) (by omega), List.getElem_append_right (by omega)]
      congr 1; omega
    rwa [h0, h1]
  · have hq_eq : q = s.A.length + s.B.length := by omega
    have hC_ne : s.C ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases List.exists_cons_of_ne_nil hC_ne with ⟨c, cs, hC_eq⟩
    have hWq : s.W'[q]'(by omega) =
        s.W[s.A.length + s.B.length - 1]'(by rw [s.length_W]; omega) := by
      rw [getElem_splice1_B (by omega) hhi, getElem_splice2_B (by omega) (by omega)]
      congr 1; omega
    have hWq1 : s.W'[q + 1]'hq = c := by
      rw [getElem_splice1_C (by omega) (by omega) hq]
      simp [hC_eq, show q + 1 - (s.A.length + 1 + s.B.length) = 0 by omega]
    rw [hWq, hWq1]
    have hy_lt : s.y < s.W[s.A.length + s.B.length - 1]'(by rw [s.length_W]; omega) :=
      s.y_lt_W_prev (by omega)
    simpa only [add_comm s.x s.y] using add_lt_add_of_lt_of_le hy_lt (s.hC c cs hC_eq)

/-- Any subtree `S` of size `≥ 2` aligned to `L` at `sS` covering index `idx` has weight at least
one of the two adjacent pairs `(L[idx], L[idx + 1])` or `(L[idx - 1], L[idx])`. -/
private theorem adj_sum_le_weight_of_covers {β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {L : List β} (hnn : ∀ a ∈ L, 0 ≤ a) {S : CodeTree β} {sS idx : ℕ}
    (hget : ∀ j (hj : j < S.leaves.length), L[sS + j]? = some (S.leaves[j]'hj))
    (hsS_le : sS ≤ idx) (hidx_lt : idx < sS + S.leaves.length) (h2S : 2 ≤ S.leaves.length) :
    (∃ h1 : idx + 1 < L.length, L[idx]'(by omega) + L[idx + 1]'h1 ≤ S.weight id) ∨
    (sS < idx ∧ ∃ h0 : idx < L.length, L[idx - 1]'(by omega) + L[idx]'h0 ≤ S.weight id) := by
  have hread : ∀ j (hj : j < S.leaves.length),
      ∃ hL : sS + j < L.length, S.leaves[j]'hj = L[sS + j]'hL := by
    intro j hj
    have hq := hget j hj
    have hL : sS + j < L.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hq; exact nomatch hq
    rw [List.getElem?_eq_getElem hL] at hq
    exact ⟨hL, (Option.some.inj hq).symm⟩
  have hS_nn : ∀ a ∈ S.leaves, 0 ≤ a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨hL, heq⟩ := hread j hj
    exact heq ▸ hnn _ (List.getElem_mem hL)
  rw [CodeTree.weight_eq_sum_leaves, List.map_id]
  by_cases hnext : idx + 1 < sS + S.leaves.length
  · obtain ⟨h0, e0⟩ := hread (idx - sS) (by omega)
    obtain ⟨h1, e1⟩ := hread (idx - sS + 1) (by omega)
    have hsum := getElem_add_next_le_sum hS_nn (by omega : idx - sS + 1 < S.leaves.length)
    have hi0 : sS + (idx - sS) = idx := by omega
    have hi1 : sS + (idx - sS + 1) = idx + 1 := by omega
    rw [e0, e1] at hsum
    simp only [hi0, hi1] at h0 h1 hsum
    exact Or.inl ⟨h1, hsum⟩
  · obtain ⟨h0, e0⟩ := hread (idx - 1 - sS) (by omega)
    obtain ⟨h1, e1⟩ := hread (idx - 1 - sS + 1) (by omega)
    have hsum := getElem_add_next_le_sum hS_nn (by omega : idx - 1 - sS + 1 < S.leaves.length)
    have hi0 : sS + (idx - 1 - sS) = idx - 1 := by omega
    have hi1 : sS + (idx - 1 - sS + 1) = idx := by omega
    rw [e0, e1] at hsum
    simp only [hi0, hi1] at h0 h1 hsum
    exact Or.inr ⟨by omega, h1, hsum⟩

/-- Every block in a uniform-depth slice `U` of `cutAtDepth d T` whose leaves all have depth `> d`
is a `.branch`, so `U` factors as a list of child pairs. -/
private theorem exists_branch_pairs_of_cutAtDepth_gt {α : Type*} {d : ℕ} {T : CodeTree α}
    {pre post : List (CodeTree α × ℕ)} {U : List (CodeTree α)}
    (hL : (cutAtDepth d T).leafDepths = pre ++ U.map (·, d) ++ post)
    (hgt : ∀ pos (hpos : pos < (depths T).length),
      (flatLeaves pre).length ≤ pos →
      pos < (flatLeaves pre).length + (U.map CodeTree.leaves).flatten.length →
      d < (depths T)[pos]'hpos) :
    ∃ ps : List (CodeTree α × CodeTree α), U = ps.map fun p => .branch p.1 p.2 := by
  refine exists_branch_pairs fun u hu => ?_
  rcases List.append_of_mem hu with ⟨U₁, U₂, rfl⟩
  have hsplit : (cutAtDepth d T).leafDepths =
      (pre ++ U₁.map (·, d)) ++ (u, d) :: (U₂.map (·, d) ++ post) := by
    rw [hL]; simp [List.map_append, List.append_assoc]
  refine isBranch_of_cutAtDepth_gt hsplit fun j hj => hgt _ _ ?_ ?_
  · simp only [flatLeaves_append, List.length_append]; omega
  · simp only [flatLeaves_append, flatLeaves_map_pair, List.map_append, List.map_cons,
      List.flatten_append, List.flatten_cons, List.length_append]
    omega

private theorem depths_branch_leaf_map {α : Type*} (a : α) (R : CodeTree α) (d : ℕ) :
    (depths (.branch (.leaf a) R)).map (· + d) = (d + 1) :: (depths R).map (· + (d + 1)) := by
  rw [depths_branch, List.map_append, List.map_map, List.map_map]
  simp only [depths, CodeTree.leafDepths, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, zero_add, Function.comp_def]
  exact congrArg₂ List.cons (by omega) (List.map_congr_left fun _ _ => by omega)

/-! ## Claim A1 and Theorem A (`opt(W') + (x + y) ≤ opt(W)`) -/

/-- **Claim A1**: in an optimal alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C` where `x` and
`y` have depth `d' + 1`, every leaf in `B` has depth `≥ d'`. -/
private theorem depth_ge_of_optimal_W {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (s : GWSplit β) {T : CodeTree β} {d' : ℕ}
    (hopt : IsAlphabeticOptimal id s.W T)
    (hdk : (depths T)[s.A.length + s.B.length]? = some (d' + 1)) :
    ∀ p (hp : p < (depths T).length),
      s.A.length ≤ p → p < s.A.length + s.B.length → d' ≤ (depths T)[p]'hp := by
  set k := s.A.length + s.B.length
  have hT_leaves : T.leaves = s.W := hopt.1
  have hW_len : s.W.length = k + 2 + s.C.length := s.length_W
  have hT_dlen : (depths T).length = s.W.length := by rw [length_depths, hT_leaves]
  by_contra hnot
  push Not at hnot
  obtain ⟨p, hp_lo, hp_hi, ⟨hp_lt, hd_lt⟩, hge_after⟩ :=
    exists_last_in_range (P := fun q => ∃ hq : q < (depths T).length, (depths T)[q]'hq < d')
      (a := s.A.length) (b := k)
      (by obtain ⟨p, hp, hlo, hhi, hlt⟩ := hnot; exact ⟨p, hlo, hhi, hp, hlt⟩)
  set d := (depths T)[p]'hp_lt
  have hge_after' : ∀ q (hq : q < (depths T).length), p < q → q < k → d' ≤ (depths T)[q]'hq :=
    fun q hq hgt hlt => Nat.le_of_not_lt fun h => hge_after q hgt hlt ⟨hq, h⟩
  have hge_range : ∀ q (hq : q < (depths T).length), p ≤ q → q ≤ k → d ≤ (depths T)[q]'hq := by
    intro q hq hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · rcases eq_or_lt_of_le hhi with rfl | hlt
      · rw [List.getElem?_eq_getElem hq] at hdk; have := Option.some.inj hdk; omega
      · exact le_of_lt (lt_of_lt_of_le hd_lt (hge_after' q hq hgt hlt))
  have hp_W : p < s.W.length := by omega
  obtain ⟨ldP, ldQ, U_rest, hld, hldP_len, hhi₁, hhi₂⟩ :=
    cutAtDepth_sliceRange_from_leaf d T (le_of_lt hp_hi) (by rw [hT_leaves]; omega) hge_range
      (List.getElem?_eq_getElem hp_lt) (by rw [hT_leaves, List.getElem?_eq_getElem hp_W])
  have hU_rest_ne : U_rest ≠ [] := by
    intro hnil; simp only [hnil, List.map_nil, List.flatten_nil, List.length_nil] at hhi₂; omega
  set U_in := U_rest.dropLast
  set u₂ := U_rest.getLast hU_rest_ne
  have hU_rest_split : U_rest = U_in ++ [u₂] := (List.dropLast_append_getLast hU_rest_ne).symm
  have hU_drop :
      (CodeTree.leaf (s.W[p]'hp_W) :: U_rest).dropLast = .leaf (s.W[p]'hp_W) :: U_in := by
    rw [hU_rest_split, ← List.cons_append, List.dropLast_concat]
  have hld_in : (cutAtDepth d T).leafDepths =
      (ldP ++ [(.leaf (s.W[p]'hp_W), d)]) ++ U_in.map (·, d) ++ ((u₂, d) :: ldQ) := by
    rw [hld, hU_rest_split]; simp [List.map_append, List.append_assoc]
  obtain ⟨ps, hps⟩ := exists_branch_pairs_of_cutAtDepth_gt hld_in fun pos hpos hlo hhi => by
    have h1 : p < pos := by
      simp only [flatLeaves_append, flatLeaves_cons, flatLeaves_nil, CodeTree.leaves_leaf,
        List.length_append, List.length_singleton, List.length_nil, hldP_len] at hlo
      omega
    have h2 : pos < k := by
      rw [hU_drop, List.map_cons, List.flatten_cons, CodeTree.leaves_leaf, List.length_append,
        List.length_singleton] at hhi₁
      simp only [flatLeaves_append, flatLeaves_cons, flatLeaves_nil, CodeTree.leaves_leaf,
        List.length_append, List.length_singleton, List.length_nil, hldP_len] at hhi
      omega
    exact lt_of_lt_of_le hd_lt (hge_after' pos hpos h1 h2)
  set pre₂ := ldP ++ (.leaf (s.W[p]'hp_W) :: U_in).map (·, d)
  have hs₂_eq : (flatLeaves pre₂).length =
      p + ((CodeTree.leaf (s.W[p]'hp_W) :: U_rest).dropLast.map CodeTree.leaves).flatten.length :=
    by simp only [pre₂, hU_drop, flatLeaves_append, flatLeaves_map_pair, List.length_append,
      hldP_len]
  have hs₂_le : (flatLeaves pre₂).length ≤ k := by omega
  have hsplit_u₂ : (cutAtDepth d T).leafDepths = pre₂ ++ (u₂, d) :: ldQ := by
    rw [hld, hU_rest_split]; simp [pre₂, List.map_append, List.append_assoc]
  have hk_rel : k - (flatLeaves pre₂).length < u₂.leaves.length := by
    have htot : (U_rest.map CodeTree.leaves).flatten.length =
        (U_in.map CodeTree.leaves).flatten.length + u₂.leaves.length := by
      rw [hU_rest_split]; simp [List.map_append, List.flatten_append]
    rw [hU_drop, List.map_cons, List.flatten_cons, CodeTree.leaves_leaf, List.length_append,
      List.length_singleton] at hs₂_eq
    omega
  have hdk_rel : (depths u₂)[k - (flatLeaves pre₂).length]'(by rw [length_depths]; exact hk_rel) =
      d' + 1 - d := by
    have hq := depths_getElem_of_cutAtDepth hsplit_u₂ hk_rel
    rw [show (flatLeaves pre₂).length + (k - (flatLeaves pre₂).length) = k by omega, hdk] at hq
    have := Option.some.inj hq; omega
  cases hu₂ : u₂ with
  | leaf _ =>
    simp only [hu₂, depths, CodeTree.leafDepths, List.map_singleton,
      List.getElem_singleton] at hdk_rel
    omega
  | branch L R =>
    simp only [hu₂] at hU_rest_split hsplit_u₂ hk_rel hdk_rel
    have hld_fmt : (cutAtDepth d T).leafDepths =
        ldP ++ ((CodeTree.leaf (s.W[p]'hp_W) ::
          ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
          [CodeTree.branch L R]).map (·, d)) ++ ldQ := by
      rw [hld, hU_rest_split, hps]; rfl
    refine shiftRight_contradiction_of_deep_branch hopt hld_fmt hsplit_u₂ (by omega) hk_rel
      (by rw [hdk_rel]; omega) fun S pos hget _ hpos_le hk_lt h2S => ?_
    have hWp_lt : s.W[p]'hp_W < s.z := s.W_lt_z_of_B hp_lo hp_hi hp_W
    rcases adj_sum_le_weight_of_covers s.hnn hget hpos_le hk_lt h2S with ⟨h1, hle⟩ | ⟨_, h0, hle⟩
    · rw [s.W_getElem_k, s.W_getElem_k1] at hle
      exact lt_of_lt_of_le hWp_lt hle
    · rw [s.W_getElem_k] at hle
      have hxy : s.z < s.W[k - 1]'(by omega) + s.x := by
        simpa only [add_comm s.x s.y] using add_lt_add_left (s.y_lt_W_prev (by omega)) s.x
      exact (hWp_lt.trans hxy).trans_le hle

/-- **Theorem A**: given an optimal alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C`, there
exists an alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C` with
`T'.weightedPathLength id + (x + y) ≤ T.weightedPathLength id`. -/
private theorem exists_reduced_add_le {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (s : GWSplit β) {T₀ : CodeTree β} (hopt₀ : IsAlphabeticOptimal id s.W T₀) :
    ∃ T' : CodeTree β,
      T'.leaves = s.W' ∧
      T'.weightedPathLength id + s.z ≤ T₀.weightedPathLength id := by
  set k := s.A.length + s.B.length
  set z := s.z
  have hW_len : s.W.length = k + 2 + s.C.length := s.length_W
  -- Step A0: equalize depths of `k` and `k + 1`
  obtain ⟨T, hopt, d', hdk, hdk1⟩ := exists_equal_depth_optimal hopt₀ s.hnn
    (k := k) (by omega) s.W_k_le_k2
    (fun h1 => le_of_lt (s.W_getElem_k1 ▸ s.y_lt_W_prev h1))
  have hT_cost_le : T.weightedPathLength id ≤ T₀.weightedPathLength id := hopt.2 T₀ hopt₀.1
  -- Claim A1: every leaf in `[s.A.length, k + 1]` has depth `≥ d'`
  have hA1 := depth_ge_of_optimal_W s hopt hdk
  have hge_all : ∀ p (hp : p < (depths T).length),
      s.A.length ≤ p → p ≤ k + 1 → d' ≤ (depths T)[p]'hp := by
    intro p hp hlo hhi
    by_cases hlt : p < k
    · exact hA1 p hp hlo hlt
    · rcases (by omega : p = k ∨ p = k + 1) with rfl | rfl
      · rw [List.getElem?_eq_getElem hp] at hdk; have := Option.some.inj hdk; omega
      · rw [List.getElem?_eq_getElem hp] at hdk1; have := Option.some.inj hdk1; omega
  -- Slice `cutAtDepth d' T` on `[s.A.length, k + 1]`
  have hT_leaves : T.leaves = s.W := hopt.1
  obtain ⟨ldP, ldQ, U, hld_U, hU, hlo₁, hlo₂, hhi₁, hhi₂⟩ :=
    cutAtDepth_sliceRange_uniform d' T (by omega : s.A.length ≤ k + 1)
      (by rw [hT_leaves]; omega) hge_all
  set sP := (flatLeaves ldP).length
  have hW_eq : flatLeaves ldP ++ (U.map CodeTree.leaves).flatten ++ flatLeaves ldQ = s.W := by
    rw [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth d' T, hld_U,
      flatLeaves_append, flatLeaves_append, flatLeaves_map_pair]
  have hldP_eq : flatLeaves ldP = s.A.take sP := by
    have h1 := congrArg (List.take sP) hW_eq
    rw [List.append_assoc, List.take_left] at h1
    simpa [List.append_assoc, List.take_append_of_le_length hlo₁] using h1
  set X := s.A.drop sP
  have hA_split : s.A = flatLeaves ldP ++ X := by
    rw [hldP_eq]; exact (List.take_append_drop sP s.A).symm
  have hX_len : X.length = s.A.length - sP := List.length_drop
  set rLen := sP + (U.map CodeTree.leaves).flatten.length - (k + 2)
  set Y_C := s.C.take rLen
  have hC_split : s.C = Y_C ++ flatLeaves ldQ := by
    have h1 := congrArg (List.drop (sP + (U.map CodeTree.leaves).flatten.length)) hW_eq
    rw [show sP + (U.map CodeTree.leaves).flatten.length =
          (flatLeaves ldP ++ (U.map CodeTree.leaves).flatten).length from
        (List.length_append ..).symm,
      List.drop_left, List.length_append] at h1
    have hpre_len : (s.A ++ s.B ++ [s.x, s.y]).length = k + 2 := by simp [k]; omega
    have h2 : s.W.drop (sP + (U.map CodeTree.leaves).flatten.length) = s.C.drop rLen := by
      rw [GWSplit.W, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpre_len]
    change flatLeaves ldQ = s.W.drop (sP + (U.map CodeTree.leaves).flatten.length) at h1
    rw [h2] at h1; rw [h1]; exact (List.take_append_drop rLen s.C).symm
  have hU_flat : (U.map CodeTree.leaves).flatten = X ++ s.B ++ [s.x, s.y] ++ Y_C := by
    have h1 : flatLeaves ldP ++ ((U.map CodeTree.leaves).flatten ++ flatLeaves ldQ) =
        flatLeaves ldP ++ ((X ++ s.B ++ [s.x, s.y] ++ Y_C) ++ flatLeaves ldQ) := by
      rw [← List.append_assoc, hW_eq, GWSplit.W, hA_split, hC_split]
      simp only [List.append_assoc]
    exact List.append_cancel_right (List.append_cancel_left h1)
  have hfinish : ∀ (V : List (CodeTree β)),
      V.length = U.length →
      (V.map CodeTree.leaves).flatten = X ++ [z] ++ s.B ++ Y_C →
      (V.map (CodeTree.weightedPathLength id)).sum + z ≤
        (U.map (CodeTree.weightedPathLength id)).sum →
      ∃ T' : CodeTree β,
        T'.leaves = s.W' ∧ T'.weightedPathLength id + z ≤ T₀.weightedPathLength id := by
    intro V hV_len hV_flat hV_wpl
    obtain ⟨T', hT'_leaves, _, hT'_cost, hT_cost⟩ :=
      replaceUniformSlice (cutAtDepth d' T) ldP ldQ U V d' hld_U hV_len
    rw [join_cutAtDepth] at hT_cost
    have hwt_eq : (V.map (CodeTree.weight id)).sum = (U.map (CodeTree.weight id)).sum := by
      rw [sum_weight_eq_sum_flatten_leaves V, sum_weight_eq_sum_flatten_leaves U, hV_flat, hU_flat]
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, z]; ac_rfl
    refine ⟨T', ?_, ?_⟩
    · have hT' : T'.leaves = flatLeaves ldP ++ (X ++ [z] ++ s.B ++ Y_C) ++ flatLeaves ldQ := by
        rw [← hV_flat]; simpa only [flatLeaves] using hT'_leaves
      rw [hT', GWSplit.W', hA_split, hC_split]; simp only [z, GWSplit.z, List.append_assoc]
    · have hle_T : T'.weightedPathLength id + z ≤ T.weightedPathLength id := by
        rw [hT'_cost, hT_cost, hwt_eq]
        have hle := add_le_add (add_le_add
          (le_refl ((ldP.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum))
          (add_le_add (le_refl (d' • (U.map (CodeTree.weight id)).sum)) hV_wpl))
          (le_refl ((ldQ.map fun p => p.2 • p.1.weight id + p.1.weightedPathLength id).sum))
        simpa only [add_assoc, add_comm, add_left_comm] using hle
      exact hle_T.trans hT_cost_le
  have hU_nn : ∀ u ∈ U, ∀ a ∈ u.leaves, 0 ≤ a := fun u hu a ha =>
    s.hnn a (by
      change a ∈ s.W; rw [← hW_eq]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatten.mpr ⟨u.leaves, List.mem_map_of_mem hu, ha⟩)))
  have hz_X : ∀ hX : X ≠ [], z ≤ X.getLast hX := by
    intro hX
    have hX_pos : 0 < X.length := List.length_pos_iff.mpr hX
    have hAne : s.A ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : X.getLast hX = s.A.getLast hAne := by
      have h1 : (flatLeaves ldP ++ X).getLast (by simp [hX]) = X.getLast hX :=
        List.getLast_append_right hX
      exact h1.symm.trans (by simp [← hA_split])
    rw [hlast]; exact s.hA hAne
  -- Shared left insertion: insert `z` after `X` into a prefix `M` of `U` covering `X ++ s.B`
  have hinsert_after_X : ∀ (M : List (CodeTree β)) (R_l : List β),
      (∀ u ∈ M, u ∈ U) →
      (M.map CodeTree.leaves).flatten ++ R_l = X ++ s.B →
      (X ≠ [] → ∃ u₀ Ms, M = u₀ :: Ms ∧ X.length < u₀.leaves.length) →
      ∃ M' : List (CodeTree β),
        M'.length = M.length + 1 ∧
        (M'.map CodeTree.leaves).flatten ++ R_l = X ++ [z] ++ s.B ∧
        (M'.map (CodeTree.weightedPathLength id)).sum ≤
          (M.map (CodeTree.weightedPathLength id)).sum := by
    intro M R_l hM_sub hM_flat hM_head
    by_cases hX : X = []
    · refine ⟨.leaf z :: M, rfl, ?_, by simp⟩
      simpa [hX, List.append_assoc] using congrArg ([z] ++ ·) hM_flat
    · obtain ⟨u₀, Ms, rfl, hX_lt⟩ := hM_head hX
      set Y := u₀.leaves.drop X.length
      have hflat' : u₀.leaves ++ ((Ms.map CodeTree.leaves).flatten ++ R_l) = X ++ s.B := by
        simpa [List.append_assoc] using hM_flat
      have hu₀_eq : u₀.leaves = X ++ Y := by
        have ht := congrArg (List.take X.length) hflat'
        rw [List.take_append_of_le_length (le_of_lt hX_lt), List.take_left] at ht
        exact (List.take_append_drop X.length u₀.leaves).symm.trans (congrArg (· ++ Y) ht)
      obtain ⟨u_L, u_R, huL, huR, hwpl⟩ :=
        splitInsert_le u₀ z hu₀_eq hX (hU_nn u₀ (hM_sub u₀ List.mem_cons_self)) (hz_X hX)
      have hYB : Y ++ ((Ms.map CodeTree.leaves).flatten ++ R_l) = s.B :=
        List.append_cancel_left (as := X) (by simpa [hu₀_eq, List.append_assoc] using hflat')
      refine ⟨u_L :: u_R :: Ms, rfl, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, huL, huR, List.cons_append, List.append_assoc,
          List.nil_append, hYB]
      · simp only [List.map_cons, List.sum_cons]
        have hle := add_le_add hwpl (le_refl ((Ms.map (CodeTree.weightedPathLength id)).sum))
        simpa only [add_assoc] using hle
  -- Decompose `U = U_init ++ [u_last]`
  set U_init := U.dropLast
  set u_last := U.getLast hU
  have hU_split : U = U_init ++ [u_last] := (List.dropLast_append_getLast hU).symm
  set s_last := (flatLeaves (ldP ++ U_init.map (·, d'))).length
  have hs_last_eq : s_last = sP + (U_init.map CodeTree.leaves).flatten.length := by
    simp [s_last, sP, flatLeaves_append, flatLeaves_map_pair]
  have hsplit_last : (cutAtDepth d' T).leafDepths =
      (ldP ++ U_init.map (·, d')) ++ (u_last, d') :: ldQ := by
    rw [hld_U, hU_split]; simp [List.map_append, List.append_assoc]
  have hk1_rel : k + 1 - s_last < u_last.leaves.length := by
    have htot : (U.map CodeTree.leaves).flatten.length =
        (U_init.map CodeTree.leaves).flatten.length + u_last.leaves.length := by
      rw [hU_split]; simp [List.map_append, List.flatten_append]
    omega
  have hdk1_rel : (depths u_last)[k + 1 - s_last]'(by rw [length_depths]; exact hk1_rel) = 1 := by
    have hq := depths_getElem_of_cutAtDepth hsplit_last hk1_rel
    rw [show s_last + (k + 1 - s_last) = k + 1 by omega, hdk1] at hq
    have := Option.some.inj hq; omega
  -- Split into Right-Type 1 (`s_last ≤ k`) vs Right-Type 2 (`s_last = k + 1`)
  by_cases hRT1 : s_last ≤ k
  · -- **Right-Type 1**: both `k` and `k + 1` lie inside `u_last`
    have hk_rel : k - s_last < u_last.leaves.length := by omega
    have hdk_rel : (depths u_last)[k - s_last]'(by rw [length_depths]; exact hk_rel) = 1 := by
      have hq := depths_getElem_of_cutAtDepth hsplit_last hk_rel
      rw [show s_last + (k - s_last) = k by omega, hdk] at hq
      have := Option.some.inj hq; omega
    obtain ⟨hj0, hu_last_eq⟩ := eq_branch_leaf_leaf_of_adj_depth_one (j := k - s_last) (by omega)
      hdk_rel (by simpa only [show k - s_last + 1 = k + 1 - s_last by omega] using hdk1_rel)
    have hlk : u_last.leaves[k - s_last]'(by omega) = s.x := by
      have hq := leaves_getElem_of_cutAtDepth hsplit_last hk_rel
      rw [show s_last + (k - s_last) = k by omega, hT_leaves, s.W_getElem?_k] at hq
      exact (Option.some.inj hq).symm
    have hlk1 : u_last.leaves[k - s_last + 1]'(by omega) = s.y := by
      have hq := leaves_getElem_of_cutAtDepth hsplit_last
        (by omega : k - s_last + 1 < u_last.leaves.length)
      rw [show s_last + (k - s_last + 1) = k + 1 by omega, hT_leaves, s.W_getElem?_k1] at hq
      exact (Option.some.inj hq).symm
    have hu_xy : u_last = .branch (.leaf s.x) (.leaf s.y) := by rwa [hlk, hlk1] at hu_last_eq
    have hYC_nil : Y_C = [] := by
      have hU_len : (U.map CodeTree.leaves).flatten.length = k + 2 - sP := by
        rw [hU_split, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, List.length_append, hu_xy]
        simp only [CodeTree.leaves_branch, CodeTree.leaves_leaf, List.length_append,
          List.length_singleton]
        omega
      simp [Y_C, show rLen = 0 by omega]
    have hUinit_flat : (U_init.map CodeTree.leaves).flatten ++ [] = X ++ s.B := by
      have h1 : (U_init.map CodeTree.leaves).flatten ++ [s.x, s.y] = (X ++ s.B) ++ [s.x, s.y] := by
        have h2 := hU_flat
        rw [hU_split, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, hu_xy, hYC_nil, List.append_nil] at h2
        simpa [List.append_assoc] using h2
      simpa using List.append_cancel_right h1
    obtain ⟨V, hV_len, hV_flat, hV_wpl⟩ := hinsert_after_X U_init []
      (fun u hu => hU_split ▸ List.mem_append_left _ hu) hUinit_flat fun hX => by
        have hne : U_init ≠ [] := by
          intro hnil; rw [hnil] at hUinit_flat
          have := congrArg List.length hUinit_flat; simp at this
          exact hX (List.length_eq_zero_iff.mp (by omega))
        rcases List.exists_cons_of_ne_nil hne with ⟨u₀, U_mid, hEq⟩
        have hhead : U.head hU = u₀ := by simp [hU_split, hEq]
        exact ⟨u₀, U_mid, hEq, by rw [hhead] at hlo₂; omega⟩
    refine hfinish V (by rw [hU_split]; simp [hV_len]) (by simpa [hYC_nil] using hV_flat) ?_
    rw [hU_split, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hu_xy]
    simpa [z] using add_le_add hV_wpl (le_refl z)
  · -- **Right-Type 2**: `s_last = k + 1`
    have hs_last_k1 : s_last = k + 1 := by omega
    have hdk1_0 : (depths u_last)[0]'(by
        rw [length_depths]; have := u_last.one_le_length_leaves; omega) = 1 := by
      simpa only [show k + 1 - s_last = 0 by omega] using hdk1_rel
    obtain ⟨R_y, hu_last_br⟩ := eq_branch_leaf_right_of_first_depth_one hdk1_0
    have hly : u_last.leaves[0]'(by have := u_last.one_le_length_leaves; omega) = s.y := by
      have hq := leaves_getElem_of_cutAtDepth hsplit_last (j := 0)
        (by have := u_last.one_le_length_leaves; omega)
      change T.leaves[s_last + 0]? = some (u_last.leaves[0]'(by
        have := u_last.one_le_length_leaves; omega)) at hq
      rw [Nat.add_zero, hs_last_k1, hT_leaves, s.W_getElem?_k1] at hq
      exact (Option.some.inj hq).symm
    have hu_y : u_last = .branch (.leaf s.y) R_y := by rwa [hly] at hu_last_br
    have hUinit_ne : U_init ≠ [] := by
      intro hnil; rw [hnil] at hs_last_eq; simp at hs_last_eq; omega
    set U_pre := U_init.dropLast
    set u_x := U_init.getLast hUinit_ne
    have hUinit_split : U_init = U_pre ++ [u_x] := (List.dropLast_append_getLast hUinit_ne).symm
    have hU_split2 : U = U_pre ++ [u_x, u_last] := by
      rw [hU_split, hUinit_split, List.append_assoc]; rfl
    have hsplit_ux : (cutAtDepth d' T).leafDepths =
        (ldP ++ U_pre.map (·, d')) ++ (u_x, d') :: ((u_last, d') :: ldQ) := by
      rw [hld_U, hU_split2]; simp [List.map_append, List.append_assoc]
    set s_x := (flatLeaves (ldP ++ U_pre.map (·, d'))).length
    have hs_x_eq : s_x = sP + (U_pre.map CodeTree.leaves).flatten.length := by
      simp [s_x, sP, flatLeaves_append, flatLeaves_map_pair]
    have hux_end : s_x + u_x.leaves.length = k + 1 := by
      rw [hUinit_split, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, List.length_append] at hs_last_eq
      omega
    have hux_len_pos := u_x.one_le_length_leaves
    have hdk_ux : (depths u_x)[u_x.leaves.length - 1]'(by rw [length_depths]; omega) = 1 := by
      have hq := depths_getElem_of_cutAtDepth hsplit_ux (j := u_x.leaves.length - 1) (by omega)
      rw [show s_x + (u_x.leaves.length - 1) = k by omega, hdk] at hq
      have := Option.some.inj hq; omega
    obtain ⟨L_x, hux_br⟩ := eq_branch_left_leaf_of_last_depth_one hdk_ux
    have hlx : u_x.leaves[u_x.leaves.length - 1]'(by omega) = s.x := by
      have hq := leaves_getElem_of_cutAtDepth hsplit_ux (j := u_x.leaves.length - 1) (by omega)
      rw [show s_x + (u_x.leaves.length - 1) = k by omega, hT_leaves, s.W_getElem?_k] at hq
      exact (Option.some.inj hq).symm
    have hu_x : u_x = .branch L_x (.leaf s.x) := by rwa [hlx] at hux_br
    have hL_flat : (U.map CodeTree.leaves).flatten =
        ((U_pre.map CodeTree.leaves).flatten ++ L_x.leaves ++ [s.x, s.y]) ++ R_y.leaves := by
      rw [hU_split2, List.map_append, List.flatten_append, List.map_cons, List.map_singleton,
        List.flatten_cons, List.flatten_singleton, hu_x, hu_y]
      simp [List.append_assoc]
    have hlen_l : ((U_pre.map CodeTree.leaves).flatten ++ L_x.leaves ++ [s.x, s.y]).length =
        (X ++ s.B ++ [s.x, s.y]).length := by
      rw [hu_x, CodeTree.leaves_branch, CodeTree.leaves_leaf, List.length_append,
        List.length_singleton] at hux_end
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hpair_inj := List.append_inj (hL_flat.symm.trans hU_flat) hlen_l
    have hRy_eq : R_y.leaves = Y_C := hpair_inj.2
    have hpre_Lx_flat : (U_pre.map CodeTree.leaves).flatten ++ L_x.leaves = X ++ s.B :=
      List.append_cancel_right hpair_inj.1
    have hU_wpl : (U.map (CodeTree.weightedPathLength id)).sum =
        (U_pre.map (CodeTree.weightedPathLength id)).sum +
          (CodeTree.branch L_x R_y).weightedPathLength id + z := by
      rw [hU_split2, List.map_append, List.sum_append, List.map_cons, List.map_singleton,
        List.sum_cons, List.sum_singleton, hu_x, hu_y]
      simp only [CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
        CodeTree.weight_leaf, zero_add, add_zero, id_eq, z, GWSplit.z]
      ac_rfl
    by_cases hcase2b : X ≠ [] ∧ U_pre = []
    · -- Left-Type 2b: `U = [branch L_x (leaf x), branch (leaf y) R_y]`, `L_x.leaves = X ++ s.B`
      obtain ⟨hX_ne, hUpre⟩ := hcase2b
      have hLx_flat : L_x.leaves = X ++ s.B := by simpa [hUpre] using hpre_Lx_flat
      have hLx_nn : ∀ a ∈ L_x.leaves, 0 ≤ a := fun a ha =>
        hU_nn u_x (by rw [hU_split2, hUpre]; simp) a
          (by rw [hu_x, CodeTree.leaves_branch]; exact List.mem_append_left _ ha)
      have hz_le_Xsum : z ≤ X.sum :=
        (hz_X hX_ne).trans (List.single_le_sum
          (fun a ha => hLx_nn a (hLx_flat ▸ List.mem_append_left _ ha)) _ (List.getLast_mem hX_ne))
      obtain ⟨L_L, L_R, hLL, hLR, hLwpl⟩ := splitInsert_le L_x z hLx_flat hX_ne hLx_nn (hz_X hX_ne)
      have hLR_wt : L_R.weight id ≤ L_x.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, CodeTree.weight_eq_sum_leaves, hLR, hLx_flat,
          List.map_id, List.map_id, List.sum_cons, List.sum_append]
        exact add_le_add hz_le_Xsum le_rfl
      refine hfinish [L_L, .branch L_R R_y] (by rw [hU_split2, hUpre]; rfl)
        (by simp [hLL, hLR, hRy_eq, List.append_assoc]) ?_
      rw [hU_wpl, hUpre]
      simp only [List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons,
        add_zero, CodeTree.weightedPathLength_branch]
      have hle := add_le_add (add_le_add (add_le_add hLwpl (le_refl (R_y.weightedPathLength id)))
        (add_le_add hLR_wt (le_refl (R_y.weight id)))) (le_refl z)
      simpa only [add_assoc, add_comm, add_left_comm] using hle
    · -- Left-Type 1 (`X = []`) and Left-Type 2a (`U_pre ≠ []`)
      obtain ⟨M', hM'_len, hM'_flat, hM'_wpl⟩ := hinsert_after_X U_pre L_x.leaves
        (fun u hu => hU_split2 ▸ List.mem_append_left _ hu) hpre_Lx_flat fun hX => by
          have hne : U_pre ≠ [] := fun hnil => hcase2b ⟨hX, hnil⟩
          rcases List.exists_cons_of_ne_nil hne with ⟨u₀, U_mid, hEq⟩
          have hhead : U.head hU = u₀ := by simp [hU_split2, hEq]
          exact ⟨u₀, U_mid, hEq, by rw [hhead] at hlo₂; omega⟩
      refine hfinish (M' ++ [.branch L_x R_y]) (by rw [hU_split2]; simp [hM'_len]) ?_ ?_
      · simp only [List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, CodeTree.leaves_branch, hRy_eq, ← List.append_assoc, hM'_flat]
      · rw [hU_wpl, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        exact add_le_add (add_le_add hM'_wpl le_rfl) le_rfl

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
      | branch _ _ =>
        obtain ⟨a, ha⟩ := h
        rcases List.mem_cons.mp ha with h0 | ha'
        · exact nomatch h0
        · exact absurd ⟨a, ha'⟩ hex
      | leaf a =>
        refine ⟨[], a, us, rfl, fun v hv => ?_⟩
        cases v with
        | leaf b => exact absurd ⟨b, hv⟩ hex
        | branch l r => exact ⟨l, r, rfl⟩

/-- **Part B1**: in an optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`, every leaf
in `B` has depth `≥ d_z` (the depth of `x + y`). -/
private theorem depth_le_of_optimal_W' {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (s : GWSplit β) {T' : CodeTree β} (hopt : IsAlphabeticOptimal id s.W' T') :
    let dz := (depths T')[s.A.length]'(by rw [length_depths, hopt.1]; simp)
    ∀ p (hp : p < (depths T').length),
      s.A.length < p → p ≤ s.A.length + s.B.length → dz ≤ (depths T')[p]'hp := by
  dsimp only
  set k := s.A.length + s.B.length
  have hT_leaves : T'.leaves = s.W' := hopt.1
  have hW'_len : s.W'.length = s.A.length + 1 + s.B.length + s.C.length := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hT_leaves]
  have ha_lt : s.A.length < (depths T').length := by omega
  set dz := (depths T')[s.A.length]'ha_lt
  by_contra hnot
  push Not at hnot
  obtain ⟨p, hp_lo, hp_hi, ⟨hp_lt, hd_lt⟩, hge_before⟩ :=
    exists_first_in_range (P := fun q => ∃ hq : q < (depths T').length, (depths T')[q]'hq < dz)
      (a := s.A.length + 1) (b := k + 1)
      (by obtain ⟨p, hp, hlo, hhi, hlt⟩ := hnot; exact ⟨p, by omega, by omega, hp, hlt⟩)
  set d := (depths T')[p]'hp_lt
  have hge_before' : ∀ q (hq : q < (depths T').length), s.A.length ≤ q → q < p →
      dz ≤ (depths T')[q]'hq := by
    intro q hq hlo hlt
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · exact Nat.le_of_not_lt fun h => hge_before q (by omega) hlt ⟨hq, h⟩
  have hge_range : ∀ q (hq : q < (depths T').length), s.A.length ≤ q → q ≤ p →
      d ≤ (depths T')[q]'hq := by
    intro q hq hlo hhi
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le hd_lt (hge_before' q hq hlo hlt))
  obtain ⟨ldP, ldQ, U, hld, hU, hlo₁, hlo₂, hhi₁, hhi₂⟩ :=
    cutAtDepth_sliceRange_uniform d T' (by omega : s.A.length ≤ p) (by rw [hT_leaves]; omega)
      hge_range
  set U_init := U.dropLast
  set u₂ := U.getLast hU
  have hU_split : U = U_init ++ [u₂] := (List.dropLast_append_getLast hU).symm
  have hp_W' : p < s.W'.length := by omega
  have hu₂_leaf : u₂ = .leaf (s.W'[p]'hp_W') ∧
      (flatLeaves (ldP ++ U_init.map (·, d))).length = p :=
    cutAtDepth_leaf_of_depth_eq (d := d) (post := ldQ)
      (by rw [hld, hU_split]; simp [List.map_append, List.append_assoc])
      (by simpa [flatLeaves_append, flatLeaves_map_pair] using hhi₁)
      (by
        have htot : (U.map CodeTree.leaves).flatten.length =
            (U_init.map CodeTree.leaves).flatten.length + u₂.leaves.length := by
          rw [hU_split]; simp [List.map_append, List.flatten_append]
        simpa [flatLeaves_append, flatLeaves_map_pair, htot, Nat.add_assoc] using hhi₂)
      (List.getElem?_eq_getElem hp_lt) (by rw [hT_leaves, List.getElem?_eq_getElem hp_W'])
  have hUinit_ne : U_init ≠ [] := by
    intro hnil
    have hp_eq : (flatLeaves ldP).length = p := by simpa [hnil] using hu₂_leaf.2
    omega
  rcases List.exists_cons_of_ne_nil hUinit_ne with ⟨u₁, U_in, hUinit_cons⟩
  have hhead : U.head hU = u₁ := by simp [hU_split, hUinit_cons]
  rw [hhead] at hlo₂
  have hU_full : U = u₁ :: U_in ++ [.leaf (s.W'[p]'hp_W')] := by
    rw [hU_split, hUinit_cons, hu₂_leaf.1]
  have hld_in : (cutAtDepth d T').leafDepths =
      (ldP ++ [(u₁, d)]) ++ U_in.map (·, d) ++ ((.leaf (s.W'[p]'hp_W'), d) :: ldQ) := by
    rw [hld, hU_full]; simp [List.map_append, List.append_assoc]
  obtain ⟨ps, hps⟩ := exists_branch_pairs_of_cutAtDepth_gt hld_in fun pos hpos hlo hhi => by
    have h1 : s.A.length < pos := by
      simp only [flatLeaves_append, flatLeaves_cons, flatLeaves_nil, List.length_append,
        List.length_nil] at hlo
      omega
    have h2 : pos < p := by
      have hp_eq := hu₂_leaf.2
      rw [hUinit_cons] at hp_eq
      simp only [flatLeaves_append, flatLeaves_cons, flatLeaves_nil, flatLeaves_map_pair,
        List.map_cons, List.length_append, List.length_nil] at hp_eq hhi
      omega
    exact lt_of_lt_of_le hd_lt (hge_before' pos hpos (le_of_lt h1) h2)
  have hWp_lt : s.W'[p]'hp_W' < s.z := s.W'_lt_z_of_B (by omega) (by omega) hp_W'
  have hsplit_u₁ : (cutAtDepth d T').leafDepths =
      ldP ++ (u₁, d) :: ((U_in ++ [CodeTree.leaf (s.W'[p]'hp_W')]).map (·, d) ++ ldQ) := by
    rw [hld, hU_full]; simp [List.append_assoc]
  set s₁ := (flatLeaves ldP).length
  have ha_rel : s.A.length - s₁ < u₁.leaves.length := by omega
  have hda_rel : (depths u₁)[s.A.length - s₁]'(by rw [length_depths]; exact ha_rel) = dz - d := by
    have hq := depths_getElem_of_cutAtDepth hsplit_u₁ ha_rel
    rw [show s₁ + (s.A.length - s₁) = s.A.length by omega, List.getElem?_eq_getElem ha_lt] at hq
    have := Option.some.inj hq; omega
  cases u₁ with
  | leaf _ =>
    simp only [depths, CodeTree.leafDepths, List.map_singleton, List.getElem_singleton] at hda_rel
    omega
  | branch L R =>
    have hld_fmt : (cutAtDepth d T').leafDepths =
        ldP ++ ((CodeTree.branch L R ::
          ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
          [CodeTree.leaf (s.W'[p]'hp_W')]).map (·, d)) ++ ldQ := by
      rw [hld, hU_full, hps]
    have hbr_nn : ∀ a ∈ (CodeTree.branch L R).leaves, 0 ≤ a := fun a ha =>
      s.hnn' a (by
        rw [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth d T', hsplit_u₁,
          flatLeaves_append, flatLeaves_cons]
        exact List.mem_append_right _ (List.mem_append_left _ ha))
    have hL_nn : ∀ a ∈ L.leaves, 0 ≤ a := fun a ha =>
      hbr_nn a (CodeTree.leaves_branch L R ▸ List.mem_append_left _ ha)
    have hR_nn : ∀ a ∈ R.leaves, 0 ≤ a := fun a ha =>
      hbr_nn a (CodeTree.leaves_branch L R ▸ List.mem_append_right _ ha)
    have hz_at : (CodeTree.branch L R).leaves[s.A.length - s₁]'ha_rel = s.z := by
      have hq := leaves_getElem_of_cutAtDepth hsplit_u₁ ha_rel
      rw [show s₁ + (s.A.length - s₁) = s.A.length by omega, hT_leaves, s.W'_getElem?_a] at hq
      exact (Option.some.inj hq).symm
    refine shiftLeft_contradiction hopt hld_fmt ?_
    by_cases hinL : s.A.length - s₁ < L.leaves.length
    · left
      have hz_L : L.leaves[s.A.length - s₁]'hinL = s.z := by
        simpa [CodeTree.leaves_branch, List.getElem_append_left hinL] using hz_at
      have hz_le_L : s.z ≤ L.weight id := by
        rw [CodeTree.weight_eq_sum_leaves, List.map_id]
        exact List.single_le_sum hL_nn _ (hz_L ▸ List.getElem_mem hinL)
      simpa [CodeTree.weight_leaf] using lt_of_lt_of_le hWp_lt hz_le_L
    · cases hR : R with
      | branch P_L P_R =>
        right
        refine ⟨P_L, P_R, rfl, ?_⟩
        have hidxR :
            s.A.length - s₁ - L.leaves.length < (CodeTree.branch P_L P_R).leaves.length := by
          rw [CodeTree.leaves_branch, hR, List.length_append] at ha_rel; omega
        have hz_R : (CodeTree.branch P_L P_R).leaves[s.A.length - s₁ - L.leaves.length]'hidxR =
            s.z := by
          rw [getElem_leaves_branch_right L R (by omega) (by rw [hR]; exact hidxR) ha_rel] at hz_at
          simpa only [hR] using hz_at
        have hz_le_R : s.z ≤ (CodeTree.branch P_L P_R).weight id := by
          rw [CodeTree.weight_eq_sum_leaves, List.map_id]
          exact List.single_le_sum (hR ▸ hR_nn) _ (hz_R ▸ List.getElem_mem hidxR)
        simpa [CodeTree.weight_leaf] using lt_of_lt_of_le hWp_lt hz_le_R
      | leaf r_val =>
        left
        have h1L := L.one_le_length_leaves
        rw [CodeTree.leaves_branch, hR, CodeTree.leaves_leaf, List.length_append,
          List.length_singleton] at ha_rel
        have hAne : s.A ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast_L : L.leaves[L.leaves.length - 1]'(by omega) = s.A.getLast hAne := by
          have hq := leaves_getElem_of_cutAtDepth hsplit_u₁ (j := L.leaves.length - 1)
            (by rw [CodeTree.leaves_branch, List.length_append]; omega)
          rw [show s₁ + (L.leaves.length - 1) = s.A.length - 1 by omega, hT_leaves,
            List.getElem?_eq_getElem (by omega), getElem_splice1_A (by omega),
            ← List.getLast_eq_getElem hAne] at hq
          have hLlt : L.leaves.length - 1 < L.leaves.length := by omega
          simpa [CodeTree.leaves_branch, List.getElem_append_left hLlt] using
            (Option.some.inj hq).symm
        have hz_le_L : s.z ≤ L.weight id := by
          rw [CodeTree.weight_eq_sum_leaves, List.map_id]
          exact (s.hA hAne).trans
            (List.single_le_sum hL_nn _ (hlast_L ▸ List.getElem_mem (by omega)))
        simpa [CodeTree.weight_leaf] using lt_of_lt_of_le hWp_lt hz_le_L

/-- **Part B2**: in an optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`, every leaf
in `B` has depth `≤ d_z + 1`. -/
private theorem depth_le_succ_of_optimal_W' {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (s : GWSplit β) {T' : CodeTree β} (hopt : IsAlphabeticOptimal id s.W' T') :
    let dz := (depths T')[s.A.length]'(by rw [length_depths, hopt.1]; simp)
    ∀ p (hp : p < (depths T').length),
      s.A.length < p → p ≤ s.A.length + s.B.length → (depths T')[p]'hp ≤ dz + 1 := by
  dsimp only
  set k := s.A.length + s.B.length
  have hT_leaves : T'.leaves = s.W' := hopt.1
  have hW'_len : s.W'.length = s.A.length + 1 + s.B.length + s.C.length := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hT_leaves]
  have ha_lt : s.A.length < (depths T').length := by omega
  set dz := (depths T')[s.A.length]'ha_lt
  have hB1 := depth_le_of_optimal_W' s hopt
  intro p hp hp_lo hp_hi
  by_contra hnot
  have hdp_ge : dz + 2 ≤ (depths T')[p]'hp := by omega
  have hge_range : ∀ q (hq : q < (depths T').length), s.A.length ≤ q → q ≤ p →
      dz ≤ (depths T')[q]'hq := by
    intro q hq hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · exact hB1 q hq hgt (hhi.trans hp_hi)
  obtain ⟨ldP, ldQ, U_rest, hld, hldP_len, hhi₁, hhi₂⟩ :=
    cutAtDepth_sliceRange_from_leaf dz T' (le_of_lt hp_lo) (by rw [hT_leaves]; omega) hge_range
      (List.getElem?_eq_getElem ha_lt) (by rw [hT_leaves, s.W'_getElem?_a])
  have hU_rest_ne : U_rest ≠ [] := by
    intro hnil; simp only [hnil, List.map_nil, List.flatten_nil, List.length_nil] at hhi₂; omega
  set U_init := CodeTree.leaf s.z :: U_rest.dropLast
  set u₂ := U_rest.getLast hU_rest_ne
  have hU_split : CodeTree.leaf s.z :: U_rest = U_init ++ [u₂] := by
    rw [show U_rest = U_rest.dropLast ++ [u₂] from (List.dropLast_append_getLast hU_rest_ne).symm]
    rfl
  have hU_drop : (CodeTree.leaf s.z :: U_rest).dropLast = U_init := by
    rw [hU_split, List.dropLast_concat]
  obtain ⟨U₁, v, U₂, hUinit_split, hU₂_br⟩ := split_last_leaf U_init ⟨s.z, List.mem_cons_self⟩
  obtain ⟨ps, hps⟩ := exists_branch_pairs hU₂_br
  have hv_le_z : v ≤ s.z := by
    have hsplit_v : (cutAtDepth dz T').leafDepths =
        (ldP ++ U₁.map (·, dz)) ++ (.leaf v, dz) :: (U₂.map (·, dz) ++ (u₂, dz) :: ldQ) := by
      rw [hld, hU_split, hUinit_split]; simp [List.map_append, List.append_assoc]
    set qv := (flatLeaves (ldP ++ U₁.map (·, dz))).length
    have hqv_lo : s.A.length ≤ qv := by
      simp only [qv, flatLeaves_append, List.length_append, hldP_len]; omega
    have hqv_lt : qv < p := by
      rw [hU_drop, hUinit_split] at hhi₁
      simp only [qv, flatLeaves_append, flatLeaves_map_pair, List.map_append, List.map_cons,
        List.flatten_append, List.flatten_cons, CodeTree.leaves_leaf, List.length_append,
        List.length_singleton, hldP_len] at hhi₁ ⊢
      omega
    have hq := leaves_getElem_of_cutAtDepth hsplit_v (j := 0) (by simp)
    rw [Nat.add_zero, hT_leaves] at hq
    change s.W'[qv]? = some v at hq
    rcases eq_or_lt_of_le hqv_lo with heq | hgt
    · rw [← heq, s.W'_getElem?_a] at hq; exact le_of_eq (Option.some.inj hq).symm
    · rw [List.getElem?_eq_getElem (by omega)] at hq
      exact le_of_lt (Option.some.inj hq ▸ s.W'_lt_z_of_B hgt (by omega))
  set pre₂ := ldP ++ U_init.map (·, dz)
  have hs₂_eq : (flatLeaves pre₂).length =
      s.A.length + (U_init.map CodeTree.leaves).flatten.length := by
    simp [pre₂, flatLeaves_append, flatLeaves_map_pair, hldP_len]
  have hs₂_ge : s.A.length + 1 ≤ (flatLeaves pre₂).length := by
    have h1 : 1 ≤ (U_init.map CodeTree.leaves).flatten.length := by
      rw [hUinit_split]; simp; omega
    omega
  have hsplit_u₂ : (cutAtDepth dz T').leafDepths = pre₂ ++ (u₂, dz) :: ldQ := by
    rw [hld, hU_split]; simp [pre₂, List.map_append, List.append_assoc]
  rw [hU_drop] at hhi₁
  have hp_rel : p - (flatLeaves pre₂).length < u₂.leaves.length := by
    have htot : 1 + (U_rest.map CodeTree.leaves).flatten.length =
        (U_init.map CodeTree.leaves).flatten.length + u₂.leaves.length := by
      have h := congrArg (fun L => (L.map CodeTree.leaves).flatten.length) hU_split
      simpa [List.map_append, List.flatten_append, Nat.add_comm] using h
    omega
  have hdp_rel :
      2 ≤ (depths u₂)[p - (flatLeaves pre₂).length]'(by rw [length_depths]; exact hp_rel) := by
    have hq := depths_getElem_of_cutAtDepth hsplit_u₂ hp_rel
    rw [show (flatLeaves pre₂).length + (p - (flatLeaves pre₂).length) = p by omega,
      List.getElem?_eq_getElem hp] at hq
    have := Option.some.inj hq; omega
  cases hu₂ : u₂ with
  | leaf _ =>
    simp only [hu₂, depths, CodeTree.leafDepths, List.map_singleton,
      List.getElem_singleton] at hdp_rel
    omega
  | branch L R =>
    simp only [hu₂] at hU_split hsplit_u₂ hp_rel hdp_rel
    have hld_fmt : (cutAtDepth dz T').leafDepths =
        (ldP ++ U₁.map (·, dz)) ++ ((CodeTree.leaf v ::
          ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
          [CodeTree.branch L R]).map (·, dz)) ++ ldQ := by
      rw [hld, hU_split, hUinit_split, hps]; simp [List.map_append, List.append_assoc]
    refine shiftRight_contradiction_of_deep_branch hopt hld_fmt hsplit_u₂ (by omega) hp_rel
      hdp_rel fun S pos hget hpos_s₂ hpos_le hp_lt h2S => ?_
    rcases adj_sum_le_weight_of_covers s.hnn' hget hpos_le hp_lt h2S with
      ⟨h1, hle⟩ | ⟨hpos_lt, h0, hle⟩
    · exact (lt_of_le_of_lt hv_le_z (s.W'_adj_sum_gt h1 (by omega) hp_hi)).trans_le hle
    · have hgt := s.W'_adj_sum_gt (q := p - 1) (by omega) (by omega) (by omega)
      simp only [show p - 1 + 1 = p by omega] at hgt
      exact (lt_of_le_of_lt hv_le_z hgt).trans_le hle

/-- **Part B3**: any optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C` lifts to an
alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C` preserving the depths of `A`, `B`, `C`,
placing `x` and `y` at depth `d_z + 1`, and having cost `T'.wpl + (x + y)`. -/
private theorem exists_lift_of_optimal {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    (s : GWSplit β) {T' : CodeTree β} (hopt : IsAlphabeticOptimal id s.W' T') :
    let dz := (depths T')[s.A.length]'(by rw [length_depths, hopt.1]; simp)
    ∃ T : CodeTree β,
      T.leaves = s.W ∧
      depths T =
        (depths T').take s.A.length ++
        ((depths T').drop (s.A.length + 1)).take s.B.length ++
        [dz + 1, dz + 1] ++
        (depths T').drop (s.A.length + 1 + s.B.length) ∧
      T.weightedPathLength id = T'.weightedPathLength id + s.z := by
  dsimp only
  set k := s.A.length + s.B.length
  have hT_leaves : T'.leaves = s.W' := hopt.1
  have hW'_len : s.W'.length = s.A.length + 1 + s.B.length + s.C.length := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hT_leaves]
  have ha_lt : s.A.length < (depths T').length := by omega
  set dz := (depths T')[s.A.length]'ha_lt
  have hB1 := depth_le_of_optimal_W' s hopt
  have hB2 := depth_le_succ_of_optimal_W' s hopt
  have hge_range : ∀ q (hq : q < (depths T').length), s.A.length ≤ q → q ≤ k →
      dz ≤ (depths T')[q]'hq := by
    intro q hq hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · exact hB1 q hq hgt hhi
  obtain ⟨ldP, ldQ, U_rest, hld_U, hldP_len, hhi₁, hhi₂⟩ :=
    cutAtDepth_sliceRange_from_leaf dz T' (Nat.le_add_right s.A.length s.B.length)
      (by rw [hT_leaves]; omega) hge_range (List.getElem?_eq_getElem ha_lt)
      (by rw [hT_leaves, s.W'_getElem?_a])
  have hW'_eq :
      flatLeaves ldP ++ (s.z :: (U_rest.map CodeTree.leaves).flatten) ++ flatLeaves ldQ = s.W' := by
    rw [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth dz T', hld_U,
      flatLeaves_append, flatLeaves_append, flatLeaves_map_pair]
    simp
  have hldP_leaves : flatLeaves ldP = s.A := by
    have h1 := congrArg (List.take s.A.length) hW'_eq
    rw [List.append_assoc, ← hldP_len, List.take_left, hldP_len,
      show s.W'.take s.A.length = s.A by
        rw [show s.W' = s.A ++ ([s.z] ++ s.B ++ s.C) by simp [List.append_assoc],
          List.take_left]] at h1
    exact h1
  have hT'_depths : depths T' =
      flatDepths ldP ++ (dz :: (U_rest.map fun u => (depths u).map (· + dz)).flatten) ++
        flatDepths ldQ := by
    rw [depths_eq_flatDepths_cutAtDepth dz T', hld_U, flatDepths_append, flatDepths_append]
    simp [flatDepths, depths, CodeTree.leafDepths, List.map_map, Function.comp_def]
  have hldP_dlen : (flatDepths ldP).length = s.A.length := by rw [length_flatDepths, hldP_len]
  have hldP_depths : flatDepths ldP = (depths T').take s.A.length := by
    rw [hT'_depths, List.append_assoc, ← hldP_dlen, List.take_left]
  have hrest_leaves : (U_rest.map CodeTree.leaves).flatten ++ flatLeaves ldQ = s.B ++ s.C := by
    have h1 : s.A ++ (s.z :: ((U_rest.map CodeTree.leaves).flatten ++ flatLeaves ldQ)) =
        s.A ++ (s.z :: (s.B ++ s.C)) := by
      rw [hldP_leaves] at hW'_eq; simpa [List.append_assoc] using hW'_eq
    exact (List.cons.inj (List.append_cancel_left h1)).2
  have hrest_depths :
      (U_rest.map fun u => (depths u).map (· + dz)).flatten ++ flatDepths ldQ =
        (depths T').drop (s.A.length + 1) := by
    have h1 : depths T' = (flatDepths ldP ++ [dz]) ++
        ((U_rest.map fun u => (depths u).map (· + dz)).flatten ++ flatDepths ldQ) := by
      rw [hT'_depths]; simp [List.append_assoc]
    rw [h1, show s.A.length + 1 = (flatDepths ldP ++ [dz]).length by simp [hldP_dlen],
      List.drop_left]
  -- Shared slice-replacement builder for both exact-fit and straddling cases
  have hlift : ∀ (V : List (CodeTree β)),
      V.length = U_rest.length + 1 →
      (V.map CodeTree.leaves).flatten ++ flatLeaves ldQ = s.B ++ [s.x, s.y] ++ s.C →
      (V.map fun v => (depths v).map (· + dz)).flatten ++ flatDepths ldQ =
        ((depths T').drop (s.A.length + 1)).take s.B.length ++ [dz + 1, dz + 1] ++
          (depths T').drop (s.A.length + 1 + s.B.length) →
      (V.map (CodeTree.weightedPathLength id)).sum =
        (U_rest.map (CodeTree.weightedPathLength id)).sum + s.z →
      ∃ T : CodeTree β,
        T.leaves = s.W ∧
        depths T =
          (depths T').take s.A.length ++
          ((depths T').drop (s.A.length + 1)).take s.B.length ++
          [dz + 1, dz + 1] ++
          (depths T').drop (s.A.length + 1 + s.B.length) ∧
        T.weightedPathLength id = T'.weightedPathLength id + s.z := by
    intro V hV_len hV_l hV_d hV_wpl
    obtain ⟨T, hT_l, hT_d, hT_c, hT'_c⟩ :=
      replaceUniformSlice (cutAtDepth dz T') ldP ldQ (.leaf s.z :: U_rest) V dz hld_U
        (by simpa using hV_len)
    rw [join_cutAtDepth] at hT'_c
    have hwt_eq : (V.map (CodeTree.weight id)).sum =
        ((CodeTree.leaf s.z :: U_rest).map (CodeTree.weight id)).sum := by
      rw [sum_weight_eq_sum_flatten_leaves, sum_weight_eq_sum_flatten_leaves]
      apply add_right_cancel (b := (flatLeaves ldQ).sum)
      rw [← List.sum_append, hV_l]
      have hU_sum : ((CodeTree.leaf s.z :: U_rest).map CodeTree.leaves).flatten.sum +
            (flatLeaves ldQ).sum = s.z + (s.B ++ s.C).sum := by
        rw [← hrest_leaves, List.sum_append]; simp [add_assoc]
      rw [hU_sum]; simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, GWSplit.z]
      ac_rfl
    refine ⟨T, ?_, ?_, ?_⟩
    · have hT_l' : T.leaves =
          flatLeaves ldP ++ ((V.map CodeTree.leaves).flatten ++ flatLeaves ldQ) := by
        simpa [flatLeaves, List.append_assoc] using hT_l
      rw [hT_l', hldP_leaves, hV_l]; simp [List.append_assoc]
    · have hT_d' : depths T = flatDepths ldP ++
          ((V.map fun v => (depths v).map (· + dz)).flatten ++ flatDepths ldQ) := by
        simpa [flatDepths, List.append_assoc] using hT_d
      rw [hT_d', hldP_depths, hV_d]; simp [List.append_assoc]
    · rw [hT_c, hT'_c, hwt_eq]
      simp only [List.map_cons, List.sum_cons, CodeTree.weightedPathLength_leaf, zero_add, hV_wpl]
      ac_rfl
  have hlen_Urest_d :
      (U_rest.map fun u => (depths u).map (· + dz)).flatten.length =
        (U_rest.map CodeTree.leaves).flatten.length := by
    simpa [flatDepths, flatLeaves, List.map_map, Function.comp_def] using
      length_flatDepths (U_rest.map (·, dz))
  by_cases hExact : (U_rest.map CodeTree.leaves).flatten.length = s.B.length
  · -- Exact fit (covers both `s.B = []` and `s.B ≠ []` when `U_rest` ends right at `k`)
    have hBC_inj := List.append_inj hrest_leaves hExact
    have hUrest_d : (U_rest.map fun u => (depths u).map (· + dz)).flatten =
        ((depths T').drop (s.A.length + 1)).take s.B.length := by
      have h1 := congrArg (List.take s.B.length) hrest_depths
      rwa [List.take_left' (by omega)] at h1
    have hldQ_d : flatDepths ldQ = (depths T').drop (s.A.length + 1 + s.B.length) := by
      have h1 := congrArg (List.drop s.B.length) hrest_depths
      rw [List.drop_left' (by omega), List.drop_drop] at h1
      simpa [Nat.add_comm] using h1
    refine hlift (U_rest ++ [.branch (.leaf s.x) (.leaf s.y)]) (by simp) ?_ ?_ ?_
    · simp only [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
        CodeTree.leaves_branch, CodeTree.leaves_leaf, hBC_inj.1, hBC_inj.2, List.append_assoc,
        List.cons_append, List.nil_append]
    · have h1 : (depths (.branch (.leaf s.x) (.leaf s.y))).map (· + dz) = [dz + 1, dz + 1] := by
        simp [depths, CodeTree.leafDepths, Nat.add_comm 1 dz]
      simp only [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
        hUrest_d, hldQ_d, h1, List.append_assoc]
    · simp [GWSplit.z]
  · -- `s.B.length < (U_rest.map leaves).flatten.length`, so `u_last` extends into `s.C`
    have hU_rest_ne : U_rest ≠ [] := by
      intro hnil
      rw [hnil, List.map_nil, List.flatten_nil, List.length_nil] at hhi₂ hExact
      omega
    have hB_pos : 0 < s.B.length := by
      have hdrop : (CodeTree.leaf s.z :: U_rest).dropLast = .leaf s.z :: U_rest.dropLast :=
        List.dropLast_cons_of_ne_nil hU_rest_ne
      rw [hdrop, List.map_cons, List.flatten_cons, CodeTree.leaves_leaf, List.length_append,
        List.length_singleton] at hhi₁
      omega
    set U_in := U_rest.dropLast
    set u_last := U_rest.getLast hU_rest_ne
    have hU_rest_split : U_rest = U_in ++ [u_last] := (List.dropLast_append_getLast hU_rest_ne).symm
    have hU_drop : (CodeTree.leaf s.z :: U_rest).dropLast = .leaf s.z :: U_in := by
      rw [hU_rest_split, ← List.cons_append, List.dropLast_concat]
    set s_last := (flatLeaves (ldP ++ (.leaf s.z :: U_in).map (·, dz))).length
    have hs_last_eq : s_last = s.A.length + 1 + (U_in.map CodeTree.leaves).flatten.length := by
      simp only [s_last, flatLeaves_append, flatLeaves_cons, flatLeaves_map_pair, List.map_cons,
        CodeTree.leaves_leaf, List.length_append, List.length_singleton, hldP_len]
      omega
    have hs_last_le : s_last ≤ k := by
      rw [hU_drop, List.map_cons, List.flatten_cons, CodeTree.leaves_leaf, List.length_append,
        List.length_singleton] at hhi₁
      omega
    have hsplit_last : (cutAtDepth dz T').leafDepths =
        (ldP ++ (.leaf s.z :: U_in).map (·, dz)) ++ (u_last, dz) :: ldQ := by
      rw [hld_U, hU_rest_split]; simp [List.map_append, List.append_assoc]
    have hlast_pos_lt : k - s_last + 1 < u_last.leaves.length := by
      have htot : (U_rest.map CodeTree.leaves).flatten.length =
          (U_in.map CodeTree.leaves).flatten.length + u_last.leaves.length := by
        rw [hU_rest_split]; simp [List.map_append, List.flatten_append]
      omega
    have hd_last_eq1 : (depths u_last)[k - s_last]'(by rw [length_depths]; omega) = 1 := by
      have hq := depths_getElem_of_cutAtDepth hsplit_last (j := k - s_last) (by omega)
      rw [show s_last + (k - s_last) = k by omega, List.getElem?_eq_getElem (by omega)] at hq
      have hle := hB2 k (by omega) (by omega) le_rfl
      have hpos := pos_of_mem_depths_of_two_le (by omega)
        (List.getElem_mem (l := depths u_last) (n := k - s_last) (by rw [length_depths]; omega))
      have := Option.some.inj hq; omega
    obtain ⟨hj0, R, hu_last_eq⟩ :=
      eq_branch_leaf_right_of_nonlast_depth_one hlast_pos_lt hd_last_eq1
    set b_last := u_last.leaves[0]'(by omega)
    have hUin_len : (U_in.map CodeTree.leaves).flatten.length = s.B.length - 1 := by omega
    have hUin_dlen :
        (U_in.map fun u => (depths u).map (· + dz)).flatten.length = s.B.length - 1 := by
      simpa [flatDepths, flatLeaves, List.map_map, Function.comp_def, hUin_len] using
        length_flatDepths (U_in.map (·, dz))
    have hrest_leaves2 :
        ((U_in.map CodeTree.leaves).flatten ++ [b_last]) ++ (R.leaves ++ flatLeaves ldQ) =
          s.B ++ s.C := by
      rw [hU_rest_split, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, hu_last_eq] at hrest_leaves
      simpa [List.append_assoc] using hrest_leaves
    have hBC_inj := List.append_inj hrest_leaves2 (by simp [hUin_len]; omega)
    have hrest_depths2 :
        ((U_in.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1]) ++
          ((depths R).map (· + (dz + 1)) ++ flatDepths ldQ) =
        (depths T').drop (s.A.length + 1) := by
      rw [hU_rest_split, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, hu_last_eq, depths_branch_leaf_map] at hrest_depths
      simpa [List.append_assoc] using hrest_depths
    have hlen_Bd : ((U_in.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1]).length =
        s.B.length := by simp [hUin_dlen]; omega
    have hBd_eq : (U_in.map fun u => (depths u).map (· + dz)).flatten ++ [dz + 1] =
        ((depths T').drop (s.A.length + 1)).take s.B.length := by
      have h1 := congrArg (List.take s.B.length) hrest_depths2
      rwa [List.take_left' hlen_Bd] at h1
    have hCd_eq : (depths R).map (· + (dz + 1)) ++ flatDepths ldQ =
        (depths T').drop (s.A.length + 1 + s.B.length) := by
      have h1 := congrArg (List.drop s.B.length) hrest_depths2
      rw [List.drop_left' hlen_Bd, List.drop_drop] at h1
      simpa [Nat.add_comm] using h1
    refine hlift (U_in ++ [.branch (.leaf b_last) (.leaf s.x), .branch (.leaf s.y) R])
      (by rw [hU_rest_split]; simp) ?_ ?_ ?_
    · simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, CodeTree.leaves_branch,
        CodeTree.leaves_leaf]
      rw [← hBC_inj.1, ← hBC_inj.2]; simp [List.append_assoc]
    · have h1 : (depths (.branch (.leaf b_last) (.leaf s.x))).map (· + dz) =
          [dz + 1, dz + 1] := by simp [depths, CodeTree.leafDepths, Nat.add_comm 1 dz]
      simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, h1, depths_branch_leaf_map]
      rw [← hBd_eq, ← hCd_eq]; simp [List.append_assoc]
    · rw [hU_rest_split, hu_last_eq]
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, CodeTree.weightedPathLength_branch,
        CodeTree.weightedPathLength_leaf, CodeTree.weight_leaf, zero_add, id_eq, GWSplit.z]
      ac_rfl

/-! ## Main optimality induction and public headlines -/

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
      -- Transfer the `gwStep_spec` properties to `s : GWSplit β`
      have h2dec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
          (A ++ B ++ [x, y])[i + 2]'hi < (A ++ B ++ [x, y])[i]'(by omega) := by
        intro i hi
        have hmap : (FA ++ FB ++ [fx, fy]).map WeightedTree.wt = A ++ B ++ [x, y] := by
          simp [A, B, x, y, List.map_append]
        have hi' : i + 2 < (FA ++ FB ++ [fx, fy]).length := by
          rw [← List.length_map (f := WeightedTree.wt), hmap]; exact hi
        simpa only [← hmap, List.getElem_map] using h2decF i hi'
      have hC : ∀ c cs, C = c :: cs → x ≤ c := by
        intro c cs hC_eq
        cases hFC : FC with
        | nil => simp [C, hFC] at hC_eq
        | cons fc fcs =>
          have h1 : fc.wt = c := (List.cons.inj (by simpa [C, hFC] using hC_eq)).1
          exact h1 ▸ hCF fc fcs hFC
      have hA : ∀ ha : A ≠ [], x + y ≤ A.getLast ha := fun ha => by
        have hFA_ne : FA ≠ [] := fun h => ha (by simp [A, h])
        rw [show A.getLast ha = (FA.getLast hFA_ne).wt from
          List.getLast_map (f := WeightedTree.wt) (by simpa [A] using ha)]
        exact hAF hFA_ne
      have hB : ∀ w ∈ B, w < x + y := fun w hw => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw; exact hBF u hu
      let s : GWSplit β := ⟨A, B, C, x, y, hws_eq ▸ hnn, h2dec, hC, hA, hB⟩
      -- Apply IH to the reduced weight list `ws' = s.W'`
      set ws' := s.W'
      have hws'_len : ws'.length = k + 1 + C.length := by simp [ws', s, k, a, b]; omega
      obtain ⟨t₁', ht₁'_p1, ht₁'_nd, ht₁'_mem, T', hT'_opt, hT'_depths⟩ :=
        ih ws'.length (by omega) ws' rfl (List.ne_nil_of_length_pos (by omega)) s.hnn'
      -- Explicit leaf substitution `φ : ℕ → CodeTree ℕ` linking `F_ws'` to `F'`
      let φ : ℕ → CodeTree ℕ := fun i =>
        if i < a then .leaf i
        else if i = a then .branch (.leaf k) (.leaf (k + 1))
        else if i ≤ k then .leaf (i - 1)
        else .leaf (i + 1)
      set F_ws' : List (WeightedTree ℕ β) := ws'.mapIdx fun i b => ⟨.leaf i, b⟩
      set m : WeightedTree ℕ β := ⟨.branch fx.tree fy.tree, x + y⟩
      set F' : List (WeightedTree ℕ β) := FA ++ [m] ++ FB ++ FC
      have hF'_eq_step : FA ++ m :: FB ++ FC = F' := by simp [F', List.append_assoc]
      have hF'_wt : F'.map WeightedTree.wt = ws' := by
        simp [F', ws', s, A, B, C, m, List.map_append]
      have hF_get : ∀ j (hj : j < F.length), F[j]'hj = ⟨.leaf j, ws[j]'(by omega)⟩ :=
        fun j hj => by simp [F]
      have hfx_eq : fx = ⟨.leaf k, x⟩ := by
        have h1 : F[k]'(by omega) = fx := by
          simp only [hF_eq, show k = FA.length + FB.length by omega]
          exact getElem_splice2_x _
        have htree : fx.tree = .leaf k := congrArg WeightedTree.tree (h1.symm.trans (hF_get k _))
        cases fx; dsimp only [x] at htree ⊢; rw [htree]
      have hfy_eq : fy = ⟨.leaf (k + 1), y⟩ := by
        have h1 : F[k + 1]'(by omega) = fy := by
          simp only [hF_eq, show k = FA.length + FB.length by omega]
          exact getElem_splice2_y _
        have htree : fy.tree = .leaf (k + 1) :=
          congrArg WeightedTree.tree (h1.symm.trans (hF_get (k + 1) _))
        cases fy; dsimp only [y] at htree ⊢; rw [htree]
      have hmap_eq : mapForest φ F_ws' = F' := by
        have hlen_m : (mapForest φ F_ws').length = F'.length := by
          simp [mapForest, F_ws', F', hws'_len, hFA_len, hFB_len, hFC_len, k]; omega
        apply List.ext_getElem hlen_m
        intro i hi₁ hi₂
        have hi_ws' : i < ws'.length := by simpa [mapForest, F_ws'] using hi₁
        have hlhs : (mapForest φ F_ws')[i]'hi₁ = ⟨φ i, ws'[i]'hi_ws'⟩ := by
          simp [mapForest, F_ws', substTree, CodeTree.map, CodeTree.join]
        have hwsi : ws'[i]'hi_ws' = (F'[i]'hi₂).wt := by simp only [← hF'_wt, List.getElem_map]
        rw [hlhs, hwsi]
        by_cases hlt_a : i < a
        · have hF'i : F'[i]'hi₂ = F[i]'(by omega) := by
            simp only [F', hF_eq]; rw [getElem_splice1_A (by omega), getElem_splice2_A (by omega)]
          rw [hF'i, hF_get i (by omega)]; simp [φ, hlt_a]
        · by_cases heq_a : i = a
          · subst heq_a
            have hF'a : F'[a]'hi₂ = m := by simp only [F', ← hFA_len]; exact getElem_splice1_z _
            rw [hF'a]; simp [φ, m, hfx_eq, hfy_eq]
          · by_cases hle_k : i ≤ k
            · have hF'i : F'[i]'hi₂ = F[i - 1]'(by omega) := by
                simp only [F', hF_eq]
                rw [getElem_splice1_B (by omega) (by omega),
                  getElem_splice2_B (by omega) (by omega)]
                congr 1; omega
              rw [hF'i, hF_get (i - 1) (by omega)]; simp [φ, hlt_a, heq_a, hle_k]
            · have hF'i : F'[i]'hi₂ = F[i + 1]'(by omega) := by
                simp only [F', hF_eq]
                rw [getElem_splice1_C (by omega) (by omega),
                  getElem_splice2_C (by omega) (by omega)]
                congr 1; omega
              rw [hF'i, hF_get (i + 1) (by omega)]; simp [φ, hlt_a, heq_a, hle_k]
      -- Compute `gwPhase1 F = some (substTree φ t₁')`
      set t₁ := substTree φ t₁'
      have ht₁_p1 : gwPhase1 F = some t₁ := by
        rcases hF_c : F with _ | ⟨f₀, _ | ⟨f₁, frest⟩⟩
        · simp [hF_c] at hF_2
        · simp [hF_c] at hF_2
        · rw [gwPhase1_step (hF'_eq_step ▸ hF_c ▸ hstep), ← hmap_eq, gwPhase1_mapForest, ht₁'_p1]
          rfl
      -- Check `t₁.leaves.Nodup` and `∀ j, j ∈ t₁.leaves ↔ j < ws.length`
      have ht₁_leaves : t₁.leaves = (t₁'.leaves.map fun i => (φ i).leaves).flatten := by
        dsimp only [t₁]
        rw [substTree, CodeTree.leaves_join, CodeTree.leaves_map, List.map_map]; rfl
      have ht₁_nd : t₁.leaves.Nodup := by
        rw [ht₁_leaves, ← List.flatMap_def]
        refine List.nodup_flatMap.mpr ⟨fun i _ => by simp only [φ]; split_ifs <;> simp, ?_⟩
        exact ht₁'_nd.imp_of_mem fun {i j} hi hj hne z hzi hzj => by
          have hi_lt := (ht₁'_mem i).mp hi; have hj_lt := (ht₁'_mem j).mp hj
          simp only [φ] at hzi hzj
          split_ifs at hzi <;> split_ifs at hzj <;>
            simp only [CodeTree.leaves_leaf, CodeTree.leaves_branch, List.mem_singleton,
              List.mem_append] at hzi hzj <;> omega
      have ht₁_mem : ∀ j, j ∈ t₁.leaves ↔ j < ws.length := by
        intro j
        rw [ht₁_leaves, List.mem_flatten]
        constructor
        · rintro ⟨_, hys, hj⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hys
          have hi_lt := (ht₁'_mem i).mp hi
          simp only [φ] at hj
          split_ifs at hj <;>
            simp only [CodeTree.leaves_leaf, CodeTree.leaves_branch, List.mem_singleton,
              List.mem_append] at hj <;> omega
        · intro hj
          by_cases h1 : j < a
          · exact ⟨(φ j).leaves, List.mem_map_of_mem ((ht₁'_mem j).mpr (by omega)),
              by simp [φ, h1]⟩
          · by_cases h2 : j < k
            · refine ⟨(φ (j + 1)).leaves,
                List.mem_map_of_mem ((ht₁'_mem (j + 1)).mpr (by omega)), ?_⟩
              simp [φ, show ¬ j + 1 < a by omega, show j + 1 ≠ a by omega, show j + 1 ≤ k by omega]
            · by_cases h3 : j = k ∨ j = k + 1
              · refine ⟨(φ a).leaves, List.mem_map_of_mem ((ht₁'_mem a).mpr (by omega)), ?_⟩
                rcases h3 with rfl | rfl <;> simp [φ]
              · refine ⟨(φ (j - 1)).leaves,
                  List.mem_map_of_mem ((ht₁'_mem (j - 1)).mpr (by omega)), ?_⟩
                simp [φ, show ¬ j - 1 < a by omega, show j - 1 ≠ a by omega,
                  show ¬ j - 1 ≤ k by omega, show j - 1 + 1 = j by omega]
      -- Lift `T'` via Theorem B (`exists_lift_of_optimal`)
      obtain ⟨T, hT_leaves, hT_depths_eq, hT_wpl⟩ := exists_lift_of_optimal s hT'_opt
      dsimp only [s] at hT_depths_eq
      -- Prove `IsAlphabeticOptimal id ws T` using Theorem A + `exists_isAlphabeticOptimal`
      have hT_opt : IsAlphabeticOptimal id ws T := by
        refine ⟨hws_eq.symm ▸ hT_leaves, fun t_any ht_any => ?_⟩
        obtain ⟨T_opt, hopt_opt⟩ := exists_isAlphabeticOptimal id (xs := ws) hne
        obtain ⟨T'_cand, hT'_cand_leaves, hT'_cand_le⟩ :=
          exists_reduced_add_le s (hws_eq ▸ hopt_opt)
        calc T.weightedPathLength id = T'.weightedPathLength id + (x + y) := hT_wpl
          _ ≤ T'_cand.weightedPathLength id + (x + y) :=
              add_le_add (hT'_opt.2 T'_cand hT'_cand_leaves) le_rfl
          _ ≤ T_opt.weightedPathLength id := hT'_cand_le
          _ ≤ t_any.weightedPathLength id := hopt_opt.2 t_any ht_any
      -- Prove `depths T = extractDepths ws.length t₁` element-by-element
      have hT_depths : depths T = extractDepths ws.length t₁ := by
        have hT_dlen : (depths T).length = ws.length := by rw [length_depths, hT_leaves, hws_eq]
        have hT'_dlen : (depths T').length = ws'.length := by rw [length_depths, hT'_opt.1]
        apply List.ext_getElem (by rw [hT_dlen, length_extractDepths])
        intro j hj₁ hj₂
        have hj : j < ws.length := by omega
        have hextract_val : ∀ (i δ : ℕ) (hi : i < ws'.length),
            (j, δ) ∈ (φ i).leafDepths →
            (extractDepths ws.length t₁)[j]'hj₂ = δ + (depths T')[i]'(by omega) := by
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
              List.mem_map.mpr ⟨(i, d_i), hd_i, rfl⟩, List.mem_map.mpr ⟨(j, δ), hmem_φ, rfl⟩⟩
          rw [hdi_eq]; exact getElem_extractDepths_of_mem ht₁_nd hmem_t₁ hj
        set dz := (depths T')[A.length]'(by omega)
        set dA := (depths T').take A.length
        set dB := ((depths T').drop (A.length + 1)).take B.length
        set dC := (depths T').drop (A.length + 1 + B.length)
        have hdA_len : dA.length = a := by simp [dA, hT'_dlen, hws'_len, a]; omega
        have hdB_len : dB.length = b := by simp [dB, hT'_dlen, hws'_len, k, a, b]; omega
        have hT_sp : depths T = dA ++ dB ++ [dz + 1, dz + 1] ++ dC := hT_depths_eq
        by_cases h1 : j < a
        · rw [hextract_val j 0 (by omega) (by simp [φ, h1, CodeTree.leafDepths]), zero_add]
          simp only [hT_sp]
          rw [getElem_splice2_A (by omega), List.getElem_take]
        · by_cases h2 : j < k
          · rw [hextract_val (j + 1) 0 (by omega) (by
                simp [φ, show ¬ j + 1 < a by omega, show j + 1 ≠ a by omega,
                  show j + 1 ≤ k by omega, CodeTree.leafDepths]), zero_add]
            simp only [hT_sp]
            rw [getElem_splice2_B (by omega) (by omega), List.getElem_take, List.getElem_drop]
            congr 1; omega
          · by_cases h3 : j = k
            · subst h3
              rw [hextract_val a 1 (by omega) (by simp [φ, CodeTree.leafDepths]), Nat.add_comm 1]
              simp only [hT_sp, show k = dA.length + dB.length by omega]
              exact getElem_splice2_x _
            · by_cases h4 : j = k + 1
              · subst h4
                rw [hextract_val a 1 (by omega) (by simp [φ, CodeTree.leafDepths]), Nat.add_comm 1]
                simp only [hT_sp, show k = dA.length + dB.length by omega]
                exact getElem_splice2_y _
              · rw [hextract_val (j - 1) 0 (by omega) (by
                    simp [φ, show ¬ j - 1 < a by omega, show j - 1 ≠ a by omega,
                      show ¬ j - 1 ≤ k by omega, show j - 1 + 1 = j by omega,
                      CodeTree.leafDepths]), zero_add]
                simp only [hT_sp]
                rw [getElem_splice2_C (by omega) (by simp [dC, hT'_dlen, hws'_len]; omega)
                    (by rw [← hT_sp]; exact hj₁),
                  List.getElem_drop]
                congr 1; omega
      exact ⟨t₁, ht₁_p1, ht₁_nd, ht₁_mem, T, hT_opt, hT_depths⟩

/-- Unregistered milestone step toward `#9320` (after [GarsiaWachs1977], [Kingston1988], and
[Filliatre2008]; primary-source verification/registration and an `O(n log n)` Phase 1 bound remain
open on `#9320`): for every nonempty symbol list `xs` and nonnegative weight function `w`, pure-list
Phase 1 produces a realizable depth assignment `ds = gwDepths w xs`, Phase 2 (`buildFromDepths`)
succeeds and reconstructs an alphabetic tree `t = garsiaWachs w xs` preserving exact left-to-right
leaf order (`t.leaves = xs`) and exact per-leaf depths (`t.leafDepths = ds`), and `t` is optimal
among all alphabetic binary trees on `xs`. -/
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
  have ht_wpl : t.weightedPathLength w = T.weightedPathLength id := by
    have hmap_T : ∀ (u : CodeTree β) (ys : List α) (h : ys.length = u.leaves.length),
        ys.map w = u.leaves → (replaceLeaves u ys h).map w = u := by
      intro u
      induction u with
      | leaf b =>
        intro ys h hmap
        rcases ys with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at h
        simp only [CodeTree.leaves_leaf, List.map_cons, List.map_nil, List.cons.injEq,
          and_true] at hmap
        simp only [replaceLeaves, CodeTree.map, hmap]
      | branch l r ihl ihr =>
        intro ys h hmap
        simp only [CodeTree.leaves_branch, List.length_append] at h
        have hsplit : (ys.take l.leaves.length).map w ++ (ys.drop l.leaves.length).map w =
            l.leaves ++ r.leaves := by rw [← List.map_append, List.take_append_drop, hmap]; rfl
        have hinj := List.append_inj hsplit (by simp; omega)
        simp only [replaceLeaves, CodeTree.map, ihl _ _ hinj.1, ihr _ _ hinj.2]
    rw [← CodeTree.weightedPathLength_map (w₁ := w) (w₂ := id) (f := w) t (fun _ => rfl),
      hmap_T T xs hlen_T hT_opt.1.symm]
  have ht_opt : IsAlphabeticOptimal w xs t := by
    refine ⟨ht_leaves, fun t' ht' => ?_⟩
    rw [ht_wpl, ← CodeTree.weightedPathLength_map (w₁ := w) (w₂ := id) (f := w) t' (fun _ => rfl)]
    exact hT_opt.2 (t'.map w) (by rw [CodeTree.leaves_map, ht'])
  exact ⟨xs.zip (extractDepths xs.length t₁), t, hgwD, hgw, ht_leaves, ht_ld, ht_opt⟩

/-- Unregistered milestone step toward `#9320` (optimality corollary of `garsiaWachs_spec`, after
[GarsiaWachs1977], [Kingston1988], and [Filliatre2008]): whenever `garsiaWachs w xs = some t` for
nonnegative weights `w`, `t` is an optimal alphabetic binary tree for `(w, xs)`. -/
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

/-- Bridge corollary of `garsiaWachs_spec` to `OptimalBST.optCost` (step toward `#9320`): for every
nonnegative leaf-weight sequence `q : ℕ → β`, `garsiaWachs q (List.range (n + 1))` succeeds and
attains exact minimum cost `OptimalBST.optCost (OptimalBST.knuthWeight (fun _ => 0) q) 0 n`. -/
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
