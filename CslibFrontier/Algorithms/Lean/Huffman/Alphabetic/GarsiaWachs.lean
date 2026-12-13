/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.Basic
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs.Phase1
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs.Optimality

/-!
# Pure-List Two-Phase Garsia–Wachs Algorithm (Milestone Step Toward `#9320`)

Umbrella module re-exporting the pure-list two-phase Garsia–Wachs algorithm (`garsiaWachs`) after
[GarsiaWachs1977], [Kingston1988], and [Filliatre2008] for constructing an optimal alphabetic
binary `CodeTree α` on any nonempty leaf sequence `xs : List α` with nonnegative weights
`w : α → β` over an ordered cancellative additive commutative monoid `β` (`ℕ`, `ℤ`, `ℚ`, `ℝ`, ...),
together with its exact alphabetic optimality (`garsiaWachs_spec`,
`isAlphabeticOptimal_garsiaWachs`) and pure-list operation counts (`gwPhase1Merges_eq`,
`gwPhase1Comparisons_le`).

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

## Implementation notes

The proof is factored into five cohesive submodules under `Alphabetic/GarsiaWachs/`:
* `GarsiaWachs.Phase1`: pure-list Phase 1 loop, operation counts, `StepSpec`, and depth extraction.
* `GarsiaWachs.TreeSurgery`: `depths`, `replaceLeaves`, `cutAtDepth`, `replaceUniformSlice`,
  `mirror` symmetry, leaf-insertion surgery, Step A0 depth equalization, and shallow subtrees.
* `GarsiaWachs.LevelCut`: `cutAtDepth` range-slicing structures (`UniformSliceRange`,
  `LeafSliceRange`, `LeafBranchesBranchSlice`), pair-shift algebra, and optimal-tree contradiction
  lemmas (`shiftRight_contradiction`, `contradiction_of_deep_after_shallow`).
* `GarsiaWachs.Reduction`: `GWSplit`, Claim A1, Theorem A (`exists_reduced_add_le`), Parts B1–B2,
  and Theorem B (`exists_lift_of_optimal`, `LiftSpec`).
* `GarsiaWachs.Optimality`: strong optimality induction and public headline theorems.

This umbrella module publicly re-exports `Phase1` and `Optimality` (and `Alphabetic.Basic`), while
keeping the tree-surgery, level-cut, and reduction machinery privately imported inside `Optimality`.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Kingston1988] Jeffrey H. Kingston, *A New Proof of the Garsia–Wachs Algorithm*, Journal of
  Algorithms 9(1), pp. 129–136, 1988.
* [Filliatre2008] Jean-Christophe Filliâtre, *A Functional Implementation of the Garsia–Wachs
  Algorithm (Functional Pearl)*, ACM SIGPLAN Workshop on ML, pp. 91–96, 2008.
-/
