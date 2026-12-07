/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

/-!
# Collected results: deterministic subquadratic unrestricted-universe Zero-Weight Triangle and 3SUM
-/

open Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

register_result "chan-unrestricted-zero-triangle-wordram" where
  title := "Deterministic O(t³ (log log t)² / log t) word-RAM Zero-Weight Triangle for \
    unrestricted integer weights"
  topic := "algorithms"
  sources := [
    { paper := Chan2008, theorem := unverified, locator := unverified }
  ]
  theorems := [
    chanDomZeroTriangleProgram_decidesInTime,
    chanDomZeroTriangleSteps_le_div_log,
    uniformDecidableInO_chanDomZeroTriangle
  ]
  corollaries := [
    chanDomZeroTriangleListProgram_computesListInTime,
    tendsto_chanDomZeroTriangleSteps_div_cube_zero,
    not_readsWidth_chanDomZeroTriangleCode,
    isRandFree_chanDomZeroTriangleCode
  ]
  review := .recorded
  scope := "Deterministic (IsRandFree), width-blind (¬ReadsWidth), standard-basis \
    (Cslib.WordRAM.Basis.standard) Word-RAM decider chanDomZeroTriangleProgram for tripartite \
    Zero-Weight Triangle (ExactTriangle.HasZeroTriangle) on ZeroTriangleInstance I over \
    arbitrary signed integer weights with no polynomial magnitude bound, admissible at every \
    word width W ≥ 6 * ⌈log₂(I.t + 2)⌉ with z.natAbs < 2^(W - 4). Partitions the middle layer \
    into length-only slabs of size chanSlabSize t and runs explicit-stack dominance search with \
    in-place heapsort and bisection in O(t³ (log log t)² / log t) instructions \
    (chanDomZeroTriangleSteps_le_div_log, uniformDecidableInO_chanDomZeroTriangle). Compared \
    with Chan2008's O(n³ / log n) real-RAM APSP bound, this formalization targets exact \
    Zero-Weight Triangle on the standard integer Word RAM with an extra (log log t)² factor; \
    Algorithmica 2008 internal theorem and section locators are marked unverified."

register_result "unrestricted-convolution-3sum-wordram" where
  title := "Deterministic O(n² (log log n)² / log n) word-RAM unrestricted Convolution-3SUM"
  topic := "algorithms"
  sources := [
    { paper := Chan2008, theorem := unverified, locator := unverified },
    { paper := VassilevskaWilliamsWilliams2013, theorem := unverified, locator := unverified }
  ]
  theorems := [
    unrestrictedConv3SumProgram_decidesInTime,
    unrestrictedConv3SumSteps_le_div_log,
    uniformDecidableInO_unrestrictedConv3Sum
  ]
  corollaries := [
    unrestrictedConv3SumListProgram_computesListInTime,
    tendsto_unrestrictedConv3SumSteps_div_sq_zero,
    not_readsWidth_unrestrictedConv3SumCode,
    isRandFree_unrestrictedConv3SumCode
  ]
  review := .recorded
  scope := "Deterministic (IsRandFree), width-blind (¬ReadsWidth), standard-basis \
    (Cslib.WordRAM.Basis.standard) Word-RAM decider unrestrictedConv3SumProgram for \
    Cslib.Algorithms.ThreeSum.Convolution on arbitrary signed integer lists input : List ℤ with \
    no polynomial magnitude restriction, admissible at every word width \
    W ≥ max 8 (6 * ⌈log₂(n + 2)⌉) with z.natAbs < 2^(W - 6). Reduces Convolution-3SUM via \
    Cslib.Algorithms.ThreeSum.convolution_iff_sqrt with t = ⌊√n⌋ + 1 to 2 * t calls to the \
    unrestricted Zero-Weight Triangle subroutine, running in O(n² (log log n)² / log n) \
    Word-RAM instructions (unrestrictedConv3SumSteps_le_div_log, \
    uniformDecidableInO_unrestrictedConv3Sum). Primary-source internal theorem and section \
    locators in Chan2008 and VassilevskaWilliamsWilliams2013 are marked unverified."

register_result "gronlund-pettie-unrestricted-3sum-foundations" where
  title := "Combinatorial and block-size foundations for subquadratic unrestricted 3SUM"
  topic := "algorithms"
  sources := [
    { paper := GronlundPettie2018, theorem := unverified, locator := unverified }
  ]
  theorems := [
    hasSolution_iff_compressed,
    exists_distinct_triple_of_four_pairs,
    insertSortByCmp_spec,
    threeSumBlockSize_asymptotics
  ]
  corollaries := [
    indexBucket_collision_bound,
    threeSumBlockSize_spec,
    threeSum_tableSize_le_sqrt
  ]
  review := .recorded
  scope := "Pure mathematical and combinatorial foundations for unrestricted-universe \
    distinct-position 3SUM: run-length compression equivalence (hasSolution_iff_compressed), \
    the 3-bad-pair distinctness lemma (exists_distinct_triple_of_four_pairs), tie-cycle-safe \
    insertion sort (insertSortByCmp_spec), bucket collision bound (indexBucket_collision_bound), \
    and the length-only block schedule threeSumBlockSize achieving √r table size \
    (threeSum_tableSize_le_sqrt) and O(r (log log r)^(3/2) / √(log r)) block-search factor \
    (threeSumBlockSize_asymptotics). Only these combinatorial and asymptotic building blocks \
    are formalized here, not an end-to-end Word-RAM decider for general distinct-position 3SUM. \
    JACM 2018 internal theorem and section locators are marked unverified."
