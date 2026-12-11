/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.MassTransfer
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness

/-! # Short point lists for CNFs and super-parity AC⁰ circuit lower bounds -/

register_result "li-zhong-cnf-short-point-list-partition" where
  title := "Short point-list partition of bounded-width CNFs"
  topic := "circuit complexity"
  sources := [
    { paper := LiZhong2026, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_pointList_partition,
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_pointList_partition_eps
  ]
  review := .recorded
  scope := "For every natural m, b, integer C ≥ 1, and width-b CNF H on Fin m, the satisfying \
    assignments of H partition into at most ∑_{j ≤ ⌊m / C⌋} C(m, j) · 2^j pairwise-disjoint \
    width-b closures widthClosure b (A i), where each list A i consists of satisfying \
    assignments of H with 1 ≤ |A i| ≤ 2^(C * b) * (b * (Nat.log 2 (2 * m + 1) + 1) + 1). \
    In the ε-parameterized corollary, for every ε > 0 there exists K > 0 such that for all \
    m ≥ 1 and b, every width-b CNF partitions into at most 2^(ε * m) closures with \
    |A i| ≤ 2^(K * b) * Real.log (m + 2)."

register_result "chukhin-li-mihajlin-zhong-cnf-mass-transfer" where
  title := "Expected bounded-width CNF mass under random restrictions"
  topic := "circuit complexity"
  sources := [
    { paper := Chukhin2026, theorem := unverified, locator := unverified },
    { paper := LiZhong2026, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.AC0ShortPointList.expect_cnfMass_restrict_le_one,
    Cslib.Circuits.Boolean.AC0ShortPointList.expect_cnfMass_restrict_le_one_of_le
  ]
  review := .recorded
  scope := "For every width-k CNF H on Fin m, b ≥ 1, and p ∈ [0, 1) satisfying \
    ∑_{b < j ≤ k} C(k, j) · (2p / (1 - p))^j ≤ 1 (in particular, 1 ≤ b ≤ k and \
    p ≤ b / (64 * k)), the expected signed width-b CNF mass cnfMass b of the restricted \
    indicator cnfInd (H.restrictBy ρ) under the product distribution rpWeight p is at most 1, \
    with no dependence on the number of clauses in H."

register_result "li-zhong-goldreich-tal-trilinear-cnf-correlation" where
  title := "Simultaneous bounded-width CNF correlation bound for the Goldreich–Tal trilinear form"
  topic := "circuit complexity"
  sources := [
    { paper := LiZhong2026, theorem := unverified, locator := unverified },
    { paper := GoldreichTal2018, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_bad_z_widthCNF_le
  ]
  review := .recorded
  scope := "For the 𝔽₂-trilinear form T_a(x, y, z) = ∑_{i, j < a} z_{i + j} x_i y_j (mod 2) \
    under any restriction ρ on Fin (2 * a) leaving free sets freeX ρ and freeY ρ of size at \
    least r ≥ 16 with |ρ.free| ≤ 6 * r, 1 ≤ t, 4 * t ≤ r, and difference multiplicity at most \
    D with t * D ≤ |freeY ρ|, all z outside a bad subset of fraction at most \
    2^(mFree * L) * (t + 1) * 2^(-t * r / 8) satisfy \
    |trilinearCorr ρ z (cnfInd (H.restrictBy ρ))| ≤ 2^(-r / 30) simultaneously for every \
    width-b CNF H on Fin (2 * a)."

register_result "li-zhong-ac0-goldreich-tal-lower-bound" where
  title := "Super-parity AC⁰ size lower bound for the Goldreich–Tal trilinear form"
  topic := "circuit complexity"
  sources := [
    { paper := LiZhong2026, theorem := unverified, locator := unverified },
    { paper := Chukhin2026, theorem := unverified, locator := unverified },
    { paper := GoldreichTal2018, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_two_rpow_le_size_goldreichTal_depthWith,
    Cslib.Circuits.Boolean.AC0ShortPointList.exists_two_rpow_le_size_goldreichTal_depth,
    Cslib.Circuits.Boolean.AC0ShortPointList.goldreichTal_notMem_AC0
  ]
  review := .recorded
  scope := "For every constant depth d ≥ 3, there exists c > 0 such that for all sufficiently \
    large n, every unbounded fan-in Boolean circuit over Unbounded.signature of AND/OR-depth \
    depthWith Unbounded.andOrCost ≤ d (negations free) or standard depth ≤ d computing the \
    explicit Goldreich–Tal trilinear function goldreichTal n has size at least \
    2^(c * (n * log n)^(1 / (d - 1))), beating Håstad's 2^(Ω(n^(1 / (d - 1)))) parity lower \
    bound and placing Language.ofSlices goldreichTal outside AC0."
