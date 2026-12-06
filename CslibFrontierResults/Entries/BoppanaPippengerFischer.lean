/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.AverageSensitivity
import CslibFrontier.Computability.Circuit.Boolean.PippengerFischer

/-!
# Collected results: Boppana AC⁰ average sensitivity and Pippenger–Fischer circuit simulation
-/

register_result "boppana-ac0-average-sensitivity" where
  title := "Boppana: O_d((log G)^(d-1)) average sensitivity bound for AC⁰ circuits"
  topic := "circuit complexity"
  sources := [
    { paper := Boppana1997, theorem := unverified, locator := unverified },
    { paper := Hastad1986, theorem := unverified, locator := unverified },
    { paper := ODonnell2014, theorem := "Theorem 4.30",
      locator := "arXiv:2105.10386, Chapter 4, Section 4.5, Theorem 4.30 (p. 106) & \
        Section 4.6 Notes (p. 111)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Unbounded.totalInfluence_le_of_computes_of_depthWith_le,
    Cslib.Circuits.Boolean.Unbounded.totalInfluence_le_of_computes_of_depth_le
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Unbounded.two_rpow_le_size_of_totalInfluence,
    Cslib.Circuits.Boolean.Unbounded.two_rpow_le_size_of_sqrt_le_totalInfluence,
    Cslib.Circuits.Boolean.exists_polylog_totalInfluence_of_mem_AC0,
    Cslib.Circuits.Boolean.notMem_AC0_of_totalInfluence,
    Cslib.Circuits.Boolean.notMem_AC0_of_sqrt_le_totalInfluence
  ]
  scope := "Unconditional over all n, d, and unbounded fan-in {¬, ∧, ∨} circuits C of AND/OR \
    depth at most d and AND/OR gate count G = C.program.cost andOrCost (negations free; \
    totalInfluence_le_of_computes_of_depth_le specializes to gate depth C.depth ≤ d and \
    C.size). Proves I[f] ≤ 8 * 34^(d-1) * (⌈log₂(G + 4)⌉ + (d - 2) * ⌈log₂(32 * d)⌉ + 7)^(d-1) \
    with n-independent constants, together with the 2^Ω_d(n^(1/(2(d-1)))) fixed-depth size lower \
    bound and ∉ AC0 criteria from Ω(√n) total influence."
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    ODonnell2014 arXiv:2105.10386 (SHA-256 624b3357); Boppana1997 and Hastad1986 \
    paywalled/unverified; not human review."

register_result "boppana-dnf-average-sensitivity" where
  title := "Boppana: bounded-width DNF and CNF average sensitivity is at most 2w"
  topic := "circuit complexity"
  sources := [
    { paper := Boppana1997, theorem := unverified, locator := unverified },
    { paper := ODonnell2014, theorem := "Proposition 4.7",
      locator := "arXiv:2105.10386, Chapter 4, Section 4.1, Proposition 4.7 (p. 95)" }
  ]
  theorems := [
    Cslib.BitString.totalInfluence_dnf_le_two_mul,
    Cslib.BitString.totalInfluence_cnf_le_two_mul
  ]
  corollaries := [
    Cslib.BitString.totalInfluence_signVal_le_two_mul_of_forall_true
  ]
  scope := "Every width-w DNF and every width-w CNF over any finite variable set ι has total \
    influence (average sensitivity) at most 2 * w, proved via hypercube boundary-edge symmetry \
    (totalInfluence_signVal_eq_two_mul_expect_true)."
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    ODonnell2014 arXiv:2105.10386 (SHA-256 624b3357); Boppana1997 paywalled/unverified; \
    not human review."

register_result "pippenger-fischer-dtime-to-circuit-size" where
  title := "Pippenger–Fischer: DTIME(t) ⊆ SIZE(O((n + t) log(n + t)))"
  topic := "circuit complexity"
  sources := [
    { paper := PippengerFischer1979, theorem := unverified, locator := unverified },
    { paper := Wegener1987, theorem := "Theorem 9.2.3",
      locator := "Chapter 9, Section 9.2, Theorems 2.1–2.3 (pp. 271–277; ECCC cobf.pdf)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.PippengerFischer.complexity_slice_acceptedWithin_le_nlogn,
    Cslib.Circuits.Boolean.PippengerFischer.exists_mem_SIZE_nlogn_of_mem_DTIME
  ]
  corollaries := [
    Cslib.Circuits.Boolean.PippengerFischer.exists_complexity_slice_nlogn_of_computableInTime,
    Cslib.Circuits.Boolean.PippengerFischer.complexity_b2_slice_le_nlogn_of_computableInLinearTime
  ]
  scope := "Unconditional for every deterministic multi-tape Turing machine (MultiTapeTM) with \
    finitely many states and every time bound t : ℕ → ℕ. Directly synthesizes an O((n + t n + 2) \
    * (⌊log₂(n + t n + 2)⌋ + 1)) De Morgan (and full binary-basis B₂) Boolean circuit family via \
    a 2-adic hierarchical-tape circuit schedule; does not formalize Pippenger–Fischer Section 3's \
    intermediate oblivious-Turing-machine predicate."
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    Wegener1987 ECCC cobf.pdf (SHA-256 48b78fa4); PippengerFischer1979 paywalled/unverified; \
    not human review."
