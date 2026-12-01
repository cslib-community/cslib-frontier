/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Frege.Pigeonhole

/-!
# Collected results: polynomial-size Frege refutations of PHP and separation from resolution
-/

register_result "buss-frege-pigeonhole-separation" where
  title := "Buss: polynomial-size Frege refutations of the pigeonhole principle and exponential \
    separation from resolution"
  topic := "proof complexity"
  sources := [
    { paper := Buss1987, theorem := unverified, locator := unverified },
    { paper := Haken1985, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.exists_frege_refutation_pigeonhole_poly,
    Cslib.Logic.PL.CNF.frege_pigeonhole_poly_and_resolution_exp,
    Cslib.Logic.PL.CNF.frege_exponential_separation_resolution
  ]
  scope := "For every n, the non-onto pigeonhole CNF PHP^(n+1)_n (CNF.pigeonhole (n + 1) n), \
    encoded as Frege hypotheses via Clause.toFormula, has a Frege refutation of total symbol size \
    (Frege.proofSize L) at most 2^92 * (n + 2)^20, proved via balanced ripple-carry adder trees \
    and Kalmar truth-table instantiation rather than Buss's carry-save addition; the polynomial \
    degree (20) and leading constant (2^92) are explicit and unoptimized. Combined with Haken's \
    2^⌊n/24⌋ resolution lower bound (CNF.two_pow_le_of_refutableInSize_pigeonhole), this gives an \
    unconditional exponential separation between Frege symbol size and resolution line count on \
    PHP^(n+1)_n. Cook–Reckhow p-simulation packaging with explicit bit encodings is not included \
    here."
