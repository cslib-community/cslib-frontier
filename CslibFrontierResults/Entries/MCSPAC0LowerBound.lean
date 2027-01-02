/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.MCSP.AC0LowerBound

/-!
# Unconditional `AC⁰` lower bounds for `GapMCSP` and `MCSP`
-/

open Cslib.MCSP in
register_result "mcsp-ac0-lower-bound" where
  title := "Unconditional AC⁰ and constant-depth quasipolynomial-size lower bounds for GapMCSP \
    and MCSP"
  topic := "meta-complexity"
  sources := [
    { paper := AllenderBuhrmanKouckyVanMelkebeekRonneburger2006,
      theorem := "Theorem 21 and Corollary 22 (Oct. 2005 revision)",
      locator := "Author revision KT.pdf (Oct. 17, 2005), Section 2.3, p. 13 \
        (with Theorem 11, p. 9); SICOMP 2006 unverified" },
    { paper := Braverman2010,
      theorem := "Main Theorem and Corollary 2 (ECCC TR09-011)",
      locator := "ECCC TR09-011 (2009), Section 1.2, p. 2, and Section 3, p. 9 \
        (JACM 2010 unverified)" }
  ]
  theorems := [
    yesThreshold_lt_of_separates_gapMCSP,
    not_exists_quasipoly_constDepth_separates_gapMCSP,
    gapMCSP_yesSet_notMem_AC0,
    mcsp_shannonThreshold_notMem_AC0
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Braverman.fools_unbounded_of_isKWiseIndependent,
    exists_isKWiseIndependent_lowComplexity
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against \
    Braverman2010 ECCC TR09-011 (SHA-256 6f28e9e9) and ABKMR Oct. 2005 KT.pdf \
    (SHA-256 71343970) / ECCC TR02-028 (13707526); published JACM/SICOMP paywalled; \
    not human review."
  scope := "Unconditional lower bounds for GapMCSP and MCSP against nonuniform constant-depth \
    unbounded fan-in Boolean circuits (Circuits.Boolean.AC0 and constant-depth eventually \
    quasipolynomial size 2 ^ ((Nat.log2 (N + 1) + 1) ^ c)). Truth tables of length N = 2 ^ n are \
    evaluated under the De Morgan circuit-size measure (complexity Boolean.interpretation). Proves \
    that for any superpolynomial yes-threshold s₁, no constant-depth eventually \
    quasipolynomial-size family eventually separates GapMCSP.yesSet s₁ from \
    GapMCSP.noSet (fun m => 2 ^ m / (5 * m)), whence GapMCSP.yesSet s ∉ AC0 for every \
    superpolynomial s eventually at most 2 ^ n / (5 * n) (in particular \
    s n = 2 ^ n / (5 * n)). Proof route: deduplicating input wires removes the explicit \
    FanInAtMost hypothesis from Braverman's theorem [Braverman2010], and degree-< k polynomials \
    over BinaryField n yield k-wise independent truth tables of De Morgan circuit size at most \
    n + k * (13 * n ^ 2 + 8 * n)."
