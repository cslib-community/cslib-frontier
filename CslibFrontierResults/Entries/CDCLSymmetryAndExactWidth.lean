/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Resolution.CDCLSymmetryAndExactWidth

/-!
# Collected results: `CDCL ↔ Resolution`, `SymRes` `PHP`, and exact Resolution widths
-/

register_result "cdcl-resolution-two-way-simulation" where
  title := "Quantitative two-way simulation between 1-UIP asserting CDCL with restarts and \
    general Resolution"
  topic := "proof complexity"
  sources := [
    { paper := AtseriasFichteThurley2011,
      theorem := "Theorem 17 and Corollary 18",
      locator := "JAIR 40 (2011), arXiv:1401.3868 (SHA-256 345a6a50), §3.5.2–§4, pp. 370–371" },
    { paper := PipatsrisawatDarwiche2011, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.CDCLRefutableInSteps.refutableInSize,
    Cslib.Logic.PL.CNF.IsProof.cdclRefutableInSteps_of_width_le,
    Cslib.Logic.PL.CNF.RefutableInSize.cdclRefutableInSteps
  ]
  review := .recorded
  scope := "Formalizes a nondeterministic 1-UIP asserting CDCL transition system with restarts \
    over Clause V (CNF.CDCLStep / CNF.cdclLTS / CNF.CDCLRefutableInSteps) and proves a \
    quantitative two-way simulation with general DAG Resolution: any T-step CDCL refutation \
    extracts a general Resolution refutation of at most (2 * n + 1) * T + 1 lines (and \
    unsatisfiability), while any general Resolution refutation of length s and width w on n \
    variables is simulated by 1-UIP asserting CDCL with restarts in at most \
    (n + 2) * (w + 1) * s transitions (hence (n + 2) * (n + 1) * s unconditionally). Unlike \
    Atserias–Fichte–Thurley (JAIR 40:353–373, Theorem 17 and Corollary 18), which proves a \
    high-probability bound under random decision order, the forward simulation here is \
    nondeterministic (matching the proof-complexity model of Pipatsrisawat–Darwiche 2011, whose \
    journal PDF was not inspected locally)."

register_result "krishnamurthy-symres-pigeonhole" where
  title := "Krishnamurthy: quadratic-size Symmetry-Rule Resolution (SymRes) refutations of \
    PHP^{n+1}_n"
  topic := "proof complexity"
  sources := [
    { paper := Krishnamurthy1985, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.symRefutableInSize_sound_and_rigid,
    Cslib.Logic.PL.CNF.symRefutableInSize_pigeonhole_succ
  ]
  review := .recorded
  scope := "Formalizes Resolution augmented with the global variable-permutation symmetry rule \
    (CNF.IsSymProof / CNF.SymRefutableInSize), proves soundness, inclusion of ordinary \
    Resolution, collapse to ordinary Resolution on rigid formulas, and constructs an explicit \
    (2 * n ^ 2 + 2 * n + 1)-line SymRes refutation of CNF.pigeonhole (n + 1) n for every n : ℕ. \
    The paywalled Acta Informatica 1985 PDF was not inspected locally."

register_result "exact-resolution-width-benchmarks" where
  title := "Exact Resolution refutation widths for PHP, EPHP, GT_n, and Count_2^{2k+1}"
  topic := "proof complexity"
  sources := [
    { paper := AtseriasDalmau2008,
      theorem := "Lemma 2, Lemma 3, Theorem 2, and Lemma 6",
      locator := "UPC submitted preprint submitted.pdf (SHA-256 67608688), §3–§4, pp. 5–7" },
    { paper := BonetGalesi2001,
      theorem := "Theorem 3.1",
      locator := "UPC author copy computational_complexity.pdf (SHA-256 95513169), §3, pp. 6–8" },
    { paper := Stalmarck1996, theorem := unverified, locator := unverified },
    { paper := Ajtai1990, theorem := unverified, locator := unverified },
    { paper := BeameEtAl1996, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.refutableInWidth_pigeonhole_iff,
    Cslib.Logic.PL.CNF.refutableInWidth_pigeonholeExt_iff,
    Cslib.Logic.PL.CNF.refutableInWidth_ordering_iff_and_cdcl,
    Cslib.Logic.PL.CNF.nonempty_duplicatorStrategy_countTwo,
    Cslib.Logic.PL.CNF.refutableInWidth_countTwo_iff
  ]
  review := .recorded
  scope := "Establishes exact zero-slack Resolution refutation width iff characterizations on \
    four standard proof-complexity CNF families: CNF.pigeonhole m n for n < m (exact width \
    if n = 0 then 0 else max 2 n), 3-CNF CNF.pigeonholeExt m n for n < m (exact width \
    if n = 0 then 1 else max 3 n), CNF.ordering n for 1 ≤ n (exact width if n = 1 then 0 else \
    if n = 2 then 2 else max 3 (n - 1), together with a ((n ^ 2 + 2) * (n + 1) ^ 4)-step CDCL \
    refutation), and CNF.countTwo (2 * k + 1) (explicit 2k-pebble Atserias–Dalmau Duplicator \
    strategy for k ≥ 1, exact width 2k for all k, and (2k + 1)-pebble impossibility for k ≥ 1). \
    Paywalled texts for Stalmarck1996, Ajtai1990, and BeameEtAl1996 were not inspected locally."
