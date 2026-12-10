/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.ArthurMerlin

/-!
# Collected results: relativized Arthur–Merlin games and `coNP^A ⊄ AM^A`
-/

register_result "relativized-conp-not-subset-am" where
  title := "There exists an oracle A relative to which coNP^A is not contained in AM^A"
  topic := "interactive proofs"
  sources := [
    { paper := FortnowSipser1988, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.exists_compl_unaryLengthLanguage_notMem_AMWithOracle,
    Cslib.Complexity.exists_coNPWithOracle_not_subset_AMWithOracle
  ]
  corollaries := [
    Cslib.Complexity.AM_subset_AMWithOracle,
    Cslib.Complexity.AMWithOracle_eq_AM,
    Cslib.Complexity.NPWithOracle_subset_AMWithOracle,
    Cslib.Complexity.BPPWithOracle_subset_AMWithOracle
  ]
  review := .recorded
  scope := "Canonical polynomial-time oracle multi-tape Turing machines with two-message \
    public-coin completeness ≥ 2/3 and soundness ≤ 1/3 (AMWithOracle). Diagonalizes the unary \
    coNP^A language (unaryLengthLanguage A)ᶜ against all polynomial-time oracle AM verifiers \
    via double-counting queries on accepting coin-witness pairs. Formalizes two-message AM^A \
    (not unbounded-round IP^A). Paper-level citation only; awaits independent statement-to-source \
    check."
