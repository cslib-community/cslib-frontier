/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.Matching.MonomerDimer.FPRAS

/-!
# Collected results: Jerrum-Sinclair 1989 matching and monomer-dimer FPRAS

## References

* [M. Jerrum and A. Sinclair, *Approximating the Permanent*][JerrumSinclair1989], Section 4
  (pp. 1162--1166, Eq. (9), Theorems 4.1--4.2, Corollaries 4.3--4.5).
* Uses `CslibFrontierResults.Registry` authored by Christian Reitwiessner and Samuel Schlesinger.
-/

register_result "js89-monomer-dimer-matching-fpras" where
  title := "Fully polynomial randomized approximation schemes for graph matching counts and the \
    unary-weighted monomer-dimer partition function"
  topic := "counting complexity"
  sources := [
    { paper := JerrumSinclair1989,
      theorem := "Section 4 Corollaries 4.3, 4.4, and 4.5",
      locator := "SIAM J. Comput. 18(6) (1989), Section 4 p. 1166 (Corollaries 4.3--4.5), using \
        Eq. (9) p. 1162 and Theorems 4.1--4.2 pp. 1163--1166" }
  ]
  theorems := [
    Cslib.Complexity.dist_eval_monomerDimerSamplerPPT_le,
    Cslib.Complexity.graphMatchingCount_isFPRAS,
    Cslib.Complexity.graphMatchingCount_mem_FPRAS,
    Cslib.Complexity.unaryMonomerDimerPartitionFn_isRatFPRAS
  ]
  corollaries := [
    Cslib.Complexity.isPPTOn_monomerDimerSamplerPPT,
    Cslib.Complexity.isPPTOn_monomerDimerBasePPT,
    Cslib.Complexity.approx_monomerDimerBasePPT,
    Cslib.Complexity.approx_matchingCountPPT,
    Cslib.Complexity.approx_monomerDimerPartitionFnPPT,
    Cslib.Complexity.isPPTOn_monomerDimerStepPPT,
    Cslib.Complexity.isPPTOn_simulate_monomerDimerStepPPT,
    Cslib.Complexity.dist_eval_monomerDimerStepFn_le,
    Cslib.Complexity.dist_eval_simulate_monomerDimerStepFn_le
  ]
  review := .recorded
  reviewNote := "Recorded from manual/sources/jsv-permanent.md against the published journal scan \
    of JerrumSinclair1989 (SHA-256 \
    607ee31f4dbea8dd7cc3f59ca27915252334671268c6b4251069a23cd8ada3e9); not yet separately \
    human-reviewed."
  scope := "Framed simple graphs encoded by encGraph for unweighted matching counts \
    (GraphMatchingCount in FPRAS encGraph, Corollary 4.5) and strictly positive unary rational \
    edge-weighted graphs PositiveUnaryWeightedGraph under encPositiveUnaryWeightedGraph for the \
    monomer-dimer partition function (IsRatFPRAS outputting encRat, Corollary 4.4) and the \
    almost-Gibbs matching sampler within total-variation distance (1 / 2) ^ q (Corollary 4.3). \
    All algorithms are strict PPT ProbComp realizations. Standard Lean axioms only."
