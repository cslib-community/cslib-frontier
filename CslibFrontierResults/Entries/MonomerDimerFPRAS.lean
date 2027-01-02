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

Registers the Jerrum-Sinclair (1989) Section 4 Corollaries 4.4 and 4.5 FPRAS endpoints together
with an independent (`original := true`) total-variation almost-Gibbs matching sampler companion
entry.

## References

* [M. Jerrum and A. Sinclair, *Approximating the Permanent*][JerrumSinclair1989], Section 4
  (pp. 1162--1166, Eq. (9) p. 1162, Theorem 4.2 pp. 1164--1166, and Corollaries 4.4--4.5 p. 1166;
  the Lean proof replaces Theorem 4.1's adaptive `G⁺`/`G⁻` reduction on p. 1163 with non-adaptive
  edge-addition telescoping `∏ Z(G_k) / Z(G_{k+1})`).
* Uses `CslibFrontierResults.Registry` authored by Christian Reitwiessner and Samuel Schlesinger.
-/

register_result "js89-monomer-dimer-matching-fpras" where
  title := "Fully polynomial randomized approximation schemes for graph matching counts and the \
    unary-weighted monomer-dimer partition function"
  topic := "counting complexity"
  sources := [
    { paper := JerrumSinclair1989,
      theorem := "Section 4 Corollaries 4.4 and 4.5",
      locator := "SIAM J. Comput. 18(6) (1989), Section 4 p. 1166 (Corollaries 4.4 and 4.5), \
        using Eq. (9) p. 1162 and Theorem 4.2 pp. 1164--1166 (replacing Theorem 4.1's adaptive \
        G^+/G^- reduction on p. 1163 with non-adaptive edge-addition telescoping)" }
  ]
  theorems := [
    Cslib.Complexity.graphMatchingCount_isFPRAS,
    Cslib.Complexity.graphMatchingCount_mem_FPRAS,
    Cslib.Complexity.unaryMonomerDimerPartitionFn_isRatFPRAS
  ]
  corollaries := [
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
    edge-weighted graphs PositiveUnaryWeightedGraph under encPositiveUnaryWeightedGraph (both \
    numerators and denominators encoded in unary) for the monomer-dimer partition function \
    (IsRatFPRAS outputting encRat, Corollary 4.4). The Lean proof uses Theorem 4.2 via \
    canonical-paths mixing time and replaces Theorem 4.1's adaptive G^+/G^- reduction \
    (z^+ >= z^-, p. 1163) with non-adaptive edge-addition telescoping \
    (prod Z(G_k) / Z(G_{k+1}), paying a polynomial factor x.maxNum + 1). All algorithms are \
    strict PPT ProbComp realizations. This entry covers Corollaries 4.4 and 4.5 only and does \
    not claim Corollary 4.3's pointwise multiplicative ratio (1 + eps) almost W-generator (the \
    companion total-variation almost-Gibbs sampler is registered separately under \
    monomer-dimer-tv-gibbs-sampler with original := true). Standard Lean axioms only."

register_result "monomer-dimer-tv-gibbs-sampler" where
  title := "Strict PPT total-variation almost-Gibbs sampler for the monomer-dimer distribution"
  topic := "counting complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.dist_eval_monomerDimerSamplerPPT_le
  ]
  corollaries := [
    Cslib.Complexity.isPPTOn_monomerDimerSamplerPPT,
    Cslib.Complexity.validMatchingBits_of_mem_support_monomerDimerSamplerPPT
  ]
  review := .recorded
  scope := "Library-original total-variation sampler entry (original := true, sources := []; \
    background context: JerrumSinclair1989 Section 4 Theorem 4.2, pp. 1164--1166). For any \
    strictly positive unary rational edge-weighted graph x : UnaryWeightedGraph (with \
    x.IsPositive) and unary precision parameter q : Nat, monomerDimerSamplerPPT x q is a \
    strict PPT ProbComp program (isPPTOn_monomerDimerSamplerPPT) outputting a valid matching \
    bit-vector (validMatchingBits_of_mem_support_monomerDimerSamplerPPT) whose decoded \
    distribution lies within total-variation distance (1 / 2) ^ q of monomerDimerGibbs \
    (dist_eval_monomerDimerSamplerPPT_le). Provides a total-variation almost-Gibbs sampler \
    rather than Jerrum-Sinclair (1989) Section 4 Corollary 4.3's pointwise multiplicative ratio \
    (1 + eps) / relative-pointwise-distance almost W-generator (additive dyadic coin rounding \
    of order 2 ^ (-B) does not preserve multiplicative ratios on low-probability matchings). \
    Standard Lean axioms only."
