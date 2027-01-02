/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Bimatrix.PPADHardness.ClassL
import CslibFrontier.GameTheory.Bimatrix.PPADHardness.GCircuitReduction

/-!
# Collected results: Class `L` bimatrix games and `Poly3GCircuit` reduction

Registers the Chen-Deng-Teng [ChenDengTeng2009] endpoints formalized in
`CslibFrontier.GameTheory.Bimatrix.PPADHardness.ClassL` and
`CslibFrontier.GameTheory.Bimatrix.PPADHardness.GCircuitReduction`: Definition 6.1 (Class `L`),
Lemma 6.2 (Nearly Uniform Capacities), Property A1 and Lemmas 6.3-6.4 (Figure 3 and Appendix D
generalized-circuit gate gadgets), Lemma 5.7 (polynomial-time bit-model search reduction from
`Poly3GCircuit` to `PolyBimatrixNash 13 1` and `BimatrixNash`, with `PPAD` membership and
totality), and Theorem 4.7 (Appendix B existence of `1 / K ^ c`-approximate solutions for all
integer `3 ≤ c`).

## Attribution

Primary modules `CslibFrontier.GameTheory.Bimatrix.PPADHardness.ClassL` and
`CslibFrontier.GameTheory.Bimatrix.PPADHardness.GCircuitReduction`, together with their
`GCircuit.Basic` and `PPADHardness.WellSupported` dependencies, were authored by Samuel
Schlesinger (verified via `git log --follow`), building on in-repo `TFNP`, `Bimatrix`,
`Foundations.Data.List.SumIndicator`, rational encodings/decoders, and registry/multi-tape
polynomial-time infrastructure authored by Christian Reitwiessner, Edward Lockhart, Karn Seth,
OpenAI, and Samuel Schlesinger (`cslib-frontier`, Apache-2.0). Greenfield Lean 4 formalization
with no external third-party Lean repository adapted.
-/

register_result "class-l-nearly-uniform-capacities" where
  title := "Class L bimatrix games and nearly uniform node capacities"
  topic := "algorithmic game theory"
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Definition 6.1 (Class L) and Lemma 6.2 (Nearly Uniform Capacities)",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 6.3, \
        Definition 6.1, Equations (1)-(2), and Lemma 6.2 (pp. 23-24)" }
  ]
  theorems := [
    Cslib.GameTheory.BimatrixGame.inClassL_iff,
    Cslib.GameTheory.BimatrixGame.InClassL.mulVec_bounds,
    Cslib.GameTheory.BimatrixGame.InClassL.vecMul_bounds,
    Cslib.GameTheory.BimatrixGame.InClassL.nearlyUniformCapacities_of_bounds,
    Cslib.GameTheory.BimatrixGame.InClassL.nearlyUniformCapacities
  ]
  review := .recorded
  reviewNote := "Registered from manual/sources/ppad-nash.md (ChenDengTeng2009 arXiv:0704.1678v1, \
    53 pp., SHA-256 c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed, Section 6.3 \
    pp. 23-24) for subsequent separate source checking. Not yet separately human-reviewed."
  scope := "Formalizes Chen-Deng-Teng Definition 6.1 (InClassL, characterized by inClassL_iff), \
    Equations (1)-(2) (InClassL.mulVec_bounds, InClassL.vecMul_bounds), and Lemma 6.2 \
    (InClassL.nearlyUniformCapacities_of_bounds, InClassL.nearlyUniformCapacities) for real \
    bimatrix games G : BimatrixGame (Fin K × Bool) (Fin K × Bool). Strategy indexing uses \
    Fin K × Bool rather than {1, ..., 2K} with a bijection C : V → {1, 3, ..., 2K - 1}: (v, false) \
    carries nodeVal x v = x[v] (odd index 2k - 1), (v, true) carries nodeCap x v - nodeVal x v \
    (even index 2k), and nodeCap x v = x (v, false) + x (v, true) models x_C[v]. Departures from \
    arXiv:0704.1678v1 Section 6.3: (1) InClassL K M G parameterizes Definition 6.1 over an \
    arbitrary real block weight M : ℝ for the 2 × 2 block-diagonal Generalized Matching Pennies \
    prototype gmpMat K M (requiring A - A* ∈ [0, 1] and B + A* ∈ [0, 1]); \
    nearlyUniformCapacities_of_bounds proves the general non-strict bound |nodeCap x v - 1 / K| \
    ≤ 2 / M and |nodeCap y v - 1 / K| ≤ 2 / M for every t-well-supported Nash equilibrium with \
    t ≤ 1 whenever 2 < M / K (recovering CDT's printed bound 1 / K ^ 3 at M = 2 * K ^ 3 for \
    K ≥ 2, where CDT's proof implicitly needs M / K > 2). (2) The specialized theorem \
    nearlyUniformCapacities sets M = 4 * K ^ 3 (twice CDT's printed M = 2 * K ^ 3, while still \
    satisfying M + 1 ≤ 8 * K ^ 3 = (2 * K) ^ 3 for Property A1), tightening the capacity \
    deviation from 1 / K ^ 3 to ε₀ = 1 / (2 * K ^ 3) for all K ≥ 1 (implicit in v : Fin K) so \
    downstream 1 / (8 * K ^ 3) dyadic grid rounding preserves 1 / K ^ 3 circuit accuracy and \
    polynomial witness length."

register_result "gcircuit-class-l-simulation" where
  title := "Class L bimatrix gadget simulation of generalized circuits (all nine gates)"
  topic := "algorithmic game theory"
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Section 6.1-6.2 (Property A1, Figure 3), Lemma 6.3 (Constraint P[eps]), and \
        Lemma 6.4 (Constraints P[T, eps])",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 6.1-6.2, \
        Property A1, Property 1, and Figure 3 (pp. 22-23); Section 6.4, Lemmas 6.3-6.4 \
        (pp. 25-26); Appendix D (pp. 52-53)" }
  ]
  theorems := [
    Cslib.GameTheory.BimatrixGame.gcircuitGame_inClassL,
    Cslib.GameTheory.BimatrixGame.abs_gcircuitEntry_le,
    Cslib.GameTheory.BimatrixGame.gcircuitGame_isApproxSolutionWith_wide,
    Cslib.GameTheory.BimatrixGame.gcircuitGame_isApproxSolutionWith
  ]
  review := .recorded
  reviewNote := "Registered from manual/sources/ppad-nash.md (ChenDengTeng2009 arXiv:0704.1678v1, \
    53 pp., SHA-256 c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed, Section 6 \
    pp. 22-26 and Appendix D pp. 52-53) for subsequent separate source checking. Not yet \
    separately human-reviewed."
  scope := "Formalizes the 2K × 2K simulation game gcircuitGame S = (A* + ∑ L[g], -A* + ∑ R[g]) \
    over Fin S.numNodes × Bool for all nine Figure 3 gate kinds (const, mulConst, copy, add, sub, \
    lt, or, and, not): Lemma 6.3 (gcircuitGame_inClassL), Property A1 (abs_gcircuitEntry_le, \
    bounding every rational entry by N ^ 3 = (2 * K) ^ 3), and Lemma 6.4 across Section 6.4 and \
    Appendix D (gcircuitGame_isApproxSolutionWith_wide, gcircuitGame_isApproxSolutionWith). \
    Departures from arXiv:0704.1678v1 Sections 4.2 and 6: (1) GCircuitCode.WellFormed requires \
    4 ≤ S.numNodes (making CDT's asymptotic 1 / K ± ε >> ε explicit via 20 * ε₀ < 1 / K), \
    rational gate parameters alpha : ℚ (rather than arbitrary real α ∈ ℝ), distinct output nodes, \
    in1 ≠ in2 on binary gates, and the additional subtraction guard g.in2 ≠ g.out on sub gates \
    (omitted in CDT Section 4.2 but required so Figure 3's column-2k entries R_{2k₂-1, 2k} and \
    R_{2k-1, 2k} do not collide and exceed 1 in Lemma 6.3). (2) gcircuitGame uses block weight \
    M = 4 * K ^ 3 instead of CDT's M = 2 * K ^ 3 and takes a 1 / (2 * K ^ 3)-WSNE rather than a \
    1 / K ^ 3-WSNE, while still preserving Property A1 (4 * K ^ 3 + 1 ≤ 8 * K ^ 3). (3) Rather \
    than single-tolerance SatGate K (1 / K ^ 3) alone, gcircuitGame_isApproxSolutionWith_wide \
    proves the stronger two-tolerance bound IsApproxSolutionWith S (1 / (5 * K)) \
    (1 / (2 * K ^ 3)), widening Boolean gate input tolerances on or/and/not to 1 / (5 * K) while \
    keeping all outputs, arithmetic gates, and Lemma 6.3 node upper bounds 0 ≤ x[v] ≤ 1 / K + \
    1 / (2 * K ^ 3) at ε₀ = 1 / (2 * K ^ 3); gcircuitGame_isApproxSolutionWith specializes the \
    input margin to 3 / (2 * K ^ 3) for dyadic rounding (both imply standard IsApproxSolution at \
    1 / (2 * K ^ 3) via IsApproxSolution.of_approxWith)."

register_result "poly3-gcircuit-to-poly13-bimatrix" where
  title := "Polynomial-time search reduction from Poly3GCircuit to Poly13Bimatrix and BimatrixNash"
  topic := "algorithmic game theory"
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Lemma 5.7 (Gcircuit to Bimatrix, formalized at Poly_{13}-Bimatrix in the bit \
        model)",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 5, Lemma 5.7 \
        (p. 21); Section 6.1, Normalization and reduction outline (p. 22)" }
  ]
  theorems := [
    Cslib.GameTheory.BimatrixCode.Poly3GCircuit_searchReducible_Poly13Bimatrix,
    Cslib.GameTheory.BimatrixCode.Poly3GCircuit_searchReducible_BimatrixNash,
    Cslib.GameTheory.BimatrixCode.Poly3GCircuit_mem_PPAD,
    Cslib.GameTheory.BimatrixCode.Poly3GCircuit_mem_TFNP,
    Cslib.GameTheory.BimatrixCode.Poly3GCircuit_isTotalSearch
  ]
  review := .recorded
  reviewNote := "Registered from manual/sources/ppad-nash.md (ChenDengTeng2009 arXiv:0704.1678v1, \
    53 pp., SHA-256 c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed, Section 5 \
    p. 21 and Section 6.1 p. 22) for subsequent separate source checking. Not yet separately \
    human-reviewed."
  scope := "Formalizes CDT Lemma 5.7 as a native multi-tape Turing-machine polynomial-time search \
    reduction SearchReducible encGCircuit encBimatrix Poly3GCircuit (PolyBimatrixNash 13 1), \
    together with its composition to exact BimatrixNash and the resulting PPAD membership, TFNP \
    membership, and totality of Poly3GCircuit (via PolyBimatrixNash_searchReducible_BimatrixNash \
    and landed BimatrixNash_mem_PPAD). Departures from arXiv:0704.1678v1 Lemma 5.7 and Section \
    6.1: (1) Capacity scale and approximation exponent: CDT Lemma 5.7 prints Poly_3-Gcircuit ≤ \
    Poly_{12}-Bimatrix using M = 2 * K ^ 3 and 2 / N ^ 12-approximate Nash (p. 22) without \
    controlling rational witness bit-length; here gcircuitToNormBimatrixCode uses M = 4 * K ^ 3 \
    (ε₀ = 1 / (2 * K ^ 3)), normalizes entries via normEntry (N ^ 3) q = (q + N ^ 3) / (2 * N ^ 3) \
    with N = 2 * K ≥ 8, and targets PolyBimatrixNash 13 1 (1 / N ^ 13 ≤ 1 / (2 * N ^ 12) = \
    (2 / N ^ 6) ^ 2 / 8) so division-free rational approxToWellSupported (CDT Lemma 2.2), \
    rescaling, Lemma 6.4, and 1 / (8 * K ^ 3) dyadic floor rounding (roundGridList) produce a \
    rational 1 / K ^ 3-approximate solution of O(K log K) bit-length fitting inside \
    gcircuitWitnessPoly. (2) Bit-model search reduction and totalization: both Poly3GCircuit and \
    PolyBimatrixNash 13 1 are total FNP search problems over explicit binary encodings \
    (encGCircuit encodes numNodes in unary via encUnary and gates with binary indices encNat and \
    rational parameters encRat; encBimatrix encodes rational matrices via encRat; witnesses use \
    canonical encList encRat and encWitness with explicit polynomial length bounds). Malformed \
    circuits (¬ S.WellFormed, including numNodes < 4 or sub gates with in2 = out) map via \
    gcircuitToNormBimatrixCode to the positively normalized 1 × 1 zero game ⟨[[0]], [[0]]⟩ \
    (gcircuitToNormBimatrixCode_isPosNormalized holds unconditionally) and accept only [], \
    avoiding promise subtypes. Registers only the forward reduction from Poly3GCircuit and its \
    PPAD membership/totality; PPAD-hardness of Poly3GCircuit, PolyBimatrixNash, and BimatrixNash \
    and Lemma 5.8 padding remain in follow-up milestones."

register_result "gcircuit-approx-solution-exists-pow" where
  title := "Existence of 1 / K^c-approximate rational solutions for generalized circuits (c >= 3)"
  topic := "algorithmic game theory"
  sources := [
    { paper := ChenDengTeng2009,
      theorem := "Theorem 4.7 (Existence of 1 / |V|^c-approximate solutions for generalized \
        circuits, for all integer c >= 3)",
      locator := "arXiv:0704.1678v1 (53 pp., SHA-256 \
        c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed): Section 4.2, \
        Theorem 4.7 (p. 20); Appendix B, Padding Generalized Circuits (pp. 50-51)" }
  ]
  theorems := [
    Cslib.GameTheory.BimatrixCode.exists_isApproxSolution_pow
  ]
  review := .recorded
  reviewNote := "Registered from manual/sources/ppad-nash.md (ChenDengTeng2009 arXiv:0704.1678v1, \
    53 pp., SHA-256 c9295aad936cdd685fbb1ff7f19500e2ef2a1c115bad1fab523b71a7d0ac33ed, Section 4.2 \
    p. 20 and Appendix B pp. 50-51) for subsequent separate source checking. Not yet separately \
    human-reviewed."
  scope := "For every syntactically well-formed rational generalized circuit S : GCircuitCode \
    (S.WellFormed, requiring 4 ≤ S.numNodes, rational alpha : ℚ, distinct outputs, in1 ≠ in2 on \
    binary gates, and in2 ≠ out on sub gates) and every natural-number exponent 3 ≤ c (both odd \
    and even), proves existence of a rational assignment xs : List ℚ of length S.numNodes \
    satisfying IsApproxSolution S (1 / (S.numNodes : ℚ) ^ c) (fun v => xs.getD v 0). Departures \
    and Appendix B corrections relative to arXiv:0704.1678v1 Theorem 4.7 and Appendix B: (1) CDT \
    Theorem 4.7 states real constant c > 0 over real assignments and arbitrary real α, whereas \
    exists_isApproxSolution_pow restricts to integer exponents 3 ≤ c and rational circuits (and \
    asserts rational solution existence without a witness bit-length bound for c > 3; 0 < c < 3 \
    and non-integer real exponents are not formalized here, noting that Boolean-gate SatGate \
    constraints are non-monotone in ε). (2) Fixes the Appendix B (p. 51) typo that scaled G_{×ζ} \
    parameters by K ^ (1 - b) alongside G_ζ: GCircuitCode.padNodes scales only const gates by \
    1 / m while preserving dimensionless mulConst multipliers alpha. (3) Closes Appendix B's \
    Boolean input-margin monotonicity gap and covers both odd and even 3 ≤ c (not only odd \
    c = 2b + 1) by padding S to m = K ^ c multiplier (S' = S.padNodes m with K ^ (c + 1) nodes), \
    applying gcircuitGame_isApproxSolutionWith_wide (wide 1 / (5 * K') Boolean input margin, \
    1 / (2 * K' ^ 3) output error) to a PolyBimatrixNash 13 1 equilibrium of \
    gcircuitToNormBimatrixCode S', and rescaling via IsApproxSolutionWith.of_padNodes to obtain \
    input margin 1 / (5 * K) ≥ 1 / K ^ c and output error 1 / (2 * K ^ (2 * c + 3)) ≤ 1 / K ^ c."
