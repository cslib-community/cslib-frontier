/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.LocalInversion
import CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.Walk
import CslibFrontier.Foundations.Combinatorics.Expander.SWideReplacement.Contraction
import CslibFrontier.Probability.SmallBias.TaShma.Starter
import CslibFrontier.Probability.SmallBias.TaShma.ExpanderWalkBias
import CslibFrontier.Probability.SmallBias.TaShma.Construction
import CslibFrontier.Probability.SmallBias.TaShma.NearGVCodes
import CslibFrontier.Computability.PolyTime.BitString.TaShmaSmallBiasExec
import CslibFrontier.Computability.PolyTime.BitString.TaShmaSmallBias

/-!
# Collected results: Ta-Shma s-wide replacement product, near-optimal small-bias sets, and codes

Registers the four primary endpoints of the Ta-Shma (2017) `s`-wide replacement small-bias and
near-Gilbert-Varshamov balanced binary linear code formalization.

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, STOC 2017 / ECCC Report
  TR17-041 (2017)][TaShma2017]
* [A. Ben-Aroya and A. Ta-Shma, *A Combinatorial Construction of Almost-Ramanujan Graphs Using the
  Zig-Zag Product*, SIAM J. Comput. 40(2), pp. 267-290 (2011)][BenAroyaTaShma2011]
* [N. Alon, J. Bruck, J. Naor, M. Naor, and R. M. Roth, *Construction of Asymptotically Good
  Low-Rate Error-Correcting Codes Through Pseudo-Random Graphs*, IEEE Trans. Inform. Theory 38(2),
  pp. 509-516 (1992)][AlonBruckNaorNaorRoth1992]
* Original `cslib-frontier` result-registry tooling (`CslibFrontierResults.Registry`, Apache-2.0)
  by Christian Reitwiessner and Samuel Schlesinger.
-/

register_result "tashma17-expander-walk-parity-sampling" where
  title := "Expander-walk parity sampling bias amplification and indexed-evaluation \
    polynomial-inverse-bias small-bias sets"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := TaShma2017,
      theorem := "Theorem 15, Theorem 8 (bias and support-size bounds with concrete indexed \
        single-bit evaluation), fixed-constant Lemma 7 starter instantiation, and concrete \
        Lemma 16 instantiation",
      locator := "ECCC TR17-041, Section 1 pp. 2-3, Section 2.1 p. 10, Section 3 pp. 14-17, and \
        Section 8.2 p. 30" }
  ]
  theorems := [
    Cslib.BitString.bias_expanderParityWalk_eq_inner,
    Cslib.BitString.abs_bias_expanderParityWalk_le,
    Cslib.BitString.isSmallBias_expanderParityWalk,
    Cslib.BitString.isSmallBias_rozenmanWigderson,
    Cslib.BitString.isSmallBias_expanderWalkSmallBias,
    Cslib.BitString.expanderWalkSmallBiasSize_le,
    Cslib.BitString.isSmallBias_expanderWalkSmallBias_precision,
    Cslib.BitString.expanderWalkSmallBiasSize_precision_le
  ]
  corollaries := [
    Cslib.RotationMap.norm_walk_diagSign_walk_le,
    Cslib.RotationMap.norm_diagSign_walk_sq_le,
    Cslib.RotationMap.norm_diagSign_walk_pow_le,
    Cslib.RotationMap.abs_expect_diagSign_walk_diagSign_le,
    Cslib.BitString.isSmallBias_zeroPadSample_of_le_minDist,
    Cslib.BitString.card_justesenStarter_le,
    Cslib.BitString.isSmallBias_justesenStarter,
    Cslib.BitString.isSmallBias_modPadGridSample,
    Cslib.BitString.expanderWalkSmallBiasBitExec_eq,
    Cslib.BitString.computableInPolyTime_expanderWalkSmallBiasBitExec
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit bdb8932f64819d6409b99a6d6d263af67e577fee \
    against ECCC TR17-041 (SHA-256 2976a36c) on \
    https://github.com/cslib-community/cslib-frontier/pull/26043."
  scope := "Formalizes ordinary expander-walk parity sampling (Theorem 15(1)-(5)), \
    Rozenman-Wigderson one-edge amplification (Section 1 pp. 2-3), and the non-algorithmic bias \
    and support-size bounds of the linear-in-k polynomial-in-(1/eps) small-bias construction \
    (Theorem 8). Replaces LPS Ramanujan graphs and Dirichlet prime-gap search (TR17-041 Lemma 12, \
    Section 8.1 Lemma 34, and Section 8.3) with powered unit-shear Gabber-Galil expanders \
    (gabberGalil m).pow r and modular grid repetition padding (modPadGridSample, eliminating \
    vertex-count prime gaps for all n >= 1). Uses zero-padded Justesen codes (zeroPadSample and \
    justesenStarter) to resolve the upper-weight balance subtlety in TR17-041 Lemma 7 (p. 30), \
    instantiating a single fixed constant (bias 127/128, size <= 2^22 * k, unary-k query) rather \
    than Lemma 7's full universal quantification over all alpha < H^(-1)(1/2) and sufficiently \
    large c, and yielding unconditional Theorem 8 support size at most \
    (2^32 * 4^expanderWalkExp) * k / eps^expanderWalkExp (with explicit exponent \
    expanderWalkExp = 260100) for k >= 1 and 0 < eps <= 1. Native MultiTapeTM ComputableInPolyTime \
    certification (computableInPolyTime_expanderWalkSmallBiasBitExec) proves concrete indexed \
    single-bit evaluation on unary bitLen = k, unary precision = kappa, and binary \
    (sampleIdx, coordIdx) in poly(k, log(1/eps), log N) time for this specific instantiation; \
    TR17-041 Definition 5 whole-support enumeration in poly(N, k) time, binary-k \
    poly(log k, log(1/eps)) full explicitness, and abstract Lemma 16 preservation for arbitrary \
    (G, Upsilon_0) remain open."

register_result "tashma17-swide-replacement-contraction" where
  title := "Spectral contraction and coordinatewise pseudorandomness for s-wide replacement walks"
  topic := "combinatorics"
  sources := [
    { paper := TaShma2017,
      theorem := "Definition 9, Definition 13, Claim 14, Theorems 17-18, Theorem 24, \
        Definition 25, Lemma 26, Theorem 27, Lemma 28, Lemma 29, and Claim 30",
      locator := "ECCC TR17-041, Section 2.2 pp. 10-11, Section 2.4 pp. 12-13, Section 2.5 \
        pp. 13-14, Section 4 pp. 17-19, Section 6 pp. 23-27, and Section 7 p. 28" }
  ]
  theorems := [
    Cslib.RotationMap.norm_expect_sub_expect_le_l1,
    Cslib.RotationMap.sWideWalkAt_fst_eq_sWideWordPerm,
    Cslib.RotationMap.abs_inner_sWideWord_sub_le,
    Cslib.RotationMap.abs_inner_sWideBlock_sub_le,
    Cslib.RotationMap.inner_sWideCycle_eq_decomp,
    Cslib.RotationMap.opNorm_sWideCycle_le_sharp,
    Cslib.RotationMap.opNorm_sWideCycle_le,
    Cslib.RotationMap.HasCoordwiseSteps.isSubintervalPseudoRandom_zero
  ]
  corollaries := [
    Cslib.RotationMap.HasLocalInversion.pow,
    Cslib.RotationMap.hasLocalInversion_gabberGalil_pow,
    Cslib.RotationMap.sWideStep_involutive,
    Cslib.RotationMap.expect_prod_sign_sWidePath_eq_inner,
    Cslib.RotationMap.abs_expect_prod_sign_sWidePath_le_opNorm_pow,
    Cslib.BitString.isSmallBias_sWideParityWalk_sharp,
    Cslib.BitString.isSmallBias_sWideParityWalk
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit bdb8932f64819d6409b99a6d6d263af67e577fee \
    against ECCC TR17-041 (SHA-256 2976a36c) on \
    https://github.com/cslib-community/cslib-frontier/pull/26043."
  scope := "Pure finite-rotation-map operator analysis of s-wide replacement walks (building on \
    local inversion and operator averaging from Ben-Aroya and Ta-Shma, SIAM J. Comput. 40(2), \
    2011, Definition 4 and Claim 6, p. 276). Records two clarifications relative to TR17-041: \
    (1) IsSubintervalPseudoRandom quantifies over every subinterval 0 <= i < j <= s, whereas \
    TR17-041 Definition 25 (p. 24) writes only prefix intervals starting at 0 while Theorem 27 \
    (p. 25) and Lemma 28 (pp. 26-27) invoke arbitrary subintervals [i, j - 1]; (2) using \
    2 * ((j - i) / 2) >= j - i - 1 yields the sharper s - 2 contraction bound \
    opNorm_sWideCycle_le_sharp (for 2 <= s, with coefficient s * (s - 1) / 2), from which \
    Ta-Shma's literal s - 3 bound opNorm_sWideCycle_le (Theorem 24 / Theorem 18(5), for 3 <= s) \
    follows as a corollary. HasCoordwiseSteps.isSubintervalPseudoRandom_zero generalizes TR17-041 \
    Lemma 29 and Claim 30 (Abelian Cayley graphs over Z_2^(m*s)) to any inner rotation map whose \
    step transitions act coordinatewise on Fin s -> D1, without requiring HasLocalInversion on H."

register_result "tashma17-near-optimal-small-bias" where
  title := "Near-optimal epsilon-biased sets via the s-wide replacement product with \
    polynomial-time indexed sample evaluation"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := TaShma2017,
      theorem := "Theorems 1-2 (bias and support-size bounds with concrete indexed sample-bit \
        and k-bit word evaluation), Theorems 19-21, Lemma 22, and concrete indexed instantiation \
        of Claim 23 (Definition 5 whole-support enumeration and binary-k full explicitness open)",
      locator := "ECCC TR17-041, Section 1.6 p. 8, Section 2.1 p. 9, and Section 5 pp. 19-22" }
  ]
  theorems := [
    Cslib.BitString.TaShmaParams.isSmallBias_ofPrecision,
    Cslib.BitString.TaShmaParams.isSmallBias_ofPrecision_eps,
    Cslib.BitString.TaShmaParams.supportSize_ofPrecision_le,
    Cslib.BitString.isSmallBias_taShmaFixedAlpha,
    Cslib.BitString.taShmaFixedAlphaSize_le,
    Cslib.BitString.taShmaOptimalWidth_exponent_le,
    Cslib.BitString.isSmallBias_taShmaNearOptimal,
    Cslib.BitString.isSmallBias_taShmaNearOptimal_precision,
    Cslib.BitString.taShmaNearOptimalSize_le_of_le,
    Cslib.BitString.taShmaNearOptimalSize_precision_le
  ]
  corollaries := [
    Cslib.BitString.isSmallBias_trinomialPowering,
    Cslib.BitString.spectralExpansion_trinomialInnerCayley_le,
    Cslib.BitString.taShmaOfPrecisionBitExec_eq_fixedAlpha,
    Cslib.BitString.computableInPolyTime_taShmaOfPrecisionBitExec,
    Cslib.BitString.taShmaSampleBitExec_eq,
    Cslib.BitString.taShmaSampleWordExec_eq,
    Cslib.BitString.taShmaInvEpsBitExec_ceil_eq,
    Cslib.BitString.computableInPolyTime_taShmaSampleBitExec,
    Cslib.BitString.computableInPolyTime_taShmaSampleWordExec,
    Cslib.BitString.computableInPolyTime_taShmaInvEpsBitExec
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit bdb8932f64819d6409b99a6d6d263af67e577fee \
    against ECCC TR17-041 (SHA-256 2976a36c) on \
    https://github.com/cslib-community/cslib-frontier/pull/26043."
  scope := "Instantiates Ta-Shma's s-wide replacement small-bias construction using powered \
    Gabber-Galil outer expanders (replacing LPS Ramanujan graphs and Dirichlet prime gaps), \
    TrinomialField AGHP inner Cayley expanders (trinomialInnerCayley, avoiding irreducible-\
    polynomial search and achieving zeta = 0 via HasCoordwiseSteps), zero-padded Justesen \
    starters, and modular grid alignment. Proves the non-algorithmic bias and support-size \
    bounds of TR17-041 Theorem 1 (taShmaFixedAlpha: eps-biased with support size <= \
    taShmaFixedAlphaConst alpha * k / eps^(2 + alpha) for k >= 1, 0 < eps <= 1, alpha > 0) and \
    Theorem 2 / Theorems 19-21 / Lemma 22 (taShmaNearOptimal: eps-biased with support size <= \
    2^taShmaNearOptimalConstExp * k * 2^(2 * log2(1/eps) + taShmaNearOptimalOverheadConst * \
    (log2(1/eps))^(2/3) * (log2(max 2 (log2(1/eps))))^(1/3)) for k >= 1, 0 < eps <= 1, using \
    expanderWalkSmallBias when L < 1024). Native MultiTapeTM ComputableInPolyTime certificates \
    in TaShmaSmallBias.lean certify concrete deterministic poly(k, log(1/eps), log N) indexed \
    single-bit evaluation (computableInPolyTime_taShmaInvEpsBitExec on unary bitLen = k and \
    binary invEps, sampleIdx, coordIdx) and poly(k, precision, log N) indexed k-bit sample-word \
    evaluation (computableInPolyTime_taShmaSampleWordExec), matching taShmaNearOptimal and \
    taShmaFixedAlpha bit-for-bit. Three gaps relative to TR17-041 Definition 5 and Claim 23 \
    remain open: (a) Definition 5 explicit requires outputting the entire support of S_k in \
    poly(N, k) time (still open; only indexed single-bit and k-bit word evaluation is certified, \
    with no full-support enumerator); (b) Definition 5 fully explicit requires binary k in \
    poly(log k, log(1/eps)) time, whereas encTaShmaInvEpsQuery uses unary bitLen = k, giving \
    poly(k, log(1/eps), log N); and (c) Claim 23 is an abstract explicitness-preservation \
    statement over arbitrary (A, G, Upsilon_0), whereas the library certifies concrete indexed \
    evaluation for this specific powered Gabber-Galil + TrinomialField + Justesen instantiation."

register_result "tashma17-near-gv-balanced-binary-codes" where
  title := "Near-Gilbert-Varshamov epsilon-balanced binary linear codes with polynomial-time \
    indexed generator-entry evaluation"
  topic := "coding theory"
  sources := [
    { paper := TaShma2017,
      theorem := "Section 1, Section 2.1, and Theorems 1-2 (balanced binary linear code \
        equivalence, dimension, minimum-distance, and rate bounds with indexed generator-entry \
        evaluation; Definition 5 full generator-matrix enumeration and binary-k full explicitness \
        open)",
      locator := "ECCC TR17-041, Section 1 pp. 1-2 and 8-9, and Section 2.1 pp. 9-10" }
  ]
  theorems := [
    Cslib.Code.IsEpsBalancedCode.le_minDist,
    Cslib.Code.IsEpsBalancedCode.relMinDist_ge,
    Cslib.Code.gvRate_near_half,
    Cslib.Code.exists_gvLinearCode_near_half,
    Cslib.BitString.finrank_sampleLinearCode_eq,
    Cslib.BitString.isSmallBias_iff_isEpsBalancedCode,
    Cslib.BitString.exists_sampleSpace_of_isEpsBalancedCode,
    Cslib.BitString.isEpsBalancedCode_taShmaFixedAlphaCode,
    Cslib.BitString.finrank_taShmaFixedAlphaCode,
    Cslib.BitString.le_minDist_taShmaFixedAlphaCode,
    Cslib.BitString.rate_taShmaFixedAlphaCode_ge,
    Cslib.BitString.isEpsBalancedCode_taShmaBalancedCode_precision,
    Cslib.BitString.finrank_taShmaBalancedCode_precision,
    Cslib.BitString.le_minDist_taShmaBalancedCode_precision,
    Cslib.BitString.rate_taShmaBalancedCode_precision_ge
  ]
  corollaries := [
    Cslib.BitString.taShmaOfPrecisionBitExec_eq_fixedAlphaGeneratorEntry,
    Cslib.BitString.taShmaSampleBitExec_eq_generatorEntry,
    Cslib.BitString.taShmaInvEpsBitExec_eq_generatorEntry
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit bdb8932f64819d6409b99a6d6d263af67e577fee \
    against ECCC TR17-041 (SHA-256 2976a36c) on \
    https://github.com/cslib-community/cslib-frontier/pull/26043."
  scope := "Formalizes the exact bidirectional equivalence between eps-biased sample spaces on \
    BitString k and full-rank eps-balanced binary linear codes (Submodule (ZMod 2) (Fin N -> \
    ZMod 2), finrank = k for eps < 1) with relative minimum Hamming distance >= (1 - eps) / 2 \
    bridged to Cslib.Code.minDist and Cslib.Code.rate. Instantiates taShmaFixedAlphaCode (rate >= \
    (taShmaFixedAlphaConst alpha)^(-1) * eps^(2 + alpha) for alpha > 0) and taShmaBalancedCode \
    (rate >= 2^(-taShmaNearOptimalConstExp) * eps^2 * 2^(-taShmaNearOptimalOverheadConst * \
    (log2(1/eps))^(2/3) * (log2(max 2 (log2(1/eps))))^(1/3))) for k >= 1 and 0 < eps < 1, \
    alongside the Gilbert-Varshamov near-1/2 rate comparison gvRate_near_half \
    (eps^2 / (2 * log 2) <= 1 - H_2((1 - eps) / 2) / log 2 <= eps^2 / log 2 for 0 <= eps <= 1) \
    and exists_gvLinearCode_near_half (improving over the classical Omega(eps^3) rate of \
    AlonBruckNaorNaorRoth1992). Exact indexed generator-matrix entries are certified computable in \
    poly(k, log(1/eps), log N) time (unary bitLen = k, binary invEps, sampleIdx, coordIdx) via \
    taShmaInvEpsBitExec_eq_generatorEntry and computableInPolyTime_taShmaInvEpsBitExec. Both \
    TR17-041 Definition 5 / Section 2.1 code-explicitness gaps remain open: no full \
    generator-matrix enumerator outputting the entire generating matrix in poly(N) time is \
    defined, and unary-k poly(k, log(1/eps), log N) entry evaluation does not prove binary-k \
    poly(log k, log(1/eps)) full explicitness. As in TR17-041 Section 1.7 p. 9, no decoding \
    algorithm is formalized."
