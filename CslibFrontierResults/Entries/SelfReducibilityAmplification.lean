/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification

/-!
# Collected results: Allender–Koucký self-reducibility amplification
-/

register_result "allender-koucky-self-reducibility-amplification" where
  title := "Allender–Koucký: upper-bound compression and lower-bound amplification from strong \
    downward self-reducibility"
  topic := "circuit complexity"
  sources := [
    { paper := AllenderKoucky2010,
      theorem := "Theorem 16, Corollary 17",
      locator := "ECCC TR08-038 Revision 2, Section 2.1, pp. 4–5; Section 3, Definitions 4–5, \
        p. 10; Section 4, Theorem 16 & Corollary 17, p. 18" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepthWires_le,
    Cslib.Circuits.Boolean.StronglyDownwardSelfReducible.exists_constDepth_size_le,
    Cslib.Circuits.Boolean.Threshold.exists_totalFanIn_le_of_downwardSelfReducible,
    Cslib.Circuits.Boolean.Threshold.exists_size_le_of_downwardSelfReducible
  ]
  corollaries := [
    Cslib.Circuits.Boolean.notMem_TC0_of_size_lower_bound,
    Cslib.Circuits.Boolean.notMem_TC0Wires_of_totalFanIn_lower_bound,
    Cslib.Circuits.Boolean.notMem_ACC0_of_totalFanIn_lower_bound,
    Cslib.Circuits.Boolean.Threshold.exists_parity_totalFanIn_rpow_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against ECCC \
    TR08-038 Revision 2 (Oct 22 2009, SHA-256 1d204b33...) and Allender JACM 2010 preprint \
    (SHA-256 967cd30c...); not human review."
  scope := "Unconditional and nonuniform. Over any Boolean basis extending the De Morgan basis \
    (Boolean.interpretation), if a language A is strongly downward self-reducible with size \
    envelope s (eventually for every small ε > 0, pure De Morgan oracle circuits of depth O(1/ε), \
    gate and wire count O(s n), and oracle queries of arity at most ⌊n^ε⌋₊) and lies in \
    ConstDepthWires I (respectively ConstDepth I), then for every ε > 0 there exist constants d \
    and c such that eventually A.slice n has depth-d circuits of gate and wire count \
    (respectively gate count) at most c · s n · n^ε. The same compression holds for \
    bounded-depth threshold-oracle downward self-reductions (Threshold.DownwardSelfReducible) \
    against TC0Wires and TC0. Note that TC0 in CslibFrontier/Computability/Circuit/Boolean/\
    TC0.lean bounds only gate count and allows unbounded gate fan-in and wire multiplicity \
    (LT⁰), whereas TC0Wires bounds total wire count polynomially (Circuit.totalFanIn), matching \
    Allender–Koucký's wire measure for TC⁰. By contraposition, a single depth-independent \
    Ω(n^(1+ε)) lower bound holding infinitely often rules out membership in TC0 (gates) or \
    TC0Wires (wires), and a depth-independent Ω(n^(1+ε)) lower bound for each modulus q ≥ 2 (with \
    ε > 0 allowed to depend on q) rules out membership in ACC0 (wires). Instantiating at parity \
    yields unconditional depth-d threshold circuits of at most c · n^(1+ε) gates and wires for \
    all n ≥ 1. Not covered: Dlogtime uniformity and the MAJ downward self-reduction."

register_result "allender-koucky-word-problem-amplification" where
  title := "Allender–Koucký: strong downward self-reducibility of finite-group word problems and \
    TC⁰ / ACC⁰ vs. NC¹ separation bridges"
  topic := "circuit complexity"
  sources := [
    { paper := AllenderKoucky2010,
      theorem := "Proposition 7, Corollary 17(1)",
      locator := "ECCC TR08-038 Revision 2, Section 2.2, p. 7; Section 3, Proposition 7, p. 11; \
        Section 4, Corollary 17(1), p. 18" },
    { paper := Barrington1989,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_groupWordLanguage,
    Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound,
    Cslib.Circuits.Boolean.TC0_ssubset_NC_one_of_s5WordLanguage_size_lower_bound,
    Cslib.Circuits.Boolean.ACC0_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound
  ]
  corollaries := [
    Cslib.Circuits.Boolean.groupWordLanguage_mem_NC_one,
    Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_parity,
    Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_s5WordLanguage,
    Cslib.Circuits.Boolean.s5WordLanguage_mem_NC_one,
    Cslib.Circuits.Boolean.s5WordLanguage_notMem_AC0
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against ECCC \
    TR08-038 Revision 2 (SHA-256 1d204b33...); Barrington1989 paywalled/unverified; not human \
    review."
  scope := "Unconditional and nonuniform. For every group G and injective k-bit block encoding \
    enc : G ↪ BitString k (forcing G finite), the identity word language groupWordLanguage enc \
    lies in NC 1 and satisfies StronglyDownwardSelfReducible (groupWordLanguage enc) id (using \
    groupWordLanguage enc itself as oracle via iterated O(√n)-query reduction, rather than \
    Proposition 7's multi-bit product oracle). Boundary conventions of groupWordLanguage enc: \
    k-bit blocks outside Set.range enc decode to 1 : G, trailing n % k bits are ignored, and \
    inputs of length n < k (or any input when k = 0) have empty block product 1 (hence are \
    accepted). Instantiating at Equiv.Perm (Fin 5) with the 15-bit encoding encPermFive gives \
    s5WordLanguage ∈ NC 1 \\ AC0, so a depth-independent Ω(n^(1+ε)) lower bound holding \
    infinitely often on s5WordLanguage separates TC0Wires ⊂ NC 1 (wire count) and TC0 ⊂ NC 1 \
    (gate count, via TC0_subset_NC_one), and a per-modulus depth-independent Ω(n^(1+ε)) lower \
    bound for every q ≥ 2 separates ACC0 ⊂ NC 1 (wire count). Not covered: Dlogtime uniformity."
