/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.AMLifting
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.GranularMA
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.HistogramPoP
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.IsolatedElements
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.IsolatedLowerBound
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.LabelInvariant
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.MALifting
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.ZK
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.ZKProtocols

/-!
# Collected results: interactive proofs, proofs of proximity, and zero-knowledge for distributions

Registers the Chiesa-Gur (ITCS 2018, LIPIcs Vol. 94 Art. 53) distribution proof-of-proximity
endpoints (all with `review := .recorded` pending independent non-author 6-point primary-source
check) alongside independent (`original := true`) formalizations of label-invariant approximate
probability histograms, support-size / flat-uniformity / unseen-batch proofs of proximity, and
zero-knowledge over samplers.
-/

register_result "chiesa-gur-generic-ma-upper-bound" where
  title := "Every finite-domain distribution property has an O(sqrt(n) / eps^2)-sample MA tester"
  topic := "property testing"
  sources := [
    { paper := ChiesaGur2018,
      theorem := "Theorem 1(1) (worst-case O(sqrt(n)) special case) and Section 5.1",
      locator := "ITCS 2018, LIPIcs Vol. 94, Art. 53, pp. 53:3, 53:7" }
  ]
  theorems := [
    Cslib.DistributionTesting.Interactive.exists_maDistTester_any_property
  ]
  review := .recorded
  scope := "Every distribution property P on a finite domain of size n and every proximity \
    eps > 0 admits a (2/3, 1/3) MA distribution tester with at most 69168 * sqrt(n) / eps^2 \
    samples and 2 * n * ceil(log2(ceil(645 * n / eps))) proof bits. Formalizes the Section 5.1 \
    worst-case O(sqrt(n) / eps^2) special case (recovering Theorem 1(1)'s worst-case O(sqrt(n)) \
    bound at constant eps) rather than the instance-optimal l_{2/3} quasi-norm refinement in \
    Theorem 1(1); ITCS 2018 gives informal statements and Section 5 sketches (full ECCC \
    TR17-155 version was not consulted locally)."

register_result "chiesa-gur-ma-lifting" where
  title := "MA distribution testers lift to proof-free testers with O((p + 1) * s) samples"
  topic := "property testing"
  sources := [
    { paper := ChiesaGur2018,
      theorem := "Theorem 2(1) (informal) and Section 5.2",
      locator := "ITCS 2018, LIPIcs Vol. 94, Art. 53, pp. 53:4, 53:9" }
  ]
  theorems := [
    Cslib.DistributionTesting.Interactive.ma_lifting_to_tester,
    Cslib.DistributionTesting.Interactive.ma_lifting_distIP_to_tester
  ]
  corollaries := [
    Cslib.DistributionTesting.Interactive.ma_lower_bound_isolatedProperty,
    Cslib.DistributionTesting.Interactive.sqrt_div_log_le_of_isMADistTester_isolatedProperty
  ]
  review := .recorded
  scope := "Any (2/3, 1/3) MA distribution tester (or 1-message DistVerifier) on a finite domain \
    with proof complexity at most p bits (HasCommBound [.prover Proof] p) and s samples induces \
    a proof-free IsTester using 18 * (p + 2) * s samples for every eps. Thus (p + 2) * s = \
    Omega(s_P), which gives p * s = Omega(s_P) for p >= 1. A singleton proof type allows p = 0. \
    ITCS 2018 states Theorem 2(1) informally for constant eps and sketches the union-bound \
    lifting in Section 5.2 (full ECCC TR17-155 version was not consulted locally)."

register_result "chiesa-gur-ma-uniformity-lower-bound" where
  title := "Every MA uniformity tester requires Omega(sqrt(n) / eps^2) samples regardless of proof"
  topic := "property testing"
  sources := [
    { paper := ChiesaGur2018,
      theorem := "Theorem 2(2) (informal)",
      locator := "ITCS 2018, LIPIcs Vol. 94, Art. 53, p. 53:4" }
  ]
  theorems := [
    Cslib.DistributionTesting.Interactive.uniform_ma_lower_bound
  ]
  corollaries := [
    Cslib.DistributionTesting.Interactive.singleton_ma_to_tester
  ]
  review := .recorded
  scope := "On every finite domain of size n >= 2 and every proximity eps <= 1/2, any (2/3, 1/3) \
    MA tester for uniformity satisfies n <= 810 * s^2 * eps^4 with no restriction on the proof \
    type or bit-length, via zero-blowup singleton prover elimination and Paninski's lower bound \
    (UniformityOddLowerBound). ITCS 2018 states Theorem 2(2) informally for constant eps (full \
    ECCC TR17-155 version was not consulted locally)."

register_result "chiesa-gur-isolated-elements-ip" where
  title := "One-round private-coin distribution IP for isolated elements with O(1 / eps) samples"
  topic := "interactive proofs"
  sources := [
    { paper := ChiesaGur2018,
      theorem := "Theorem 4(1) (informal) and Section 5.1",
      locator := "ITCS 2018, LIPIcs Vol. 94, Art. 53, pp. 53:5, 53:8" }
  ]
  theorems := [
    Cslib.DistributionTesting.Interactive.isolatedIP_isDistIP_one_third,
    Cslib.DistributionTesting.Interactive.hasCommBound_isolatedRoundSpec
  ]
  corollaries := [
    Cslib.DistributionTesting.Interactive.isolatedIP_isDistIP_and_isPerfectHVZK
  ]
  review := .recorded
  scope := "For every n and eps > 0, isolatedIP n ceil(3 / eps) is a 1-round (2-message) \
    private-coin sample-access distribution IP for isolatedProperty n with ceil(3 / eps) samples, \
    at most ceil(3 / eps) * (ceil(log2(n + 1)) + 1) bits of communication, perfect completeness \
    1, and adaptive soundness <= 1/3 against all randomized prover strategies (and Perfect HVZK \
    with qSim = ceil(3 / eps)). ITCS 2018 states Theorem 4(1) informally for constant eps and \
    sketches the shift protocol in Section 5.1 (full ECCC TR17-155 not consulted locally)."

register_result "chiesa-gur-isolated-elements-bpp-lower-bound" where
  title := "Proof-free testing of isolated elements requires Omega(sqrt(n) / log n) samples"
  topic := "property testing"
  sources := [
    { paper := ChiesaGur2018,
      theorem := "Theorem 4(2) (informal) and Section 5.2",
      locator := "ITCS 2018, LIPIcs Vol. 94, Art. 53, pp. 53:5, 53:8-53:9" }
  ]
  theorems := [
    Cslib.DistributionTesting.Interactive.bpp_lower_bound_isolatedProperty,
    Cslib.DistributionTesting.Interactive.sqrt_div_log_le_of_isTester_isolatedProperty
  ]
  review := .recorded
  scope := "For every domain size n >= 2 and proximity eps <= 1/20, every s-sample proof-free \
    IsTester for isolatedProperty n satisfies n <= 257 * (s * ceil(log2 n) + 1)^2 and \
    (sqrt(n) / 17 - 1) / ceil(log2 n) <= s, via a Gilbert-Varshamov code reduction from \
    Babai-Kimmel private-coin SMP equality (PrivateCoinSMP.sqrt_lower_bound_equality). ITCS 2018 \
    states Theorem 4(2) informally and sketches the SMP reduction in Section 5.2 (full ECCC \
    TR17-155 not consulted locally)."

register_result "chiesa-gur-am-lifting" where
  title := "Public-coin AM distribution testers lift to proof-free testers with O((c + 1) * s) \
    samples and separate exponentially from private-coin IPs"
  topic := "interactive proofs"
  sources := [
    { paper := ChiesaGur2018,
      theorem := "Theorem 5 (informal) and Section 5.2",
      locator := "ITCS 2018, LIPIcs Vol. 94, Art. 53, pp. 53:5, 53:9-53:10" }
  ]
  theorems := [
    Cslib.DistributionTesting.Interactive.am_lifting_to_tester
  ]
  corollaries := [
    Cslib.DistributionTesting.Interactive.am_lower_bound_isolatedProperty,
    Cslib.DistributionTesting.Interactive.sqrt_div_log_le_of_isAMDistIP_isolatedProperty,
    Cslib.DistributionTesting.Interactive.exponential_separation_ip_vs_am
  ]
  review := .recorded
  scope := "Every r-round public-coin AM distribution tester (DistAMVerifier on arbitrary finite \
    RoundSpec) with communication bound c bits and s samples induces a proof-free IsTester using \
    18 * (c + 3) * s samples via 1-Lipschitz treeValue recursion and a Hoeffding union bound. \
    Combined with Theorem 4 (isolatedIP and sqrt_div_log_le_of_isTester_isolatedProperty), this \
    yields exponential_separation_ip_vs_am: 1-round private-coin Perfect HVZK IP uses O(1 / eps) \
    samples and O((1 / eps) log n) bits, whereas every r-round AM tester needs \
    (c + 3) * s = Omega(sqrt(n) / log n). ITCS 2018 states Theorem 5 informally and sketches the \
    tree lifting in Section 5.2 (full ECCC TR17-155 not consulted locally)."

register_result "approx-histogram-permutation-coupling" where
  title := "Approximate probability histograms determine distributions up to relabeling within \
    total variation error tau"
  topic := "property testing"
  original := true
  sources := [
    { paper := HermanRothblum2024,
      theorem := "Definitions 3.5-3.6 (background definitions)",
      locator := "arXiv:2409.06594, Section 3.1, printed p. 11 (PDF p. 13)" }
  ]
  theorems := [
    Cslib.DistributionTesting.Interactive.dist_flattenByPartition_approxBucket_le,
    Cslib.DistributionTesting.Interactive.exists_perm_dist_le_of_same_approxHistogram
  ]
  review := .recorded
  scope := "Independent self-contained formalization over finite domains: flattening any PMF \
    along its tau-approximate geometric probability buckets moves it by at most tau in total \
    variation distance, and any two distributions with identical ApproxHistogram agree up to a \
    domain permutation within distance tau. Uses the label-invariance and approximate-histogram \
    definitions of HermanRothblum2024 (Definitions 3.5-3.6) with HermanRothblum2022 (STOC 2022 / \
    TR22-052, not read locally) noted as background only."

register_result "distribution-pop-support-flat-unseen-batch" where
  title := "Support-size, flat-uniformity, and 2-message unseen-batch distribution proofs of \
    proximity"
  topic := "property testing"
  original := true
  sources := []
  theorems := [
    Cslib.DistributionTesting.Interactive.exists_supportSizeMAVerifier,
    Cslib.DistributionTesting.Interactive.exists_flatUniformMAVerifier,
    Cslib.DistributionTesting.Interactive.unseenBatch_hoeffding_bound,
    Cslib.DistributionTesting.Interactive.exists_heavyCoreVerifier_two_thirds
  ]
  review := .recorded
  scope := "Independent formalizations of reusable finite-domain distribution proofs of proximity: \
    support-size MA verification in O(1 / eps) samples and O(S log n) proof bits, unknown-support \
    flat-uniformity MA verification in O(sqrt(S) / eps^2) samples and O(S log n) proof bits, a \
    2-message unseen-batch Hoeffding verification engine against arbitrary adaptive provers, and \
    an unconditionally sound tolerant heavy-core residual-mass IP. Inspired by HermanRothblum2022 \
    (not read locally), HermanRothblum2024, and ChiesaGur2018; claims no external theorem endpoint."

register_result "distribution-zk-hvzk-vs-malicious-separation" where
  title := "Zero-knowledge over samplers: sample-based provers and unconditional HVZK-vs-malicious \
    and statistical-vs-perfect separations"
  topic := "interactive proofs"
  original := true
  sources := []
  theorems := [
    Cslib.DistributionTesting.Interactive.isolatedIP_hvzk_not_maliciousZK,
    Cslib.DistributionTesting.Interactive.heavyAtomIP_two_thirds_and_maliciousZK,
    Cslib.DistributionTesting.Interactive.rareLeakVerifier_isStatisticalHVZK,
    Cslib.DistributionTesting.Interactive.rareLeakVerifier_not_perfectHVZK
  ]
  corollaries := [
    Cslib.DistributionTesting.Interactive.SampleBasedProver.isPerfectMaliciousZK
  ]
  review := .recorded
  scope := "Independent information-theoretic (sample-complexity, worst-case fixed sample budget, \
    no runtime bound) zero-knowledge-over-samplers theorems adapting \
    BermanRothblumVaikuntanathan2018 Definitions 10-11 to i.i.d. sample access: isolatedIP \
    (3 <= n, 0 < k) is Perfect HVZK with qSim = k yet not malicious-verifier statistical ZK for \
    any budget qSim and delta < 1/2; heavyAtomVerifier with SampleBasedProver realizes \
    non-singleton IsPerfectMaliciousZK at budget qV + 14; and rareLeakVerifier exhibits \
    exponentially small statistical HVZK error (2^-m) while failing IsPerfectHVZK for every qSim."
