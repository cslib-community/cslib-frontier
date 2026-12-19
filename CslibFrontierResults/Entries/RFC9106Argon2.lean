/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Argon2.BLAKE2b
import CslibFrontier.Crypto.Protocols.Argon2.Spec
import CslibFrontier.Crypto.Protocols.Argon2.PebblingCMC

/-!
# Collected results: RFC 9106 Argon2 Specification and Parallel Pebbling CMC Lower Bounds
-/

register_result "rfc9106-argon2-spec-and-addressing" where
  title := "RFC 9106 Argon2 specification, data-independent Argon2i addressing, and Argon2id \
    hybrid split"
  topic := "cryptography"
  sources := [
    { paper := BiryukovDinuKhovratovich2021,
      theorem := "Sections 3.1–3.6 and 5.1–5.3 (Argon2d, Argon2i, Argon2id specification)",
      locator := "RFC 9106 (September 2021), Sections 3.1–3.6 (Figures 1–19) and \
        Sections 5.1–5.3" },
    { paper := SaarinenAumasson2015,
      theorem := "Sections 2–3 and Appendix A (BLAKE2b specification)",
      locator := "RFC 7693 (November 2015), Sections 2.1–2.7 (pp. 4–6), Sections 3.1–3.3 \
        (pp. 7–9), and Appendix A (pp. 13–15)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Argon2.argon2_length,
    Cslib.Crypto.Protocols.Argon2.argon2i_access_data_independent,
    Cslib.Crypto.Protocols.Argon2.argon2i_accessTrace_eq_of_inputs,
    Cslib.Crypto.Protocols.Argon2.argon2id_hybrid_firstHalf_eq_argon2i,
    Cslib.Crypto.Protocols.Argon2.argon2id_hybrid_secondHalf_dataDependent,
    Cslib.Crypto.Protocols.Argon2.mapIndices_bounds,
    Cslib.Crypto.Protocols.Argon2.mapIndices_causal
  ]
  corollaries := [
    Cslib.Crypto.Protocols.Argon2.blake2b_length,
    Cslib.Crypto.Protocols.Argon2.hPrime_le64_eq,
    Cslib.Crypto.Protocols.Argon2.hPrime_length,
    Cslib.Crypto.Protocols.Argon2.hPrime_1024_length
  ]
  review := .recorded
  scope := "Complete executable specification of RFC 7693 BLAKE2b (1 <= outLen <= 64, optional \
    key <= 64 bytes), RFC 9106 Section 3.3 variable-length hash H', and RFC 9106 Sections \
    3.1–3.6 Argon2 version 0x13 (Argon2d, Argon2i, Argon2id). Proves exact output tag length \
    (argon2_length), input-independent memory addressing of Argon2i across all passes and slices \
    (argon2i_access_data_independent), the exact pass-0 hybrid split of Argon2id \
    (argon2id_hybrid_firstHalf_eq_argon2i and argon2id_hybrid_secondHalf_dataDependent), and \
    slicewise topological causality of RFC 9106 Section 3.4.2 reference indexing \
    (mapIndices_bounds, mapIndices_causal). Official test vectors for BLAKE2b-512(\"abc\") \
    (RFC 7693 Appendix A) and Argon2d, Argon2i, Argon2id (RFC 9106 Sections 5.1–5.3, m=32, t=3, \
    p=4, T=32, both H_0 and final 32-byte tags) are kernel-verified via `decide +kernel` in \
    CslibFrontierTests.Crypto.Argon2. Does not formalize cryptographic ROM indifferentiability \
    or machine-costed constant-time execution."

register_result "argon2-pebbling-cmc-depth-robustness" where
  title := "Parallel black pebbling cumulative memory complexity lower bound from \
    depth-robustness and Argon2 memory-dependency DAG"
  topic := "cryptography"
  sources := [
    { paper := AlwenBlocki2016,
      theorem := unverified,
      locator := unverified },
    { paper := AlwenSerbinenko2015,
      theorem := unverified,
      locator := unverified },
    { paper := BiryukovDinuKhovratovich2021,
      theorem := "Sections 3.2 and 3.4 (Argon2 memory-filling dependency graph)",
      locator := "RFC 9106 (September 2021), Section 3.2 (Figures 2–7) and \
        Section 3.4 (Figures 9–13)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.Argon2.cmc_ge_of_depthRobust_sharp,
    Cslib.Crypto.Protocols.Argon2.cmc_ge_of_depthRobust,
    Cslib.Crypto.Protocols.Argon2.argon2_steps_lower_bound,
    Cslib.Crypto.Protocols.Argon2.argon2_cmc_ge_total_blocks,
    Cslib.Crypto.Protocols.Argon2.argon2_cmc_ge_of_depthRobust,
    Cslib.Crypto.Protocols.Argon2.argon2i_cmc_ge_of_depthRobust
  ]
  review := .recorded
  scope := "In the parallel black pebbling game on any finite topologically ordered DAG G : DAG n \
    where every vertex reaches some target in targets, if G is (e, d)-depth-robust (every subset \
    S of cardinality at most e leaves a directed path of at least d vertices disjoint from S), \
    then every valid parallel pebbling P has cumulative memory complexity \
    CMC(P) = sum_k |P_k| >= (e + 1) * d >= e * d (cmc_ge_of_depthRobust_sharp, \
    cmc_ge_of_depthRobust). Instantiated on the exact multi-lane, multi-pass RFC 9106 Argon2 \
    memory-dependency DAG (argon2MemoryDAG / argon2iMemoryDAG, proved acyclic from \
    mapIndices_causal), proving unconditional sequential-depth lower bound P.steps >= t * q \
    (argon2_steps_lower_bound), unconditional multi-pass linear CMC bound \
    CMC(P) >= t * m' + 1 for t >= 2 (argon2_cmc_ge_total_blocks), and the depth-robustness CMC \
    corollary (argon2_cmc_ge_of_depthRobust, argon2i_cmc_ge_of_depthRobust), with concrete \
    non-vacuity witnesses on completeDAG n and a 2-pass Argon2i DAG. Proving asymptotic \
    super-linear depth-robustness of random-oracle Argon2i graphs (as in Blocki–Zhou 2017) is \
    outside scope."
