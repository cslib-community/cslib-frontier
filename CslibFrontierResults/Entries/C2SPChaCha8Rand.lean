/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.PRG.KeyErasure

/-!
# Collected results: fast-key-erasure CSPRNGs and `c2sp.org/chacha8rand`
-/

register_result "fast-key-erasure-csprng-forward-security" where
  title := "Fast-key-erasure iterated CSPRNG forward security and multi-block PRG stretching"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.PRG.advantage_forwardGenerator_le_sum,
    Cslib.Crypto.Protocols.PRG.advantage_multiBlockGenerator_le_sum,
    Cslib.Crypto.Protocols.PRG.advantage_wordForwardKeyErasure_eq,
    Cslib.Crypto.Protocols.PRG.computationallyIndistinguishable_wordForwardKeyErasure,
    Cslib.Crypto.Protocols.PRG.computationallyIndistinguishable_wordMultiBlockKeyErasure,
    Cslib.Crypto.Protocols.PRG.pseudorandomGenerator_wordForwardKeyErasure
  ]
  corollaries := [
    Cslib.Crypto.Protocols.PRG.advantage_multiBlockGenerator_eq_forward,
    Cslib.Crypto.Protocols.PRG.computableInPolyTime_wordIterKeyErasure,
    Cslib.Crypto.Protocols.PRG.isPPT_wordForwardHybridDistinguisher
  ]
  review := .recorded
  reviewNote := "Recorded from CslibFrontier/Crypto/Protocols/PRG/KeyErasure.lean (#18182). \
    Library-original formalization (original := true, sources := []) motivated by Bernstein2017 \
    (https://blog.cr.yp.to/20170723-random.html; full blog post not inspected locally here); \
    kept at .recorded pending an independent non-author statement review."
  scope := "Original finite-type and uniform strict-PPT asymptotic formalization of \
    fast-key-erasure iterated PRGs (background: Bernstein2017). Layer A (finite types K, Out \
    with [Fintype] and [Nonempty]): advantage_forwardGenerator_le_sum bounds the forward-security \
    (backtracking-resistance) distinguishing advantage of forwardGenerator G t—exposing both the \
    compromised final key k_t and all t historical output blocks—by the sum of t single-step PRG \
    advantages of G against spliced hybrid distinguishers (forwardStepMap); \
    advantage_multiBlockGenerator_le_sum derives multi-block PRG security by dropping k_t. \
    Asymptotic word layer (List Bool): given any PseudorandomGenerator step mapping n-bit seeds to \
    (n + outLen n)-bit (nextKey ++ block) words and any unary polynomial-time refill schedule \
    count : ℕ → ℕ, advantage_wordForwardKeyErasure_eq proves the exact dyadic-index hybrid \
    identity with factor dyadicSize (count n) against the certified uniform strict-PPT \
    distinguisher wordForwardHybridDistinguisher (isPPT_wordForwardHybridDistinguisher), yielding \
    ComputationallyIndistinguishable forward security \
    (computationallyIndistinguishable_wordForwardKeyErasure), multi-block PRG indistinguishability \
    (computationallyIndistinguishable_wordMultiBlockKeyErasure), and a strictly stretching \
    PseudorandomGenerator of length n + count n * outLen n whenever ∀ n, 1 ≤ count n \
    (pseudorandomGenerator_wordForwardKeyErasure)."

register_result "c2sp-chacha8rand-refill-and-forward-security" where
  title := "C2SP ChaCha8Rand post-processing bijection, constant-subtraction equivalence, and \
    zero-loss iterated forward and multi-block security"
  topic := "cryptography"
  original := true
  sources := [
    { paper := C2SPChaCha8Rand,
      theorem := "Description (ChaCha8Rand refill, constant/counter subtraction, 4-way SIMD \
        interleaving, 992+32-byte split, and line 43 state-addition remark)",
      locator := "C2SP/C2SP commit 036496465e60816d209d67dbf550e5f3d7c79d81, Description \
        lines 19–43" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.PRG.chacha8RandSubConstants_add_initState,
    Cslib.Crypto.Protocols.PRG.map_chacha8RandPostProcessEquiv_uniform,
    Cslib.Crypto.Protocols.PRG.map_chacha8RandPostProcessBytesEquiv_uniform,
    Cslib.Crypto.Protocols.PRG.advantage_chacha8RandRefill_eq,
    Cslib.Crypto.Protocols.PRG.advantage_chacha8RandRefillBytes_eq,
    Cslib.Crypto.Protocols.PRG.advantage_chacha8RandForward_le_sum,
    Cslib.Crypto.Protocols.PRG.advantage_chacha8RandMultiBlock_le_sum
  ]
  corollaries := [
    Cslib.Crypto.Protocols.PRG.isExpanding_chacha8RandRefill
  ]
  review := .recorded
  reviewNote := "Recorded from CslibFrontier/Crypto/Protocols/PRG/KeyErasure.lean (#18182), \
    which cites C2SPChaCha8Rand at pinned C2SP/C2SP commit \
    036496465e60816d209d67dbf550e5f3d7c79d81 (Description lines 19–43; official Sample output \
    test vectors lines 59–93 kernel-checked in private witnesses); kept at .recorded pending an \
    independent non-author primary-source check."
  scope := "Original formalization of the c2sp.org/chacha8rand refill post-processing pipeline and \
    its zero-loss security reduction to single-iteration 16-block (1024-byte) ChaCha8 keystream \
    pseudorandomness. chacha8RandPostProcessEquiv and chacha8RandPostProcessBytesEquiv certify \
    that subtracting the four ChaCha constants and per-block counter (lines 25–30), applying the \
    4-way SIMD block-interleaving permutation (lines 32–38), and splitting into 992 bytes of RNG \
    output and 32 bytes of next_input (lines 39–40) is an exact bijection at both 32-bit word and \
    byte granularity, preserving uniformity (map_chacha8RandPostProcessEquiv_uniform, \
    map_chacha8RandPostProcessBytesEquiv_uniform). chacha8RandSubConstants_add_initState verifies \
    the specification remark (line 43) that subtracting constants and counters from a zero-nonce \
    ChaCha8 block equals adding only the key words. advantage_chacha8RandRefill_eq and \
    advantage_chacha8RandRefillBytes_eq prove zero-loss single-iteration advantage transfer; \
    advantage_chacha8RandForward_le_sum and advantage_chacha8RandMultiBlock_le_sum reduce \
    t-iteration forward security and multi-block PRG security for arbitrary finite-type PMF-kernel \
    distinguishers to t single-key raw-stream games. The public refill, forward-security, and \
    multi-block theorems are parameterized over an arbitrary finite rawStream generator \
    (PRG.Generator ChaCha8RandKey ChaCha8RandRawStream / FixedBytes 32 → FixedBytes 1024), while \
    the concrete 8-round ChaCha8 instantiation (testChaCha8RawBlock) lives only in the private \
    test-vector witness; this does not claim unconditional cryptanalysis of 8-round ChaCha8 \
    pseudorandomness and does not model the deferred-erasure 33-byte state-compression mode \
    (Design rationale, line 51)."
