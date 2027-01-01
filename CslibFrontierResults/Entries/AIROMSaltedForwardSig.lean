/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig

/-!
# Collected results: Salted RO forward-secure key-evolving signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-forward-sig-defs" where
  title := "Salted random-oracle forward-secure signature definitions and exact correctness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedForwardSig.fsVerify_eq_true_iff,
    Cslib.Crypto.AIROM.SaltedForwardSig.fsVerify_fsSign,
    Cslib.Crypto.AIROM.SaltedForwardSig.fsKeys_tail,
    Cslib.Crypto.AIROM.SaltedForwardSig.run_fsChainM,
    Cslib.Crypto.AIROM.SaltedForwardSig.fsVerify_fsSigs,
    Cslib.Crypto.AIROM.SaltedForwardSig.isQueryBounded_fsChainM,
    Cslib.Crypto.AIROM.SaltedForwardSig.isQueryBounded_fsForgeExp,
    Cslib.Crypto.AIROM.SaltedForwardSig.isQueryBounded_fsKeyExp
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of a salted random-oracle \
    forward-secure key-evolving signature scheme with symmetric verification over \
    H : Salt x ((K x E) + (K x (E x M))) -> K. Epoch keys evolve as sk_{e+1} = \
    H(a, tagEvolve (e, sk_e)) and epoch signatures are H(a, tagSign (e, sk_e, m)). Proves exact \
    verification correctness (a tag verifies iff it equals the epoch signature), agreement of the \
    2 * L-query honest oracle run with the pure key and signature schedules, experiment query \
    bounds (2 * L + T + 1 for forgery and 2 * L + T for key recovery)."

register_result "airom-salted-forward-sig-unforgeability" where
  title := "BF-ROM, pure-ROM, and zero-advice past-epoch unforgeability under state compromise"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedForwardSig.bfrom_fsForge_step_le,
    Cslib.Crypto.AIROM.SaltedForwardSig.evalAgainstOracle_fsForgeExp_zero,
    Cslib.Crypto.AIROM.SaltedForwardSig.bfrom_fsForge_le,
    Cslib.Crypto.AIROM.SaltedForwardSig.rom_fsForge_le,
    Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsForge_zero_advice_le
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving past-epoch \
    unforgeability after state compromise at epoch L: an adversary seeing the salt, the honest \
    signatures on public messages for epochs 0..L-1, and the current key sk_L must forge a fresh \
    message for some past epoch. By induction on L, each step re-samples the epoch-0 slice \
    (a, sk_0) via SaltedSlice.bfrom_slice_avg_le and shifts the forger to the remaining epochs. \
    Proves the unconditional (P, T)-BF-ROM bound L * P / (|Salt| * |K|) + L * (T + L + 1) / |K| \
    for all P, L, T : Nat (vacuous at L = 0), and junk-free pure-ROM and S = 0 AI-ROM bounds \
    L * (T + L + 1) / |K| without P or slack."

register_result "airom-salted-forward-sig-forward-secrecy" where
  title := "BF-ROM, pure-ROM, and zero-advice epoch-key forward secrecy under state compromise"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedForwardSig.prob_fsKeyExp_le_fsForgeExp,
    Cslib.Crypto.AIROM.SaltedForwardSig.bfrom_fsKey_le,
    Cslib.Crypto.AIROM.SaltedForwardSig.rom_fsKey_le,
    Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsKey_zero_advice_le
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving epoch-key forward \
    secrecy: after state compromise at epoch L, recovering any past epoch key sk_i (i < L) is \
    reduced to past-epoch forgery with one extra oracle query (signing a fresh message with the \
    recovered key), against every oracle distribution. Proves the (P, T)-BF-ROM bound \
    L * P / (|Salt| * |K|) + L * (T + L + 2) / |K| and junk-free pure-ROM and S = 0 AI-ROM \
    bounds L * (T + L + 2) / |K| (for at least two messages)."

register_result "airom-salted-forward-sig-airom" where
  title := "(S, T)-AI-ROM and asymptotic forward-secure signature security"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsForge_le,
    Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsForge_le_two,
    Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsKey_le,
    Cslib.Crypto.AIROM.SaltedForwardSig.airom_fsKey_le_two,
    Cslib.Crypto.AIROM.SaltedForwardSig.negligible_airom_fsForge,
    Cslib.Crypto.AIROM.SaltedForwardSig.negligible_airom_fsKey
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting past-epoch \
    unforgeability and epoch-key forward secrecy to (S, T)-AI-ROM adversaries via the search \
    presampling theorems: general bounds for every 1 <= P and 0 < slack, regime bounds with \
    multiplicative loss 2 when (S + slack) * T_exp <= P (T_exp = 2 * L + T + 1 for forgery and \
    2 * L + T for key recovery), and asymptotic Negligible corollaries for polynomially bounded \
    (L, T), eventually 2 ^ n <= |K n|, eventually query-bounded adversaries, and \
    Negligible (S n / (|Salt n| * |K n|)), with no extra polynomial budget inflation."

register_result "airom-salted-forward-sig-separation" where
  title := "Unsalted forward-signature preprocessing break and salted-vs-unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedForwardSig.isQueryBounded_unsaltedFSTableAdversary,
    Cslib.Crypto.AIROM.SaltedForwardSig.succProbability_unsaltedFSTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedForwardSig.salted_vs_unsalted_fs_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) constructing a \
    zero-RO-query preprocessing forger against the unsalted (Salt = Unit) one-epoch scheme that \
    stores, in S >= log2 |K -> K| advice bits, a table from epoch-0 signatures on m0 to epoch-0 \
    signatures on m1 under a chosen preimage key, with forgery probability at least \
    1 - (1 - 1 / |K|) ^ |K|. Instantiates the concrete separation witness at L = 1, E = Unit, \
    M = Bool, K = BitString 4, S = 64, T = 0 (>= 1 / 2 unsalted vs < 1 / 2 with \
    Salt = BitString 32)."
