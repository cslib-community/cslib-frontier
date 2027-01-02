/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT

/-!
# Collected results: Salted random-oracle Ring Confidential Transactions in AI-ROM and BF-ROM
-/

register_result "airom-salted-ring-ct-defs" where
  title := "Salted RingCT Pedersen balance preservation, MLSAG correctness, and linkability"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRingCT.balanceDiff_eq_smul_of_balance,
    Cslib.Crypto.AIROM.SaltedRingCT.extractBalanceDlog_eq,
    Cslib.Crypto.AIROM.SaltedRingCT.extractBalanceDlog_smul_eq,
    Cslib.Crypto.AIROM.SaltedRingCT.sum_balance_preserved_of_pseudoComms,
    Cslib.Crypto.AIROM.SaltedRingCT.mlsagVerify_of_cyclic,
    Cslib.Crypto.AIROM.SaltedRingCT.mlsagVerify_sign,
    Cslib.Crypto.AIROM.SaltedRingCT.mlsagVerify_sign_of_balance,
    Cslib.Crypto.AIROM.SaltedRingCT.mlsagLink_sign_iff,
    Cslib.Crypto.AIROM.SaltedRingCT.mlsagExtract_row0,
    Cslib.Crypto.AIROM.SaltedRingCT.mlsagExtract_row1,
    Cslib.Crypto.AIROM.SaltedRingCT.mlsagExtract_balance_dlog,
    Cslib.Crypto.AIROM.SaltedRingCT.mlsag_keyImage_eq_of_extracted,
    Cslib.Crypto.AIROM.SaltedRingCT.mlsag_no_n_plus_one_distinct_keyImages
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedRingCT.run_mlsagVerifyProg,
    Cslib.Crypto.AIROM.SaltedRingCT.isQueryBounded_mlsagVerifyProg
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle Ring Confidential Transactions \
    over a prime-order additive ZMod q-module G with generators (g, h) and bijection \
    e : G = ZMod q. Covers Pedersen commitments (v * g + r * h), single- and multi-input \
    pseudo-commitment balance preservation and DLOG extraction from unbalanced openings, salted \
    two-row MLSAG cyclic chain signing and verification with key image I = x * H_p(a, P) reusing \
    LinkableRingSig.val_sub_add_one, exact spend/balance correctness, deterministic linkability on \
    shared (salt, pk) when H_p(a, pk) != 0, Chaum-Pedersen and balance special-soundness \
    extraction, pigeonhole prevention of n + 1 distinct key images on a ring of size n, and the \
    2 * n-query oracle verification program."

register_result "airom-salted-ring-ct-hiding" where
  title := "Exact Pedersen amount hiding and zero-base sharpness for salted RingCT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRingCT.advantage_pedersenHidingGame_eq_zero,
    Cslib.Crypto.AIROM.SaltedRingCT.advantage_ringCTAmountHidingGame_eq_zero,
    Cslib.Crypto.AIROM.SaltedRingCT.advantage_pedersenHidingGame_zero_eq_one,
    Cslib.Crypto.AIROM.SaltedRingCT.advantage_ringCTAmountHidingGame_zero_eq_one
  ]
  review := .recorded
  scope := "Exact information-theoretic hiding (Game.advantage = 0) for single Pedersen amount \
    commitments (pedersenHidingGame) and k-output RingCT commitment vectors \
    (ringCTAmountHidingGame) whenever |G| = q and h != 0, against arbitrary computationally \
    unbounded distinguishers. Matching sharpness witnesses achieve exact advantage 1 when h = 0 \
    and g != 0."

register_result "airom-salted-ring-ct-bfrom-unforgeability" where
  title := "BF-ROM balance and ring-spend unforgeability reductions for salted RingCT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRingCT.bfrom_ringCTBalance_le,
    Cslib.Crypto.AIROM.SaltedRingCT.bfrom_ringCTSpend_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedRingCT.isQueryBounded_ringCTBalanceExp,
    Cslib.Crypto.AIROM.SaltedRingCT.isQueryBounded_ringCTSpendExp
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reductions for salted RingCT valid at all boundaries P = 0, \
    T = 0, n = 1, and |Salt| = 1. Balance-inflation unforgeability (ringCTBalanceExp) and \
    key-only ring-spend unforgeability (ringCTSpendExp, with zero-loss key rerandomization \
    pks i = r i * Y) combine salt-slice decoupling, an inductive unqueried-step bound \
    n * (T + n) / q, memoized H_c-stream forking via OracleComp.toReal_le_add_sqrt_fork_of_le, \
    Cauchy-Schwarz over (i0, k0) : Fin n x Fin T, and Jensen's inequality to reduce to the \
    trapdoor-free DLOG target games ringCTBalanceDlogGame and ringCTSpendDlogGame."

register_result "airom-salted-ring-ct-bfrom-anonymity" where
  title := "BF-ROM signer anonymity reduction for salted RingCT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRingCT.bfrom_ringCTAnon_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedRingCT.isQueryBounded_ringCTAnonExp
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reduction for salted RingCT signer anonymity (ringCTAnonExp), \
    valid at all boundaries P = 0, T = 0, n = 1, and |Salt| = 1. Combines salt-slice decoupling, \
    exact zero-knowledge cyclic programming (collision loss (n * T + n.choose 2) / |G| per side), \
    and uniform-slot DDH embedding to reduce to ringCTDDHGame."

register_result "airom-salted-ring-ct-airom-bounds" where
  title := "AI-ROM presampling reduction steps and sharp Negligible lifts for salted RingCT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRingCT.airom_ringCTBalance_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedRingCT.airom_ringCTBalance_le_two_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedRingCT.rom_ringCTBalance_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedRingCT.airom_ringCTSpend_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedRingCT.airom_ringCTSpend_le_two_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedRingCT.rom_ringCTSpend_le_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedRingCT.airom_ringCTAnon_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedRingCT.rom_ringCTAnon_le_of_ddh_le,
    Cslib.Crypto.AIROM.SaltedRingCT.negligible_airom_ringCTBalance_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedRingCT.negligible_airom_ringCTSpend_of_dlog_le,
    Cslib.Crypto.AIROM.SaltedRingCT.negligible_airom_ringCTAnon_of_ddh_le
  ]
  review := .recorded
  scope := "Conditional intermediate reduction steps (not standalone computational DLOG/DDH \
    security theorems, per #25914) lifting the BF-ROM bounds via airom_to_bfrom_search_of_le \
    and airom_to_bfrom_distinguish_of_le, together with junk-free S = 0 pure-ROM specializations \
    (no P, P / |Salt|, or slack terms) and sharp Filter.Eventually Negligible lifts via \
    AIROM.negligible_of_airom_poly without any redundant 2 ^ n <= |Salt n| hypothesis. Each \
    theorem assumes a bound directly on the proof-built target games ringCTBalanceDlogGame, \
    ringCTSpendDlogGame, or ringCTDDHGame embedding the computationally unbounded AIROMAdversary \
    without an adversary efficiency class or reduction efficiency certificate; standalone \
    computational DLOG/DDH security of salted RingCT remains open."

register_result "airom-salted-ring-ct-separation" where
  title := "Unsalted preprocessing balance break and salted separation for RingCT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRingCT.succProbability_unsaltedBalanceForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedRingCT.salted_vs_unsalted_ringCT_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedRingCT.isQueryBounded_unsaltedBalanceForgeAdversary
  ]
  review := .recorded
  scope := "A zero-RO-query preprocessing adversary (unsaltedBalanceForgeAdversary) breaks \
    unsalted (Salt = Unit) RingCT balance-inflation unforgeability with exact probability 1 \
    whenever |G|^2 <= 2 ^ S (storing H_p((), g) and H_c((), tx0, hp, 0, 0, 0) in S advice bits, \
    even enforcing nonzero ring public keys pk = g != 0). Yields the concrete ZMod 17 separation \
    witness salted_vs_unsalted_ringCT_separation (= 1 unsalted vs < 1 / 4 salted with \
    Salt = BitString 16, M = Unit, n = 1, k = 1, S = 10, T = 0), plus closed \
    winning/distinguishing witnesses for every public security game."
