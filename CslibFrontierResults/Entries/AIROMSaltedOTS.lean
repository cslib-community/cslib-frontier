/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedOTS

/-!
# Collected results: Salted random-oracle Lamport OTS unforgeability in AI-ROM and BF-ROM
-/

register_result "airom-salted-ots-unforgeability" where
  title := "BF-ROM and AI-ROM unforgeability of salted Lamport OTS and unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedLamport_verify_sign,
    Cslib.Crypto.AIROM.isQueryBounded_saltedLamportExp,
    Cslib.Crypto.AIROM.evalAgainstOracle_saltedLamportSlot_le,
    Cslib.Crypto.AIROM.evalAgainstOracle_saltedLamportSlot_sum_le,
    Cslib.Crypto.AIROM.sum_saltedLamportSlotExp_update_le,
    Cslib.Crypto.AIROM.bfrom_saltedLamport_slot_le,
    Cslib.Crypto.AIROM.saltedLamportExp_run_le_sum_slots,
    Cslib.Crypto.AIROM.bfrom_saltedLamport_le,
    Cslib.Crypto.AIROM.airom_saltedLamport_le,
    Cslib.Crypto.AIROM.airom_saltedLamport_le_two,
    Cslib.Crypto.AIROM.negligible_airom_saltedLamport,
    Cslib.Crypto.AIROM.unsaltedLamportTableAdversary_isQueryBounded,
    Cslib.Crypto.AIROM.succProbability_unsaltedLamportTableAdversary_eq_one,
    Cslib.Crypto.AIROM.salted_vs_unsalted_ots_separation
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive one-time existential unforgeability \
    (EUF-1-CMA) for the domain-separated salted random-oracle Lamport one-time signature scheme \
    pk (i, b) = H (a, (i, b), sk (i, b)) in the BF-ROM and AI-ROM, built on the bit-fixing \
    presampling engine in CslibFrontier.Crypto.Models.AIROM.Core. The experiment samples a \
    uniform salt a : K and independent uniform secret-key shares sk : iota x Bool -> X, computes \
    pk via oracle queries, runs stage 1 of the adversary on (a, pk) to choose a message m, reveals \
    sigma i = sk (i, m i), runs stage 2 on (st, sigma) to obtain (m', sigma'), and accepts iff \
    m' != m and all components verify. Proves honest verification correctness \
    (saltedLamport_verify_sign), the query-complexity lift (isQueryBounded_saltedLamportExp), the \
    single-slot cylinder avoidance, summed target-output bound, preimage planting, BF-ROM \
    bounds, and full-game slot decomposition (evalAgainstOracle_saltedLamportSlot_le, \
    evalAgainstOracle_saltedLamportSlot_sum_le, sum_saltedLamportSlotExp_update_le, \
    bfrom_saltedLamport_slot_le, saltedLamportExp_run_le_sum_slots), the concrete \
    (P, T1, T2)-BF-ROM bound \
    (P / |K| + 2 * |iota| * (T1 + T2 + 1)) * (1 / |X| + 1 / |R|) (bfrom_saltedLamport_le) via \
    slot union bound, single-point planting coupling, and cylinder bounds, concrete (S, T)-AI-ROM \
    presampling lifts (airom_saltedLamport_le, airom_saltedLamport_le_two), and an asymptotic \
    Negligible corollary (negligible_airom_saltedLamport) for polynomially bounded message length \
    and online queries whenever (S n + n + 1) * 2 ^ n <= |K n| * |X n| and \
    (S n + n + 1) * 2 ^ n <= |K n| * |R n| alongside 2 ^ n <= |X n| and 2 ^ n <= |R n|. Finally, \
    unsaltedLamportTableAdversary (unsaltedLamportTableAdversary_isQueryBounded: zero online RO \
    queries) breaks the unsalted K = Unit scheme with exact probability 1 whenever iota is \
    nonempty and |iota x R -> X| <= 2 ^ S \
    (succProbability_unsaltedLamportTableAdversary_eq_one), and \
    salted_vs_unsalted_ots_separation instantiates a concrete separation on iota = Unit, \
    X = R = BitString 6, S = 384, T = 0 (probability 1 unsalted vs strictly below 1 / 4 with \
    K = BitString 16)."
