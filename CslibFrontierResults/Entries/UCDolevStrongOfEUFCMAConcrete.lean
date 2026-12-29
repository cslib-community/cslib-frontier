/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.OfEUFCMAConcrete

/-!
# Collected results: concrete budgets, bounds, and separations for `dsWordProtocolOfEUFCMA`
-/

register_result "uc-dolev-strong-of-eufcma-concrete-budgets" where
  title := "Concrete query and call budgets for dsHybrid, dsWordSimOfEUFCMA, and \
    dsWordOfEUFCMAForger"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.DolevStrong.dsHybrid_isBounded_univ,
    Cslib.Crypto.Protocols.UC.DolevStrong.not_isExtQueryBounded_one_dsHybrid,
    Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSimOfEUFCMA_isExtQueryBounded_two,
    Cslib.Crypto.Protocols.UC.DolevStrong.not_isExtQueryBounded_one_dsWordSimOfEUFCMA,
    Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSimOfEUFCMA_isBounded_univ,
    Cslib.Crypto.Protocols.UC.DolevStrong.dsWordSimOfEUFCMA_isBounded_of_detSign,
    Cslib.Crypto.Protocols.UC.DolevStrong.withinAllQueries_dsWordOfEUFCMAForger_univ,
    Cslib.Crypto.Protocols.UC.DolevStrong.withinAllQueries_dsWordOfEUFCMAForger_at_sender,
    Cslib.Crypto.Protocols.UC.DolevStrong.withinAllQueries_dsWordOfEUFCMAForger_erase_sender,
    Cslib.Crypto.Protocols.UC.DolevStrong.withinAllQueries_dsWordOfEUFCMAForger_zero,
    Cslib.Crypto.Protocols.UC.DolevStrong.not_withinAllQueries_zero_dsWordOfEUFCMAForger
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := [], no external theorem \
    claimed) in the fixed-party, single-session, static-corruption, pull-based, \
    adversary-scheduled, unbounded-local-computation UC port model over fSyncNet (signature-free \
    synchronous channel with round-0 rogue-key-capable key registration, no ideal signature \
    functionality, not ITM UC). The two-value relay cap of Dolev-Strong is omitted, so no O(n^2) \
    communication bound is claimed. Machine.IsExtQueryBounded and Game.WithinAllQueries count \
    external queries only, while Machine.IsBounded and ucWithinCalls also charge 1 per private \
    coin sample. Neither bounds local computation. Covers: 0 total calls for dsHybrid at \
    C = Finset.univ and tightness of its 2-query bound for nonempty M when C ≠ Finset.univ. \
    Covers uniform 2 external fbc queries per activation for dsWordSimOfEUFCMA (tight when \
    C ≠ Finset.univ), 0 total calls at C = Finset.univ, and max ((n - C.card) * qK) 2 total calls \
    for qK-coin key generation and 0-coin signing. Covers exact caller-independent signing-oracle \
    query bounds for the EUF-CMA forger: 0 at C = Finset.univ, 1 for syncSigForgerAt at the \
    sender target and for dsWordOfEUFCMAForger at C = Finset.univ.erase sender (all t), and 0 \
    (sender ∈ C) or 1 (sender ∉ C) at t = 0, matched by a 2-call environment forcing at least 1 \
    signing query whenever sender ∉ C. For t ≥ 1 with an honest non-sender, an \
    injection-dependent forger signing-query bound is not claimed."

register_result "uc-dolev-strong-of-eufcma-concrete-bounds" where
  title := "Unconditional zero-error endpoints and pointwise EUF-CMA bound for \
    dsWordProtocolOfEUFCMA"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_empty_or_univ,
    Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_of_le_one,
    Cslib.Crypto.Protocols.UC.DolevStrong.ucAdvantage_dsWordProtocolOfEUFCMA_le_eufCma_of_card_le
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := [], no external theorem \
    claimed) for dsWordProtocolOfEUFCMA against fbc with simulator dsWordSimOfEUFCMA in the \
    fixed-party, single-session, static-corruption, pull-based, adversary-scheduled UC port model \
    over fSyncNet (not ITM UC, no ideal signature functionality). Covers unconditional exact \
    0-error Game.IndistinguishableWithin on C = ∅ ∨ C = Finset.univ (which covers \
    DSThresholdWithin 0) and for all n ≤ 1, for every WordSignatureScheme S, threshold t, and \
    adversary A. Also covers the unconditional pointwise ucGame advantage bound with explicit \
    loss factor n - test.corrupted.card reducing to WordSignatureScheme.eufCmaGame of \
    dsWordOfEUFCMAForger with deterministic auxiliary-input sampler whenever \
    test.corrupted.card ≤ t ∨ test.corrupted = Finset.univ. These statements carry no standalone \
    computational unforgeability conclusion."

register_result "uc-dolev-strong-of-eufcma-concrete-transfer-steps" where
  title := "Conditional EUF-CMA transfer steps for dsWordProtocolOfEUFCMA (caller-supplied \
    admissibility)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_at_of_transfer,
    Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_card_le_of_transfer,
    Cslib.Crypto.Protocols.UC.DolevStrong.dsOfEUFCMA_indistinguishableWithin_of_transfer
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := [], no external theorem \
    claimed) of conditional algebraic transfer steps for dsWordProtocolOfEUFCMA against fbc with \
    dsWordSimOfEUFCMA in the fixed-party, single-session, static-corruption, pull-based UC port \
    model over fSyncNet (not ITM UC). These are NOT standalone computational security theorems: \
    each assumes a caller-supplied Game.SuccWithin bound on WordSignatureScheme.eufCmaGame and a \
    caller-supplied reduction-admissibility hypothesis placing dsWordOfEUFCMAForger inside the \
    target forger class on nonempty proper corruption sets (C = ∅ and C = Finset.univ discharge \
    with 0 error without invoking admissibility). Covers fixed C (loss n - C.card), \
    DSThresholdWithin t (loss n - 1), and dishonest majority t = n - 1 across all corruption sets \
    (loss n - 1). Because an unbounded 0-query forger breaks every WordSignatureScheme with \
    probability 1, the forger class must not be instantiated with Game.WithinAllQueries, \
    asymptotic IsOraclePPT, or unbounded-control halting time to claim computational security."

register_result "uc-dolev-strong-of-eufcma-concrete-separations" where
  title := "Constant-call advantage-1 broken-verifier (t = 1) and threshold-zero separations for \
    dsWordProtocolOfEUFCMA"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.DolevStrong.dsForgeBreakTest_ucWithinCalls_iff,
    Cslib.Crypto.Protocols.UC.DolevStrong.ucDummyGame_dsOfEUFCMA_forgeBreak_eq_pure_true,
    Cslib.Crypto.Protocols.UC.DolevStrong.ucGame_fbc_forgeBreak_eq_pure_false,
    Cslib.Crypto.Protocols.UC.DolevStrong.advantage_dsAcceptAllSig_forgeBreak_eq_one,
    Cslib.Crypto.Protocols.UC.DolevStrong.not_indistinguishableWithin_dsAcceptAllSig,
    Cslib.Crypto.Protocols.UC.DolevStrong.not_realizes_dsWordProtocolOfEUFCMA_acceptAll,
    Cslib.Crypto.Protocols.UC.DolevStrong.dsThresholdBreakTest_ucWithinCalls_iff,
    Cslib.Crypto.Protocols.UC.DolevStrong.ucDummyGame_dsOfEUFCMA_thresholdBreak_eq_pure_true,
    Cslib.Crypto.Protocols.UC.DolevStrong.ucGame_fbc_thresholdBreak_eq_pure_false,
    Cslib.Crypto.Protocols.UC.DolevStrong.advantage_dsOfEUFCMA_thresholdBreak_eq_one,
    Cslib.Crypto.Protocols.UC.DolevStrong.not_indistinguishableWithin_of_threshold_zero,
    Cslib.Crypto.Protocols.UC.DolevStrong.not_realizes_dsWordProtocolOfEUFCMA_zero
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := [], no external theorem \
    claimed) in the fixed-party, single-session, static-corruption, pull-based, \
    adversary-scheduled UC port model over fSyncNet (not ITM UC). Both separations give exact \
    constant ucWithinCalls counts, deterministic real-world true and ideal-world false \
    evaluations against every simulator, exact advantage 1, refutation of \
    Game.IndistinguishableWithin for ε κ q < 1, and refutation of call-bounded statistical \
    UC.Realizes. (1) Broken-verifier separation: dsForgeBreakTest uses exact 8 calls at t = 1 and \
    C = Finset.univ.erase sender for all 2 ≤ n (real-world true whenever every supported public \
    key accepts [] on [true], instantiated at dsAcceptAllSig, hitting DSThresholdWithin 1 and \
    t = n - 1 at n = 2). Regimes t ≠ 1 and 1 ≤ C.card < n - 1 are not claimed. \
    (2) Threshold-violation separation: dsThresholdBreakTest uses exact 9 calls at t = 0 and \
    C = (Finset.univ.erase i).erase j (C.card = n - 2, two honest non-senders, C.card = 1 = t + 1 \
    at n = 3) for every WordSignatureScheme S and all 3 ≤ n. At n = 2 with sender ∈ C at most one \
    honest party remains so fbc agreement is vacuous. Regimes t ≥ 1 and 1 ≤ C.card < n - 2 are \
    not claimed."
