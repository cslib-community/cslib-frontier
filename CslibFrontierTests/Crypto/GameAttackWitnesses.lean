/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontierTests.Crypto.GameAttackWitnesses.AuthAndPRG
public import CslibFrontierTests.Crypto.GameAttackWitnesses.Symmetric
public import CslibFrontierTests.Crypto.GameAttackWitnesses.UC

/-!
# Mechanically Checkable Trust: Negative Attack Witnesses for Canonical Crypto & UC Games

This test suite collects concrete, non-vacuous negative attack witnesses certifying that
`cslib-frontier`'s canonical cryptographic security games and UC realization/emulation predicates
catch real scheme and protocol breaks with explicit, admissible (`IsPPT` / `IsOraclePPT` /
`PolyBounded`) adversaries and non-negligible distinguishing or forgery advantages:

1. **`IND-CPA`** (`GameAttackWitnesses.Symmetric`):
   - `not_indcpa_keyLeakNonceCipher`: key-leaking `NonceCipher` broken with exact advantage `1`.
   - `not_indcpa_detXorCipher`: deterministic XOR `SymmetricCipher` broken with exact advantage `1`
     for all `n ≥ 1`.
2. **`INT-CTXT`** (`GameAttackWitnesses.Symmetric`):
   - `not_intCtxt_trivialTagCipher`: trivial-tag `NonceCipher` broken directly on the two-channel
     `INT-CTXT` verification oracle with exact forgery probability `1`.
3. **`MRAE`** (`GameAttackWitnesses.Symmetric`):
   - `not_mrae_noncePadCipher`: `(k, nonce)`-pad `NonceCipher` (uniform on single fresh queries)
     broken by a two-query repeated-nonce distinguisher with exact advantage `1 / 2` (while scoring
     `0` in nonce-respecting `aeRealGame`).
4. **`CMT-4`** (`GameAttackWitnesses.Symmetric`):
   - `not_cmt4_adNonceCommitOnlyCipher`: `ad`/`nonce`-binding `NonceCipher` with key/message
     collisions broken by a strict-PPT attacker with exact collision probability `1` for all
     `n ≥ 1`.
5. **`EUF-CMA`** (`GameAttackWitnesses.AuthAndPRG`):
   - `not_eufCma_pkLeakSig`: key-exposing `WordSignatureScheme` broken with exact forgery
     probability `1`.
   - `not_eufCma_xorKeyMAC`: linear XOR `MACScheme` broken by a 1-query adaptive CMA forger with
     exact forgery probability `1` for all `n ≥ 1`.
6. **`PRG` & Forward-Security State-Leakage PRG** (`GameAttackWitnesses.AuthAndPRG`):
   - `not_pseudorandomGenerator_dupHeadPRG`: bit-duplicating PRG broken with exact advantage `1 / 2`
     for all `n ≥ 1`.
   - `not_forwardSecure_nonErasingPRG` / `not_forwardSecure_nonErasingId`: non-erasing stateful PRG
     broken post-compromise with exact advantage `1 - 2⁻^(outLen n) ≥ 1 / 2`.
7. **`fpake` / `fapake` Offline Password-Leaking Protocols** (`GameAttackWitnesses.UC`):
   - `not_realizes_fpake_pakeLeakProto`: password-leaking protocol fails `UC.Realizes` for `fpake`
     with advantage `≥ 1 / 2` against every simulator.
   - `not_realizes_fapake_apakeLeakProto`: raw-verifier-leaking protocol fails `UC.Realizes` for
     `fapake` with advantage `≥ 3 / 4` against every simulator.
8. **UC Computational Non-Realization** (`GameAttackWitnesses.UC`):
   - `not_emulatesOn_bitLeakProto`: strict-PPT secret-bit-leaking word-interface protocol fails
     `UC.Computational.EmulatesOn` with advantage `≥ 1 / 2` against every strict-PPT simulator.
-/
