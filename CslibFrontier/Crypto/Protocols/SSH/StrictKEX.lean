/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Protocols.SSH.ChaCha20Poly1305
public import CslibFrontier.Crypto.Protocols.SSH.Wire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# SSH Binary-Packet Prefix-Truncation Integrity, Terrapin Counterexample, and Strict KEX Immunity

This module formalizes the SSH transport binary-packet prefix-truncation integrity game, a minimal
defensive counterexample for the Terrapin attack (CVE-2023-48795; Bäumer, Brinkmann, and Schwenk,
USENIX Security 2024, locator not verified) when Strict KEX is omitted, and a concrete + uniform
strict oracle-PPT reduction proving that Strict KEX (`kex-strict-*-v00@openssh.com`) eliminates
prefix-truncation attacks under standard nonce-based ciphertext integrity
(`Cslib.Crypto.NonceCipher.CiphertextIntegrity`, [BonehShoup2023], Section 9.5, Attack Game 9.3,
printed p. 379).

## Model and scope

* **Deterministic transport model**: `encryptPostNewKeys` and `decryptPostNewKeys` model
  post-`SSH_MSG_NEWKEYS` encryption and decryption over any `NonceCipher K M Unit C (Fin (2 ^ 32))`
  (directly instantiated on OpenSSH `sshChaChaNonceCipher`) with 32-bit wrapping sequence numbers.
* **Terrapin (CVE-2023-48795) defensive counterexample**:
  `terrapin_legacy_prefix_truncation_counterexample` and `terrapin_legacy_sshChaCha_counterexample`
  prove that in `TransportMode.legacy`, injecting a single `SSH_MSG_IGNORE` packet before
  `SSH_MSG_NEWKEYS` shifts the receiver's post-`NEWKEYS` starting sequence number by `+1`, so
  dropping the first post-`NEWKEYS` packet (e.g., `SSH_MSG_EXT_INFO`) preserves sequence-number
  parity and passes AEAD/MAC verification unconditionally for every `NonceCipher.Correct` cipher.
  At the game level, the explicit uniform strict oracle-PPT adversary `terrapinLegacyWordAttack`
  wins `sshPrefixTruncGame .legacy` with exact probability `1`
  (`succProbability_sshPrefixTruncGame_terrapin_eq_one`,
  `not_sshPrefixTruncSecure_legacy`).
* **Strict KEX immunity reduction**: under `TransportMode.strictKex`,
  `strictKex_prefixTruncation_yields_fresh_forgery` extracts a fresh single-packet AEAD forgery via
  `findFirstCiphertextMismatch` whenever the receiver accepts a desynchronized or prefix-truncated
  post-`NEWKEYS` stream. At the word level, `strictKexToCIAdversary` (certified `IsOraclePPT` by
  `isOraclePPT_strictKexToCIAdversary`) reduces `sshPrefixTruncGame .strictKex` 1-to-1 to
  `NonceCipher.ciGame` (`succProbability_sshPrefixTruncGame_strictKex_le`,
  `sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity`).

## Main definitions

* `Cslib.Crypto.Protocols.SSH.encryptPostNewKeys`, `decryptPostNewKeys`,
  `honestPostNewKeysRecords`: deterministic post-`NEWKEYS` packet stream encryption, decryption,
  and nonce-record log.
* `Cslib.Crypto.Protocols.SSH.findFirstCiphertextMismatch`: computable extractor locating the
  first index where a delivered ciphertext stream diverges from the honest stream.
* `Cslib.Crypto.Protocols.SSH.PrefixTruncClaim`, `encPrefixTruncClaim`,
  `SSHPrefixTruncState`, `sshPrefixTruncOracle`, `sshPrefixTruncWins`, `sshPrefixTruncGame`,
  `SSHPrefixTruncSecure`: adaptive word-level binary-packet prefix-truncation integrity game and
  asymptotic security predicate.
* `Cslib.Crypto.Protocols.SSH.terrapinLegacyWordAttack`: explicit uniform strict oracle-PPT
  Terrapin counterexample witness in legacy mode.
* `Cslib.Crypto.Protocols.SSH.strictKexToCIHandler`, `strictKexToCIAdversary`: explicit uniform
  strict oracle-PPT reduction from Strict KEX prefix-truncation integrity to
  `NonceCipher.CiphertextIntegrity`.

## Main results

* `Cslib.Crypto.Protocols.SSH.decryptPostNewKeys_encryptPostNewKeys`: honest round-trip.
* `Cslib.Crypto.Protocols.SSH.terrapin_legacy_prefix_truncation_counterexample`,
  `terrapin_legacy_sshChaCha_counterexample`: deterministic defensive Terrapin (CVE-2023-48795)
  counterexample theorems for arbitrary `NonceCipher.Correct` ciphers and concrete OpenSSH
  `chacha20-poly1305@openssh.com`.
* `Cslib.Crypto.Protocols.SSH.strictKex_prefixTruncation_yields_fresh_forgery`: deterministic
  forgery extraction under Strict KEX.
* `Cslib.Crypto.Protocols.SSH.isOraclePPT_terrapinLegacyWordAttack`,
  `succProbability_sshPrefixTruncGame_terrapin_eq_one`, `not_sshPrefixTruncSecure_legacy`:
  exact probability-1 attack and asymptotic refutation of prefix-truncation security in legacy mode.
* `Cslib.Crypto.Protocols.SSH.isOraclePPT_strictKexToCIAdversary`,
  `succProbability_sshPrefixTruncGame_strictKex_le`,
  `sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity`: certified 1-to-1 reduction proving
  Strict KEX prefix-truncation immunity from `NonceCipher.CiphertextIntegrity`.

## References

* F. Bäumer, M. Brinkmann, and J. Schwenk, *Terrapin Attack: Breaking SSH Channel Integrity By
  Sequence Number Manipulation*, USENIX Security 2024, CVE-2023-48795 (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.5, Attack Game 9.3 and Definition 9.8, printed p. 379.
-/

public section

namespace Cslib.Crypto.Protocols.SSH

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open Cslib.Crypto.NonceCipher (EncQuery Forgery IntCtxtState encEncQuery encForgery
  encQueryCodec decodeEncQuery intCtxtOracle intCtxtWins intCtxtWins_some intCtxtExperiment
  eval_intCtxtExperiment ciGame CiphertextIntegrity CiphertextLengthLE
  take_encSilentOption_some_of_le)
open scoped NNReal

/-! ### 1. Deterministic post-`NEWKEYS` stream model and Terrapin counterexample -/

section Deterministic

variable {K M C : Type}

/-- Encrypt a post-`NEWKEYS` message stream `ms` starting from 32-bit sequence number `baseSeq`. -/
@[expose] def encryptPostNewKeys (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (ms : List M) : List C :=
  ms.mapIdx fun i m => E.encrypt k m () (postNewKeysSeq baseSeq i)

/-- Auxiliary sequential decryption loop for post-`NEWKEYS` ciphertexts starting at `baseSeq`. -/
@[expose] def decryptPostNewKeysAux (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) : ℕ → List C → Option (List M)
  | _, [] => some []
  | idx, c :: cs =>
    (E.decrypt k c () (postNewKeysSeq baseSeq idx)).bind fun m =>
      (decryptPostNewKeysAux E k baseSeq (idx + 1) cs).map (m :: ·)

/-- Decrypt a post-`NEWKEYS` ciphertext stream starting from 32-bit sequence number `baseSeq`,
aborting with `none` on the first AEAD/MAC verification failure. -/
@[expose] def decryptPostNewKeys (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (cs : List C) : Option (List M) :=
  decryptPostNewKeysAux E k baseSeq 0 cs

/-- Honest `(ciphertext, (), seqno)` record list emitted by `encryptPostNewKeys`. -/
@[expose] def honestPostNewKeysRecords (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (ms : List M) : List (Forgery C Unit (Fin (2 ^ 32))) :=
  ms.mapIdx fun i m =>
    ⟨E.encrypt k m () (postNewKeysSeq baseSeq i), (), postNewKeysSeq baseSeq i⟩

/-- `encryptPostNewKeys` preserves packet count. -/
@[simp, scoped grind =]
theorem length_encryptPostNewKeys (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (ms : List M) :
    (encryptPostNewKeys E k baseSeq ms).length = ms.length := by
  simp [encryptPostNewKeys]

private theorem decryptPostNewKeysAux_shift (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) : ∀ (idx : ℕ) (cs : List C),
      decryptPostNewKeysAux E k baseSeq idx cs =
        decryptPostNewKeysAux E k ((baseSeq + idx) % 2 ^ 32) 0 cs
  | _, [] => rfl
  | idx, c :: cs => by
    have hseq : postNewKeysSeq baseSeq idx =
        postNewKeysSeq ((baseSeq + idx) % 2 ^ 32) 0 := by
      apply Fin.ext
      simp only [postNewKeysSeq, Nat.add_zero, Nat.mod_mod]
    have hnext : ((baseSeq + idx) % 2 ^ 32 + 1) % 2 ^ 32 = (baseSeq + (idx + 1)) % 2 ^ 32 := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    simp only [decryptPostNewKeysAux, hseq]
    cases E.decrypt k c () (postNewKeysSeq ((baseSeq + idx) % 2 ^ 32) 0) with
    | none => rfl
    | some m =>
      rw [decryptPostNewKeysAux_shift E k baseSeq (idx + 1) cs,
        decryptPostNewKeysAux_shift E k ((baseSeq + idx) % 2 ^ 32) 1 cs, hnext]

private theorem encryptPostNewKeys_cons (E : NonceCipher K M Unit C (Fin (2 ^ 32))) (k : K)
    (baseSeq : ℕ) (m : M) (ms : List M) :
    encryptPostNewKeys E k baseSeq (m :: ms) =
      E.encrypt k m () (postNewKeysSeq baseSeq 0) ::
        encryptPostNewKeys E k ((baseSeq + 1) % 2 ^ 32) ms := by
  simp only [encryptPostNewKeys, List.mapIdx_cons, List.cons.injEq, true_and]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_mapIdx]
  congr 1
  exact (legacy_terrapin_seq_alignment baseSeq i).symm

/-- **Honest post-`NEWKEYS` stream round-trip**: for every `NonceCipher.Correct` cipher `E`,
decrypting `encryptPostNewKeys E k baseSeq ms` starting at `baseSeq` recovers `some ms`. -/
theorem decryptPostNewKeys_encryptPostNewKeys {E : NonceCipher K M Unit C (Fin (2 ^ 32))}
    (hCorr : E.Correct) (k : K) (baseSeq : ℕ) (ms : List M) :
    decryptPostNewKeys E k baseSeq (encryptPostNewKeys E k baseSeq ms) = some ms := by
  induction ms generalizing baseSeq with
  | nil => rfl
  | cons m ms ih =>
    rw [encryptPostNewKeys_cons, decryptPostNewKeys, decryptPostNewKeysAux, hCorr]
    simp only [Option.bind_some]
    rw [decryptPostNewKeysAux_shift, show decryptPostNewKeysAux E k ((baseSeq + 1) % 2 ^ 32) 0 _ =
      decryptPostNewKeys E k ((baseSeq + 1) % 2 ^ 32) _ from rfl, ih]
    rfl

private theorem decryptPostNewKeys_of_prefix {E : NonceCipher K M Unit C (Fin (2 ^ 32))}
    (hCorr : E.Correct) (k : K) (baseSeq : ℕ) (ms : List M) (cs' : List C)
    (hpre : cs' <+: encryptPostNewKeys E k baseSeq ms) :
    decryptPostNewKeys E k baseSeq cs' = some (ms.take cs'.length) := by
  induction cs' generalizing baseSeq ms with
  | nil => rfl
  | cons c cs' ih =>
    cases ms with
    | nil =>
      simp only [encryptPostNewKeys, List.mapIdx_nil, List.prefix_nil, reduceCtorEq] at hpre
    | cons m ms =>
      rw [encryptPostNewKeys_cons, List.cons_prefix_cons] at hpre
      obtain ⟨rfl, htail⟩ := hpre
      rw [decryptPostNewKeys, decryptPostNewKeysAux, hCorr]
      simp only [Option.bind_some]
      rw [decryptPostNewKeysAux_shift]
      change (decryptPostNewKeys E k ((baseSeq + 1) % 2 ^ 32) cs').map (m :: ·) = _
      rw [ih ((baseSeq + 1) % 2 ^ 32) ms htail]
      rfl

/-- **Defensive Terrapin (CVE-2023-48795) prefix-truncation counterexample**:
When Strict KEX is omitted (`TransportMode.legacy`), an active intermediary that injects one
`SSH_MSG_IGNORE` packet before `SSH_MSG_NEWKEYS` shifts the receiver's post-`NEWKEYS` sequence
number from `3` to `4`, and dropping the first post-`NEWKEYS` ciphertext (e.g., `SSH_MSG_EXT_INFO`)
yields a stream whose remaining packets verify and decrypt to `some tailMsgs` under **every**
`NonceCipher.Correct` cipher `E` and key `k`. -/
theorem terrapin_legacy_prefix_truncation_counterexample
    {E : NonceCipher K M Unit C (Fin (2 ^ 32))} (hCorr : E.Correct) (k : K)
    (extInfo : M) (tailMsgs : List M) :
    let initTx := [msgKexInit, msgKexHybridInit, msgNewKeys]
    let initRx := [msgKexInit, msgKexHybridInit, msgIgnore, msgNewKeys]
    runDirection (DirectionState.init .legacy) initTx =
        some { mode := .legacy, phase := .postNewKeys, seq := 3 } ∧
      runDirection (DirectionState.init .legacy) initRx =
        some { mode := .legacy, phase := .postNewKeys, seq := 4 } ∧
      decryptPostNewKeys E k 4 ((encryptPostNewKeys E k 3 (extInfo :: tailMsgs)).drop 1) =
        some tailMsgs := by
  refine ⟨by decide, by decide, ?_⟩
  rw [encryptPostNewKeys_cons, List.drop_succ_cons, List.drop_zero]
  simpa only [show (3 + 1) % 2 ^ 32 = 4 by decide] using
    decryptPostNewKeys_encryptPostNewKeys hCorr k 4 tailMsgs

/-- **Concrete OpenSSH `chacha20-poly1305@openssh.com` Terrapin counterexample**: specializing
`terrapin_legacy_prefix_truncation_counterexample` directly to `sshChaChaNonceCipher` for any
64-byte OpenSSH key `key`. -/
theorem terrapin_legacy_sshChaCha_counterexample (key : OpenSSHChaChaKey)
    (extInfo : OpenSSHPacketPlaintext) (tailMsgs : List OpenSSHPacketPlaintext) :
    decryptPostNewKeys sshChaChaNonceCipher key 4
        ((encryptPostNewKeys sshChaChaNonceCipher key 3 (extInfo :: tailMsgs)).drop 1) =
      some tailMsgs :=
  (terrapin_legacy_prefix_truncation_counterexample correct_sshChaChaNonceCipher key
    extInfo tailMsgs).2.2

/-- Locate the first index `j` where `deliveredCs` differs from `honestCs` (or extends past the
end of `honestCs`), returning `some (deliveredCs[j], j)` or `none` iff `deliveredCs <+: honestCs`.
-/
@[expose] def findFirstCiphertextMismatch [DecidableEq C] (honestCs deliveredCs : List C) :
    Option (C × ℕ) :=
  deliveredCs.zipIdx.find? fun p => decide (honestCs[p.2]? ≠ some p.1)

/-- `findFirstCiphertextMismatch` returns `none` if and only if `deliveredCs` is a prefix of
`honestCs`. -/
theorem findFirstCiphertextMismatch_eq_none_iff [DecidableEq C] (honestCs deliveredCs : List C) :
    findFirstCiphertextMismatch honestCs deliveredCs = none ↔ deliveredCs <+: honestCs := by
  simp only [findFirstCiphertextMismatch, List.find?_eq_none, List.mem_zipIdx_iff_getElem?,
    decide_eq_true_eq, not_not]
  constructor
  · intro hall
    have hlen : deliveredCs.length ≤ honestCs.length := by
      by_contra hlt
      have hgt : honestCs.length < deliveredCs.length := Nat.lt_of_not_ge hlt
      have hmem := hall (deliveredCs[honestCs.length], honestCs.length) (by simp [hgt])
      simp only [List.getElem?_eq_none_iff.mpr le_rfl, reduceCtorEq] at hmem
    refine ⟨honestCs.drop deliveredCs.length, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    by_cases hdi : i < deliveredCs.length
    · have hget := hall (deliveredCs[i], i) (by simp [hdi])
      rw [List.getElem_append_left hdi]
      have hhi : i < honestCs.length := lt_of_lt_of_le hdi hlen
      rw [List.getElem?_eq_getElem hhi, Option.some.injEq] at hget
      exact hget.symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hdi), List.getElem_drop]
      congr 1
      omega
  · rintro ⟨tail, rfl⟩ ⟨c, j⟩ hget
    have hj : j < deliveredCs.length := (List.getElem?_eq_some_iff.mp hget).1
    have hc : deliveredCs[j] = c := (List.getElem?_eq_some_iff.mp hget).2
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hc]

/-- Whenever `findFirstCiphertextMismatch honestCs deliveredCs = some (c', j)`, index `j` is in
bounds, `deliveredCs[j] = c'`, and `honestCs[j]? ≠ some c'`. -/
theorem findFirstCiphertextMismatch_eq_some [DecidableEq C] {honestCs deliveredCs : List C}
    {c' : C} {j : ℕ} (h : findFirstCiphertextMismatch honestCs deliveredCs = some (c', j)) :
    ∃ (hj : j < deliveredCs.length), deliveredCs[j] = c' ∧ honestCs[j]? ≠ some c' := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  have hj : j < deliveredCs.length := (List.getElem?_eq_some_iff.mp hmem).1
  have hc : deliveredCs[j] = c' := (List.getElem?_eq_some_iff.mp hmem).2
  exact ⟨hj, hc, decide_eq_true_eq.mp hpred⟩

private theorem decryptPostNewKeysAux_getElem_isSome {E : NonceCipher K M Unit C (Fin (2 ^ 32))}
    {k : K} {baseSeq : ℕ} :
    ∀ {idx : ℕ} {cs : List C} {ms : List M} (_ : decryptPostNewKeysAux E k baseSeq idx cs = some ms)
      {j : ℕ} (hj : j < cs.length),
      (E.decrypt k cs[j] () (postNewKeysSeq baseSeq (idx + j))).isSome = true
  | _, [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | idx, c :: cs, ms, h, 0, _ => by
    simp only [decryptPostNewKeysAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨m, hdec, _⟩ := h
    simp only [Nat.add_zero, List.getElem_cons_zero, hdec, Option.isSome_some]
  | idx, c :: cs, ms, h, j + 1, hj => by
    simp only [decryptPostNewKeysAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, hrest, _⟩ := h
    have ih := decryptPostNewKeysAux_getElem_isSome hrest (Nat.lt_of_succ_lt_succ hj)
    simpa only [List.getElem_cons_succ, show idx + 1 + j = idx + (j + 1) by omega] using ih

/-- **Deterministic Strict KEX prefix-truncation immunity (forgery extraction)**:
Under `TransportMode.strictKex`, for any `NonceCipher.Correct` cipher `E` and any initial-KEX
traces `preTx`, `preRx` ending in `SSH_MSG_NEWKEYS`, if the receiver accepts a post-`NEWKEYS`
message stream `ms'` that is not a prefix of the sender's stream `ms`, then
`findFirstCiphertextMismatch` yields a fresh `(ct, (), seqno)` forgery that was never emitted by
the sender and passes `E.decrypt`. -/
theorem strictKex_prefixTruncation_yields_fresh_forgery [DecidableEq C]
    {E : NonceCipher K M Unit C (Fin (2 ^ 32))} (hCorr : E.Correct) (k : K)
    {preTx preRx : List Byte} {stTx stRx : DirectionState}
    (hnoTx : msgNewKeys ∉ preTx) (hnoRx : msgNewKeys ∉ preRx)
    (hTx : runDirection (DirectionState.init .strictKex) (preTx ++ [msgNewKeys]) = some stTx)
    (hRx : runDirection (DirectionState.init .strictKex) (preRx ++ [msgNewKeys]) = some stRx)
    {ms ms' : List M} {cs' : List C} (hms : ms.length < 2 ^ 32) (hcs' : cs'.length < 2 ^ 32)
    (hdec : decryptPostNewKeys E k stRx.seq cs' = some ms')
    (hne : ms' ≠ ms.take ms'.length) :
    ∃ (c' : C) (j : ℕ),
      findFirstCiphertextMismatch (encryptPostNewKeys E k stTx.seq ms) cs' = some (c', j) ∧
        Forgery.mk c' () (postNewKeysSeq 0 j) ∉ honestPostNewKeysRecords E k stTx.seq ms ∧
        (E.decrypt k c' () (postNewKeysSeq 0 j)).isSome = true := by
  have hstTx := strictKex_run_ending_newKeys_seq_zero hnoTx hTx
  have hstRx := strictKex_run_ending_newKeys_seq_zero hnoRx hRx
  subst hstTx hstRx
  have hnotPre : ¬ (cs' <+: encryptPostNewKeys E k 0 ms) := by
    intro hpre
    have hmsEq := decryptPostNewKeys_of_prefix hCorr k 0 ms cs' hpre
    rw [hdec, Option.some.injEq] at hmsEq
    have hlenEq : ms'.length = cs'.length := by
      have hle : cs'.length ≤ ms.length := by
        have := List.IsPrefix.length_le hpre
        rwa [length_encryptPostNewKeys] at this
      rw [hmsEq, List.length_take, min_eq_left hle]
    exact hne (by rw [hlenEq]; exact hmsEq)
  cases hfind : findFirstCiphertextMismatch (encryptPostNewKeys E k 0 ms) cs' with
  | none => exact absurd ((findFirstCiphertextMismatch_eq_none_iff _ _).mp hfind) hnotPre
  | some p =>
    rcases p with ⟨c', j⟩
    obtain ⟨hj, hcj, hneAt⟩ := findFirstCiphertextMismatch_eq_some hfind
    refine ⟨c', j, rfl, ?_, ?_⟩
    · intro hmem
      rw [honestPostNewKeysRecords, List.mem_iff_getElem] at hmem
      obtain ⟨i, hi, hforg⟩ := hmem
      have hiMs : i < ms.length := by simpa only [List.length_mapIdx] using hi
      rw [List.getElem_mapIdx] at hforg
      have hseqEq : postNewKeysSeq 0 i = postNewKeysSeq 0 j := by
        simpa only [Forgery.mk.injEq] using (congrArg Forgery.nonce hforg)
      have hij : i = j := by
        have hval := congrArg Fin.val hseqEq
        simp only [postNewKeysSeq, Nat.zero_add] at hval
        rw [Nat.mod_eq_of_lt (lt_trans hiMs hms), Nat.mod_eq_of_lt (lt_trans hj hcs')] at hval
        exact hval
      subst hij
      have hctEq : E.encrypt k ms[i] () (postNewKeysSeq 0 i) = c' :=
        congrArg Forgery.ct hforg
      have hget : (encryptPostNewKeys E k 0 ms)[i]? = some c' := by
        simp only [encryptPostNewKeys, List.getElem?_mapIdx, List.getElem?_eq_getElem hiMs,
          Option.map_some, hctEq]
      exact hneAt hget
    · have hisSome := decryptPostNewKeysAux_getElem_isSome hdec hj
      simpa only [Nat.zero_add, hcj] using hisSome

end Deterministic

/-! ### 2. Word-level binary-packet prefix-truncation game and certified reductions -/

/-- Candidate receiver delivery submitted by a prefix-truncation adversary: an initial-KEX message
trace `initRx` (before `SSH_MSG_NEWKEYS`) and a list of post-`NEWKEYS` ciphertexts `rxCts`. -/
@[ext]
structure PrefixTruncClaim where
  /-- Initial-KEX message codes delivered to the receiver prior to `SSH_MSG_NEWKEYS`. -/
  initRx : List Byte
  /-- Post-`NEWKEYS` ciphertexts delivered to the receiver. -/
  rxCts : List (List Bool)
  deriving DecidableEq

/-- Framed tuple encoding of `PrefixTruncClaim`. -/
enc_structure encPrefixTruncClaim : PrefixTruncClaim where
  initRx : encByteList, rxCts : (encList encBits)

/-- Challenger state for the word-level adaptive binary-packet prefix-truncation game. -/
structure SSHPrefixTruncState where
  /-- Sender direction state tracking initial-KEX phase and 32-bit sequence number. -/
  txState : DirectionState
  /-- Reversed log of post-`NEWKEYS` plaintexts emitted by the sender. -/
  txMsgsRev : List (List Bool)
  deriving DecidableEq

/-- Adaptive two-channel oracle for `sshPrefixTruncGame`:
* Channel `false`: step the sender's initial-KEX `DirectionState` by one byte decoded via `decByte`,
  returning `[true]` on acceptance and `[false]` on rejection (no-op once in `.postNewKeys`).
* Channel `true`: once in `.postNewKeys`, if `validMsg msg` and `txMsgsRev.length < 2 ^ 32`,
  encrypt `msg` with empty AD `[]` and sequence-bound nonce `seqNonce st.txState.seq`, advance
  `txState.seq := seqNext st.txState.seq`, record `msg`, and return
  `encSilentOption encBits (some ct)`; otherwise return `[]`. -/
@[expose] def sshPrefixTruncOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg : List Bool → Bool) (seqNonce : ℕ → List Bool) (k : List Bool)
    (req : Bool × List Bool) : StateT SSHPrefixTruncState ProbComp (List Bool)
  | st =>
    if !req.1 then
      if st.txState.phase == .postNewKeys then
        pure (encBool false, st)
      else
        match decByte req.2 with
        | none => pure (encBool false, st)
        | some code =>
          match stepDirection st.txState code with
          | none => pure (encBool false, st)
          | some st' => pure (encBool true, { st with txState := st' })
    else
      if st.txState.phase == .postNewKeys && validMsg req.2 &&
          decide (st.txMsgsRev.length < 2 ^ 32) then
        let ct := E.encrypt k req.2 [] (seqNonce st.txState.seq)
        let st' : SSHPrefixTruncState :=
          { txState := { st.txState with seq := seqNext st.txState.seq }
            txMsgsRev := req.2 :: st.txMsgsRev }
        pure (encSilentOption encBits (some ct), st')
      else
        pure ([], st)

/-- Sequential post-`NEWKEYS` receiver decryption on word ciphertexts using `seqNonce`. -/
@[expose] def decryptPostNewKeysWordAux
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (seqNonce : ℕ → List Bool) (k : List Bool) (baseSeq : ℕ) :
    ℕ → List (List Bool) → Option (List (List Bool))
  | _, [] => some []
  | idx, c :: cs =>
    (E.decrypt k c [] (seqNonce ((baseSeq + idx) % 2 ^ 32))).bind fun m =>
      (decryptPostNewKeysWordAux E seqNonce k baseSeq (idx + 1) cs).map (m :: ·)

/-- Winning condition of `sshPrefixTruncGame`:
1. Sender reached `.postNewKeys` (`st.txState.phase == .postNewKeys`);
2. Adversary outputs `some claim` with `msgNewKeys ∉ claim.initRx` and
   `claim.rxCts.length < 2 ^ 32`;
3. Receiver accepts `claim.initRx ++ [msgNewKeys]` under `mode`, reaching `rxState`;
4. Receiver decrypts `claim.rxCts` from `rxState.seq` to `some rxMsgs`;
5. `rxMsgs ≠ st.txMsgsRev.reverse.take rxMsgs.length` (prefix truncation or desynchronization). -/
@[expose] def sshPrefixTruncWins (mode : TransportMode)
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (seqNonce : ℕ → List Bool) (k : List Bool)
    (opt : Option PrefixTruncClaim) (st : SSHPrefixTruncState) : Bool :=
  match opt with
  | none => false
  | some claim =>
    if st.txState.phase == .postNewKeys && decide (msgNewKeys ∉ claim.initRx) &&
        decide (claim.rxCts.length < 2 ^ 32) then
      match runDirection (DirectionState.init mode) (claim.initRx ++ [msgNewKeys]) with
      | none => false
      | some rxState =>
        match decryptPostNewKeysWordAux E seqNonce k rxState.seq 0 claim.rxCts with
        | none => false
        | some rxMsgs => decide (rxMsgs ≠ st.txMsgsRev.reverse.take rxMsgs.length)
    else
      false

/-- Word-level adaptive binary-packet prefix-truncation integrity experiment under transport mode
`mode` (`TransportMode.legacy` or `TransportMode.strictKex`). -/
@[expose] def sshPrefixTruncGame (mode : TransportMode)
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg : List Bool → Bool) (seqNonce : ℕ → List Bool)
    (adversary : FunctionOracleComp Bool (Option PrefixTruncClaim)) : ProbComp Bool := do
  let k ← sampleKey
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (sshPrefixTruncOracle E validMsg seqNonce k))
      adversary).run ⟨DirectionState.init mode, []⟩
  return sshPrefixTruncWins mode E seqNonce k out st

/-- Output distribution of `sshPrefixTruncGame` via `ProbOracleComp.runWith`. -/
theorem eval_sshPrefixTruncGame (mode : TransportMode)
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg : List Bool → Bool) (seqNonce : ℕ → List Bool)
    (adversary : FunctionOracleComp Bool (Option PrefixTruncClaim)) :
    ProbComp.eval (sshPrefixTruncGame mode E sampleKey validMsg seqNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (sshPrefixTruncOracle E validMsg seqNonce k q st))
          adversary ⟨DirectionState.init mode, []⟩).map
            fun (out, st) => sshPrefixTruncWins mode E seqNonce k out st := by
  simp only [sshPrefixTruncGame, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

/-- Asymptotic uniform strict oracle-PPT binary-packet prefix-truncation security under transport
mode `mode`. -/
@[expose] def SSHPrefixTruncSecure (mode : TransportMode)
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool)) (validMsg : ℕ → List Bool → Bool)
    (seqNonce : ℕ → ℕ → List Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval
      (sshPrefixTruncGame mode (E n) (sampleKey n) (validMsg n) (seqNonce n) (A n [])))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encSilentOption encPrefixTruncClaim))

/-! ### 3. Explicit strict-PPT Terrapin counterexample in legacy mode (negative witness) -/

/-- Explicit uniform strict oracle-PPT Terrapin (CVE-2023-48795) adversary in legacy mode:
given two distinct valid post-`NEWKEYS` message schedules `extInfoMsg` and `nextMsg`, it steps the
sender through `[KEXINIT, KEX_HYBRID_INIT, NEWKEYS]`, requests encryption of `extInfoMsg` (seq 3)
and `nextMsg` (seq 4), injects one `SSH_MSG_IGNORE` into `initRx` (shifting receiver seq to 4),
and delivers only the second ciphertext (`nextMsg`), truncating `extInfoMsg`. -/
@[expose] noncomputable def terrapinLegacyWordAttack
    (extInfoMsg nextMsg : ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ) :
    ℕ → List Bool → FunctionOracleComp Bool (Option PrefixTruncClaim) :=
  fun n _ => do
    let _ ← List.take 1 <$> ProbOracleComp.query (false, encByte msgKexInit)
    let _ ← List.take 1 <$> ProbOracleComp.query (false, encByte msgKexHybridInit)
    let _ ← List.take 1 <$> ProbOracleComp.query (false, encByte msgNewKeys)
    let _ ← List.take (ctBound n (extInfoMsg n).length + 1) <$>
      ProbOracleComp.query (true, extInfoMsg n)
    let reply1 ← List.take (ctBound n (nextMsg n).length + 1) <$>
      ProbOracleComp.query (true, nextMsg n)
    return ((Decoder.option Decoder.bits).decode reply1).map fun ct1 =>
      { initRx := [msgKexInit, msgKexHybridInit, msgIgnore]
        rxCts := [ct1] }

/-- **Uniform strict oracle-PPT certificate** for `terrapinLegacyWordAttack`. -/
theorem isOraclePPT_terrapinLegacyWordAttack
    {extInfoMsg nextMsg : ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hext : ComputableInPolyTime extInfoMsg encUnary encBits)
    (hnext : ComputableInPolyTime nextMsg encUnary encBits)
    (hct : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT (encSilentOption encPrefixTruncClaim)
      (terrapinLegacyWordAttack extInfoMsg nextMsg ctBound) := by
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  realize_ppt [terrapinLegacyWordAttack]

/-- **Exact probability-1 Terrapin (CVE-2023-48795) game win in legacy mode**:
for any `NonceCipher.Correct` cipher `E`, valid distinct messages `extInfoMsg n ≠ nextMsg n`, and
ciphertext length bound `ctBound n`, `terrapinLegacyWordAttack` wins `sshPrefixTruncGame .legacy`
with exact probability `1`. -/
theorem succProbability_sshPrefixTruncGame_terrapin_eq_one
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg : List Bool → Bool) (seqNonce : ℕ → List Bool)
    (extInfoMsg nextMsg : ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hCorr : E.Correct)
    (hextV : validMsg (extInfoMsg n) = true) (hnextV : validMsg (nextMsg n) = true)
    (hne : nextMsg n ≠ extInfoMsg n)
    (hctLen : ∀ k ∈ (ProbComp.eval sampleKey).support,
      (E.encrypt k (nextMsg n) [] (seqNonce 4)).length ≤ ctBound n (nextMsg n).length) :
    Game.succProbability
        (ProbComp.eval (sshPrefixTruncGame .legacy E sampleKey validMsg seqNonce
          (terrapinLegacyWordAttack extInfoMsg nextMsg ctBound n []))) = 1 := by
  have heval : ProbComp.eval (sshPrefixTruncGame .legacy E sampleKey validMsg seqNonce
      (terrapinLegacyWordAttack extInfoMsg nextMsg ctBound n [])) = PMF.pure true := by
    rw [eval_sshPrefixTruncGame]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
    have htake1 : List.take (ctBound n (nextMsg n).length + 1)
        (encSilentOption encBits (some (E.encrypt k (nextMsg n) [] (seqNonce 4)))) =
        encSilentOption encBits (some (E.encrypt k (nextMsg n) [] (seqNonce 4))) :=
      take_encSilentOption_some_of_le (hctLen k hk)
    have hdec1 : (Decoder.option Decoder.bits).decode
        (encSilentOption encBits (some (E.encrypt k (nextMsg n) [] (seqNonce 4)))) =
        some (E.encrypt k (nextMsg n) [] (seqNonce 4)) :=
      (Decoder.option Decoder.bits).decode_enc _
    have hrunInit : runDirection { mode := .legacy, phase := .preKexInit, seq := 0 }
        [msgKexInit, msgKexHybridInit, msgIgnore, msgNewKeys] =
        some { mode := .legacy, phase := .postNewKeys, seq := 4 } := by decide
    have hnoNk : msgNewKeys ∉ [msgKexInit, msgKexHybridInit, msgIgnore] := by decide
    have hdec2 : decryptPostNewKeysWordAux E seqNonce k 4 0
        [E.encrypt k (nextMsg n) [] (seqNonce 4)] = some [nextMsg n] := by
      rw [decryptPostNewKeysWordAux, Nat.add_zero, show 4 % 2 ^ 32 = 4 by decide, hCorr]
      rfl
    simp only [terrapinLegacyWordAttack, runWith_norm, pmf_norm, sshPrefixTruncOracle,
      DirectionState.init, decByte_encByte, stepDirection, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, seqNext, seqMod, hextV, hnextV,
      show (KexPhase.preKexInit == KexPhase.postNewKeys) = false by decide,
      show (KexPhase.inInitialKex == KexPhase.postNewKeys) = false by decide,
      show (msgKexHybridInit == msgNewKeys) = false by decide,
      show isInitialKexPayloadMsg msgKexHybridInit = true by decide,
      show (0 + 1) % 2 ^ 32 = 1 by decide, show (1 + 1) % 2 ^ 32 = 2 by decide,
      show (2 + 1) % 2 ^ 32 = 3 by decide, show (3 + 1) % 2 ^ 32 = 4 by decide,
      show (4 + 1) % 2 ^ 32 = 5 by decide,
      List.length_nil, List.length_cons, show (0 : ℕ) < 2 ^ 32 by decide,
      show (1 : ℕ) < 2 ^ 32 by decide, decide_true, Bool.and_self, htake1, hdec1, Option.map_some,
      sshPrefixTruncWins, hnoNk, hrunInit, hdec2, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero, ne_eq,
      List.cons.injEq, and_true, hne, not_false_eq_true]
  rw [heval]
  exact Game.succProbability_pure_true

/-- **Asymptotic refutation of legacy SSH prefix-truncation security (Terrapin CVE-2023-48795)**:
no `NonceCipher.Correct` cipher family achieves `SSHPrefixTruncSecure .legacy` whenever there exist
two polynomial-time distinct valid message schedules `extInfoMsg` and `nextMsg`. -/
theorem not_sshPrefixTruncSecure_legacy
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg : ℕ → List Bool → Bool}
    {seqNonce : ℕ → ℕ → List Bool} {extInfoMsg nextMsg : ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hCorr : ∀ n, (E n).Correct)
    (hextP : ComputableInPolyTime extInfoMsg encUnary encBits)
    (hnextP : ComputableInPolyTime nextMsg encUnary encBits)
    (hctP : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hextV : ∀ n, validMsg n (extInfoMsg n) = true)
    (hnextV : ∀ n, validMsg n (nextMsg n) = true)
    (hne : ∀ n, nextMsg n ≠ extInfoMsg n)
    (hctLen : ∀ n, ∀ k ∈ (ProbComp.eval (sampleKey n)).support,
      ((E n).encrypt k (nextMsg n) [] (seqNonce n 4)).length ≤ ctBound n (nextMsg n).length) :
    ¬ SSHPrefixTruncSecure .legacy E sampleKey validMsg seqNonce := by
  intro hSec
  have hNeg := hSec (terrapinLegacyWordAttack extInfoMsg nextMsg ctBound)
    (isOraclePPT_terrapinLegacyWordAttack hextP hnextP hctP)
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (hNeg.congr fun n => ?_)
  rw [Game.advantage_pure_false, succProbability_sshPrefixTruncGame_terrapin_eq_one
    (E n) (sampleKey n) (validMsg n) (seqNonce n) extInfoMsg nextMsg ctBound n
    (hCorr n) (hextV n) (hnextV n) (hne n) (hctLen n)]

/-! ### 4. Certified Strict KEX immunity reduction to `NonceCipher.CiphertextIntegrity` -/

/-- Direct indexed lookup of the `j`-th sent ciphertext inside the reversed `strictKexToCIHandler`
log (`[some ct_{k-1}, …, some ct_0, none, none]`): returns `some ct_j` for `j < k` and `none`
otherwise. -/
@[expose] def honestCtAt (log : List (Option (List Bool))) (j : ℕ) : Option (List Bool) :=
  if j + 2 < log.length then
    (log[log.length - 3 - j]?).getD none
  else
    none

/-- Locate the first `(c', j)` in `rxCts` disagreeing with `honestCtAt log j`. -/
@[expose] def findLogMismatch (log : List (Option (List Bool))) (rxCts : List (List Bool)) :
    Option (List Bool × ℕ) :=
  rxCts.zipIdx.find? fun p => decide (honestCtAt log p.2 ≠ some p.1)

/-- Compact `List (Option (List Bool))` stateful handler simulating `sshPrefixTruncOracle` in
`TransportMode.strictKex` using the `NonceCipher.ciGame` encryption oracle:
* `log = []` represents `.preKexInit`;
* `log = [none]` represents `.inInitialKex`;
* `2 ≤ log.length` represents `.postNewKeys` with `seq = log.length - 2` and reversed ciphertexts
  stored as `some ct` entries above the two `none` markers.
Every call either leaves `log` unchanged or prepends one entry (`none` or `some ct`). -/
@[expose] noncomputable def strictKexToCIHandler (validMsg : List Bool → Bool)
    (seqNonce : ℕ → List Bool) (ctBound : ℕ → ℕ) (req : Bool × List Bool) :
    StateT (List (Option (List Bool))) (FunctionOracleComp Unit) (List Bool) :=
  fun log =>
    if !req.1 then
      if log.length == 0 then
        match decByte req.2 with
        | some code =>
          if code == msgKexInit then pure (encBool true, none :: log)
          else pure (encBool false, log)
        | none => pure (encBool false, log)
      else if log.length == 1 then
        match decByte req.2 with
        | some code =>
          if code == msgNewKeys then pure (encBool true, none :: log)
          else if isInitialKexPayloadMsg code then pure (encBool true, log)
          else pure (encBool false, log)
        | none => pure (encBool false, log)
      else
        pure (encBool false, log)
    else
      if decide (2 ≤ log.length) && validMsg req.2 &&
          decide (log.length - 2 < 2 ^ 32) then
        let seq := log.length - 2
        let qWord := delimit req.2 ++ delimit [] ++ seqNonce seq
        (fun reply =>
          match (Decoder.option Decoder.bits).decode reply with
          | some ct => (encSilentOption encBits (some ct), some ct :: log)
          | none => ([], log)) <$>
          (List.take (ctBound req.2.length + 1) <$>
            ProbOracleComp.query ((), qWord))
      else
        pure ([], log)

/-- Construct an empty-AD SSH single-packet forgery `(ct, [], seqNonce n j)` from a mismatch
pair. -/
@[expose] def mkSSHForgery (seqNonce : ℕ → ℕ → List Bool) (n : ℕ) (pair : List Bool × ℕ) :
    Forgery (List Bool) (List Bool) (List Bool) :=
  ⟨pair.1, [], seqNonce n pair.2⟩

/-- Explicit uniform strict oracle-PPT reduction from Strict KEX binary-packet prefix-truncation
integrity to single-forgery `NonceCipher.CiphertextIntegrity`: runs `adversary n []` against
`strictKexToCIHandler` and, when `adversary` outputs `some claim`, locates the first ciphertext
mismatch via `findLogMismatch`. -/
@[expose] noncomputable def strictKexToCIAdversary (validMsg : ℕ → List Bool → Bool)
    (seqNonce : ℕ → ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool (Option PrefixTruncClaim)) :
    ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let (out, log) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (strictKexToCIHandler (validMsg n) (seqNonce n) (ctBound n)))
        (adversary n [])).run []
    return (out.bind fun claim =>
      (findLogMismatch log claim.rxCts).map (mkSSHForgery seqNonce n))

private theorem computableInPolyTime_honestCtAt :
    ComputableInPolyTime
      (fun p : List (Option (List Bool)) × ℕ => honestCtAt p.1 p.2)
      (encProd (encList (encSilentOption encBits)) encUnary) (encSilentOption encBits) := by
  have hget : ComputableInPolyTime
      (fun p : List (Option (List Bool)) × ℕ => p.1[p.1.length - 3 - p.2]?)
      (encProd (encList (encSilentOption encBits)) encUnary)
      (encSilentOption (encSilentOption encBits)) :=
    ComputableInPolyTime.getElem? (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun p : List (Option (List Bool)) × ℕ => (p.1[p.1.length - 3 - p.2]?).getD none)
      (encProd (encList (encSilentOption encBits)) encUnary)
      (encSilentOption encBits) :=
    (OptionEncoding.getD (none : Option (List Bool))).computableInPolyTime.comp hget
  realize_ppt [honestCtAt]

private theorem computableInPolyTime_findLogMismatch :
    ComputableInPolyTime
      (fun p : List (Option (List Bool)) × List (List Bool) => findLogMismatch p.1 p.2)
      (encProd (encList (encSilentOption encBits)) (encList encBits))
      (encSilentOption (encProd encBits encUnary)) := by
  have _ := computableInPolyTime_honestCtAt
  have htest : ComputableInPolyTime
      (fun ((log, _), (ct, j)) => decide (honestCtAt log j ≠ some ct))
      (encProd (encProd (encList (encSilentOption encBits)) (encList encBits))
        (encProd encBits encUnary)) encBool := by
    realize_ppt
  have hfind := ComputableInPolyTime.findWithInput
    (list := fun q : List (Option (List Bool)) × List (List Bool) => q.2.zipIdx)
    (test := fun q (p : List Bool × ℕ) => decide (honestCtAt q.1 p.2 ≠ some p.1))
    (by realize_ppt) htest
  exact hfind

private theorem strictKexToCIHandler_cons_step
    (validMsg : ℕ → List Bool → Bool) (seqNonce : ℕ → ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ)
    (a : ℕ × List Bool) (req : Bool × List Bool) (log : List (Option (List Bool)))
    (result : List Bool × List (Option (List Bool)))
    (hres : result ∈ OracleComp.support
      (strictKexToCIHandler (validMsg a.1) (seqNonce a.1) (ctBound a.1) req log)) :
    result.2 = log ∨
      ∃ e, result.2 = e :: log ∧
        (encSilentOption encBits e).length ≤ ctBound a.1 req.2.length + 2 := by
  unfold strictKexToCIHandler at hres
  split_ifs at hres with hch h0 h1 hcond
  · cases hdec : decByte req.2 with
    | none =>
      simp only [hdec] at hres
      exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres))
    | some code =>
      simp only [hdec] at hres
      split_ifs at hres
      · exact Or.inr ⟨none, congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres),
          by simp⟩
      · exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres))
  · cases hdec : decByte req.2 with
    | none =>
      simp only [hdec] at hres
      exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres))
    | some code =>
      simp only [hdec] at hres
      split_ifs at hres
      · exact Or.inr ⟨none, congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres),
          by simp⟩
      · exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres))
      · exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres))
  · exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres))
  · obtain ⟨reply, hreply, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
    cases htake : List.take (ctBound a.1 req.2.length + 1) raw with
    | nil =>
      simp only [Decoder.option, List.isEmpty_nil, ↓reduceIte]
      exact Or.inl trivial
    | cons b bs =>
      simp only [Decoder.option, Decoder.bits, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.tail_cons]
      refine Or.inr ⟨some bs, rfl, ?_⟩
      have hlen : (b :: bs).length ≤ ctBound a.1 req.2.length + 1 := by
        rw [← htake]
        exact List.length_take_le _ _
      simp only [encSilentOption_some, encBits_apply, List.length_cons] at hlen ⊢
      omega
  · exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres))

/-- **Uniform strict oracle-PPT certificate** for `strictKexToCIAdversary`. -/
theorem isOraclePPT_strictKexToCIAdversary
    {validMsg : ℕ → List Bool → Bool} {seqNonce : ℕ → ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hvalidP : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hseqP : ComputableInPolyTime (fun p : ℕ × ℕ => seqNonce p.1 p.2)
      (encProd encUnary encUnary) encBits)
    (hctP : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Bool (Option PrefixTruncClaim)}
    (hAdv : IsOraclePPT (encSilentOption encPrefixTruncClaim) adversary) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (strictKexToCIAdversary validMsg seqNonce ctBound adversary) := by
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  have _ := computableInPolyTime_findLogMismatch
  have hhandler : IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) encBool (encList (encSilentOption encBits)))
      (encProd encBits (encList (encSilentOption encBits)))
      (fun ((caller, req, log) : (ℕ × List Bool) × (Bool × List Bool) ×
          List (Option (List Bool))) =>
        strictKexToCIHandler (validMsg caller.1) (seqNonce caller.1) (ctBound caller.1)
          req log) := by
    realize_ppt [strictKexToCIHandler, encHandlerCall, isInitialKexPayloadMsg]
  have hbound : PolyBounded
      (fun p : (ℕ × List Bool) × List Bool =>
        (encProd (encProd encUnary encBits) encBits p).length)
      (fun ((n, _), w) => ctBound n w.length + 2) := by
    have hpb : ComputableInPolyTime
        (fun ((n, _), w) => ctBound n w.length + 2)
        (encProd (encProd encUnary encBits) encBits) encUnary := by
      realize_ppt
    simpa only [encUnary_apply, List.length_replicate] using hpb.polyBounded_length
  have _ := hAdv.run_interpret_preprocess_open_of_cons_le
    (input := encProd encUnary encBits) (operationEncoding := encBool)
    (entryEncoding := encSilentOption encBits)
    (handler := fun caller : ℕ × List Bool =>
      strictKexToCIHandler (validMsg caller.1) (seqNonce caller.1) (ctBound caller.1))
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => [])
    (entryBound := fun caller query => ctBound caller.1 query.length + 2)
    (by realize_ppt) hhandler (by realize_ppt) hbound
    (strictKexToCIHandler_cons_step validMsg seqNonce ctBound)
  have _ : ComputableInPolyTime
      (fun (n, pair) => mkSSHForgery seqNonce n pair)
      (encProd encUnary (encProd encBits encUnary))
      (encForgery encBits encBits encBits) := by
    have hct' : ComputableInPolyTime
        (fun ((_, (ct, _)) : ℕ × (List Bool × ℕ)) => ct)
        (encProd encUnary (encProd encBits encUnary)) encBits := by realize_ppt
    have had' : ComputableInPolyTime
        (fun _ : ℕ × (List Bool × ℕ) => ([] : List Bool))
        (encProd encUnary (encProd encBits encUnary)) encBits := by realize_ppt
    have hpair : ComputableInPolyTime
        (fun ((n, (_, j)) : ℕ × (List Bool × ℕ)) => (n, j))
        (encProd encUnary (encProd encBits encUnary)) (encProd encUnary encUnary) := by
      realize_ppt
    have hnonce' : ComputableInPolyTime
        (fun ((n, (_, j)) : ℕ × (List Bool × ℕ)) => seqNonce n j)
        (encProd encUnary (encProd encBits encUnary)) encBits :=
      hseqP.comp hpair
    exact (ComputableInPolyTime.prod hct'
      (ComputableInPolyTime.prod had' hnonce')).of_enc_eq fun ⟨n, ct, j⟩ => by
        simp only [mkSSHForgery, encForgery, encProd_apply, encBits_apply]
        rfl
  realize_ppt [strictKexToCIAdversary]

/-- State coupling between the Strict KEX `sshPrefixTruncGame` state and the composed
`(strictKexToCIHandler log, ciGame IntCtxtState)` state for a fixed key `k`. -/
private def StrictKexCoupled
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (seqNonce : ℕ → List Bool) (k : List Bool)
    (st : SSHPrefixTruncState) (log : List (Option (List Bool)))
    (ciSt : IntCtxtState (List Bool) (List Bool) (List Bool)) : Prop :=
  st.txState.mode = .strictKex ∧
  ciSt.ok = true ∧
  (match st.txState.phase with
   | .preKexInit => log = [] ∧ st.txMsgsRev = [] ∧ ciSt.seen = [] ∧ ciSt.log = []
   | .inInitialKex => log = [none] ∧ st.txMsgsRev = [] ∧ ciSt.seen = [] ∧ ciSt.log = []
   | .postNewKeys =>
     st.txMsgsRev.length ≤ 2 ^ 32 ∧
     st.txState.seq = st.txMsgsRev.length % 2 ^ 32 ∧
     log.length = st.txMsgsRev.length + 2 ∧
     (∀ j, honestCtAt log j =
       (st.txMsgsRev.reverse.mapIdx fun i m => E.encrypt k m [] (seqNonce i))[j]?) ∧
     (∀ j < st.txMsgsRev.length, seqNonce j ∈ ciSt.seen) ∧
     (∀ w ∈ ciSt.seen, ∃ j < st.txMsgsRev.length, w = seqNonce j) ∧
     (∀ f ∈ ciSt.log, ∃ (j : ℕ) (_ : j < st.txMsgsRev.reverse.length),
       f = ⟨E.encrypt k (st.txMsgsRev.reverse[j]) [] (seqNonce j), [], seqNonce j⟩))

private theorem decryptPostNewKeysWordAux_of_prefix
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {seqNonce : ℕ → List Bool} (hCorr : E.Correct) (k : List Bool)
    (ms : List (List Bool)) (hms : ms.length ≤ 2 ^ 32)
    (cs' : List (List Bool))
    (hpre : cs' <+: ms.mapIdx fun i m => E.encrypt k m [] (seqNonce i)) :
    decryptPostNewKeysWordAux E seqNonce k 0 0 cs' = some (ms.take cs'.length) := by
  have haux : ∀ (off : ℕ) (ms' cs'' : List (List Bool)),
      off + ms'.length ≤ 2 ^ 32 →
      cs'' <+: ms'.mapIdx (fun i m => E.encrypt k m [] (seqNonce (off + i))) →
      decryptPostNewKeysWordAux E seqNonce k 0 off cs'' = some (ms'.take cs''.length) := by
    intro off ms' cs'' hbound hpr
    induction cs'' generalizing off ms' with
    | nil => rfl
    | cons c cs'' ih =>
      cases ms' with
      | nil =>
        simp only [List.mapIdx_nil, List.prefix_nil, reduceCtorEq] at hpr
      | cons m ms' =>
        simp only [List.mapIdx_cons, List.cons_prefix_cons, Nat.add_zero] at hpr
        obtain ⟨rfl, htail⟩ := hpr
        have hoffLt : off < 2 ^ 32 := by
          simp only [List.length_cons] at hbound
          omega
        rw [decryptPostNewKeysWordAux, Nat.zero_add, Nat.mod_eq_of_lt hoffLt, hCorr]
        simp only [Option.bind_some]
        have htail' : cs'' <+:
            ms'.mapIdx (fun i m => E.encrypt k m [] (seqNonce ((off + 1) + i))) := by
          have hfn : (fun i m => E.encrypt k m [] (seqNonce ((off + 1) + i))) =
              (fun i m => E.encrypt k m [] (seqNonce (off + (i + 1)))) := by
            funext i m'
            rw [show (off + 1) + i = off + (i + 1) by omega]
          rw [hfn]
          exact htail
        have hbound' : (off + 1) + ms'.length ≤ 2 ^ 32 := by
          simp only [List.length_cons] at hbound
          omega
        rw [ih (off + 1) ms' hbound' htail']
        rfl
  exact haux 0 ms cs' (by omega) (by simpa only [Nat.zero_add] using hpre)

private theorem decryptPostNewKeysWordAux_getElem_isSome
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {seqNonce : ℕ → List Bool} {k : List Bool} {baseSeq : ℕ} :
    ∀ {idx : ℕ} {cs ms : List (List Bool)}
      (_ : decryptPostNewKeysWordAux E seqNonce k baseSeq idx cs = some ms)
      {j : ℕ} (hj : j < cs.length),
      (E.decrypt k cs[j] [] (seqNonce ((baseSeq + (idx + j)) % 2 ^ 32))).isSome = true
  | _, [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | idx, c :: cs, ms, h, 0, _ => by
    simp only [decryptPostNewKeysWordAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨m, hdec, _⟩ := h
    simp only [Nat.add_zero, List.getElem_cons_zero, hdec, Option.isSome_some]
  | idx, c :: cs, ms, h, j + 1, hj => by
    simp only [decryptPostNewKeysWordAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, hrest, _⟩ := h
    have ih := decryptPostNewKeysWordAux_getElem_isSome hrest (Nat.lt_of_succ_lt_succ hj)
    simpa only [List.getElem_cons_succ, show idx + 1 + j = idx + (j + 1) by omega] using ih

private theorem findLogMismatch_eq_findFirstCiphertextMismatch
    {log : List (Option (List Bool))} {honestCs rxCts : List (List Bool)}
    (h : ∀ j, honestCtAt log j = honestCs[j]?) :
    findLogMismatch log rxCts = findFirstCiphertextMismatch honestCs rxCts := by
  simp only [findLogMismatch, findFirstCiphertextMismatch, h]

private theorem strictKexToCI_wins_of_prefixTruncWins
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validNonce : List Bool → Bool} {seqNonce : ℕ → List Bool} {k : List Bool}
    (hCorr : E.Correct)
    (hseqValid : ∀ j < 2 ^ 32, validNonce (seqNonce j) = true)
    (hseqInj : ∀ i j, i < 2 ^ 32 → j < 2 ^ 32 → seqNonce i = seqNonce j → i = j)
    {out : Option PrefixTruncClaim} {st : SSHPrefixTruncState}
    {log : List (Option (List Bool))} {ciSt : IntCtxtState (List Bool) (List Bool) (List Bool)}
    (hcoup : StrictKexCoupled E seqNonce k st log ciSt)
    (hwin : sshPrefixTruncWins .strictKex E seqNonce k out st = true) :
    E.intCtxtWins validNonce k
      (out.bind fun claim =>
        (findLogMismatch log claim.rxCts).map fun p =>
          ⟨p.1, [], seqNonce p.2⟩) ciSt = true := by
  cases out with
  | none => simp [sshPrefixTruncWins] at hwin
  | some claim =>
    simp only [sshPrefixTruncWins] at hwin
    split_ifs at hwin with hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨⟨hphase, hnoNk⟩, hrxLen⟩ := hcond
    cases hrx : runDirection (DirectionState.init .strictKex) (claim.initRx ++ [msgNewKeys]) with
    | none => simp [hrx] at hwin
    | some rxState =>
      simp only [hrx] at hwin
      have hrxZero := strictKex_run_ending_newKeys_seq_zero hnoNk hrx
      subst hrxZero
      cases hdec : decryptPostNewKeysWordAux E seqNonce k 0 0 claim.rxCts with
      | none => simp [hdec] at hwin
      | some rxMsgs =>
        simp only [hdec, decide_eq_true_eq] at hwin
        obtain ⟨_, hok, hph⟩ := hcoup
        simp only [hphase] at hph
        obtain ⟨hmsLen, _, _, hhonest, _, _, hlog⟩ := hph
        set honestCs := st.txMsgsRev.reverse.mapIdx fun i m => E.encrypt k m [] (seqNonce i)
        have hnotPre : ¬ (claim.rxCts <+: honestCs) := by
          intro hpre
          have heq := decryptPostNewKeysWordAux_of_prefix hCorr k st.txMsgsRev.reverse
            (by simpa only [List.length_reverse] using hmsLen) claim.rxCts hpre
          rw [hdec, Option.some.injEq] at heq
          have hlenEq : rxMsgs.length = claim.rxCts.length := by
            have hle : claim.rxCts.length ≤ st.txMsgsRev.reverse.length := by
              have := List.IsPrefix.length_le hpre
              simpa only [honestCs, List.length_mapIdx] using this
            rw [heq, List.length_take, min_eq_left hle]
          rw [hlenEq] at hwin
          exact hwin heq
        have hfindEq : findLogMismatch log claim.rxCts =
            findFirstCiphertextMismatch honestCs claim.rxCts :=
          findLogMismatch_eq_findFirstCiphertextMismatch hhonest
        cases hfind : findFirstCiphertextMismatch honestCs claim.rxCts with
        | none => exact absurd ((findFirstCiphertextMismatch_eq_none_iff _ _).mp hfind) hnotPre
        | some p =>
          rcases p with ⟨c', j⟩
          obtain ⟨hj, hcj, hneAt⟩ := findFirstCiphertextMismatch_eq_some hfind
          have hjLt : j < 2 ^ 32 := lt_trans hj hrxLen
          have hnotIn : Forgery.mk c' [] (seqNonce j) ∉ ciSt.log := by
            intro hmem
            obtain ⟨i, hi, hforg⟩ := hlog _ hmem
            have hseqEq : seqNonce j = seqNonce i := congrArg Forgery.nonce hforg
            have hiLt : i < 2 ^ 32 := lt_of_lt_of_le
              (by simpa only [List.length_reverse] using hi) hmsLen
            have hji : j = i := hseqInj j i hjLt hiLt hseqEq
            subst hji
            have hctEq : c' = E.encrypt k st.txMsgsRev.reverse[j] [] (seqNonce j) :=
              congrArg Forgery.ct hforg
            have hget : honestCs[j]? = some c' := by
              simp only [honestCs, List.getElem?_mapIdx, List.getElem?_eq_getElem hi,
                Option.map_some, hctEq]
            exact hneAt hget
          have hisSome : (E.decrypt k c' [] (seqNonce j)).isSome = true := by
            have h' := decryptPostNewKeysWordAux_getElem_isSome hdec hj
            simpa only [Nat.zero_add, Nat.mod_eq_of_lt hjLt, hcj] using h'
          simp only [Option.bind_some, hfindEq, hfind, Option.map_some, intCtxtWins_some, hok,
            hseqValid j hjLt, decide_eq_true hnotIn, hisSome, Bool.and_self]

private noncomputable def ciWordOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (k : List Bool) :
    Unit × List Bool → StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
  encQueryCodec.functionOracle (m := StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF)
    fun q s => ProbComp.eval (E.intCtxtOracle validMsg validNonce k q s)

private theorem strictKex_handler_step_kex
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validMsg validNonce : List Bool → Bool} {seqNonce : ℕ → List Bool} {ctBound : ℕ → ℕ}
    {k : List Bool} (w : List Bool) (st : SSHPrefixTruncState)
    (log : List (Option (List Bool))) (ciSt : IntCtxtState (List Bool) (List Bool) (List Bool))
    (hcoup : StrictKexCoupled E seqNonce k st log ciSt) :
    ∃ (ans : List Bool) (st' : SSHPrefixTruncState) (log' : List (Option (List Bool)))
        (ciSt' : IntCtxtState (List Bool) (List Bool) (List Bool)),
      ProbComp.eval (sshPrefixTruncOracle E validMsg seqNonce k (false, w) st) =
          PMF.pure (ans, st') ∧
      ProbOracleComp.runWith (ciWordOracle E validMsg validNonce k)
        (strictKexToCIHandler validMsg seqNonce ctBound (false, w) log) ciSt =
          PMF.pure ((ans, log'), ciSt') ∧
      StrictKexCoupled E seqNonce k st' log' ciSt' := by
  obtain ⟨hmode, hok, hph⟩ := hcoup
  cases hphase : st.txState.phase with
  | preKexInit =>
    simp only [hphase] at hph
    obtain ⟨rfl, hrev, hseen, hlog⟩ := hph
    cases hdec : decByte w with
    | none =>
      refine ⟨encBool false, st, [], ciSt, ?_, ?_,
        ⟨hmode, hok, by simp [hphase, hrev, hseen, hlog]⟩⟩
      · simp [sshPrefixTruncOracle, hphase, hdec]
      · simp [strictKexToCIHandler, hdec, runWith_norm]
    | some code =>
      by_cases hki : code = msgKexInit
      · subst hki
        let tx := st.txState
        let st' : SSHPrefixTruncState :=
          { st with txState := { tx with phase := .inInitialKex, seq := seqNext tx.seq } }
        refine ⟨encBool true, st', [none], ciSt, ?_, ?_,
          ⟨hmode, hok, by simp [st', hrev, hseen, hlog]⟩⟩
        · simp [sshPrefixTruncOracle, hphase, hdec, stepDirection, st', tx]
        · simp [strictKexToCIHandler, hdec, runWith_norm]
      · have hbeq : (code == msgKexInit) = false := beq_eq_false_iff_ne.mpr hki
        have hneLeg : (TransportMode.strictKex == TransportMode.legacy) = false := rfl
        refine ⟨encBool false, st, [], ciSt, ?_, ?_,
          ⟨hmode, hok, by simp [hphase, hrev, hseen, hlog]⟩⟩
        · simp [sshPrefixTruncOracle, hphase, hdec, stepDirection, hmode, hbeq, hneLeg]
        · simp [strictKexToCIHandler, hdec, hbeq, runWith_norm]
  | inInitialKex =>
    simp only [hphase] at hph
    obtain ⟨rfl, hrev, hseen, hlog⟩ := hph
    cases hdec : decByte w with
    | none =>
      refine ⟨encBool false, st, [none], ciSt, ?_, ?_,
        ⟨hmode, hok, by simp [hphase, hrev, hseen, hlog]⟩⟩
      · simp [sshPrefixTruncOracle, hphase, hdec]
      · simp [strictKexToCIHandler, hdec, runWith_norm]
    | some code =>
      by_cases hnk : code = msgNewKeys
      · subst hnk
        let tx := st.txState
        let st' : SSHPrefixTruncState :=
          { st with txState := { tx with phase := .postNewKeys, seq := 0 } }
        refine ⟨encBool true, st', [none, none], ciSt, ?_, ?_, ⟨hmode, hok, ?_⟩⟩
        · simp [sshPrefixTruncOracle, hphase, hdec, stepDirection, hmode, st', tx]
        · simp [strictKexToCIHandler, hdec, runWith_norm]
        · simp [st', hrev, hseen, hlog, honestCtAt]
      · have hbeq : (code == msgNewKeys) = false := beq_eq_false_iff_ne.mpr hnk
        by_cases hpay : isInitialKexPayloadMsg code = true
        · let tx := st.txState
          let st' : SSHPrefixTruncState :=
            { st with txState := { tx with seq := seqNext tx.seq } }
          refine ⟨encBool true, st', [none], ciSt, ?_, ?_,
            ⟨hmode, hok, by simp [st', tx, hphase, hrev, hseen, hlog]⟩⟩
          · simp [sshPrefixTruncOracle, hphase, hdec, stepDirection, hbeq, hpay, st', tx]
          · simp [strictKexToCIHandler, hdec, hbeq, hpay, runWith_norm]
        · have hpayF : isInitialKexPayloadMsg code = false := Bool.eq_false_iff.mpr hpay
          have hneLeg : (TransportMode.strictKex == TransportMode.legacy) = false := rfl
          refine ⟨encBool false, st, [none], ciSt, ?_, ?_,
            ⟨hmode, hok, by simp [hphase, hrev, hseen, hlog]⟩⟩
          · simp [sshPrefixTruncOracle, hphase, hdec, stepDirection, hmode, hbeq, hpayF, hneLeg]
          · simp [strictKexToCIHandler, hdec, hbeq, hpayF, runWith_norm]
  | postNewKeys =>
    simp only [hphase] at hph
    obtain ⟨hms, hseq, hlogLen, hhon, hseen1, hseen2, hlog⟩ := hph
    have hne0 : (log.length == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hne1 : (log.length == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    refine ⟨encBool false, st, log, ciSt, ?_, ?_, ?_⟩
    · simp [sshPrefixTruncOracle, hphase]
    · simp [strictKexToCIHandler, hne0, hne1, runWith_norm]
    · refine ⟨hmode, hok, ?_⟩
      rw [hphase]
      exact ⟨hms, hseq, hlogLen, hhon, hseen1, hseen2, hlog⟩

private theorem honestCtAt_cons_some {log : List (Option (List Bool))} {ct : List Bool}
    {ms : List (List Bool)} (hlogLen : log.length = ms.length + 2)
    (hhon : ∀ j, honestCtAt log j = ms[j]?) (j : ℕ) :
    honestCtAt (some ct :: log) j = (ms ++ [ct])[j]? := by
  by_cases hlt : j < ms.length
  · have h1 : j + 2 < (some ct :: log).length := by simp [hlogLen]; omega
    have h2 : j + 2 < log.length := by omega
    have hidx : (some ct :: log).length - 3 - j = (log.length - 3 - j) + 1 := by
      simp only [List.length_cons]
      omega
    have hprev := hhon j
    simp only [honestCtAt, h1, h2, ↓reduceIte, hidx, List.getElem?_cons_succ] at hprev ⊢
    rw [hprev, List.getElem?_append_left hlt]
  · by_cases heq : j = ms.length
    · subst heq
      have h1 : ms.length + 2 < (some ct :: log).length := by simp [hlogLen]
      have hidx : (some ct :: log).length - 3 - ms.length = 0 := by
        simp only [List.length_cons]
        omega
      simp only [honestCtAt, h1, ↓reduceIte, hidx, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_append_right le_rfl, Nat.sub_self]
    · have hgt : ¬ (j + 2 < (some ct :: log).length) := by simp [hlogLen]; omega
      have hge : (ms ++ [ct]).length ≤ j := by simp; omega
      simp only [honestCtAt, hgt, ↓reduceIte, List.getElem?_eq_none hge]

private theorem strictKexCoupled_postNewKeys_step
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {seqNonce : ℕ → List Bool} {k : List Bool} {w : List Bool}
    {st : SSHPrefixTruncState} {log : List (Option (List Bool))}
    {ciSt : IntCtxtState (List Bool) (List Bool) (List Bool)}
    (hmode : st.txState.mode = .strictKex) (hphase : st.txState.phase = .postNewKeys)
    (hlt : st.txMsgsRev.length < 2 ^ 32) (hseqEq : st.txState.seq = st.txMsgsRev.length)
    (hlogLen : log.length = st.txMsgsRev.length + 2)
    (hhon : ∀ j, honestCtAt log j =
      (st.txMsgsRev.reverse.mapIdx fun i m => E.encrypt k m [] (seqNonce i))[j]?)
    (hseen1 : ∀ j < st.txMsgsRev.length, seqNonce j ∈ ciSt.seen)
    (hseen2 : ∀ x ∈ ciSt.seen, ∃ j < st.txMsgsRev.length, x = seqNonce j)
    (hlog : ∀ f ∈ ciSt.log, ∃ (j : ℕ) (_ : j < st.txMsgsRev.reverse.length),
      f = ⟨E.encrypt k st.txMsgsRev.reverse[j] [] (seqNonce j), [], seqNonce j⟩) :
    let idx := st.txMsgsRev.length
    let ct := E.encrypt k w [] (seqNonce idx)
    let tx := st.txState
    StrictKexCoupled E seqNonce k
      { txState := { tx with seq := seqNext tx.seq }, txMsgsRev := w :: st.txMsgsRev }
      (some ct :: log)
      ⟨true, seqNonce idx :: ciSt.seen, ⟨ct, [], seqNonce idx⟩ :: ciSt.log⟩ := by
  intro idx ct tx
  refine ⟨hmode, rfl, ?_⟩
  simp only [tx, hphase, List.length_cons, seqNext, seqMod, hseqEq, hlogLen]
  refine ⟨Nat.succ_le_of_lt hlt, trivial, trivial, ?_, ?_, ?_, ?_⟩
  · intro j
    have hmapLen :
        (st.txMsgsRev.reverse.mapIdx fun i m => E.encrypt k m [] (seqNonce i)).length =
          idx := by simp [idx]
    have hc := honestCtAt_cons_some (ct := ct) (by omega : log.length = _ + 2) hhon j
    simpa only [List.reverse_cons, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil,
      List.length_reverse, Nat.add_zero, Nat.zero_add, idx, ct] using hc
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact List.mem_cons_of_mem _ (hseen1 j hj')
    · exact List.mem_cons_self
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨idx, Nat.lt_succ_self idx, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := hseen2 x hx'
      exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · refine ⟨idx, by simp [idx], ?_⟩
      simp [List.getElem_append_right, idx, ct]
    · obtain ⟨j, hj, rfl⟩ := hlog f hf'
      have hj' : j < (st.txMsgsRev.reverse ++ [w]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      refine ⟨j, by simpa only [List.reverse_cons] using hj', ?_⟩
      simp only [List.reverse_cons, List.getElem_append_left hj]

private theorem strictKex_handler_step_enc
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ProbComp (List Bool)} {validMsg validNonce : List Bool → Bool}
    {seqNonce : ℕ → List Bool} {ctBound : ℕ → ℕ}
    (hseqValid : ∀ j < 2 ^ 32, validNonce (seqNonce j) = true)
    (hseqInj : ∀ i j, i < 2 ^ 32 → j < 2 ^ 32 → seqNonce i = seqNonce j → i = j)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce ctBound)
    {k : List Bool} (hk : k ∈ (ProbComp.eval sampleKey).support)
    (w : List Bool) (st : SSHPrefixTruncState)
    (log : List (Option (List Bool))) (ciSt : IntCtxtState (List Bool) (List Bool) (List Bool))
    (hcoup : StrictKexCoupled E seqNonce k st log ciSt) :
    ∃ (ans : List Bool) (st' : SSHPrefixTruncState) (log' : List (Option (List Bool)))
        (ciSt' : IntCtxtState (List Bool) (List Bool) (List Bool)),
      ProbComp.eval (sshPrefixTruncOracle E validMsg seqNonce k (true, w) st) =
          PMF.pure (ans, st') ∧
      ProbOracleComp.runWith (ciWordOracle E validMsg validNonce k)
        (strictKexToCIHandler validMsg seqNonce ctBound (true, w) log) ciSt =
          PMF.pure ((ans, log'), ciSt') ∧
      StrictKexCoupled E seqNonce k st' log' ciSt' := by
  obtain ⟨hmode, hok, hph⟩ := hcoup
  cases hphase : st.txState.phase with
  | preKexInit =>
    simp only [hphase] at hph
    obtain ⟨rfl, hrev, hseen, hlog⟩ := hph
    refine ⟨[], st, [], ciSt, ?_, ?_, ⟨hmode, hok, by simp [hphase, hrev, hseen, hlog]⟩⟩
    · simp [sshPrefixTruncOracle, hphase]
    · simp [strictKexToCIHandler, runWith_norm]
  | inInitialKex =>
    simp only [hphase] at hph
    obtain ⟨rfl, hrev, hseen, hlog⟩ := hph
    refine ⟨[], st, [none], ciSt, ?_, ?_, ⟨hmode, hok, by simp [hphase, hrev, hseen, hlog]⟩⟩
    · simp [sshPrefixTruncOracle, hphase]
    · simp [strictKexToCIHandler, runWith_norm]
  | postNewKeys =>
    simp only [hphase] at hph
    obtain ⟨hms, hseq, hlogLen, hhon, hseen1, hseen2, hlog⟩ := hph
    have hge2 : 2 ≤ log.length := by omega
    have hsub : log.length - 2 = st.txMsgsRev.length := by omega
    by_cases hvalid : validMsg w = true ∧ st.txMsgsRev.length < 2 ^ 32
    · obtain ⟨hvm, hlt⟩ := hvalid
      set idx := st.txMsgsRev.length
      set ct := E.encrypt k w [] (seqNonce idx)
      have hseqEq : st.txState.seq = idx := by rw [hseq, Nat.mod_eq_of_lt hlt]
      have hfresh : seqNonce idx ∉ ciSt.seen := by
        intro hmem
        obtain ⟨j, hj, heq⟩ := hseen2 _ hmem
        have := hseqInj idx j hlt (lt_trans hj hlt) heq
        omega
      have hqWord : delimit w ++ delimit [] ++ seqNonce idx =
          encEncQuery encBits encBits encBits ⟨w, [], seqNonce idx⟩ := by
        simp only [encEncQuery, List.append_assoc]
        rfl
      have hqDec : encQueryCodec.decodeQuery ((), delimit w ++ delimit [] ++ seqNonce idx) =
          some ⟨w, [], seqNonce idx⟩ := by
        rw [hqWord]
        simp [encQueryCodec]
      have htake : List.take (ctBound w.length + 1) (encSilentOption encBits (some ct)) =
          encSilentOption encBits (some ct) :=
        take_encSilentOption_some_of_le (hct k hk w [] (seqNonce idx) hvm (hseqValid idx hlt))
      have hdecCt : (Decoder.option Decoder.bits).decode (encSilentOption encBits (some ct)) =
          some ct := (Decoder.option Decoder.bits).decode_enc _
      let tx := st.txState
      let st' : SSHPrefixTruncState :=
        { txState := { tx with seq := seqNext tx.seq }, txMsgsRev := w :: st.txMsgsRev }
      let ciSt' : IntCtxtState (List Bool) (List Bool) (List Bool) :=
        ⟨true, seqNonce idx :: ciSt.seen, ⟨ct, [], seqNonce idx⟩ :: ciSt.log⟩
      refine ⟨encSilentOption encBits (some ct), st', some ct :: log, ciSt', ?_, ?_,
        strictKexCoupled_postNewKeys_step hmode hphase hlt hseqEq hlogLen hhon hseen1 hseen2 hlog⟩
      · simp only [sshPrefixTruncOracle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hphase,
          beq_self_eq_true, hvm, hlt, decide_true, Bool.and_self, hseqEq, ProbComp.eval_pure,
          st', tx, idx, ct]
      · simp only [strictKexToCIHandler, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hge2, decide_true, hvm, hsub, hlt, Bool.and_self, Functor.map_map,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ciWordOracle]
        rw [encQueryCodec.functionOracle_stateT_of_some _ hqDec]
        simp only [intCtxtOracle]
        split_ifs with hif
        · simp only [pmf_norm, encQueryCodec, Prod.map_apply, id_eq, htake, hdecCt, ciSt', ct, idx]
        · exact absurd (by simp [hok, hvm, hseqValid idx hlt, hfresh, idx]) hif
    · have hcondF : (validMsg w && decide (st.txMsgsRev.length < 2 ^ 32)) = false := by
        rw [Bool.and_eq_false_iff, Bool.eq_false_iff, decide_eq_false_iff_not]
        exact not_and_or.mp hvalid
      refine ⟨[], st, log, ciSt, ?_, ?_, ?_⟩
      · simp only [sshPrefixTruncOracle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hphase,
          beq_self_eq_true, Bool.true_and, hcondF, ProbComp.eval_pure]
      · simp only [strictKexToCIHandler, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hge2,
          decide_true, Bool.true_and, hsub, hcondF, runWith_norm]
      · refine ⟨hmode, hok, ?_⟩
        rw [hphase]
        exact ⟨hms, hseq, hlogLen, hhon, hseen1, hseen2, hlog⟩

private structure StrictKexCoupledOutcome (α : Type) where
  out : α
  tx : SSHPrefixTruncState
  log : List (Option (List Bool))
  ci : IntCtxtState (List Bool) (List Bool) (List Bool)

private noncomputable def strictKexComposedOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (seqNonce : ℕ → List Bool) (ctBound : ℕ → ℕ)
    (k : List Bool) (q : Bool × List Bool)
    (state : List (Option (List Bool)) × IntCtxtState (List Bool) (List Bool) (List Bool)) :
    PMF (List Bool × List (Option (List Bool)) ×
      IntCtxtState (List Bool) (List Bool) (List Bool)) :=
  (ProbOracleComp.runWith (ciWordOracle E validMsg validNonce k)
    ((strictKexToCIHandler validMsg seqNonce ctBound q).run state.1) state.2).map
    fun ⟨⟨a, b⟩, c⟩ => (a, b, c)

private theorem strictKex_runWith_coupled {α : Type}
    {E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ProbComp (List Bool)} {validMsg validNonce : List Bool → Bool}
    {seqNonce : ℕ → List Bool} {ctBound : ℕ → ℕ}
    (hseqValid : ∀ j < 2 ^ 32, validNonce (seqNonce j) = true)
    (hseqInj : ∀ i j, i < 2 ^ 32 → j < 2 ^ 32 → seqNonce i = seqNonce j → i = j)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce ctBound)
    {k : List Bool} (hk : k ∈ (ProbComp.eval sampleKey).support)
    (prog : FunctionOracleComp Bool α)
    (st : SSHPrefixTruncState) (log : List (Option (List Bool)))
    (ciSt : IntCtxtState (List Bool) (List Bool) (List Bool))
    (hcoup : StrictKexCoupled E seqNonce k st log ciSt) :
    ∃ μ : PMF (StrictKexCoupledOutcome α),
      μ.map (fun t => (t.out, t.tx)) =
        ProbOracleComp.runWith
          (fun q s => ProbComp.eval (sshPrefixTruncOracle E validMsg seqNonce k q s)) prog st ∧
      μ.map (fun t => (t.out, t.log, t.ci)) =
        ProbOracleComp.runWith
          (strictKexComposedOracle E validMsg validNonce seqNonce ctBound k) prog (log, ciSt) ∧
      ∀ t ∈ μ.support, StrictKexCoupled E seqNonce k t.tx t.log t.ci := by
  induction prog generalizing st log ciSt with
  | pure a =>
    refine ⟨PMF.pure ⟨a, st, log, ciSt⟩, by simp [runWith_norm], by simp [runWith_norm], ?_⟩
    intro t ht
    simp only [PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht
    exact hcoup
  | liftBind op cont ih =>
    cases op with
    | inl m =>
      have hbranch (i : Fin (m + 1)) := ih i st log ciSt hcoup
      choose μf hL hR hS using hbranch
      refine ⟨(ProbComp.unifOracle m).bind μf, ?_, ?_, ?_⟩
      · rw [PMF.map_bind]
        change ((ProbComp.unifOracle m).bind _) =
          ((ProbComp.unifOracle m).map (·, st)).bind _
        rw [PMF.bind_map]
        exact congrArg (PMF.bind _) (funext hL)
      · rw [PMF.map_bind]
        change ((ProbComp.unifOracle m).bind _) =
          ((ProbComp.unifOracle m).map (·, (log, ciSt))).bind _
        rw [PMF.bind_map]
        exact congrArg (PMF.bind _) (funext hR)
      · intro t ht
        simp only [PMF.support_bind, Set.mem_iUnion] at ht
        obtain ⟨i, _, hti⟩ := ht
        exact hS i t hti
    | inr req =>
      rcases req with ⟨b, w⟩
      have hstep : ∃ (ans : List Bool) (st' : SSHPrefixTruncState)
          (log' : List (Option (List Bool)))
          (ciSt' : IntCtxtState (List Bool) (List Bool) (List Bool)),
          ProbComp.eval (sshPrefixTruncOracle E validMsg seqNonce k (b, w) st) =
            PMF.pure (ans, st') ∧
          strictKexComposedOracle E validMsg validNonce seqNonce ctBound k (b, w) (log, ciSt) =
            PMF.pure (ans, log', ciSt') ∧
          StrictKexCoupled E seqNonce k st' log' ciSt' := by
        cases b with
        | false =>
          obtain ⟨ans, st', log', ciSt', h1, h2, h3⟩ :=
            strictKex_handler_step_kex (validMsg := validMsg) (validNonce := validNonce)
              (ctBound := ctBound) w st log ciSt hcoup
          refine ⟨ans, st', log', ciSt', h1, ?_, h3⟩
          simp only [strictKexComposedOracle, StateT.run, h2, PMF.pure_map]
        | true =>
          obtain ⟨ans, st', log', ciSt', h1, h2, h3⟩ :=
            strictKex_handler_step_enc hseqValid hseqInj hct hk w st log ciSt hcoup
          refine ⟨ans, st', log', ciSt', h1, ?_, h3⟩
          simp only [strictKexComposedOracle, StateT.run, h2, PMF.pure_map]
      obtain ⟨ans, st', log', ciSt', hO1, hO2, hcoup'⟩ := hstep
      obtain ⟨μ, hL, hR, hS⟩ := ih ans st' log' ciSt' hcoup'
      refine ⟨μ, ?_, ?_, hS⟩
      · change _ = (ProbComp.eval (sshPrefixTruncOracle E validMsg seqNonce k (b, w) st)).bind _
        rw [hO1, PMF.pure_bind]
        exact hL
      · change _ = (strictKexComposedOracle E validMsg validNonce seqNonce ctBound k (b, w)
            (log, ciSt)).bind _
        rw [hO2, PMF.pure_bind]
        exact hR

/-- **Concrete 1-to-1 Strict KEX prefix-truncation immunity bound**:
for every `NonceCipher.Correct` cipher `E`, valid injective sequence-number nonce map `seqNonce`,
ciphertext length bound `ctBound n`, and adaptive adversary `adversary`, the winning probability
in `sshPrefixTruncGame .strictKex` is at most the single-forgery `INT-CTXT` winning probability of
`strictKexToCIAdversary` in `NonceCipher.ciGame`. -/
theorem succProbability_sshPrefixTruncGame_strictKex_le
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (seqNonce : ℕ → ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool (Option PrefixTruncClaim)) (n : ℕ)
    (hCorr : E.Correct)
    (hseqValid : ∀ j < 2 ^ 32, validNonce (seqNonce n j) = true)
    (hseqInj : ∀ i j, i < 2 ^ 32 → j < 2 ^ 32 → seqNonce n i = seqNonce n j → i = j)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctBound n)) :
    Game.succProbability
        (ProbComp.eval (sshPrefixTruncGame .strictKex E sampleKey validMsg (seqNonce n)
          (adversary n []))) ≤
      Game.succProbability
        (ProbComp.eval (E.ciGame sampleKey validMsg validNonce
          (strictKexToCIAdversary (fun _ => validMsg) seqNonce ctBound adversary n []))) := by
  apply Game.succProbability_mono
  rw [eval_sshPrefixTruncGame, ciGame, eval_intCtxtExperiment, strictKexToCIAdversary]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun k hk => ?_
  rw [encQueryCodec.runWith_adapt, ProbOracleComp.runWith_bind]
  have hc0 : StrictKexCoupled E (seqNonce n) k ⟨DirectionState.init .strictKex, []⟩ []
      ⟨true, [], []⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨μ, hL, hR, hS⟩ := strictKex_runWith_coupled hseqValid hseqInj hct hk
    (adversary n []) ⟨DirectionState.init .strictKex, []⟩ [] ⟨true, [], []⟩ hc0
  rw [← hL]
  change _ ≤ ((ProbOracleComp.runWith (ciWordOracle E validMsg validNonce k) _ _).bind _).map _ true
  rw [ProbOracleComp.runWith_run_interpret]
  change _ ≤ (((ProbOracleComp.runWith
      (strictKexComposedOracle E validMsg validNonce (seqNonce n) (ctBound n) k)
      (adversary n []) ([], ⟨true, [], []⟩)).map (fun ⟨a, b, c⟩ => ((a, b), c))).bind _).map _ true
  rw [← hR]
  simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, runWith_norm, PMF.pure_map,
    Function.comp_def]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun t ht => ?_
  by_cases hw : sshPrefixTruncWins .strictKex E (seqNonce n) k t.out t.tx = true
  · have hw' : E.intCtxtWins validNonce k
        (t.out.bind fun a =>
          Option.map (mkSSHForgery seqNonce n) (findLogMismatch t.log a.rxCts)) t.ci = true :=
      strictKexToCI_wins_of_prefixTruncWins hCorr hseqValid hseqInj (hS t ht) hw
    simp only [Function.comp_apply, hw, hw', le_rfl]
  · simp only [Function.comp_apply, Bool.eq_false_iff.mpr hw, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, zero_le]

/-- **Asymptotic Strict KEX prefix-truncation immunity theorem**:
under standard `NonceCipher.CiphertextIntegrity` ([BonehShoup2023], Section 9.5, Attack Game 9.3,
printed p. 379), every `NonceCipher.Correct` cipher family with polynomial-time valid injective
32-bit sequence-number nonces and ciphertext length bound achieves `SSHPrefixTruncSecure .strictKex`
against all uniform strict oracle-PPT adversaries. -/
theorem sshPrefixTruncSecure_strictKex_of_ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {seqNonce : ℕ → ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hCorr : ∀ n, (E n).Correct)
    (hvalidP : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hseqP : ComputableInPolyTime (fun p : ℕ × ℕ => seqNonce p.1 p.2)
      (encProd encUnary encUnary) encBits)
    (hctP : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hseqValid : ∀ n, ∀ j < 2 ^ 32, validNonce n (seqNonce n j) = true)
    (hseqInj : ∀ n i j, i < 2 ^ 32 → j < 2 ^ 32 → seqNonce n i = seqNonce n j → i = j)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hCI : CiphertextIntegrity E sampleKey validMsg validNonce) :
    SSHPrefixTruncSecure .strictKex E sampleKey validMsg seqNonce := by
  refine Game.Indistinguishable.of_negligible_succProbability fun adversary hAdv => ?_
  have hNeg := hCI.negligible
    (strictKexToCIAdversary validMsg seqNonce ctBound adversary)
    (isOraclePPT_strictKexToCIAdversary hvalidP hseqP hctP hAdv)
  refine negligible_of_le hNeg fun n => ?_
  simpa only [strictKexToCIAdversary] using
    succProbability_sshPrefixTruncGame_strictKex_le (E n) (sampleKey n) (validMsg n) (validNonce n)
      seqNonce ctBound adversary n (hCorr n) (hseqValid n) (hseqInj n) (hct n)

end Cslib.Crypto.Protocols.SSH
