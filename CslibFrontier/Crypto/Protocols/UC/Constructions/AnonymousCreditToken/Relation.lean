/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQ
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK

/-!
# VOLE-ACT Protocol Configuration, Canonical Wire Codecs, and `fnizk` Relation

This module bridges the standalone VOLE-ACT specifications in
`CslibFrontier/Crypto/Protocols/AnonymousToken/` (`Unlinkability`, `UnlinkabilityPolyTime`,
`Conservation`, `ACTMQ`) to the UC ideal functionalities
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannel.lean` (`fanon`),
`CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean` (`fnizk`), and
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean` (`fact`),
tracking `#8377` and `#6043`:

1. **Configuration (`VOLEACTConfig`):** bundles a word-level opening commitment
   `WordOpeningCommitment`, an issuer `WordSignatureScheme`, a client nullifier sampler, and the
   `(V4)` credit, context, `fnizk`, and `fanon` length bounds.
2. **Canonical wire encodings (`IssueReqWire`, `encActNIZKStmt`, `SpendReqWire`,
   `encSpendReqWire`, `encSpendRepWire`):** reuses `Conservation.wordTag` from
   `CslibFrontier/Crypto/Protocols/AnonymousToken/PolyTime.lean` together with `encCommitMsg`,
   `encProofStatement`, `proofStatementDecoder`, `encProofWitness`, and `proofWitnessDecoder` from
   `CslibFrontier/Crypto/Protocols/AnonymousToken/UnlinkabilityPolyTime/Encoding.lean`, and defines
   named issuance wire records and client-identity-free anonymous spend request/reply payloads.
3. **Canonical `fnizk` relation (`actNIZKRel`) and extracted-accounting bridges:** wraps
   `Unlinkability.validStatement` (`(V1)`–`(V4)` plus positive issuance range `0 < T < maxCredit`)
   with canonical-encoding round-trip checks, and proves that every accepted `actNIZKRel` issuance
   witness — and every accepted spend witness given an in-range issuer refund
   `refund < cfg.maxCredit κ` — decodes directly into a `Conservation.Request` satisfying both
   `Conservation.acceptLocal` and `ACTMQ.requestInRange`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTConfig`: protocol instantiation bundle.
* `Cslib.Crypto.Protocols.UC.VOLEACT.actCom`, `Cslib.Crypto.Protocols.UC.VOLEACT.actAnonReqDom`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actAnonRepDom`: commitment evaluation and `fanon` domains.
* `Cslib.Crypto.Protocols.UC.VOLEACT.IssueReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.encActNIZKStmt`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKStmtDecoder`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.SpendReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.encSpendReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.spendReqWireDecoder`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.encSpendRepWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.spendRepWireDecoder`: canonical wire records and codecs.
* `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel`: canonical `fnizk` statement-witness relation.

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel_eq_true_iff`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel_issue_iff`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel_spend_iff`: exact relation characterizations.
* `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel_issue_to_conservation`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel_spend_to_conservation`: bridge from accepted
  `fnizk` witnesses to `Conservation.acceptLocal` and `ACTMQ.requestInRange`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#parameters`, `#tag`, `#issuance`,
  `#spending`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid functionalities.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### Protocol configuration and canonical wire codecs -/

/-- Configuration bundle for the VOLE-ACT protocol machine over embedded `fanon` and composed
`fnizk`. -/
structure VOLEACTConfig : Type where
  /-- Deterministic-evaluation word opening commitment (`Com(nf, ctx, t, r)`). -/
  com : WordOpeningCommitment
  /-- Issuer certification signature scheme (`S.keyGen`, `S.sign`, `S.verify`). -/
  sig : WordSignatureScheme
  /-- Client fresh nullifier sampler at security parameter `κ`. -/
  nullifierSample : ℕ → ProbComp (List Bool)
  /-- Strict `(V4)` credit, debit, and refund upper bound `< maxCredit κ`. -/
  maxCredit : ℕ → ℕ
  /-- Maximum application context length `≤ ctxBound κ`. -/
  ctxBound : ℕ → ℕ
  /-- Maximum `fnizk` statement word length. -/
  stmtBound : ℕ → ℕ
  /-- Maximum `fnizk` witness word length. -/
  witBound : ℕ → ℕ
  /-- Maximum `fnizk` proof word length. -/
  proofBound : ℕ → ℕ
  /-- Maximum `fanon` anonymous spend request payload length. -/
  anonReqBound : ℕ → ℕ
  /-- Maximum `fanon` anonymous spend reply payload length. -/
  anonRepBound : ℕ → ℕ

/-- Commitment evaluation `Com(nf, ctx, bal, r)` under `(κ, ck)` matching
`WordOpeningCommitment.openingCommitment`. -/
@[expose] def actCom (cfg : VOLEACTConfig) (κ : ℕ) (ck nf ctx : List Bool) (bal : ℕ)
    (r : List Bool) : List Bool :=
  cfg.com.eval κ ck (encCommitMsg ⟨nf, ctx, bal⟩) r

/-- Request domain predicate for `fanon`: payload bit-length at most `cfg.anonReqBound κ`. -/
@[expose] def actAnonReqDom (cfg : VOLEACTConfig) (κ : ℕ) (w : List Bool) : Bool :=
  decide (w.length ≤ cfg.anonReqBound κ)

/-- Reply domain predicate for `fanon`: payload bit-length at most `cfg.anonRepBound κ`. -/
@[expose] def actAnonRepDom (cfg : VOLEACTConfig) (κ : ℕ) (w : List Bool) : Bool :=
  decide (w.length ≤ cfg.anonRepBound κ)

/-- Named issuance request wire payload transmitted from client `i ≠ 0` to issuer `0`. -/
structure IssueReqWire (n : ℕ) : Type where
  /-- Requesting client index (`client ≠ 0`). -/
  client : Fin (n + 1)
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Positive credit amount `amt`. -/
  amt : ℕ
  /-- Client commitment `com`. -/
  com : List Bool
  /-- `fnizk` issuance proof `π`. -/
  proof : List Bool
  deriving DecidableEq, Repr

/-- Canonical word encoding of an `fnizk` statement `(ck, stmt)`, pairing the session commitment
key `ck` with `Unlinkability.encProofStatement`. -/
abbrev encActNIZKStmt :
    (List Bool × ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)) ↪ List Bool :=
  encProd encBits encProofStatement

/-- Total decoder for `encActNIZKStmt`. -/
@[expose] def actNIZKStmtDecoder : Decoder encActNIZKStmt :=
  Decoder.pair Decoder.bits proofStatementDecoder

/-- Client-identity-free anonymous spend request payload transmitted over `fanon`. -/
structure SpendReqWire : Type where
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Revealed nullifier `nf` of the spent token. -/
  nf : List Bool
  /-- Public debit amount `d`. -/
  debit : ℕ
  /-- Commitment `c'` to the fresh change token. -/
  changeCom : List Bool
  /-- `fnizk` spend proof `π`. -/
  proof : List Bool
  deriving DecidableEq, Repr

/-- Binary wire encoding of `SpendReqWire`. -/
enc_structure encSpendReqWire : SpendReqWire where
  ctx : encBits, nf : encBits, debit : encNat, changeCom : encBits, proof : encBits

/-- Total decoder for `encSpendReqWire`. -/
@[expose] def spendReqWireDecoder : Decoder encSpendReqWire :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits Decoder.bits)))).map
    (fun (ctx, nf, debit, changeCom, proof) => ⟨ctx, nf, debit, changeCom, proof⟩)
    (fun w => (w.ctx, w.nf, w.debit, w.changeCom, w.proof))
    (fun _ => rfl)
    (fun (ctx, nf, debit, changeCom, proof) =>
      (encSpendReqWire_apply ⟨ctx, nf, debit, changeCom, proof⟩).symm)

/-- Binary wire encoding of an anonymous spend reply (`none` = rejected, `some (refund, sig)` =
accepted with issuer refund and certification signature). -/
abbrev encSpendRepWire : Option (ℕ × List Bool) ↪ List Bool :=
  encSilentOption (encProd encNat encBits)

/-- Total decoder for `encSpendRepWire`. -/
@[expose] def spendRepWireDecoder : Decoder encSpendRepWire :=
  Decoder.option (Decoder.pair Decoder.nat Decoder.bits)

/-! ### Canonical `fnizk` relation -/

/-- Canonical boolean `fnizk` relation for VOLE-ACT issuance and spend proofs: checks that
`stmtWord` and `witWord` are canonical encodings of `(ck, stmt)` and `wit`, and that
`Unlinkability.validStatement` holds (`(V1)`–`(V4)` plus positive issuance range
`0 < T < cfg.maxCredit κ`) under `Conservation.wordTag`. -/
@[expose] def actNIZKRel (cfg : VOLEACTConfig) (κ : ℕ) (stmtWord witWord : List Bool) : Bool :=
  let p := actNIZKStmtDecoder.decode stmtWord
  let wit := proofWitnessDecoder.decode witWord
  decide (encActNIZKStmt p = stmtWord ∧ encProofWitness wit = witWord) &&
    Unlinkability.validStatement (cfg.com.openingCommitment κ)
      Conservation.wordTag (cfg.sig.toScheme κ) (cfg.maxCredit κ) p.1 p.2 wit

/-! ### Relation characterizations and extracted-accounting bridges -/

/-- Exact characterization of `actNIZKRel`: acceptance holds iff `stmtWord` and `witWord` are
canonical encodings of `(ck, stmt)` and `wit` satisfying `Unlinkability.validStatement`. -/
theorem actNIZKRel_eq_true_iff (cfg : VOLEACTConfig) (κ : ℕ) (stmtWord witWord : List Bool) :
    actNIZKRel cfg κ stmtWord witWord = true ↔
      ∃ ck stmt wit,
        stmtWord = encActNIZKStmt (ck, stmt) ∧
        witWord = encProofWitness wit ∧
        Unlinkability.validStatement (cfg.com.openingCommitment κ)
          Conservation.wordTag (cfg.sig.toScheme κ) (cfg.maxCredit κ) ck stmt wit = true := by
  constructor
  · intro h
    simp only [actNIZKRel, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hs, hw⟩, hval⟩
    exact ⟨(actNIZKStmtDecoder.decode stmtWord).1, (actNIZKStmtDecoder.decode stmtWord).2,
      proofWitnessDecoder.decode witWord, hs.symm, hw.symm, hval⟩
  · rintro ⟨ck, stmt, wit, rfl, rfl, hval⟩
    simp only [actNIZKRel, actNIZKStmtDecoder.decode_enc, proofWitnessDecoder.decode_enc,
      and_self, decide_true, Bool.true_and, hval]

/-- Exact characterization of `actNIZKRel` on an encoded issuance statement and witness. -/
theorem actNIZKRel_issue_iff (cfg : VOLEACTConfig) (κ : ℕ) (ck ctx c nf r : List Bool) (amt : ℕ) :
    actNIZKRel cfg κ (encActNIZKStmt (ck, .issue ⟨ctx, c, amt⟩))
        (encProofWitness (.issue ⟨nf, r⟩)) = true ↔
      0 < amt ∧ amt < cfg.maxCredit κ ∧ actCom cfg κ ck nf ctx amt r = c := by
  simp only [actNIZKRel, actNIZKStmtDecoder.decode_enc, proofWitnessDecoder.decode_enc,
    and_self, decide_true, Bool.true_and, Unlinkability.validStatement,
    WordOpeningCommitment.openingCommitment, actCom, decide_eq_true_eq]

/-- Exact characterization of `actNIZKRel` on an encoded spend statement and witness
(`(V1)`–`(V4)`). -/
theorem actNIZKRel_spend_iff (cfg : VOLEACTConfig) (κ : ℕ)
    (ck pk ctx nf cPrime : List Bool) (debit : ℕ)
    (w : SpendWit (List Bool) (List Bool) (List Bool)) :
    actNIZKRel cfg κ (encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, cPrime⟩))
        (encProofWitness (.spend w)) = true ↔
      cfg.sig.verify pk (Conservation.wordTag (actCom cfg κ ck nf ctx w.t w.r) w.x) w.s = true ∧
      actCom cfg κ ck w.nfPrime ctx w.tPrime w.rPrime = cPrime ∧
      debit ≤ w.t + w.x ∧ w.tPrime = w.t + w.x - debit ∧
      w.t < cfg.maxCredit κ ∧ w.x < cfg.maxCredit κ ∧
      w.tPrime < cfg.maxCredit κ ∧ debit < cfg.maxCredit κ := by
  simp only [actNIZKRel, actNIZKStmtDecoder.decode_enc, proofWitnessDecoder.decode_enc,
    and_self, decide_true, Bool.true_and, Unlinkability.validStatement,
    WordOpeningCommitment.openingCommitment, WordSignatureScheme.toScheme_verify, actCom,
    Bool.and_eq_true, decide_eq_true_eq]

/-- Every accepted `actNIZKRel` issuance witness decodes into a `Conservation.IssueRequest`
satisfying both `Conservation.acceptLocal` (for any key `pk`) and `ACTMQ.requestInRange`. -/
theorem actNIZKRel_issue_to_conservation (cfg : VOLEACTConfig) (κ : ℕ)
    (ck pk ctx c nf r : List Bool) (amt : ℕ)
    (h : actNIZKRel cfg κ (encActNIZKStmt (ck, .issue ⟨ctx, c, amt⟩))
      (encProofWitness (.issue ⟨nf, r⟩)) = true) :
    let req : Conservation.IssueRequest (List Bool) (List Bool) (List Bool) (List Bool) :=
      { ctx, amount := amt, commitment := c, nullifier := nf, opening := r }
    Conservation.acceptLocal (actCom cfg κ ck) Conservation.wordTag (cfg.sig.toScheme κ) pk
        (.issue req) = true ∧
      ACTMQ.requestInRange (Sig := List Bool) (cfg.maxCredit κ) (.issue req) = true := by
  obtain ⟨hpos, hlt, hcom⟩ := (actNIZKRel_issue_iff cfg κ ck ctx c nf r amt).mp h
  refine ⟨?_, ?_⟩
  · simp only [Conservation.acceptLocal, hcom, decide_true]
  · simp only [ACTMQ.requestInRange, decide_eq_true_eq]
    exact ⟨hlt, by omega⟩

/-- Every accepted `actNIZKRel` spend witness (with issuer-chosen `refund < cfg.maxCredit κ`)
decodes into a `Conservation.SpendRequest` satisfying both `Conservation.acceptLocal` and
`ACTMQ.requestInRange`. -/
theorem actNIZKRel_spend_to_conservation (cfg : VOLEACTConfig) (κ : ℕ)
    (ck pk ctx nf cPrime : List Bool) (debit refund : ℕ)
    (w : SpendWit (List Bool) (List Bool) (List Bool))
    (h : actNIZKRel cfg κ (encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, cPrime⟩))
      (encProofWitness (.spend w)) = true)
    (href : refund < cfg.maxCredit κ) :
    let req : Conservation.SpendRequest (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool) :=
      { ctx, nullifier := nf, debit, refund, changeCommitment := cPrime,
        oldCredit := w.t, oldOpening := w.r, oldRefund := w.x, signature := w.s,
        newNullifier := w.nfPrime, newCredit := w.tPrime, newOpening := w.rPrime }
    Conservation.acceptLocal (actCom cfg κ ck) Conservation.wordTag (cfg.sig.toScheme κ) pk
        (.spend req) = true ∧
      ACTMQ.requestInRange (cfg.maxCredit κ) (.spend req) = true := by
  obtain ⟨hsig, hnew, hle, ht', hwt, hwx, hwt', hd⟩ :=
    (actNIZKRel_spend_iff cfg κ ck pk ctx nf cPrime debit w).mp h
  refine ⟨?_, ?_⟩
  · simp only [Conservation.acceptLocal, Conservation.SpendRequest.inputNote, Credit.target,
      WordSignatureScheme.toScheme_verify, hsig, hnew, decide_true, Bool.true_and,
      decide_eq_true_eq]
    omega
  · simp only [ACTMQ.requestInRange, decide_eq_true_eq]
    exact ⟨hwt, hwx, hwt', href, hd⟩

end Cslib.Crypto.Protocols.UC.VOLEACT
