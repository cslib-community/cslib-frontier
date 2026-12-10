/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig.Scheme
import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Assumption
import CslibFrontier.Crypto.Computational.Kilian.MicaliRaw
import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Scheme
import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQPolyTime
import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Token
import CslibFrontier.Crypto.Protocols.AnonymousToken.RandomTargetPolyTime
import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding

/-!
# Standalone tests for `dec_enc%`, `dec_structure`, and `dec_inductive`

Verifies that `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands`
works standalone (without importing `Crypto.Protocols.UC.PortCodec`) for `dec_enc%`, public and
private `dec_structure`, and `dec_inductive`, and proves universal bit-for-bit encoded-word
preservation (`encoded words unchanged`) for every migrated public cryptographic encoding against
its former right-nested `encProd` / `encSum` layout.
-/

public section

namespace CslibFrontierTests.Computability.DecCommands

open Turing.MultiTapeTM

/-! ### Standalone smoke tests (without `UC.PortCodec`) -/

/-- Sample public record exercising standalone `dec_structure`. -/
structure PublicRec where
  /-- Boolean tag. -/
  flag : Bool
  /-- Optional unary count. -/
  count : Option ℕ
  /-- Trailing raw bitstring. -/
  payload : List Bool
  deriving DecidableEq

/-- Public framing encoding of `PublicRec` declared via standalone `dec_structure`. -/
dec_structure encPublicRec decPublicRec : PublicRec where
  flag : Decoder.bool, count : (Decoder.option Decoder.unary), payload : Decoder.bits

private structure PrivateRec where
  tag : Bool
  body : List Bool
  deriving DecidableEq

private dec_structure encPrivateRec decPrivateRec : PrivateRec where
  tag : Decoder.bool, body : Decoder.bits

/-- Sample inductive type exercising standalone `dec_inductive`. -/
inductive StandaloneMsg where
  /-- Empty ping message. -/
  | ping
  /-- Tagged message carrying a flag and payload word. -/
  | send (urgent : Bool) (body : List Bool)
  /-- Final acknowledgement carrying a unary code. -/
  | ack (code : ℕ)
  deriving DecidableEq

/-- Public sum encoding of `StandaloneMsg` declared via standalone `dec_inductive`. -/
dec_inductive encStandaloneMsg decStandaloneMsg standaloneMsgEquiv : StandaloneMsg where
  | ping
  | send : Decoder.bool, Decoder.bits
  | ack : Decoder.unary

example (r : PublicRec) (p : PrivateRec) (m : StandaloneMsg) :
    (dec_enc% Decoder.bits) = encBits ∧
    (dec_enc% (Decoder.option Decoder.unary)) = encSilentOption encUnary ∧
    (dec_enc% decPublicRec) = encPublicRec ∧
    encPublicRec r =
      encProd encBool (encProd (encSilentOption encUnary) encBits) (r.flag, r.count, r.payload) ∧
    decPublicRec.decode (encPublicRec r) = r ∧
    encPrivateRec p = encProd encBool encBits (p.tag, p.body) ∧
    decPrivateRec.decode (encPrivateRec p) = p ∧
    encStandaloneMsg m =
      encSum encUnit (encSum (encProd encBool encBits) encUnary) (match m with
        | .ping => .inl ()
        | .send u b => .inr (.inl (u, b))
        | .ack c => .inr (.inr c)) ∧
    decStandaloneMsg.decode (encStandaloneMsg m) = m ∧
    encStandaloneMsg_toSum (standaloneMsgEquiv.symm (standaloneMsgEquiv m)) =
      encStandaloneMsg_toSum m :=
  ⟨rfl, rfl, rfl, rfl, decPublicRec.decode_enc r, rfl, decPrivateRec.decode_enc p,
    by cases m <;> rfl, decStandaloneMsg.decode_enc m, by simp⟩

example :
    encPublicRec ⟨true, some 2, [false]⟩ =
      [true, true, false, true, true, true, true, true, true, false, false] ∧
    encPrivateRec ⟨false, [true]⟩ = [true, false, false, true] ∧
    encStandaloneMsg .ping = [false] ∧
    encStandaloneMsg (.send true [false]) = [true, false, true, true, false, false] ∧
    encStandaloneMsg (.ack 2) = [true, true, true, true] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Bit-for-bit wire-layout preservation: `AnonymousToken.UnlinkabilityPolyTime.Encoding` -/

section Unlinkability

open Cslib.Crypto.AnonymousToken.Unlinkability

example (cm : CommitMsg (List Bool) (List Bool))
    (is : IssueStmt (List Bool) (List Bool))
    (ss : SpendStmt (List Bool) (List Bool) (List Bool) (List Bool))
    (iw : IssueWit (List Bool) (List Bool))
    (sw : SpendWit (List Bool) (List Bool) (List Bool))
    (pq : ProofQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    encCommitMsg cm = encProd encBits (encProd encBits encNat) (cm.nf, cm.ctx, cm.bal) ∧
    encIssueStmt is = encProd encBits (encProd encBits encNat) (is.ctx, is.c, is.t) ∧
    encSpendStmt ss =
      encProd encBits (encProd encBits (encProd encBits (encProd encNat encBits)))
        (ss.pk, ss.ctx, ss.nf, ss.d, ss.cPrime) ∧
    encIssueWit iw = encProd encBits encBits (iw.nf, iw.r) ∧
    encSpendWit sw =
      encProd encNat (encProd encBits (encProd encNat (encProd encBits
        (encProd encBits (encProd encNat encBits)))))
        (sw.t, sw.r, sw.x, sw.s, sw.nfPrime, sw.tPrime, sw.rPrime) ∧
    encProofQuery pq = encProd encProofStatement encProofWitness (pq.stmt, pq.wit) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (io : InitOutput (List Bool) (List Bool) (List Bool))
    (ir : IssueResp (List Bool) (List Bool))
    (pc : PreSpendChoice (List Bool))
    (sr : SpendResp (List Bool) (List Bool))
    (cc : ChallengeChoice (List Bool))
    (sn : SimNote (List Bool)) :
    encInitOutput io =
      encProd encBits (encProd encBits (encProd encNat (encProd encNat encBits)))
        (io.pk, io.ctx, io.t0, io.t1, io.st) ∧
    encIssueResp ir = encProd encBits (encProd encBits encBits) (ir.s0, ir.s1, ir.st) ∧
    encPreSpendChoice pc = encProd encBool (encProd encNat encBits) (pc.client, pc.debit, pc.st) ∧
    encSpendResp sr = encProd encNat (encProd encBits encBits) (sr.refund, sr.sig, sr.st) ∧
    encChallengeChoice cc = encProd encNat encBits (cc.debit, cc.st) ∧
    encSimNote sn = encProd encBits (encProd encNat encNat) (sn.nf, sn.bal, sn.ref) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (c0 : WordContIssue0) (c1 : WordContIssue1) (cp : WordContPre) (cc : WordContChal)
    (cont : WordSimContinuation) (hs : WordUnlinkHidingState) (pr : WordPauseResult) :
    encWordContIssue0 c0 =
      encProd encBool (encProd encBits (encProd encBits (encProd encNat
        (encProd encNat (encProd encBits encBits)))))
        (c0.b, c0.pk, c0.ctx, c0.t0, c0.t1, c0.st, c0.nf0) ∧
    encWordContIssue1 c1 =
      encProd encBool (encProd encBits (encProd encBits (encProd encNat (encProd encNat
        (encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits))))))))
        (c1.b, c1.pk, c1.ctx, c1.t0, c1.t1, c1.st, c1.nf0, c1.c0, c1.pi0, c1.nf1) ∧
    encWordContPre cp =
      encProd encBool (encProd encBits (encProd encBits (encProd encSimNote (encProd encSimNote
        (encProd encBool (encProd encNat (encProd encBits (encProd encBits
          (encProd encNat encUnary)))))))))
        (cp.b, cp.pk, cp.ctx, cp.note0, cp.note1, cp.cClient, cp.d, cp.st, cp.nfPrime,
          cp.tPrime, cp.i) ∧
    encWordContChal cc =
      encProd encBits (encProd encBits (encProd encSimNote (encProd encNat (encProd encNat
        (encProd encBits (encProd encNat (encProd encBits (encProd encNat encUnary))))))))
        (cc.pk, cc.ctx, cc.noteAct, cc.balOther, cc.refOther, cc.st, cc.d, cc.nfPrime,
          cc.tPrime, cc.j) ∧
    encWordSimContinuation cont =
      encSum encWordContIssue0 (encSum encWordContIssue1
        (encSum encWordContPre (encSum encWordContChal encBool)))
        (match cont with
        | .issue0 v => .inl v
        | .issue1 v => .inr (.inl v)
        | .pre v => .inr (.inr (.inl v))
        | .chal v => .inr (.inr (.inr (.inl v)))
        | .done r => .inr (.inr (.inr (.inr r)))) ∧
    encWordUnlinkHidingState hs =
      encProd encBits (encProd encBits (encProd encBool (encProd encUnary encWordSimContinuation)))
        (hs.ck, hs.dummyNf, hs.b, hs.hop, hs.cont) ∧
    encWordPauseResult pr =
      encProd encCommitMsg (encProd encCommitMsg encWordSimContinuation)
        (pr.msgReal, pr.msgDummy, pr.cont) :=
  ⟨rfl, rfl, rfl, rfl, by cases cont <;> rfl, rfl, rfl⟩

end Unlinkability

/-! ### Bit-for-bit wire-layout preservation: remaining migrated public Crypto structures -/

example (c : Cslib.Crypto.AnonymousToken.ACTMQ.WordClawClaim)
    (ti : Cslib.Crypto.AnonymousToken.WordTargetsInput)
    (req : Cslib.Crypto.AnonymousToken.WordROMTokenRequest)
    (ws : Cslib.Crypto.CamenischLysyanskayaSig.WordSig)
    (pbs : Cslib.Crypto.PrimeOrderGroupFamily.PbsSignatureWord)
    (mp : Cslib.Crypto.MicaliProof)
    (dq : Cslib.Crypto.DDHOracleQuery) :
    Cslib.Crypto.AnonymousToken.ACTMQ.encWordClawClaim c =
      encProd encBits (encProd encBits encBits) (c.message, c.opening, c.preimage) ∧
    Cslib.Crypto.AnonymousToken.encWordTargetsInput ti =
      encProd encBits (encList encBits) (ti.pk, ti.targets) ∧
    Cslib.Crypto.AnonymousToken.encWordROMTokenRequest req =
      encProd encBits (encProd encBits Cslib.Crypto.AnonymousToken.encWordVOLEITHProof)
        (req.message, req.target, req.proof) ∧
    Cslib.Crypto.CamenischLysyanskayaSig.encWordSig ws =
      encProd encBits (encProd encBits encBits) (ws.a, ws.b, ws.c) ∧
    Cslib.Crypto.PrimeOrderGroupFamily.encPbsSignatureWord pbs =
      encProd encBits (encProd encBits (encProd encBits encBits))
        (pbs.rho, pbs.omega, pbs.sigma, pbs.delta) ∧
    Cslib.Crypto.encMicaliProof mp =
      encProd encBits Cslib.Crypto.encKilianResponse (mp.root, mp.response) ∧
    Cslib.Crypto.encDDHOracleQuery dq = encProd encBits encBits (dq.base, dq.target) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.Computability.DecCommands

end
