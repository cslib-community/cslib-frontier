/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AKE.Session
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Bellare–Rogaway 1993 (BR93) authenticated key exchange definitions and attacks

Defines the active multi-session Bellare–Rogaway 1993 (BR93) authenticated key exchange security
experiment, the unauthenticated ephemeral Diffie–Hellman protocol (`unauthDH`) together with an
explicit 3-query `IsOraclePPT` active MITM adversary achieving exact advantage `1`, and the
two-message signed ephemeral Diffie–Hellman protocol (`signedDH`) with its honest correctness and
`KeyConfirmed` theorem. Re-exported by `CslibFrontier.Crypto.Protocols.AKE.BR93`, which establishes
the concrete and asymptotic BR93 security theorems for `signedDH`.

Mathematical background context: M. Bellare and P. Rogaway, *Entity Authentication and Key
Distribution*, CRYPTO 1993; compare the two-world real-vs-ideal AKE framework of
[BonehShoup2023], §21.9, pp. 885–888.

## Main definitions

* `Cslib.Crypto.Protocols.AKE.TwoPartyAKE`: two-message two-party AKE protocol syntax over a
  `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.AKE.BR93Op`, `Cslib.Crypto.Protocols.AKE.BR93Adversary`,
  `Cslib.Crypto.Protocols.AKE.BR93Slot`, `Cslib.Crypto.Protocols.AKE.BR93State`,
  `Cslib.Crypto.Protocols.AKE.br93Challenger`: active multi-session BR93 oracle challenger.
* `Cslib.Crypto.Protocols.AKE.br93RealGame`, `Cslib.Crypto.Protocols.AKE.br93IdealGame`,
  `Cslib.Crypto.Protocols.AKE.br93Advantage`, `Cslib.Crypto.Protocols.AKE.BR93Secure`: real and
  ideal BR93 games, `ℝ≥0` distinguishing advantage, and asymptotic BR93 security.
* `Cslib.Crypto.Protocols.AKE.unauthDH`, `Cslib.Crypto.Protocols.AKE.unauthDHMitmAdv`:
  unauthenticated ephemeral DH and active MITM distinguisher.
* `Cslib.Crypto.Protocols.AKE.SignedDHAuthPayload`, `Cslib.Crypto.Protocols.AKE.SignedDHWireMsg`,
  `Cslib.Crypto.Protocols.AKE.signedDH`: signed ephemeral Diffie–Hellman protocol.

## Main results

* `Cslib.Crypto.Protocols.AKE.BR93Slot.matchesPartner_iff_arePartners`: connects challenger
  partner matching to `Session.ArePartners`.
* `Cslib.Crypto.Protocols.AKE.unauthDH_correct`,
  `Cslib.Crypto.Protocols.AKE.br93Advantage_unauthDHMitmAdv`,
  `Cslib.Crypto.Protocols.AKE.isOraclePPT_unauthDHMitmAdv`,
  `Cslib.Crypto.Protocols.AKE.not_br93Secure_unauthDH`: honest correctness and exact advantage-`1`
  active MITM break of unauthenticated ephemeral DH.
* `Cslib.Crypto.Protocols.AKE.signedDH_correct`: honest correctness and `KeyConfirmed` agreement
  of `signedDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Protocol syntax and framed wire/request records -/

/-- A two-message two-party authenticated key exchange protocol over a `PrimeOrderGroupFamily`. -/
structure TwoPartyAKE (F : PrimeOrderGroupFamily) where
  /-- Long-term key pair generation `(pk, sk)` at security parameter `n`. -/
  longTermKeyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Initiator (`.left`) first flow: outputs `(ephemeralState, msg1)`. -/
  initFlow : ℕ → (d : F.Desc) → (skA pkA pkB : List Bool) → ProbComp (List Bool × List Bool)
  /-- Responder (`.right`) flow on incoming `msg1`: outputs `(msg2, some key)` when accepting, or
  `(msg2, none)` when rejecting. -/
  respondFlow : ℕ → (d : F.Desc) → (skB pkA pkB msg1 : List Bool) →
    ProbComp (List Bool × Option (List Bool))
  /-- Initiator (`.left`) finish step on incoming `msg2`: returns `some key` when accepting, or
  `none` when rejecting. -/
  finishFlow : ℕ → (d : F.Desc) → (skA pkA pkB ephState msg1 msg2 : List Bool) →
    Option (List Bool)
  /-- Extracts the canonical transcript share from a wire message for partner matching. -/
  flowShare : List Bool → List Bool
  /-- Ideal session key distribution at public group parameters `d`. -/
  idealKey : (d : F.Desc) → PMF (List Bool)

/-- Public system parameters handed to a BR93 adversary: group description and both long-term
public keys. -/
structure BR93Public (F : PrimeOrderGroupFamily) where
  /-- Public prime-order group parameters. -/
  groupParameters : F.Desc
  /-- Initiator (Alice) long-term public key. -/
  pkAlice : List Bool
  /-- Responder (Bob) long-term public key. -/
  pkBob : List Bool

/-- Framing encoding of `BR93Public` via `enc_structure`. -/
enc_structure encBR93Public (F : PrimeOrderGroupFamily) : BR93Public F where
  groupParameters : F.encDesc, pkAlice : encBits, pkBob : encBits

/-- Request payload for `BR93Op.sendFinish`: target initiator session index and incoming second
flow message. -/
@[ext]
structure BR93FinishReq where
  /-- Local index of the initiator session. -/
  sessionIdx : ℕ
  /-- Incoming responder wire message `msg2`. -/
  message : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `BR93FinishReq` (binary `sessionIdx`). -/
dec_structure encBR93FinishReq decBR93FinishReq : BR93FinishReq where
  sessionIdx : Decoder.nat, message : Decoder.bits

/-- Request payload targeting a specific `(role, sessionIdx)` session for `reveal` or `test`. -/
@[ext]
structure BR93SessionRef where
  /-- Role of the targeted session (`.left` initiator or `.right` responder). -/
  role : Role
  /-- Local index of the targeted session. -/
  sessionIdx : ℕ
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `BR93SessionRef` (`encRole` + binary `sessionIdx`). -/
dec_structure encBR93SessionRef decBR93SessionRef : BR93SessionRef where
  role : decRole, sessionIdx : Decoder.nat

/-- Reply payload returned by `BR93Op.sendRespond`: responder wire message and acceptance flag. -/
@[ext]
structure BR93RespondReply where
  /-- Outgoing responder wire message `msg2` (`[]` on rejection). -/
  message : List Bool
  /-- Whether the responder accepted and derived a session key. -/
  accepted : Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `BR93RespondReply`. -/
dec_structure encBR93RespondReply decBR93RespondReply : BR93RespondReply where
  message : Decoder.bits, accepted : Decoder.bool

/-- Oracle operations exposed to an active BR93 adversary. -/
inductive BR93Op where
  /-- Retrieve the encoded public parameters `(d, pkA, pkB)`. -/
  | getParams
  /-- Start a new initiator (Alice) session and obtain its first flow `msg1`. -/
  | sendInit
  /-- Deliver `msg1` to a new responder (Bob) session and obtain `(msg2, accepted)`. -/
  | sendRespond
  /-- Deliver `(sessionIdx, msg2)` to an initiator (Alice) session and obtain `accepted`. -/
  | sendFinish
  /-- Reveal the session key of a finished non-tested, non-partner-of-tested session. -/
  | reveal
  /-- Corrupt a party's long-term secret key (refused once `test` has succeeded). -/
  | corrupt
  /-- Challenge a fresh finished session (once per execution). -/
  | test
  deriving DecidableEq, Repr

instance : FinEnum BR93Op :=
  FinEnum.ofList [.getParams, .sendInit, .sendRespond, .sendFinish, .reveal, .corrupt, .test]
    (by rintro (_ | _ | _ | _ | _ | _ | _) <;> decide)

/-- Active multi-session BR93 adversary taking unary security parameter `n` and empty auxiliary
input `[]`, with oracle access to `BR93Op`. -/
abbrev BR93Adversary : Type := ℕ → List Bool → FunctionOracleComp BR93Op Bool

/-! ### Challenger session slots, state, and partner bridge to `Session.lean` -/

/-- State of one initiator or responder session stored by the BR93 challenger. -/
@[ext]
structure BR93Slot where
  /-- Ephemeral secret state word (e.g., binary exponent `encNat a`). -/
  ephState : List Bool
  /-- First flow wire message (`msg1`). -/
  msg1 : List Bool
  /-- Second flow wire message (`msg2`, `[]` while unfinished). -/
  msg2 : List Bool
  /-- Canonical share extracted from `msg1`. -/
  share1 : List Bool
  /-- Canonical share extracted from `msg2`. -/
  share2 : List Bool
  /-- Execution phase (`.running`, `.aborted`, or `.finished`). -/
  phase : Phase
  /-- Derived session key word (`[]` while unfinished). -/
  sessionKey : List Bool
  /-- Whether this session's key has been revealed. -/
  revealed : Bool
  deriving DecidableEq, Repr

/-- Framing encoding of `BR93Slot` via `enc_structure`. -/
enc_structure encBR93Slot : BR93Slot where
  ephState : encBits, msg1 : encBits, msg2 : encBits,
  share1 : encBits, share2 : encBits, phase : (encFinEnum Phase),
  sessionKey : encBits, revealed : encBool

namespace BR93Slot

/-- Project a challenger slot at index `idx` to a `SessionState` from `Session.lean`. -/
@[expose] def toSessionState (pkA pkB : List Bool) (role : Role) (idx : ℕ) (slot : BR93Slot) :
    SessionState (List Bool) (List Bool) (List Bool) :=
  match role with
  | .left =>
    { handle := ⟨pkA, idx⟩
      peer := pkB
      role := .left
      phase := slot.phase
      sent := [slot.share1]
      received := if slot.phase = .finished then [slot.share2] else []
      sessionKey := if slot.phase = .finished then some slot.sessionKey else none
      confirmed := slot.phase == .finished }
  | .right =>
    { handle := ⟨pkB, idx⟩
      peer := pkA
      role := .right
      phase := slot.phase
      sent := if slot.phase = .finished then [slot.share2] else []
      received := [slot.share1]
      sessionKey := if slot.phase = .finished then some slot.sessionKey else none
      confirmed := slot.phase == .finished }

/-- Boolean partner check between an initiator slot `a` and responder slot `b`: both finished
with identical canonical shares `(share1, share2)`. -/
@[expose] def matchesPartner (a b : BR93Slot) : Bool :=
  a.phase == .finished && b.phase == .finished && a.share1 == b.share1 && a.share2 == b.share2

/-- `BR93Slot.matchesPartner` characterizes `ArePartners` on the projected `SessionState`s. -/
theorem matchesPartner_iff_arePartners (pkA pkB : List Bool) (i j : ℕ) (a b : BR93Slot) :
    a.matchesPartner b = true ↔
      ArePartners (a.toSessionState pkA pkB .left i) (b.toSessionState pkA pkB .right j) := by
  simp only [matchesPartner, Bool.and_eq_true, beq_iff_eq, arePartners_iff, toSessionState,
    matchingConversations_iff, flipRole_right, true_and]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩
    simp [ha, hb, h1, h2]
  · rintro ⟨ha, hb, h1, h2⟩
    simp only [ha, hb, ↓reduceIte, List.cons.injEq, and_true] at h1 h2
    exact ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩

end BR93Slot

/-- Mutable challenger state of the multi-session BR93 experiment. -/
@[ext]
structure BR93State where
  /-- Initiator (Alice) sessions in creation order. -/
  alice : List BR93Slot := []
  /-- Responder (Bob) sessions in creation order. -/
  bob : List BR93Slot := []
  /-- Whether Alice's long-term key was corrupted. -/
  corruptedAlice : Bool := false
  /-- Whether Bob's long-term key was corrupted. -/
  corruptedBob : Bool := false
  /-- Whether a fresh `Test` query has succeeded. -/
  tested : Bool := false
  /-- Role of the tested session (meaningful when `tested = true`). -/
  testRole : Role := .left
  /-- Index of the tested session (meaningful when `tested = true`). -/
  testIdx : ℕ := 0
  deriving DecidableEq, Repr

/-- Framing encoding of `BR93State` via `enc_structure`. -/
enc_structure encBR93State : BR93State where
  alice : (encList encBR93Slot), bob : (encList encBR93Slot),
  corruptedAlice : encBool, corruptedBob : encBool,
  tested : encBool, testRole : encRole, testIdx : encNat

namespace BR93State

/-- Look up the session slot at `(role, idx)`. -/
@[expose] def getSlot (s : BR93State) (role : Role) (idx : ℕ) : Option BR93Slot :=
  if role == .left then s.alice[idx]? else s.bob[idx]?

/-- Update the session slot at `(role, idx)`. -/
@[expose] def setSlot (s : BR93State) (role : Role) (idx : ℕ) (slot : BR93Slot) : BR93State :=
  if role == .left then { s with alice := s.alice.set idx slot }
  else { s with bob := s.bob.set idx slot }

/-- Whether any matching partner of `(role, slot)` has already been revealed. -/
@[expose] def hasPartnerRevealed (s : BR93State) (role : Role) (slot : BR93Slot) : Bool :=
  if role == .left then s.bob.any fun b => slot.matchesPartner b && b.revealed
  else s.alice.any fun a => a.matchesPartner slot && a.revealed

/-- Whether `(role, idx, slot)` is either the tested session itself or a matching partner of it. -/
@[expose] def isTestedOrPartner (s : BR93State) (role : Role) (idx : ℕ) (slot : BR93Slot) : Bool :=
  if !s.tested then false
  else if role == s.testRole then idx == s.testIdx
  else if s.testRole == .left then
    match s.alice[s.testIdx]? with
    | some a => a.matchesPartner slot
    | none => false
  else
    match s.bob[s.testIdx]? with
    | some b => slot.matchesPartner b
    | none => false

/-- Entity authentication check for a finished session `(role, slot)`: initiator sessions require a
matching finished responder; 2-message responder sessions require an originating honest initiator
flow sending `slot.share1`. -/
@[expose] def isAuthenticated (s : BR93State) (role : Role) (slot : BR93Slot) : Bool :=
  if role == .left then s.bob.any fun b => slot.matchesPartner b
  else s.alice.any fun a => a.share1 == slot.share1

end BR93State

/-! ### BR93 challenger, games, advantage, and security predicate -/

/-- Stateful PMF query handler for the BR93 real (`ideal = false`) and ideal (`ideal = true`)
experiments at fixed parameters `(d, pkA, skA, pkB, skB)`. -/
@[expose] noncomputable def br93Challenger {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F) (n : ℕ)
    (d : F.Desc) (pkA skA pkB skB : List Bool) (ideal : Bool) :
    BR93Op × List Bool → StateT BR93State PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .getParams => PMF.pure (encBR93Public F ⟨d, pkA, pkB⟩, s)
    | .sendInit =>
      (ProbComp.eval (P.initFlow n d skA pkA pkB)).map fun res =>
        let slot : BR93Slot :=
          ⟨res.1, res.2, [], P.flowShare res.2, [], .running, [], false⟩
        (res.2, { s with alice := s.alice ++ [slot] })
    | .sendRespond =>
      (ProbComp.eval (P.respondFlow n d skB pkA pkB req)).map fun res =>
        match res.2 with
        | none => (encBR93RespondReply ⟨res.1, false⟩, s)
        | some key =>
          let slot : BR93Slot :=
            ⟨[], req, res.1, P.flowShare req, P.flowShare res.1, .finished, key, false⟩
          (encBR93RespondReply ⟨res.1, true⟩, { s with bob := s.bob ++ [slot] })
    | .sendFinish =>
      let f := decBR93FinishReq.decode req
      match s.alice[f.sessionIdx]? with
      | none => PMF.pure (encBool false, s)
      | some slot =>
        if slot.phase == .running then
          match P.finishFlow n d skA pkA pkB slot.ephState slot.msg1 f.message with
          | none => PMF.pure (encBool false, s)
          | some key =>
            let slot' : BR93Slot :=
              { slot with
                msg2 := f.message
                share2 := P.flowShare f.message
                phase := .finished
                sessionKey := key }
            PMF.pure (encBool true, { s with alice := s.alice.set f.sessionIdx slot' })
        else
          PMF.pure (encBool false, s)
    | .reveal =>
      let r := decBR93SessionRef.decode req
      match s.getSlot r.role r.sessionIdx with
      | none => PMF.pure ([], s)
      | some slot =>
        if slot.phase == .finished && !s.isTestedOrPartner r.role r.sessionIdx slot then
          PMF.pure (slot.sessionKey, s.setSlot r.role r.sessionIdx { slot with revealed := true })
        else
          PMF.pure ([], s)
    | .corrupt =>
      let role := decRole.decode req
      if s.tested then
        PMF.pure ([], s)
      else
        match role with
        | .left => PMF.pure (skA, { s with corruptedAlice := true })
        | .right => PMF.pure (skB, { s with corruptedBob := true })
    | .test =>
      let r := decBR93SessionRef.decode req
      if s.tested || s.corruptedAlice || s.corruptedBob then
        PMF.pure ([], s)
      else
        match s.getSlot r.role r.sessionIdx with
        | none => PMF.pure ([], s)
        | some slot =>
          if slot.phase == .finished && !slot.revealed && !s.hasPartnerRevealed r.role slot then
            let s' : BR93State :=
              { s with tested := true, testRole := r.role, testIdx := r.sessionIdx }
            if !ideal then
              PMF.pure (encSilentOption encBits (some slot.sessionKey), s')
            else if s.isAuthenticated r.role slot then
              (P.idealKey d).map fun k => (encSilentOption encBits (some k), s')
            else
              PMF.pure (encSilentOption encBits none, s')
          else
            PMF.pure ([], s)

/-- Execute `adversary` at security parameter `n` in the BR93 game (`ideal = false` for real,
`ideal = true` for ideal). -/
@[expose] noncomputable def br93Game {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (adversary : BR93Adversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (P.longTermKeyGen n)).bind fun keysA =>
      (ProbComp.eval (P.longTermKeyGen n)).bind fun keysB =>
        (ProbOracleComp.runWith
          (br93Challenger P n d keysA.1 keysA.2 keysB.1 keysB.2 ideal)
          (adversary n []) {}).map Prod.fst

/-- Real-world BR93 AKE security game: a fresh `Test` query receives the real session key. -/
@[expose] noncomputable def br93RealGame {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) (adversary : BR93Adversary) (n : ℕ) : Game :=
  br93Game P setup false adversary n

/-- Ideal-world BR93 AKE security game: an authenticated fresh `Test` query receives an independent
key from `P.idealKey d`, while an unauthenticated acceptance receives `none` (`[]`). -/
@[expose] noncomputable def br93IdealGame {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) (adversary : BR93Adversary) (n : ℕ) : Game :=
  br93Game P setup true adversary n

/-- Distinguishing advantage of `adversary` in the BR93 experiment at parameter `n`, in `ℝ≥0`. -/
@[expose] noncomputable def br93Advantage {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) (adversary : BR93Adversary) (n : ℕ) : ℝ≥0 :=
  Game.advantage (br93RealGame P setup adversary n) (br93IdealGame P setup adversary n)

/-- BR93 security of `P` under group setup `setup`: every uniform strict oracle-PPT adversary has
negligible distinguishing advantage between `br93RealGame` and `br93IdealGame`. -/
@[expose] def BR93Secure {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable (br93RealGame P setup) (br93IdealGame P setup) (IsOraclePPT encBool)

/-! ### Unauthenticated ephemeral Diffie–Hellman and active MITM break (`br93Advantage = 1`) -/

/-- Unauthenticated ephemeral Diffie–Hellman key exchange over a `PrimeOrderGroupFamily`: Alice
sends `a • g`, Bob sends `b • g`, and each derives `(a * b) • g` with no authentication. -/
@[expose] noncomputable def unauthDH (F : PrimeOrderGroupFamily) : TwoPartyAKE F where
  longTermKeyGen _ := pure ([], [])
  initFlow n d _ _ _ := do
    let a ← F.sampleExp n d
    return (encNat a, F.smul (d, a, F.encode d (F.generator d)))
  respondFlow n d _ _ _ msg1 := do
    let b ← F.sampleExp n d
    return (F.smul (d, b, F.encode d (F.generator d)), some (F.smul (d, b, msg1)))
  finishFlow _ d _ _ _ ephState _ msg2 :=
    some (F.smul (d, ofBits ephState, msg2))
  flowShare := id
  idealKey d :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun c => F.encode d (c • F.generator d)

/-- Honest execution of `unauthDH` derives equal keys `F.encode d ((a * b) • g)` and yields
`KeyConfirmed` partnered `SessionState`s. -/
theorem unauthDH_correct (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {eph msg1 msg2 : List Bool} {optKeyB : Option (List Bool)}
    (h1 : (eph, msg1) ∈ (ProbComp.eval ((unauthDH F).initFlow n d [] [] [])).support)
    (h2 : (msg2, optKeyB) ∈ (ProbComp.eval ((unauthDH F).respondFlow n d [] [] [] msg1)).support) :
    ∃ a b : ℕ,
      msg1 = F.encode d ((a : ZMod (F.order d)) • F.generator d) ∧
      msg2 = F.encode d ((b : ZMod (F.order d)) • F.generator d) ∧
      optKeyB = some (F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) •
        F.generator d)) ∧
      (unauthDH F).finishFlow n d [] [] [] eph msg1 msg2 = optKeyB ∧
      KeyConfirmed
        (BR93Slot.toSessionState [] [] .left 0
          ⟨eph, msg1, msg2, msg1, msg2, .finished,
            F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) • F.generator d), false⟩)
        (BR93Slot.toSessionState [] [] .right 0
          ⟨[], msg1, msg2, msg1, msg2, .finished,
            F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) • F.generator d),
            false⟩) := by
  supp_cases h1 [unauthDH] with ⟨a, _, rfl, rfl⟩
  supp_cases h2 [unauthDH] with ⟨b, _, rfl, rfl⟩
  have hof : ofBits (encNat a) = a := Decoder.nat.decode_enc a
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F.smul_encode]
  · simp [F.smul_encode]
  · simp [F.smul_encode, smul_smul, mul_comm]
  · simp only [unauthDH, hof, F.smul_encode, smul_smul, mul_comm]
  · refine ⟨(BR93Slot.matchesPartner_iff_arePartners [] [] 0 0 _ _).mp
      (by simp [BR93Slot.matchesPartner]), rfl, rfl, rfl, rfl⟩

/-- Explicit 3-query active MITM adversary against `unauthDH`: starts initiator session `0`,
injects an unauthenticated forged reply directly into `sendFinish` (with no responder session
present), calls `test` on session `0`, and accepts iff a key is returned (`!reply.isEmpty`). -/
@[expose] def unauthDHMitmAdv : BR93Adversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query (.sendInit, [])
  let _ ← List.take 0 <$> ProbOracleComp.query (.sendFinish, encBR93FinishReq ⟨0, []⟩)
  let reply ← List.take 1 <$> ProbOracleComp.query (.test, encBR93SessionRef ⟨.left, 0⟩)
  return !reply.isEmpty

/-- `unauthDHMitmAdv` is uniform strict oracle-PPT. -/
theorem isOraclePPT_unauthDHMitmAdv : IsOraclePPT encBool unauthDHMitmAdv := by
  realize_ppt [unauthDHMitmAdv]

/-- `unauthDHMitmAdv` makes at most `3` oracle queries on every input. -/
theorem isQueryBounded_unauthDHMitmAdv (n : ℕ) (aux : List Bool) :
    (unauthDHMitmAdv n aux).IsQueryBounded 3 := by
  unfold unauthDHMitmAdv
  rw [bind_map_left, show (3 : ℕ) = 1 + (1 + (1 + 0)) by rfl]
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_
  rw [bind_map_left]
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_
  rw [bind_map_left]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Evaluating `unauthDHMitmAdv` against `unauthDH` yields `PMF.pure true` in `br93RealGame` and
`PMF.pure false` in `br93IdealGame`. -/
theorem eval_br93Game_unauthDHMitmAdv (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (n : ℕ) :
    br93Game (unauthDH F) setup ideal unauthDHMitmAdv n = PMF.pure (!ideal) := by
  simp only [br93Game, unauthDH, unauthDHMitmAdv, ProbComp.eval_pure, PMF.pure_bind]
  rw [← PMF.bind_const (setup n) (PMF.pure (!ideal))]
  refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, pmf_norm, br93Challenger,
    decBR93FinishReq.decode_enc, decBR93SessionRef.decode_enc, BR93State.getSlot,
    BR93State.hasPartnerRevealed, BR93State.isAuthenticated, List.nil_append, Prod.map]
  cases ideal with
  | false =>
    simp [encSilentOption_some, PMF.bind_const]
  | true =>
    simp [encSilentOption_none, PMF.bind_const]

/-- **Exact advantage-`1` active MITM attack on `unauthDH`**: `unauthDHMitmAdv` distinguishes real
and ideal BR93 games of `unauthDH` with advantage `1` at every security parameter `n`. -/
theorem br93Advantage_unauthDHMitmAdv (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (n : ℕ) :
    br93Advantage (unauthDH F) setup unauthDHMitmAdv n = 1 := by
  simp [br93Advantage, br93RealGame, br93IdealGame, eval_br93Game_unauthDHMitmAdv,
    Game.advantage_pure_false, Game.succProbability]

/-- Unauthenticated ephemeral Diffie–Hellman is not BR93-secure for any prime-order group family
and any setup distribution. -/
theorem not_br93Secure_unauthDH (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) :
    ¬ BR93Secure (unauthDH F) setup := by
  intro h
  have hneg := h unauthDHMitmAdv isOraclePPT_unauthDHMitmAdv
  have h1 : ∀ n, Game.advantage (br93RealGame (unauthDH F) setup unauthDHMitmAdv n)
      (br93IdealGame (unauthDH F) setup unauthDHMitmAdv n) = 1 :=
    br93Advantage_unauthDHMitmAdv F setup
  exact not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero (hneg.congr h1)

/-! ### Signed ephemeral Diffie–Hellman (`signedDH`) -/

/-- Domain-separated signed authentication payloads for 2-message signed ephemeral Diffie–Hellman.
Using `enc_inductive` guarantees initiator and responder signed messages are disjoint bit strings
even when `pkA = pkB`. -/
inductive SignedDHAuthPayload where
  /-- Flow 1 payload signed by Alice: `(pkA, pkB, X)`. -/
  | init (pkA pkB shareX : List Bool)
  /-- Flow 2 payload signed by Bob: `(pkA, pkB, X, Y)`. -/
  | respond (pkA pkB shareX shareY : List Bool)
  deriving DecidableEq, Repr

/-- Framing encoding of `SignedDHAuthPayload` via `enc_inductive`. -/
enc_inductive encSignedDHAuthPayload : SignedDHAuthPayload where
  | init : encBits, encBits, encBits
  | respond : encBits, encBits, encBits, encBits

attribute [nolint defsWithUnderscore] encSignedDHAuthPayload_toSum encSignedDHAuthPayload_elim

/-- Wire message of `signedDH`: an encoded group share paired with a signature word. -/
@[ext]
structure SignedDHWireMsg where
  /-- Encoded ephemeral Diffie–Hellman public share. -/
  share : List Bool
  /-- Signature authenticating the share and peer identities. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `SignedDHWireMsg`. -/
dec_structure encSignedDHWireMsg decSignedDHWireMsg : SignedDHWireMsg where
  share : Decoder.bits, sig : Decoder.bits

/-- Two-message signed ephemeral Diffie–Hellman protocol over `F` and `S`: Alice signs
`(.init pkA pkB X)`, Bob verifies and signs `(.respond pkA pkB X Y)`, and both derive
`F.encode d ((a * b) • g)`. -/
@[expose] noncomputable def signedDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) :
    TwoPartyAKE F where
  longTermKeyGen := S.keyGen
  initFlow n d skA pkA pkB := do
    let a ← F.sampleExp n d
    let shareX := F.smul (d, a, F.encode d (F.generator d))
    let sigA ← S.sign skA (encSignedDHAuthPayload (.init pkA pkB shareX))
    return (encNat a, encSignedDHWireMsg ⟨shareX, sigA⟩)
  respondFlow n d skB pkA pkB msg1 :=
    let w := decSignedDHWireMsg.decode msg1
    if encSignedDHWireMsg w == msg1 &&
        S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig then do
      let b ← F.sampleExp n d
      let shareY := F.smul (d, b, F.encode d (F.generator d))
      let sigB ← S.sign skB (encSignedDHAuthPayload (.respond pkA pkB w.share shareY))
      return (encSignedDHWireMsg ⟨shareY, sigB⟩, some (F.smul (d, b, w.share)))
    else
      pure ([], none)
  finishFlow _ d _ pkA pkB ephState msg1 msg2 :=
    let w1 := decSignedDHWireMsg.decode msg1
    let w2 := decSignedDHWireMsg.decode msg2
    if encSignedDHWireMsg w2 == msg2 &&
        S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig then
      some (F.smul (d, ofBits ephState, w2.share))
    else
      none
  flowShare m := (decSignedDHWireMsg.decode m).share
  idealKey d :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun c => F.encode d (c • F.generator d)

/-- Honest execution of `signedDH F S` accepts on both sides, derives equal keys
`F.encode d ((a * b) • g)`, and produces `KeyConfirmed` partnered `SessionState`s. -/
theorem signedDH_correct (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) (n : ℕ)
    (d : F.Desc) {pkA skA pkB skB eph msg1 msg2 : List Bool} {optKeyB : Option (List Bool)}
    (hkA : (pkA, skA) ∈ (ProbComp.eval (S.keyGen n)).support)
    (hkB : (pkB, skB) ∈ (ProbComp.eval (S.keyGen n)).support)
    (h1 : (eph, msg1) ∈ (ProbComp.eval ((signedDH F S).initFlow n d skA pkA pkB)).support)
    (h2 : (msg2, optKeyB) ∈
      (ProbComp.eval ((signedDH F S).respondFlow n d skB pkA pkB msg1)).support) :
    ∃ a b : ℕ,
      (signedDH F S).flowShare msg1 = F.encode d ((a : ZMod (F.order d)) • F.generator d) ∧
      (signedDH F S).flowShare msg2 = F.encode d ((b : ZMod (F.order d)) • F.generator d) ∧
      optKeyB = some (F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) •
        F.generator d)) ∧
      (signedDH F S).finishFlow n d skA pkA pkB eph msg1 msg2 = optKeyB ∧
      KeyConfirmed
        (BR93Slot.toSessionState pkA pkB .left 0
          ⟨eph, msg1, msg2, (signedDH F S).flowShare msg1, (signedDH F S).flowShare msg2,
            .finished,
            F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) • F.generator d), false⟩)
        (BR93Slot.toSessionState pkA pkB .right 0
          ⟨[], msg1, msg2, (signedDH F S).flowShare msg1, (signedDH F S).flowShare msg2,
            .finished,
            F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) • F.generator d),
            false⟩) := by
  supp_cases h1 [signedDH] with ⟨a, _, sigA, hsigA, rfl, rfl⟩
  have hverA : S.verify pkA
      (encSignedDHAuthPayload (.init pkA pkB (F.smul (d, a, F.encode d (F.generator d)))))
      sigA = true :=
    S.verify_sign n pkA skA hkA _ sigA hsigA
  simp only [signedDH, decSignedDHWireMsg.decode_enc, beq_self_eq_true, hverA, Bool.and_self,
    ↓reduceIte] at h2
  supp_cases h2 with ⟨b, _, sigB, hsigB, rfl, rfl⟩
  have hverB : S.verify pkB
      (encSignedDHAuthPayload (.respond pkA pkB
        (F.smul (d, a, F.encode d (F.generator d)))
        (F.smul (d, b, F.encode d (F.generator d))))) sigB = true :=
    S.verify_sign n pkB skB hkB _ sigB hsigB
  have hof : ofBits (encNat a) = a := Decoder.nat.decode_enc a
  simp only [F.smul_encode] at hverB
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [signedDH, decSignedDHWireMsg.decode_enc, F.smul_encode]
  · simp only [signedDH, decSignedDHWireMsg.decode_enc, F.smul_encode]
  · simp only [F.smul_encode, smul_smul, mul_comm]
  · simp only [signedDH, decSignedDHWireMsg.decode_enc, beq_self_eq_true, hof,
      F.smul_encode, hverB, Bool.and_self, ↓reduceIte, smul_smul, mul_comm]
  · refine ⟨(BR93Slot.matchesPartner_iff_arePartners pkA pkB 0 0 _ _).mp ?_, rfl, rfl, rfl, rfl⟩
    simp [BR93Slot.matchesPartner]

end Cslib.Crypto.Protocols.AKE
