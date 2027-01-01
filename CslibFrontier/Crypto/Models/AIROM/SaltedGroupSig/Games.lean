/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Salted Random-Oracle Group Signatures: Security Experiments, Games, and Query Bounds

This module defines the full-key-exposure signer-anonymity and adaptive `q`-query
traceability/unforgeability experiments and `AI-ROM` games for the salted random-oracle Group
Signature scheme of `CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Defs`, together with
query-bound preservation lemmas.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedGroupSigAnonChallenge`,
  `Cslib.Crypto.AIROM.SaltedGroupSigAnonOnline`,
  `Cslib.Crypto.AIROM.SaltedGroupSigAnonAdversary`: full-key-exposure signer-anonymity interface.
* `Cslib.Crypto.AIROM.saltedGroupSigAnonStage2`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonRealBody`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonIdealBody`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonRealExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonIdealExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonHitExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonInvertExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonRealGame`,
  `Cslib.Crypto.AIROM.saltedGroupSigAnonIdealGame`: signer-anonymity experiments and games.
* `Cslib.Crypto.AIROM.SaltedGroupSigTraceReply`,
  `Cslib.Crypto.AIROM.SaltedGroupSigTraceAction`,
  `Cslib.Crypto.AIROM.SaltedGroupSigTraceOnline`,
  `Cslib.Crypto.AIROM.SaltedGroupSigTraceAdversary`: adaptive traceability interface.
* `Cslib.Crypto.AIROM.saltedGroupSigTraceCheckM`,
  `Cslib.Crypto.AIROM.saltedGroupSigTraceLoop`,
  `Cslib.Crypto.AIROM.saltedGroupSigTraceExtractLoop`,
  `Cslib.Crypto.AIROM.saltedGroupSigTraceExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigTraceExtractExperiment`,
  `Cslib.Crypto.AIROM.saltedGroupSigTraceGame`: adaptive traceability experiments and game.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_saltedGroupSigAnonRealExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedGroupSigAnonIdealExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedGroupSigAnonHitExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedGroupSigAnonInvertExperiment`: anonymity query bounds.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedGroupSigTraceExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedGroupSigTraceExtractExperiment`: traceability bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Full-Key-Exposure Signer-Anonymity Interface, Experiments, and Games -/

/-- Challenge tuple `(id0, id1, msg)` submitted by a signer-anonymity adversary. -/
public structure SaltedGroupSigAnonChallenge (M : Type) (kLen : ℕ) where
  /-- Left candidate signer identity. -/
  id₀ : BitString kLen
  /-- Right candidate signer identity. -/
  id₁ : BitString kLen
  /-- Message to be signed anonymously. -/
  msg : M
  deriving DecidableEq

/-- Online two-stage signer-anonymity adversary callback: receives `(a, msk, opk, none)` in
stage 1 (exposing the full manager secret key `msk`, hence all member certificates) and
`(a, msk, opk, some (st, sig))` in stage 2. -/
public abbrev SaltedGroupSigAnonOnline
    (Salt MPK MSK OPK Rnd CTHead M Com Resp State : Type) (kLen : ℕ) : Type :=
  Salt × MSK × OPK × Option (State × SaltedGroupSig CTHead Com Resp kLen) →
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen)
      ((SaltedGroupSigAnonChallenge M kLen × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for full-key-exposure signer-anonymity. -/
public abbrev SaltedGroupSigAnonAdversary
    (Salt MPK MSK OPK Rnd CTHead M Com Resp State : Type) (kLen S : ℕ) : Type :=
  AIROMAdversary (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen) (BitString kLen) S
    (Salt × MSK × OPK × Option (State × SaltedGroupSig CTHead Com Resp kLen))
    ((SaltedGroupSigAnonChallenge M kLen × State) ⊕ Bool)

section SecurityExperiments

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp State : Type}
  [Fintype ComRnd] [Nonempty ComRnd] {kLen : ℕ}

/-- Stage-2 (guess) invocation for signer-anonymity. -/
@[expose] public noncomputable def saltedGroupSigAnonStage2
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (st : State)
    (sig : SaltedGroupSig CTHead Com Resp kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  match ← B (a, msk, opk, some (st, sig)) with
  | .inr b => pure b
  | .inl _ => pure false

/-- Fixed-`(a, msk, opk, r)` real signer-anonymity body signing `ch.msg` as `ch.id_side`. -/
@[expose] public noncomputable def saltedGroupSigAnonRealBody
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (r : Rnd) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  match ← B (a, msk, opk, none) with
  | .inr b => pure b
  | .inl (ch, st) =>
    let id := if side then ch.id₁ else ch.id₀
    let rho ← ProbOracleComp.sample ($ᵗ ComRnd)
    let sig ← saltedGroupSigSignM spec (spec.mpkOf msk) opk a id (spec.issue msk id) r rho ch.msg
    saltedGroupSigAnonStage2 B a msk opk st sig

/-- Fixed-`(a, msk, opk, y)` ideal signer-anonymity body: masks the opener ciphertext with an
independent uniform `u`, runs `spec.simProof` on an independent challenge `c`, and reprograms the
proof challenge coordinate in stage 2 via `overrideHandler`. -/
@[expose] public noncomputable def saltedGroupSigAnonIdealBody
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen)
    (a : Salt) (msk : MSK) (opk : OPK) (y : CTHead) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  match ← B (a, msk, opk, none) with
  | .inr b => pure b
  | .inl (ch, st) =>
    let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
    let ct : OpenerCiphertext CTHead kLen := ⟨y, u⟩
    let c ← ProbOracleComp.sample ($ᵗ BitString kLen)
    let proof ← ProbOracleComp.sample (spec.simProof (spec.mpkOf msk) opk ct ch.msg c)
    let xSig : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen :=
      (a, .sig (spec.mpkOf msk) ct ch.msg proof.1)
    ProbOracleComp.simulate (overrideHandler xSig c)
      (saltedGroupSigAnonStage2 B a msk opk st ⟨ct, proof.1, proof.2⟩)

variable [Fintype Salt] [Nonempty Salt] [Fintype Rnd] [Nonempty Rnd]

/-- Real full-key-exposure signer-anonymity experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedGroupSigAnonRealExperiment
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (side : Bool)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample mskGen
  let osk ← ProbOracleComp.sample oskGen
  let r ← ProbOracleComp.sample ($ᵗ Rnd)
  saltedGroupSigAnonRealBody spec side B a msk (spec.opkOf osk) r

/-- Ideal (identity-blind, HVZK-simulated) signer-anonymity experiment. -/
@[expose] public noncomputable def saltedGroupSigAnonIdealExperiment
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample mskGen
  let osk ← ProbOracleComp.sample oskGen
  let r ← ProbOracleComp.sample ($ᵗ Rnd)
  saltedGroupSigAnonIdealBody spec B a msk (spec.opkOf osk) (spec.encHead (spec.opkOf osk) r)

/-- Blind opener-seed-hitting experiment: runs the ideal anonymity body while logging outer oracle
queries and accepts iff `B` queries `(a, .enc opk r)`. -/
@[expose] public noncomputable def saltedGroupSigAnonHitExperiment
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample mskGen
  let osk ← ProbOracleComp.sample oskGen
  let opk := spec.opkOf osk
  let r ← ProbOracleComp.sample ($ᵗ Rnd)
  let (_, log) ←
    (simulateState logHandler
      (saltedGroupSigAnonIdealBody spec B a msk opk (spec.encHead opk r))).run []
  return log.any fun entry => decide (entry.1 = (a, .enc opk r))

/-- Opener header one-wayness preimage-extraction experiment: given `(opk, y = encHead opk r)`
without `r` or `osk`, runs the ideal anonymity body and checks whether the query log contains any
preimage `r'` with `encHead opk r' = y`. -/
@[expose] public noncomputable def saltedGroupSigAnonInvertExperiment
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample mskGen
  let osk ← ProbOracleComp.sample oskGen
  let opk := spec.opkOf osk
  let r ← ProbOracleComp.sample ($ᵗ Rnd)
  let y := spec.encHead opk r
  let (_, log) ←
    (simulateState logHandler (saltedGroupSigAnonIdealBody spec B a msk opk y)).run []
  return log.any fun entry =>
    match entry.1 with
    | (a', .enc opk' r') => decide (a' = a ∧ opk' = opk ∧ spec.encHead opk r' = y)
    | (_, .sig _ _ _ _) => false

section AnonGames

variable [DecidableEq Salt] [Fintype OPK] [DecidableEq OPK] [DecidableEq Rnd]
  [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
  [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com]

/-- Real `AI-ROM` full-key-exposure signer-anonymity game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedGroupSigAnonRealGame {S : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (side : Bool)
    (A : SaltedGroupSigAnonAdversary Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen S) : Game :=
  airomGame (saltedGroupSigAnonRealExperiment spec mskGen oskGen side) A

/-- Ideal `AI-ROM` signer-anonymity game. -/
@[expose] public noncomputable def saltedGroupSigAnonIdealGame {S : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    (A : SaltedGroupSigAnonAdversary Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen S) : Game :=
  airomGame (saltedGroupSigAnonIdealExperiment spec mskGen oskGen) A

end AnonGames

/-! ### Adaptive Traceability / Unforgeability Interface, Experiments, and Game -/

/-- Reply returned to an adaptive traceability adversary for `.sign` or `.corrupt` queries. -/
public inductive SaltedGroupSigTraceReply (CTHead Com Resp Cert : Type) (kLen : ℕ) where
  /-- Honest signature returned for a `.sign id m` query. -/
  | sign (sig : SaltedGroupSig CTHead Com Resp kLen)
  /-- Manager-issued certificate returned for a `.corrupt id` query. -/
  | corrupt (cert : Cert)

/-- Action returned by an adaptive traceability adversary with private state `State`. -/
public inductive SaltedGroupSigTraceAction (CTHead Com Resp M State : Type) (kLen : ℕ) where
  /-- Adaptively request an honest group signature by member `id` on message `m`. -/
  | sign (id : BitString kLen) (m : M) (st' : State)
  /-- Adaptively corrupt member `id` to receive its certificate `spec.issue msk id`. -/
  | corrupt (id : BitString kLen) (st' : State)
  /-- Output a candidate forged message-signature pair `(mStar, sigStar)`. -/
  | forge (mStar : M) (sigStar : SaltedGroupSig CTHead Com Resp kLen)

/-- Online adversary callback for adaptive traceability (exposing the opener secret key `osk`). -/
public abbrev SaltedGroupSigTraceOnline
    (Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State : Type) (kLen : ℕ) : Type :=
  Salt × MPK × OSK × Option (State × SaltedGroupSigTraceReply CTHead Com Resp Cert kLen) →
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen)
      (SaltedGroupSigTraceAction CTHead Com Resp M State kLen)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive group-signature traceability. -/
public abbrev SaltedGroupSigTraceAdversary
    (Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State : Type) (kLen S : ℕ) : Type :=
  AIROMAdversary (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen) (BitString kLen) S
    (Salt × MPK × OSK × Option (State × SaltedGroupSigTraceReply CTHead Com Resp Cert kLen))
    (SaltedGroupSigTraceAction CTHead Com Resp M State kLen)

/-- Check whether a candidate forgery `(mStar, sigStar)` wins traceability: public verification
succeeds AND either selective opening returns `none` (untraceable valid signature) or it opens to
an uncorrupted member `idStar` for which `(idStar, mStar)` was never signed. -/
@[expose] public noncomputable def saltedGroupSigTraceCheckM [DecidableEq CTHead] [DecidableEq M]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (osk : OSK) (a : Salt)
    (corruptLog : List (BitString kLen)) (signedLog : List (BitString kLen × M))
    (mStar : M) (sigStar : SaltedGroupSig CTHead Com Resp kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  let opk := spec.opkOf osk
  let ok ← saltedGroupSigVerifyM spec mpk opk a mStar sigStar
  if !ok then return false
  else
    let rOpen := spec.decHead osk sigStar.ct.head
    if spec.encHead opk rOpen = sigStar.ct.head then
      let pad ← ProbOracleComp.query (a, .enc opk rOpen)
      let idStar := sigStar.ct.maskedId + pad
      return decide (idStar ∉ corruptLog ∧ (idStar, mStar) ∉ signedLog)
    else return true

/-- Adaptive `r`-query traceability loop supporting `.sign` and `.corrupt` queries against a
fixed `(a, msk, osk)` tuple. -/
@[expose] public noncomputable def saltedGroupSigTraceLoop [DecidableEq CTHead] [DecidableEq M]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State kLen) :
    ℕ → List (BitString kLen) → List (BitString kLen × M) →
      Option (State × SaltedGroupSigTraceReply CTHead Com Resp Cert kLen) →
      ProbOracleComp
        (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool
  | r, corruptLog, signedLog, st => do
    let mpk := spec.mpkOf msk
    let opk := spec.opkOf osk
    match ← B (a, mpk, osk, st) with
    | .forge mStar sigStar =>
      saltedGroupSigTraceCheckM spec mpk osk a corruptLog signedLog mStar sigStar
    | .corrupt id st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        saltedGroupSigTraceLoop spec a msk osk B r'
          (id :: corruptLog) signedLog (some (st', .corrupt (spec.issue msk id)))
    | .sign id m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let rSig ← ProbOracleComp.sample ($ᵗ Rnd)
        let rho ← ProbOracleComp.sample ($ᵗ ComRnd)
        let sig ← saltedGroupSigSignM spec mpk opk a id (spec.issue msk id) rSig rho m
        saltedGroupSigTraceLoop spec a msk osk B r'
          corruptLog ((id, m) :: signedLog) (some (st', .sign sig))

/-- Logged-adversary-query traceability extraction loop: identical to `saltedGroupSigTraceLoop`,
logging only `B`'s own oracle queries and accepting iff `B` wins traceability AND directly queried
the verification coordinate `(a, .sig mpk sigStar.ct mStar sigStar.com)`. -/
@[expose] public noncomputable def saltedGroupSigTraceExtractLoop
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State kLen) :
    ℕ → List (BitString kLen) → List (BitString kLen × M) →
      List (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen × BitString kLen) →
      Option (State × SaltedGroupSigTraceReply CTHead Com Resp Cert kLen) →
      ProbOracleComp
        (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool
  | r, corruptLog, signedLog, advLog, st => do
    let mpk := spec.mpkOf msk
    let opk := spec.opkOf osk
    let (resp, advLog') ← (simulateState logHandler (B (a, mpk, osk, st))).run advLog
    match resp with
    | .forge mStar sigStar =>
      let win ← saltedGroupSigTraceCheckM spec mpk osk a corruptLog signedLog mStar sigStar
      let queried := advLog'.any fun entry =>
        decide (entry.1 = (a, .sig mpk sigStar.ct mStar sigStar.com))
      return win && queried
    | .corrupt id st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        saltedGroupSigTraceExtractLoop spec a msk osk B r'
          (id :: corruptLog) signedLog advLog' (some (st', .corrupt (spec.issue msk id)))
    | .sign id m st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let rSig ← ProbOracleComp.sample ($ᵗ Rnd)
        let rho ← ProbOracleComp.sample ($ᵗ ComRnd)
        let sig ← saltedGroupSigSignM spec mpk opk a id (spec.issue msk id) rSig rho m
        saltedGroupSigTraceExtractLoop spec a msk osk B r'
          corruptLog ((id, m) :: signedLog) advLog' (some (st', .sign sig))

/-- Adaptive `q`-query traceability / unforgeability experiment. -/
@[expose] public noncomputable def saltedGroupSigTraceExperiment
    [DecidableEq CTHead] [DecidableEq M]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (q : ℕ)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample mskGen
  let osk ← ProbOracleComp.sample oskGen
  saltedGroupSigTraceLoop spec a msk osk B q [] [] none

/-- Adaptive `q`-query logged-query traceability extraction experiment. -/
@[expose] public noncomputable def saltedGroupSigTraceExtractExperiment
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (q : ℕ)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State kLen) :
    ProbOracleComp
      (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let msk ← ProbOracleComp.sample mskGen
  let osk ← ProbOracleComp.sample oskGen
  saltedGroupSigTraceExtractLoop spec a msk osk B q [] [] [] none

/-- The `AI-ROM` adaptive `q`-query traceability / unforgeability game. -/
@[expose] public noncomputable def saltedGroupSigTraceGame
    [DecidableEq Salt] [Fintype OPK] [DecidableEq OPK] [DecidableEq Rnd]
    [Fintype MPK] [DecidableEq MPK] [Fintype CTHead] [DecidableEq CTHead]
    [Fintype M] [DecidableEq M] [Fintype Com] [DecidableEq Com] {S : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (q : ℕ)
    (A : SaltedGroupSigTraceAdversary Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State kLen S) :
    Game :=
  airomGame (saltedGroupSigTraceExperiment spec mskGen oskGen q) A

/-! ### Query-Bound Preservation Lemmas -/

omit [Fintype Salt] [Nonempty Salt] [Fintype Rnd] [Nonempty Rnd] in
private theorem isQueryBounded_anonStage2 {T : ℕ}
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (msk : MSK) (opk : OPK) (st : State)
    (sig : SaltedGroupSig CTHead Com Resp kLen) :
    (saltedGroupSigAnonStage2 B a msk opk st sig).IsQueryBounded T :=
  ((hB _).bind (m := 0) fun r => by
    cases r with
    | inl _ => exact OracleComp.IsCostBounded.pure false 0
    | inr b => exact OracleComp.IsCostBounded.pure b 0).mono (by omega)

omit [Fintype Salt] [Nonempty Salt] [Fintype Rnd] [Nonempty Rnd] in
private theorem isQueryBounded_anonIdealBody
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com] {T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (msk : MSK) (opk : OPK) (y : CTHead) :
    (saltedGroupSigAnonIdealBody spec B a msk opk y).IsQueryBounded (2 * T) := by
  refine ((hB (a, msk, opk, none)).bind (m := T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr b => exact OracleComp.IsCostBounded.pure b T
  | inl p =>
    rcases p with ⟨ch, st⟩
    exact ((IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun u =>
      (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun c =>
        (IsQueryBounded.sample (spec.simProof (spec.mpkOf msk) opk ⟨y, u⟩ ch.msg c)).bind
          fun proof =>
            (isQueryBounded_anonStage2 hB a msk opk st ⟨⟨y, u⟩, proof.1, proof.2⟩).simulate
              (isQueryBounded_overrideHandler _ c)).mono (by omega)

/-- `saltedGroupSigAnonRealExperiment` lifts a per-stage `T`-query adversary to `2 * T + 2`
queries. -/
public theorem isQueryBounded_saltedGroupSigAnonRealExperiment {T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK) (side : Bool)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupSigAnonRealExperiment spec mskGen oskGen side B).IsQueryBounded (2 * T + 2) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample mskGen).bind fun msk =>
      (IsQueryBounded.sample oskGen).bind fun osk =>
        (IsQueryBounded.sample ($ᵗ Rnd)).bind fun r =>
          (hB (a, msk, spec.opkOf osk, none)).bind (m := 2 + T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr b => exact OracleComp.IsCostBounded.pure b (2 + T)
  | inl p =>
    rcases p with ⟨ch, st⟩
    exact ((IsQueryBounded.sample ($ᵗ ComRnd)).bind fun rho =>
      (isQueryBounded_saltedGroupSigSignM spec (spec.mpkOf msk) (spec.opkOf osk) a
        (if side then ch.id₁ else ch.id₀) _ r rho ch.msg).bind fun sig =>
          isQueryBounded_anonStage2 hB a msk (spec.opkOf osk) st sig).mono (by omega)

/-- `saltedGroupSigAnonIdealExperiment` lifts a per-stage `T`-query adversary to `2 * T` queries.
-/
public theorem isQueryBounded_saltedGroupSigAnonIdealExperiment
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com] {T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupSigAnonIdealExperiment spec mskGen oskGen B).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample mskGen).bind fun msk =>
      (IsQueryBounded.sample oskGen).bind fun osk =>
        (IsQueryBounded.sample ($ᵗ Rnd)).bind fun r =>
          isQueryBounded_anonIdealBody spec hB a msk (spec.opkOf osk)
            (spec.encHead (spec.opkOf osk) r)).mono (by omega)

/-- `saltedGroupSigAnonHitExperiment` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedGroupSigAnonHitExperiment
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com] {T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupSigAnonHitExperiment spec mskGen oskGen B).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample mskGen).bind fun msk =>
      (IsQueryBounded.sample oskGen).bind fun osk =>
        (IsQueryBounded.sample ($ᵗ Rnd)).bind fun r =>
          (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
            (isQueryBounded_anonIdealBody spec hB a msk (spec.opkOf osk)
              (spec.encHead (spec.opkOf osk) r)) []).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `saltedGroupSigAnonInvertExperiment` lifts a per-stage `T`-query adversary to `2 * T` queries.
-/
public theorem isQueryBounded_saltedGroupSigAnonInvertExperiment
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com] {T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    {B : SaltedGroupSigAnonOnline Salt MPK MSK OPK Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupSigAnonInvertExperiment spec mskGen oskGen B).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample mskGen).bind fun msk =>
      (IsQueryBounded.sample oskGen).bind fun osk =>
        (IsQueryBounded.sample ($ᵗ Rnd)).bind fun r =>
          (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
            (isQueryBounded_anonIdealBody spec hB a msk (spec.opkOf osk)
              (spec.encHead (spec.opkOf osk) r)) []).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)

omit [Fintype Salt] [Nonempty Salt] [Fintype Rnd] [Nonempty Rnd] in
private theorem isQueryBounded_traceCheckM [DecidableEq CTHead] [DecidableEq M]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (osk : OSK) (a : Salt)
    (corruptLog : List (BitString kLen)) (signedLog : List (BitString kLen × M))
    (mStar : M) (sigStar : SaltedGroupSig CTHead Com Resp kLen) :
    (saltedGroupSigTraceCheckM spec mpk osk a corruptLog signedLog mStar sigStar).IsQueryBounded
      2 := by
  unfold saltedGroupSigTraceCheckM
  refine ((isQueryBounded_saltedGroupSigVerifyM spec mpk (spec.opkOf osk) a mStar sigStar).bind
    (m := 1) fun ok => ?_).mono (by omega)
  cases ok with
  | false => exact OracleComp.IsCostBounded.pure false 1
  | true =>
    dsimp only
    by_cases hh : spec.encHead (spec.opkOf osk) (spec.decHead osk sigStar.ct.head) = sigStar.ct.head
    · simp only [hh, ↓reduceIte]
      exact (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · simp only [hh, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure true 1

omit [Fintype Salt] [Nonempty Salt] in
private theorem isQueryBounded_traceLoop [DecidableEq CTHead] [DecidableEq M] {T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    {B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (corruptLog : List (BitString kLen)) (signedLog : List (BitString kLen × M))
      (st : Option (State × SaltedGroupSigTraceReply CTHead Com Resp Cert kLen)),
      (saltedGroupSigTraceLoop spec a msk osk B r corruptLog signedLog st).IsQueryBounded
        ((r + 1) * (T + 2))
  | r, corruptLog, signedLog, st => by
    unfold saltedGroupSigTraceLoop
    refine ((hB _).bind (m := 2 + r * (T + 2)) fun resp => ?_).mono
      (le_of_eq (by ring : T + (2 + r * (T + 2)) = (r + 1) * (T + 2)))
    cases resp with
    | forge mStar sigStar =>
      exact (isQueryBounded_traceCheckM spec (spec.mpkOf msk) osk a corruptLog signedLog
        mStar sigStar).mono (by omega)
    | corrupt id st' =>
      cases r with
      | zero => exact OracleComp.IsCostBounded.pure false _
      | succ r' =>
        exact (isQueryBounded_traceLoop spec a msk osk hB r'
          (id :: corruptLog) signedLog _).mono (by omega)
    | sign id m st' =>
      cases r with
      | zero => exact OracleComp.IsCostBounded.pure false _
      | succ r' =>
        exact ((IsQueryBounded.sample ($ᵗ Rnd)).bind fun rSig =>
          (IsQueryBounded.sample ($ᵗ ComRnd)).bind fun rho =>
            (isQueryBounded_saltedGroupSigSignM spec (spec.mpkOf msk) (spec.opkOf osk) a id
              (spec.issue msk id) rSig rho m).bind fun sig =>
                isQueryBounded_traceLoop spec a msk osk hB r'
                  corruptLog ((id, m) :: signedLog) (some (st', .sign sig))).mono (by omega)

omit [Fintype Salt] [Nonempty Salt] in
private theorem isQueryBounded_traceExtractLoop
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com] {T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    {B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (corruptLog : List (BitString kLen)) (signedLog : List (BitString kLen × M))
      (advLog : List (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen × BitString kLen))
      (st : Option (State × SaltedGroupSigTraceReply CTHead Com Resp Cert kLen)),
      (saltedGroupSigTraceExtractLoop spec a msk osk B r corruptLog signedLog advLog
        st).IsQueryBounded ((r + 1) * (T + 2))
  | r, corruptLog, signedLog, advLog, st => by
    unfold saltedGroupSigTraceExtractLoop
    refine (((simulateState_isQueryBounded logHandler isQueryBounded_logHandler (hB _)
      advLog).mono (by omega : 1 * T ≤ T)).bind (m := 2 + r * (T + 2)) fun res => ?_).mono
      (le_of_eq (by ring : T + (2 + r * (T + 2)) = (r + 1) * (T + 2)))
    rcases res with ⟨resp, advLog'⟩
    cases resp with
    | forge mStar sigStar =>
      exact ((isQueryBounded_traceCheckM spec (spec.mpkOf msk) osk a corruptLog signedLog
        mStar sigStar).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | corrupt id st' =>
      cases r with
      | zero => exact OracleComp.IsCostBounded.pure false _
      | succ r' =>
        exact (isQueryBounded_traceExtractLoop spec a msk osk hB r'
          (id :: corruptLog) signedLog advLog' _).mono (by omega)
    | sign id m st' =>
      cases r with
      | zero => exact OracleComp.IsCostBounded.pure false _
      | succ r' =>
        exact ((IsQueryBounded.sample ($ᵗ Rnd)).bind fun rSig =>
          (IsQueryBounded.sample ($ᵗ ComRnd)).bind fun rho =>
            (isQueryBounded_saltedGroupSigSignM spec (spec.mpkOf msk) (spec.opkOf osk) a id
              (spec.issue msk id) rSig rho m).bind fun sig =>
                isQueryBounded_traceExtractLoop spec a msk osk hB r'
                  corruptLog ((id, m) :: signedLog) advLog' (some (st', .sign sig))).mono (by omega)

/-- `saltedGroupSigTraceExperiment` lifts a per-round `T`-query adversary to
`((q + 1) * (T + 2))` queries. -/
public theorem isQueryBounded_saltedGroupSigTraceExperiment [DecidableEq CTHead] [DecidableEq M]
    {q T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    {B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupSigTraceExperiment spec mskGen oskGen q B).IsQueryBounded ((q + 1) * (T + 2)) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample mskGen).bind fun msk =>
      (IsQueryBounded.sample oskGen).bind fun osk =>
        isQueryBounded_traceLoop spec a msk osk hB q [] [] none).mono (by omega)

/-- `saltedGroupSigTraceExtractExperiment` lifts a per-round `T`-query adversary to
`((q + 1) * (T + 2))` queries. -/
public theorem isQueryBounded_saltedGroupSigTraceExtractExperiment
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com] {q T : ℕ}
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mskGen : ProbComp MSK) (oskGen : ProbComp OSK)
    {B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Cert Rnd CTHead M Com Resp State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedGroupSigTraceExtractExperiment spec mskGen oskGen q B).IsQueryBounded
      ((q + 1) * (T + 2)) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample mskGen).bind fun msk =>
      (IsQueryBounded.sample oskGen).bind fun osk =>
        isQueryBounded_traceExtractLoop spec a msk osk hB q [] [] [] none).mono (by omega)

end SecurityExperiments

end Cslib.Crypto.AIROM
