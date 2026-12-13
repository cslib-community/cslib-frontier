/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimCodec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.RealizePPT

/-!
# Step-Level Oracle-PPT Certificates for `sigmaZKSim`

Internal building blocks (`Cslib.Crypto.Protocols.UC.SigmaZKInternal`) for
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Certificates.lean`: certifies the lowered
`simEnsureTranscript` helper and the 7-branch handler dispatch `isOraclePPTOn_sigmaZKSim_step`
reusing the codec and pure-helper certificates in `SimCodec.lean` (#8377 / #5293;
static-corruption, pull-based word model, not Definition 6 of [Canetti2020]).

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.isOraclePPTOn_sigmaZKSim_step`: uniform strict
  oracle-PPT certificate for one lowered activation of `sigmaZKSim` on `encRawState`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

open Cslib.Probability Turing.MultiTapeTM

/-! ### Oracle-PPT branch certificates for `sigmaZKSim` -/

/-- Activation input for a single lowered `sigmaZKSim` step: PPT parameters, network query, and
simulator state. -/
structure SimCall (W X T E Z : Type) where
  /-- Uniform strict-PPT parameter tuple `(secParam, replyBound, corrupted)`. -/
  param : PPTParam 2
  /-- Incoming real-network query for `sigmaZKSim`. -/
  query : SigmaZKRealQ W X T E Z
  /-- Current simulator state. -/
  state : SigmaZKSimState X T E Z

section SimCallEnc

variable {W X T E Z : Type}
  {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}

noncomputable section

/-- Binary encoding of `SimCall` over unpadded `encRawState`, encoding `(param, query, state)` in
field order as
`encProd (encPPTParam 2) (encProd (sigmaZKRealNetPort ...).query (encRawState ...))`. -/
enc_structure encSimCall (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) : SimCall W X T E Z where
  param : (encPPTParam 2),
  query : ((sigmaZKRealNetPort decX decW decT decE decZ).query),
  state : (encRawState encX encT encE encZ)

end

end SimCallEnc

section SimBranches

variable {W X T E Z : Type}
  {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
  (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
  (decE : Decoder encE) (decZ : Decoder encZ)

/-- Binary encoding of a single `sigmaZKSim` reply-and-state output over `encRawState`. -/
abbrev encSimOut (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    SigmaZKRealR X T E Z × SigmaZKSimState X T E Z ↪ List Bool :=
  encProd (sigmaZKRealNetPort decX decW decT decE decZ).reply (encRawState encX encT encE encZ)

@[local fun_prop]
private theorem computable_verEquiv :
    ComputableInPolyTime (verEquiv (X := X) (T := T) (E := E)) (encVer encX encT encE)
      (encSilentOption (encSum (encSilentOption encX)
        (encProd encE (encSilentOption (encProd encX encT))))) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_verCommittedCtor :
    ComputableInPolyTime (ZKVerifierState.committed (X := X) (T := T) (E := E))
      encE (encVer encX encT encE) :=
  (by realize_ppt : ComputableInPolyTime
    (fun e : E => (some (.inr (e, none)) : Option (Option X ⊕ (E × Option (X × T)))))
    encE (encSilentOption (encSum (encSilentOption encX)
      (encProd encE (encSilentOption (encProd encX encT)))))).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_verOpenedCtor :
    ComputableInPolyTime (fun p : E × X × T => ZKVerifierState.opened p.1 p.2.1 p.2.2)
      (encProd encE (encProd encX encT)) (encVer encX encT encE) :=
  (by realize_ppt : ComputableInPolyTime
    (fun p : E × X × T => (some (.inr (p.1, some p.2)) : Option (Option X ⊕ (E × Option (X × T)))))
    (encProd encE (encProd encX encT))
    (encSilentOption (encSum (encSilentOption encX)
      (encProd encE (encSilentOption (encProd encX encT)))))).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_verDoneCtor :
    ComputableInPolyTime (ZKVerifierState.done (X := X) (T := T) (E := E))
      (encSilentOption encX) (encVer encX encT encE) :=
  (by realize_ppt : ComputableInPolyTime
    (fun ox : Option X => (some (.inl ox) : Option (Option X ⊕ (E × Option (X × T)))))
    (encSilentOption encX)
    (encSilentOption (encSum (encSilentOption encX)
      (encProd encE (encSilentOption (encProd encX encT)))))).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_sigmaZKNetQEquiv :
    ComputableInPolyTime (SigmaZKNetQ.equivSum (X := X) (T := T) (Z := Z))
      (sigmaZKNetPort decX decT decZ).query
      (encSum (encSilentOption encBool) (encSum (encProd encX encT) encZ)) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_commitMsgCtor :
    ComputableInPolyTime (SigmaZKNetR.commitMsg (X := X) (T := T) (Z := Z))
      (encSilentOption (encProd encX encT)) (sigmaZKNetPort decX decT decZ).reply :=
  (by realize_ppt : ComputableInPolyTime
    (fun m : Option (X × T) => (some (.inl m) : Option (Option (X × T) ⊕ Option Z)))
    (encSilentOption (encProd encX encT))
    (encSilentOption (encSum (encSilentOption (encProd encX encT))
      (encSilentOption encZ)))).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_respMsgCtor :
    ComputableInPolyTime (SigmaZKNetR.respMsg (X := X) (T := T) (Z := Z))
      (encSilentOption encZ) (sigmaZKNetPort decX decT decZ).reply :=
  (by realize_ppt : ComputableInPolyTime
    (fun m : Option Z => (some (.inr m) : Option (Option (X × T) ⊕ Option Z)))
    (encSilentOption encZ)
    (encSilentOption (encSum (encSilentOption (encProd encX encT))
      (encSilentOption encZ)))).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_corruptProveCtor :
    ComputableInPolyTime (ZKBackdoor.corruptProve (X := X)) encX (zkBackPort decX).query :=
  (by realize_ppt : ComputableInPolyTime (fun x : X => (Sum.inr x : Bool ⊕ X))
    encX (encSum encBool encX)).of_enc_eq fun _ => rfl

private theorem isOraclePPTOn_pollFzk :
    IsOraclePPTOn (Operation := Unit) encUnary (encSilentOption encX)
      (fun lim => ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) lim
        (pollFzkMembership (W := W) (X := X))) := by
  have hq : IsOraclePPTOn (Operation := Unit) encUnary (zkIdealNetPort decX decW).reply
      (fun lim => ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) lim
        (queryNet (.inr .query))) :=
    (zkIdealNetPort decX decW).isOraclePPTOn_netCall (by realize_ppt) (by realize_ppt)
  refine (by
    unfold zkIdealNetPort WordPort.sum zkBackPort at hq ⊢
    realize_ppt : IsOraclePPTOn (Operation := Unit) encUnary (encSilentOption encX)
      (fun lim => Sum.elim (fun _ => none) id <$>
        ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) lim
          (queryNet (.inr .query)))).of_eq fun _ => ?_
  simp only [pollFzkMembership, queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  exact (bind_pure_comp _ _).symm.trans (congrArg (Bind.bind _) (funext fun r => by
    cases r <;> simp only [Sum.elim_inl, Sum.elim_inr, ProbOracleComp.simulate_pure] <;> rfl))

include decE in
private theorem isOraclePPTOn_simEnsureTranscript {simComp : ℕ → X → E → ProbComp (T × Z)}
    (hsim : IsPPTOn (encProd encUnary (encProd encX encE)) (encProd encT encZ)
      (fun p => simComp p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encUnary (encProd encUnary (encRawState encX encT encE encZ)))
      (encProd (encSilentOption (encProd encX encT)) (encRawState encX encT encE encZ))
      (fun p => ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.2.1
        (simEnsureTranscript (W := W) simComp p.1 p.2.2)) := by
  let e₀ := decE.decode []
  have hpoll := isOraclePPTOn_pollFzk decX decW
  refine (by realize_ppt : IsOraclePPTOn (Operation := Unit)
    (encProd encUnary (encProd encUnary (encRawState encX encT encE encZ)))
    (encProd (encSilentOption (encProd encX encT)) (encRawState encX encT encE encZ))
    (fun p : ℕ × ℕ × SigmaZKSimState X T E Z =>
      p.2.2.simTranscript.elim
        (if (fcomEquiv p.2.2.fcom).elim false (fun ep => ep.2.recDelivered) then
          ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.2.1
            (pollFzkMembership (W := W) (X := X)) >>= fun ox =>
            ox.elim (pure (none, p.2.2)) fun x =>
              (fun tz => (some (x, tz.1), { p.2.2 with simTranscript := some (x, tz.1, tz.2) })) <$>
                ProbOracleComp.sample (simComp p.1 x ((fcomEquiv p.2.2.fcom).elim e₀ Prod.fst))
        else pure (none, p.2.2))
        (fun xtz => pure (some (xtz.1, xtz.2.1), p.2.2)))).of_eq fun p => ?_
  rcases p with ⟨κ, rb, ⟨_ | ⟨e, ⟨op, _ | _, od⟩⟩, v, _ | ⟨x, t, z⟩, rs⟩⟩ <;>
    try (simp [simEnsureTranscript, ProbOracleComp.lowerWith]; rfl)
  simp only [simEnsureTranscript, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    fcomEquiv, Equiv.coe_fn_mk, Option.elim_none, Option.elim_some, ↓reduceIte]
  refine congrArg (ProbOracleComp.simulate _ _ >>= ·) (funext fun ox => ?_)
  cases ox with
  | none => simp only [Option.elim_none, ProbOracleComp.simulate_pure]; rfl
  | some _ =>
    simp only [Option.elim_some, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.simulate_pure, map_eq_bind_pure_comp]; rfl

private def realQTag : SigmaZKRealQ W X T E Z → Fin 7
  | .inl _ => 0
  | .inr (.inl .initChallenge) => 1
  | .inr (.inl .readCommit) => 2
  | .inr (.inl (.deliverCommit _ _)) => 3
  | .inr (.inl .readResp) => 4
  | .inr (.inl (.deliverResp _)) => 5
  | .inr (.inr _) => 6

private theorem computable_realQTag :
    ComputableInPolyTime (realQTag (W := W) (X := X) (T := T) (E := E) (Z := Z))
      (sigmaZKRealNetPort decX decW decT decE decZ).query (encFinite (Fin 7)) :=
  (by
    unfold sigmaZKRealNetPort sigmaZKRawNetPort WordPort.sum
    realize_ppt : ComputableInPolyTime
      (fun q : SigmaZKRealQ W X T E Z =>
        q.elim (fun _ => (0 : Fin 7)) fun r =>
          r.elim (fun oq => (SigmaZKNetQ.equivSum oq).elim
            (fun ob => match ob with | none => (1 : Fin 7) | some false => 2 | some true => 4)
            (fun s => s.elim (fun _ => 3) (fun _ => 5)))
            (fun _ => 6))
      (sigmaZKRealNetPort decX decW decT decE decZ).query (encFinite (Fin 7))).of_enc_eq fun q => by
    rcases q with _ | (_ | _ | _ | _ | _) | _ <;> rfl

private def deliverCommitPayload (q : SigmaZKRealQ W X T E Z) : X × T :=
  match q with
  | .inr (.inl (.deliverCommit a b)) => (a, b)
  | _ => (decX.decode [], decT.decode [])

private def deliverRespPayload (q : SigmaZKRealQ W X T E Z) : Z :=
  match q with
  | .inr (.inl (.deliverResp v)) => v
  | _ => decZ.decode []

private def valComPayload (q : SigmaZKRealQ W X T E Z) :
    RoutedNetQ 2 (ValComInput E) CommitmentBackdoor :=
  match q with
  | .inr (.inr r) => r
  | _ => .inr .query

private def reconstructRealQ : Fin 7 → SigmaZKRealQ W X T E Z → SigmaZKRealQ W X T E Z
  | 0, _ => .inl (0, .query)
  | 1, _ => .inr (.inl .initChallenge)
  | 2, _ => .inr (.inl .readCommit)
  | 3, q => let xt := deliverCommitPayload decX decT q; .inr (.inl (.deliverCommit xt.1 xt.2))
  | 4, _ => .inr (.inl .readResp)
  | 5, q => .inr (.inl (.deliverResp (deliverRespPayload decZ q)))
  | 6, q => .inr (.inr (valComPayload q))

private def simBranches (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z)) (tag : Fin 7) (x : SimCall W X T E Z) :
    FunctionOracleComp Unit (SigmaZKRealR X T E Z × SigmaZKSimState X T E Z) :=
  ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) x.param.replyBound
    (((sigmaZKSim cfg simComp x.param.secParam x.param.corrupted).handle
      (reconstructRealQ decX decT decZ tag x.query)).run x.state)

private theorem branch_initChallenge (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (hch : IsPPTOn encUnary encE cfg.sampleChallenge) :
    IsOraclePPTOn (Operation := Unit) (encSimCall decX decW decT decE decZ)
      (encSimOut decX decW decT decE decZ)
      (simBranches decX decW decT decZ cfg simComp 1) := by
  refine (by realize_ppt : IsOraclePPTOn (Operation := Unit)
    (encSimCall decX decW decT decE decZ) (encSimOut decX decW decT decE decZ)
    (fun x : SimCall W X T E Z =>
      if decide ((1 : Fin 2) ∈ x.param.corrupted) then pure (.inr (.inl .ack), x.state)
      else (verEquiv x.state.verifier).elim
        ((fun e => ((.inr (.inl .ack) : SigmaZKRealR X T E Z),
          ⟨(fcomEquiv x.state.fcom).elim (.active e ⟨false, false, false⟩) (fun _ => x.state.fcom),
            .committed e, x.state.simTranscript, x.state.respSent⟩)) <$>
          ProbOracleComp.sample (cfg.sampleChallenge x.param.secParam))
        (fun _ => pure (.inr (.inl .ack), x.state)))).of_eq fun x => ?_
  rcases x with ⟨p, _, ⟨fc, v, _, _⟩⟩
  by_cases h1 : (1 : Fin 2) ∈ p.corrupted
  · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
      h1, ↓reduceIte, decide_true]; rfl
  · cases v with
    | idle =>
      simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
        verEquiv, h1, ↓reduceIte, decide_false, Bool.false_eq_true, map_eq_bind_pure_comp]
      cases fc <;> rfl
    | _ =>
      simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        verEquiv, h1, ↓reduceIte, decide_false, Bool.false_eq_true]; rfl

private theorem computable_deliverCommitPayload :
    ComputableInPolyTime (deliverCommitPayload decX decT (W := W) (E := E) (Z := Z))
      (sigmaZKRealNetPort decX decW decT decE decZ).query (encProd encX encT) := by
  let dflt := (decX.decode [], decT.decode [])
  exact (by
    unfold sigmaZKRealNetPort sigmaZKRawNetPort WordPort.sum
    realize_ppt : ComputableInPolyTime
      (fun q : SigmaZKRealQ W X T E Z =>
        q.elim (fun _ => dflt) fun r =>
          r.elim (fun oq => (SigmaZKNetQ.equivSum oq).elim (fun _ => dflt)
            (fun s => s.elim id (fun _ => dflt)))
            (fun _ => dflt))
      (sigmaZKRealNetPort decX decW decT decE decZ).query (encProd encX encT)).of_enc_eq fun q => by
    rcases q with _ | (_ | _ | ⟨_, _⟩ | _ | _) | _ <;> rfl

private theorem branch_deliverCommit (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)}
    (hsim : IsPPTOn (encProd encUnary (encProd encX encE)) (encProd encT encZ)
      (fun p => simComp p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (Operation := Unit) (encSimCall decX decW decT decE decZ)
      (encSimOut decX decW decT decE decZ)
      (simBranches decX decW decT decZ cfg simComp 3) := by
  have hxt := computable_deliverCommitPayload decX decW decT decE decZ
  have hens := isOraclePPTOn_simEnsureTranscript decX decW decE hsim
  refine (by realize_ppt : IsOraclePPTOn (Operation := Unit)
    (encSimCall decX decW decT decE decZ) (encSimOut decX decW decT decE decZ)
    (fun x : SimCall W X T E Z =>
      if decide ((1 : Fin 2) ∈ x.param.corrupted) then pure (.inr (.inl .ack), x.state)
      else (verEquiv x.state.verifier).elim (pure (.inr (.inl .ack), x.state)) fun sv =>
        sv.elim (fun _ => pure (.inr (.inl .ack), x.state)) fun eo =>
          eo.2.elim
            (let xt := deliverCommitPayload decX decT x.query
             if decide ((0 : Fin 2) ∈ x.param.corrupted) then
              pure ((.inr (.inl .ack) : SigmaZKRealR X T E Z),
                { x.state with fcom := x.state.fcom.applyOpen,
                               verifier := .opened eo.1 xt.1 xt.2 })
             else
              (fun ms =>
                if decide (ms.1 = some xt) then
                  ((.inr (.inl .ack) : SigmaZKRealR X T E Z),
                    { ms.2 with fcom := ms.2.fcom.applyOpen,
                                verifier := .opened eo.1 xt.1 xt.2 })
                else (.inr (.inl .ack), ms.2)) <$>
                ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW))
                  x.param.replyBound
                  (simEnsureTranscript (W := W) simComp x.param.secParam x.state))
            (fun _ => pure (.inr (.inl .ack), x.state)))).of_eq fun x => ?_
  rcases x with ⟨p, q, ⟨_, v, _, _⟩⟩
  by_cases h1 : (1 : Fin 2) ∈ p.corrupted
  · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
      h1, ↓reduceIte, decide_true]; rfl
  · cases v with
    | committed e =>
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted
      · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
          verEquiv, Equiv.coe_fn_mk, Option.elim_some, Option.elim_none, Sum.elim_inr, h1, h0,
          ↓reduceIte, decide_false, decide_true, Bool.false_eq_true]; rfl
      · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_bind, verEquiv, Equiv.coe_fn_mk, Option.elim_some,
          Option.elim_none, Sum.elim_inr, h1, h0, decide_eq_true_eq, ↓reduceIte]
        exact (bind_pure_comp _ _).symm.trans
          (congrArg (Bind.bind _) (funext fun ms => by split_ifs <;> rfl))
    | _ =>
      simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        verEquiv, Equiv.coe_fn_mk, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
        h1, ↓reduceIte, decide_false, Bool.false_eq_true]; rfl

private theorem computable_deliverRespPayload :
    ComputableInPolyTime (deliverRespPayload decZ (W := W) (X := X) (T := T) (E := E))
      (sigmaZKRealNetPort decX decW decT decE decZ).query encZ :=
  (by
    unfold sigmaZKRealNetPort sigmaZKRawNetPort WordPort.sum
    realize_ppt : ComputableInPolyTime
      (fun q : SigmaZKRealQ W X T E Z =>
        q.elim (fun _ => decZ.decode []) fun r =>
          r.elim (fun oq => (SigmaZKNetQ.equivSum oq).elim (fun _ => decZ.decode [])
            (fun s => s.elim (fun _ => decZ.decode []) id))
            (fun _ => decZ.decode []))
      (sigmaZKRealNetPort decX decW decT decE decZ).query encZ).of_enc_eq fun q => by
    rcases q with _ | (_ | _ | ⟨_, _⟩ | _ | _) | _ <;> rfl

private theorem branch_deliverResp (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (hver : ComputableInPolyTime
      (fun p : ℕ × X × T × E × Z => (cfg.proto p.1).verify p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encUnary (encProd encX (encProd encT (encProd encE encZ)))) encBool) :
    IsOraclePPTOn (Operation := Unit) (encSimCall decX decW decT decE decZ)
      (encSimOut decX decW decT decE decZ)
      (simBranches decX decW decT decZ cfg simComp 5) := by
  have hz := computable_deliverRespPayload decX decW decT decE decZ
  have hresp := computable_simEnsureResp encX encT encE encZ
  have hqBack : IsOraclePPTOn (Operation := Unit) (encProd encUnary (zkBackPort decX).query)
      (zkIdealNetPort decX decW).reply
      (fun p => ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.1
        (queryNet (.inr p.2))) :=
    (zkIdealNetPort decX decW).isOraclePPTOn_netCall
      (by unfold zkIdealNetPort WordPort.sum; realize_ppt) (by realize_ppt)
  refine (by realize_ppt : IsOraclePPTOn (Operation := Unit)
    (encSimCall decX decW decT decE decZ) (encSimOut decX decW decT decE decZ)
    (fun x : SimCall W X T E Z =>
      if decide ((1 : Fin 2) ∈ x.param.corrupted) then pure (.inr (.inl .ack), x.state)
      else (verEquiv x.state.verifier).elim (pure (.inr (.inl .ack), x.state)) fun sv =>
        sv.elim (fun _ => pure (.inr (.inl .ack), x.state)) fun eo =>
          eo.2.elim (pure (.inr (.inl .ack), x.state)) fun xt =>
            let z := deliverRespPayload decZ x.query
            if decide ((0 : Fin 2) ∈ x.param.corrupted) then
              if (cfg.proto x.param.secParam).verify xt.1 xt.2 eo.1 z then
                ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW))
                  x.param.replyBound (queryNet (.inr (.corruptProve xt.1))) >>= fun _ =>
                (fun _ => ((.inr (.inl .ack) : SigmaZKRealR X T E Z),
                  { x.state with verifier := .done (some xt.1) })) <$>
                  ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW))
                    x.param.replyBound (queryNet (.inr .deliver))
              else pure (.inr (.inl .ack), { x.state with verifier := .done none })
            else
              let r := simEnsureResp x.state
              if decide (r.1 = some z) then
                if (cfg.proto x.param.secParam).verify xt.1 xt.2 eo.1 z then
                  (fun _ => ((.inr (.inl .ack) : SigmaZKRealR X T E Z),
                    { r.2 with verifier := .done (some xt.1) })) <$>
                    ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW))
                      x.param.replyBound (queryNet (.inr .deliver))
                else pure (.inr (.inl .ack), { r.2 with verifier := .done none })
              else pure (.inr (.inl .ack), r.2))).of_eq fun x => ?_
  rcases x with ⟨p, _, ⟨_, v, _, _⟩⟩
  by_cases h1 : (1 : Fin 2) ∈ p.corrupted
  · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
      h1, ↓reduceIte, decide_true]; rfl
  · cases v with
    | opened e a t =>
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;>
        simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
          verEquiv, Equiv.coe_fn_mk, Option.elim_some, Sum.elim_inr, h1, h0, decide_eq_true_eq,
          ↓reduceIte] <;>
        split_ifs <;>
        simp only [*, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, queryNet] <;> rfl
    | _ =>
      simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        verEquiv, Equiv.coe_fn_mk, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
        h1, ↓reduceIte, decide_false, Bool.false_eq_true]; rfl

private theorem simBranches_eq (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z)) (x : SimCall W X T E Z) :
    simBranches decX decW decT decZ cfg simComp (realQTag x.query) x =
      ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) x.param.replyBound
        (((sigmaZKSim cfg simComp x.param.secParam x.param.corrupted).handle x.query).run
          x.state) := by
  rcases x with ⟨_, ⟨_, _⟩ | (_ | _ | ⟨_, _⟩ | _ | _) | _, _⟩ <;> rfl

/-- Uniform strict oracle-PPT certificate for one lowered activation of `sigmaZKSim` over
`encRawState`. -/
theorem isOraclePPTOn_sigmaZKSim_step (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)}
    (hver : ComputableInPolyTime
      (fun p : ℕ × X × T × E × Z => (cfg.proto p.1).verify p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd encUnary (encProd encX (encProd encT (encProd encE encZ)))) encBool)
    (hch : IsPPTOn encUnary encE cfg.sampleChallenge)
    (hsim : IsPPTOn (encProd encUnary (encProd encX encE)) (encProd encT encZ)
      (fun p => simComp p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (Operation := Unit) (encSimCall decX decW decT decE decZ)
      (encSimOut decX decW decT decE decZ)
      (fun x => ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW))
        x.param.replyBound
        (((sigmaZKSim cfg simComp x.param.secParam x.param.corrupted).handle x.query).run
          x.state)) := by
  have htag := computable_realQTag decX decW decT decE decZ
  refine (IsOraclePPTOn.finite_cases
    (branch := simBranches decX decW decT decZ cfg simComp)
    (by realize_ppt : ComputableInPolyTime (fun x : SimCall W X T E Z => realQTag x.query)
      (encSimCall decX decW decT decE decZ) (encFinite (Fin 7)))
    fun tag => ?_).of_eq (simBranches_eq decX decW decT decZ cfg simComp)
  fin_cases tag
  · exact (by realize_ppt : IsOraclePPTOn (Operation := Unit) _ _
      (fun x : SimCall W X T E Z => pure ((.inl none : SigmaZKRealR X T E Z), x.state))).of_eq
      fun _ => rfl
  · exact branch_initChallenge decX decW decT decE decZ cfg simComp hch
  · have hens := isOraclePPTOn_simEnsureTranscript decX decW decE hsim
    refine (by
      unfold encSimOut sigmaZKRealNetPort sigmaZKRawNetPort WordPort.sum
      realize_ppt : IsOraclePPTOn (Operation := Unit) _ (encSimOut decX decW decT decE decZ)
        (fun x : SimCall W X T E Z =>
          if decide ((0 : Fin 2) ∈ x.param.corrupted) then
            pure (.inr (.inl (.commitMsg none)), x.state)
          else (fun ms => ((.inr (.inl (.commitMsg ms.1)) : SigmaZKRealR X T E Z), ms.2)) <$>
            ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW))
              x.param.replyBound
              (simEnsureTranscript (W := W) simComp x.param.secParam x.state))).of_eq
      fun x => by
        by_cases h0 : (0 : Fin 2) ∈ x.param.corrupted <;>
          simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run,
            ProbOracleComp.lowerWith, h0, ↓reduceIte, decide_true, decide_false,
            Bool.false_eq_true, ProbOracleComp.simulate_pure, bind_pure_comp,
            ProbOracleComp.simulate_map] <;> rfl
  · exact branch_deliverCommit decX decW decT decE decZ cfg hsim
  · have hresp := computable_simEnsureResp encX encT encE encZ
    refine (by
      unfold encSimOut sigmaZKRealNetPort sigmaZKRawNetPort WordPort.sum
      realize_ppt : IsOraclePPTOn (Operation := Unit) _ (encSimOut decX decW decT decE decZ)
        (fun x : SimCall W X T E Z =>
          if decide ((0 : Fin 2) ∈ x.param.corrupted) then
            pure (.inr (.inl (.respMsg none)), x.state)
          else pure (.inr (.inl (.respMsg (simEnsureResp x.state).1)),
            (simEnsureResp x.state).2))).of_eq
      fun x => by
        by_cases h0 : (0 : Fin 2) ∈ x.param.corrupted <;>
          simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run,
            ProbOracleComp.lowerWith, h0, ↓reduceIte, decide_true, decide_false,
            Bool.false_eq_true] <;> rfl
  · exact branch_deliverResp decX decW decT decE decZ cfg simComp hver
  · have hsr := computable_valComStepRouted decE
    exact (by
      unfold encSimOut sigmaZKRealNetPort sigmaZKRawNetPort WordPort.sum
      realize_ppt : IsOraclePPTOn (Operation := Unit)
        (encSimCall decX decW decT decE decZ) (encSimOut decX decW decT decE decZ)
        (fun x : SimCall W X T E Z =>
          let rq := x.query.elim (fun _ => .inr .query) (fun r => r.elim (fun _ => .inr .query) id)
          let r := ValComState.stepRouted 1 x.param.corrupted rq x.state.fcom
          pure ((.inr (.inr r.1) : SigmaZKRealR X T E Z), { x.state with fcom := r.2 }))).of_eq
      fun ⟨_, q, _⟩ => by rcases q with _ | _ | _ <;> rfl

end SimBranches

end Cslib.Crypto.Protocols.UC.SigmaZKInternal

end
