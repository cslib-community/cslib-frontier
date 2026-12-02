/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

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

private theorem pureOracle {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f ea eb) :
    IsOraclePPTOn (Operation := Unit) ea eb (fun a => pure (f a)) :=
  hf.isPPTOn.isOraclePPTOn.congr fun _ _ _ _ => by simp [ProbOracleComp.runWith]

private theorem congr_prog {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {p₁ p₂ : α → WordOracleComp Unit β} (hp : IsOraclePPTOn (Operation := Unit) ea eb p₁)
    (heq : ∀ a, p₁ a = p₂ a) : IsOraclePPTOn (Operation := Unit) ea eb p₂ :=
  hp.congr fun a _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (heq a)

/-! ### Oracle-PPT branch certificates for `sigmaZKSim` -/

section SimBranches

variable {W X T E Z : Type}
  {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
  (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
  (decE : Decoder encE) (decZ : Decoder encZ)

/-- Activation input tuple for a single lowered `sigmaZKSim` step. -/
abbrev SimCall (W X T E Z : Type) :=
  PPTParam 2 × SigmaZKRealQ W X T E Z × SigmaZKSimState X T E Z

/-- Binary encoding of `SimCall` over unpadded `encRawState`. -/
noncomputable abbrev encSimCall (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    SimCall W X T E Z ↪ List Bool :=
  encProd (encPPTParam 2)
    (encProd (sigmaZKRealNetPort decX decW decT decE decZ).query (encRawState encX encT encE encZ))

/-- Binary encoding of a single `sigmaZKSim` reply-and-state output over `encRawState`. -/
abbrev encSimOut (decX : Decoder encX) (decW : Decoder encW)
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    SigmaZKRealR X T E Z × SigmaZKSimState X T E Z ↪ List Bool :=
  encProd (sigmaZKRealNetPort decX decW decT decE decZ).reply (encRawState encX encT encE encZ)

private theorem simCall_κ :
    ComputableInPolyTime (fun x : SimCall W X T E Z => x.1.secParam)
      (encSimCall decX decW decT decE decZ) encUnary := by fun_prop

private theorem simCall_rb :
    ComputableInPolyTime (fun x : SimCall W X T E Z => x.1.replyBound)
      (encSimCall decX decW decT decE decZ) encUnary := by fun_prop

private theorem simCall_C :
    ComputableInPolyTime (fun x : SimCall W X T E Z => x.1.corrupted)
      (encSimCall decX decW decT decE decZ) (encFinite (Finset (Fin 2))) := by fun_prop

private theorem simCall_q :
    ComputableInPolyTime (fun x : SimCall W X T E Z => x.2.1)
      (encSimCall decX decW decT decE decZ)
      (sigmaZKRealNetPort decX decW decT decE decZ).query := by fun_prop

private theorem simCall_s :
    ComputableInPolyTime (fun x : SimCall W X T E Z => x.2.2)
      (encSimCall decX decW decT decE decZ) (encRawState encX encT encE encZ) := by fun_prop

private theorem isOraclePPTOn_pollFzk {α : Type} {e : α ↪ List Bool} {lim : α → ℕ}
    (hlim : ComputableInPolyTime lim e encUnary) :
    IsOraclePPTOn (Operation := Unit) e (encOption encX)
      (fun a => ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) (lim a)
        (pollFzkMembership (W := W) (X := X))) := by
  let idealP := zkIdealNetPort decX decW
  have hq := (IsOraclePPTOn.query_take () (.const (idealP.query (.inr .query))) hlim).map
    idealP.replyDecoder.computableInPolyTime
  refine congr_prog (hq.map (ComputableInPolyTime.sumElim (.const none) .id')) fun a => ?_
  simp only [pollFzkMembership, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
    map_eq_bind_pure_comp, bind_assoc]
  refine congrArg (ProbOracleComp.query _ >>= ·) (funext fun w => ?_)
  cases h : (zkIdealNetPort decX decW).replyDecoder.decode (List.take (lim a) w) <;>
    simp [idealP, h]

private theorem computable_getXT {α : Type} {e : α ↪ List Bool}
    {fs : α → SigmaZKSimState X T E Z}
    (hfs : ComputableInPolyTime fs e (encRawState encX encT encE encZ)) :
    ComputableInPolyTime (fun a => (fs a).simTranscript.map fun (x, t, _) => (x, t))
      e (encOption (encProd encX encT)) :=
  ((computable_rawView hfs).snd'.snd'.snd'.optionElimWithInput
    (body := fun _ xtz => some (xtz.1, xtz.2.1)) (.const none)
    (by fun_prop)).of_enc_eq fun a => by
    rcases fs a with ⟨_, _, _ | ⟨_, _, _⟩, _⟩ <;> rfl

private theorem computable_fcomRecDelivered {α : Type} {e : α ↪ List Bool}
    {fs : α → SigmaZKSimState X T E Z}
    (hfs : ComputableInPolyTime fs e (encRawState encX encT encE encZ)) :
    ComputableInPolyTime
      (fun a => match (fs a).fcom with | .idle => false | .active _ ph => ph.recDelivered)
      e encBool :=
  ((computable_fcomEquiv.comp (computable_rawView hfs).snd'.fst').optionElimWithInput
    (body := fun _ p => p.2.recDelivered) (ComputableInPolyTime.const (encOut := encBool) false)
    (((ComputableInPolyTime.of_finite CommitmentPhase.recDelivered).comp
      ((ComputableInPolyTime.snd encE encPhase).comp
        (ComputableInPolyTime.snd e _))).of_enc_eq fun _ => rfl)).of_enc_eq
    fun a => by dsimp only [Function.comp_def]; rcases fs a with ⟨_ | ⟨_, _⟩, _, _, _⟩ <;> rfl

private theorem computable_fcomValOr {α : Type} {e : α ↪ List Bool}
    {fs : α → SigmaZKSimState X T E Z}
    (hfs : ComputableInPolyTime fs e (encRawState encX encT encE encZ)) (e₀ : E) :
    ComputableInPolyTime
      (fun a => match (fs a).fcom with | .idle => e₀ | .active e _ => e) e encE :=
  ((computable_fcomEquiv.comp (computable_rawView hfs).snd'.fst').optionElimWithInput
    (body := fun _ p => p.1) (.const e₀) (by fun_prop)).of_enc_eq
    fun a => by dsimp only [Function.comp_def]; rcases fs a with ⟨_ | ⟨_, _⟩, _, _, _⟩ <;> rfl

include decE in
private theorem isOraclePPTOn_simEnsureTranscript {simComp : ℕ → X → E → ProbComp (T × Z)}
    (hsim : IsPPTOn (encSigmaZKSimIn encX encE) (encProd encT encZ)
      (fun p => simComp p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encUnary (encProd encUnary (encRawState encX encT encE encZ)))
      (encProd (encOption (encProd encX encT)) (encRawState encX encT encE encZ))
      (fun p => ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.2.1
        (simEnsureTranscript (W := W) simComp p.1 p.2.2)) := by
  let eS := encRawState encX encT encE encZ; let eA := encProd encUnary (encProd encUnary eS)
  let eOut := encProd (encOption (encProd encX encT)) eS
  let e₀ := decE.decode []; let x₀ := decX.decode []
  have hs : ComputableInPolyTime (fun p : ℕ × ℕ × SigmaZKSimState X T E Z => p.2.2) eA eS := by
    fun_prop
  have hraw := computable_rawView hs
  have hfcomE := computable_fcomValOr (e := encProd eA (encOption encX)) (by fun_prop :
    ComputableInPolyTime (fun q : (ℕ × ℕ × SigmaZKSimState X T E Z) × Option X => q.1.2.2) _ eS) e₀
  have hsamp : IsOraclePPTOn (Operation := Unit) (encProd eA (encOption encX)) (encProd encT encZ)
      (fun q => ProbOracleComp.sample (simComp q.1.1 (q.2.getD x₀)
        (match q.1.2.2.fcom with | .idle => e₀ | .active e _ => e))) :=
    hsim.isOraclePPTOn.preprocess (input := encProd eA (encOption encX))
      (prepare := fun q => (q.1.1, q.2.getD x₀,
        match q.1.2.2.fcom with | .idle => e₀ | .active e _ => e))
      (by unfold encSigmaZKSimIn; fun_prop)
  have hraw' := computable_rawView (by fun_prop :
    ComputableInPolyTime (fun r : ((ℕ × ℕ × SigmaZKSimState X T E Z) × Option X) × (T × Z) =>
      r.1.1.2.2) (encProd (encProd eA (encOption encX)) (encProd encT encZ)) eS)
  have hpost : ComputableInPolyTime
      (fun r : ((ℕ × ℕ × SigmaZKSimState X T E Z) × Option X) × (T × Z) =>
        (some (r.1.2.getD x₀, r.2.1),
          { r.1.1.2.2 with simTranscript := some (r.1.2.getD x₀, r.2.1, r.2.2) }))
      (encProd (encProd eA (encOption encX)) (encProd encT encZ)) eOut :=
    (by fun_prop : ComputableInPolyTime
      (fun r : ((ℕ × ℕ × SigmaZKSimState X T E Z) × Option X) × (T × Z) =>
        some (r.1.2.getD x₀, r.2.1)) _ _).prod
      (computable_mkState hraw'.snd'.fst' hraw'.snd'.snd'.fst' (by fun_prop) hraw'.fst')
  let onPoll (a : ℕ × ℕ × SigmaZKSimState X T E Z) (ox : Option X) : WordOracleComp Unit _ :=
    if ox.isSome = true then
      (fun tz => (some (ox.getD x₀, tz.1),
        { a.2.2 with simTranscript := some (ox.getD x₀, tz.1, tz.2) })) <$>
        ProbOracleComp.sample (simComp a.1 (ox.getD x₀)
          (match a.2.2.fcom with | .idle => e₀ | .active e _ => e))
    else pure (none, a.2.2)
  have honPoll : IsOraclePPTOn (Operation := Unit) (encProd eA (encOption encX)) eOut
      (fun q => onPoll q.1 q.2) :=
    IsOraclePPTOn.cond (by fun_prop)
      (hsamp.map_with (f := fun q tz => (some (q.2.getD x₀, tz.1),
        { q.1.2.2 with simTranscript := some (q.2.getD x₀, tz.1, tz.2) })) hpost)
      (pureOracle (by fun_prop))
  refine congr_prog (IsOraclePPTOn.cond hraw.snd'.snd'.snd'.optionIsSome
    (pureOracle ((computable_getXT hs).prod hs))
    (IsOraclePPTOn.cond (computable_fcomRecDelivered hs)
      ((isOraclePPTOn_pollFzk decX decW (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × ℕ × SigmaZKSimState X T E Z => p.2.1) eA encUnary)).bind_with
        (second := onPoll) honPoll)
      (pureOracle (f := fun p => (none, p.2.2)) (by fun_prop)))) fun p => ?_
  rcases p with ⟨κ, rb, ⟨_ | ⟨e, ⟨op, _ | _, od⟩⟩, v, _ | ⟨x, t, z⟩, rs⟩⟩ <;>
    try (simp [simEnsureTranscript, ProbOracleComp.lowerWith]; rfl)
  simp only [simEnsureTranscript, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ↓reduceIte]
  refine congrArg (ProbOracleComp.simulate _ _ >>= ·) (funext fun ox => ?_)
  cases ox with
  | none => simp only [onPoll, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.simulate_pure]; rfl
  | some _ =>
    simp only [onPoll, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.simulate_pure, map_eq_bind_pure_comp,
      Option.isSome_some, Option.getD_some, ↓reduceIte]; rfl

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
      (sigmaZKRealNetPort decX decW decT decE decZ).query (encFinite (Fin 7)) := by
  have hnet : ComputableInPolyTime
      (fun oq : SigmaZKNetQ X T Z => realQTag (W := W) (E := E) (.inr (.inl oq)))
      (sigmaZKNetPort decX decT decZ).query (encFinite (Fin 7)) :=
    ((ComputableInPolyTime.sumElim
        (ComputableInPolyTime.of_finite fun ob : Option Bool =>
          match ob with | none => (1 : Fin 7) | some false => 2 | some true => 4)
        (ComputableInPolyTime.sumElim (.const (3 : Fin 7)) (.const (5 : Fin 7)))).comp
      (ComputableInPolyTime.id'.of_enc_eq (g := SigmaZKNetQ.equivSum) fun _ => rfl)).of_enc_eq
      fun oq => by cases oq <;> rfl
  exact (ComputableInPolyTime.sumElim (.const (0 : Fin 7))
    (ComputableInPolyTime.sumElim hnet (.const (6 : Fin 7)))).of_enc_eq fun q => by
    rcases q with _ | _ | _ <;> rfl

private theorem computable_memCorrupted (i : Fin 2) :
    ComputableInPolyTime (fun x : SimCall W X T E Z => decide (i ∈ x.1.corrupted))
      (encSimCall decX decW decT decE decZ) encBool :=
  (ComputableInPolyTime.of_finite fun C => decide (i ∈ C)).comp
    (simCall_C decX decW decT decE decZ)

private theorem isOraclePPTOn_ack :
    IsOraclePPTOn (Operation := Unit) (encSimCall decX decW decT decE decZ)
      (encSimOut decX decW decT decE decZ) (fun x => pure (.inr (.inl .ack), x.2.2)) :=
  pureOracle ((ComputableInPolyTime.const (encIn := encSimCall decX decW decT decE decZ)
      (encOut := (sigmaZKRealNetPort decX decW decT decE decZ).reply) (.inr (.inl .ack))).prod
    (simCall_s decX decW decT decE decZ))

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
    WordOracleComp Unit (SigmaZKRealR X T E Z × SigmaZKSimState X T E Z) :=
  ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) x.1.replyBound
    (((sigmaZKSim cfg simComp x.1.secParam x.1.corrupted).handle
      (reconstructRealQ decX decT decZ tag x.2.1)).run x.2.2)

private theorem branch_initChallenge (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (hch : IsPPTOn encUnary encE cfg.sampleChallenge) :
    IsOraclePPTOn (Operation := Unit) (encSimCall decX decW decT decE decZ)
      (encSimOut decX decW decT decE decZ)
      (simBranches decX decW decT decZ cfg simComp 1) := by
  let eC := encSimCall decX decW decT decE decZ
  let eOut := encSimOut decX decW decT decE decZ
  have hraw := computable_rawView (simCall_s decX decW decT decE decZ)
  have hisSome := (hraw.snd'.snd'.fst'.of_enc_eq (g := fun x => verEquiv x.2.2.verifier)
    fun _ => rfl).optionIsSome
  have hackP := isOraclePPTOn_ack decX decW decT decE decZ
  have hr1 := ComputableInPolyTime.fst eC encE
  have hr2 := ComputableInPolyTime.snd eC encE
  have hfc' : ComputableInPolyTime
      (fun r : SimCall W X T E Z × E => (ValComState.stepInput 1 1 (.commit r.2) r.1.2.2.fcom).2)
      (encProd eC encE) (encFcom encE) :=
    ((computable_fcomEquiv.comp (hraw.snd'.fst'.comp hr1)).optionElimWithInput
      (body := fun r _ => r.1.2.2.fcom)
      (computable_mkActive.comp (hr2.prod (.const ⟨false, false, false⟩)))
      (hraw.snd'.fst'.comp (hr1.comp (ComputableInPolyTime.fst _ _)))).of_enc_eq
      fun ⟨⟨_, _, ⟨fc, _, _, _⟩⟩, _⟩ => by cases fc <;> rfl
  have hv' : ComputableInPolyTime (fun r : SimCall W X T E Z × E => ZKVerifierState.committed r.2)
      (encProd eC encE) (encVer encX encT encE) :=
    ((ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.sumInr _ _).comp (hr2.prod (.const none)))).of_enc_eq fun _ => rfl
  have hpost : ComputableInPolyTime
      (fun r : SimCall W X T E Z × E =>
        let s := r.1.2.2
        (.inr (.inl .ack),
          ⟨(ValComState.stepInput 1 1 (.commit r.2) s.fcom).2, .committed r.2,
            s.simTranscript, s.respSent⟩)) (encProd eC encE) eOut :=
    (ComputableInPolyTime.const (encIn := encProd eC encE)
      (encOut := (sigmaZKRealNetPort decX decW decT decE decZ).reply) (.inr (.inl .ack))).prod
      (computable_mkState hfc' hv' (hraw.snd'.snd'.snd'.comp hr1) (hraw.fst'.comp hr1))
  refine congr_prog (IsOraclePPTOn.cond (computable_memCorrupted decX decW decT decE decZ 1) hackP
    (IsOraclePPTOn.cond hisSome hackP
      ((hch.isOraclePPTOn.preprocess (simCall_κ decX decW decT decE decZ)).map_with
        (f := fun x e => (.inr (.inl .ack),
          ⟨(ValComState.stepInput 1 1 (.commit e) x.2.2.fcom).2, .committed e,
            x.2.2.simTranscript, x.2.2.respSent⟩)) hpost))) fun x => ?_
  rcases x with ⟨p, _, ⟨_, v, _, _⟩⟩
  by_cases h1 : (1 : Fin 2) ∈ p.corrupted
  · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
      h1, ↓reduceIte, decide_true]; rfl
  · cases v with
    | idle =>
      simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
        verEquiv, h1, ↓reduceIte, decide_false, Bool.false_eq_true, map_eq_bind_pure_comp]; rfl
    | _ =>
      simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        verEquiv, h1, ↓reduceIte, decide_false, Bool.false_eq_true]; rfl

private theorem computable_deliverCommitPayload :
    ComputableInPolyTime (fun x : SimCall W X T E Z => deliverCommitPayload decX decT x.2.1)
      (encSimCall decX decW decT decE decZ) (encProd encX encT) :=
  let dflt := (decX.decode [], decT.decode [])
  ((ComputableInPolyTime.sumElim (.const dflt) (ComputableInPolyTime.sumElim
    ((ComputableInPolyTime.sumElim (.const dflt)
      (ComputableInPolyTime.sumElim .id' (.const dflt))).comp
      (ComputableInPolyTime.id'.of_enc_eq (g := SigmaZKNetQ.equivSum) fun _ => rfl))
    (.const dflt))).comp (simCall_q decX decW decT decE decZ)).of_enc_eq fun ⟨_, q, _⟩ => by
      rcases q with _ | (_ | _ | ⟨_, _⟩ | _ | _) | _ <;> rfl

private theorem computable_verActive :
    ComputableInPolyTime
      (fun x : SimCall W X T E Z => match x.2.2.verifier with
        | .committed e => some (e, none)
        | .opened e a t => some (e, some (a, t))
        | _ => none)
      (encSimCall decX decW decT decE decZ)
      (encOption (encProd encE (encOption (encProd encX encT)))) := by
  have hv : ComputableInPolyTime (fun x : SimCall W X T E Z => verEquiv x.2.2.verifier)
      (encSimCall decX decW decT decE decZ)
      (encOption (encSum (encOption encX) (encProd encE (encOption (encProd encX encT))))) :=
    (computable_rawView (simCall_s decX decW decT decE decZ)).snd'.snd'.fst'.of_enc_eq fun _ => rfl
  exact (by fun_prop : ComputableInPolyTime
      (fun x : SimCall W X T E Z => (verEquiv x.2.2.verifier).elim none Sum.getRight?)
      (encSimCall decX decW decT decE decZ)
      (encOption (encProd encE (encOption (encProd encX encT))))).of_enc_eq
    fun ⟨_, _, ⟨_, v, _, _⟩⟩ => by cases v <;> rfl

private theorem computable_verCommitted :
    ComputableInPolyTime
      (fun x : SimCall W X T E Z => match x.2.2.verifier with | .committed e => some e | _ => none)
      (encSimCall decX decW decT decE decZ) (encOption encE) := by
  have ha := computable_verActive decX decW decT decE decZ
  exact (by fun_prop : ComputableInPolyTime
      (fun x : SimCall W X T E Z => (match x.2.2.verifier with
        | .committed e => some (e, none) | .opened e a t => some (e, some (a, t)) | _ => none).elim
        none fun eo => eo.2.elim (some eo.1) fun _ => none)
      (encSimCall decX decW decT decE decZ) (encOption encE)).of_enc_eq
    fun ⟨_, _, ⟨_, v, _, _⟩⟩ => by cases v <;> rfl

private theorem computable_mkOpened {α : Type} {e : α ↪ List Bool} {fe : α → E} {fxt : α → X × T}
    (hfe : ComputableInPolyTime fe e encE)
    (hfxt : ComputableInPolyTime fxt e (encProd encX encT)) :
    ComputableInPolyTime (fun a => ZKVerifierState.opened (fe a) (fxt a).1 (fxt a).2)
      e (encVer encX encT encE) :=
  ((ComputableInPolyTime.optionSome _).comp ((ComputableInPolyTime.sumInr _ _).comp
    (hfe.prod ((ComputableInPolyTime.optionSome _).comp hfxt)))).of_enc_eq fun _ => rfl

private theorem branch_deliverCommit (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)}
    (hsim : IsPPTOn (encSigmaZKSimIn encX encE) (encProd encT encZ)
      (fun p => simComp p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (Operation := Unit) (encSimCall decX decW decT decE decZ)
      (encSimOut decX decW decT decE decZ)
      (simBranches decX decW decT decZ cfg simComp 3) := by
  let eC := encSimCall decX decW decT decE decZ
  let eRep := (sigmaZKRealNetPort decX decW decT decE decZ).reply
  let eMS := encProd (encOption (encProd encX encT)) (encRawState encX encT encE encZ)
  have hraw := computable_rawView (simCall_s decX decW decT decE decZ)
  have hxt := computable_deliverCommitPayload decX decW decT decE decZ
  have hcomm := computable_verCommitted decX decW decT decE decZ
  have hgetE := (ComputableInPolyTime.optionGetD encE).comp (hcomm.prod (.const (decE.decode [])))
  have hcor0 : IsOraclePPTOn (Operation := Unit) eC (encSimOut decX decW decT decE decZ) _ :=
    pureOracle ((ComputableInPolyTime.const (encIn := eC) (encOut := eRep) (.inr (.inl .ack))).prod
      (computable_mkState (computable_applyOpen.comp hraw.snd'.fst')
        (computable_mkOpened hgetE hxt) hraw.snd'.snd'.snd' hraw.fst'))
  have hens := (isOraclePPTOn_simEnsureTranscript decX decW decE hsim).preprocess
    ((simCall_κ decX decW decT decE decZ).prod
      ((simCall_rb decX decW decT decE decZ).prod (simCall_s decX decW decT decE decZ)))
  have hr1 := ComputableInPolyTime.fst eC eMS
  have hr2 := ComputableInPolyTime.snd eC eMS
  have hmsR := computable_rawView hr2.snd'
  have hupd := (ComputableInPolyTime.const (encIn := encProd eC eMS) (encOut := eRep)
      (.inr (.inl .ack))).prod
    (computable_mkState (computable_applyOpen.comp hmsR.snd'.fst')
      (computable_mkOpened (hgetE.comp hr1) (hxt.comp hr1)) hmsR.snd'.snd'.snd' hmsR.fst')
  have hhon0 := hens.map_with (output := encSimOut decX decW decT decE decZ)
    (f := fun x ms =>
      let xt := deliverCommitPayload decX decT x.2.1
      let e :=
        (match x.2.2.verifier with | .committed e => some e | _ => none).getD (decE.decode [])
      if decide (ms.1 = some xt) = true then
        ((.inr (.inl .ack) : SigmaZKRealR X T E Z),
          { fcom := ms.2.fcom.applyOpen, verifier := .opened e xt.1 xt.2,
            simTranscript := ms.2.simTranscript, respSent := ms.2.respSent })
      else ((.inr (.inl .ack) : SigmaZKRealR X T E Z), ms.2))
    (((hr2.fst'.decide_eq' ((ComputableInPolyTime.optionSome _).comp (hxt.comp hr1))).ite'
      hupd ((ComputableInPolyTime.const (encIn := encProd eC eMS) (encOut := eRep)
        (.inr (.inl .ack))).prod hr2.snd')).of_enc_eq fun _ => rfl)
  have hackP := isOraclePPTOn_ack decX decW decT decE decZ
  refine congr_prog (IsOraclePPTOn.cond (computable_memCorrupted decX decW decT decE decZ 1) hackP
    (IsOraclePPTOn.cond hcomm.optionIsSome
      (IsOraclePPTOn.cond (computable_memCorrupted decX decW decT decE decZ 0) hcor0 hhon0)
      hackP)) fun x => ?_
  rcases x with ⟨p, q, ⟨_, v, _, _⟩⟩
  by_cases h1 : (1 : Fin 2) ∈ p.corrupted
  · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
      h1, ↓reduceIte, decide_true]; rfl
  · cases v with
    | committed e =>
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted
      · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
          h1, h0, ↓reduceIte, decide_false, decide_true, Bool.false_eq_true,
          Option.isSome_some]; rfl
      · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_bind, h1, h0, decide_eq_true_eq, Option.isSome_some, ↓reduceIte,
          Option.getD_some]
        exact (bind_pure_comp _ _).symm.trans
          (congrArg (Bind.bind _) (funext fun ms => by split_ifs <;> rfl))
    | _ =>
      simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        h1, ↓reduceIte, decide_false, Bool.false_eq_true, Option.isSome_none]; rfl

private theorem isOraclePPTOn_queryBack {α : Type} {e : α ↪ List Bool}
    {lim : α → ℕ} {bq : α → ZKBackdoor X}
    (hlim : ComputableInPolyTime lim e encUnary)
    (hbq : ComputableInPolyTime bq e (zkBackPort decX).query) :
    IsOraclePPTOn (Operation := Unit) e encUnit
      (fun a => (fun _ => ()) <$>
        ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) (lim a)
          (ProbOracleComp.query (spec := FzkMembershipNetSpec X W) (.inr (bq a)))) :=
  congr_prog ((IsOraclePPTOn.query_take ()
      ((ComputableInPolyTime.sumInr (zkPartyPort decX decW).query
        (zkBackPort decX).query).comp hbq).encoding_comp hlim).map (.const ()))
    fun _ => by
      simp [zkIdealNetPort, WordPort.sum, ProbOracleComp.lowerWith, WordInterface.lowerQuery,
        WordInterface.net, map_eq_bind_pure_comp, bind_assoc]

private theorem computable_deliverRespPayload :
    ComputableInPolyTime (fun x : SimCall W X T E Z => deliverRespPayload decZ x.2.1)
      (encSimCall decX decW decT decE decZ) encZ :=
  ((ComputableInPolyTime.sumElim (.const (decZ.decode [])) (ComputableInPolyTime.sumElim
    ((ComputableInPolyTime.sumElim (.const (decZ.decode []))
      (ComputableInPolyTime.sumElim (.const (decZ.decode [])) .id')).comp
      (ComputableInPolyTime.id'.of_enc_eq (g := SigmaZKNetQ.equivSum) fun _ => rfl))
    (.const (decZ.decode [])))).comp (simCall_q decX decW decT decE decZ)).of_enc_eq
      fun ⟨_, q, _⟩ => by rcases q with _ | (_ | _ | ⟨_, _⟩ | _ | _) | _ <;> rfl

private theorem computable_verOpened :
    ComputableInPolyTime
      (fun x : SimCall W X T E Z => match x.2.2.verifier with
        | .opened e a t => some (e, a, t) | _ => none)
      (encSimCall decX decW decT decE decZ) (encOption (encProd encE (encProd encX encT))) := by
  have ha := computable_verActive decX decW decT decE decZ
  exact (by fun_prop : ComputableInPolyTime
      (fun x : SimCall W X T E Z => (match x.2.2.verifier with
        | .committed e => some (e, none) | .opened e a t => some (e, some (a, t)) | _ => none).elim
        none fun eo => eo.2.map fun xt => (eo.1, xt))
      (encSimCall decX decW decT decE decZ)
      (encOption (encProd encE (encProd encX encT)))).of_enc_eq
    fun ⟨_, _, ⟨_, v, _, _⟩⟩ => by cases v <;> rfl

private theorem computable_setVerDone {fs : SimCall W X T E Z → SigmaZKSimState X T E Z}
    (hfs : ComputableInPolyTime fs (encSimCall decX decW decT decE decZ)
      (encRawState encX encT encE encZ))
    {fox : SimCall W X T E Z → Option X}
    (hfox : ComputableInPolyTime fox (encSimCall decX decW decT decE decZ) (encOption encX)) :
    ComputableInPolyTime (fun x => (.inr (.inl .ack), { fs x with verifier := .done (fox x) }))
      (encSimCall decX decW decT decE decZ) (encSimOut decX decW decT decE decZ) :=
  let hr := computable_rawView hfs
  (ComputableInPolyTime.const (encIn := encSimCall decX decW decT decE decZ)
      (encOut := (sigmaZKRealNetPort decX decW decT decE decZ).reply) (.inr (.inl .ack))).prod
    (computable_mkState hr.snd'.fst'
      (((ComputableInPolyTime.optionSome _).comp
        ((ComputableInPolyTime.sumInl _ _).comp hfox)).of_enc_eq fun _ => rfl)
      hr.snd'.snd'.snd' hr.fst')

private theorem branch_deliverResp (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z))
    (hver : ComputableInPolyTime
      (fun p : ℕ × X × T × E × Z => (cfg.proto p.1).verify p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encSigmaZKVerifyIn encX encT encE encZ) encBool) :
    IsOraclePPTOn (Operation := Unit) (encSimCall decX decW decT decE decZ)
      (encSimOut decX decW decT decE decZ)
      (simBranches decX decW decT decZ cfg simComp 5) := by
  let eC := encSimCall decX decW decT decE decZ
  let dfltOp := (decE.decode [], decX.decode [], decT.decode [])
  let openX (x : SimCall W X T E Z) : X :=
    ((match x.2.2.verifier with | .opened e a t => some (e, a, t) | _ => none).getD dfltOp).2.1
  have hrb := simCall_rb decX decW decT decE decZ; have hs := simCall_s decX decW decT decE decZ
  have hz := computable_deliverRespPayload decX decW decT decE decZ
  have hop := computable_verOpened decX decW decT decE decZ
  have heat := (ComputableInPolyTime.optionGetD _).comp (hop.prod (.const dfltOp))
  have hvf := hver.comp ((simCall_κ decX decW decT decE decZ).prod
    (heat.snd'.fst'.prod (heat.snd'.snd'.prod (heat.fst'.prod hz))))
  have hsomeX := (ComputableInPolyTime.optionSome encX).comp heat.snd'.fst'
  have hcp := isOraclePPTOn_queryBack decX decW hrb
    (((ComputableInPolyTime.sumInr encBool encX).comp heat.snd'.fst').of_enc_eq
      (g := fun x => ZKBackdoor.corruptProve (openX x)) fun _ => rfl)
  have hdel := isOraclePPTOn_queryBack decX decW hrb (.const ZKBackdoor.deliver)
  have hresp := (computable_simEnsureResp encX encT encE encZ).comp hs
  have hackP := isOraclePPTOn_ack decX decW decT decE decZ
  have hcorOk := (hcp.bind_with (second := fun x _ => (fun _ => ()) <$>
      ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) x.1.replyBound
        (ProbOracleComp.query (spec := FzkMembershipNetSpec X W) (.inr ZKBackdoor.deliver)))
      (hdel.preprocess (ComputableInPolyTime.fst eC encUnit))).map_with
    (f := fun x _ => ((.inr (.inl .ack) : SigmaZKRealR X T E Z),
      { x.2.2 with verifier := .done (some (openX x)) }))
    (((computable_setVerDone decX decW decT decE decZ hs hsomeX).comp
      (ComputableInPolyTime.fst eC encUnit)).of_enc_eq fun _ => rfl)
  have hhonOk := hdel.map_with
    (f := fun x _ => ((.inr (.inl .ack) : SigmaZKRealR X T E Z),
      { (simEnsureResp x.2.2).2 with verifier := .done (some (openX x)) }))
    (((computable_setVerDone decX decW decT decE decZ hresp.snd' hsomeX).comp
      (ComputableInPolyTime.fst eC encUnit)).of_enc_eq fun _ => rfl)
  refine congr_prog (IsOraclePPTOn.cond (computable_memCorrupted decX decW decT decE decZ 1) hackP
    (IsOraclePPTOn.cond hop.optionIsSome
      (IsOraclePPTOn.cond (computable_memCorrupted decX decW decT decE decZ 0)
        (IsOraclePPTOn.cond hvf hcorOk
          (pureOracle (computable_setVerDone decX decW decT decE decZ hs (.const none))))
        (IsOraclePPTOn.cond (hresp.fst'.decide_eq' ((ComputableInPolyTime.optionSome encZ).comp hz))
          (IsOraclePPTOn.cond hvf hhonOk
            (pureOracle (computable_setVerDone decX decW decT decE decZ hresp.snd' (.const none))))
          (pureOracle ((ComputableInPolyTime.const (encIn := eC)
            (encOut := (sigmaZKRealNetPort decX decW decT decE decZ).reply)
            (.inr (.inl .ack))).prod hresp.snd'))))
      hackP)) fun x => ?_
  rcases x with ⟨p, _, ⟨_, v, _, _⟩⟩
  by_cases h1 : (1 : Fin 2) ∈ p.corrupted
  · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
      h1, ↓reduceIte, decide_true]; rfl
  · cases v with
    | opened e a t =>
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;>
        simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
          openX, h1, h0, Option.isSome_some, Option.getD_some, decide_eq_true_eq, ↓reduceIte,
          Function.comp_apply] <;>
        split_ifs <;>
        simp only [*, ↓reduceIte, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
          map_eq_bind_pure_comp] <;> rfl
    | _ =>
      simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        h1, ↓reduceIte, decide_false, Bool.false_eq_true, Option.isSome_none]; rfl

private theorem simBranches_eq (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (simComp : ℕ → X → E → ProbComp (T × Z)) (x : SimCall W X T E Z) :
    simBranches decX decW decT decZ cfg simComp (realQTag x.2.1) x =
      ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) x.1.replyBound
        (((sigmaZKSim cfg simComp x.1.secParam x.1.corrupted).handle x.2.1).run x.2.2) := by
  rcases x with ⟨_, ⟨_, _⟩ | (_ | _ | ⟨_, _⟩ | _ | _) | _, _⟩ <;> rfl

private theorem computable_wrapCommitMsg :
    ComputableInPolyTime
      (fun ms : Option (X × T) × SigmaZKSimState X T E Z =>
        ((.inr (.inl (.commitMsg ms.1)) : SigmaZKRealR X T E Z), ms.2))
      (encProd (encOption (encProd encX encT)) (encRawState encX encT encE encZ))
      (encSimOut decX decW decT decE decZ) :=
  (((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInl _ _).comp
    (((ComputableInPolyTime.optionSome _).comp ((ComputableInPolyTime.sumInl _ _).comp
      (ComputableInPolyTime.fst _ _))).of_enc_eq
        (g := fun ms => SigmaZKNetR.commitMsg ms.1) fun _ => rfl)))).prod
    (ComputableInPolyTime.snd _ _)

private theorem computable_wrapRespMsg :
    ComputableInPolyTime
      (fun x : SimCall W X T E Z =>
        ((.inr (.inl (.respMsg (simEnsureResp x.2.2).1)) : SigmaZKRealR X T E Z),
          (simEnsureResp x.2.2).2))
      (encSimCall decX decW decT decE decZ) (encSimOut decX decW decT decE decZ) :=
  let hresp := (computable_simEnsureResp encX encT encE encZ).comp
    (simCall_s decX decW decT decE decZ)
  let hrm0 : ComputableInPolyTime
      (fun x : SimCall W X T E Z => SigmaZKNetR.respMsg (X := X) (T := T)
        (simEnsureResp x.2.2).1)
      (encSimCall decX decW decT decE decZ) (sigmaZKNetPort decX decT decZ).reply :=
    ((ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.sumInr (encOption (encProd encX encT)) (encOption encZ)).comp
        hresp.fst')).of_enc_eq fun _ => rfl
  ((ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInl _ (valComNetPort decE).reply).comp hrm0)).prod hresp.snd'

/-- Uniform strict oracle-PPT certificate for one lowered activation of `sigmaZKSim` over
`encRawState`. -/
theorem isOraclePPTOn_sigmaZKSim_step (cfg : SigmaZKParams W X T E Z)
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {simComp : ℕ → X → E → ProbComp (T × Z)}
    (hver : ComputableInPolyTime
      (fun p : ℕ × X × T × E × Z => (cfg.proto p.1).verify p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encSigmaZKVerifyIn encX encT encE encZ) encBool)
    (hch : IsPPTOn encUnary encE cfg.sampleChallenge)
    (hsim : IsPPTOn (encSigmaZKSimIn encX encE) (encProd encT encZ)
      (fun p => simComp p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (Operation := Unit) (encSimCall decX decW decT decE decZ)
      (encSimOut decX decW decT decE decZ)
      (fun x => ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW))
        x.1.replyBound
        (((sigmaZKSim cfg simComp x.1.secParam x.1.corrupted).handle x.2.1).run x.2.2)) := by
  let eC := encSimCall decX decW decT decE decZ
  let eRep := (sigmaZKRealNetPort decX decW decT decE decZ).reply
  have hq := simCall_q decX decW decT decE decZ
  have hs := simCall_s decX decW decT decE decZ
  have h0C := computable_memCorrupted decX decW decT decE decZ 0
  have hraw := computable_rawView hs
  refine congr_prog (IsOraclePPTOn.finite_cases
    (branch := simBranches decX decW decT decZ cfg simComp)
    ((computable_realQTag decX decW decT decE decZ).comp hq) fun tag => ?_)
    (simBranches_eq decX decW decT decZ cfg simComp)
  fin_cases tag
  · exact congr_prog
      (pureOracle ((ComputableInPolyTime.const (encIn := eC) (encOut := eRep) (.inl none)).prod hs))
      fun _ => rfl
  · exact branch_initChallenge decX decW decT decE decZ cfg simComp hch
  · have hens := (isOraclePPTOn_simEnsureTranscript decX decW decE hsim).preprocess
      ((simCall_κ decX decW decT decE decZ).prod ((simCall_rb decX decW decT decE decZ).prod hs))
    refine congr_prog (IsOraclePPTOn.cond h0C
      (pureOracle ((ComputableInPolyTime.const (encIn := eC) (encOut := eRep)
        (.inr (.inl (.commitMsg none)))).prod hs))
      (hens.map (computable_wrapCommitMsg decX decW decT decE decZ))) fun x => ?_
    by_cases h0 : (0 : Fin 2) ∈ x.1.corrupted
    · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        h0, ↓reduceIte, decide_true]; rfl
    · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        h0, ↓reduceIte, decide_false, Bool.false_eq_true, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure]
      exact (bind_pure_comp _ _).symm
  · exact branch_deliverCommit decX decW decT decE decZ cfg hsim
  · refine congr_prog (IsOraclePPTOn.cond h0C
      (pureOracle ((ComputableInPolyTime.const (encIn := eC) (encOut := eRep)
        (.inr (.inl (.respMsg none)))).prod hs))
      (pureOracle (computable_wrapRespMsg decX decW decT decE decZ))) fun x => ?_
    by_cases h0 : (0 : Fin 2) ∈ x.1.corrupted
    · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        h0, ↓reduceIte, decide_true]; rfl
    · simp only [simBranches, reconstructRealQ, sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        h0, ↓reduceIte, decide_false, Bool.false_eq_true]; rfl
  · exact branch_deliverResp decX decW decT decE decZ cfg simComp hver
  · have hrq : ComputableInPolyTime (fun x : SimCall W X T E Z => valComPayload x.2.1)
        eC (valComNetPort decE).query :=
      ((ComputableInPolyTime.sumElim (.const (.inr .query))
        (ComputableInPolyTime.sumElim (.const (.inr .query)) .id')).comp hq).of_enc_eq
        fun ⟨_, q, _⟩ => by rcases q with _ | _ | _ <;> rfl
    have hsr := (computable_valComStepRouted decE).comp
      ((simCall_C decX decW decT decE decZ).prod (hrq.prod hraw.snd'.fst'))
    exact congr_prog (pureOracle (((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp hsr.fst')).prod
      (computable_mkState hsr.snd' hraw.snd'.snd'.fst' hraw.snd'.snd'.snd' hraw.fst')))
      fun _ => rfl

end SimBranches

end Cslib.Crypto.Protocols.UC.SigmaZKInternal

end
