/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimBounds
import CslibFrontier.Tactic.RealizePPT

/-!
# Codec and Pure-Helper Polynomial-Time Certificates for `sigmaZKSim`

Internal building blocks (`Cslib.Crypto.Protocols.UC.SigmaZKInternal`) split out of `SimStep.lean`
so every module stays concise: certifies the pre-padded state codec conversions
(`computable_decodeToRaw`, `computable_rawToPadded`), the pure `fcomVal` routing step
(`computable_valComStepRouted`), and `computable_simEnsureResp` (#8377 / #5293; static corruptions,
pull-based word model).

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.computable_decodeToRaw`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.computable_rawToPadded`: polynomial-time decoding
  and pre-padded re-encoding for `simStateWordCodec`.
* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.computable_valComStepRouted`: polynomial-time
  certificate for `ValComState.stepRouted 1`.
* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.computable_simEnsureResp`: polynomial-time
  certificate for `simEnsureResp`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

open Turing.MultiTapeTM

section CodecPoly

variable {X T E Z : Type}
  {encX : X ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}

/-- Viewing `ValComState E` via `fcomEquiv` is polynomial time under `encFcom`. -/
@[scoped fun_prop]
theorem computable_fcomEquiv :
    ComputableInPolyTime (fcomEquiv (E := E)) (encFcom encE)
      (encSilentOption (encProd encE encPhase)) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

/-- Constructing `ValComState.active` from `(e, phase)` is polynomial time under `encFcom`. -/
@[scoped fun_prop]
theorem computable_mkActive :
    ComputableInPolyTime (fun q : E × CommitmentPhase => ValComState.active q.1 q.2)
      (encProd encE encPhase) (encFcom encE) :=
  (ComputableInPolyTime.optionSome _).of_enc_eq fun _ => rfl

/-- Binary encoding of the cached simulated transcript `Option (X × T × Z)` in `SigmaZKSimState`:
empty word for `none`, or `true` followed by framed `x`, framed `t`, and unframed `z`. -/
abbrev encSimTranscript (encX : X ↪ List Bool) (encT : T ↪ List Bool)
    (encZ : Z ↪ List Bool) : Option (X × T × Z) ↪ List Bool :=
  encSilentOption (encProd encX (encProd encT encZ))

/-- Constructing a `SigmaZKSimState` encoded via `encRawState` from its four fields. -/
@[scoped fun_prop]
theorem computable_mkState {α : Type} {e : α ↪ List Bool}
    {fc : α → ValComState E} {v : α → ZKVerifierState X T E}
    {tr : α → Option (X × T × Z)} {rs : α → Bool}
    (hfc : ComputableInPolyTime fc e (encFcom encE))
    (hv : ComputableInPolyTime v e (encVer encX encT encE))
    (htr : ComputableInPolyTime tr e (encSimTranscript encX encT encZ))
    (hrs : ComputableInPolyTime rs e encBool) :
    ComputableInPolyTime (fun a => (⟨fc a, v a, tr a, rs a⟩ : SigmaZKSimState X T E Z))
      e (encRawState encX encT encE encZ) :=
  (hrs.prod (hfc.prod (hv.prod htr))).of_enc_eq fun _ => rfl

/-- Projecting a `SigmaZKSimState` into its flat `rawEquiv` tuple is polynomial time. -/
@[scoped fun_prop]
theorem computable_rawView {α : Type} {e : α ↪ List Bool}
    {f : α → SigmaZKSimState X T E Z}
    (hf : ComputableInPolyTime f e (encRawState encX encT encE encZ)) :
    ComputableInPolyTime (fun a => rawEquiv (f a)) e
      (encProd encBool (encProd (encFcom encE)
        (encProd (encVer encX encT encE) (encSimTranscript encX encT encZ)))) :=
  hf.of_enc_eq fun _ => rfl

/-- Projecting `SigmaZKSimState.respSent` from `encRawState` is polynomial time. -/
@[scoped fun_prop]
theorem computable_rawState_respSent {α : Type} {e : α ↪ List Bool}
    {f : α → SigmaZKSimState X T E Z}
    (hf : ComputableInPolyTime f e (encRawState encX encT encE encZ)) :
    ComputableInPolyTime (fun a => (f a).respSent) e encBool :=
  (computable_rawView hf).fst'

/-- Projecting `SigmaZKSimState.fcom` from `encRawState` is polynomial time. -/
@[scoped fun_prop]
theorem computable_rawState_fcom {α : Type} {e : α ↪ List Bool}
    {f : α → SigmaZKSimState X T E Z}
    (hf : ComputableInPolyTime f e (encRawState encX encT encE encZ)) :
    ComputableInPolyTime (fun a => (f a).fcom) e (encFcom encE) :=
  (computable_rawView hf).snd'.fst'

/-- Projecting `SigmaZKSimState.verifier` from `encRawState` is polynomial time. -/
@[scoped fun_prop]
theorem computable_rawState_verifier {α : Type} {e : α ↪ List Bool}
    {f : α → SigmaZKSimState X T E Z}
    (hf : ComputableInPolyTime f e (encRawState encX encT encE encZ)) :
    ComputableInPolyTime (fun a => (f a).verifier) e (encVer encX encT encE) :=
  (computable_rawView hf).snd'.snd'.fst'

/-- Projecting `SigmaZKSimState.simTranscript` from `encRawState` is polynomial time. -/
@[scoped fun_prop]
theorem computable_rawState_simTranscript {α : Type} {e : α ↪ List Bool}
    {f : α → SigmaZKSimState X T E Z}
    (hf : ComputableInPolyTime f e (encRawState encX encT encE encZ)) :
    ComputableInPolyTime (fun a => (f a).simTranscript) e
      (encSimTranscript encX encT encZ) :=
  (computable_rawView hf).snd'.snd'.snd'

/-- `ValComState.applyOpen` is polynomial time under `encFcom`. -/
@[scoped fun_prop]
theorem computable_applyOpen :
    ComputableInPolyTime (ValComState.applyOpen (E := E)) (encFcom encE) (encFcom encE) :=
  (by realize_ppt : ComputableInPolyTime
    (fun fc : ValComState E => (fcomEquiv fc).elim .idle fun p =>
      ValComState.active p.1 { p.2 with opened := true })
    (encFcom encE) (encFcom encE)).of_enc_eq fun fc => by cases fc <;> rfl

/-- Decoding an arbitrary state word into `encRawState` is polynomial time. -/
theorem computable_decodeToRaw (padK ds : ℕ)
    (decX : Decoder encX) (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    ComputableInPolyTime (simStateWordCodec padK ds decX decT decE decZ).decode
      encBits (encRawState encX encT encE encZ) := by
  have hd := (decPaddedRep decX decT decE decZ).computableInPolyTime
  exact (by unfold encPaddedRep; realize_ppt : ComputableInPolyTime
    (fun w =>
      let p := (decPaddedRep decX decT decE decZ).decode w
      (⟨p.2.1, p.2.2.1, p.2.2.2.getRight?, p.1⟩ : SigmaZKSimState X T E Z))
    encBits (encRawState encX encT encE encZ)).of_enc_eq fun _ => rfl

/-- Re-encoding `encRawState` into the pre-padded word encoding `encSimState` is polynomial time. -/
theorem computable_rawToPadded (padK ds : ℕ) :
    ComputableInPolyTime (encSimState padK ds encX encT encE encZ)
      (encRawState encX encT encE encZ) encBits := by
  have hpad : ComputableInPolyTime
      (fun fc : ValComState E => match fc with | .idle => 0 | .active e _ => padLen padK ds encE e)
      (encFcom encE) encUnary :=
    (by
      have hlen : ComputableInPolyTime (padLen padK ds encE) encE encUnary := by
        unfold padLen; fun_prop
      realize_ppt : ComputableInPolyTime
        (fun fc : ValComState E => (fcomEquiv fc).elim 0 fun p => padLen padK ds encE p.1)
        (encFcom encE) encUnary).of_enc_eq fun fc => by cases fc <;> rfl
  have htl : ComputableInPolyTime (stateTail padK ds encE)
      (encRawState encX encT encE encZ)
      (encSum encUnary (encProd encX (encProd encT encZ))) :=
    (by realize_ppt : ComputableInPolyTime
      (fun s : SigmaZKSimState X T E Z => s.simTranscript.elim
        (.inl (match s.fcom with | .idle => 0 | .active e _ => padLen padK ds encE e)) Sum.inr)
      (encRawState encX encT encE encZ)
      (encSum encUnary (encProd encX (encProd encT encZ)))).of_enc_eq
      fun ⟨fc, _, tr, _⟩ => by cases tr <;> cases fc <;> rfl
  exact (by unfold encPaddedRep; realize_ppt : ComputableInPolyTime
    (fun s : SigmaZKSimState X T E Z =>
      encPaddedRep encX encT encE encZ (s.respSent, s.fcom, s.verifier, stateTail padK ds encE s))
    (encRawState encX encT encE encZ) encBits).of_enc_eq fun _ => rfl

end CodecPoly

/-! ### Pure `fcomVal` and `simEnsureResp` step certificates -/

section ValComPoly

variable {E : Type} {encE : E ↪ List Bool} (decE : Decoder encE)

private theorem computable_valComView (f : CommitmentPhase → Option Bool) :
    ComputableInPolyTime
      (fun fc : ValComState E => match fc with
        | .idle => none
        | .active e ph => match f ph with
          | none => none | some false => some .receipt | some true => some (.opened e))
      (encFcom encE) (encSilentOption (valComInputPort decE).reply) := by
  have hopened : ComputableInPolyTime (ValComOutput.opened (E := E))
      encE (valComInputPort decE).reply :=
    (ComputableInPolyTime.optionSome encE).of_enc_eq fun _ => rfl
  let mkOut (tag : Option Bool) (e : E) : Option (ValComOutput E) := match tag with
    | none => none | some false => some .receipt | some true => some (.opened e)
  have hbody : ComputableInPolyTime
      (fun q : ValComState E × (E × CommitmentPhase) => mkOut (f q.2.2) q.2.1)
      (encProd (encFcom encE) (encProd encE encPhase))
      (encSilentOption (valComInputPort decE).reply) := by
    refine ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Option Bool))
      (tag := fun q : ValComState E × (E × CommitmentPhase) => f q.2.2)
      (branch := fun tag q => mkOut tag q.2.1) (by realize_ppt) fun tag => ?_
    rcases tag with _ | (_ | _) <;> dsimp only [mkOut] <;> realize_ppt
  exact (by realize_ppt : ComputableInPolyTime
    (fun fc : ValComState E => (fcomEquiv fc).elim none fun p => mkOut (f p.2) p.1)
    (encFcom encE) (encSilentOption (valComInputPort decE).reply)).of_enc_eq
    fun fc => by cases fc <;> rfl

private theorem computable_valComStepInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × ValComInput E) × ValComState E =>
        ValComState.stepInput 1 p.1.1 p.1.2 p.2)
      (encProd (valComPartyPort decE).query (encFcom encE))
      (encProd (valComPartyPort decE).reply (encFcom encE)) := by
  have hrec : ComputableInPolyTime (ValComState.receiverView : ValComState E → _)
      (encFcom encE) (valComPartyPort decE).reply :=
    (computable_valComView decE fun ph =>
      if ph.openDelivered then some true
      else if ph.recDelivered then some false else none).of_enc_eq fun fc => by
        cases fc with
        | idle => rfl
        | active _ ph => rcases ph with ⟨_, _ | _, _ | _⟩ <;> rfl
  have hx : ComputableInPolyTime (ValComInput.equivSum (E := E))
      (valComInputPort decE).query (encSum encE encBool) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  exact (by
    unfold valComPartyPort WordPort.party
    realize_ppt : ComputableInPolyTime
      (fun p : (Fin 2 × ValComInput E) × ValComState E =>
        if decide (p.1.1 = 1) then
          (ValComInput.equivSum p.1.2).elim
            (fun e => (none, (fcomEquiv p.2).elim (.active e ⟨false, false, false⟩) fun _ => p.2))
            (fun b => (none, if b then p.2 else p.2.applyOpen))
        else
          (ValComInput.equivSum p.1.2).elim
            (fun _ => (none, p.2))
            (fun b => (if b then p.2.receiverView else none, p.2)))
      (encProd (valComPartyPort decE).query (encFcom encE))
      (encProd (valComPartyPort decE).reply (encFcom encE))).of_enc_eq fun ⟨⟨i, cx⟩, fc⟩ => by
    by_cases h1 : i = 1 <;> cases cx <;> cases fc <;>
      simp [ValComState.stepInput, ValComState.committed, ValComInput.equivSum, fcomEquiv, h1]

private theorem computable_valComStepBackdoor :
    ComputableInPolyTime
      (fun p : CommitmentBackdoor × ValComState E => ValComState.stepBackdoor p.1 p.2)
      (encProd (valComBackPort decE).query (encFcom encE))
      (encProd (valComBackPort decE).reply (encFcom encE)) := by
  have : Finite CommitmentBackdoor := finite_commitmentBackdoor
  have hback : ComputableInPolyTime (ValComState.backdoorView : ValComState E → _)
      (encFcom encE) (valComBackPort decE).reply :=
    (computable_valComView decE fun ph =>
      if ph.opened then some true else some false).of_enc_eq fun fc => by
      cases fc with | idle => rfl | active _ ph => rcases ph with ⟨_ | _, _, _⟩ <;> rfl
  let eIn := encProd (valComBackPort decE).query (encFcom encE)
  let eOut := encProd (valComBackPort decE).reply (encFcom encE)
  let upd (g : CommitmentPhase → CommitmentPhase) : ValComState E → ValComState E
    | .idle => .idle | .active e ph => .active e (g ph)
  have hupd (g : CommitmentPhase → CommitmentPhase) :
      ComputableInPolyTime (fun p : CommitmentBackdoor × ValComState E =>
          ((none : Option (ValComOutput E)), upd g p.2)) eIn eOut :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : CommitmentBackdoor × ValComState E =>
        ((none : Option (ValComOutput E)),
          (fcomEquiv p.2).elim .idle fun q => ValComState.active q.1 (g q.2)))
      eIn eOut).of_enc_eq fun ⟨_, fc⟩ => by cases fc <;> rfl
  refine (ComputableInPolyTime.finite_cases (tagEncoding := (valComBackPort decE).query)
    (tag := Prod.fst) (branch := fun bq p => ValComState.stepBackdoor bq p.2)
    (by realize_ppt) fun bq => ?_).of_enc_eq fun ⟨_, _⟩ => rfl
  cases bq with
  | query =>
    exact (by realize_ppt : ComputableInPolyTime
      (fun p : CommitmentBackdoor × ValComState E => (p.2.backdoorView, p.2)) eIn eOut)
  | deliverCommit =>
    exact (hupd fun ph => { ph with recDelivered := true }).of_enc_eq
      fun ⟨_, fc⟩ => by cases fc <;> rfl
  | deliverOpen =>
    exact (hupd fun ph =>
      if ph.opened && ph.recDelivered then { ph with openDelivered := true } else ph).of_enc_eq
      fun ⟨_, fc⟩ => by cases fc with | idle => rfl | active _ ph =>
        rcases ph with ⟨_ | _, _ | _, _⟩ <;> rfl

/-- Polynomial-time certificate for `ValComState.stepRouted 1` over `valComNetPort`. -/
@[scoped fun_prop]
theorem computable_valComStepRouted :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × RoutedNetQ 2 (ValComInput E) CommitmentBackdoor × ValComState E =>
        ValComState.stepRouted 1 p.1 p.2.1 p.2.2)
      (encProd (encFinite (Finset (Fin 2))) (encProd (valComNetPort decE).query (encFcom encE)))
      (encProd (valComNetPort decE).reply (encFcom encE)) := by
  have hIn := computable_valComStepInput decE
  have hBack := computable_valComStepBackdoor decE
  exact (by
    unfold valComNetPort WordPort.sum
    realize_ppt : ComputableInPolyTime
      (fun p : Finset (Fin 2) × RoutedNetQ 2 (ValComInput E) CommitmentBackdoor × ValComState E =>
        p.2.1.elim
          (fun q =>
            if decide (q.1 ∈ p.1) then
              let r := ValComState.stepInput 1 q.1 q.2 p.2.2
              ((.inl r.1 : RoutedNetR (ValComOutput E) (Option (ValComOutput E))), r.2)
            else ((.inl none : RoutedNetR (ValComOutput E) (Option (ValComOutput E))), p.2.2))
          (fun bq =>
            let r := ValComState.stepBackdoor bq p.2.2
            ((.inr r.1 : RoutedNetR (ValComOutput E) (Option (ValComOutput E))), r.2)))
      (encProd (encFinite (Finset (Fin 2))) (encProd (valComNetPort decE).query (encFcom encE)))
      (encProd (valComNetPort decE).reply (encFcom encE))).of_enc_eq fun ⟨C, rq, _⟩ => by
    rcases rq with ⟨i, _⟩ | _
    · by_cases hi : i ∈ C <;> simp [ValComState.stepRouted, valComNetPort, WordPort.sum, hi]
    · rfl

end ValComPoly

/-- Polynomial-time certificate for `simEnsureResp` under `encRawState`. -/
@[scoped fun_prop]
theorem computable_simEnsureResp {X T E Z : Type}
    (encX : X ↪ List Bool) (encT : T ↪ List Bool) (encE : E ↪ List Bool) (encZ : Z ↪ List Bool) :
    ComputableInPolyTime (simEnsureResp (X := X) (T := T) (E := E) (Z := Z))
      (encRawState encX encT encE encZ)
      (encProd (encSilentOption encZ) (encRawState encX encT encE encZ)) := by
  exact (by realize_ppt : ComputableInPolyTime
    (fun s : SigmaZKSimState X T E Z =>
      let openDel := (fcomEquiv s.fcom).elim false fun p => p.2.openDelivered
      let getZ := s.simTranscript.elim none fun xtz => some xtz.2.2
      if s.respSent then (getZ, s)
      else if s.simTranscript.isSome && openDel then (getZ, { s with respSent := true })
      else (none, s))
    (encRawState encX encT encE encZ)
    (encProd (encSilentOption encZ) (encRawState encX encT encE encZ))).of_enc_eq fun s => by
    rcases s with ⟨_ | ⟨_, ph⟩, _, _ | ⟨_, _, _⟩, _ | _⟩ <;>
      (try cases ph.openDelivered) <;> rfl

end Cslib.Crypto.Protocols.UC.SigmaZKInternal

end
