/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.SimBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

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
theorem computable_fcomEquiv :
    ComputableInPolyTime (fcomEquiv (E := E)) (encFcom encE)
      (encSilentOption (encProd encE encPhase)) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

/-- Constructing `ValComState.active` from `(e, phase)` is polynomial time under `encFcom`. -/
theorem computable_mkActive :
    ComputableInPolyTime (fun q : E × CommitmentPhase => ValComState.active q.1 q.2)
      (encProd encE encPhase) (encFcom encE) :=
  (ComputableInPolyTime.optionSome _).of_enc_eq fun _ => rfl

/-- Constructing a `SigmaZKSimState` encoded via `encRawState` from its four fields. -/
theorem computable_mkState {α : Type} {e : α ↪ List Bool}
    {fc : α → ValComState E} {v : α → ZKVerifierState X T E}
    {tr : α → Option (X × T × Z)} {rs : α → Bool}
    (hfc : ComputableInPolyTime fc e (encFcom encE))
    (hv : ComputableInPolyTime v e (encVer encX encT encE))
    (htr : ComputableInPolyTime tr e (encSilentOption (encProd encX (encProd encT encZ))))
    (hrs : ComputableInPolyTime rs e encBool) :
    ComputableInPolyTime (fun a => (⟨fc a, v a, tr a, rs a⟩ : SigmaZKSimState X T E Z))
      e (encRawState encX encT encE encZ) :=
  (hrs.prod (hfc.prod (hv.prod htr))).of_enc_eq fun _ => rfl

/-- Projecting a `SigmaZKSimState` into its flat `rawEquiv` tuple is polynomial time. -/
theorem computable_rawView {α : Type} {e : α ↪ List Bool}
    {f : α → SigmaZKSimState X T E Z}
    (hf : ComputableInPolyTime f e (encRawState encX encT encE encZ)) :
    ComputableInPolyTime (fun a => rawEquiv (f a)) e
      (encProd encBool (encProd (encFcom encE)
        (encProd (encVer encX encT encE) (encSilentOption (encProd encX (encProd encT encZ)))))) :=
  hf.of_enc_eq fun _ => rfl

/-- `ValComState.applyOpen` is polynomial time under `encFcom`. -/
theorem computable_applyOpen :
    ComputableInPolyTime (ValComState.applyOpen (E := E)) (encFcom encE) (encFcom encE) :=
  let hs : ComputableInPolyTime
      (fun q : ValComState E × (E × CommitmentPhase) =>
        ValComState.active q.2.1 { q.2.2 with opened := true })
      (encProd (encFcom encE) (encProd encE encPhase)) (encFcom encE) :=
    computable_mkActive.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
        ((ComputableInPolyTime.of_finite fun ph : CommitmentPhase =>
            { ph with opened := true }).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  (computable_fcomEquiv.optionElimWithInput
    (body := fun _ p => ValComState.active p.1 { p.2 with opened := true })
    (.const (ValComState.idle : ValComState E)) hs).of_enc_eq fun fc => by cases fc <;> rfl

/-- Decoding an arbitrary state word into `encRawState` is polynomial time. -/
theorem computable_decodeToRaw (padK ds : ℕ)
    (decX : Decoder encX) (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    ComputableInPolyTime (simStateWordCodec padK ds decX decT decE decZ).decode
      encBits (encRawState encX encT encE encZ) := by
  have hd := (decPaddedRep decX decT decE decZ).computableInPolyTime
  have hr : ComputableInPolyTime
      (fun p : Bool × ValComState E × ZKVerifierState X T E × (ℕ ⊕ (X × T × Z)) =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.getRight?))
      (encPaddedRep encX encT encE encZ)
      (encProd encBool (encProd (encFcom encE)
        (encProd (encVer encX encT encE)
          (encSilentOption (encProd encX (encProd encT encZ)))))) := by
    unfold encPaddedRep; fun_prop
  exact (hr.comp hd).of_enc_eq fun _ => rfl

/-- Re-encoding `encRawState` into the pre-padded word encoding `encSimState` is polynomial time. -/
theorem computable_rawToPadded (padK ds : ℕ) :
    ComputableInPolyTime (encSimState padK ds encX encT encE encZ)
      (encRawState encX encT encE encZ) encBits := by
  have hraw := computable_rawView (encX := encX) (encT := encT) (encE := encE) (encZ := encZ)
    ComputableInPolyTime.id'
  have hpad : ComputableInPolyTime
      (fun fc : ValComState E => match fc with | .idle => 0 | .active e _ => padLen padK ds encE e)
      (encFcom encE) encUnary := by
    have hbody : ComputableInPolyTime
        (fun q : ValComState E × (E × CommitmentPhase) => padLen padK ds encE q.2.1)
        (encProd (encFcom encE) (encProd encE encPhase)) encUnary := by
      unfold padLen
      have _ : ComputableInPolyTime (fun q : ValComState E × (E × CommitmentPhase) =>
          (encE q.2.1).length) (encProd (encFcom encE) (encProd encE encPhase)) encUnary := by
        fun_prop
      fun_prop
    exact (computable_fcomEquiv.optionElimWithInput
      (body := fun _ p => padLen padK ds encE p.1) (.const 0) hbody).of_enc_eq
      fun fc => by cases fc <;> rfl
  have htl : ComputableInPolyTime (stateTail padK ds encE)
      (encRawState encX encT encE encZ)
      (encSum encUnary (encProd encX (encProd encT encZ))) :=
    (hraw.snd'.snd'.snd'.optionElimWithInput (body := fun _ xtz => Sum.inr xtz)
      ((ComputableInPolyTime.sumInl _ _).comp (hpad.comp hraw.snd'.fst'))
      ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.snd _ _))).of_enc_eq
      fun ⟨fc, _, tr, _⟩ => by cases tr <;> cases fc <;> rfl
  exact (hraw.fst'.prod (hraw.snd'.fst'.prod (hraw.snd'.snd'.fst'.prod htl))).encoding_comp
    |>.of_enc_eq fun _ => rfl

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
  let mkOut (tag : Option Bool) (e : E) : Option (ValComOutput E) := match tag with
    | none => none | some false => some .receipt | some true => some (.opened e)
  have hbody : ComputableInPolyTime
      (fun q : ValComState E × (E × CommitmentPhase) => mkOut (f q.2.2) q.2.1)
      (encProd (encFcom encE) (encProd encE encPhase))
      (encSilentOption (valComInputPort decE).reply) := by
    refine ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Option Bool))
      (tag := fun q : ValComState E × (E × CommitmentPhase) => f q.2.2)
      (branch := fun tag q => mkOut tag q.2.1)
      ((ComputableInPolyTime.of_finite f).comp
        ((ComputableInPolyTime.snd encE encPhase).comp
          (ComputableInPolyTime.snd (encFcom encE) (encProd encE encPhase)))) fun tag => ?_
    rcases tag with _ | (_ | _)
    · exact .const none
    · exact .const (some ValComOutput.receipt)
    · exact (ComputableInPolyTime.optionSome _).comp
        (((ComputableInPolyTime.optionSome encE).comp
          ((ComputableInPolyTime.fst encE encPhase).comp
            (ComputableInPolyTime.snd (encFcom encE) (encProd encE encPhase)))).of_enc_eq
          fun _ => rfl)
  exact (computable_fcomEquiv.optionElimWithInput (body := fun _ p => mkOut (f p.2) p.1)
    (.const none) hbody).of_enc_eq fun fc => by cases fc <;> rfl

private theorem computable_valComStepInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × ValComInput E) × ValComState E =>
        ValComState.stepInput 1 p.1.1 p.1.2 p.2)
      (encProd (valComPartyPort decE).query (encFcom encE))
      (encProd (valComPartyPort decE).reply (encFcom encE)) := by
  let eIn := encProd (valComPartyPort decE).query (encFcom encE)
  have hrec : ComputableInPolyTime (ValComState.receiverView : ValComState E → _)
      (encFcom encE) (valComPartyPort decE).reply :=
    (computable_valComView decE fun ph =>
      if ph.openDelivered then some true
      else if ph.recDelivered then some false else none).of_enc_eq fun fc => by
        cases fc with
        | idle => rfl
        | active _ ph => rcases ph with ⟨_, _ | _, _ | _⟩ <;> rfl
  have hi : ComputableInPolyTime (fun p : (Fin 2 × ValComInput E) × ValComState E =>
      decide (p.1.1 = 1)) eIn encBool :=
    (ComputableInPolyTime.of_finite fun i : Fin 2 => decide (i = 1)).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hx : ComputableInPolyTime (fun p : (Fin 2 × ValComInput E) × ValComState E =>
      ValComInput.equivSum p.1.2) eIn (encSum encE encBool) :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ => rfl
  have hsnd := ComputableInPolyTime.snd (valComPartyPort decE).query (encFcom encE)
  have hnoneE : ComputableInPolyTime
      (fun _ : ((Fin 2 × ValComInput E) × ValComState E) × E => (none : Option (ValComOutput E)))
      (encProd eIn encE) (valComPartyPort decE).reply := .const none
  have hnoneB : ComputableInPolyTime
      (fun _ : ((Fin 2 × ValComInput E) × ValComState E) × Bool => (none : Option (ValComOutput E)))
      (encProd eIn encBool) (valComPartyPort decE).reply := .const none
  have hcom := (computable_fcomEquiv.comp (hsnd.comp (ComputableInPolyTime.fst eIn encE)))
    |>.optionElimWithInput (body := fun p _ => p.1.2)
      (computable_mkActive.comp
        ((ComputableInPolyTime.snd eIn encE).prod (.const ⟨false, false, false⟩)))
      (hsnd.comp ((ComputableInPolyTime.fst eIn encE).comp (ComputableInPolyTime.fst _ _)))
  have hs1 := hx.sumElimWithInput
    (left := fun p e => (none, (fcomEquiv p.2).elim (.active e ⟨false, false, false⟩)
      fun _ => p.2))
    (right := fun p b => (none, if b then p.2 else p.2.applyOpen))
    (hnoneE.prod hcom)
    (hnoneB.prod ((ComputableInPolyTime.snd eIn encBool).ite'
      (hsnd.comp (ComputableInPolyTime.fst eIn encBool))
      (computable_applyOpen.comp (hsnd.comp (ComputableInPolyTime.fst eIn encBool)))))
  have hs0 := hx.sumElimWithInput
    (left := fun p _ => (none, p.2))
    (right := fun p b => (if b then p.2.receiverView else none, p.2))
    (hnoneE.prod (hsnd.comp (ComputableInPolyTime.fst eIn encE)))
    (((ComputableInPolyTime.snd eIn encBool).ite'
      (hrec.comp (hsnd.comp (ComputableInPolyTime.fst eIn encBool)))
      hnoneB).prod (hsnd.comp (ComputableInPolyTime.fst eIn encBool)))
  exact (hi.ite' hs1 hs0).of_enc_eq fun ⟨⟨i, cx⟩, fc⟩ => by
    by_cases h1 : i = 1 <;> cases cx <;> cases fc <;>
      simp [ValComState.stepInput, ValComState.committed, ValComInput.equivSum, fcomEquiv, h1]

private theorem computable_valComStepBackdoor :
    ComputableInPolyTime
      (fun p : CommitmentBackdoor × ValComState E => ValComState.stepBackdoor p.1 p.2)
      (encProd (valComBackPort decE).query (encFcom encE))
      (encProd (valComBackPort decE).reply (encFcom encE)) := by
  have : Finite CommitmentBackdoor := finite_commitmentBackdoor
  let eIn := encProd (valComBackPort decE).query (encFcom encE)
  have hback : ComputableInPolyTime (ValComState.backdoorView : ValComState E → _)
      (encFcom encE) (valComBackPort decE).reply :=
    (computable_valComView decE fun ph =>
      if ph.opened then some true else some false).of_enc_eq fun fc => by
      cases fc with | idle => rfl | active _ ph => rcases ph with ⟨_ | _, _, _⟩ <;> rfl
  have updPhase (g : CommitmentPhase → CommitmentPhase) :
      ComputableInPolyTime (fun p : CommitmentBackdoor × ValComState E =>
          match p.2 with | .idle => .idle | .active e ph => .active e (g ph))
        eIn (encFcom encE) :=
    ((computable_fcomEquiv.comp (ComputableInPolyTime.snd _ _)).optionElimWithInput
      (body := fun _ q => ValComState.active q.1 (g q.2))
      (.const (ValComState.idle : ValComState E))
      (computable_mkActive.comp (((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd _ _)).prod ((ComputableInPolyTime.of_finite g).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))))).of_enc_eq
      fun ⟨_, fc⟩ => by cases fc <;> rfl
  have hnone : ComputableInPolyTime
      (fun _ : CommitmentBackdoor × ValComState E => (none : Option (ValComOutput E)))
      eIn (valComBackPort decE).reply := .const none
  refine (ComputableInPolyTime.finite_cases (tagEncoding := (valComBackPort decE).query)
    (tag := Prod.fst) (branch := fun bq p => ValComState.stepBackdoor bq p.2)
    (ComputableInPolyTime.fst _ _) fun bq => ?_).of_enc_eq fun ⟨_, _⟩ => rfl
  cases bq with
  | query => exact (hback.comp (ComputableInPolyTime.snd _ _)).prod (ComputableInPolyTime.snd _ _)
  | deliverCommit =>
    exact (hnone.prod (updPhase fun ph => { ph with recDelivered := true })).of_enc_eq
      fun ⟨_, fc⟩ => by cases fc <;> rfl
  | deliverOpen =>
    exact (hnone.prod (updPhase fun ph =>
      if ph.opened && ph.recDelivered then { ph with openDelivered := true } else ph)).of_enc_eq
      fun ⟨_, fc⟩ => by
        cases fc with | idle => rfl | active _ ph =>
          rcases ph with ⟨_ | _, _ | _, _⟩ <;> rfl

/-- Polynomial-time certificate for `ValComState.stepRouted 1` over `valComNetPort`. -/
theorem computable_valComStepRouted :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × RoutedNetQ 2 (ValComInput E) CommitmentBackdoor × ValComState E =>
        ValComState.stepRouted 1 p.1 p.2.1 p.2.2)
      (encProd (encFinite (Finset (Fin 2))) (encProd (valComNetPort decE).query (encFcom encE)))
      (encProd (valComNetPort decE).reply (encFcom encE)) := by
  let eAll := encProd (encFinite (Finset (Fin 2)))
    (encProd (valComNetPort decE).query (encFcom encE))
  let hstL := (ComputableInPolyTime.snd (valComNetPort decE).query (encFcom encE)).comp
    ((ComputableInPolyTime.snd (encFinite (Finset (Fin 2))) _).comp
      (ComputableInPolyTime.fst eAll (valComPartyPort decE).query))
  let hstR := (ComputableInPolyTime.snd (valComNetPort decE).query (encFcom encE)).comp
    ((ComputableInPolyTime.snd (encFinite (Finset (Fin 2))) _).comp
      (ComputableInPolyTime.fst eAll (valComBackPort decE).query))
  have hmem : ComputableInPolyTime
      (fun q : (Finset (Fin 2) × RoutedNetQ 2 (ValComInput E) CommitmentBackdoor × ValComState E) ×
          (Fin 2 × ValComInput E) => decide (q.2.1 ∈ q.1.1))
      (encProd eAll (valComPartyPort decE).query) encBool :=
    (ComputableInPolyTime.of_finite fun p : Finset (Fin 2) × Fin 2 => decide (p.2 ∈ p.1)).comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have hleft := (computable_valComStepInput decE).comp
    ((ComputableInPolyTime.snd eAll (valComPartyPort decE).query).prod hstL)
  have hright := (computable_valComStepBackdoor decE).comp
    ((ComputableInPolyTime.snd eAll (valComBackPort decE).query).prod hstR)
  let fL (p : Finset (Fin 2) × RoutedNetQ 2 (ValComInput E) CommitmentBackdoor × ValComState E)
      (q : Fin 2 × ValComInput E) :
      RoutedNetR (ValComOutput E) (Option (ValComOutput E)) × ValComState E :=
    if q.1 ∈ p.1 then let r := ValComState.stepInput 1 q.1 q.2 p.2.2; (.inl r.1, r.2)
    else (.inl none, p.2.2)
  let fR (p : Finset (Fin 2) × RoutedNetQ 2 (ValComInput E) CommitmentBackdoor × ValComState E)
      (bq : CommitmentBackdoor) :
      RoutedNetR (ValComOutput E) (Option (ValComOutput E)) × ValComState E :=
    let r := ValComState.stepBackdoor bq p.2.2; (.inr r.1, r.2)
  have hL : ComputableInPolyTime (fun x => fL x.1 x.2) (encProd eAll (valComPartyPort decE).query)
      (encProd (valComNetPort decE).reply (encFcom encE)) :=
    (hmem.ite'
      (((ComputableInPolyTime.sumInl _ _).comp hleft.fst').prod hleft.snd')
      ((ComputableInPolyTime.const (encIn := encProd eAll (valComPartyPort decE).query)
        (encOut := (valComNetPort decE).reply) (.inl none)).prod hstL)).of_enc_eq fun ⟨p, q⟩ => by
      by_cases h : q.1 ∈ p.1 <;> simp [fL, h, valComNetPort, WordPort.sum]
  have hR : ComputableInPolyTime (fun x => fR x.1 x.2) (encProd eAll (valComBackPort decE).query)
      (encProd (valComNetPort decE).reply (encFcom encE)) :=
    (((ComputableInPolyTime.sumInr (valComPartyPort decE).reply _).comp hright.fst').prod
      hright.snd').of_enc_eq fun _ => rfl
  exact (((ComputableInPolyTime.fst (valComNetPort decE).query (encFcom encE)).comp
      (ComputableInPolyTime.snd (encFinite (Finset (Fin 2))) _)).sumElimWithInput
    (left := fL) (right := fR) hL hR).of_enc_eq fun ⟨C, rq, _⟩ => by
      rcases rq with ⟨i, _⟩ | _
      · by_cases hi : i ∈ C <;> simp [fL, ValComState.stepRouted, valComNetPort, WordPort.sum, hi]
      · rfl

end ValComPoly

/-- Polynomial-time certificate for `simEnsureResp` under `encRawState`. -/
theorem computable_simEnsureResp {X T E Z : Type}
    (encX : X ↪ List Bool) (encT : T ↪ List Bool) (encE : E ↪ List Bool) (encZ : Z ↪ List Bool) :
    ComputableInPolyTime (simEnsureResp (X := X) (T := T) (E := E) (Z := Z))
      (encRawState encX encT encE encZ)
      (encProd (encSilentOption encZ) (encRawState encX encT encE encZ)) := by
  let eS := encRawState encX encT encE encZ
  have hraw := computable_rawView (encX := encX) (encT := encT) (encE := encE) (encZ := encZ)
    ComputableInPolyTime.id'
  have hopen : ComputableInPolyTime
      (fun s : SigmaZKSimState X T E Z => match s.fcom with
        | .idle => false | .active _ ph => ph.openDelivered) eS encBool :=
    ((computable_fcomEquiv.comp hraw.snd'.fst').optionElimWithInput
      (body := fun _ p => p.2.openDelivered) (.const false)
      ((ComputableInPolyTime.of_finite CommitmentPhase.openDelivered).comp
        ((ComputableInPolyTime.snd encE encPhase).comp
          (ComputableInPolyTime.snd eS (encProd encE encPhase))))).of_enc_eq
      fun ⟨fc, _, _, _⟩ => by cases fc <;> rfl
  have hgetZ : ComputableInPolyTime
      (fun s : SigmaZKSimState X T E Z => s.simTranscript.map fun (_, _, z) => z) eS
      (encSilentOption encZ) :=
    (hraw.snd'.snd'.snd'.optionElimWithInput (body := fun _ xtz => some xtz.2.2) (.const none)
      (by fun_prop)).of_enc_eq fun ⟨_, _, tr, _⟩ => by
      rcases tr with _ | ⟨_, _, _⟩ <;> rfl
  have hsetT : ComputableInPolyTime
      (fun s : SigmaZKSimState X T E Z => { s with respSent := true }) eS eS :=
    computable_mkState hraw.snd'.fst' hraw.snd'.snd'.fst' hraw.snd'.snd'.snd' (.const true)
  have hcan : ComputableInPolyTime
      (fun s : SigmaZKSimState X T E Z => s.simTranscript.isSome && match s.fcom with
        | .idle => false | .active _ ph => ph.openDelivered) eS encBool :=
    (ComputableInPolyTime.of_finite fun p : Bool × Bool => p.1 && p.2).comp
      (hraw.snd'.snd'.snd'.optionIsSome.prod hopen)
  have hnoneZ : ComputableInPolyTime (fun _ : SigmaZKSimState X T E Z => (none : Option Z))
      eS (encSilentOption encZ) := .const none
  exact (hraw.fst'.ite' (hgetZ.prod .id')
    (hcan.ite' (hgetZ.prod hsetT) (hnoneZ.prod .id'))).of_enc_eq fun s => by
    rcases s with ⟨_ | ⟨_, ph⟩, _, _ | ⟨_, _, _⟩, _ | _⟩ <;>
      (try cases ph.openDelivered) <;> rfl

end Cslib.Crypto.Protocols.UC.SigmaZKInternal

end
