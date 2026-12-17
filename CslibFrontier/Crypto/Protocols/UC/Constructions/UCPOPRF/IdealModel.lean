/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Model
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Sim
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Function-Table Ideal Execution Model for `3HashTDH` UC POPRF

This module lifts the ideal execution
`(fpoprf gen (poprfPKGen F) outBits, compSim (poprfSim F outBits) A)` onto a function-table
`StateT _ PMF` handler `idealFnHandler` parameterized by a fixed sampled group description
`d : F.Desc` and uniform honest-server key `k : ZMod (F.order d)` for every static corruption set
`C : Finset (Fin 2)`. Together with `eval_exec_poprfReal_eq_realFn` (`Model.lean`), both real and
ideal executions share the exact outer sampling
`(gen κ).eval.bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>` and absorbed
program `absorbAdversary C A Z κ z`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.POPRFIdealBlinded`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFIdealFnState`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepTableFn`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepH1Fn`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepH3Fn`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepHChalFn`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepH1OtherFn`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepH3OtherFn`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepHChalOtherFn`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnSync`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnSampleH2`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnROStep`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnNetStep`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnHandler`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.eval_exec_poprfIdeal_eq_idealFn`: universal function-table
  presentation of the ideal execution for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC dummy adversary and black-box
  simulation.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Ideal function-table state and handler -/

/-- Simulated blinding request `(info, r_sim, r_sim • g)` in `POPRFIdealFnState F d`. -/
structure POPRFIdealBlinded (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Public metadata `info`. -/
  info : List Bool
  /-- Simulated blinding unit `r_sim : (ZMod (F.order d))ˣ`. -/
  blind : (ZMod (F.order d))ˣ
  /-- Simulated wire message `r_sim • g`. -/
  blindedMsg : List Bool

/-- Function-table state of `(fpoprf, poprfSim)` for fixed group `d` and honest key `k`. -/
structure POPRFIdealFnState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Committed server public key. -/
  committedKey : Option (List Bool) := none
  /-- Log of server-authorized metadata strings in `fpoprf`. -/
  allowedLog : List (List Bool) := []
  /-- Log of consumed tickets in `fpoprf`. -/
  usedLog : List (List Bool) := []
  /-- Pending honest-client request in `fpoprf`. -/
  pending : Option POPRFPending := none
  /-- Ready honest-client digest in `fpoprf`. -/
  ready : Option ℕ := none
  /-- Lazy `fpoprf` random-function table. -/
  table : POPRFTableKey → Option ℕ := fun _ => none
  /-- Trapdoor `H₁(d, x)` unit table. -/
  h1 : List Bool → Option (ZMod (F.order d))ˣ := fun _ => none
  /-- Lazy `H₁(d', x)` cache for `d' ≠ d`. -/
  h1Other : POPRFROQuery F → Option (List Bool) := fun _ => none
  /-- Lazy `H₃(d, info)` scalar table. -/
  h3 : List Bool → Option (ZMod (F.order d)) := fun _ => none
  /-- Lazy `H₃(d', info)` cache for `d' ≠ d`. -/
  h3Other : POPRFROQuery F → Option ℕ := fun _ => none
  /-- Local `H₂(x, info, u)` digest cache. -/
  h2 : H2Key → Option ℕ := fun _ => none
  /-- Programmable `H_chal(d, ...)` challenge scalar table. -/
  hChal : HChalKey → Option (ZMod (F.order d)) := fun _ => none
  /-- Lazy `H_chal(d', ...)` cache for `d' ≠ d`. -/
  hChalOther : POPRFROQuery F → Option ℕ := fun _ => none
  /-- Simulated pending blinded request `(info, r_sim, r_sim • g)`. -/
  simBlinded : Option (POPRFIdealBlinded F d) := none
  /-- Simulated honest server outgoing response. -/
  simResp : Option POPRFServerResp := none
  /-- Log of blinded requests answered by the simulated honest server. -/
  serverUsedLog : List (List Bool) := []

open Classical in
/-- Evaluate one `fpoprf` table entry lazily. -/
@[expose] noncomputable def stepTableFn (outBits : ℕ → ℕ) (κ : ℕ)
    (key : POPRFTableKey) (tab : POPRFTableKey → Option ℕ) :
    PMF (ℕ × (POPRFTableKey → Option ℕ)) :=
  RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) key tab

open Classical in
/-- Evaluate one `H₁(d, x)` unit trapdoor lazily. -/
@[expose] noncomputable def stepH1Fn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (x : List Bool) (h1 : List Bool → Option (ZMod (F.order d))ˣ) :
    PMF ((ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ)) :=
  RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ) x h1

open Classical in
/-- Evaluate one `H₃(d, info)` scalar lazily. -/
@[expose] noncomputable def stepH3Fn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (info : List Bool) (h3 : List Bool → Option (ZMod (F.order d))) :
    PMF (ZMod (F.order d) × (List Bool → Option (ZMod (F.order d)))) :=
  RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))) info h3

open Classical in
/-- Evaluate one `H_chal(d, ck)` challenge scalar lazily. -/
@[expose] noncomputable def stepHChalFn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ck : HChalKey) (hChal : HChalKey → Option (ZMod (F.order d))) :
    PMF (ZMod (F.order d) × (HChalKey → Option (ZMod (F.order d)))) :=
  RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))) ck hChal

open Classical in
/-- Evaluate one `H₁(d', x)` query (`d' ≠ d`) lazily. -/
@[expose] noncomputable def stepH1OtherFn (F : DecodablePrimeOrderGroupFamily) (d' : F.Desc)
    (x : List Bool) (h1o : POPRFROQuery F → Option (List Bool)) :
    PMF (List Bool × (POPRFROQuery F → Option (List Bool))) :=
  RandomOracle.answer (fun _ => (sampleUnitElem F d').eval.map Prod.snd) (.hashGroup d' x) h1o

open Classical in
/-- Evaluate one `H₃(d', info)` query (`d' ≠ d`) lazily. -/
@[expose] noncomputable def stepH3OtherFn (F : DecodablePrimeOrderGroupFamily) (d' : F.Desc)
    (info : List Bool) (h3o : POPRFROQuery F → Option ℕ) :
    PMF (ℕ × (POPRFROQuery F → Option ℕ)) :=
  RandomOracle.answer (fun _ => (PMF.uniformOfFintype (ZMod (F.order d'))).map ZMod.val)
    (.hashInfo d' info) h3o

open Classical in
/-- Evaluate one `H_chal(d', ...)` query (`d' ≠ d`) lazily. -/
@[expose] noncomputable def stepHChalOtherFn (F : DecodablePrimeOrderGroupFamily) (d' : F.Desc)
    (y b a t1 t2 : List Bool) (hco : POPRFROQuery F → Option ℕ) :
    PMF (ℕ × (POPRFROQuery F → Option ℕ)) :=
  RandomOracle.answer (fun _ => (PMF.uniformOfFintype (ZMod (F.order d'))).map ZMod.val)
    (.hashChal d' y b a t1 t2) hco

/-- Synchronize `simBlinded` with `s.pending.map (·.info)` for an honest client (`1 ∉ C`). -/
@[expose] noncomputable def idealFnSync (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (s : POPRFIdealFnState F d) : PMF (POPRFIdealFnState F d) :=
  if (1 : Fin 2) ∈ C then PMF.pure s
  else match s.pending with
    | some pend =>
      match s.simBlinded with
      | some _ => PMF.pure s
      | none => (sampleUnitElem F d).eval.map fun (r, w) =>
          { s with simBlinded := some { info := pend.info, blind := r, blindedMsg := w } }
    | none => PMF.pure { s with simBlinded := none }

open Classical in
/-- Sample a fresh `outBits κ`-bit digest and store it in `s.h2` at `hk`. -/
@[expose] noncomputable def idealFnSampleH2 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (hk : H2Key) (s : POPRFIdealFnState F d) :
    PMF (POPRFROValue × POPRFIdealFnState F d) :=
  (dyadicSample outBits κ).eval.map fun y =>
    (.digest y, { s with h2 := Function.update s.h2 hk (some y) })

open Classical in
/-- Function-table step of `simHandleRO` against `fpoprf`. -/
@[expose] noncomputable def idealFnROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : POPRFROQuery F) (s : POPRFIdealFnState F d) :
    PMF (POPRFROValue × POPRFIdealFnState F d) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), { s with h1 := h1' })
    else
      (stepH1OtherFn F d' x s.h1Other).map fun (w, ho') =>
        (.groupElem w, { s with h1Other := ho' })
  | .hashInfo d' info =>
    if F.encDesc d' == F.encDesc d then
      (stepH3Fn F d info s.h3).map fun (m, h3') => (.scalar m.val, { s with h3 := h3' })
    else
      (stepH3OtherFn F d' info s.h3Other).map fun (m, ho') =>
        (.scalar m, { s with h3Other := ho' })
  | .hashChal d' y b a t1 t2 =>
    if F.encDesc d' == F.encDesc d then
      let ck : HChalKey :=
        { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
      (stepHChalFn F d ck s.hChal).map fun (ch, hc') => (.scalar ch.val, { s with hChal := hc' })
    else
      (stepHChalOtherFn F d' y b a t1 t2 s.hChalOther).map fun (ch, ho') =>
        (.scalar ch, { s with hChalOther := ho' })
  | .hashOut x info u =>
    let hk : H2Key := { input := x, info := info, elem := u }
    match s.h2 hk with
    | some y => PMF.pure (.digest y, s)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        match decodeDLogWord F d u with
        | some u0 =>
          if u0 == 0 then idealFnSampleH2 F outBits κ d hk s
          else
            (stepH1Fn F d x s.h1).bind fun (t, h1') =>
              (stepH3Fn F d info s.h3).bind fun (m, h3') =>
                let pkTag := impliedPKTag F d t m u0
                (stepTableFn outBits κ { keyTag := some pkTag, info := info, input := x }
                  s.table).map fun (y, tab') =>
                    (.digest y, { s with
                      h1 := h1', h3 := h3', table := tab',
                      h2 := Function.update s.h2 hk (some y) })
        | none => idealFnSampleH2 F outBits κ d hk s
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then
        (stepH1Fn F d x s.h1).bind fun (h1v, h1') =>
          (stepH3Fn F d info s.h3).bind fun (m, h3') =>
            let s₂ := { s with h1 := h1', h3 := h3' }
            let t : ZMod (F.order d) := k + m
            if t == 0 then idealFnSampleH2 F outBits κ d hk s₂
            else if u == F.encode d ((t⁻¹ * (h1v : ZMod (F.order d))) • F.generator d) then
              if s.usedLog.count info < s.allowedLog.count info then
                (stepTableFn outBits κ { keyTag := none, info := info, input := x } s.table).map
                  fun (y, tab') =>
                    (.digest y, { s₂ with
                      usedLog := info :: s.usedLog, table := tab',
                      h2 := Function.update s.h2 hk (some y) })
              else idealFnSampleH2 F outBits κ d hk s₂
            else idealFnSampleH2 F outBits κ d hk s₂
      else idealFnSampleH2 F outBits κ d hk s

open Classical in
/-- Function-table step of `simHandleNet` against `fpoprf`. -/
@[expose] noncomputable def idealFnNetStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (netQ : POPRFNetQ) (s : POPRFIdealFnState F d) :
    PMF (POPRFNetR F.Desc × POPRFIdealFnState F d) :=
  match netQ with
  | .readParams => PMF.pure (.params d, s)
  | .readPK => PMF.pure (.pubKey s.committedKey, s)
  | .registerPK pk =>
    if decide ((0 : Fin 2) ∈ C) && s.committedKey.isNone && F.isElem (d, pk) then
      PMF.pure (.ack, { s with committedKey := some pk })
    else PMF.pure (.ack, s)
  | .readBlinded =>
    PMF.pure (.blinded (s.simBlinded.map fun sb =>
      { info := sb.info, blindedMsg := sb.blindedMsg }), s)
  | .readResponse => PMF.pure (.resp s.simResp, s)
  | .deliverToServer info a =>
    if allowDeliverToServer F C d s.serverUsedLog s.allowedLog s.simResp
        (s.simBlinded.map fun sb => { info := sb.info, blindedMsg := sb.blindedMsg })
        info a then
      (stepH3Fn F d info s.h3).bind fun (m, h3') =>
        let t : ZMod (F.order d) := k + m
        if t == 0 then PMF.pure (.ack, { s with h3 := h3' })
        else
          let b := F.smul (d, (t⁻¹ : ZMod (F.order d)).val, a)
          let tweakedPK := F.encode d (t • F.generator d)
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ch =>
            (PMF.uniformOfFintype (ZMod (F.order d))).map fun sResp =>
              let π : DLEQProof := { challenge := ch.val, response := sResp.val }
              let t1 := dleqRecomputeT1 F d tweakedPK π
              let t2 := dleqRecomputeT2 F d b a π
              let ck : HChalKey :=
                { tweakedPK := tweakedPK, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
              let hChal' := match s.hChal ck with
                | some _ => s.hChal
                | none => Function.update s.hChal ck (some ch)
              (.ack, { s with
                h3 := h3', hChal := hChal',
                simResp := some { info := info, evalElem := b, proof := π },
                serverUsedLog := info :: s.serverUsedLog })
    else PMF.pure (.ack, s)
  | .deliverToClient b π => match s.simBlinded with
    | none => PMF.pure (.ack, s)
    | some sb =>
      if allowDeliverToClient F C d s.committedKey s.simResp sb.info b π then
        match s.committedKey with
        | none => PMF.pure (.ack, s)
        | some pk =>
          (stepH3Fn F d sb.info s.h3).bind fun (m, h3') =>
            let tweakedPK := tweakPKWord F d pk m.val
            if tweakedPK == F.encode d 0 then PMF.pure (.ack, { s with h3 := h3' })
            else
              let t1 := dleqRecomputeT1 F d tweakedPK π
              let t2 := dleqRecomputeT2 F d b sb.blindedMsg π
              let ck : HChalKey :=
                { tweakedPK := tweakedPK, evalElem := b, blindedElem := sb.blindedMsg,
                  t1 := t1, t2 := t2 }
              (stepHChalFn F d ck s.hChal).bind fun (cVal, hChal') =>
                let s₂ := { s with h3 := h3', hChal := hChal' }
                if cVal.val == π.challenge then
                  let resp' := if (0 : Fin 2) ∈ C then s₂.simResp else none
                  match s₂.pending with
                  | none => PMF.pure (.ack, { s₂ with simResp := resp', simBlinded := none })
                  | some pend =>
                    if (0 : Fin 2) ∈ C then
                      (stepTableFn outBits κ
                        { keyTag := some pk, info := pend.info, input := pend.input }
                        s₂.table).map fun (y, tab') =>
                          (.ack, { s₂ with
                            pending := none, ready := some y, table := tab',
                            simResp := resp', simBlinded := none })
                    else if s₂.usedLog.count pend.info < s₂.allowedLog.count pend.info then
                      (stepTableFn outBits κ
                        { keyTag := none, info := pend.info, input := pend.input }
                        s₂.table).map fun (y, tab') =>
                          (.ack, { s₂ with
                            pending := none, usedLog := pend.info :: s₂.usedLog,
                            ready := some y, table := tab',
                            simResp := resp', simBlinded := none })
                    else PMF.pure (.ack, { s₂ with simResp := resp', simBlinded := none })
                else PMF.pure (.ack, s₂)
      else PMF.pure (.ack, s)

/-- Function-table execution handler of `(fpoprf, poprfSim)` for every `C`, fixed `d`, and fixed
honest key `k`. -/
@[expose] noncomputable def idealFnHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (POPRFIdealFnState F d) PMF (POPRFExecSpec F q)
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, s)
    else if i = 0 then match x with
      | .params => PMF.pure (some (.params d), s)
      | .publicKey => PMF.pure (s.committedKey.map .publicKey, s)
      | .allow info => PMF.pure (none, { s with allowedLog := info :: s.allowedLog })
      | .serverEval info inp =>
        (stepTableFn outBits κ { keyTag := none, info := info, input := inp } s.table).map
          fun (y, tab') => (some (.value y), { s with table := tab' })
      | .eval _ _ | .poll => PMF.pure (none, s)
    else match x with
      | .params => PMF.pure (some (.params d), s)
      | .publicKey => PMF.pure (s.committedKey.map .publicKey, s)
      | .eval info inp => match s.pending with
        | none =>
          PMF.pure (none, { s with pending := some { info := info, input := inp }, ready := none })
        | some _ => PMF.pure (none, s)
      | .poll => PMF.pure (s.ready.map .value, s)
      | .serverEval _ _ | .allow _ => PMF.pure (none, s)
  | .inr (.inl _), s => PMF.pure (.inl none, s)
  | .inr (.inr (.inl netQ)), s =>
    (idealFnSync F C d s).bind fun s₁ =>
      (idealFnNetStep F outBits κ C d k netQ s₁).map fun (r, s₂) => (.inr (.inl r), s₂)
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (idealFnSync F C d s).bind fun s₁ =>
        (idealFnROStep F outBits κ C d k roQ s₁).map fun (v, s₂) =>
          (.inr (.inr (.inl (some v))), s₂)
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr roQ))), s =>
    (idealFnSync F C d s).bind fun s₁ =>
      (idealFnROStep F outBits κ C d k roQ s₁).map fun (v, s₂) => (.inr (.inr (.inr v)), s₂)

/-! ### Bridging `execMachine (fpoprf ...) (poprfSim ...)` to `idealFnHandler` -/

private noncomputable def poprfIdealHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (POPRFSimState F × POPRFState F.Desc) PMF (POPRFExecSpec F q) :=
  fun q st =>
    Machine.closeEval
      (((execMachine (fpoprf gen (poprfPKGen F) outBits).toProtocol
        (poprfSim F outBits) κ C).handle q).run st)

private noncomputable def fpoprfNetHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : POPRFIdealNetQ) → StateT (POPRFState F.Desc) PMF (POPRFIdealNetR F) :=
  fun q f =>
    Machine.closeEval
      (((corruptRouter C ((fpoprf gen (poprfPKGen F) outBits).toProtocol κ C)).handle
        (.inr q)).run f)

private theorem fpoprfNetHandler_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : POPRFBackQ) (f : POPRFState F.Desc) :
    fpoprfNetHandler F gen outBits κ C (.inr q) f =
      (fpoprfOnBackdoor outBits q f).eval.map fun r => (.inr r.1, r.2) := by
  uc_norm [fpoprfNetHandler, corruptRouter_handle_inr_inr]
  uc_norm [fpoprf, IdealFunctionality.toProtocol, StateT.run]

private theorem fpoprfNetHandler_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : POPRFInput) (f : POPRFState F.Desc) :
    fpoprfNetHandler F gen outBits κ C (.inl (i, x)) f =
      (fpoprfOnInput outBits i x f).eval.map fun r => (.inl r.1, r.2) := by
  uc_norm [fpoprfNetHandler, corruptRouter_handle_inr_inl_of_mem C _ hi]
  uc_norm [fpoprf, IdealFunctionality.toProtocol, StateT.run]

private theorem poprfIdealHandler_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : POPRFInput) (st : POPRFSimState F × POPRFState F.Desc) :
    poprfIdealHandler F gen outBits κ C (.inl (i, x)) st = PMF.pure (none, st) := by
  uc_norm [poprfIdealHandler, execMachine_handle_inl_of_mem _ _ _ _ hi]

private theorem poprfIdealHandler_inl_of_notMem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : POPRFInput) (sim : POPRFSimState F) (f : POPRFState F.Desc) :
    poprfIdealHandler F gen outBits κ C (.inl (i, x)) (sim, f) =
      (fpoprfOnInput outBits i x f).eval.map fun r => (r.1, (sim, r.2)) := by
  unfold poprfIdealHandler
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
  uc_norm [fpoprf, IdealFunctionality.toProtocol, StateT.run]

private theorem poprfIdealHandler_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) (sim : POPRFSimState F)
    (f : POPRFState F.Desc) :
    poprfIdealHandler F gen outBits κ C (.inr q) (sim, f) =
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (poprfSimHandle F outBits C q sim) f).map (Equiv.prodAssoc _ _ _) := by
  unfold poprfIdealHandler
  erw [execMachine_handle_inr]
  uc_norm
  exact congrArg (PMF.map (Equiv.prodAssoc _ _ _))
    (closeEval_runFrom_liftNet
      (corruptRouter C ((fpoprf gen (poprfPKGen F) outBits).toProtocol κ C))
      (poprfSimHandle F outBits C q sim) f)

private theorem runWith_simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (fallback : α)
    (k : POPRFStatus F.Desc → POPRFSimCore F → POPRFSimProg F (α × POPRFSimCore F))
    (sim : POPRFSimState F) (f : POPRFState F.Desc) :
    ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simWithCore F C fallback k sim) f =
      ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (do
          let c₁ ← simSyncBlinded F C f.toStatus (simInitCore F C f.toStatus sim)
          let (r, c₂) ← k f.toStatus c₁
          return (r, { sim with core := some c₂ })) f := by
  unfold simWithCore
  rw [ProbOracleComp.runWith_bind]
  dsimp only [fpoprfNetHandler]
  erw [runWith_simQueryStatus_fpoprf F gen (poprfPKGen F) outBits κ C f]
  rw [PMF.pure_bind]

private structure CoreInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (c : POPRFSimCore F) : Prop where
  desc_eq : c.desc = d
  key_eq : (0 : Fin 2) ∉ C → c.key = k.val
  h1_unit : ∀ x sc, c.h1Trapdoor.lookup x = some sc → ∃ t : (ZMod (F.order d))ˣ, sc = .ofUnit t
  h3_lt : ∀ info m, c.h3Cache.lookup info = some m → m < F.order d
  hChal_lt : ∀ ck ch, c.hChalCache.lookup ck = some ch → ch < F.order d
  blind_unit : ∀ sb, c.simBlinded = some sb → ∃ r : (ZMod (F.order d))ˣ, sb.blind = .ofUnit r

private structure FStateInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (f : POPRFState F.Desc) : Prop where
  sec_eq : f.secParam = κ
  param_eq : f.param = d
  sc_eq : f.serverCorrupt = decide ((0 : Fin 2) ∈ C)
  cc_eq : f.clientCorrupt = decide ((1 : Fin 2) ∈ C)
  honest_pk : (0 : Fin 2) ∉ C → f.committedKey = some (F.encode d (k • F.generator d))

private structure IdealInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (st : POPRFSimState F × POPRFState F.Desc) : Prop where
  sec_eq : st.1.secParam = κ
  f_inv : FStateInv F κ C d k st.2
  core_inv : ∀ c, st.1.core = some c → CoreInv F C d k c

private noncomputable def toIdealFnCore (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) : POPRFIdealFnState F d where
  committedKey := f.committedKey
  allowedLog := f.allowedLog
  usedLog := f.usedLog
  pending := f.pending
  ready := f.ready
  table := RandomOracle.ofList f.table
  h1 x := (RandomOracle.ofList c.h1Trapdoor x).map (decodeUnit F d)
  h1Other := RandomOracle.ofList c.h1Other
  h3 info := Option.map (fun m : ℕ => (m : ZMod (F.order d))) (RandomOracle.ofList c.h3Cache info)
  h3Other := RandomOracle.ofList c.h3Other
  h2 := RandomOracle.ofList c.h2Cache
  hChal ck :=
    Option.map (fun ch : ℕ => (ch : ZMod (F.order d))) (RandomOracle.ofList c.hChalCache ck)
  hChalOther := RandomOracle.ofList c.hChalOther
  simBlinded := c.simBlinded.map fun sb =>
    { info := sb.info, blind := decodeUnit F d sb.blind, blindedMsg := sb.blindedMsg }
  simResp := c.simResp
  serverUsedLog := c.serverUsedLog

private noncomputable def toIdealFn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : POPRFSimState F × POPRFState F.Desc) : POPRFIdealFnState F d :=
  match st.1.core with
  | some c => toIdealFnCore F d c st.2
  | none => {
      committedKey := st.2.committedKey
      allowedLog := st.2.allowedLog
      usedLog := st.2.usedLog
      pending := st.2.pending
      ready := st.2.ready
      table := RandomOracle.ofList st.2.table }

private theorem runWith_bind_map_eq {Q State α β γ δ ε : Type} {spec : Q → Type}
    (h : (q : Q) → StateT State PMF (spec q)) (p : ProbOracleComp spec α)
    (k : α → ProbOracleComp spec β) (s : State) (ψ : α × State → γ) (φ : β × State → δ)
    {base : PMF ε} {f : ε → γ} (hp : (ProbOracleComp.runWith h p s).map ψ = base.map f)
    (G : γ → PMF δ) (rhs : ε → PMF δ) (hGr : ∀ e, G (f e) = rhs e)
    (hk : ∀ a s', (a, s') ∈ (ProbOracleComp.runWith h p s).support →
      (ProbOracleComp.runWith h (k a) s').map φ = G (ψ (a, s'))) :
    (ProbOracleComp.runWith h (p >>= k) s).map φ = base.bind rhs := by
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  trans (base.map f).bind G
  · rw [← hp, PMF.bind_map]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ hm => hk a s' hm
  · rw [PMF.bind_map]
    exact congrArg (PMF.bind base) (funext hGr)

private theorem runWith_bind_pure_eq {Q State α β γ δ ε : Type} {spec : Q → Type}
    (h : (q : Q) → StateT State PMF (spec q)) (p : ProbOracleComp spec α)
    (k : α → ProbOracleComp spec β) (s : State) (ψ : α × State → γ) (φ : β × State → δ)
    {base : PMF ε} {f : ε → γ} (hp : (ProbOracleComp.runWith h p s).map ψ = base.map f)
    (G : γ → δ) (rhs : ε → δ) (hGr : ∀ e, G (f e) = rhs e)
    (hk : ∀ a s', (a, s') ∈ (ProbOracleComp.runWith h p s).support →
      (ProbOracleComp.runWith h (k a) s').map φ = PMF.pure (G (ψ (a, s')))) :
    (ProbOracleComp.runWith h (p >>= k) s).map φ = base.map rhs := by
  rw [← PMF.bind_pure_comp]
  exact runWith_bind_map_eq h p k s ψ φ hp (fun x => PMF.pure (G x))
    (fun e => PMF.pure (rhs e)) (fun e => congrArg PMF.pure (hGr e)) hk

private theorem lookup_cons_of_ne {α β : Type} [BEq α] [LawfulBEq α] {a k : α} {v : β}
    {l : List (α × β)} (hne : a ≠ k) :
    ((k, v) :: l).lookup a = l.lookup a := by
  simp [List.lookup, beq_false_of_ne hne]

private theorem ofList_cons_update {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List (α × β)) (k : α) (v : β) :
    RandomOracle.ofList ((k, v) :: l) = Function.update (RandomOracle.ofList l) k (some v) := by
  funext x
  by_cases hx : x = k
  · subst hx; simp [RandomOracle.ofList, List.lookup]
  · simp [RandomOracle.ofList, lookup_cons_of_ne hx, Function.update, hx]

private theorem ofList_cons_map_update {α β γ : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (g : β → γ) (l : List (α × β)) (k : α) (v : β) :
    (fun x => (RandomOracle.ofList ((k, v) :: l) x).map g) =
      Function.update (fun x => (RandomOracle.ofList l x).map g) k (some (g v)) := by
  funext x
  by_cases hx : x = k
  · subst hx; simp [RandomOracle.ofList, List.lookup]
  · simp [RandomOracle.ofList, lookup_cons_of_ne hx, Function.update, hx]

private theorem toIdealFnCore_simInitCore (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hinv : IdealInv F κ C d k (sim, f)) :
    CoreInv F C d k (simInitCore F C f.toStatus sim) ∧
    toIdealFnCore F d (simInitCore F C f.toStatus sim) f = toIdealFn F d (sim, f) := by
  cases hc : sim.core with
  | some c =>
    refine ⟨?_, ?_⟩
    · simp only [simInitCore, hc]; exact hinv.core_inv c hc
    · simp only [simInitCore, toIdealFn, hc]
  | none =>
    simp only [simInitCore, toIdealFn, toIdealFnCore, POPRFState.toStatus, hc]
    refine ⟨{
      desc_eq := hinv.f_inv.param_eq
      key_eq := fun h0 => ?_
      h1_unit := fun _ _ h => nomatch h
      h3_lt := fun _ _ h => nomatch h
      hChal_lt := fun _ _ h => nomatch h
      blind_unit := fun _ h => nomatch h }, rfl⟩
    have hpk : f.committedKey = some (F.encode d (k • F.generator d)) := hinv.f_inv.honest_pk h0
    have hpar : f.param = d := hinv.f_inv.param_eq
    cases hpar
    change (if (0 : Fin 2) ∈ C then 0
      else match f.committedKey with
        | some pk => ((decodeDLogWord F f.param pk).getD 0).val
        | none => 0) = k.val
    simp [h0, hpk, decodeDLogWord_encode]

private theorem fpoprfOnInput_fstate_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (i : Fin 2) (x : POPRFInput) (f : POPRFState F.Desc) (hf : FStateInv F κ C d k f)
    {out : Option (POPRFOutput F.Desc)} {f' : POPRFState F.Desc}
    (h : (out, f') ∈ (fpoprfOnInput outBits i x f).eval.support) : FStateInv F κ C d k f' :=
  fpoprfOnInput_inv outBits (FStateInv F κ C d k)
    (fun _ _ hs => ⟨hs.sec_eq, hs.param_eq, hs.sc_eq, hs.cc_eq, hs.honest_pk⟩)
    (fun _ _ hs _ => ⟨hs.sec_eq, hs.param_eq, hs.sc_eq, hs.cc_eq, hs.honest_pk⟩)
    (fun _ _ _ hs => ⟨hs.sec_eq, hs.param_eq, hs.sc_eq, hs.cc_eq, hs.honest_pk⟩)
    (fun _ _ _ _ hs _ hm => by
      rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩
      exact ⟨hs.sec_eq, hs.param_eq, hs.sc_eq, hs.cc_eq, hs.honest_pk⟩)
    i x f hf h

private theorem fpoprfOnBackdoor_fstate_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : POPRFBackQ) (f : POPRFState F.Desc) (hf : FStateInv F κ C d k f)
    {out : POPRFBackR F.Desc} {f' : POPRFState F.Desc}
    (h : (out, f') ∈ (fpoprfOnBackdoor outBits q f).eval.support) : FStateInv F κ C d k f' :=
  fpoprfOnBackdoor_inv outBits (FStateInv F κ C d k)
    (fun s _ hs hsc _ => ⟨hs.sec_eq, hs.param_eq, hs.sc_eq, hs.cc_eq,
      fun h0 => by rw [hs.sc_eq] at hsc; exact absurd (of_decide_eq_true hsc) h0⟩)
    (fun _ _ hs _ => ⟨hs.sec_eq, hs.param_eq, hs.sc_eq, hs.cc_eq, hs.honest_pk⟩)
    (fun _ _ _ hs => ⟨hs.sec_eq, hs.param_eq, hs.sc_eq, hs.cc_eq, hs.honest_pk⟩)
    (fun _ _ _ _ hs _ hm => by
      rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩
      exact ⟨hs.sec_eq, hs.param_eq, hs.sc_eq, hs.cc_eq, hs.honest_pk⟩)
    q f hf h

open Classical in
private theorem evalTable_map_ofList {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (key : POPRFTableKey) (f : POPRFState Param) (hsec : f.secParam = κ) :
    (evalTable outBits key f).eval.map (fun r => (r.1, RandomOracle.ofList r.2.table)) =
      stepTableFn outBits κ key (RandomOracle.ofList f.table) := by
  uc_norm [evalTable, eval_evalRandomOracle, hsec, stepTableFn,
    ← RandomOracle.memoize_map_ofList _ key f.table]

/-! ### Step-by-step correspondence for simulator helpers -/

private theorem runWith_simSyncBlinded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) :
    (∀ c' f', (c', f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simSyncBlinded F C f.toStatus c) f).support → CoreInv F C d k c' ∧ f' = f) ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simSyncBlinded F C f.toStatus c) f).map (fun r => toIdealFnCore F d r.1 r.2) =
      idealFnSync F C d (toIdealFnCore F d c f) := by
  have hcd := hc.desc_eq
  cases hcd
  by_cases h1 : (1 : Fin 2) ∈ C
  · refine ⟨fun c' f' hm => ?_, ?_⟩
    · supp_cases hm [simSyncBlinded, h1, runWith_norm]
      exact ⟨hc, rfl⟩
    · uc_norm [simSyncBlinded, idealFnSync, h1, ↓reduceIte, runWith_norm]
  · cases hp : f.pending with
    | none =>
      refine ⟨fun c' f' hm => ?_, ?_⟩
      · supp_cases hm [simSyncBlinded, h1, POPRFState.toStatus, hp, Option.map_none, runWith_norm]
        exact ⟨{ hc with blind_unit := fun _ h => nomatch h }, rfl⟩
      · uc_norm [simSyncBlinded, idealFnSync, h1, POPRFState.toStatus, toIdealFnCore, hp,
          Option.map_none, ↓reduceIte, runWith_norm]
    | some pend =>
      cases hb : c.simBlinded with
      | some sb =>
        refine ⟨fun c' f' hm => ?_, ?_⟩
        · supp_cases hm [simSyncBlinded, h1, POPRFState.toStatus, hp, hb, Option.map_some,
            runWith_norm]
          exact ⟨hc, rfl⟩
        · uc_norm [simSyncBlinded, idealFnSync, h1, POPRFState.toStatus, toIdealFnCore, hp, hb,
            Option.map_some, ↓reduceIte, runWith_norm]
      | none =>
        refine ⟨fun c' f' hm => ?_, ?_⟩
        · supp_cases hm [simSyncBlinded, h1, POPRFState.toStatus, hp, hb, Option.map_some,
            runWith_norm, sampleUnitElem]
          exact ⟨{ hc with blind_unit := fun _ h => by cases h; exact ⟨_, rfl⟩ }, rfl⟩
        · uc_norm [simSyncBlinded, idealFnSync, h1, POPRFState.toStatus, toIdealFnCore, hp, hb,
            Option.map_some, ↓reduceIte, runWith_norm, sampleUnitElem, ProbComp.eval_uniform,
            decodeUnit_ofUnit]

private theorem runWith_simEnsureH1 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (x : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) :
    (∀ sc c' f', ((sc, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simEnsureH1 F x c) f).support →
        CoreInv F C d k c' ∧ f' = f ∧ ∃ t : (ZMod (F.order d))ˣ, sc = .ofUnit t) ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (simEnsureH1 F x c) f).map
      (fun ((sc, c'), f') => (decodeUnit F d sc, toIdealFnCore F d c' f')) =
    (stepH1Fn F d x (toIdealFnCore F d c f).h1).map
      fun (t, h1') => (t, { toIdealFnCore F d c f with h1 := h1' }) := by
  classical
  have hcd := hc.desc_eq
  cases hcd
  cases hlk : c.h1Trapdoor.lookup x with
  | some sc =>
    have ⟨t, ht⟩ := hc.h1_unit x sc hlk
    refine ⟨fun sc' c' f' hm => ?_, ?_⟩
    · supp_cases hm [simEnsureH1, hlk, runWith_norm]
      exact ⟨hc, rfl, t, ht⟩
    · have hfn : (toIdealFnCore F c.desc c f).h1 x = some t := by
        simp [toIdealFnCore, RandomOracle.ofList, hlk, ht, decodeUnit_ofUnit]
      simp only [simEnsureH1, hlk, ProbOracleComp.runWith_pure, PMF.pure_map, stepH1Fn,
        RandomOracle.answer_of_some _ _ _ _ hfn, ht, decodeUnit_ofUnit]
  | none =>
    refine ⟨fun sc' c' f' hm => ?_, ?_⟩
    · supp_cases hm [simEnsureH1, hlk, runWith_norm, sampleUnitElem]
      rename_i t
      refine ⟨{ hc with
        h1_unit := fun x' sc'' hl' => by
          dsimp only at hl'
          by_cases hxx : x' = x
          · subst hxx
            simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl'
            exact ⟨t, hl'.symm⟩
          · rw [lookup_cons_of_ne hxx] at hl'
            exact hc.h1_unit x' sc'' hl' }, rfl, t, rfl⟩
    · have hfn : (toIdealFnCore F c.desc c f).h1 x = none := by
        simp [toIdealFnCore, RandomOracle.ofList, hlk]
      simp only [simEnsureH1, hlk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, sampleUnitElem, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, stepH1Fn, RandomOracle.answer_of_none _ _ _ hfn, pmf_norm,
        decodeUnit_ofUnit]
      refine congrArg (PMF.map · _) (funext fun t => ?_)
      congr 1; dsimp only [toIdealFnCore]; congr 1
      simpa only [decodeUnit_ofUnit] using
        ofList_cons_map_update (decodeUnit F c.desc) c.h1Trapdoor x (.ofUnit t)

private theorem runWith_simEnsureH3 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (info : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) :
    (∀ m c' f', ((m, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simEnsureH3 F info c) f).support → CoreInv F C d k c' ∧ f' = f ∧ m < F.order d) ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (simEnsureH3 F info c) f).map
      (fun ((m, c'), f') => ((m : ZMod (F.order d)), toIdealFnCore F d c' f')) =
    (stepH3Fn F d info (toIdealFnCore F d c f).h3).map
      fun (m, h3') => (m, { toIdealFnCore F d c f with h3 := h3' }) := by
  classical
  have hcd := hc.desc_eq
  cases hcd
  cases hlk : c.h3Cache.lookup info with
  | some m =>
    have hlt := hc.h3_lt info m hlk
    refine ⟨fun m' c' f' hm => ?_, ?_⟩
    · supp_cases hm [simEnsureH3, hlk, runWith_norm]
      exact ⟨hc, rfl, hlt⟩
    · have hfn : (toIdealFnCore F c.desc c f).h3 info = some (m : ZMod (F.order c.desc)) := by
        simp [toIdealFnCore, RandomOracle.ofList, hlk]
      simp only [simEnsureH3, hlk, ProbOracleComp.runWith_pure, PMF.pure_map, stepH3Fn,
        RandomOracle.answer_of_some _ _ _ _ hfn]
  | none =>
    refine ⟨fun m' c' f' hm => ?_, ?_⟩
    · supp_cases hm [simEnsureH3, hlk, runWith_norm]
      rename_i m
      refine ⟨{ hc with
        h3_lt := fun i' m'' hl' => by
          dsimp only at hl'
          by_cases hii : i' = info
          · subst hii
            simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl'
            rw [← hl']; exact ZMod.val_lt m
          · rw [lookup_cons_of_ne hii] at hl'
            exact hc.h3_lt i' m'' hl' }, rfl, ZMod.val_lt m⟩
    · have hfn : (toIdealFnCore F c.desc c f).h3 info = none := by
        simp [toIdealFnCore, RandomOracle.ofList, hlk]
      simp only [simEnsureH3, hlk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, ProbComp.eval_uniform, stepH3Fn,
        RandomOracle.answer_of_none _ _ _ hfn, pmf_norm, ZMod.natCast_zmod_val]
      refine congrArg (PMF.map · _) (funext fun m => ?_)
      congr 1; dsimp only [toIdealFnCore]; congr 1
      simpa only [ZMod.natCast_zmod_val] using
        ofList_cons_map_update (fun n : ℕ => (n : ZMod (F.order c.desc))) c.h3Cache info m.val

private theorem runWith_simQueryHChal (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (ck : HChalKey) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) :
    (∀ ch c' f', ((ch, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simQueryHChal F ck c) f).support → CoreInv F C d k c' ∧ f' = f ∧ ch < F.order d) ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (simQueryHChal F ck c) f).map
      (fun ((ch, c'), f') => ((ch : ZMod (F.order d)), toIdealFnCore F d c' f')) =
    (stepHChalFn F d ck (toIdealFnCore F d c f).hChal).map
      fun (ch, hc') => (ch, { toIdealFnCore F d c f with hChal := hc' }) := by
  classical
  have hcd := hc.desc_eq
  cases hcd
  cases hlk : c.hChalCache.lookup ck with
  | some ch =>
    have hlt := hc.hChal_lt ck ch hlk
    refine ⟨fun ch' c' f' hm => ?_, ?_⟩
    · supp_cases hm [simQueryHChal, hlk, runWith_norm]
      exact ⟨hc, rfl, hlt⟩
    · have hfn : (toIdealFnCore F c.desc c f).hChal ck = some (ch : ZMod (F.order c.desc)) := by
        simp [toIdealFnCore, RandomOracle.ofList, hlk]
      simp only [simQueryHChal, hlk, ProbOracleComp.runWith_pure, PMF.pure_map, stepHChalFn,
        RandomOracle.answer_of_some _ _ _ _ hfn]
  | none =>
    refine ⟨fun ch' c' f' hm => ?_, ?_⟩
    · supp_cases hm [simQueryHChal, hlk, runWith_norm]
      rename_i ch
      refine ⟨{ hc with
        hChal_lt := fun ck' ch'' hl' => by
          dsimp only at hl'
          by_cases hcc : ck' = ck
          · subst hcc
            simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl'
            rw [← hl']; exact ZMod.val_lt ch
          · rw [lookup_cons_of_ne hcc] at hl'
            exact hc.hChal_lt ck' ch'' hl' }, rfl, ZMod.val_lt ch⟩
    · have hfn : (toIdealFnCore F c.desc c f).hChal ck = none := by
        simp [toIdealFnCore, RandomOracle.ofList, hlk]
      simp only [simQueryHChal, hlk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, ProbComp.eval_uniform, stepHChalFn,
        RandomOracle.answer_of_none _ _ _ hfn, pmf_norm, ZMod.natCast_zmod_val]
      refine congrArg (PMF.map · _) (funext fun ch => ?_)
      congr 1; dsimp only [toIdealFnCore]; congr 1
      simpa only [ZMod.natCast_zmod_val] using
        ofList_cons_map_update (fun n : ℕ => (n : ZMod (F.order c.desc))) c.hChalCache ck ch.val

private theorem runWith_simSampleH2 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (hk : H2Key) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) :
    (∀ v c' f', ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simSampleH2 F outBits κ hk c) f).support → CoreInv F C d k c' ∧ f' = f) ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simSampleH2 F outBits κ hk c) f).map (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
    idealFnSampleH2 F outBits κ d hk (toIdealFnCore F d c f) := by
  classical
  refine ⟨fun v c' f' hm => ?_, ?_⟩
  · supp_cases hm [simSampleH2, runWith_norm]
    exact ⟨{ hc with }, rfl⟩
  · simp only [simSampleH2, idealFnSampleH2, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    congr 1; dsimp only [toIdealFnCore]; congr 1
    exact ofList_cons_update c.h2Cache hk y

/-! ### `simHandleRO` and `simHandleNet` step preservation & correspondence -/

private theorem runWith_simHandleRO_hashOut_corruptServer (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) (d : F.Desc) (k : ZMod (F.order d))
    (x info u : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) (hf : FStateInv F κ C d k f)
    (hlk : c.h2Cache.lookup { input := x, info := info, elem := u } = none) :
    (∀ v c' f', ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).support →
        CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
    idealFnROStep F outBits κ C d k (.hashOut x info u) (toIdealFnCore F d c f) := by
  classical
  have hcd := hc.desc_eq
  cases hcd
  let hk : H2Key := { input := x, info := info, elem := u }
  have hfn : (toIdealFnCore F c.desc c f).h2 hk = none := by
    simp [toIdealFnCore, RandomOracle.ofList, hk, hlk]
  cases hdec : decodeDLogWord F c.desc u with
  | none =>
    have h := runWith_simSampleH2 F gen outBits κ C c.desc k hk c f hc
    refine ⟨fun v c' f' hm => ?_, ?_⟩
    · simp only [simHandleRO, hlk, h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte,
        hdec] at hm
      exact ⟨(h.1 v c' f' hm).1, (h.1 v c' f' hm).2 ▸ hf⟩
    · simpa only [simHandleRO, idealFnROStep, hk, hlk, hfn, h01.1, h01.2, not_false_eq_true,
        and_self, ↓reduceIte, hdec] using h.2
  | some u0 =>
    by_cases hu0 : (u0 == 0) = true
    · have h := runWith_simSampleH2 F gen outBits κ C c.desc k hk c f hc
      refine ⟨fun v c' f' hm => ?_, ?_⟩
      · simp only [simHandleRO, hlk, h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte,
          hdec, hu0] at hm
        exact ⟨(h.1 v c' f' hm).1, (h.1 v c' f' hm).2 ▸ hf⟩
      · simpa only [simHandleRO, idealFnROStep, hk, hlk, hfn, h01.1, h01.2, not_false_eq_true,
          and_self, ↓reduceIte, hdec, hu0] using h.2
    · have h1 := runWith_simEnsureH1 F gen outBits κ C c.desc k x c f hc
      have hsc : f.serverCorrupt = true := by rw [hf.sc_eq]; exact decide_eq_true h01.1
      constructor
      · intro v c' f' hm
        simp only [simHandleRO, hlk, h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte,
          hdec, hu0, Bool.false_eq_true, ProbOracleComp.runWith_bind] at hm
        rw [PMF.mem_support_bind_iff] at hm
        rcases hm with ⟨⟨⟨sc, c₁⟩, f₁⟩, hm1, hm2⟩
        obtain ⟨hc₁, hf₁, -⟩ := h1.1 sc c₁ f₁ hm1
        cases hf₁
        have h3 := runWith_simEnsureH3 F gen outBits κ C c.desc k info c₁ f hc₁
        rw [PMF.mem_support_bind_iff] at hm2
        rcases hm2 with ⟨⟨⟨m, c₂⟩, f₂⟩, hm3, hm4⟩
        obtain ⟨hc₂, hf₂, -⟩ := h3.1 m c₂ f₂ hm3
        cases hf₂
        rw [ProbOracleComp.runWith_query, fpoprfNetHandler_inr] at hm4
        simp only [fpoprfOnBackdoor, hsc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map, PMF.bind_bind] at hm4
        rw [PMF.mem_support_bind_iff] at hm4
        rcases hm4 with ⟨⟨y, f₃⟩, htab, hrem⟩
        supp_cases hrem [runWith_norm]
        rcases evalTable_mem_support outBits _ _ htab with ⟨_, rfl⟩
        exact ⟨{ hc₂ with }, ⟨hf.sec_eq, hf.param_eq, hf.sc_eq, hf.cc_eq, hf.honest_pk⟩⟩
      · simp only [simHandleRO, idealFnROStep, hk, hlk, hfn, h01.1, h01.2, not_false_eq_true,
          and_self, ↓reduceIte, hdec, hu0, Bool.false_eq_true]
        refine runWith_bind_map_eq _ _ _ _ _ _ h1.2
          (fun (t, s₁) => (stepH3Fn F c.desc info s₁.h3).bind fun (m, h3') =>
            let pkTag := impliedPKTag F c.desc t m u0
            (stepTableFn outBits κ { keyTag := some pkTag, info := info, input := x }
              s₁.table).map fun (y, tab') =>
                (.digest y, { s₁ with
                  h3 := h3', table := tab',
                  h2 := Function.update s₁.h2 hk (some y) }))
          _ (fun _ => rfl) fun ⟨sc, c₁⟩ f₁ hm1 => ?_
        obtain ⟨hc₁, hf₁, -⟩ := h1.1 sc c₁ f₁ hm1
        cases hf₁
        have h3 := runWith_simEnsureH3 F gen outBits κ C c.desc k info c₁ f hc₁
        refine runWith_bind_map_eq _ _ _ _ _ _ h3.2
          (fun (m, s₂) =>
            let pkTag := impliedPKTag F c.desc (decodeUnit F c.desc sc) m u0
            (stepTableFn outBits κ { keyTag := some pkTag, info := info, input := x }
              s₂.table).map fun (y, tab') =>
                (.digest y, { s₂ with
                  table := tab',
                  h2 := Function.update s₂.h2 hk (some y) }))
          _ (fun _ => rfl) fun ⟨m, c₂⟩ f₂ hm3 => ?_
        obtain ⟨hc₂, hf₂, -⟩ := h3.1 m c₂ f₂ hm3
        cases hf₂
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fpoprfNetHandler_inr]
        simp only [fpoprfOnBackdoor, hsc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map_bind, PMF.pure_map, PMF.bind_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
        let key : POPRFTableKey :=
          { keyTag := some (impliedPKTag F c.desc (decodeUnit F c.desc sc)
              (m : ZMod (F.order c.desc)) u0), info := info, input := x }
        have htab := evalTable_map_ofList outBits κ key f hf.sec_eq
        dsimp only [toIdealFnCore]
        rw [← htab, PMF.map_comp, ← PMF.bind_pure_comp]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨y, f₃⟩ hmt => ?_
        rcases evalTable_mem_support outBits key f hmt with ⟨tab', rfl⟩
        dsimp only [Function.comp_apply, toIdealFnCore]
        congr 3
        exact ofList_cons_update c₂.h2Cache hk y

private theorem runWith_simHandleRO_hashOut_corruptClient (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) (d : F.Desc) (k : ZMod (F.order d))
    (x info u : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) (hf : FStateInv F κ C d k f)
    (hlk : c.h2Cache.lookup { input := x, info := info, elem := u } = none) :
    (∀ v c' f', ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).support →
        CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
    idealFnROStep F outBits κ C d k (.hashOut x info u) (toIdealFnCore F d c f) := by
  classical
  have hcd := hc.desc_eq
  cases hcd
  let hk : H2Key := { input := x, info := info, elem := u }
  have hfn : (toIdealFnCore F c.desc c f).h2 hk = none := by
    simp [toIdealFnCore, RandomOracle.ofList, hk, hlk]
  have h1 := runWith_simEnsureH1 F gen outBits κ C c.desc k x c f hc
  have hsc : f.serverCorrupt = false := by rw [hf.sc_eq]; exact decide_eq_false h10.1
  have hcc : f.clientCorrupt = true := by rw [hf.cc_eq]; exact decide_eq_true h10.2
  have hck : (c.key : ZMod (F.order c.desc)) = k := by
    rw [hc.key_eq h10.1, ZMod.natCast_zmod_val]
  constructor
  · intro v c' f' hm
    simp only [simHandleRO, hlk, h10.1, h10.2, not_true_eq_false, not_false_eq_true,
      and_self, ↓reduceIte, ProbOracleComp.runWith_bind] at hm
    rw [PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨⟨sc, c₁⟩, f₁⟩, hm1, hm2⟩
    obtain ⟨hc₁, hf₁, -⟩ := h1.1 sc c₁ f₁ hm1
    cases hf₁
    have h3 := runWith_simEnsureH3 F gen outBits κ C c.desc k info c₁ f hc₁
    rw [PMF.mem_support_bind_iff] at hm2
    rcases hm2 with ⟨⟨⟨m, c₂⟩, f₂⟩, hm3, hm4⟩
    obtain ⟨hc₂, hf₂, -⟩ := h3.1 m c₂ f₂ hm3
    cases hf₂
    have hsamp := runWith_simSampleH2 F gen outBits κ C c.desc k hk c₂ f hc₂
    by_cases ht0 : (((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))) == 0) = true
    · simp only [ht0, ↓reduceIte] at hm4
      exact ⟨(hsamp.1 v c' f' hm4).1, (hsamp.1 v c' f' hm4).2 ▸ hf⟩
    · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hm4
      by_cases hu : (u == F.smul (c.desc, (((c.key : ZMod (F.order c.desc)) +
          (m : ZMod (F.order c.desc)))⁻¹).val,
          blindWord F c.desc sc (F.encode c.desc (F.generator c.desc)))) = true
      · simp only [hu, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          fpoprfNetHandler_inl_of_mem F gen outBits κ C h10.2] at hm4
        by_cases hlt : f.usedCount info < f.allowedCount info
        · simp only [fpoprfOnInput, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hcc, hsc,
            Bool.not_false, hlt, and_self, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
            PMF.pure_map, PMF.bind_bind] at hm4
          rw [PMF.mem_support_bind_iff] at hm4
          rcases hm4 with ⟨⟨y, f₃⟩, htab, hrem⟩
          supp_cases hrem [runWith_norm]
          rcases evalTable_mem_support outBits _ _ htab with ⟨_, rfl⟩
          exact ⟨{ hc₂ with },
            ⟨hf.sec_eq, hf.param_eq, by simp [h10.1], by simp [h10.2], hf.honest_pk⟩⟩
        · simp only [fpoprfOnInput, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hcc, hsc,
            Bool.not_false, hlt, and_false, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind] at hm4
          exact ⟨(hsamp.1 v c' f' hm4).1, (hsamp.1 v c' f' hm4).2 ▸ hf⟩
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm4
        exact ⟨(hsamp.1 v c' f' hm4).1, (hsamp.1 v c' f' hm4).2 ▸ hf⟩
  · simp only [simHandleRO, idealFnROStep, hk, hlk, hfn, h10.1, h10.2, not_true_eq_false,
      not_false_eq_true, and_self, ↓reduceIte]
    refine runWith_bind_map_eq _ _ _ _ _ _ h1.2
      (fun (h1v, s₁) => (stepH3Fn F c.desc info s₁.h3).bind fun (m, h3') =>
        let s₂ := { s₁ with h3 := h3' }
        let t : ZMod (F.order c.desc) := k + m
        if t == 0 then idealFnSampleH2 F outBits κ c.desc hk s₂
        else if u == F.encode c.desc ((t⁻¹ * (h1v : ZMod (F.order c.desc))) • F.generator c.desc)
            then
          if s₁.usedLog.count info < s₁.allowedLog.count info then
            (stepTableFn outBits κ { keyTag := none, info := info, input := x } s₁.table).map
              fun (y, tab') => (.digest y, { s₂ with
                usedLog := info :: s₁.usedLog, table := tab',
                h2 := Function.update s₁.h2 hk (some y) })
          else idealFnSampleH2 F outBits κ c.desc hk s₂
        else idealFnSampleH2 F outBits κ c.desc hk s₂)
      _ (fun _ => rfl) fun ⟨sc, c₁⟩ f₁ hm1 => ?_
    obtain ⟨hc₁, hf₁, h1u, rfl⟩ := h1.1 sc c₁ f₁ hm1
    cases hf₁
    have h3 := runWith_simEnsureH3 F gen outBits κ C c.desc k info c₁ f hc₁
    refine runWith_bind_map_eq _ _ _ _ _ _ h3.2
      (fun (m, s₂) =>
        let t : ZMod (F.order c.desc) := k + m
        if t == 0 then idealFnSampleH2 F outBits κ c.desc hk s₂
        else if u == F.encode c.desc
            ((t⁻¹ * (decodeUnit F c.desc (.ofUnit h1u) : ZMod (F.order c.desc))) •
              F.generator c.desc) then
          if s₂.usedLog.count info < s₂.allowedLog.count info then
            (stepTableFn outBits κ { keyTag := none, info := info, input := x } s₂.table).map
              fun (y, tab') => (.digest y, { s₂ with
                usedLog := info :: s₂.usedLog, table := tab',
                h2 := Function.update s₂.h2 hk (some y) })
          else idealFnSampleH2 F outBits κ c.desc hk s₂
        else idealFnSampleH2 F outBits κ c.desc hk s₂)
      _ (fun _ => rfl) fun ⟨m, c₂⟩ f₂ hm3 => ?_
    obtain ⟨hc₂, hf₂, -⟩ := h3.1 m c₂ f₂ hm3
    cases hf₂
    have hsamp := runWith_simSampleH2 F gen outBits κ C c.desc k hk c₂ f hc₂
    have hsmul : F.smul (c.desc, ((k + (m : ZMod (F.order c.desc)))⁻¹).val,
        blindWord F c.desc (.ofUnit h1u) (F.encode c.desc (F.generator c.desc))) =
        F.encode c.desc (((k + (m : ZMod (F.order c.desc)))⁻¹ *
          (h1u : ZMod (F.order c.desc))) • F.generator c.desc) := by
      rw [blindWord_ofUnit_encode, F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul]
    dsimp only
    rw [hck, decodeUnit_ofUnit]
    by_cases ht0 : ((k + (m : ZMod (F.order c.desc))) == 0) = true
    · simp only [ht0, ↓reduceIte]; exact hsamp.2
    · simp only [ht0, Bool.false_eq_true, ↓reduceIte, hsmul]
      by_cases hu : (u == F.encode c.desc (((k + (m : ZMod (F.order c.desc)))⁻¹ *
          (h1u : ZMod (F.order c.desc))) • F.generator c.desc)) = true
      · simp only [hu, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          fpoprfNetHandler_inl_of_mem F gen outBits κ C h10.2]
        by_cases hlt : f.usedCount info < f.allowedCount info
        · have hlt' : (toIdealFnCore F c.desc c₂ f).usedLog.count info <
              (toIdealFnCore F c.desc c₂ f).allowedLog.count info := hlt
          simp only [fpoprfOnInput, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hcc, hsc,
            Bool.not_false, hlt, hlt', and_self, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.map_bind, PMF.pure_map, PMF.bind_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
          let fUsed := { f with
            serverCorrupt := false, clientCorrupt := true, usedLog := info :: f.usedLog }
          let key : POPRFTableKey := { keyTag := none, info := info, input := x }
          have htab := evalTable_map_ofList outBits κ key fUsed hf.sec_eq
          dsimp only [toIdealFnCore]
          rw [← htab, PMF.map_comp, ← PMF.bind_pure_comp]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨y, f₃⟩ hmt => ?_
          rcases evalTable_mem_support outBits key fUsed hmt with ⟨tab', rfl⟩
          dsimp only [Function.comp_apply, toIdealFnCore, fUsed]
          congr 3
          exact ofList_cons_update c₂.h2Cache hk y
        · have hlt' : ¬ (toIdealFnCore F c.desc c₂ f).usedLog.count info <
              (toIdealFnCore F c.desc c₂ f).allowedLog.count info := hlt
          simp only [fpoprfOnInput, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, hcc, hsc,
            Bool.not_false, hlt, hlt', and_false, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
          exact hsamp.2
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]; exact hsamp.2

private theorem runWith_simHandleRO_hashOut (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (x info u : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) (hf : FStateInv F κ C d k f) :
    (∀ v c' f', ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).support →
        CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
    idealFnROStep F outBits κ C d k (.hashOut x info u) (toIdealFnCore F d c f) := by
  let hk : H2Key := { input := x, info := info, elem := u }
  cases hlk : c.h2Cache.lookup hk with
  | some y =>
    have hfn : (toIdealFnCore F d c f).h2 hk = some y := by
      simp [toIdealFnCore, RandomOracle.ofList, hk, hlk]
    refine ⟨fun v c' f' hm => ?_, ?_⟩
    · supp_cases hm [simHandleRO, hk, hlk, runWith_norm]
      exact ⟨hc, hf⟩
    · simp only [simHandleRO, idealFnROStep, hk, hlk, hfn, ProbOracleComp.runWith_pure,
        PMF.pure_map]
  | none =>
    by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
    · exact runWith_simHandleRO_hashOut_corruptServer F gen outBits κ h01 d k x info u c f hc hf hlk
    · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
      · exact runWith_simHandleRO_hashOut_corruptClient F gen outBits κ h10 d k x info u c f hc hf
          hlk
      · have hfn : (toIdealFnCore F d c f).h2 hk = none := by
          simp [toIdealFnCore, RandomOracle.ofList, hk, hlk]
        have h := runWith_simSampleH2 F gen outBits κ C d k hk c f hc
        refine ⟨fun v c' f' hm => ?_, ?_⟩
        · simp only [simHandleRO, hk, hlk, h01, h10, ↓reduceIte] at hm
          exact ⟨(h.1 v c' f' hm).1, (h.1 v c' f' hm).2 ▸ hf⟩
        · simpa only [simHandleRO, idealFnROStep, hk, hlk, hfn, h01, h10, ↓reduceIte] using h.2

private theorem runWith_simHandleRO (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (roQ : POPRFROQuery F) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) (hf : FStateInv F κ C d k f) :
    (∀ v c' f', ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C roQ c) f).support →
        CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C roQ c) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
    idealFnROStep F outBits κ C d k roQ (toIdealFnCore F d c f) := by
  classical
  have hcd := hc.desc_eq
  cases hcd
  cases roQ with
  | hashOut x info u =>
    exact runWith_simHandleRO_hashOut F gen outBits κ C c.desc k x info u c f hc hf
  | hashGroup d' x =>
    by_cases hdd : (F.encDesc d' == F.encDesc c.desc) = true
    · have h1 := runWith_simEnsureH1 F gen outBits κ C c.desc k x c f hc
      refine ⟨fun v c' f' hm => ?_, ?_⟩
      · simp only [simHandleRO, hdd, ↓reduceIte, ProbOracleComp.runWith_bind] at hm
        rw [PMF.mem_support_bind_iff] at hm
        rcases hm with ⟨⟨⟨sc, c₁⟩, f₁⟩, hm1, hm2⟩
        obtain ⟨hc₁, hf₁, -⟩ := h1.1 sc c₁ f₁ hm1
        supp_cases hm2 [runWith_norm]
        exact ⟨hc₁, hf₁ ▸ hf⟩
      · simp only [simHandleRO, idealFnROStep, hdd, ↓reduceIte]
        refine runWith_bind_pure_eq _ _ _ _ _ _ h1.2
          (fun (t, s') => (.groupElem (F.encode c.desc (t • F.generator c.desc)), s'))
          _ (fun _ => rfl) fun ⟨sc, c₁⟩ f₁ hm1 => ?_
        obtain ⟨-, -, t, rfl⟩ := h1.1 sc c₁ f₁ hm1
        simp [ProbOracleComp.runWith_pure, PMF.pure_map, blindWord_ofUnit_encode, decodeUnit_ofUnit]
    · cases hlk : c.h1Other.lookup (.hashGroup d' x) with
      | some w =>
        have hfn : (toIdealFnCore F c.desc c f).h1Other (.hashGroup d' x) = some w := by
          simp [toIdealFnCore, RandomOracle.ofList, hlk]
        refine ⟨fun v c' f' hm => ?_, ?_⟩
        · supp_cases hm [simHandleRO, hdd, Bool.false_eq_true, hlk, runWith_norm]
          exact ⟨hc, hf⟩
        · simp only [simHandleRO, idealFnROStep, hdd, Bool.false_eq_true, ↓reduceIte, hlk,
            ProbOracleComp.runWith_pure, PMF.pure_map, stepH1OtherFn,
            RandomOracle.answer_of_some _ _ _ _ hfn]
      | none =>
        have hfn : (toIdealFnCore F c.desc c f).h1Other (.hashGroup d' x) = none := by
          simp [toIdealFnCore, RandomOracle.ofList, hlk]
        refine ⟨fun v c' f' hm => ?_, ?_⟩
        · supp_cases hm [simHandleRO, hdd, Bool.false_eq_true, hlk, runWith_norm]
          exact ⟨{ hc with }, hf⟩
        · simp only [simHandleRO, idealFnROStep, hdd, Bool.false_eq_true, ↓reduceIte, hlk,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, stepH1OtherFn,
            RandomOracle.answer_of_none _ _ _ hfn, pmf_norm]
          refine congrArg (PMF.map · _) (funext fun (_, w) => ?_)
          congr 1; dsimp only [toIdealFnCore]; congr 1
          exact ofList_cons_update c.h1Other (.hashGroup d' x) w
  | hashInfo d' info =>
    by_cases hdd : (F.encDesc d' == F.encDesc c.desc) = true
    · have h3 := runWith_simEnsureH3 F gen outBits κ C c.desc k info c f hc
      refine ⟨fun v c' f' hm => ?_, ?_⟩
      · simp only [simHandleRO, hdd, ↓reduceIte, ProbOracleComp.runWith_bind] at hm
        rw [PMF.mem_support_bind_iff] at hm
        rcases hm with ⟨⟨⟨m, c₁⟩, f₁⟩, hm1, hm2⟩
        obtain ⟨hc₁, hf₁, -⟩ := h3.1 m c₁ f₁ hm1
        supp_cases hm2 [runWith_norm]
        exact ⟨hc₁, hf₁ ▸ hf⟩
      · simp only [simHandleRO, idealFnROStep, hdd, ↓reduceIte]
        refine runWith_bind_pure_eq _ _ _ _ _ _ h3.2
          (fun (m, s') => (.scalar m.val, s')) _ (fun _ => rfl) fun ⟨m, c₁⟩ f₁ hm1 => ?_
        obtain ⟨-, -, hlt⟩ := h3.1 m c₁ f₁ hm1
        simp [ProbOracleComp.runWith_pure, PMF.pure_map, ZMod.val_natCast_of_lt hlt]
    · cases hlk : c.h3Other.lookup (.hashInfo d' info) with
      | some m =>
        have hfn : (toIdealFnCore F c.desc c f).h3Other (.hashInfo d' info) = some m := by
          simp [toIdealFnCore, RandomOracle.ofList, hlk]
        refine ⟨fun v c' f' hm => ?_, ?_⟩
        · supp_cases hm [simHandleRO, hdd, Bool.false_eq_true, hlk, runWith_norm]
          exact ⟨hc, hf⟩
        · simp only [simHandleRO, idealFnROStep, hdd, Bool.false_eq_true, ↓reduceIte, hlk,
            ProbOracleComp.runWith_pure, PMF.pure_map, stepH3OtherFn,
            RandomOracle.answer_of_some _ _ _ _ hfn]
      | none =>
        have hfn : (toIdealFnCore F c.desc c f).h3Other (.hashInfo d' info) = none := by
          simp [toIdealFnCore, RandomOracle.ofList, hlk]
        refine ⟨fun v c' f' hm => ?_, ?_⟩
        · supp_cases hm [simHandleRO, hdd, Bool.false_eq_true, hlk, runWith_norm]
          exact ⟨{ hc with }, hf⟩
        · simp only [simHandleRO, idealFnROStep, hdd, Bool.false_eq_true, ↓reduceIte, hlk,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, ProbComp.eval_uniform, stepH3OtherFn,
            RandomOracle.answer_of_none _ _ _ hfn, pmf_norm]
          refine congrArg (PMF.map · _) (funext fun m => ?_)
          congr 1; dsimp only [toIdealFnCore]; congr 1
          exact ofList_cons_update c.h3Other (.hashInfo d' info) m.val
  | hashChal d' y b a t1 t2 =>
    by_cases hdd : (F.encDesc d' == F.encDesc c.desc) = true
    · let ck : HChalKey :=
        { tweakedPK := y, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
      have hch := runWith_simQueryHChal F gen outBits κ C c.desc k ck c f hc
      refine ⟨fun v c' f' hm => ?_, ?_⟩
      · simp only [simHandleRO, hdd, ↓reduceIte, ProbOracleComp.runWith_bind] at hm
        rw [PMF.mem_support_bind_iff] at hm
        rcases hm with ⟨⟨⟨ch, c₁⟩, f₁⟩, hm1, hm2⟩
        obtain ⟨hc₁, hf₁, -⟩ := hch.1 ch c₁ f₁ hm1
        supp_cases hm2 [runWith_norm]
        exact ⟨hc₁, hf₁ ▸ hf⟩
      · simp only [simHandleRO, idealFnROStep, hdd, ↓reduceIte]
        refine runWith_bind_pure_eq _ _ _ _ _ _ hch.2
          (fun (ch, s') => (.scalar ch.val, s')) _ (fun _ => rfl) fun ⟨ch, c₁⟩ f₁ hm1 => ?_
        obtain ⟨-, -, hlt⟩ := hch.1 ch c₁ f₁ hm1
        simp [ProbOracleComp.runWith_pure, PMF.pure_map, ZMod.val_natCast_of_lt hlt]
    · cases hlk : c.hChalOther.lookup (.hashChal d' y b a t1 t2) with
      | some ch =>
        have hfn :
            (toIdealFnCore F c.desc c f).hChalOther (.hashChal d' y b a t1 t2) = some ch := by
          simp [toIdealFnCore, RandomOracle.ofList, hlk]
        refine ⟨fun v c' f' hm => ?_, ?_⟩
        · supp_cases hm [simHandleRO, hdd, Bool.false_eq_true, hlk, runWith_norm]
          exact ⟨hc, hf⟩
        · simp only [simHandleRO, idealFnROStep, hdd, Bool.false_eq_true, ↓reduceIte, hlk,
            ProbOracleComp.runWith_pure, PMF.pure_map, stepHChalOtherFn,
            RandomOracle.answer_of_some _ _ _ _ hfn]
      | none =>
        have hfn : (toIdealFnCore F c.desc c f).hChalOther (.hashChal d' y b a t1 t2) = none := by
          simp [toIdealFnCore, RandomOracle.ofList, hlk]
        refine ⟨fun v c' f' hm => ?_, ?_⟩
        · supp_cases hm [simHandleRO, hdd, Bool.false_eq_true, hlk, runWith_norm]
          exact ⟨{ hc with }, hf⟩
        · simp only [simHandleRO, idealFnROStep, hdd, Bool.false_eq_true, ↓reduceIte, hlk,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, ProbComp.eval_uniform, stepHChalOtherFn,
            RandomOracle.answer_of_none _ _ _ hfn, pmf_norm]
          refine congrArg (PMF.map · _) (funext fun ch => ?_)
          congr 1; dsimp only [toIdealFnCore]; congr 1
          exact ofList_cons_update c.hChalOther (.hashChal d' y b a t1 t2) ch.val

private theorem runWith_simHandleNet_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (info a : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) (hf : FStateInv F κ C d k f) :
    (∀ r c' f', ((r, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus (.deliverToServer info a) c) f).support →
        CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus (.deliverToServer info a) c) f).map
      (fun ((r, c'), f') => (r, toIdealFnCore F d c' f')) =
    idealFnNetStep F outBits κ C d k (.deliverToServer info a) (toIdealFnCore F d c f) := by
  have hcd := hc.desc_eq
  cases hcd
  have hbl : ((toIdealFnCore F c.desc c f).simBlinded.map fun sb =>
      ({ info := sb.info, blindedMsg := sb.blindedMsg } : POPRFBlindedReq)) =
      (c.simBlinded.map fun sb =>
        ({ info := sb.info, blindedMsg := sb.blindedMsg } : POPRFBlindedReq)) := by
    cases hsb : c.simBlinded <;> simp [toIdealFnCore, hsb]
  by_cases hallow : allowDeliverToServer F C c.desc c.serverUsedLog f.allowedLog c.simResp
      (c.simBlinded.map fun sb => { info := sb.info, blindedMsg := sb.blindedMsg }) info a = true
  · have h0 : (0 : Fin 2) ∉ C := by
      simp only [allowDeliverToServer, Bool.and_eq_true, decide_eq_true_eq] at hallow
      exact hallow.1.1.1.1
    have hck : (c.key : ZMod (F.order c.desc)) = k := by
      rw [hc.key_eq h0, ZMod.natCast_zmod_val]
    have h3 := runWith_simEnsureH3 F gen outBits κ C c.desc k info c f hc
    constructor
    · intro r c' f' hm
      simp only [simHandleNet, POPRFState.toStatus, hallow, ↓reduceIte,
        ProbOracleComp.runWith_bind] at hm
      rw [PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨⟨⟨m, c₁⟩, f₁⟩, hm1, hm2⟩
      obtain ⟨hc₁, hf₁, -⟩ := h3.1 m c₁ f₁ hm1
      cases hf₁
      by_cases ht0 : (((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))) == 0) = true
      · supp_cases hm2 [ht0, runWith_norm]
        exact ⟨hc₁, hf⟩
      · supp_cases hm2 [ht0, Bool.false_eq_true, runWith_norm]
        rename_i ch sResp
        let t : ZMod (F.order c.desc) :=
          (c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc))
        let b := F.smul (c.desc, (t⁻¹ : ZMod (F.order c.desc)).val, a)
        let tweakedPK := F.encode c.desc (t • F.generator c.desc)
        let π : DLEQProof := { challenge := ch.val, response := sResp.val }
        let ck : HChalKey :=
          { tweakedPK := tweakedPK, evalElem := b, blindedElem := a,
            t1 := dleqRecomputeT1 F c.desc tweakedPK π,
            t2 := dleqRecomputeT2 F c.desc b a π }
        refine ⟨{ hc₁ with
          hChal_lt := fun ck' ch' hl' => by
            dsimp only at hl'
            cases hlk : c₁.hChalCache.lookup ck with
            | some _ =>
              change (match c₁.hChalCache.lookup ck with
                | some _ => c₁.hChalCache | none => (ck, ch.val) :: c₁.hChalCache).lookup ck' =
                some ch' at hl'
              rw [hlk] at hl'
              exact hc₁.hChal_lt ck' ch' hl'
            | none =>
              change (match c₁.hChalCache.lookup ck with
                | some _ => c₁.hChalCache | none => (ck, ch.val) :: c₁.hChalCache).lookup ck' =
                some ch' at hl'
              rw [hlk] at hl'
              by_cases hcc : ck' = ck
              · subst hcc
                simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl'
                rw [← hl']; exact ZMod.val_lt ch
              · rw [lookup_cons_of_ne hcc] at hl'
                exact hc₁.hChal_lt ck' ch' hl' }, hf⟩
    · have hallow' : allowDeliverToServer F C c.desc (toIdealFnCore F c.desc c f).serverUsedLog
          (toIdealFnCore F c.desc c f).allowedLog (toIdealFnCore F c.desc c f).simResp
          ((toIdealFnCore F c.desc c f).simBlinded.map fun sb =>
            { info := sb.info, blindedMsg := sb.blindedMsg }) info a = true := by
        rw [hbl]; exact hallow
      simp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, hallow, hallow', ↓reduceIte]
      refine runWith_bind_map_eq _ _ _ _ _ _ h3.2
        (fun (m, s₁) =>
          let t : ZMod (F.order c.desc) := k + m
          if t == 0 then PMF.pure ((POPRFNetR.ack : POPRFNetR F.Desc), s₁)
          else
            let b := F.smul (c.desc, (t⁻¹ : ZMod (F.order c.desc)).val, a)
            let tweakedPK := F.encode c.desc (t • F.generator c.desc)
            (PMF.uniformOfFintype (ZMod (F.order c.desc))).bind fun ch =>
              (PMF.uniformOfFintype (ZMod (F.order c.desc))).map fun sResp =>
                let π : DLEQProof := { challenge := ch.val, response := sResp.val }
                let t1 := dleqRecomputeT1 F c.desc tweakedPK π
                let t2 := dleqRecomputeT2 F c.desc b a π
                let ck : HChalKey :=
                  { tweakedPK := tweakedPK, evalElem := b, blindedElem := a, t1 := t1, t2 := t2 }
                let hChal' := match s₁.hChal ck with
                  | some _ => s₁.hChal
                  | none => Function.update s₁.hChal ck (some ch)
                ((POPRFNetR.ack : POPRFNetR F.Desc), { s₁ with
                  hChal := hChal',
                  simResp := some { info := info, evalElem := b, proof := π },
                  serverUsedLog := info :: s₁.serverUsedLog }))
        _ (fun ⟨m, h3'⟩ => by
          dsimp only
          split_ifs
          · rfl
          · refine congrArg (PMF.bind _) (funext fun ch =>
              congrArg (PMF.map · _) (funext fun sResp => ?_))
            congr 2
            cases (toIdealFnCore F c.desc c f).hChal _ <;> rfl) fun ⟨m, c₁⟩ f₁ hm1 => ?_
      obtain ⟨hc₁, hf₁, -⟩ := h3.1 m c₁ f₁ hm1
      cases hf₁
      dsimp only
      rw [hck]
      by_cases ht0 : ((k + (m : ZMod (F.order c.desc))) == 0) = true
      · simp only [ht0, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      · simp only [ht0, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbComp.eval_uniform,
          pmf_norm]
        refine congrArg (PMF.bind _) (funext fun ch =>
          congrArg (PMF.map · _) (funext fun sResp => ?_))
        congr 1; dsimp only [toIdealFnCore]; congr 1
        set ck : HChalKey :=
          { tweakedPK := F.encode c.desc ((k + (m : ZMod (F.order c.desc))) • F.generator c.desc),
            evalElem := F.smul (c.desc, ((k + (m : ZMod (F.order c.desc)))⁻¹).val, a),
            blindedElem := a,
            t1 := dleqRecomputeT1 F c.desc
              (F.encode c.desc ((k + (m : ZMod (F.order c.desc))) • F.generator c.desc))
              { challenge := ch.val, response := sResp.val },
            t2 := dleqRecomputeT2 F c.desc
              (F.smul (c.desc, ((k + (m : ZMod (F.order c.desc)))⁻¹).val, a)) a
              { challenge := ch.val, response := sResp.val } }
        cases hlk : c₁.hChalCache.lookup ck with
        | some _ => simp [RandomOracle.ofList, hlk]
        | none =>
          simp only [RandomOracle.ofList, hlk, Option.map_none]
          simpa only [RandomOracle.ofList, ZMod.natCast_zmod_val] using
            ofList_cons_map_update (fun n : ℕ => (n : ZMod (F.order c.desc)))
              c₁.hChalCache ck ch.val
  · have hallow' : allowDeliverToServer F C c.desc (toIdealFnCore F c.desc c f).serverUsedLog
        (toIdealFnCore F c.desc c f).allowedLog (toIdealFnCore F c.desc c f).simResp
        ((toIdealFnCore F c.desc c f).simBlinded.map fun sb =>
          { info := sb.info, blindedMsg := sb.blindedMsg }) info a ≠ true := by
      rw [hbl]; exact hallow
    refine ⟨fun r c' f' hm => ?_, ?_⟩
    · supp_cases hm [simHandleNet, POPRFState.toStatus, hallow, Bool.false_eq_true, runWith_norm]
      exact ⟨hc, hf⟩
    · simp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, hallow, hallow',
        Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem runWith_simHandleNet_deliverClient_some (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (b : List Bool) (π : DLEQProof) (c : POPRFSimCore F)
    (f : POPRFState F.Desc) (hc : CoreInv F C d k c) (hf : FStateInv F κ C d k f)
    {sb : SimBlindedReq} (hsb : c.simBlinded = some sb) {pk : List Bool}
    (hpk : f.committedKey = some pk)
    (hallow : allowDeliverToClient F C d (some pk) c.simResp sb.info b π = true) :
    (∀ r c' f', ((r, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus (.deliverToClient b π) c) f).support →
        CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus (.deliverToClient b π) c) f).map
      (fun ((r, c'), f') => (r, toIdealFnCore F d c' f')) =
    idealFnNetStep F outBits κ C d k (.deliverToClient b π) (toIdealFnCore F d c f) := by
  classical
  have hcd := hc.desc_eq
  cases hcd
  have h3 := runWith_simEnsureH3 F gen outBits κ C c.desc k sb.info c f hc
  constructor
  · intro r c' f' hm
    simp only [simHandleNet, POPRFState.toStatus, hsb, hpk, hallow, ↓reduceIte,
      ProbOracleComp.runWith_bind] at hm
    rw [PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨⟨m, c₁⟩, f₁⟩, hm1, hm2⟩
    obtain ⟨hc₁, hf₁, -⟩ := h3.1 m c₁ f₁ hm1
    cases hf₁
    by_cases htw : (tweakPKWord F c.desc pk m == F.encode c.desc 0) = true
    · supp_cases hm2 [htw, runWith_norm]
      exact ⟨hc₁, hf⟩
    · simp only [htw, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind] at hm2
      rw [PMF.mem_support_bind_iff] at hm2
      rcases hm2 with ⟨⟨⟨cVal, c₂⟩, f₂⟩, hm3, hm4⟩
      let ck : HChalKey :=
        { tweakedPK := tweakPKWord F c.desc pk m, evalElem := b,
          blindedElem := sb.blindedMsg,
          t1 := dleqRecomputeT1 F c.desc (tweakPKWord F c.desc pk m) π,
          t2 := dleqRecomputeT2 F c.desc b sb.blindedMsg π }
      have hch := runWith_simQueryHChal F gen outBits κ C c.desc k ck c₁ f hc₁
      obtain ⟨hc₂, hf₂, -⟩ := hch.1 cVal c₂ f₂ hm3
      cases hf₂
      by_cases hchk : (cVal == π.challenge) = true
      · simp only [hchk, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          fpoprfNetHandler_inr] at hm4
        rw [PMF.mem_support_bind_iff] at hm4
        rcases hm4 with ⟨⟨_, f₃⟩, hbd, hrem⟩
        supp_cases hrem [runWith_norm]
        rw [PMF.mem_support_map_iff] at hbd
        rcases hbd with ⟨⟨out, f₃'⟩, hbd', hEq⟩
        cases congrArg Prod.snd hEq
        exact ⟨{ hc₂ with blind_unit := fun _ h => nomatch h },
          fpoprfOnBackdoor_fstate_inv F outBits κ C c.desc k .deliver f hf hbd'⟩
      · supp_cases hm4 [hchk, Bool.false_eq_true, runWith_norm]
        exact ⟨hc₂, hf⟩
  · simp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, hsb, hpk, hallow, ↓reduceIte]
    have hsb' : (toIdealFnCore F c.desc c f).simBlinded =
        some { info := sb.info, blind := decodeUnit F c.desc sb.blind,
               blindedMsg := sb.blindedMsg } := by
      simp [toIdealFnCore, hsb]
    have hpk' : (toIdealFnCore F c.desc c f).committedKey = some pk := hpk
    have hresp' : (toIdealFnCore F c.desc c f).simResp = c.simResp := rfl
    simp only [hsb', hpk', hresp', hallow, ↓reduceIte]
    refine runWith_bind_map_eq _ _ _ _ _ _ h3.2
      (fun (m, s₁) =>
        let tweakedPK := tweakPKWord F c.desc pk m.val
        if tweakedPK == F.encode c.desc 0 then PMF.pure (.ack, s₁)
        else
          let t1 := dleqRecomputeT1 F c.desc tweakedPK π
          let t2 := dleqRecomputeT2 F c.desc b sb.blindedMsg π
          let ck : HChalKey :=
            { tweakedPK := tweakedPK, evalElem := b, blindedElem := sb.blindedMsg,
              t1 := t1, t2 := t2 }
          (stepHChalFn F c.desc ck s₁.hChal).bind fun (cVal, hChal') =>
            let s₂ := { s₁ with hChal := hChal' }
            if cVal.val == π.challenge then
              let resp' := if (0 : Fin 2) ∈ C then s₂.simResp else none
              match s₂.pending with
              | none => PMF.pure (.ack, { s₂ with simResp := resp', simBlinded := none })
              | some pend =>
                if (0 : Fin 2) ∈ C then
                  (stepTableFn outBits κ
                    { keyTag := some pk, info := pend.info, input := pend.input }
                    s₂.table).map fun (y, tab') =>
                      (.ack, { s₂ with
                        pending := none, ready := some y, table := tab',
                        simResp := resp', simBlinded := none })
                else if s₂.usedLog.count pend.info < s₂.allowedLog.count pend.info then
                  (stepTableFn outBits κ
                    { keyTag := none, info := pend.info, input := pend.input }
                    s₂.table).map fun (y, tab') =>
                      (.ack, { s₂ with
                        pending := none, usedLog := pend.info :: s₂.usedLog,
                        ready := some y, table := tab',
                        simResp := resp', simBlinded := none })
                else PMF.pure (.ack, { s₂ with simResp := resp', simBlinded := none })
            else PMF.pure (.ack, s₂))
      _ (fun ⟨m, h3'⟩ => by simp only [hpk', hsb', hresp']) fun ⟨m, c₁⟩ f₁ hm1 => ?_
    obtain ⟨hc₁, hf₁, hmlt⟩ := h3.1 m c₁ f₁ hm1
    cases hf₁
    dsimp only
    rw [ZMod.val_natCast_of_lt hmlt]
    by_cases htw : (tweakPKWord F c.desc pk m == F.encode c.desc 0) = true
    · simp only [htw, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    · simp only [htw, Bool.false_eq_true, ↓reduceIte]
      let ck : HChalKey :=
        { tweakedPK := tweakPKWord F c.desc pk m, evalElem := b,
          blindedElem := sb.blindedMsg,
          t1 := dleqRecomputeT1 F c.desc (tweakPKWord F c.desc pk m) π,
          t2 := dleqRecomputeT2 F c.desc b sb.blindedMsg π }
      have hch := runWith_simQueryHChal F gen outBits κ C c.desc k ck c₁ f hc₁
      refine runWith_bind_map_eq _ _ _ _ _ _ hch.2
        (fun (cVal, s₂) =>
          if cVal.val == π.challenge then
            let resp' := if (0 : Fin 2) ∈ C then s₂.simResp else none
            match s₂.pending with
            | none => PMF.pure (.ack, { s₂ with simResp := resp', simBlinded := none })
            | some pend =>
              if (0 : Fin 2) ∈ C then
                (stepTableFn outBits κ
                  { keyTag := some pk, info := pend.info, input := pend.input }
                  s₂.table).map fun (y, tab') =>
                    (.ack, { s₂ with
                      pending := none, ready := some y, table := tab',
                      simResp := resp', simBlinded := none })
              else if s₂.usedLog.count pend.info < s₂.allowedLog.count pend.info then
                (stepTableFn outBits κ
                  { keyTag := none, info := pend.info, input := pend.input }
                  s₂.table).map fun (y, tab') =>
                    (.ack, { s₂ with
                      pending := none, usedLog := pend.info :: s₂.usedLog,
                      ready := some y, table := tab',
                      simResp := resp', simBlinded := none })
              else PMF.pure (.ack, { s₂ with simResp := resp', simBlinded := none })
          else PMF.pure (.ack, s₂))
        _ (fun _ => rfl) fun ⟨cVal, c₂⟩ f₂ hm3 => ?_
      obtain ⟨hc₂, hf₂, hclt⟩ := hch.1 cVal c₂ f₂ hm3
      cases hf₂
      dsimp only
      rw [ZMod.val_natCast_of_lt hclt]
      by_cases hchk : (cVal == π.challenge) = true
      · simp only [hchk, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          fpoprfNetHandler_inr, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map]
        cases hp : f.pending with
        | none => simp [fpoprfOnBackdoor, hp, toIdealFnCore]
        | some pend =>
          by_cases h0 : (0 : Fin 2) ∈ C
          · have hsc : f.serverCorrupt = true := by rw [hf.sc_eq]; exact decide_eq_true h0
            simp only [fpoprfOnBackdoor, hp, hsc, hpk, h0, ↓reduceIte, toIdealFnCore,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
            let fNone := { f with
              serverCorrupt := true, committedKey := some pk, pending := none }
            let key : POPRFTableKey :=
              { keyTag := some pk, info := pend.info, input := pend.input }
            have htab := evalTable_map_ofList outBits κ key fNone hf.sec_eq
            rw [← htab, PMF.map_comp, ← PMF.bind_pure_comp]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨y, f₃⟩ hmt => ?_
            rcases evalTable_mem_support outBits key fNone hmt with ⟨tab', rfl⟩
            simp [Function.comp_apply, fNone]
          · have hsc : f.serverCorrupt = false := by rw [hf.sc_eq]; exact decide_eq_false h0
            by_cases hlt : f.usedCount pend.info < f.allowedCount pend.info
            · have hlt' : f.usedLog.count pend.info < f.allowedLog.count pend.info := hlt
              simp only [fpoprfOnBackdoor, hp, hsc, h0, hlt, hlt', Bool.false_eq_true, ↓reduceIte,
                toIdealFnCore, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
              let fUsed := { f with
                serverCorrupt := false, pending := none, usedLog := pend.info :: f.usedLog }
              let key : POPRFTableKey :=
                { keyTag := none, info := pend.info, input := pend.input }
              have htab := evalTable_map_ofList outBits κ key fUsed hf.sec_eq
              rw [← htab, PMF.map_comp, ← PMF.bind_pure_comp]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨y, f₃⟩ hmt => ?_
              rcases evalTable_mem_support outBits key fUsed hmt with ⟨tab', rfl⟩
              simp [Function.comp_apply, fUsed]
            · have hlt' : ¬ f.usedLog.count pend.info < f.allowedLog.count pend.info := hlt
              simp [fpoprfOnBackdoor, hp, hsc, h0, hlt, hlt', toIdealFnCore]
      · simp only [hchk, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem runWith_simHandleNet_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (b : List Bool) (π : DLEQProof) (c : POPRFSimCore F)
    (f : POPRFState F.Desc) (hc : CoreInv F C d k c) (hf : FStateInv F κ C d k f) :
    (∀ r c' f', ((r, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus (.deliverToClient b π) c) f).support →
        CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus (.deliverToClient b π) c) f).map
      (fun ((r, c'), f') => (r, toIdealFnCore F d c' f')) =
    idealFnNetStep F outBits κ C d k (.deliverToClient b π) (toIdealFnCore F d c f) := by
  have hcd := hc.desc_eq
  cases hcd
  cases hsb : c.simBlinded with
  | none =>
    refine ⟨fun r c' f' hm => ?_, ?_⟩
    · supp_cases hm [simHandleNet, hsb, runWith_norm]
      exact ⟨hc, hf⟩
    · simp only [simHandleNet, idealFnNetStep, toIdealFnCore, hsb, Option.map_none,
        ProbOracleComp.runWith_pure, PMF.pure_map]
  | some sb =>
    cases hpk : f.committedKey with
    | none =>
      refine ⟨fun r c' f' hm => ?_, ?_⟩
      · by_cases hallow :
            allowDeliverToClient F C c.desc none c.simResp sb.info b π = true
        · supp_cases hm [simHandleNet, POPRFState.toStatus, hsb, hpk, hallow, runWith_norm]
          exact ⟨hc, hf⟩
        · supp_cases hm [simHandleNet, POPRFState.toStatus, hsb, hpk, hallow, Bool.false_eq_true,
            runWith_norm]
          exact ⟨hc, hf⟩
      · by_cases hallow :
            allowDeliverToClient F C c.desc none c.simResp sb.info b π = true
        · simp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, toIdealFnCore, hsb,
            Option.map_some, hpk, hallow, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
        · simp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, toIdealFnCore, hsb,
            Option.map_some, hpk, hallow, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_pure, PMF.pure_map]
    | some pk =>
      by_cases hallow :
          allowDeliverToClient F C c.desc (some pk) c.simResp sb.info b π = true
      · exact runWith_simHandleNet_deliverClient_some F gen outBits κ C c.desc k b π c f hc hf hsb
          hpk hallow
      · refine ⟨fun r c' f' hm => ?_, ?_⟩
        · supp_cases hm [simHandleNet, POPRFState.toStatus, hsb, hpk, hallow, Bool.false_eq_true,
            runWith_norm]
          exact ⟨hc, hf⟩
        · simp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, toIdealFnCore, hsb,
            Option.map_some, hpk, hallow, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem runWith_simHandleNet (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (netQ : POPRFNetQ) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F C d k c) (hf : FStateInv F κ C d k f) :
    (∀ r c' f', ((r, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus netQ c) f).support →
        CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus netQ c) f).map
      (fun ((r, c'), f') => (r, toIdealFnCore F d c' f')) =
    idealFnNetStep F outBits κ C d k netQ (toIdealFnCore F d c f) := by
  have hcd := hc.desc_eq
  cases hcd
  cases netQ with
  | deliverToServer info a =>
    exact runWith_simHandleNet_deliverServer F gen outBits κ C c.desc k info a c f hc hf
  | deliverToClient b π =>
    exact runWith_simHandleNet_deliverClient F gen outBits κ C c.desc k b π c f hc hf
  | readParams =>
    refine ⟨fun r c' f' hm => ?_, ?_⟩
    · supp_cases hm [simHandleNet, runWith_norm]; exact ⟨hc, hf⟩
    · simp [simHandleNet, idealFnNetStep]
  | readPK =>
    refine ⟨fun r c' f' hm => ?_, ?_⟩
    · supp_cases hm [simHandleNet, runWith_norm]; exact ⟨hc, hf⟩
    · simp [simHandleNet, idealFnNetStep, POPRFState.toStatus, toIdealFnCore]
  | readBlinded =>
    refine ⟨fun r c' f' hm => ?_, ?_⟩
    · supp_cases hm [simHandleNet, runWith_norm]; exact ⟨hc, hf⟩
    · cases hsb : c.simBlinded <;> simp [simHandleNet, idealFnNetStep, toIdealFnCore, hsb]
  | readResponse =>
    refine ⟨fun r c' f' hm => ?_, ?_⟩
    · supp_cases hm [simHandleNet, runWith_norm]; exact ⟨hc, hf⟩
    · simp [simHandleNet, idealFnNetStep, toIdealFnCore]
  | registerPK pk =>
    by_cases hreg :
        (decide ((0 : Fin 2) ∈ C) && f.committedKey.isNone && F.isElem (c.desc, pk)) = true
    · have h0 : (0 : Fin 2) ∈ C := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hreg; exact hreg.1.1
      have hnone : f.committedKey.isNone = true := by
        simp only [Bool.and_eq_true] at hreg; exact hreg.1.2
      have hsc : f.serverCorrupt = true := by rw [hf.sc_eq]; exact decide_eq_true h0
      refine ⟨fun r c' f' hm => ?_, ?_⟩
      · simp only [simHandleNet, POPRFState.toStatus, hreg, ↓reduceIte] at hm
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fpoprfNetHandler_inr,
          fpoprfOnBackdoor, hsc, hnone, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
          PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure] at hm
        supp_cases hm
        exact ⟨hc, ⟨hf.sec_eq, hf.param_eq, by simp [h0], hf.cc_eq, fun hn => absurd h0 hn⟩⟩
      · have hreg' : (decide ((0 : Fin 2) ∈ C) &&
            (toIdealFnCore F c.desc c f).committedKey.isNone && F.isElem (c.desc, pk)) = true :=
          hreg
        simp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, hreg, hreg', ↓reduceIte]
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fpoprfNetHandler_inr,
          fpoprfOnBackdoor, hsc, hnone, Bool.and_self, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
          PMF.pure_bind, ProbOracleComp.runWith_pure]
        rfl
    · refine ⟨fun r c' f' hm => ?_, ?_⟩
      · supp_cases hm [simHandleNet, POPRFState.toStatus, hreg, Bool.false_eq_true, runWith_norm]
        exact ⟨hc, hf⟩
      · simp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, toIdealFnCore, hreg,
          Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

/-! ### Shared `simWithCore` lifting and main ideal execution theorem -/

private theorem ideal_handle_simWithCore {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (fallback : β)
    (stepSim : POPRFStatus F.Desc → POPRFSimCore F → POPRFSimProg F (β × POPRFSimCore F))
    (stepFn : POPRFIdealFnState F d → PMF (β × POPRFIdealFnState F d))
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hinv : IdealInv F κ C d k (sim, f))
    (hstep : ∀ c, CoreInv F C d k c →
      (∀ b c' f', ((b, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (stepSim f.toStatus c) f).support → CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (stepSim f.toStatus c) f).map
        (fun ((b, c'), f') => (b, toIdealFnCore F d c' f')) = stepFn (toIdealFnCore F d c f)) :
    (∀ b st', (b, st') ∈ ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simWithCore F C fallback stepSim sim) f).map (Equiv.prodAssoc _ _ _)).support →
        IdealInv F κ C d k st') ∧
    ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simWithCore F C fallback stepSim sim) f).map (Equiv.prodAssoc _ _ _)).map
      (fun (b, st') => (b, toIdealFn F d st')) =
    (idealFnSync F C d (toIdealFn F d (sim, f))).bind stepFn := by
  obtain ⟨hinitCore, hinitEq⟩ := toIdealFnCore_simInitCore F κ C d k sim f hinv
  have hsync := runWith_simSyncBlinded F gen outBits κ C d k
    (simInitCore F C f.toStatus sim) f hinitCore
  constructor
  · intro b st' hm
    rw [runWith_simWithCore] at hm
    supp_cases hm with ⟨⟨⟨r, sim'⟩, f'⟩, hm1, rfl, rfl⟩
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm1
    rcases hm1 with ⟨⟨c₁, f₁⟩, hms, hm2⟩
    obtain ⟨hc₁, hf₁⟩ := hsync.1 c₁ f₁ hms
    cases hf₁
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm2
    rcases hm2 with ⟨⟨⟨r', c₂⟩, f₂⟩, hmr, hm3⟩
    obtain ⟨hc₂, hf₂⟩ := (hstep c₁ hc₁).1 r' c₂ f₂ hmr
    supp_cases hm3 [runWith_norm]
    exact ⟨hinv.sec_eq, hf₂, fun c hce => by cases hce; exact hc₂⟩
  · rw [runWith_simWithCore, PMF.map_comp, ← hinitEq]
    have hsync' : (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simSyncBlinded F C f.toStatus (simInitCore F C f.toStatus sim)) f).map
        (fun r => toIdealFnCore F d r.1 r.2) =
      (idealFnSync F C d (toIdealFnCore F d (simInitCore F C f.toStatus sim) f)).map id := by
      simpa only [PMF.map_id] using hsync.2
    refine runWith_bind_map_eq _ _ _ _ _ _ hsync' stepFn stepFn (fun _ => rfl) fun c₁ f₁ hms => ?_
    obtain ⟨hc₁, hf₁⟩ := hsync.1 c₁ f₁ hms
    cases hf₁
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind,
      PMF.pure_map, Function.comp_apply, Equiv.prodAssoc_apply, toIdealFn]
    rw [← (hstep c₁ hc₁).2, ← PMF.bind_pure_comp]
    rfl

private theorem wrap_simStep_inv_eq {α β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d)) (wrap : α → β) (p : POPRFSimProg F (α × POPRFSimCore F))
    (f : POPRFState F.Desc) (rhs : PMF (α × POPRFIdealFnState F d))
    (hp : (∀ a c' f', ((a, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        p f).support → CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) p f).map
        (fun ((a, c'), f') => (a, toIdealFnCore F d c' f')) = rhs) :
    (∀ b c' f', ((b, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (do let (a, c') ← p; return (wrap a, c')) f).support →
        CoreInv F C d k c' ∧ FStateInv F κ C d k f') ∧
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (do let (a, c') ← p; return (wrap a, c')) f).map
      (fun ((b, c'), f') => (b, toIdealFnCore F d c' f')) =
    rhs.map fun (a, s₂) => (wrap a, s₂) := by
  refine ⟨fun b c' f' hm => ?_, ?_⟩
  · rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨⟨a, c₁⟩, f₁⟩, hma, hmr⟩
    obtain ⟨hc₁, hf₁⟩ := hp.1 a c₁ f₁ hma
    supp_cases hmr [runWith_norm]
    exact ⟨hc₁, hf₁⟩
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind,
      PMF.pure_map]
    rw [← hp.2, PMF.map_comp, ← PMF.bind_pure_comp]
    rfl

private theorem ideal_handle_inv_and_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : ZMod (F.order d))
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (st : POPRFSimState F × POPRFState F.Desc) (hinv : IdealInv F κ C d k st) :
    (∀ a st', (a, st') ∈ (poprfIdealHandler F gen outBits κ C q st).support →
      IdealInv F κ C d k st') ∧
    (poprfIdealHandler F gen outBits κ C q st).map (fun (a, st') => (a, toIdealFn F d st')) =
      idealFnHandler F outBits κ C d k q (toIdealFn F d st) := by
  rcases st with ⟨sim, f⟩
  have hpar : f.param = d := hinv.f_inv.param_eq
  have hsec : sim.secParam = κ := hinv.sec_eq
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · refine ⟨fun a st' hm => ?_, ?_⟩
      · supp_cases hm [poprfIdealHandler_inl_of_mem F gen outBits κ C hi]
        exact hinv
      · simp [poprfIdealHandler_inl_of_mem F gen outBits κ C hi, idealFnHandler, hi]
    · refine ⟨fun a st' hm => ?_, ?_⟩
      · rw [poprfIdealHandler_inl_of_notMem F gen outBits κ C hi] at hm
        supp_cases hm with ⟨⟨out, f'⟩, h1, rfl, rfl⟩
        exact ⟨hinv.sec_eq, fpoprfOnInput_fstate_inv F outBits κ C d k i x f hinv.f_inv h1,
          hinv.core_inv⟩
      · rw [poprfIdealHandler_inl_of_notMem F gen outBits κ C hi, PMF.map_comp]
        by_cases h0 : i = 0
        · subst h0
          cases x with
          | serverEval info inp =>
            let key : POPRFTableKey := { keyTag := none, info := info, input := inp }
            have htab := evalTable_map_ofList outBits κ key f hinv.f_inv.sec_eq
            cases hc : sim.core with
            | none =>
              simp only [fpoprfOnInput, idealFnHandler, hi, ↓reduceIte, toIdealFn, toIdealFnCore,
                hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
              rw [← htab, PMF.map_comp, ← PMF.bind_pure_comp]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨y, f'⟩ hmt => ?_
              rcases evalTable_mem_support outBits key f hmt with ⟨tab', rfl⟩
              simp [Function.comp_apply, hc]
            | some c =>
              simp only [fpoprfOnInput, idealFnHandler, hi, ↓reduceIte, toIdealFn, toIdealFnCore,
                hc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
              rw [← htab, PMF.map_comp, ← PMF.bind_pure_comp]
              refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨y, f'⟩ hmt => ?_
              rcases evalTable_mem_support outBits key f hmt with ⟨tab', rfl⟩
              simp [Function.comp_apply, hc]
          | params =>
            cases hc : sim.core <;>
              simp [fpoprfOnInput, idealFnHandler, hi, hc, hpar, toIdealFn, toIdealFnCore]
          | publicKey | allow _ | eval _ _ | poll =>
            cases hc : sim.core <;>
              simp [fpoprfOnInput, idealFnHandler, hi, hc, toIdealFn, toIdealFnCore]
        · have h1 : i = 1 := by omega
          subst h1
          have hcc : f.clientCorrupt = false := by rw [hinv.f_inv.cc_eq]; exact decide_eq_false hi
          cases x with
          | params =>
            cases hc : sim.core <;>
              simp [fpoprfOnInput, idealFnHandler, hi, hc, hpar, toIdealFn, toIdealFnCore]
          | eval info inp =>
            cases hp : f.pending <;> cases hc : sim.core <;>
              simp [fpoprfOnInput, idealFnHandler, hi, hcc, hp, hc, toIdealFn, toIdealFnCore]
          | publicKey | poll | serverEval _ _ | allow _ =>
            cases hc : sim.core <;>
              simp [fpoprfOnInput, idealFnHandler, hi, hc, toIdealFn, toIdealFnCore]
  · refine ⟨fun a st' hm => ?_, ?_⟩
    · supp_cases hm [poprfIdealHandler_inr, poprfSimHandle, runWith_norm]
      exact hinv
    · simp [poprfIdealHandler_inr, poprfSimHandle, idealFnHandler, runWith_norm]
  · rw [poprfIdealHandler_inr]
    simp only [poprfSimHandle, idealFnHandler]
    exact ideal_handle_simWithCore (β := RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
      F gen outBits κ C d k (.inr (.inl .ack))
      (fun st c => do let (r, c') ← simHandleNet F C st netQ c; return (.inr (.inl r), c'))
      (fun s => (idealFnNetStep F outBits κ C d k netQ s).map fun (r, s₂) => (.inr (.inl r), s₂))
      sim f hinv fun c hc =>
        wrap_simStep_inv_eq F gen outBits κ C d k
          (fun r => (.inr (.inl r) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)))
          (simHandleNet F C f.toStatus netQ c) f _
          (runWith_simHandleNet F gen outBits κ C d k netQ c f hc hinv.f_inv)
  · by_cases hi : i ∈ C
    · rw [poprfIdealHandler_inr]
      simp only [poprfSimHandle, idealFnHandler, hi, ↓reduceIte, hsec]
      exact ideal_handle_simWithCore (β := RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
        F gen outBits κ C d k (.inr (.inr (.inl none)))
        (fun _ c => do let (v, c') ← simHandleRO F outBits κ C roQ c
                       return (.inr (.inr (.inl (some v))), c'))
        (fun s => (idealFnROStep F outBits κ C d k roQ s).map fun (v, s₂) =>
          (.inr (.inr (.inl (some v))), s₂))
        sim f hinv fun c hc =>
          wrap_simStep_inv_eq F gen outBits κ C d k
            (fun v => (.inr (.inr (.inl (some v))) :
              RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)))
            (simHandleRO F outBits κ C roQ c) f _
            (runWith_simHandleRO F gen outBits κ C d k roQ c f hc hinv.f_inv)
    · refine ⟨fun a st' hm => ?_, ?_⟩
      · supp_cases hm [poprfIdealHandler_inr, poprfSimHandle, hi, runWith_norm]
        exact hinv
      · simp [poprfIdealHandler_inr, poprfSimHandle, idealFnHandler, hi, runWith_norm]
  · rw [poprfIdealHandler_inr]
    simp only [poprfSimHandle, idealFnHandler, hsec]
    exact ideal_handle_simWithCore (β := RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
      F gen outBits κ C d k (.inr (.inr (.inr (.digest 0))))
      (fun _ c => do let (v, c') ← simHandleRO F outBits κ C roQ c
                     return (.inr (.inr (.inr v)), c'))
      (fun s => (idealFnROStep F outBits κ C d k roQ s).map fun (v, s₂) =>
        (.inr (.inr (.inr v)), s₂))
      sim f hinv fun c hc =>
        wrap_simStep_inv_eq F gen outBits κ C d k
          (fun v => (.inr (.inr (.inr v)) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)))
          (simHandleRO F outBits κ C roQ c) f _
          (runWith_simHandleRO F gen outBits κ C d k roQ c f hc hinv.f_inv)

/-- **Universal function-table ideal execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the ideal execution of `fpoprf` with `compSim poprfSim A`
equals sampling `d ← gen κ` and uniform `k : ZMod (F.order d)` and running `idealFnHandler`. -/
theorem eval_exec_poprfIdeal_eq_idealFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fpoprf gen (poprfPKGen F) outBits).toProtocol
        (compSim (poprfSim F outBits) A) C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k)
            (absorbAdversary C A Z κ z)
            { committedKey := if (0 : Fin 2) ∈ C then none
                              else some (F.encode d (k • F.generator d)) }).map Prod.fst := by
  rw [exec_compSim, exec, SSP.eval_run_eq_runWith]
  change (((pure ({ secParam := κ } : POPRFSimState F) >>= fun sim =>
      (fpoprf gen (poprfPKGen F) outBits).init κ C >>= fun f =>
        pure (sim, f)).eval).bind fun st =>
    (ProbOracleComp.runWith (poprfIdealHandler F gen outBits κ C)
      (absorbAdversary C A Z κ z) st).map Prod.fst) = _
  simp only [fpoprf, poprfPKGen, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, decide_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    refine (PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d))) _).symm.trans ?_
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    let f₀ : POPRFState F.Desc :=
      { secParam := κ, param := d, committedKey := none,
        serverCorrupt := true, clientCorrupt := decide ((1 : Fin 2) ∈ C) }
    exact ProbOracleComp.runWith_map_fst_of_invariant (poprfIdealHandler F gen outBits κ C)
      (idealFnHandler F outBits κ C d k) (toIdealFn F d) (IdealInv F κ C d k)
      (fun q st hinv a st' hm => (ideal_handle_inv_and_step F gen outBits κ C d k q st hinv).1
        a st' hm)
      (fun q st hinv => (ideal_handle_inv_and_step F gen outBits κ C d k q st hinv).2)
      (absorbAdversary C A Z κ z) ({ secParam := κ }, f₀)
      ⟨rfl, ⟨rfl, rfl, by simp [f₀, h0], rfl, fun hn => absurd h0 hn⟩, fun _ h => nomatch h⟩
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    let f₀ : POPRFState F.Desc :=
      { secParam := κ, param := d, committedKey := some (F.encode d (k • F.generator d)),
        serverCorrupt := false, clientCorrupt := decide ((1 : Fin 2) ∈ C) }
    exact ProbOracleComp.runWith_map_fst_of_invariant (poprfIdealHandler F gen outBits κ C)
      (idealFnHandler F outBits κ C d k) (toIdealFn F d) (IdealInv F κ C d k)
      (fun q st hinv a st' hm => (ideal_handle_inv_and_step F gen outBits κ C d k q st hinv).1
        a st' hm)
      (fun q st hinv => (ideal_handle_inv_and_step F gen outBits κ C d k q st hinv).2)
      (absorbAdversary C A Z κ z) ({ secParam := κ }, f₀)
      ⟨rfl, ⟨rfl, rfl, by simp [f₀, h0], rfl, fun _ => rfl⟩, fun _ h => nomatch h⟩

end Cslib.Crypto.Protocols.UC.POPRF
