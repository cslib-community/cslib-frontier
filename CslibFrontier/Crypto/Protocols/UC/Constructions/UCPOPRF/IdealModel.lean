/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.IdealModel
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Model
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Sim
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Function-Table Ideal Execution Model for `3HashSDHI` UC POPRF

This module defines the function-table ideal execution state `IdealFnState` and `StateT _ PMF`
handler `idealFnHandler` for `(fpoprf, compSim poprfSim A)`, and lifts the ideal execution onto
`idealFnHandler` parameterized by a fixed sampled group description `d : F.Desc` and uniform
simulated server key `k : ZMod (F.order d)` for every static corruption set `C : Finset (Fin 2)`.
Together with `eval_exec_poprfReal_eq_realFn` (`Model.lean`), both real and ideal executions share
the exact outer sampling
`(gen κ).eval.bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k => ...` and
absorbed program `absorbAdversary C A Z κ z`.

All declarations here are original state-representation definitions and lemmas for the local typed
pull and programmable-RO model (not results taken from the literature).

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.IdealBlinded`,
  `Cslib.Crypto.Protocols.UC.POPRF.IdealFnState`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepTableFn`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepH3Fn`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepHChalFn`,
  `Cslib.Crypto.Protocols.UC.POPRF.stepROOtherFn`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnSync`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnSampleH2`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnROStep`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnNetStep`,
  `Cslib.Crypto.Protocols.UC.POPRF.idealFnHandler`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.eval_exec_poprfIdeal_eq_idealFn`: universal function-table
  presentation of the ideal execution `(fpoprf, compSim poprfSim A)` for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, Feb 11, 2020
  revision): Sections 4.3.1–4.3.2 (dummy adversary and black-box simulation), cited as background
  for the ideal-model execution presented here in the local typed pull model.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Ideal function-table state and handler -/

/-- Simulated blinded client request `(info, r_sim, r_sim • g)` in `IdealFnState F d`. -/
structure IdealBlinded (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Public metadata `info` of the pending client request. -/
  info : List Bool
  /-- Simulated blinding scalar `r_sim : (ZMod (F.order d))ˣ`. -/
  blind : (ZMod (F.order d))ˣ
  /-- Simulated wire message `r_sim • g`. -/
  blindedMsg : List Bool

/-- Function-table state of `(fpoprf, poprfSim)` for fixed group `d` and key `k`. -/
structure IdealFnState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Committed server public key (`some pk` once registered via `registerKey`). -/
  committedKey : Option (List Bool) := none
  /-- Server-authorized metadata multiset log in `fpoprf`. -/
  allowedLog : List (List Bool) := []
  /-- Consumed-ticket metadata log in `fpoprf`. -/
  usedLog : List (List Bool) := []
  /-- Honest-server `deliverToServer` ticket log tracked in `poprfSim`. -/
  serverUsedLog : List (List Bool) := []
  /-- Pending honest-client request in `fpoprf`. -/
  pending : Option POPRFPending := none
  /-- Ready honest-client digest in `fpoprf`. -/
  ready : Option ℕ := none
  /-- Lazy `fpoprf` random-function table. -/
  table : POPRFTableKey → Option ℕ := fun _ => none
  /-- Trapdoor `H₁(d, x)` unit table. -/
  h1 : List Bool → Option (ZMod (F.order d))ˣ := fun _ => none
  /-- Lazy `H₃(d, info)` scalar table. -/
  h3 : List Bool → Option (ZMod (F.order d)) := fun _ => none
  /-- Lazy `H_chal(d, y, b, a, t₁, t₂)` challenge scalar table. -/
  hChal : (List Bool × List Bool × List Bool × List Bool × List Bool) →
    Option (ZMod (F.order d)) := fun _ => none
  /-- Lazy table for non-session `H₁`, `H₃`, and `H_chal` queries (`d' ≠ d`). -/
  roOther : POPRFROQuery F → Option POPRFROValue := fun _ => none
  /-- Local `H₂(x, info, u)` digest cache. -/
  h2 : List Bool × List Bool × List Bool → Option ℕ := fun _ => none
  /-- Simulated pending blinded message `(info, r_sim, r_sim • g)`. -/
  simBlinded : Option (IdealBlinded F d) := none
  /-- Simulated honest-server outgoing response `(info, b, π)`. -/
  simResp : Option POPRFServerResp := none

open Classical in
/-- Evaluate one `fpoprf` table entry lazily. -/
@[expose] noncomputable def stepTableFn (outBits : ℕ → ℕ) (κ : ℕ)
    (key : POPRFTableKey) (tab : POPRFTableKey → Option ℕ) :
    PMF (ℕ × (POPRFTableKey → Option ℕ)) :=
  RandomOracle.answer (fun _ => (dyadicSample outBits κ).eval) key tab

open Classical in
/-- Evaluate one `H₃(d, info)` scalar lazily. -/
@[expose] noncomputable def stepH3Fn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (info : List Bool) (h3 : List Bool → Option (ZMod (F.order d))) :
    PMF (ZMod (F.order d) × (List Bool → Option (ZMod (F.order d)))) :=
  RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))) info h3

open Classical in
/-- Evaluate one `H_chal(d, y, b, a, t₁, t₂)` challenge scalar lazily. -/
@[expose] noncomputable def stepHChalFn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (key : List Bool × List Bool × List Bool × List Bool × List Bool)
    (hChal : (List Bool × List Bool × List Bool × List Bool × List Bool) →
      Option (ZMod (F.order d))) :
    PMF (ZMod (F.order d) ×
      ((List Bool × List Bool × List Bool × List Bool × List Bool) → Option (ZMod (F.order d)))) :=
  RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))) key hChal

open Classical in
/-- Evaluate one non-session random-oracle query (`d' ≠ d`) lazily. -/
@[expose] noncomputable def stepROOtherFn (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : POPRFROQuery F) (roO : POPRFROQuery F → Option POPRFROValue) :
    PMF (POPRFROValue × (POPRFROQuery F → Option POPRFROValue)) :=
  RandomOracle.answer (fun q => (poprfROSample F outBits κ q).eval) roQ roO

/-- Synchronize `simBlinded` with `s.pending` for an honest client (`1 ∉ C`). -/
@[expose] noncomputable def idealFnSync (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (s : IdealFnState F d) : PMF (IdealFnState F d) :=
  if (1 : Fin 2) ∈ C then PMF.pure s
  else match s.pending with
    | some pend => match s.simBlinded with
      | some _ => PMF.pure s
      | none => (sampleUnitElem F d).eval.map fun (r, w) =>
          { s with simBlinded := some { info := pend.info, blind := r, blindedMsg := w } }
    | none => PMF.pure { s with simBlinded := none }

open Classical in
/-- Sample a fresh `outBits κ`-bit digest and store it in `s.h2` at `(x, info, u)`. -/
@[expose] noncomputable def idealFnSampleH2 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (x info u : List Bool) (s : IdealFnState F d) :
    PMF (POPRFROValue × IdealFnState F d) :=
  (dyadicSample outBits κ).eval.map fun y =>
    (.digest y, { s with h2 := Function.update s.h2 (x, info, u) (some y) })

open Classical in
/-- Function-table step of `simHandleRO` against `fpoprf`. -/
@[expose] noncomputable def idealFnROStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : POPRFROQuery F) (s : IdealFnState F d) : PMF (POPRFROValue × IdealFnState F d) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d ((t : ZMod (F.order d)) • F.generator d)), { s with h1 := h1' })
    else
      (stepROOtherFn F outBits κ (.hashGroup d' x) s.roOther).map fun (v, ro') =>
        (v, { s with roOther := ro' })
  | .hashInfo d' info =>
    if F.encDesc d' == F.encDesc d then
      (stepH3Fn F d info s.h3).map fun (m, h3') => (.scalar m.val, { s with h3 := h3' })
    else
      (stepROOtherFn F outBits κ (.hashInfo d' info) s.roOther).map fun (v, ro') =>
        (v, { s with roOther := ro' })
  | .hashChal d' y b a t1 t2 =>
    if F.encDesc d' == F.encDesc d then
      (stepHChalFn F d (y, b, a, t1, t2) s.hChal).map fun (ch, hc') =>
        (.scalar ch.val, { s with hChal := hc' })
    else
      (stepROOtherFn F outBits κ (.hashChal d' y b a t1 t2) s.roOther).map fun (v, ro') =>
        (v, { s with roOther := ro' })
  | .hashOut x info u => match s.h2 (x, info, u) with
    | some y => PMF.pure (.digest y, s)
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (d, u) && (u != F.encode d 0) then
          (stepH1Fn F d x s.h1).bind fun (t, h1') =>
            (stepH3Fn F d info s.h3).bind fun (m, h3') =>
              let s₁ := { s with h1 := h1', h3 := h3' }
              match poprfCandidatePK F d (.ofUnit t) m.val u with
              | some pk =>
                (stepTableFn outBits κ { keyTag := some pk, info := info, input := x }
                    s₁.table).map fun (y, tab') =>
                  (.digest y, { s₁ with
                    table := tab', h2 := Function.update s₁.h2 (x, info, u) (some y) })
              | none => idealFnSampleH2 F outBits κ d x info u s₁
        else idealFnSampleH2 F outBits κ d x info u s
      else if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C then
        (stepH1Fn F d x s.h1).bind fun (t, h1') =>
          (stepH3Fn F d info s.h3).bind fun (m, h3') =>
            let s₁ := { s with h1 := h1', h3 := h3' }
            let tv : ZMod (F.order d) := k + m
            if tv != 0 then
              if u == F.smul (d, (tv⁻¹ : ZMod (F.order d)).val,
                  F.encode d ((t : ZMod (F.order d)) • F.generator d)) then
                if s₁.usedLog.count info < s₁.allowedLog.count info then
                  (stepTableFn outBits κ { keyTag := none, info := info, input := x }
                      s₁.table).map fun (y, tab') =>
                    (.digest y, { s₁ with
                      usedLog := info :: s₁.usedLog, table := tab',
                      h2 := Function.update s₁.h2 (x, info, u) (some y) })
                else idealFnSampleH2 F outBits κ d x info u s₁
              else idealFnSampleH2 F outBits κ d x info u s₁
            else idealFnSampleH2 F outBits κ d x info u s₁
      else idealFnSampleH2 F outBits κ d x info u s

/-- Function-table step of `simHandleNet` against `fpoprf`. -/
@[expose] noncomputable def idealFnNetStep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (netQ : POPRFNetQ) (s : IdealFnState F d) : PMF (POPRFNetR F.Desc × IdealFnState F d) :=
  match netQ with
  | .readParams => PMF.pure (.params d, s)
  | .readPK => PMF.pure (.pubKey s.committedKey, s)
  | .publishPK =>
    if decide ((0 : Fin 2) ∉ C) && s.committedKey.isNone then
      let pk := F.encode d (k • F.generator d)
      PMF.pure (.ack, { s with committedKey := some pk })
    else PMF.pure (.ack, s)
  | .registerPK pk =>
    if decide ((0 : Fin 2) ∈ C) && s.committedKey.isNone && F.isElem (d, pk) &&
        (pk != F.encode d 0) then
      PMF.pure (.ack, { s with committedKey := some pk })
    else PMF.pure (.ack, s)
  | .readBlinded =>
    PMF.pure (.blinded (s.simBlinded.map fun sb =>
      { info := sb.info, blindedMsg := sb.blindedMsg }), s)
  | .readResponse => PMF.pure (.resp s.simResp, s)
  | .deliverToServer info a =>
    if allowDeliverToServer F C d s.committedKey s.serverUsedLog s.allowedLog s.simResp
        (s.simBlinded.map fun sb => { info := sb.info, blindedMsg := sb.blindedMsg })
        info a then
      (stepH3Fn F d info s.h3).bind fun (m, h3') =>
        let s₁ := { s with h3 := h3' }
        let t : ZMod (F.order d) := k + m
        if t == 0 then PMF.pure (.ack, s₁)
        else
          let b := F.smul (d, (t⁻¹ : ZMod (F.order d)).val, a)
          let tweakedPK := F.encode d (t • F.generator d)
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun w =>
            let t1 := F.encode d (w • F.generator d)
            let t2 := F.smul (d, w.val, b)
            (stepHChalFn F d (tweakedPK, b, a, t1, t2) s₁.hChal).map fun (cChal, hc') =>
              let s₂ := { s₁ with hChal := hc' }
              let sResp : ZMod (F.order d) := w - cChal * t
              let π : DLEQProof := { challenge := cChal.val, response := sResp.val }
              (.ack, { s₂ with
                simResp := some { info := info, evalElem := b, proof := π }
                serverUsedLog := info :: s₂.serverUsedLog })
    else PMF.pure (.ack, s)
  | .deliverToClient b π => match s.simBlinded with
    | none => PMF.pure (.ack, s)
    | some sb =>
      if allowDeliverToClient F C d s.committedKey s.simResp sb.info b π then
        match s.committedKey with
        | none => PMF.pure (.ack, s)
        | some pk =>
          (stepH3Fn F d sb.info s.h3).bind fun (m, h3') =>
            let s₁ := { s with h3 := h3' }
            let tweakedPK := tweakPKWord F d pk m.val
            if tweakedPK == F.encode d 0 then PMF.pure (.ack, s₁)
            else
              let t1 := dleqRecomputeT1 F d tweakedPK π
              let t2 := dleqRecomputeT2 F d b sb.blindedMsg π
              (stepHChalFn F d (tweakedPK, b, sb.blindedMsg, t1, t2) s₁.hChal).bind
                fun (cChal, hc') =>
                  let s₂ := { s₁ with hChal := hc' }
                  if cChal.val == π.challenge then
                    let resp' := if (0 : Fin 2) ∈ C then s₂.simResp else none
                    let s₃ := { s₂ with simResp := resp', simBlinded := none }
                    match s₃.pending with
                    | none => PMF.pure (.ack, s₃)
                    | some pend =>
                      if (0 : Fin 2) ∈ C then
                        (stepTableFn outBits κ
                            { keyTag := some pk, info := pend.info, input := pend.input }
                            s₃.table).map fun (y, tab') =>
                          (.ack, { s₃ with pending := none, ready := some y, table := tab' })
                      else if s₃.usedLog.count pend.info < s₃.allowedLog.count pend.info then
                        (stepTableFn outBits κ
                            { keyTag := none, info := pend.info, input := pend.input }
                            s₃.table).map fun (y, tab') =>
                          (.ack, { s₃ with
                            pending := none, usedLog := pend.info :: s₃.usedLog,
                            ready := some y, table := tab' })
                      else PMF.pure (.ack, s₃)
                  else PMF.pure (.ack, s₂)
      else PMF.pure (.ack, s)

/-- Function-table execution handler of `(fpoprf, poprfSim)` for every `C`, fixed `d`, and `k`. -/
@[expose] noncomputable def idealFnHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (IdealFnState F d) PMF (POPRFExecSpec F q)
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
  fun q s =>
    Machine.closeEval
      (((execMachine (fpoprf gen outBits).toProtocol (poprfSim F outBits) κ C).handle q).run s)

private noncomputable def fpoprfNetHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : POPRFIdealNetQ) → StateT (POPRFState F.Desc) PMF (POPRFIdealNetR F) :=
  fun q f =>
    Machine.closeEval
      (((corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).handle (.inr q)).run f)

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
  have h := congrArg Machine.closeEval
    (execMachine_handle_inl_of_notMem (fpoprf gen outBits).toProtocol (poprfSim F outBits) κ C
      hi x (sim, f))
  refine h.trans ?_
  uc_norm [fpoprf, IdealFunctionality.toProtocol, StateT.run]

private theorem poprfIdealHandler_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) (sim : POPRFSimState F)
    (f : POPRFState F.Desc) :
    poprfIdealHandler F gen outBits κ C (.inr q) (sim, f) =
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (poprfSimHandle F outBits C q sim) f).map (Equiv.prodAssoc _ _ _) := by
  have h := congrArg Machine.closeEval
    (execMachine_handle_inr (fpoprf gen outBits).toProtocol (poprfSim F outBits) κ C q (sim, f))
  refine h.trans ?_
  uc_norm
  exact congrArg (PMF.map (Equiv.prodAssoc _ _ _))
    (closeEval_runFrom_liftNet (corruptRouter C ((fpoprf gen outBits).toProtocol κ C))
      (poprfSimHandle F outBits C q sim) f)

private theorem runWith_simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (fallback : α)
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (α × POPRFSimCore F))
    (sim : POPRFSimState F) (f : POPRFState F.Desc) :
    ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simWithCore F C fallback k sim) f =
      ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (do
          let c₀ ← simInitCore F f.toStatus sim
          let c₁ ← simSyncBlinded F C f.toStatus c₀
          let (r, c₂) ← k f.toStatus c₁
          return (r, { sim with core := some c₂ })) f := by
  have hqs : ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simQueryStatus F) f = PMF.pure (some f.toStatus, f) := by
    uc_norm [simQueryStatus, fpoprfNetHandler_inr, fpoprfOnBackdoor, runWith_norm]
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [simWithCore_of_mem_client F h1, ProbOracleComp.runWith_bind, hqs, PMF.pure_bind]
    simp [simSyncBlinded, h1]
  · rw [simWithCore_of_not_mem_client F h1, ProbOracleComp.runWith_bind, hqs, PMF.pure_bind]
    refine congrArg (fun p => ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) p f) ?_
    refine congrArg (simInitCore F f.toStatus sim >>= ·) (funext fun c₀ => ?_)
    cases hp : f.toStatus.pendingInfo <;> cases hsb : c₀.simBlinded <;>
      simp only [simSyncBlinded, h1, hp, hsb, ↓reduceIte, bind_assoc, pure_bind]

private def CoreInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (c : POPRFSimCore F) :
    Prop :=
  c.desc = d ∧
  (∀ x sc, c.h1Trapdoor.lookup x = some sc → ∃ t : (ZMod (F.order d))ˣ, sc = .ofUnit t) ∧
  (∀ info m, c.h3Cache.lookup info = some m → m < F.order d) ∧
  (∀ key ch, c.hChalCache.lookup key = some ch → ch < F.order d)

private def FStateInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (f : POPRFState F.Desc) : Prop :=
  f.secParam = κ ∧ f.param = d ∧
  f.serverCorrupt = decide ((0 : Fin 2) ∈ C) ∧ f.clientCorrupt = decide ((1 : Fin 2) ∈ C)

private def IdealInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (st : POPRFSimState F × POPRFState F.Desc) : Prop :=
  st.1.secParam = κ ∧ FStateInv F κ C d st.2 ∧ ∀ c, st.1.core = some c → CoreInv F d c

private noncomputable def toIdealFnCore (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) : IdealFnState F d where
  committedKey := f.committedKey
  allowedLog := f.allowedLog
  usedLog := f.usedLog
  serverUsedLog := c.simUsedLog
  pending := f.pending
  ready := f.ready
  table := RandomOracle.ofList f.table
  h1 x := (RandomOracle.ofList c.h1Trapdoor x).map (decodeUnit F d)
  h3 info := (RandomOracle.ofList c.h3Cache info).map Nat.cast
  hChal key := (RandomOracle.ofList c.hChalCache key).map Nat.cast
  roOther := RandomOracle.ofList c.roOther
  h2 := RandomOracle.ofList c.h2Cache
  simBlinded := c.simBlinded.map fun (info, sc, msg) =>
    { info := info, blind := decodeUnit F d sc, blindedMsg := msg }
  simResp := c.simResp

private noncomputable def toIdealFnNone (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (f : POPRFState F.Desc) : IdealFnState F d where
  committedKey := f.committedKey
  allowedLog := f.allowedLog
  usedLog := f.usedLog
  pending := f.pending
  ready := f.ready
  table := RandomOracle.ofList f.table

private noncomputable def idealKernel (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : POPRFSimState F × POPRFState F.Desc) :
    PMF (ZMod (F.order d) × IdealFnState F d) :=
  match st.1.core with
  | none => (PMF.uniformOfFintype (ZMod (F.order d))).map fun k => (k, toIdealFnNone F d st.2)
  | some c => PMF.pure ((c.key : ZMod (F.order d)), toIdealFnCore F d c st.2)

private noncomputable def idealFnKeyHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (ZMod (F.order d) × IdealFnState F d) PMF (POPRFExecSpec F q) :=
  fun q (k, s) => (idealFnHandler F outBits κ C d k q s).map fun r => (r.1, (k, r.2))

open Classical in
private theorem evalTable_map_ofList {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (key : POPRFTableKey) (f : POPRFState Param) (hsec : f.secParam = κ) :
    (evalTable outBits key f).eval.map (fun r => (r.1, RandomOracle.ofList r.2.table)) =
      stepTableFn outBits κ key (RandomOracle.ofList f.table) := by
  uc_norm [evalTable, evalRandomOracleOn, eval_evalRandomOracle, hsec, stepTableFn,
    ← RandomOracle.memoize_map_ofList _ key f.table]

private theorem evalTable_bind_step {Param α : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (key : POPRFTableKey) (f : POPRFState Param) (hf : f.secParam = κ)
    (g : ℕ × POPRFState Param → α) (h : ℕ × (POPRFTableKey → Option ℕ) → α)
    (hgh : ∀ y tab, g (y, { f with table := tab }) = h (y, RandomOracle.ofList tab)) :
    ((evalTable outBits key f).eval.bind fun r => PMF.pure (g r)) =
      (stepTableFn outBits κ key (RandomOracle.ofList f.table)).map h := by
  trans (evalTable outBits key f).eval.map g
  · exact PMF.bind_pure_comp g _
  · rw [← evalTable_map_ofList outBits κ key f hf, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨y, f'⟩ ha => ?_
    rcases _root_.Cslib.Crypto.Protocols.UC.POPRF.evalTable_mem_support
      outBits _ _ ha with ⟨tab', rfl⟩
    exact hgh y tab'

private theorem fpoprfOnInput_fstate_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (i : Fin 2) (x : POPRFInput) (f : POPRFState F.Desc) (hf : FStateInv F κ C d f)
    {out : Option (POPRFOutput F.Desc)} {f' : POPRFState F.Desc}
    (h : (out, f') ∈ (fpoprfOnInput outBits i x f).eval.support) : FStateInv F κ C d f' :=
  _root_.Cslib.Crypto.Protocols.UC.POPRF.fpoprfOnInput_inv outBits (FStateInv F κ C d)
    (fun _ _ hs => hs) (fun _ _ hs _ => hs) (fun _ _ _ hs => hs)
    (fun _ _ _ _ hs _ hm => by
      rcases _root_.Cslib.Crypto.Protocols.UC.POPRF.evalTable_mem_support outBits _ _ hm with
        ⟨_, rfl⟩
      exact hs)
    i x f hf h

private theorem fpoprfOnBackdoor_fstate_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : POPRFBackQ) (f : POPRFState F.Desc) (hf : FStateInv F κ C d f)
    {out : POPRFBackR F.Desc} {f' : POPRFState F.Desc}
    (h : (out, f') ∈ (fpoprfOnBackdoor outBits q f).eval.support) : FStateInv F κ C d f' :=
  _root_.Cslib.Crypto.Protocols.UC.POPRF.fpoprfOnBackdoor_inv outBits (FStateInv F κ C d)
    (fun _ _ hs _ => hs) (fun _ _ hs _ => hs) (fun _ _ _ hs => hs)
    (fun _ _ _ _ hs _ hm => by
      rcases _root_.Cslib.Crypto.Protocols.UC.POPRF.evalTable_mem_support outBits _ _ hm with
        ⟨_, rfl⟩
      exact hs)
    q f hf h

private theorem queryNet_backdoor_keep {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : POPRFBackQ) (k : POPRFIdealNetR F → SimProg F α) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) {a : α} {f' : POPRFState F.Desc}
    (hm : (a, f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (queryNet (NetQ := POPRFIdealNetQ) (NetR := POPRFIdealNetR F) (.inr q) >>= k) f).support) :
    ∃ (back : POPRFBackR F.Desc) (f₁ : POPRFState F.Desc),
      FStateInv F κ C d f₁ ∧
      (a, f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (k (.inr back)) f₁).support := by
  supp_cases hm [runWith_norm, fpoprfNetHandler_inr]
    with ⟨⟨_, f₁⟩, ⟨⟨back, f₁'⟩, hback, rfl, rfl⟩, hk⟩
  exact ⟨back, f₁', fpoprfOnBackdoor_fstate_inv F outBits κ C d q f hf hback, hk⟩

private theorem runWith_simSyncBlinded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hcd : c.desc = d) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simSyncBlinded F C f.toStatus c) f).map (fun r => toIdealFnCore F d r.1 r.2) =
      idealFnSync F C d (toIdealFnCore F d c f) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · uc_norm [simSyncBlinded, idealFnSync, h1, ↓reduceIte, runWith_norm]
  · cases hp : f.pending with
    | some pend =>
      cases hb : c.simBlinded with
      | some _ =>
        uc_norm [simSyncBlinded, idealFnSync, h1, POPRFState.toStatus, toIdealFnCore, hp, hb,
          ↓reduceIte, runWith_norm, Option.map_some]
      | none =>
        subst hcd
        uc_norm [simSyncBlinded, idealFnSync, h1, POPRFState.toStatus, toIdealFnCore, hp, hb,
          ↓reduceIte, runWith_norm, sampleUnitElem, ProbComp.eval_uniform, Option.map_none,
          Option.map_some, decodeUnit_ofUnit]
    | none =>
      uc_norm [simSyncBlinded, idealFnSync, h1, POPRFState.toStatus, toIdealFnCore, hp, ↓reduceIte,
        runWith_norm, Option.map_none]

private theorem simSyncBlinded_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : (c', f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simSyncBlinded F C f.toStatus c) f).support) :
    CoreInv F d c' ∧ f' = f ∧ c'.key = c.key := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · supp_cases hm [simSyncBlinded, h1, runWith_norm]
    exact ⟨hc, rfl, rfl⟩
  · cases hp : f.pending with
    | none =>
      supp_cases hm [simSyncBlinded, POPRFState.toStatus, h1, hp, Option.map_none, runWith_norm]
      exact ⟨hc, rfl, rfl⟩
    | some _ =>
      cases hb : c.simBlinded with
      | some _ =>
        supp_cases hm [simSyncBlinded, POPRFState.toStatus, h1, hp, hb, Option.map_some,
          runWith_norm]
        exact ⟨hc, rfl, rfl⟩
      | none =>
        supp_cases hm [simSyncBlinded, POPRFState.toStatus, h1, hp, hb, Option.map_some,
          runWith_norm] with ⟨⟨_, _⟩, -, rfl, rfl⟩
        exact ⟨hc, rfl, rfl⟩

private theorem lookup_cons_lt {α : Type} [BEq α] [LawfulBEq α] {n : ℕ} {k : α} {v : ℕ}
    {l : List (α × ℕ)} (hv : v < n) (hl : ∀ k' v', l.lookup k' = some v' → v' < n) :
    ∀ k' v', ((k, v) :: l).lookup k' = some v' → v' < n := by
  intro k' v' h
  by_cases hk : k' = k
  · subst hk
    simp only [List.lookup_cons, beq_self_eq_true] at h
    cases h
    exact hv
  · simp only [List.lookup_cons, beq_false_of_ne hk] at h
    exact hl k' v' h

private theorem simEnsureH1_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    {sc : UnitScalar} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((sc, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simEnsureH1 F x c) f).support) :
    CoreInv F d c' ∧ f' = f ∧
      toIdealFnCore F d c' f = { toIdealFnCore F d c f with h1 := (toIdealFnCore F d c' f).h1 } ∧
      c'.key = c.key ∧ ∃ t : (ZMod (F.order d))ˣ, sc = .ofUnit t := by
  have hcd := hc.1
  subst hcd
  cases hlk : c.h1Trapdoor.lookup x with
  | some u =>
    supp_cases hm [simEnsureH1, hlk, runWith_norm]
    exact ⟨hc, rfl, rfl, rfl, hc.2.1 x _ hlk⟩
  | none =>
    supp_cases hm [simEnsureH1, hlk, runWith_norm] with ⟨⟨t, _⟩, -, ⟨rfl, rfl⟩, rfl⟩
    refine ⟨⟨hc.1, ?_, hc.2.2.1, hc.2.2.2⟩, rfl, rfl, rfl, t, rfl⟩
    intro x' sc' hl'
    by_cases hx : x' = x
    · subst hx
      simp only [List.lookup_cons, beq_self_eq_true] at hl'
      cases hl'
      exact ⟨t, rfl⟩
    · simp only [List.lookup_cons, beq_false_of_ne hx] at hl'
      exact hc.2.1 x' sc' hl'

private theorem simEnsureScalar_keep {α : Type} [BEq α]
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (key : α) (cache : List (α × ℕ))
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (updCore : ℕ → POPRFSimCore F)
    (hcache : ∀ k v, cache.lookup k = some v → v < F.order d)
    {v : ℕ} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (match cache.lookup key with
        | some val => pure (val, c)
        | none => do
            let m ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d)))
            return (m.val, updCore m.val)) f).support) :
    f' = f ∧ v < F.order d ∧ (c' = c ∨ c' = updCore v) := by
  cases hlk : cache.lookup key with
  | some val =>
    supp_cases hm [hlk, runWith_norm]
    exact ⟨rfl, hcache key v hlk, Or.inl rfl⟩
  | none =>
    supp_cases hm [hlk, runWith_norm] with ⟨m₀, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, ZMod.val_lt m₀, Or.inr rfl⟩

private theorem simEnsureH3_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (info : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    {m : ℕ} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((m, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simEnsureH3 F info c) f).support) :
    CoreInv F d c' ∧ f' = f ∧
      toIdealFnCore F d c' f = { toIdealFnCore F d c f with h3 := (toIdealFnCore F d c' f).h3 } ∧
      c'.key = c.key ∧ m < F.order d := by
  have hcd := hc.1
  subst hcd
  obtain ⟨rfl, hlt, rfl | rfl⟩ := simEnsureScalar_keep F gen outBits κ C c.desc info c.h3Cache
    c f (fun m => { c with h3Cache := (info, m) :: c.h3Cache }) hc.2.2.1 hm
  · exact ⟨hc, rfl, rfl, rfl, hlt⟩
  · exact ⟨⟨hc.1, hc.2.1, lookup_cons_lt hlt hc.2.2.1, hc.2.2.2⟩, rfl, rfl, rfl, hlt⟩

private theorem simEnsureHChal_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (key : List Bool × List Bool × List Bool × List Bool × List Bool)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    {ch : ℕ} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((ch, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simEnsureHChal F key c) f).support) :
    CoreInv F d c' ∧ f' = f ∧
      toIdealFnCore F d c' f =
        { toIdealFnCore F d c f with hChal := (toIdealFnCore F d c' f).hChal } ∧
      c'.key = c.key ∧ ch < F.order d := by
  have hcd := hc.1
  subst hcd
  obtain ⟨rfl, hlt, rfl | rfl⟩ := simEnsureScalar_keep F gen outBits κ C c.desc key c.hChalCache
    c f (fun ch => { c with hChalCache := (key, ch) :: c.hChalCache }) hc.2.2.2 hm
  · exact ⟨hc, rfl, rfl, rfl, hlt⟩
  · exact ⟨⟨hc.1, hc.2.1, hc.2.2.1, lookup_cons_lt hlt hc.2.2.2⟩, rfl, rfl, rfl, hlt⟩

private theorem runWith_simEnsureH1 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simEnsureH1 F x c) f).map
      (fun r => (decodeUnit F d r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      (stepH1Fn F d x (fun z => (RandomOracle.ofList c.h1Trapdoor z).map (decodeUnit F d))).map
        fun (t, h1') => (t, { toIdealFnCore F d c f with h1 := h1' }) := by
  have hcd := hc.1
  subst hcd
  cases hlk : c.h1Trapdoor.lookup x with
  | some sc =>
    rcases hc.2.1 x sc hlk with ⟨t, rfl⟩
    have hlk' : (RandomOracle.ofList c.h1Trapdoor x).map (decodeUnit F c.desc) = some t := by
      simp only [RandomOracle.ofList, hlk, Option.map_some, decodeUnit_ofUnit]
    simp only [simEnsureH1, hlk, ProbOracleComp.runWith_pure, PMF.pure_map, stepH1Fn,
      RandomOracle.answer, hlk', decodeUnit_ofUnit]
    rfl
  | none =>
    have hlk' : (RandomOracle.ofList c.h1Trapdoor x).map (decodeUnit F c.desc) = none := by
      simp only [RandomOracle.ofList, hlk, Option.map_none]
    simp only [simEnsureH1, hlk, stepH1Fn, RandomOracle.answer, hlk',
      ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, sampleUnitElem,
      ProbComp.eval_uniform, pmf_norm]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (ZMod (F.order c.desc))ˣ))
      (funext fun (t : (ZMod (F.order c.desc))ˣ) => ?_)
    simp only [decodeUnit_ofUnit, toIdealFnCore]
    congr 2
    funext z
    rw [Function.update_apply]
    by_cases hz : z = x <;>
      simp [RandomOracle.ofList, List.lookup_cons, beq_false_of_ne, hz, decodeUnit_ofUnit]

private theorem ofList_cons_map_cast {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] {n : ℕ}
    [NeZero n] (cache : List (α × ℕ)) (key : α) (m : ZMod n) :
    (fun z => (RandomOracle.ofList ((key, m.val) :: cache) z).map (Nat.cast : ℕ → ZMod n)) =
      Function.update (fun z => (RandomOracle.ofList cache z).map (Nat.cast : ℕ → ZMod n))
        key (some m) := by
  funext z
  rw [Function.update_apply]
  by_cases hz : z = key <;>
    simp [RandomOracle.ofList, List.lookup_cons, beq_false_of_ne, hz]

private theorem runWith_simEnsureScalar {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (key : α)
    (cache : List (α × ℕ)) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (updCore : ℕ → POPRFSimCore F)
    (proj : IdealFnState F d → α → Option (ZMod (F.order d)))
    (hproj0 : proj (toIdealFnCore F d c f) = fun z => (RandomOracle.ofList cache z).map Nat.cast)
    (hproj : ∀ m : ZMod (F.order d),
      proj (toIdealFnCore F d (updCore m.val) f) =
        fun z => (RandomOracle.ofList ((key, m.val) :: cache) z).map Nat.cast) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (match cache.lookup key with
          | some val => pure (val, c)
          | none => do
              let m ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d)))
              return (m.val, updCore m.val)) f).map
      (fun r => ((r.1.1 : ZMod (F.order d)), proj (toIdealFnCore F d r.1.2 r.2))) =
      RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))) key
        (proj (toIdealFnCore F d c f)) := by
  cases hlk : cache.lookup key with
  | some m =>
    have hlk' : proj (toIdealFnCore F d c f) key = some (m : ZMod (F.order d)) := by
      simp only [hproj0, RandomOracle.ofList, hlk, Option.map_some]
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, RandomOracle.answer, hlk']
  | none =>
    have hlk' : proj (toIdealFnCore F d c f) key = none := by
      simp only [hproj0, RandomOracle.ofList, hlk, Option.map_none]
    simp only [RandomOracle.answer, hlk', ProbOracleComp.runWith_sample_bind,
      ProbOracleComp.runWith_pure, ProbComp.eval_uniform, pmf_norm]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (ZMod (F.order d))))
      (funext fun (m : ZMod (F.order d)) => ?_)
    rw [ZMod.natCast_zmod_val m, hproj m, hproj0, ofList_cons_map_cast]

private theorem bind_simEnsure_map {α γ δ β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (f : POPRFState F.Desc) (ensure : SimProg F (α × POPRFSimCore F))
    (step : PMF (γ × δ)) (decode : α → γ) (proj : IdealFnState F d → δ)
    (k₁ : α × POPRFSimCore F → SimProg F (β × POPRFSimCore F))
    (k₂ : γ × δ → PMF (β × IdealFnState F d))
    (hstep : (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) ensure f).map
        (fun r => (decode r.1.1, proj (toIdealFnCore F d r.1.2 r.2))) = step)
    (hk : ∀ r ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) ensure f).support,
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k₁ r.1) r.2).map
          (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
        k₂ (decode r.1.1, proj (toIdealFnCore F d r.1.2 r.2))) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (ensure >>= k₁) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) = step.bind k₂ := by
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  have hcongr :
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) ensure f).bind
          (fun r => (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
            (k₁ r.1) r.2).map (fun ((v, c'), f') => (v, toIdealFnCore F d c' f'))) =
        (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) ensure f).bind
          (fun r => k₂ (decode r.1.1, proj (toIdealFnCore F d r.1.2 r.2))) :=
    Probability.PMF.bind_congr_on_support _ _ _ hk
  rw [hcongr, ← hstep, PMF.bind_map]
  rfl

private theorem bind_simEnsureH1_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (k₁ : UnitScalar × POPRFSimCore F → SimProg F (β × POPRFSimCore F))
    (k₂ : (ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ) →
      PMF (β × IdealFnState F d))
    (hk : ∀ (t : (ZMod (F.order d))ˣ) (c₁ : POPRFSimCore F), CoreInv F d c₁ →
      toIdealFnCore F d c₁ f = { toIdealFnCore F d c f with h1 := (toIdealFnCore F d c₁ f).h1 } →
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k₁ (.ofUnit t, c₁)) f).map
          (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
        k₂ (t, (toIdealFnCore F d c₁ f).h1)) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simEnsureH1 F x c >>= k₁) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
      (stepH1Fn F d x (toIdealFnCore F d c f).h1).bind k₂ :=
  bind_simEnsure_map F gen outBits κ C d f (simEnsureH1 F x c)
    (stepH1Fn F d x (toIdealFnCore F d c f).h1) (decodeUnit F d) IdealFnState.h1 k₁ k₂
    (by
      have hmap := congrArg
        (PMF.map fun p : (ZMod (F.order d))ˣ × IdealFnState F d => (p.1, p.2.h1))
        (runWith_simEnsureH1 F gen outBits κ C d x c f hc)
      simpa only [toIdealFnCore, PMF.map_comp, Function.comp_def, Prod.mk.eta, PMF.map_id']
        using hmap)
    (fun ⟨⟨_, c₁⟩, f₁⟩ hm => by
      rcases simEnsureH1_keep F gen outBits κ C d x c f hc hm with ⟨hc₁, rfl, hst₁, _, t, rfl⟩
      rw [decodeUnit_ofUnit, hk t c₁ hc₁ hst₁])

private theorem bind_simEnsureH3_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (info : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (k₁ : ℕ × POPRFSimCore F → SimProg F (β × POPRFSimCore F))
    (k₂ : ZMod (F.order d) × (List Bool → Option (ZMod (F.order d))) → PMF (β × IdealFnState F d))
    (hk : ∀ (m : ℕ) (c₁ : POPRFSimCore F), CoreInv F d c₁ →
      toIdealFnCore F d c₁ f = { toIdealFnCore F d c f with h3 := (toIdealFnCore F d c₁ f).h3 } →
      m < F.order d →
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k₁ (m, c₁)) f).map
          (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
        k₂ ((m : ZMod (F.order d)), (toIdealFnCore F d c₁ f).h3)) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simEnsureH3 F info c >>= k₁) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
      (stepH3Fn F d info (toIdealFnCore F d c f).h3).bind k₂ :=
  bind_simEnsure_map F gen outBits κ C d f (simEnsureH3 F info c)
    (stepH3Fn F d info (toIdealFnCore F d c f).h3) Nat.cast IdealFnState.h3 k₁ k₂
    (by
      have hcd := hc.1
      subst hcd
      exact runWith_simEnsureScalar F gen outBits κ C c.desc info c.h3Cache c f
        (fun m => { c with h3Cache := (info, m) :: c.h3Cache }) IdealFnState.h3 rfl fun _ => rfl)
    (fun ⟨⟨m, c₁⟩, f₁⟩ hm => by
      rcases simEnsureH3_keep F gen outBits κ C d info c f hc hm with ⟨hc₁, rfl, hst₁, _, hlt⟩
      exact hk m c₁ hc₁ hst₁ hlt)

private theorem bind_simEnsureHChal_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (key : List Bool × List Bool × List Bool × List Bool × List Bool)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (k₁ : ℕ × POPRFSimCore F → SimProg F (β × POPRFSimCore F))
    (k₂ : ZMod (F.order d) × ((List Bool × List Bool × List Bool × List Bool × List Bool) →
      Option (ZMod (F.order d))) → PMF (β × IdealFnState F d))
    (hk : ∀ (ch : ℕ) (c₁ : POPRFSimCore F), CoreInv F d c₁ →
      toIdealFnCore F d c₁ f =
        { toIdealFnCore F d c f with hChal := (toIdealFnCore F d c₁ f).hChal } →
      ch < F.order d →
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k₁ (ch, c₁)) f).map
          (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
        k₂ ((ch : ZMod (F.order d)), (toIdealFnCore F d c₁ f).hChal)) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simEnsureHChal F key c >>= k₁) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
      (stepHChalFn F d key (toIdealFnCore F d c f).hChal).bind k₂ :=
  bind_simEnsure_map F gen outBits κ C d f (simEnsureHChal F key c)
    (stepHChalFn F d key (toIdealFnCore F d c f).hChal) Nat.cast IdealFnState.hChal k₁ k₂
    (by
      have hcd := hc.1
      subst hcd
      exact runWith_simEnsureScalar F gen outBits κ C c.desc key c.hChalCache c f
        (fun ch => { c with hChalCache := (key, ch) :: c.hChalCache }) IdealFnState.hChal rfl
        fun _ => rfl)
    (fun ⟨⟨ch, c₁⟩, f₁⟩ hm => by
      rcases simEnsureHChal_keep F gen outBits κ C d key c f hc hm with ⟨hc₁, rfl, hst₁, _, hlt⟩
      exact hk ch c₁ hc₁ hst₁ hlt)

private theorem bind_simEnsureH1_H3_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x info : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (k₁ : UnitScalar × POPRFSimCore F → ℕ × POPRFSimCore F → SimProg F (β × POPRFSimCore F))
    (k₂ : (ZMod (F.order d))ˣ × (List Bool → Option (ZMod (F.order d))ˣ) →
      ZMod (F.order d) × (List Bool → Option (ZMod (F.order d))) →
      PMF (β × IdealFnState F d))
    (hk : ∀ (t : (ZMod (F.order d))ˣ) (c₁ : POPRFSimCore F) (m : ℕ) (c₂ : POPRFSimCore F),
      CoreInv F d c₂ → m < F.order d →
      { toIdealFnCore F d c f with
        h1 := (toIdealFnCore F d c₁ f).h1
        h3 := (toIdealFnCore F d c₂ f).h3 } = toIdealFnCore F d c₂ f →
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
          (k₁ (.ofUnit t, c₁) (m, c₂)) f).map
          (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
        k₂ (t, (toIdealFnCore F d c₁ f).h1) ((m : ZMod (F.order d)), (toIdealFnCore F d c₂ f).h3)) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simEnsureH1 F x c >>= fun p₁ =>
          simEnsureH3 F info p₁.2 >>= fun p₂ => k₁ p₁ p₂) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      (stepH1Fn F d x (toIdealFnCore F d c f).h1).bind fun p₁ =>
        (stepH3Fn F d info (toIdealFnCore F d c f).h3).bind fun p₂ => k₂ p₁ p₂ := by
  refine bind_simEnsureH1_map F gen outBits κ C d x c f hc _ _ fun t c₁ hc₁ hh1 => ?_
  dsimp only
  have hh3eq : (toIdealFnCore F d c₁ f).h3 = (toIdealFnCore F d c f).h3 := by
    rw [hh1]
  rw [← hh3eq]
  refine bind_simEnsureH3_map F gen outBits κ C d info c₁ f hc₁ _ _ fun m c₂ hc₂ hh3 hmLt => ?_
  dsimp only
  have hh2eq :
      { toIdealFnCore F d c f with
        h1 := (toIdealFnCore F d c₁ f).h1
        h3 := (toIdealFnCore F d c₂ f).h3 } = toIdealFnCore F d c₂ f := by
    rw [hh3, hh1]
  exact hk t c₁ m c₂ hc₂ hmLt hh2eq

open Classical in
private theorem runWith_simHandleROOther (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (c : POPRFSimCore F) (f : POPRFState F.Desc) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleROOther F outBits κ roQ c) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
      (stepROOtherFn F outBits κ roQ (RandomOracle.ofList c.roOther)).map fun (v, ro') =>
        (v, { toIdealFnCore F d c f with roOther := ro' }) := by
  cases hlk : c.roOther.lookup roQ with
  | some v =>
    have hlk' : RandomOracle.ofList c.roOther roQ = some v := hlk
    simp only [simHandleROOther, hlk, ProbOracleComp.runWith_pure, PMF.pure_map, stepROOtherFn,
      RandomOracle.answer, hlk']
    rfl
  | none =>
    have hlk' : RandomOracle.ofList c.roOther roQ = none := hlk
    simp only [simHandleROOther, hlk, stepROOtherFn, RandomOracle.answer, hlk',
      ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_pure, pmf_norm]
    refine congrArg (PMF.map · (poprfROSample F outBits κ roQ).eval) (funext fun v => ?_)
    simp only [toIdealFnCore, RandomOracle.ofList_cons]

private theorem runWith_simSampleH2 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x info u : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simSampleH2 F outBits κ x info u c) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
      idealFnSampleH2 F outBits κ d x info u (toIdealFnCore F d c f) := by
  uc_norm [simSampleH2, idealFnSampleH2, runWith_norm]
  refine congrArg (PMF.map · (dyadicSample outBits κ).eval) ?_
  funext y
  ext <;> simp only [toIdealFnCore, RandomOracle.ofList_cons]

private theorem simSampleH2_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x info u : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F d c) (hf : FStateInv F κ C d f)
    {v : POPRFROValue} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simSampleH2 F outBits κ x info u c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  supp_cases hm [simSampleH2, runWith_norm]
  exact ⟨hc, hf, rfl⟩

private theorem simHandleRO_hashOut_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x info u : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (hf : FStateInv F κ C d f) {v : POPRFROValue} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  cases hlk : c.h2Cache.lookup (x, info, u) with
  | some y =>
    supp_cases hm [simHandleRO_hashOut_of_some _ _ _ _ hlk, runWith_norm]
    exact ⟨hc, hf, rfl⟩
  | none =>
    by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
    · by_cases hu : F.isElem (c.desc, u) = true ∧ u ≠ F.encode c.desc 0
      · supp_cases hm [simHandleRO_hashOut_corruptServer _ _ _ h01 hlk hu.1 hu.2, runWith_norm]
          with ⟨⟨⟨sc, c₁⟩, f₁⟩, h₁, ⟨⟨m, c₂⟩, f₂⟩, h₂, hm⟩
        obtain ⟨hc₁, rfl, _, hk₁, _⟩ := simEnsureH1_keep F gen outBits κ C d x c f hc h₁
        obtain ⟨hc₂, rfl, _, hk₂, _⟩ := simEnsureH3_keep F gen outBits κ C d info c₁ f₁ hc₁ h₂
        cases hcand : poprfCandidatePK F c.desc sc m u with
        | none =>
          rw [hcand] at hm
          obtain ⟨h1, h2, h3⟩ := simSampleH2_keep F gen outBits κ C d x info u c₂ f₂ hc₂ hf hm
          exact ⟨h1, h2, h3.trans (hk₂.trans hk₁)⟩
        | some pk =>
          rw [hcand] at hm
          obtain ⟨back, f₃, hf₃, hm⟩ := queryNet_backdoor_keep F gen outBits κ C d _ _ f₂ hf hm
          rcases back with _ | (_ | _)
          · obtain ⟨h1, h2, h3⟩ := simSampleH2_keep F gen outBits κ C d x info u c₂ f₃ hc₂ hf₃ hm
            exact ⟨h1, h2, h3.trans (hk₂.trans hk₁)⟩
          · obtain ⟨h1, h2, h3⟩ := simSampleH2_keep F gen outBits κ C d x info u c₂ f₃ hc₂ hf₃ hm
            exact ⟨h1, h2, h3.trans (hk₂.trans hk₁)⟩
          · supp_cases hm [runWith_norm]
            exact ⟨hc₂, hf₃, hk₂.trans hk₁⟩
      · have huf : (F.isElem (c.desc, u) && (u != F.encode c.desc 0)) = false := by
          by_cases hfe : F.isElem (c.desc, u) = true
          · have hEq : u = F.encode c.desc 0 := Classical.byContradiction fun hne => hu ⟨hfe, hne⟩
            simp [hEq]
          · simp [Bool.eq_false_iff.mpr hfe]
        rw [simHandleRO_hashOut_corruptServer_invalid _ _ _ h01 hlk huf] at hm
        exact simSampleH2_keep F gen outBits κ C d x info u c f hc hf hm
    · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
      · supp_cases hm [simHandleRO_hashOut_corruptClient _ _ _ h10 hlk, runWith_norm]
          with ⟨⟨⟨sc, c₁⟩, f₁⟩, h₁, ⟨⟨m, c₂⟩, f₂⟩, h₂, hm⟩
        obtain ⟨hc₁, rfl, _, hk₁, _⟩ := simEnsureH1_keep F gen outBits κ C d x c f hc h₁
        obtain ⟨hc₂, rfl, _, hk₂, _⟩ := simEnsureH3_keep F gen outBits κ C d info c₁ f₁ hc₁ h₂
        split_ifs at hm
        · supp_cases hm [runWith_norm, fpoprfNetHandler_inl_of_mem _ _ _ _ _ h10.2]
            with ⟨⟨_, f₃⟩, ⟨⟨out, f₃'⟩, hout, rfl, rfl⟩, hm⟩
          have hf₃ := fpoprfOnInput_fstate_inv F outBits κ C d 1 (.eval info x) f₂ hf hout
          rcases out with _ | (_ | _ | _)
          · obtain ⟨h1, h2, h3⟩ := simSampleH2_keep F gen outBits κ C d x info u c₂ f₃' hc₂ hf₃ hm
            exact ⟨h1, h2, h3.trans (hk₂.trans hk₁)⟩
          · obtain ⟨h1, h2, h3⟩ := simSampleH2_keep F gen outBits κ C d x info u c₂ f₃' hc₂ hf₃ hm
            exact ⟨h1, h2, h3.trans (hk₂.trans hk₁)⟩
          · obtain ⟨h1, h2, h3⟩ := simSampleH2_keep F gen outBits κ C d x info u c₂ f₃' hc₂ hf₃ hm
            exact ⟨h1, h2, h3.trans (hk₂.trans hk₁)⟩
          · supp_cases hm [runWith_norm]
            exact ⟨hc₂, hf₃, hk₂.trans hk₁⟩
        · obtain ⟨h1, h2, h3⟩ := simSampleH2_keep F gen outBits κ C d x info u c₂ f₂ hc₂ hf hm
          exact ⟨h1, h2, h3.trans (hk₂.trans hk₁)⟩
        · obtain ⟨h1, h2, h3⟩ := simSampleH2_keep F gen outBits κ C d x info u c₂ f₂ hc₂ hf hm
          exact ⟨h1, h2, h3.trans (hk₂.trans hk₁)⟩
      · rw [simHandleRO_hashOut_fresh _ _ _ h01 h10 hlk] at hm
        exact simSampleH2_keep F gen outBits κ C d x info u c f hc hf hm

private theorem simHandleRO_other_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (hf : FStateInv F κ C d f) {v : POPRFROValue} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleROOther F outBits κ roQ c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  cases hlk : c.roOther.lookup roQ <;>
    · supp_cases hm [simHandleROOther, hlk, runWith_norm]
      exact ⟨hc, hf, rfl⟩

private theorem simHandleRO_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (hf : FStateInv F κ C d f) {v : POPRFROValue} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C roQ c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  cases roQ with
  | hashGroup d' x =>
    rw [simHandleRO_hashGroup] at hm
    split_ifs at hm
    · supp_cases hm [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, h₁, ⟨rfl, rfl⟩, rfl⟩
      obtain ⟨hc₁, rfl, _, hk₁, _⟩ := simEnsureH1_keep F gen outBits κ C d x c f hc h₁
      exact ⟨hc₁, hf, hk₁⟩
    · exact simHandleRO_other_keep F gen outBits κ C d (.hashGroup d' x) c f hc hf hm
  | hashInfo d' info =>
    rw [simHandleRO_hashInfo] at hm
    split_ifs at hm
    · supp_cases hm [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, h₁, ⟨rfl, rfl⟩, rfl⟩
      obtain ⟨hc₁, rfl, _, hk₁, _⟩ := simEnsureH3_keep F gen outBits κ C d info c f hc h₁
      exact ⟨hc₁, hf, hk₁⟩
    · exact simHandleRO_other_keep F gen outBits κ C d (.hashInfo d' info) c f hc hf hm
  | hashChal d' y b a t1 t2 =>
    rw [simHandleRO_hashChal] at hm
    split_ifs at hm
    · supp_cases hm [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, h₁, ⟨rfl, rfl⟩, rfl⟩
      obtain ⟨hc₁, rfl, _, hk₁, _⟩ := simEnsureHChal_keep F gen outBits κ C d _ c f hc h₁
      exact ⟨hc₁, hf, hk₁⟩
    · exact simHandleRO_other_keep F gen outBits κ C d (.hashChal d' y b a t1 t2) c f hc hf hm
  | hashOut x info u => exact simHandleRO_hashOut_keep F gen outBits κ C d x info u c f hc hf hm

private theorem simHandleNet_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (netQ : POPRFNetQ) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c) {r : POPRFNetR F.Desc}
    {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((r, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus netQ c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  cases netQ with
  | readParams | readPK | readBlinded | readResponse =>
    supp_cases hm [simHandleNet, runWith_norm]
    exact ⟨hc, hf, rfl⟩
  | publishPK | registerPK _ =>
    dsimp only [simHandleNet] at hm
    split_ifs at hm
    · obtain ⟨_, f₁, hf₁, hpu⟩ := queryNet_backdoor_keep F gen outBits κ C d _ _ f hf hm
      supp_cases hpu [runWith_norm]
      exact ⟨hc, hf₁, rfl⟩
    · supp_cases hm [runWith_norm]
      exact ⟨hc, hf, rfl⟩
  | deliverToServer info a =>
    dsimp only [simHandleNet] at hm
    split_ifs at hm
    · supp_cases hm [runWith_norm] with ⟨⟨⟨_, c₁⟩, f₁⟩, h₁, hm⟩
      obtain ⟨hc₁, rfl, _, hk₁, _⟩ := simEnsureH3_keep F gen outBits κ C d info c f hc h₁
      split_ifs at hm
      · supp_cases hm [runWith_norm]
        exact ⟨hc₁, hf, hk₁⟩
      · supp_cases hm [runWith_norm] with ⟨_, ⟨⟨_, _⟩, _⟩, h₂, ⟨rfl, rfl⟩, rfl⟩
        obtain ⟨hc₂, rfl, _, hk₂, _⟩ := simEnsureHChal_keep F gen outBits κ C d _ c₁ f₁ hc₁ h₂
        exact ⟨hc₂, hf, hk₂.trans hk₁⟩
    · supp_cases hm [runWith_norm]
      exact ⟨hc, hf, rfl⟩
  | deliverToClient b π =>
    dsimp only [simHandleNet] at hm
    cases hsb : c.simBlinded with
    | none =>
      supp_cases hm [hsb, runWith_norm]
      exact ⟨hc, hf, rfl⟩
    | some sb =>
      simp only [hsb] at hm
      cases hallow : allowDeliverToClient F C c.desc f.toStatus.committedKey c.simResp sb.1 b π with
      | false =>
        supp_cases hm [hallow, Bool.false_eq_true, runWith_norm]
        exact ⟨hc, hf, rfl⟩
      | true =>
        simp only [hallow, ↓reduceIte] at hm
        cases hpk : f.toStatus.committedKey with
        | none =>
          supp_cases hm [hpk, runWith_norm]
          exact ⟨hc, hf, rfl⟩
        | some pk =>
          simp only [hpk] at hm
          supp_cases hm [runWith_norm] with ⟨⟨⟨m, c₁⟩, f₁⟩, h₁, hm⟩
          obtain ⟨hc₁, rfl, _, hk₁, _⟩ := simEnsureH3_keep F gen outBits κ C d sb.1 c f hc h₁
          cases htw : (tweakPKWord F c.desc pk m == F.encode c.desc 0) with
          | true =>
            supp_cases hm [htw, runWith_norm]
            exact ⟨hc₁, hf, hk₁⟩
          | false =>
            simp only [htw, Bool.false_eq_true, ↓reduceIte] at hm
            supp_cases hm [runWith_norm] with ⟨⟨⟨ch, c₂⟩, f₂⟩, h₂, hm⟩
            obtain ⟨hc₂, rfl, _, hk₂, _⟩ := simEnsureHChal_keep F gen outBits κ C d _ c₁ f₁ hc₁ h₂
            cases hchEq : (ch == π.challenge) with
            | true =>
              simp only [hchEq, ↓reduceIte] at hm
              obtain ⟨_, f₃, hf₃, hpu⟩ :=
                queryNet_backdoor_keep F gen outBits κ C d .deliver _ f₂ hf hm
              supp_cases hpu [runWith_norm]
              exact ⟨hc₂, hf₃, hk₂.trans hk₁⟩
            | false =>
              supp_cases hm [hchEq, Bool.false_eq_true, runWith_norm]
              exact ⟨hc₂, hf, hk₂.trans hk₁⟩

/-! ### Per-step simulation of `simHandleRO` and `simHandleNet` -/

private theorem toIdealFnCore_h2_cons (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (q : List Bool × List Bool × List Bool) (y : ℕ)
    (ul : List (List Bool)) (tab : List (POPRFTableKey × ℕ)) (sc cc : Bool) :
    toIdealFnCore F d { c with h2Cache := (q, y) :: c.h2Cache }
        { f with serverCorrupt := sc, clientCorrupt := cc, usedLog := ul, table := tab } =
      { toIdealFnCore F d c f with
        usedLog := ul, table := RandomOracle.ofList tab
        h2 := Function.update (toIdealFnCore F d c f).h2 q (some y) } := by
  simp only [toIdealFnCore, RandomOracle.ofList_cons]

private theorem runWith_simHandleRO_hashOut_corruptServer (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) (d : F.Desc) (x info u : List Bool)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hf : FStateInv F κ C d f)
    (hc : CoreInv F d c) (hlk : c.h2Cache.lookup (x, info, u) = none) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleRO F outBits κ C (.hashOut x info u) c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) (.hashOut x info u)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  have hlk' : (toIdealFnCore F c.desc c f).h2 (x, info, u) = none := by
    simp only [toIdealFnCore, RandomOracle.ofList, hlk]
  by_cases hu : F.isElem (c.desc, u) = true ∧ u ≠ F.encode c.desc 0
  · rw [simHandleRO_hashOut_corruptServer _ _ _ h01 hlk hu.1 hu.2]
    simp only [idealFnROStep, hlk', h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte, hu.1,
      bne_iff_ne.mpr hu.2, Bool.and_self]
    refine bind_simEnsureH1_H3_map F gen outBits κ C c.desc x info c f hc _ _
      fun t c₁ m c₂ _ hmLt hh2eq => ?_
    dsimp only
    rw [ZMod.val_natCast_of_lt hmLt]
    cases hcand : poprfCandidatePK F c.desc (.ofUnit t) m u with
    | none =>
      rw [hh2eq]
      exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c₂ f
    | some pk =>
      have hsc : decide ((0 : Fin 2) ∈ C) = true := decide_eq_true h01.1
      uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hf.2.2.1, hsc, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, runWith_norm]
      refine evalTable_bind_step outBits κ { keyTag := some pk, info := info, input := x }
        f hf.1 _ _ fun y tab' => Prod.ext rfl ?_
      have hcons := toIdealFnCore_h2_cons F c.desc c₂ f (x, info, u) y f.usedLog tab'
        f.serverCorrupt f.clientCorrupt
      rw [← hh2eq] at hcons
      exact hcons
  · have huf : (F.isElem (c.desc, u) && (u != F.encode c.desc 0)) = false := by
      by_cases hfe : F.isElem (c.desc, u) = true
      · have hEq : u = F.encode c.desc 0 := Classical.byContradiction fun hne => hu ⟨hfe, hne⟩
        simp [hEq]
      · simp [Bool.eq_false_iff.mpr hfe]
    rw [simHandleRO_hashOut_corruptServer_invalid _ _ _ h01 hlk huf]
    simp only [idealFnROStep, hlk', h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte, huf,
      Bool.false_eq_true]
    exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c f

private theorem runWith_simHandleRO_hashOut_corruptClient (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) (d : F.Desc) (x info u : List Bool)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hf : FStateInv F κ C d f)
    (hc : CoreInv F d c) (hlk : c.h2Cache.lookup (x, info, u) = none) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleRO F outBits κ C (.hashOut x info u) c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) (.hashOut x info u)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  have hlk' : (toIdealFnCore F c.desc c f).h2 (x, info, u) = none := by
    simp only [toIdealFnCore, RandomOracle.ofList, hlk]
  rw [simHandleRO_hashOut_corruptClient _ _ _ h10 hlk]
  simp only [idealFnROStep, hlk', h10.1, h10.2, not_true_eq_false, not_false_eq_true, and_self,
    ↓reduceIte]
  refine bind_simEnsureH1_H3_map F gen outBits κ C c.desc x info c f hc _ _
    fun t c₁ m c₂ _ _ hh2eq => ?_
  dsimp only
  rw [blindWord_ofUnit_encode, hh2eq]
  by_cases htv : ((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc)) != 0) = true
  · simp only [htv, ↓reduceIte]
    have hsmul : F.encode c.desc (t • F.generator c.desc) =
        F.encode c.desc ((t : ZMod (F.order c.desc)) • F.generator c.desc) := rfl
    rw [hsmul]
    by_cases hu : (u == F.smul (c.desc,
        (((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc)))⁻¹ :
          ZMod (F.order c.desc)).val,
        F.encode c.desc ((t : ZMod (F.order c.desc)) • F.generator c.desc))) = true
    · simp only [hu, ↓reduceIte]
      have hne10 : ((1 : Fin 2) = 0) = False := by decide
      by_cases hcnt : f.usedLog.count info < f.allowedLog.count info
      · simp only [queryNet, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          fpoprfNetHandler_inl_of_mem _ _ _ _ _ h10.2, fpoprfOnInput, POPRFState.usedCount,
          POPRFState.allowedCount, hf.2.2.1, hf.2.2.2, decide_eq_false h10.1, decide_eq_true h10.2,
          hne10, ↓reduceIte, Bool.not_false, and_true, hcnt, toIdealFnCore, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ProbOracleComp.runWith_pure,
          PMF.pure_map, PMF.map_bind]
        refine evalTable_bind_step outBits κ { keyTag := none, info := info, input := x }
          { f with serverCorrupt := false, clientCorrupt := true, usedLog := info :: f.usedLog }
          hf.1 _ _ fun y tab' => Prod.ext rfl ?_
        have hcons := toIdealFnCore_h2_cons F c.desc c₂ f (x, info, u) y (info :: f.usedLog) tab'
          false true
        rw [← hh2eq] at hcons
        exact hcons
      · simp only [queryNet, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          fpoprfNetHandler_inl_of_mem _ _ _ _ _ h10.2, fpoprfOnInput, POPRFState.usedCount,
          POPRFState.allowedCount, hf.2.2.1, hf.2.2.2, decide_eq_false h10.1, decide_eq_true h10.2,
          hne10, ↓reduceIte, Bool.not_false, hcnt, and_false, ProbComp.eval_pure, PMF.pure_map,
          PMF.pure_bind]
        simpa only [toIdealFnCore, hcnt, ↓reduceIte] using
          runWith_simSampleH2 F gen outBits κ C c.desc x info u c₂ f
    · simp only [hu]
      exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c₂ f
  · simp only [htv, Bool.false_eq_true, ↓reduceIte]
    exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c₂ f

private theorem runWith_simHandleRO (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleRO F outBits κ C roQ c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnROStep F outBits κ C d (c.key : ZMod (F.order d)) roQ
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  cases roQ with
  | hashGroup d' x =>
    rw [simHandleRO_hashGroup]
    dsimp only [idealFnROStep]
    split_ifs with hd
    · refine bind_simEnsureH1_map F gen outBits κ C c.desc x c f hc _ _ fun t c₁ _ hh1 => ?_
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      dsimp only [Function.comp_def]
      rw [hh1, blindWord_ofUnit_encode]
      rfl
    · exact runWith_simHandleROOther F gen outBits κ C c.desc (.hashGroup d' x) c f
  | hashInfo d' info =>
    rw [simHandleRO_hashInfo]
    dsimp only [idealFnROStep]
    split_ifs with hd
    · refine bind_simEnsureH3_map F gen outBits κ C c.desc info c f hc _ _
        fun m c₁ _ hh3 hmLt => ?_
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      dsimp only [Function.comp_def]
      rw [hh3, ZMod.val_natCast_of_lt hmLt]
    · exact runWith_simHandleROOther F gen outBits κ C c.desc (.hashInfo d' info) c f
  | hashChal d' y b a t1 t2 =>
    rw [simHandleRO_hashChal]
    dsimp only [idealFnROStep]
    split_ifs with hd
    · refine bind_simEnsureHChal_map F gen outBits κ C c.desc (y, b, a, t1, t2) c f hc _ _
        fun ch c₁ _ hhCh hcLt => ?_
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      dsimp only [Function.comp_def]
      rw [hhCh, ZMod.val_natCast_of_lt hcLt]
    · exact runWith_simHandleROOther F gen outBits κ C c.desc (.hashChal d' y b a t1 t2) c f
  | hashOut x info u =>
    cases hlk : c.h2Cache.lookup (x, info, u) with
    | some y =>
      rw [simHandleRO_hashOut_of_some _ _ _ _ hlk, ProbOracleComp.runWith_pure, PMF.pure_map]
      simp only [idealFnROStep, toIdealFnCore, RandomOracle.ofList, hlk]
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · exact runWith_simHandleRO_hashOut_corruptServer F gen outBits κ h01 c.desc x info u c f hf
          hc hlk
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · exact runWith_simHandleRO_hashOut_corruptClient F gen outBits κ h10 c.desc x info u c f hf
            hc hlk
        · rw [simHandleRO_hashOut_fresh _ _ _ h01 h10 hlk]
          simp only [idealFnROStep, toIdealFnCore, RandomOracle.ofList, hlk, h01, h10, ↓reduceIte]
          exact runWith_simSampleH2 F gen outBits κ C c.desc x info u c f

private theorem runWith_simHandleNet_deliverToServer (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (info a : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleNet F C f.toStatus (.deliverToServer info a) c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnNetStep F outBits κ C d (c.key : ZMod (F.order d)) (.deliverToServer info a)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  dsimp only [simHandleNet, idealFnNetStep, toIdealFnCore, POPRFState.toStatus]
  have hbl :
      (c.simBlinded.map fun (info, _, blindedMsg) =>
        ({ info := info, blindedMsg := blindedMsg } : POPRFBlindedReq)) =
      ((c.simBlinded.map fun (info, sc, msg) =>
          ({ info := info, blind := decodeUnit F c.desc sc, blindedMsg := msg } :
            IdealBlinded F c.desc)).map fun sb =>
        ({ info := sb.info, blindedMsg := sb.blindedMsg } : POPRFBlindedReq)) := by
    cases c.simBlinded <;> rfl
  rw [← hbl]
  by_cases hallow : allowDeliverToServer F C c.desc f.committedKey c.simUsedLog f.allowedLog
      c.simResp
      (c.simBlinded.map fun (info, _, blindedMsg) =>
        { info := info, blindedMsg := blindedMsg }) info a
  · simp only [hallow, ↓reduceIte]
    refine bind_simEnsureH3_map F gen outBits κ C c.desc info c f hc _ _ fun m c₁ hc₁ hh3 _ => ?_
    dsimp only
    rw [hh3]
    by_cases ht : ((c.key : ZMod (F.order c.desc)) + (m : ZMod (F.order c.desc)) == 0) = true
    · simp only [ht, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      rw [hh3]
      simp only [toIdealFnCore]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_sample_bind,
        ProbComp.eval_uniform, PMF.map_bind]
      have hhChEq : (toIdealFnCore F c.desc c₁ f).hChal =
          (fun key => Option.map Nat.cast (RandomOracle.ofList c.hChalCache key)) := by
        rw [hh3]
        rfl
      rw [← hhChEq]
      refine congrArg (PMF.bind _) (funext fun w => ?_)
      refine bind_simEnsureHChal_map F gen outBits κ C c.desc _ c₁ f hc₁ _ _
        fun ch c₂ _ hhCh hcLt => ?_
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
      dsimp only [Function.comp_def]
      have hc2eq : toIdealFnCore F c.desc c₂ f =
          { toIdealFnCore F c.desc c f with
            h3 := (toIdealFnCore F c.desc c₁ f).h3,
            hChal := (toIdealFnCore F c.desc c₂ f).hChal } := by
        rw [hhCh, hh3]
      rw [ZMod.val_natCast_of_lt hcLt]
      refine congrArg (fun s => PMF.pure (POPRFNetR.ack, s)) ?_
      have hupd : ∀ sr, toIdealFnCore F c.desc
          { c₂ with simResp := sr, simUsedLog := info :: c₂.simUsedLog } f =
          { toIdealFnCore F c.desc c₂ f with
            serverUsedLog := info :: (toIdealFnCore F c.desc c₂ f).serverUsedLog
            simResp := sr } := fun _ => rfl
      rw [hupd, hc2eq]
      rfl
  · simp only [hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem runWith_simHandleNet_deliverToClient (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (b : List Bool) (π : DLEQProof) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleNet F C f.toStatus (.deliverToClient b π) c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnNetStep F outBits κ C d (c.key : ZMod (F.order d)) (.deliverToClient b π)
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  dsimp only [simHandleNet, idealFnNetStep]
  cases hsb0 : c.simBlinded with
  | none =>
    simp only [toIdealFnCore, hsb0, Option.map_none, ProbOracleComp.runWith_pure, PMF.pure_map]
  | some sb =>
    have hsb' : (toIdealFnCore F c.desc c f).simBlinded =
        some { info := sb.1, blind := decodeUnit F c.desc sb.2.1, blindedMsg := sb.2.2 } := by
      simp only [toIdealFnCore, hsb0, Option.map_some]
    have hck' : (toIdealFnCore F c.desc c f).committedKey = f.committedKey := rfl
    have hsr' : (toIdealFnCore F c.desc c f).simResp = c.simResp := rfl
    rw [hsb', hck', hsr']
    dsimp only [POPRFState.toStatus]
    by_cases hallow : allowDeliverToClient F C c.desc f.committedKey c.simResp sb.1 b π
    · simp only [hallow, ↓reduceIte]
      cases hpk : f.committedKey with
      | none => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
      | some pk =>
        refine bind_simEnsureH3_map F gen outBits κ C c.desc sb.1 c f hc _ _
          fun m c₁ hc₁ hh3 hmLt => ?_
        dsimp only
        rw [ZMod.val_natCast_of_lt hmLt]
        by_cases htw : tweakPKWord F c.desc pk m == F.encode c.desc 0
        · simp only [htw, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
          rw [hh3]
          simp only [toIdealFnCore, hpk, hsb0, Option.map_some]
        · simp only [htw, Bool.false_eq_true, ↓reduceIte]
          have hhChEq : (toIdealFnCore F c.desc c₁ f).hChal = (toIdealFnCore F c.desc c f).hChal :=
            by rw [hh3]
          rw [← hhChEq]
          refine bind_simEnsureHChal_map F gen outBits κ C c.desc _ c₁ f hc₁ _ _
            fun ch c₂ _ hhCh hch => ?_
          dsimp only [Function.comp_def]
          rw [ZMod.val_natCast_of_lt hch]
          have hc2eq : toIdealFnCore F c.desc c₂ f =
              { toIdealFnCore F c.desc c f with
                h3 := (toIdealFnCore F c.desc c₁ f).h3
                hChal := (toIdealFnCore F c.desc c₂ f).hChal } := by
            rw [hhCh, hh3]
          by_cases hchEq : ch == π.challenge
          · have ⟨hsu, hh1e, hh3e, hroe, hh2e, hsre⟩ :
                c₂.simUsedLog = c.simUsedLog ∧
                (fun x => (RandomOracle.ofList c₂.h1Trapdoor x).map (decodeUnit F c.desc)) =
                  (fun x => (RandomOracle.ofList c.h1Trapdoor x).map (decodeUnit F c.desc)) ∧
                (fun info => (RandomOracle.ofList c₂.h3Cache info).map
                    (Nat.cast : ℕ → ZMod (F.order c.desc))) =
                  (fun info => (RandomOracle.ofList c₁.h3Cache info).map
                    (Nat.cast : ℕ → ZMod (F.order c.desc))) ∧
                RandomOracle.ofList c₂.roOther = RandomOracle.ofList c.roOther ∧
                RandomOracle.ofList c₂.h2Cache = RandomOracle.ofList c.h2Cache ∧
                c₂.simResp = c.simResp := by
              have h := congrArg (fun s : IdealFnState F c.desc =>
                (s.serverUsedLog, s.h1, s.h3, s.roOther, s.h2, s.simResp)) hc2eq
              simpa only [toIdealFnCore, Prod.mk.injEq] using h
            simp only [hchEq, ↓reduceIte]
            cases hp : f.pending with
            | none =>
              uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hp, runWith_norm, toIdealFnCore,
                Option.map_none, hpk, hsu, hh1e, hh3e, hroe, hh2e, hsre]
            | some pend =>
              by_cases h0 : (0 : Fin 2) ∈ C
              · uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hf.2.2.1, hp, h0, decide_true,
                  hpk, ↓reduceIte, runWith_norm, toIdealFnCore]
                exact evalTable_bind_step outBits κ
                  { keyTag := some pk, info := pend.info, input := pend.input }
                  { f with serverCorrupt := true, committedKey := some pk, pending := none }
                  hf.1 _ _ fun _ _ => by
                    simp only [Option.map_none, hsu, hh1e, hh3e, hroe, hh2e, hsre]
              · by_cases hcnt : f.usedLog.count pend.info < f.allowedLog.count pend.info
                · uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hf.2.2.1, hp, h0, decide_false,
                    hpk, POPRFState.usedCount, POPRFState.allowedCount, Bool.false_eq_true,
                    ↓reduceIte, hcnt, runWith_norm, toIdealFnCore]
                  exact evalTable_bind_step outBits κ
                    { keyTag := none, info := pend.info, input := pend.input }
                    { f with
                      serverCorrupt := false, committedKey := some pk
                      usedLog := pend.info :: f.usedLog, pending := none } hf.1 _ _ fun _ _ => by
                      simp only [Option.map_none, hsu, hh1e, hh3e, hroe, hh2e]
                · uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hf.2.2.1, hp, h0, decide_false,
                    POPRFState.usedCount, POPRFState.allowedCount, Bool.false_eq_true, ↓reduceIte,
                    hcnt, runWith_norm, toIdealFnCore, Option.map_none, hpk, hsu, hh1e, hh3e,
                    hroe, hh2e]
          · simp only [hchEq, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
              PMF.pure_map]
            rw [hc2eq]
            simp only [toIdealFnCore, hpk, hsb0, Option.map_some]
    · simp only [hallow, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]

private theorem runWith_simHandleNet (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (netQ : POPRFNetQ) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleNet F C f.toStatus netQ c) f).map
      (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
      idealFnNetStep F outBits κ C d (c.key : ZMod (F.order d)) netQ
        (toIdealFnCore F d c f) := by
  have hcd := hc.1
  subst hcd
  cases netQ with
  | readParams | readPK | readResponse =>
    rw [simHandleNet, ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  | readBlinded =>
    rw [simHandleNet, ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [idealFnNetStep, toIdealFnCore, Option.map_map]
    cases c.simBlinded <;> rfl
  | publishPK =>
    dsimp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, toIdealFnCore]
    split_ifs with hcond
    · rw [Bool.and_eq_true] at hcond
      uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hcond.2, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_bind, runWith_norm]
    · rw [ProbOracleComp.runWith_pure, PMF.pure_map]
  | registerPK pk =>
    dsimp only [simHandleNet, idealFnNetStep, POPRFState.toStatus, toIdealFnCore]
    split_ifs with hcond
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcond
      uc_norm [fpoprfNetHandler_inr, fpoprfOnBackdoor, hcond.1.1.2, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_bind, runWith_norm]
    · rw [ProbOracleComp.runWith_pure, PMF.pure_map]
  | deliverToServer info a =>
    exact runWith_simHandleNet_deliverToServer F gen outBits κ C c.desc info a c f hc
  | deliverToClient b π =>
    exact runWith_simHandleNet_deliverToClient F gen outBits κ C c.desc b π c f hf hc

private theorem ideal_step_sync_core {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (β × POPRFSimCore F))
    (kFn : ZMod (F.order d) → IdealFnState F d → PMF (β × IdealFnState F d))
    (hk : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ →
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k f₁.toStatus c) f₁).map
          (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
        kFn (c.key : ZMod (F.order d)) (toIdealFnCore F d c f₁))
    (hkeep : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ →
      ∀ r ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (k f₁.toStatus c) f₁).support, r.1.2.key = c.key)
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hf : FStateInv F κ C d f)
    (c : POPRFSimCore F) (hc : CoreInv F d c) :
    ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (do
          let c₁ ← simSyncBlinded F C f.toStatus c
          let (r, c₂) ← k f.toStatus c₁
          return (r, { sim with core := some c₂ })) f).map (Equiv.prodAssoc _ _ _)).bind
      (fun p => (idealKernel F d p.2).map fun ks => (p.1, ks)) =
    (idealFnSync F C d (toIdealFnCore F d c f)).bind fun s₁ =>
      (kFn (c.key : ZMod (F.order d)) s₁).map fun (out, s₂) =>
        (out, ((c.key : ZMod (F.order d)), s₂)) := by
  rw [← runWith_simSyncBlinded F gen outBits κ C d c f hc.1, PMF.bind_map, PMF.bind_map]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨c₁, f₁⟩ hm₁ => ?_
  obtain ⟨hc₁, rfl, hk₁⟩ := simSyncBlinded_keep F gen outBits κ C d c f hc hm₁
  dsimp only [Function.comp_apply]
  rw [← hk₁, ← hk c₁ f₁ hc₁ hf, PMF.map_comp, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨r, c₂⟩, f₂⟩ hm₂ => ?_
  have hk₂ := hkeep c₁ f₁ hc₁ hf _ hm₂
  dsimp only at hk₂
  simp only [idealKernel, PMF.pure_map, Equiv.prodAssoc_apply, Function.comp_apply, hk₂]

private theorem ideal_step_withCore {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (fallback : β)
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (β × POPRFSimCore F))
    (kFn : ZMod (F.order d) → IdealFnState F d → PMF (β × IdealFnState F d))
    (hk : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ →
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k f₁.toStatus c) f₁).map
          (fun r => (r.1.1, toIdealFnCore F d r.1.2 r.2)) =
        kFn (c.key : ZMod (F.order d)) (toIdealFnCore F d c f₁))
    (hkeep : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ →
      ∀ r ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (k f₁.toStatus c) f₁).support, r.1.2.key = c.key)
    (sim : POPRFSimState F) (f : POPRFState F.Desc)
    (hst : IdealInv F κ C d (sim, f)) :
    ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simWithCore F C fallback k sim) f).map (Equiv.prodAssoc _ _ _)).bind
      (fun p => (idealKernel F d p.2).map fun ks => (p.1, ks)) =
    (idealKernel F d (sim, f)).bind fun (key, s) =>
      (idealFnSync F C d s).bind fun s₁ =>
        (kFn key s₁).map fun (out, s₂) => (out, (key, s₂)) := by
  rw [runWith_simWithCore]
  cases hcOpt : sim.core with
  | none =>
    rcases hst with ⟨_, hfInv, _⟩
    have hfd := hfInv.2.1
    subst hfd
    simp only [simInitCore, POPRFState.toStatus, hcOpt, bind_assoc,
      ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.bind_bind]
    have hev : (ProbComp.uniform (ZMod (F.order f.param))).eval =
        PMF.uniformOfFintype (ZMod (F.order f.param)) := by
      convert ProbComp.eval_uniform (ZMod (F.order f.param))
    rw [hev]
    conv_rhs => simp only [idealKernel, hcOpt, toIdealFnNone, PMF.bind_map, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun key => ?_)
    have hcore0 : CoreInv F f.param { desc := f.param, key := key.val } :=
      ⟨rfl, by simp, by simp, by simp⟩
    have hfn0 : toIdealFnCore F f.param { desc := f.param, key := key.val } f =
        toIdealFnNone F f.param f := rfl
    simpa only [POPRFState.toStatus, pure_bind, PMF.pure_bind, ZMod.natCast_zmod_val, hfn0,
      toIdealFnNone, Function.comp_def] using
      ideal_step_sync_core F gen outBits κ C f.param k kFn hk hkeep sim f hfInv
        { desc := f.param, key := key.val } hcore0
  | some c =>
    have hc := hst.2.2 c hcOpt
    simp only [simInitCore, hcOpt, pure_bind]
    simpa only [idealKernel, hcOpt, PMF.pure_bind] using
      ideal_step_sync_core F gen outBits κ C d k kFn hk hkeep sim f hst.2.1 c hc

private theorem ideal_keep_withCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (fb : α) (sim : POPRFSimState F) (f : POPRFState F.Desc)
    (hst : IdealInv F κ C d (sim, f))
    (k : POPRFStatus F.Desc → POPRFSimCore F → SimProg F (α × POPRFSimCore F))
    (hk : ∀ c f₁, CoreInv F d c → FStateInv F κ C d f₁ → ∀ r ∈
      (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) (k f₁.toStatus c) f₁).support,
        CoreInv F d r.1.2 ∧ FStateInv F κ C d r.2)
    {out' : α} {st₁ : POPRFSimState F × POPRFState F.Desc}
    (hm : (out', st₁) ∈ ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simWithCore F C fb k sim) f).map (Equiv.prodAssoc _ _ _)).support) :
    IdealInv F κ C d st₁ := by
  obtain ⟨hsecS, hfInv, hcore⟩ := hst
  supp_cases hm [runWith_simWithCore, runWith_norm]
    with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨c₀, f₀⟩, h0, ⟨c₁, f₁⟩, h1, ⟨⟨_, c₂⟩, f₂⟩, h2, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
  have ⟨hc0, hf0⟩ : CoreInv F d c₀ ∧ f₀ = f := by
    cases hcOpt : sim.core with
    | none =>
      supp_cases h0 [simInitCore, POPRFState.toStatus, hcOpt, runWith_norm]
      exact ⟨⟨hfInv.2.1, by simp, by simp, by simp⟩, rfl⟩
    | some c =>
      supp_cases h0 [simInitCore, hcOpt, runWith_norm]
      exact ⟨hcore c₀ hcOpt, rfl⟩
  subst hf0
  obtain ⟨hc1, rfl, _⟩ := simSyncBlinded_keep F gen outBits κ C d c₀ f₀ hc0 h1
  obtain ⟨hc2, hf2⟩ := hk c₁ f₁ hc1 hfInv _ h2
  exact ⟨hsecS, hf2, fun _ h => by cases h; exact hc2⟩

private theorem ideal_keep_ro (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (fb : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
    (wrap : POPRFROValue → RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hst : IdealInv F κ C d (sim, f))
    {out : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)}
    {st' : POPRFSimState F × POPRFState F.Desc}
    (hy : (out, st') ∈ ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simWithCore F C fb (fun _ c => do
        let (v, c') ← simHandleRO F outBits sim.secParam C roQ c
        return (wrap v, c')) sim) f).map (Equiv.prodAssoc _ _ _)).support) :
    IdealInv F κ C d st' := by
  refine ideal_keep_withCore F gen outBits κ C d fb sim f hst _
    (fun c f₁ hc₁ hf₁ _ hr => ?_) hy
  supp_cases hr [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, hm, rfl⟩
  rw [hst.1] at hm
  obtain ⟨hc₂, hf₂, _⟩ := simHandleRO_keep F gen outBits κ C d roQ c f₁ hc₁ hf₁ hm
  exact ⟨hc₂, hf₂⟩

private theorem ideal_keep (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (st : POPRFSimState F × POPRFState F.Desc) (hst : IdealInv F κ C d st)
    (out : POPRFExecSpec F q) (st' : POPRFSimState F × POPRFState F.Desc)
    (hy : (out, st') ∈ (poprfIdealHandler F gen outBits κ C q st).support) :
    IdealInv F κ C d st' := by
  rcases st with ⟨sim, f⟩
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | netQ | ⟨i, roQ⟩ | roQ)
  · by_cases hi : i ∈ C
    · supp_cases hy [poprfIdealHandler_inl_of_mem F gen outBits κ C hi]
      exact hst
    · supp_cases hy [poprfIdealHandler_inl_of_notMem F gen outBits κ C hi]
        with ⟨⟨_, f'⟩, hf', -, rfl⟩
      exact ⟨hst.1, fpoprfOnInput_fstate_inv F outBits κ C d i x f hst.2.1 hf', hst.2.2⟩
  · supp_cases hy [poprfIdealHandler_inr, poprfSimHandle, runWith_norm]
    exact hst
  · rw [poprfIdealHandler_inr] at hy
    dsimp only [poprfSimHandle] at hy
    refine ideal_keep_withCore F gen outBits κ C d _ sim f hst _
      (fun c f₁ hc₁ hf₁ _ hr => ?_) hy
    supp_cases hr [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, hm, rfl⟩
    obtain ⟨hc₂, hf₂, _⟩ := simHandleNet_keep F gen outBits κ C d netQ c f₁ hf₁ hc₁ hm
    exact ⟨hc₂, hf₂⟩
  · rw [poprfIdealHandler_inr] at hy
    dsimp only [poprfSimHandle] at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at hy
      exact ideal_keep_ro F gen outBits κ C d roQ (.inr (.inr (.inl none)))
        (fun v => .inr (.inr (.inl (some v)))) sim f hst hy
    · supp_cases hy [hi, runWith_norm]
      exact hst
  · rw [poprfIdealHandler_inr] at hy
    dsimp only [poprfSimHandle] at hy
    exact ideal_keep_ro F gen outBits κ C d roQ (.inr (.inr (.inr (.digest 0))))
      (fun v => .inr (.inr (.inr v))) sim f hst hy

private theorem idealFnHandler_inl_comm (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) {i : Fin 2} (hi : i ∉ C) (x : POPRFInput)
    (f : POPRFState F.Desc) (hsec : f.secParam = κ) (hpar : f.param = d)
    (hcc : f.clientCorrupt = decide ((1 : Fin 2) ∈ C))
    (k : ZMod (F.order d)) (c? : Option (POPRFSimCore F)) :
    (idealFnHandler F outBits κ C d k (.inl (i, x))
      (match c? with | none => toIdealFnNone F d f | some c => toIdealFnCore F d c f)).map
        (fun r => (r.1, (k, r.2))) =
      (fpoprfOnInput outBits i x f).eval.map fun r =>
        (r.1, (k, match c? with
          | none => toIdealFnNone F d r.2
          | some c => toIdealFnCore F d c r.2)) := by
  by_cases h0 : i = 0
  · subst h0
    cases x with
    | params | publicKey | allow _ | eval _ _ | poll =>
      cases c? <;> simp [idealFnHandler, fpoprfOnInput, hi, hpar, toIdealFnNone, toIdealFnCore]
    | serverEval info inp =>
      simp only [idealFnHandler, fpoprfOnInput, hi, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
      have htab := evalTable_map_ofList outBits κ { keyTag := none, info := info, input := inp }
        f hsec
      cases c? <;> (
        dsimp only [toIdealFnNone, toIdealFnCore]
        rw [← htab, PMF.map_comp, PMF.map_comp]
        refine Probability.PMF.map_congr_on_support _ _ _ fun ⟨_, _⟩ hm => ?_
        rcases _root_.Cslib.Crypto.Protocols.UC.POPRF.evalTable_mem_support
          outBits _ f hm with ⟨_, rfl⟩
        rfl)
  · have h1 : i = 1 := by omega
    subst h1
    have hcc' : f.clientCorrupt = false := hcc.trans (decide_eq_false hi)
    cases x with
    | params | publicKey | serverEval _ _ | allow _ | poll =>
      cases c? <;>
        simp [idealFnHandler, fpoprfOnInput, h0, hi, hpar, toIdealFnNone, toIdealFnCore]
    | eval info inp =>
      cases hp : f.pending <;> cases c? <;>
        simp [idealFnHandler, fpoprfOnInput, h0, hi, hcc', hp, toIdealFnNone, toIdealFnCore]

private theorem ideal_step_inl (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (i : Fin 2) (x : POPRFInput)
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hst : IdealInv F κ C d (sim, f)) :
    (poprfIdealHandler F gen outBits κ C (.inl (i, x)) (sim, f)).bind
        (fun (a, s') => (idealKernel F d s').map fun ks => (a, ks)) =
      (idealKernel F d (sim, f)).bind (idealFnKeyHandler F outBits κ C d (.inl (i, x))) := by
  obtain ⟨-, ⟨hsec, hpar, -, hcc⟩, -⟩ := hst
  by_cases hi : i ∈ C
  · rw [poprfIdealHandler_inl_of_mem F gen outBits κ C hi, PMF.pure_bind]
    dsimp only
    rw [← PMF.bind_pure_comp]
    congr 1
    funext ⟨k, s⟩
    simp [idealFnKeyHandler, idealFnHandler, hi]
  · rw [poprfIdealHandler_inl_of_notMem F gen outBits κ C hi, PMF.bind_map]
    cases hc : sim.core with
    | none =>
      simp only [idealKernel, hc, PMF.bind_map, idealFnKeyHandler, Function.comp_def, PMF.map_comp]
      symm
      trans (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (fpoprfOnInput outBits i x f).eval.map fun r => (r.1, (k, toIdealFnNone F d r.2))
      · congr 1
        funext k
        exact idealFnHandler_inl_comm F outBits κ C d hi x f hsec hpar hcc k none
      · simp only [← PMF.bind_pure_comp, Function.comp_def]
        exact PMF.bind_comm _ _ _
    | some c =>
      simp only [idealKernel, hc, PMF.pure_bind, idealFnKeyHandler, Function.comp_def,
        PMF.pure_map]
      symm
      rw [← PMF.bind_pure_comp]
      exact idealFnHandler_inl_comm F outBits κ C d hi x f hsec hpar hcc
        (c.key : ZMod (F.order d)) (some c)

private theorem ideal_step_ro (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (fallback : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
    (wrap : POPRFROValue → RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
    (sim : POPRFSimState F) (f : POPRFState F.Desc) (hst : IdealInv F κ C d (sim, f)) :
    ((ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simWithCore F C fallback
          (fun _ c => do
            let (v, c') ← simHandleRO F outBits sim.secParam C roQ c
            return (wrap v, c')) sim) f).map (Equiv.prodAssoc _ _ _)).bind
      (fun p => (idealKernel F d p.2).map fun ks => (p.1, ks)) =
    (idealKernel F d (sim, f)).bind fun (k, s₀) =>
      (idealFnSync F C d s₀).bind fun s₁ =>
        (idealFnROStep F outBits κ C d k roQ s₁).map fun (v, s₂) => (wrap v, (k, s₂)) := by
  have hsec : sim.secParam = κ := hst.1
  have hres := ideal_step_withCore F gen outBits κ C d fallback
    (fun _ c => do let (v, c') ← simHandleRO F outBits sim.secParam C roQ c; return (wrap v, c'))
    (fun k s => (idealFnROStep F outBits κ C d k roQ s).map fun r => (wrap r.1, r.2))
    (fun c f₁ hc₁ hf₁ => by
      uc_norm [runWith_norm, hsec,
        ← runWith_simHandleRO F gen outBits κ C d roQ c f₁ hf₁ hc₁])
    (fun c f₁ hc₁ hf₁ r hr => by
      supp_cases hr [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, hm, rfl⟩
      rw [hsec] at hm
      exact (simHandleRO_keep F gen outBits κ C d roQ c f₁ hc₁ hf₁ hm).2.2)
    sim f hst
  simpa only [PMF.map_comp, Function.comp_def] using hres

private theorem ideal_step (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F))
    (st : POPRFSimState F × POPRFState F.Desc) (hst : IdealInv F κ C d st) :
    (poprfIdealHandler F gen outBits κ C q st).bind
        (fun (a, s') => (idealKernel F d s').map fun ks => (a, ks)) =
      (idealKernel F d st).bind (idealFnKeyHandler F outBits κ C d q) := by
  rcases st with ⟨sim, f⟩
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | netQ | ⟨i, roQ⟩ | roQ)
  · exact ideal_step_inl F gen outBits κ C d i x sim f hst
  · rw [poprfIdealHandler_inr, poprfSimHandle, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.pure_bind]
    dsimp only
    rw [← PMF.bind_pure_comp]
    congr 1
    funext ⟨k, s⟩
    simp [idealFnKeyHandler, idealFnHandler]
  · rw [poprfIdealHandler_inr]
    dsimp only [poprfSimHandle]
    have hres := ideal_step_withCore (β := RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F))
      F gen outBits κ C d (.inr (.inl .ack))
      (fun st c => do let (r, c') ← simHandleNet F C st netQ c; return (.inr (.inl r), c'))
      (fun k s => (idealFnNetStep F outBits κ C d k netQ s).map fun r =>
        ((.inr (.inl r.1) : RoutedNetR (POPRFOutput F.Desc) (POPRFRealNetR F)), r.2))
      (fun c f₁ hc₁ hf₁ => by
        uc_norm [runWith_norm, ← runWith_simHandleNet F gen outBits κ C d netQ c f₁ hf₁ hc₁])
      (fun c f₁ hc₁ hf₁ r hr => by
        supp_cases hr [runWith_norm] with ⟨⟨⟨_, _⟩, _⟩, hm, rfl⟩
        exact (simHandleNet_keep F gen outBits κ C d netQ c f₁ hf₁ hc₁ hm).2.2)
      sim f hst
    rw [hres]
    congr 1
    funext ⟨k, s⟩
    simp [idealFnKeyHandler, idealFnHandler, PMF.map_bind, PMF.map_comp, Function.comp_def]
  · rw [poprfIdealHandler_inr]
    dsimp only [poprfSimHandle]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      rw [ideal_step_ro F gen outBits κ C d roQ (.inr (.inr (.inl none)))
        (fun v => .inr (.inr (.inl (some v)))) sim f hst]
      congr 1
      funext ⟨k, s⟩
      simp [idealFnKeyHandler, idealFnHandler, hi, PMF.map_bind, PMF.map_comp, Function.comp_def]
    · simp only [hi, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
      rw [← PMF.bind_pure_comp]
      congr 1
      funext ⟨k, s⟩
      simp [idealFnKeyHandler, idealFnHandler, hi]
  · rw [poprfIdealHandler_inr]
    dsimp only [poprfSimHandle]
    rw [ideal_step_ro F gen outBits κ C d roQ (.inr (.inr (.inr (.digest 0))))
      (fun v => .inr (.inr (.inr v))) sim f hst]
    congr 1
    funext ⟨k, s⟩
    simp [idealFnKeyHandler, idealFnHandler, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- **Universal function-table ideal execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the ideal `(fpoprf, compSim poprfSim A)` execution equals
sampling `d ← gen κ` and uniform `k : ZMod (F.order d)` and running `idealFnHandler`. -/
theorem eval_exec_poprfIdeal_eq_idealFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fpoprf gen outBits).toProtocol (compSim (poprfSim F outBits) A) C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k)
            (absorbAdversary C A Z κ z) {}).map Prod.fst := by
  rw [exec_compSim, exec, SSP.eval_run_eq_runWith]
  change ((pure ({ secParam := κ } : POPRFSimState F) >>= fun sim =>
      (gen κ >>= fun p => pure ({
        secParam := κ, param := p
        serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C)
      } : POPRFState F.Desc)) >>= fun f => pure (sim, f)).eval).bind
    (fun s : POPRFSimState F × POPRFState F.Desc =>
      (ProbOracleComp.runWith (poprfIdealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) s).map Prod.fst) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  congr 1
  funext d
  let s₀ : POPRFSimState F × POPRFState F.Desc := ({ secParam := κ }, {
    secParam := κ, param := d
    serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C)
  })
  have hker := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (poprfIdealHandler F gen outBits κ C) (idealFnKeyHandler F outBits κ C d)
    (idealKernel F d) (IdealInv F κ C d)
    (fun q s hs out st' hy => ideal_keep F gen outBits κ C d q s hs out st' hy)
    (fun q s hs => ideal_step F gen outBits κ C d q s hs)
    (absorbAdversary C A Z κ z) s₀ ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ h => by cases h⟩
  change _ = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
    (ProbOracleComp.runWith (idealFnHandler F outBits κ C d k)
      (absorbAdversary C A Z κ z) {}).map Prod.fst
  rw [hker]
  dsimp only [s₀, idealKernel]
  rw [PMF.bind_map]
  simp only [toIdealFnNone, RandomOracle.ofList_nil]
  congr 1
  funext k
  exact (ProbOracleComp.runWith_map_fst_of_represent (idealFnHandler F outBits κ C d k)
    (idealFnKeyHandler F outBits κ C d) (fun s => (k, s)) (fun _ _ => rfl)
    (absorbAdversary C A Z κ z) {}).symm

end Cslib.Crypto.Protocols.UC.POPRF
