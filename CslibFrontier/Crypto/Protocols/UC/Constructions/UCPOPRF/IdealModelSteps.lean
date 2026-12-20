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
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Function-Table Ideal State and Step Helpers for `3HashSDHI` UC POPRF

This module defines the function-table ideal execution state `IdealFnState` and `StateT _ PMF`
handler `idealFnHandler` for `(fpoprf, compSim poprfSim A)`, together with the simulator-state
invariants, coupling kernel `idealKernel`, and primitive `simEnsure*` / invariant-preservation
lemmas consumed by `IdealModel.lean`.

All declarations here are internal state-representation definitions and lemmas for the local typed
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

* `Cslib.Crypto.Protocols.UC.POPRF.simHandleRO_keep`,
  `Cslib.Crypto.Protocols.UC.POPRF.simHandleNet_keep`: invariant and simulated-key preservation for
  one simulated random-oracle or network step.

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

/-- Closed `StateT _ PMF` handler of `execMachine (fpoprf ...).toProtocol (poprfSim ...)`. -/
@[expose] noncomputable def poprfIdealHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (POPRFSimState F × POPRFState F.Desc) PMF (POPRFExecSpec F q) :=
  fun q s =>
    Machine.closeEval
      (((execMachine (fpoprf gen outBits).toProtocol (poprfSim F outBits) κ C).handle q).run s)

/-- Closed `StateT _ PMF` handler of the corruption-routed `fpoprf` network interface. -/
noncomputable def fpoprfNetHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : POPRFIdealNetQ) → StateT (POPRFState F.Desc) PMF (POPRFIdealNetR F) :=
  fun q f =>
    Machine.closeEval
      (((corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).handle (.inr q)).run f)

/-- Unfolding `fpoprfNetHandler` on a backdoor query `.inr q`. -/
theorem fpoprfNetHandler_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : POPRFBackQ) (f : POPRFState F.Desc) :
    fpoprfNetHandler F gen outBits κ C (.inr q) f =
      (fpoprfOnBackdoor outBits q f).eval.map fun r => (.inr r.1, r.2) := by
  uc_norm [fpoprfNetHandler, corruptRouter_handle_inr_inr]
  uc_norm [fpoprf, IdealFunctionality.toProtocol, StateT.run]

/-- Unfolding `fpoprfNetHandler` on a corrupted-party input `.inl (i, x)` (`i ∈ C`). -/
theorem fpoprfNetHandler_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : POPRFInput) (f : POPRFState F.Desc) :
    fpoprfNetHandler F gen outBits κ C (.inl (i, x)) f =
      (fpoprfOnInput outBits i x f).eval.map fun r => (.inl r.1, r.2) := by
  uc_norm [fpoprfNetHandler, corruptRouter_handle_inr_inl_of_mem C _ hi]
  uc_norm [fpoprf, IdealFunctionality.toProtocol, StateT.run]

/-- Unfolding `poprfIdealHandler` on a corrupted-party input `.inl (i, x)` (`i ∈ C`). -/
theorem poprfIdealHandler_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : POPRFInput) (st : POPRFSimState F × POPRFState F.Desc) :
    poprfIdealHandler F gen outBits κ C (.inl (i, x)) st = PMF.pure (none, st) := by
  uc_norm [poprfIdealHandler, execMachine_handle_inl_of_mem _ _ _ _ hi]

/-- Unfolding `poprfIdealHandler` on an honest-party input `.inl (i, x)` (`i ∉ C`). -/
theorem poprfIdealHandler_inl_of_notMem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : POPRFInput) (sim : POPRFSimState F) (f : POPRFState F.Desc) :
    poprfIdealHandler F gen outBits κ C (.inl (i, x)) (sim, f) =
      (fpoprfOnInput outBits i x f).eval.map fun r => (r.1, (sim, r.2)) := by
  have h := congrArg Machine.closeEval
    (execMachine_handle_inl_of_notMem (fpoprf gen outBits).toProtocol (poprfSim F outBits) κ C
      hi x (sim, f))
  refine h.trans ?_
  uc_norm [fpoprf, IdealFunctionality.toProtocol, StateT.run]

/-- Unfolding `poprfIdealHandler` on an adversarial network/RO query `.inr q`. -/
theorem poprfIdealHandler_inr (F : DecodablePrimeOrderGroupFamily)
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

/-- Unfolding `simWithCore` against `fpoprfNetHandler` into `simInitCore`, `simSyncBlinded`,
and the continuation `k`. -/
theorem runWith_simWithCore {α : Type} (F : DecodablePrimeOrderGroupFamily)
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
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [simWithCore_of_mem_client F h1, ProbOracleComp.runWith_bind]
    have hqs : ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simQueryStatus F) f = PMF.pure (some f.toStatus, f) := by
      simp only [simQueryStatus, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        fpoprfNetHandler_inr, fpoprfOnBackdoor, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        ProbOracleComp.runWith_pure]
    rw [hqs, PMF.pure_bind]
    simp [simSyncBlinded, h1]
  · rw [simWithCore_of_not_mem_client F h1, ProbOracleComp.runWith_bind]
    have hqs : ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simQueryStatus F) f = PMF.pure (some f.toStatus, f) := by
      simp only [simQueryStatus, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        fpoprfNetHandler_inr, fpoprfOnBackdoor, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
        ProbOracleComp.runWith_pure]
    rw [hqs, PMF.pure_bind]
    refine congrArg (fun p => ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C) p f) ?_
    refine congrArg (simInitCore F f.toStatus sim >>= ·) (funext fun c₀ => ?_)
    cases hp : f.toStatus.pendingInfo <;> cases hsb : c₀.simBlinded <;>
      simp only [simSyncBlinded, h1, hp, hsb, ↓reduceIte, bind_assoc, pure_bind]

/-- Well-formedness invariant on an initialized `POPRFSimCore F` for group description `d`. -/
@[expose] def CoreInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (c : POPRFSimCore F) :
    Prop :=
  c.desc = d ∧
  c.key < F.order d ∧
  (∀ x sc, c.h1Trapdoor.lookup x = some sc → ∃ t : (ZMod (F.order d))ˣ, sc = .ofUnit t) ∧
  (∀ info m, c.h3Cache.lookup info = some m → m < F.order d) ∧
  (∀ key ch, c.hChalCache.lookup key = some ch → ch < F.order d) ∧
  (∀ info sc msg, c.simBlinded = some (info, sc, msg) →
    ∃ r : (ZMod (F.order d))ˣ, sc = .ofUnit r)

/-- Parameter and corruption-flag invariant on `POPRFState F.Desc`. -/
@[expose] def FStateInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (f : POPRFState F.Desc) : Prop :=
  f.secParam = κ ∧ f.param = d ∧
  f.serverCorrupt = decide ((0 : Fin 2) ∈ C) ∧ f.clientCorrupt = decide ((1 : Fin 2) ∈ C)

/-- Joint invariant on `(POPRFSimState F × POPRFState F.Desc)` for the ideal coupling. -/
@[expose] def IdealInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (st : POPRFSimState F × POPRFState F.Desc) : Prop :=
  st.1.secParam = κ ∧ FStateInv F κ C d st.2 ∧ ∀ c, st.1.core = some c → CoreInv F d c

/-- Project an initialized `(POPRFSimCore F, POPRFState F.Desc)` pair to `IdealFnState F d`. -/
@[expose] noncomputable def toIdealFnCore (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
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

/-- Project an uninitialized-simulator `POPRFState F.Desc` to `IdealFnState F d`. -/
@[expose] noncomputable def toIdealFnNone (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (f : POPRFState F.Desc) : IdealFnState F d where
  committedKey := f.committedKey
  allowedLog := f.allowedLog
  usedLog := f.usedLog
  pending := f.pending
  ready := f.ready
  table := RandomOracle.ofList f.table

/-- Markov coupling kernel lifting `(POPRFSimState F × POPRFState F.Desc)` to `(k, s)`. -/
@[expose] noncomputable def idealKernel (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : POPRFSimState F × POPRFState F.Desc) :
    PMF (ZMod (F.order d) × IdealFnState F d) :=
  match st.1.core with
  | none => (PMF.uniformOfFintype (ZMod (F.order d))).map fun k => (k, toIdealFnNone F d st.2)
  | some c => PMF.pure ((c.key : ZMod (F.order d)), toIdealFnCore F d c st.2)

/-- `idealFnHandler` lifted to carry the fixed simulated key `k : ZMod (F.order d)`. -/
@[expose] noncomputable def idealFnKeyHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (ZMod (F.order d) × IdealFnState F d) PMF (POPRFExecSpec F q) :=
  fun q (k, s) => (idealFnHandler F outBits κ C d k q s).map fun r => (r.1, (k, r.2))

open Classical in
/-- Pushing `evalTable` forward through `RandomOracle.ofList` yields `stepTableFn`. -/
theorem evalTable_map_ofList {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (key : POPRFTableKey) (f : POPRFState Param) (hsec : f.secParam = κ) :
    (evalTable outBits key f).eval.map (fun r => (r.1, RandomOracle.ofList r.2.table)) =
      stepTableFn outBits κ key (RandomOracle.ofList f.table) := by
  uc_norm [evalTable, evalRandomOracleOn, eval_evalRandomOracle, hsec, stepTableFn,
    ← RandomOracle.memoize_map_ofList _ key f.table]

/-- `fpoprfOnInput` preserves `FStateInv`. -/
theorem fpoprfOnInput_fstate_inv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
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

/-- Pushing `simSyncBlinded` forward through `toIdealFnCore` yields `idealFnSync`. -/
theorem runWith_simSyncBlinded (F : DecodablePrimeOrderGroupFamily)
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

/-- `simSyncBlinded` preserves `CoreInv`, the functionality state, and the simulated key, and
ensures `simBlinded = some _` implies `f.pending.isSome = true` when the client is honest. -/
theorem simSyncBlinded_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : (c', f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simSyncBlinded F C f.toStatus c) f).support) :
    CoreInv F d c' ∧ f' = f ∧ c'.key = c.key ∧
      (∀ info sc msg, c'.simBlinded = some (info, sc, msg) → 1 ∉ C → f.pending.isSome = true) := by
  have hcd := hc.1
  subst hcd
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [simSyncBlinded, h1, ↓reduceIte, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨hc, rfl, rfl, fun _ _ _ _ h => (h h1).elim⟩
  · cases hp : f.pending with
    | none =>
      simp only [simSyncBlinded, POPRFState.toStatus, h1, hp, ↓reduceIte, Option.map_none,
        ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨rfl, rfl⟩
      exact ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, by simp⟩, rfl, rfl, by simp⟩
    | some pend =>
      cases hb : c.simBlinded with
      | some _ =>
        simp only [simSyncBlinded, POPRFState.toStatus, h1, hp, hb, ↓reduceIte, Option.map_some,
          ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact ⟨hc, rfl, rfl, fun _ _ _ _ _ => rfl⟩
      | none =>
        supp_cases hm [simSyncBlinded, POPRFState.toStatus, h1, hp, hb, Option.map_some,
          runWith_norm] with ⟨⟨r, w⟩, -, rfl, rfl⟩
        refine ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, ?_⟩, rfl, rfl,
          fun _ _ _ _ _ => rfl⟩
        intro i sc m heq
        rcases Option.some.inj heq with ⟨_, rfl, _⟩
        exact ⟨r, rfl⟩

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
    simp only [simEnsureH1, hlk, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc, rfl, rfl, rfl, hc.2.2.1 x _ hlk⟩
  | none =>
    supp_cases hm [simEnsureH1, hlk, runWith_norm] with ⟨⟨t, _⟩, -, ⟨rfl, rfl⟩, rfl⟩
    refine ⟨⟨hc.1, hc.2.1, ?_, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩, rfl, rfl, rfl, t, rfl⟩
    intro x' sc' hl'
    by_cases hx : x' = x
    · subst hx
      simp only [List.lookup_cons, beq_self_eq_true] at hl'
      cases hl'
      exact ⟨t, rfl⟩
    · simp only [List.lookup_cons, beq_false_of_ne hx] at hl'
      exact hc.2.2.1 x' sc' hl'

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
  cases hlk : c.h3Cache.lookup info with
  | some val =>
    simp only [simEnsureH3, hlk, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc, rfl, rfl, rfl, hc.2.2.2.1 info m hlk⟩
  | none =>
    supp_cases hm [simEnsureH3, hlk, runWith_norm] with ⟨m₀, ⟨rfl, rfl⟩, rfl⟩
    refine ⟨⟨hc.1, hc.2.1, hc.2.2.1, ?_, hc.2.2.2.2.1, hc.2.2.2.2.2⟩, rfl, rfl, rfl,
      ZMod.val_lt m₀⟩
    intro i' v' hl'
    by_cases hi : i' = info
    · subst hi
      simp only [List.lookup_cons, beq_self_eq_true] at hl'
      cases hl'
      exact ZMod.val_lt m₀
    · simp only [List.lookup_cons, beq_false_of_ne hi] at hl'
      exact hc.2.2.2.1 i' v' hl'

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
  cases hlk : c.hChalCache.lookup key with
  | some val =>
    simp only [simEnsureHChal, hlk, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc, rfl, rfl, rfl, hc.2.2.2.2.1 key ch hlk⟩
  | none =>
    supp_cases hm [simEnsureHChal, hlk, runWith_norm] with ⟨ch₀, ⟨rfl, rfl⟩, rfl⟩
    refine ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_, hc.2.2.2.2.2⟩, rfl, rfl, rfl,
      ZMod.val_lt ch₀⟩
    intro k' v' hl'
    by_cases hk : k' = key
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true] at hl'
      cases hl'
      exact ZMod.val_lt ch₀
    · simp only [List.lookup_cons, beq_false_of_ne hk] at hl'
      exact hc.2.2.2.2.1 k' v' hl'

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
    rcases hc.2.2.1 x sc hlk with ⟨t, rfl⟩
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

private theorem runWith_simEnsureScalar {α : Type} [DecidableEq α] [BEq α]
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (key : α)
    (cache : List (α × ℕ)) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (updCore : ℕ → POPRFSimCore F)
    (updFn : (α → Option (ZMod (F.order d))) → IdealFnState F d)
    (hupd0 : updFn (fun z => (RandomOracle.ofList cache z).map Nat.cast) =
      toIdealFnCore F d c f)
    (hupd : ∀ m : ZMod (F.order d),
      toIdealFnCore F d (updCore m.val) f =
        updFn (Function.update (fun z => (RandomOracle.ofList cache z).map Nat.cast) key
          (some m))) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (match cache.lookup key with
          | some val => pure (val, c)
          | none => do
              let m ← ProbOracleComp.sample (ProbComp.uniform (ZMod (F.order d)))
              return (m.val, updCore m.val)) f).map
      (fun r => ((r.1.1 : ZMod (F.order d)), toIdealFnCore F d r.1.2 r.2)) =
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))) key
          (fun z => (RandomOracle.ofList cache z).map Nat.cast)).map
        fun (m, h') => (m, updFn h') := by
  cases hlk : cache.lookup key with
  | some m =>
    have hlk' : (RandomOracle.ofList cache key).map Nat.cast = some (m : ZMod (F.order d)) := by
      simp only [RandomOracle.ofList, hlk, Option.map_some]
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, RandomOracle.answer, hlk', hupd0]
  | none =>
    have hlk' : ((RandomOracle.ofList cache key).map (Nat.cast : ℕ → ZMod (F.order d))) = none := by
      simp only [RandomOracle.ofList, hlk, Option.map_none]
    simp only [RandomOracle.answer, hlk', ProbOracleComp.runWith_sample_bind,
      ProbOracleComp.runWith_pure, ProbComp.eval_uniform, pmf_norm]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (ZMod (F.order d))))
      (funext fun (m : ZMod (F.order d)) => ?_)
    rw [ZMod.natCast_zmod_val m, hupd m]

private theorem runWith_simEnsureH3 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (info : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simEnsureH3 F info c) f).map
      (fun r => ((r.1.1 : ZMod (F.order d)), toIdealFnCore F d r.1.2 r.2)) =
      (stepH3Fn F d info (fun z => (RandomOracle.ofList c.h3Cache z).map Nat.cast)).map
        fun (m, h3') => (m, { toIdealFnCore F d c f with h3 := h3' }) := by
  have hcd := hc.1
  subst hcd
  dsimp only [simEnsureH3, stepH3Fn]
  exact runWith_simEnsureScalar F gen outBits κ C c.desc info c.h3Cache c f
    (fun m => { c with h3Cache := (info, m) :: c.h3Cache })
    (fun h3' => { toIdealFnCore F c.desc c f with h3 := h3' }) rfl fun m => by
      simp only [toIdealFnCore]
      congr 1
      funext z
      rw [Function.update_apply]
      by_cases hz : z = info <;>
        simp [RandomOracle.ofList, List.lookup_cons, beq_false_of_ne, hz]

private theorem runWith_simEnsureHChal (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (key : List Bool × List Bool × List Bool × List Bool × List Bool)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simEnsureHChal F key c) f).map
      (fun r => ((r.1.1 : ZMod (F.order d)), toIdealFnCore F d r.1.2 r.2)) =
      (stepHChalFn F d key (fun z => (RandomOracle.ofList c.hChalCache z).map Nat.cast)).map
        fun (ch, hc') => (ch, { toIdealFnCore F d c f with hChal := hc' }) := by
  have hcd := hc.1
  subst hcd
  dsimp only [simEnsureHChal, stepHChalFn]
  exact runWith_simEnsureScalar F gen outBits κ C c.desc key c.hChalCache c f
    (fun ch => { c with hChalCache := (key, ch) :: c.hChalCache })
    (fun hc' => { toIdealFnCore F c.desc c f with hChal := hc' }) rfl fun ch => by
      simp only [toIdealFnCore]
      congr 1
      funext z
      rw [Function.update_apply]
      by_cases hz : z = key <;>
        simp [RandomOracle.ofList, List.lookup_cons, beq_false_of_ne, hz]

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

/-- Bind-pushforward lemma connecting `simEnsureH1 >>= k₁` to `stepH1Fn.bind k₂`. -/
theorem bind_simEnsureH1_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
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

/-- Bind-pushforward lemma connecting `simEnsureH3 >>= k₁` to `stepH3Fn.bind k₂`. -/
theorem bind_simEnsureH3_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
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
      have hmap := congrArg (PMF.map fun p : ZMod (F.order d) × IdealFnState F d => (p.1, p.2.h3))
        (runWith_simEnsureH3 F gen outBits κ C d info c f hc)
      simpa only [toIdealFnCore, PMF.map_comp, Function.comp_def, Prod.mk.eta, PMF.map_id']
        using hmap)
    (fun ⟨⟨m, c₁⟩, f₁⟩ hm => by
      rcases simEnsureH3_keep F gen outBits κ C d info c f hc hm with ⟨hc₁, rfl, hst₁, _, hlt⟩
      exact hk m c₁ hc₁ hst₁ hlt)

/-- Bind-pushforward lemma connecting `simEnsureHChal >>= k₁` to `stepHChalFn.bind k₂`. -/
theorem bind_simEnsureHChal_map {β : Type} (F : DecodablePrimeOrderGroupFamily)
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
      have hmap := congrArg
        (PMF.map fun p : ZMod (F.order d) × IdealFnState F d => (p.1, p.2.hChal))
        (runWith_simEnsureHChal F gen outBits κ C d key c f hc)
      simpa only [toIdealFnCore, PMF.map_comp, Function.comp_def, Prod.mk.eta, PMF.map_id']
        using hmap)
    (fun ⟨⟨ch, c₁⟩, f₁⟩ hm => by
      rcases simEnsureHChal_keep F gen outBits κ C d key c f hc hm with ⟨hc₁, rfl, hst₁, _, hlt⟩
      exact hk ch c₁ hc₁ hst₁ hlt)

open Classical in
/-- Pushing `simHandleROOther` forward through `toIdealFnCore` yields `stepROOtherFn`. -/
theorem runWith_simHandleROOther (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hcd : c.desc = d) :
    (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
        (simHandleROOther F outBits κ roQ c) f).map
      (fun ((v, c'), f') => (v, toIdealFnCore F d c' f')) =
      (stepROOtherFn F outBits κ roQ (RandomOracle.ofList c.roOther)).map fun (v, ro') =>
        (v, { toIdealFnCore F d c f with roOther := ro' }) := by
  subst hcd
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

/-- Pushing `simSampleH2` forward through `toIdealFnCore` yields `idealFnSampleH2`. -/
theorem runWith_simSampleH2 (F : DecodablePrimeOrderGroupFamily)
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

private theorem simHandleRO_hashOut_corruptServer_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) (d : F.Desc) (x info u : List Bool)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (hf : FStateInv F κ C d f) (hlk : c.h2Cache.lookup (x, info, u) = none)
    {v : POPRFROValue} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  by_cases hu : F.isElem (c.desc, u) = true ∧ u ≠ F.encode c.desc 0
  · rw [simHandleRO_hashOut_corruptServer _ _ _ h01 hlk hu.1 hu.2,
      ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨⟨sc, c₁⟩, f₁⟩, h₁, hm⟩
    rcases simEnsureH1_keep F gen outBits κ C d x c f hc h₁ with ⟨hc₁, hf₁eq, _, hk₁, _⟩
    subst f₁
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨⟨m, c₂⟩, f₂⟩, h₂, hm⟩
    rcases simEnsureH3_keep F gen outBits κ C d info c₁ f hc₁ h₂ with
      ⟨hc₂, hf₂eq, _, hk₂, _⟩
    subst f₂
    dsimp only at hm
    cases hcand : poprfCandidatePK F c.desc sc m u with
    | none =>
      rw [hcand] at hm
      supp_cases hm [simSampleH2, runWith_norm] with ⟨y, -, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc₂, hf, hk₂.trans hk₁⟩
    | some pk =>
      rw [hcand, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fpoprfNetHandler_inr,
        PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨⟨r, f₃⟩, h₃, hm⟩
      rw [PMF.mem_support_map_iff] at h₃
      rcases h₃ with ⟨⟨back, f₃'⟩, hback, h₃eq⟩
      rcases Prod.mk.inj h₃eq with ⟨rfl, rfl⟩
      have hf₃ := fpoprfOnBackdoor_fstate_inv F outBits κ C d _ f hf hback
      rcases back with _ | opt
      · supp_cases hm [simSampleH2, runWith_norm] with ⟨y, -, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hc₂, hf₃, hk₂.trans hk₁⟩
      · cases opt with
        | none =>
          supp_cases hm [simSampleH2, runWith_norm] with ⟨y, -, ⟨rfl, rfl⟩, rfl⟩
          exact ⟨hc₂, hf₃, hk₂.trans hk₁⟩
        | some y =>
          rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
          rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨hc₂, hf₃, hk₂.trans hk₁⟩
  · have huf : (F.isElem (c.desc, u) && (u != F.encode c.desc 0)) = false := by
      cases hfe : F.isElem (c.desc, u) with
      | false => rfl
      | true =>
        have hEq : u = F.encode c.desc 0 := Classical.byContradiction fun hne => hu ⟨hfe, hne⟩
        simp only [hEq, bne_self_eq_false, Bool.and_false]
    rw [simHandleRO_hashOut_corruptServer_invalid _ _ _ h01 hlk huf] at hm
    supp_cases hm [simSampleH2, runWith_norm] with ⟨y, -, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc, hf, rfl⟩

private theorem simHandleRO_hashOut_corruptClient_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) (d : F.Desc) (x info u : List Bool)
    (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (hf : FStateInv F κ C d f) (hlk : c.h2Cache.lookup (x, info, u) = none)
    {v : POPRFROValue} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  rw [simHandleRO_hashOut_corruptClient _ _ _ h10 hlk,
    ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
  rcases hm with ⟨⟨⟨sc, c₁⟩, f₁⟩, h₁, hm⟩
  rcases simEnsureH1_keep F gen outBits κ C d x c f hc h₁ with ⟨hc₁, hf₁eq, _, hk₁, _⟩
  subst hf₁eq
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
  rcases hm with ⟨⟨⟨m, c₂⟩, f₂⟩, h₂, hm⟩
  rcases simEnsureH3_keep F gen outBits κ C d info c₁ f₁ hc₁ h₂ with ⟨hc₂, hf₂eq, _, hk₂, _⟩
  subst hf₂eq
  dsimp only at hm
  split_ifs at hm with ht hmatch
  · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      fpoprfNetHandler_inl_of_mem _ _ _ _ _ h10.2, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨r, f₃⟩, h₃, hm⟩
    rw [PMF.mem_support_map_iff] at h₃
    rcases h₃ with ⟨⟨out, f₃'⟩, hout, h₃eq⟩
    rcases Prod.mk.inj h₃eq with ⟨rfl, rfl⟩
    have hf₃ := fpoprfOnInput_fstate_inv F outBits κ C d 1 (.eval info x) f₂ hf hout
    cases out with
    | none =>
      supp_cases hm [simSampleH2, runWith_norm] with ⟨y, -, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc₂, hf₃, hk₂.trans hk₁⟩
    | some outV => cases outV with
      | value y =>
        rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
        rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨hc₂, hf₃, hk₂.trans hk₁⟩
      | params _ | publicKey _ =>
        supp_cases hm [simSampleH2, runWith_norm] with ⟨y, -, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hc₂, hf₃, hk₂.trans hk₁⟩
  · supp_cases hm [simSampleH2, runWith_norm] with ⟨y, -, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc₂, hf, hk₂.trans hk₁⟩
  · supp_cases hm [simSampleH2, runWith_norm] with ⟨y, -, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc₂, hf, hk₂.trans hk₁⟩

private theorem simHandleRO_hashOut_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (x info u : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (hf : FStateInv F κ C d f) {v : POPRFROValue} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C (.hashOut x info u) c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  cases hlk : c.h2Cache.lookup (x, info, u) with
  | some y =>
    rw [simHandleRO_hashOut_of_some _ _ _ _ hlk, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc, hf, rfl⟩
  | none =>
    by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
    · exact simHandleRO_hashOut_corruptServer_keep F gen outBits κ h01 d x info u c f hc hf hlk hm
    · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
      · exact simHandleRO_hashOut_corruptClient_keep F gen outBits κ h10 d x info u c f hc hf hlk hm
      · rw [simHandleRO_hashOut_fresh _ _ _ h01 h10 hlk] at hm
        supp_cases hm [simSampleH2, runWith_norm] with ⟨y, -, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨hc, hf, rfl⟩

private theorem simHandleRO_other_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (hf : FStateInv F κ C d f) {v : POPRFROValue} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleROOther F outBits κ roQ c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  cases hlk : c.roOther.lookup roQ
  · supp_cases hm [simHandleROOther, hlk, runWith_norm] with ⟨v', -, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc, hf, rfl⟩
  · supp_cases hm [simHandleROOther, hlk, runWith_norm]
    exact ⟨hc, hf, rfl⟩

/-- `simHandleRO` preserves `CoreInv`, `FStateInv`, and the simulated server key. -/
theorem simHandleRO_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (roQ : POPRFROQuery F) (c : POPRFSimCore F) (f : POPRFState F.Desc) (hc : CoreInv F d c)
    (hf : FStateInv F κ C d f) {v : POPRFROValue} {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((v, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleRO F outBits κ C roQ c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  cases roQ with
  | hashGroup d' x =>
    rw [simHandleRO_hashGroup] at hm
    split_ifs at hm with hd
    · rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨⟨⟨sc, c₁⟩, f₁⟩, h₁, hm⟩
      rcases simEnsureH1_keep F gen outBits κ C d x c f hc h₁ with ⟨hc₁, hf₁eq, _, hk₁, _⟩
      subst hf₁eq
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc₁, hf, hk₁⟩
    · exact simHandleRO_other_keep F gen outBits κ C d (.hashGroup d' x) c f hc hf hm
  | hashInfo d' info =>
    rw [simHandleRO_hashInfo] at hm
    split_ifs at hm with hd
    · rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨⟨⟨m, c₁⟩, f₁⟩, h₁, hm⟩
      rcases simEnsureH3_keep F gen outBits κ C d info c f hc h₁ with ⟨hc₁, hf₁eq, _, hk₁, _⟩
      subst hf₁eq
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc₁, hf, hk₁⟩
    · exact simHandleRO_other_keep F gen outBits κ C d (.hashInfo d' info) c f hc hf hm
  | hashChal d' y b a t1 t2 =>
    rw [simHandleRO_hashChal] at hm
    split_ifs at hm with hd
    · rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨⟨⟨ch, c₁⟩, f₁⟩, h₁, hm⟩
      rcases simEnsureHChal_keep F gen outBits κ C d _ c f hc h₁ with ⟨hc₁, hf₁eq, _, hk₁, _⟩
      subst hf₁eq
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc₁, hf, hk₁⟩
    · exact simHandleRO_other_keep F gen outBits κ C d (.hashChal d' y b a t1 t2) c f hc hf hm
  | hashOut x info u => exact simHandleRO_hashOut_keep F gen outBits κ C d x info u c f hc hf hm

private theorem simHandleNet_deliverToServer_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (info a : List Bool) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c) {r : POPRFNetR F.Desc}
    {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((r, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus (.deliverToServer info a) c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  dsimp only [simHandleNet] at hm
  split_ifs at hm
  · rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨⟨m, c₁⟩, f₁⟩, h₁, hm⟩
    rcases simEnsureH3_keep F gen outBits κ C d info c f hc h₁ with ⟨hc₁, hf₁eq, _, hk₁, _⟩
    subst hf₁eq
    dsimp only at hm
    split_ifs at hm
    · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc₁, hf, hk₁⟩
    · rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨w, _, hm⟩
      rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨⟨⟨ch, c₂⟩, f₂⟩, h₂, hm⟩
      rcases simEnsureHChal_keep F gen outBits κ C d _ c₁ f₁ hc₁ h₂ with ⟨hc₂, hf₂eq, _, hk₂, _⟩
      subst hf₂eq
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc₂, hf, hk₂.trans hk₁⟩
  · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc, hf, rfl⟩

private theorem simHandleNet_deliverToClient_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (b : List Bool) (π : DLEQProof) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c) {r : POPRFNetR F.Desc}
    {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((r, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus (.deliverToClient b π) c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  dsimp only [simHandleNet] at hm
  cases hsb : c.simBlinded with
  | none =>
    rw [hsb, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc, hf, rfl⟩
  | some sb =>
    rw [hsb] at hm
    dsimp only at hm
    by_cases hallow :
        allowDeliverToClient F C c.desc f.toStatus.committedKey c.simResp sb.1 b π = true
    · simp only [hallow, ↓reduceIte] at hm
      cases hpk : f.toStatus.committedKey with
      | none =>
        rw [hpk, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
        rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨hc, hf, rfl⟩
      | some pk =>
        rw [hpk, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
        rcases hm with ⟨⟨⟨m, c₁⟩, f₁⟩, h₁, hm⟩
        rcases simEnsureH3_keep F gen outBits κ C d sb.1 c f hc h₁ with ⟨hc₁, hf₁eq, _, hk₁, _⟩
        subst f₁
        dsimp only at hm
        by_cases htw : (tweakPKWord F c.desc pk m == F.encode c.desc 0) = true
        · simp only [htw, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
          rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨hc₁, hf, hk₁⟩
        · simp only [htw, Bool.false_eq_true, ↓reduceIte] at hm
          rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hm
          rcases hm with ⟨⟨⟨ch, c₂⟩, f₂⟩, h₂, hm⟩
          rcases simEnsureHChal_keep F gen outBits κ C d _ c₁ f hc₁ h₂ with
            ⟨hc₂, hf₂eq, _, hk₂, _⟩
          subst f₂
          dsimp only at hm
          by_cases hchEq : (ch == π.challenge) = true
          · simp only [hchEq, ↓reduceIte] at hm
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fpoprfNetHandler_inr,
              PMF.mem_support_bind_iff] at hm
            rcases hm with ⟨⟨_, f₃⟩, h₃, hm⟩
            rw [PMF.mem_support_map_iff] at h₃
            rcases h₃ with ⟨⟨_, f₃'⟩, hback, h₃eq⟩
            rcases Prod.mk.inj h₃eq with ⟨_, rfl⟩
            rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
            rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
            exact ⟨⟨hc₂.1, hc₂.2.1, hc₂.2.2.1, hc₂.2.2.2.1, hc₂.2.2.2.2.1, by simp⟩,
              fpoprfOnBackdoor_fstate_inv F outBits κ C d .deliver f hf hback, hk₂.trans hk₁⟩
          · simp only [hchEq, Bool.false_eq_true, ↓reduceIte] at hm
            rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
            rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
            exact ⟨hc₂, hf, hk₂.trans hk₁⟩
    · simp only [hallow, Bool.false_eq_true, ↓reduceIte] at hm
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc, hf, rfl⟩

/-- `simHandleNet` preserves `CoreInv`, `FStateInv`, and the simulated server key. -/
theorem simHandleNet_keep (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (netQ : POPRFNetQ) (c : POPRFSimCore F) (f : POPRFState F.Desc)
    (hf : FStateInv F κ C d f) (hc : CoreInv F d c) {r : POPRFNetR F.Desc}
    {c' : POPRFSimCore F} {f' : POPRFState F.Desc}
    (hm : ((r, c'), f') ∈ (ProbOracleComp.runWith (fpoprfNetHandler F gen outBits κ C)
      (simHandleNet F C f.toStatus netQ c) f).support) :
    CoreInv F d c' ∧ FStateInv F κ C d f' ∧ c'.key = c.key := by
  cases netQ with
  | readParams | readPK | readBlinded | readResponse =>
    rw [simHandleNet, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨hc, hf, rfl⟩
  | publishPK | registerPK _ =>
    dsimp only [simHandleNet] at hm
    split_ifs at hm
    · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, fpoprfNetHandler_inr,
        PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨⟨_, f₁⟩, h₁, hm⟩
      rw [PMF.mem_support_map_iff] at h₁
      rcases h₁ with ⟨⟨_, f₁'⟩, hback, h₁eq⟩
      rcases Prod.mk.inj h₁eq with ⟨_, rfl⟩
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc, fpoprfOnBackdoor_fstate_inv F outBits κ C d _ f hf hback, rfl⟩
    · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hc, hf, rfl⟩
  | deliverToServer info a =>
    exact simHandleNet_deliverToServer_keep F gen outBits κ C d info a c f hf hc hm
  | deliverToClient b π =>
    exact simHandleNet_deliverToClient_keep F gen outBits κ C d b π c f hf hc hm

end Cslib.Crypto.Protocols.UC.POPRF
