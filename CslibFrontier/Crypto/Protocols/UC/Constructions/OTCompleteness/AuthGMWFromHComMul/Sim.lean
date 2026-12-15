/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Protocol
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Straight-Line Simulator, Step Laws, and Both-Corrupt Security for `authGMW2Protocol`

This module defines the constant-budget (`≤ 3` calls per activation) straight-line UC simulator
`authGMW2Sim cap` for `authGMW2Protocol cap` against `fAuthGMW 2 cap` in this library's
call-bounded, static-corruption, pull-based UC port model (adapting [Canetti2020], Section 4;
oracle and coin calls are bounded while local computation is unbounded).

The simulator maintains a shadow per-party control state `party : Fin 2 → AGMWPartyState` and a
shadow `HComMulState` `hm` matching every public field of the real `fHComMul` state (and the full
committed-bit bank of every corrupted party):

* **Honest commitments and gate checks:** honest parties' commitments are recorded as dummy `false`
  bits (preserving `Option.isSome`), honest `proveAnd` transitions update `andSlots` from `.idle`
  to `.pending`, and honest gate-consistency openings are recorded directly at their public constant
  values.
* **Subroutine queries:** routed directly against `hm` via `HComMulState.stepInput` and the
  deterministic `agmwSimStepBackdoor` (which stores dummy `(false, false)` on `computeMul` when
  `C = ∅`, and agrees identically with `HComMulState.stepBackdoor` whenever `C ≠ ∅`).
* **Wire finalization:** when a single party `j ∈ C` is corrupt and the honest party's
  `agmwCanFinalizePure` check passes, the simulator extracts `j`'s committed input bit (for
  `.input j`) from `hm`, submits `j`'s vote on `fAuthGMW`, and calls `deliverWire`.
* **Private opening (`sendOpen w r`):** when `r ∈ C`, the simulator votes `openTo w r` for `r`,
  calls `deliverOpen w r`, reads the opened bit `v` via `queryOpen w`, and programs the opening of
  `agmwLinOpen w r` to `(v ^^ s_r) ^^ pad`. When `r ∉ C` (so `C = ∅`), it samples a fresh uniform
  bit via `unifBool`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AGMWSimState`, `AGMWIdealNetSpec`, `agmwSimStepBackdoor`,
  `agmwSetBankOpened`, `agmwSimCommit`, `agmwSimProveAnd`, `agmwCorruptVote`,
  `agmwSimStartWireBody`, `agmwSimNet`, `authGMW2Sim`: straight-line simulator and its helpers.
* `Cslib.Crypto.Protocols.UC.AGMWRealState`, `AGMWIdealState`, `AGMWBankPubEq`, `AGMWMulPubEq`:
  shared real/ideal state abbreviations and public-equivalence predicates for `HComMulState`.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2Sim_isBounded`,
  `Cslib.Crypto.Protocols.UC.authGMW2Sim_polyBounded`: constant call budget `3`.
* `Cslib.Crypto.Protocols.UC.agmw_eval_run_eq_of_det_rel`: generic deterministic-bisimulation
  bridge for closed UC machines (used in the corrupted-party regimes).
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2_bothCorrupt`: exact zero-error simulation when
  `0 ∈ C ∧ 1 ∈ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Simulator state and pure `HComMulState` helpers -/

/-- Private state of `authGMW2Sim cap`. -/
@[ext]
structure AGMWSimState : Type where
  /-- Shadow per-party control state (honest secret bits are left at default `false`). -/
  party : Fin 2 → AGMWPartyState := fun _ => {}
  /-- Shadow `fHComMul` state (exact on corrupt banks and all public metadata/openings). -/
  hm : HComMulState

/-- Initial simulator state for wire capacity `c` and static corruption set `C`. -/
def AGMWSimState.init (c : ℕ) (C : Finset (Fin 2)) : AGMWSimState :=
  { hm := HComMulState.init (6 * c + 1) C }

/-- Real-world state of `corruptRouter C (authGMW2Protocol cap κ C)`. -/
abbrev AGMWRealState : Type := (Fin 2 → AGMWPartyState) × HComMulState

/-- Ideal-world state of `execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C`. -/
abbrev AGMWIdealState : Type := AGMWSimState × AuthGMWState 2

/-- Ideal-functionality network oracle spec exposed to `authGMW2Sim`. -/
abbrev AGMWIdealNetSpec :=
  netSpec (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))

/-- Record an opened XOR value `val` for index list `ids` in bank `i` of `hm`. -/
def agmwSetBankOpened (hm : HComMulState) (i : Fin 2) (ids : List ℕ) (val : Bool) :
    HComMulState :=
  let bk := agmwBank hm i
  let bk' : HComState := { bk with opened := Function.update bk.opened ids (some val) }
  { hm with
    hcomAnd := { hm.hcomAnd with hcom := { bank := Function.update hm.hcomAnd.hcom.bank i bk' } } }

/-- Record a dummy `false` commitment at slot `id` in bank `i` via `HComMulState.stepInput`. -/
def agmwSimCommit (i : Fin 2) (id : ℕ) (hm : HComMulState) : HComMulState :=
  (hm.stepInput i (.commit id false)).2

/-- Transition an `.idle` AND-proof slot `(i, idD)` to `.pending idA idB` without inspecting
dummy honest bits. -/
def agmwSimProveAnd (i : Fin 2) (idA idB idD : ℕ) (hm : HComMulState) : HComMulState :=
  if hm.hcomAnd.andSlots i idD = .idle then
    { hm with hcomAnd := hm.hcomAnd.setAnd i idD (.pending idA idB) }
  else hm

/-- Deterministic counterpart of `HComMulState.stepBackdoor`, replacing the `unifBool` sample on
both-honest `computeMul` with dummy shares `(false, false)`. -/
def agmwSimStepBackdoor (q : HComMulBackdoor) (s : HComMulState) :
    HComMulBackR × HComMulState :=
  match q with
  | .hcomAnd bq =>
    let res := s.hcomAnd.stepBackdoor bq
    (.hcomAnd res.1, { s with hcomAnd := res.2 })
  | .queryMul mId =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      (.mulStatus slot.req slot.shares.isSome slot.delivered slot.aborted, s)
    else
      (.mulStatus (fun _ => none) false (fun _ => false) (fun _ => false), s)
  | .computeMul mId corruptShare =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if slot.shares.isNone then
        match slot.req 0, slot.req 1 with
        | some sp0, some sp1 =>
          if sp0 = sp1 then
            match (agmwBank s 0).bits sp0.idA, (agmwBank s 1).bits sp0.idB with
            | some a, some b =>
              let uv := if s.corrupt = ∅ then (false, false)
                else s.corruptMulShares a b corruptShare
              (.ack, s.setMul mId { slot with shares := some uv })
            | _, _ => (.ack, s)
          else (.ack, s)
        | _, _ => (.ack, s)
      else (.ack, s)
    else (.ack, s)
  | .commitMulOut mId i =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      match slot.req 0, slot.shares with
      | some sp, some (u, v) =>
        let idOut := if i = 0 then sp.idU else sp.idV
        let share := if i = 0 then u else v
        if (agmwBank s i).bits idOut = none then
          let slot' := { slot with outCommitted := Function.update slot.outCommitted i true }
          (.ack, (s.setMul mId slot').setBankBit i idOut share)
        else (.ack, s)
      | _, _ => (.ack, s)
    else (.ack, s)
  | .deliverMul mId i =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if !slot.aborted i && !slot.delivered i then
        match slot.req 0, slot.shares with
        | some sp, some (u, v) =>
          if ((0 : Fin 2) ∈ s.corrupt ∨ slot.outCommitted 0 = true) ∧
              ((1 : Fin 2) ∈ s.corrupt ∨ slot.outCommitted 1 = true) ∧
              (agmwBank s 0).bits sp.idU = some u ∧
              (agmwBank s 1).bits sp.idV = some v then
            let slot' := { slot with delivered := Function.update slot.delivered i true }
            (.ack, s.setMul mId slot')
          else (.ack, s)
        | _, _ => (.ack, s)
      else (.ack, s)
    else (.ack, s)
  | .abortMul mId i =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if !slot.delivered i then
        let slot' := { slot with aborted := Function.update slot.aborted i true }
        (.ack, s.setMul mId slot')
      else (.ack, s)
    else (.ack, s)

/-- Ideal-functionality vote submitted on behalf of corrupted party `j` at `finalizeWire w op`,
extracting `j`'s committed input bit from `hm` when `op = .input j`. -/
def agmwCorruptVote (hm : HComMulState) (j : Fin 2) (w : ℕ) :
    AuthGMWWireOp 2 → AuthGMWInput 2
  | .input owner =>
    .commitInput w owner
      (if j = owner then ((agmwBank hm j).bits (agmwSlotShare w)).getD false else false)
  | .gate g => .gate w g

/-- Pure simulator update for `startWire i w op` once `fAuthGMW` confirms party `i`'s vote. -/
def agmwSimStartWireBody (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) (sS : AGMWSimState) :
    AGMWSimState :=
  let p := sS.party i
  match agmwAsAnd op with
  | some (w₁, w₂) =>
    let hm1 := agmwSimCommit i (agmwSlotLocAnd w) sS.hm
    let hm2 := agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) hm1
    let hm3 := (hm2.stepInput i (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))).2
    let hm4 := (hm3.stepInput i (.reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))).2
    let p' := { p with
      wireCmd := Function.update p.wireCmd w (some op)
      started := Function.update p.started w true }
    { party := Function.update sS.party i p', hm := hm4 }
  | none =>
    let hm1 := agmwSimCommit i (agmwSlotShare w) sS.hm
    let hm2 := match agmwGateOpen i w op with
      | some (ids, exp) => agmwSetBankOpened hm1 i ids exp
      | none => hm1
    let p' := { p with
      wireCmd := Function.update p.wireCmd w (some op)
      started := Function.update p.started w true
      shareCommitted := Function.update p.shareCommitted w true }
    { party := Function.update sS.party i p', hm := hm2 }

/-- Pure simulator update for `sendOpen w r` once the masked opening bit `d` is chosen. -/
def agmwSimSendOpenState (w : ℕ) (r : Fin 2) (d : Bool) (sS : AGMWSimState) : AGMWSimState :=
  let s : Fin 2 := 1 - r
  let p := sS.party s
  { party := Function.update sS.party s { p with openSent := agmwUpd2 p.openSent w r true }
    hm := agmwSetBankOpened sS.hm s (agmwLinOpen w r) d }

/-- Read the `votes i` flag from an `AuthGMWBackR.wireStatus` reply. -/
def agmwWireVote (i : Fin 2) : AuthGMWBackR 2 → Bool
  | .wireStatus votes _ _ => votes i
  | _ => false

/-- Read the `votes i` flag from an `AuthGMWBackR.openStatus` reply. -/
def agmwOpenVote (i : Fin 2) : AuthGMWBackR 2 → Bool
  | .openStatus votes _ _ => votes i
  | _ => false

/-! ### Simulator oracle helpers and `authGMW2Sim` -/

/-- Send a corrupted-party input `(i, x)` to `fAuthGMW 2`. -/
def qAGMWIdealParty (i : Fin 2) (x : AuthGMWInput 2) :
    ProbOracleComp AGMWIdealNetSpec (Option AuthGMWOutput) := do
  let r ← queryNet (NetQ := RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) (.inl (i, x))
  match r with
  | .inl out => pure out
  | .inr _ => pure none

/-- Send a backdoor query `bq` to `fAuthGMW 2`. -/
def qAGMWIdealBack (bq : AuthGMWBackQ 2) :
    ProbOracleComp AGMWIdealNetSpec (AuthGMWBackR 2) := do
  let r ← queryNet (NetQ := RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) (.inr bq)
  match r with
  | .inr br => pure br
  | .inl _ => pure .ack

/-- Submit the corrupted party's extracted vote at `finalizeWire` (when at most one party is
corrupt). -/
def agmwSubmitCorruptVote (C : Finset (Fin 2)) (hm : HComMulState) (w : ℕ)
    (op : AuthGMWWireOp 2) : ProbOracleComp AGMWIdealNetSpec Unit :=
  if (0 : Fin 2) ∈ C then do
    let _ ← qAGMWIdealParty 0 (agmwCorruptVote hm 0 w op)
    pure ()
  else if (1 : Fin 2) ∈ C then do
    let _ ← qAGMWIdealParty 1 (agmwCorruptVote hm 1 w op)
    pure ()
  else pure ()

/-- Simulator handler for outer-network scheduling queries `q : AGMWNetQ`. -/
def agmwSimNet (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ) (sS : AGMWSimState) :
    ProbOracleComp AGMWIdealNetSpec AGMWSimState :=
  match q with
  | .initZero i =>
    if i ∈ C then pure sS
    else
      let p := sS.party i
      if !p.zeroCommitted then
        pure { party := Function.update sS.party i { p with zeroCommitted := true }
               hm := agmwSimCommit i agmwSlotZero sS.hm }
      else pure sS
  | .startWire i w op =>
    if i ∈ C then pure sS
    else if agmwStartWireGuard c (sS.party i) w op then do
      let br ← qAGMWIdealBack (.queryWire w op)
      if agmwWireVote i br then pure (agmwSimStartWireBody i w op sS) else pure sS
    else pure sS
  | .finishAndShare i w =>
    if i ∈ C then pure sS
    else
      let p := sS.party i
      if agmwFinishAndGuard c p w then
        match p.wireCmd w with
        | some (.gate (.and _ _)) =>
          match agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulAB w))).1,
              agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulBA w))).1 with
          | some _, some _ =>
            let hm1 := agmwSimCommit i (agmwSlotShare w) sS.hm
            let hm2 := agmwSetBankOpened hm1 i (agmwLinAnd w) false
            let p' := { p with shareCommitted := Function.update p.shareCommitted w true }
            pure { party := Function.update sS.party i p', hm := hm2 }
          | _, _ => pure sS
        | _ => pure sS
      else pure sS
  | .finalizeWire w op =>
    if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then pure sS
    else
      let ok0 := if (0 : Fin 2) ∈ C then true
        else agmwCanFinalizePure c 0 (sS.party 0) sS.hm w op
      let ok1 := if (1 : Fin 2) ∈ C then true
        else agmwCanFinalizePure c 1 (sS.party 1) sS.hm w op
      if ok0 && ok1 then do
        agmwSubmitCorruptVote C sS.hm w op
        let _ ← qAGMWIdealBack (.deliverWire w op)
        pure { sS with party := agmwSetReady C w sS.party }
      else pure sS
  | .startOpen i w r =>
    if i ∈ C then pure sS
    else
      let p := sS.party i
      if agmwStartOpenGuard c p w r then do
        let br ← qAGMWIdealBack (.queryOpen w r)
        if agmwOpenVote i br then
          pure { party := Function.update sS.party i
                   { p with openStarted := agmwUpd2 p.openStarted w r true }
                 hm := (sS.hm.stepInput i (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2 }
        else pure sS
      else pure sS
  | .sendOpen w r =>
    let s : Fin 2 := 1 - r
    if s ∈ C then pure sS
    else
      let p := sS.party s
      if agmwSendOpenGuard c p w r then
        match agmwExtractMulShare (sS.hm.stepInput s (.queryMul (agmwMulPad w r))).1 with
        | some _ =>
          if r ∈ C then do
            let _ ← qAGMWIdealParty r (.openTo w r)
            let _ ← qAGMWIdealBack (.deliverOpen w r)
            let out ← qAGMWIdealParty r (.queryOpen w)
            let v := match out with | some (.opened b) => b | _ => false
            let sr := ((agmwBank sS.hm r).bits (agmwSlotShare w)).getD false
            let pad := match (sS.hm.mulSlots (agmwMulPad w r)).shares with
              | some uv => agmwPickShare r uv
              | none => false
            pure (agmwSimSendOpenState w r ((v ^^ sr) ^^ pad) sS)
          else do
            let d ← ProbOracleComp.sample unifBool
            pure (agmwSimSendOpenState w r d sS)
        | none => pure sS
      else pure sS
  | .finalizeOpen w r =>
    if r ∈ C then pure sS
    else
      let p := sS.party r
      if agmwFinalizeOpenGuard c p w r then
        match agmwExtractMulShare (sS.hm.stepInput r (.queryMul (agmwMulPad w r))).1,
            agmwExtractOpened (sS.hm.stepInput r (.queryOpen (agmwLinOpen w r))).1 with
        | some _, some _ => do
          if (1 - r) ∈ C then
            let _ ← qAGMWIdealParty (1 - r) (.openTo w r)
            pure ()
          else pure ()
          let _ ← qAGMWIdealBack (.deliverOpen w r)
          let p' := { p with opened := Function.update p.opened w (some false) }
          pure { sS with party := Function.update sS.party r p' }
        | _, _ => pure sS
      else pure sS
  | .abort =>
    if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then pure sS
    else do
      let _ ← qAGMWIdealBack .abort
      pure { sS with party := agmwSetAbort C sS.party }

/-- Straight-line UC simulator for `authGMW2Protocol cap` against `fAuthGMW 2 cap`. -/
def authGMW2Sim (cap : ℕ → ℕ) :
    ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2)
      AGMWRealQ AGMWRealR := fun κ C => {
  State := AGMWSimState
  init := pure (AGMWSimState.init (cap κ) C)
  handle
    | .inl _ => fun sS => pure (.inl none, sS)
    | .inr (.inl q) => fun sS =>
      (fun sS' => (.inr (.inl .ack), sS')) <$> agmwSimNet (cap κ) C q sS
    | .inr (.inr subQ) => fun sS =>
      let res := routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ sS.hm
      pure (.inr (.inr res.1), { sS with hm := res.2 }) }

/-! ### Constant call-budget bound (`≤ 3`) -/

private theorem qb_qAGMWIdealParty (i : Fin 2) (x : AuthGMWInput 2) :
    OracleComp.IsQueryBounded (qAGMWIdealParty i x) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec AGMWIdealNetSpec) (cost := fun _ => 1)
    (Sum.inr (.inl (i, x)))).bind (m := 0) fun r => by cases r <;> exact .pure _ 0).mono (by omega)

private theorem qb_qAGMWIdealBack (bq : AuthGMWBackQ 2) :
    OracleComp.IsQueryBounded (qAGMWIdealBack bq) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec AGMWIdealNetSpec) (cost := fun _ => 1)
    (Sum.inr (.inr bq))).bind (m := 0) fun r => by cases r <;> exact .pure _ 0).mono (by omega)

private theorem qb_agmwSimNet (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ) (sS : AGMWSimState) :
    OracleComp.IsQueryBounded (agmwSimNet c C q sS) 3 := by
  cases q with
  | initZero _ => dsimp only [agmwSimNet]; split_ifs <;> exact .pure _ 3
  | startWire _ _ _ | startOpen _ _ _ =>
    dsimp only [agmwSimNet]; split_ifs
    · exact .pure _ 3
    · exact ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => by
        split_ifs <;> exact .pure _ 0).mono (by omega)
    · exact .pure _ 3
  | finishAndShare i w =>
    dsimp only [agmwSimNet]; split_ifs
    · exact .pure _ 3
    · rcases (sS.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact .pure _ 3
      cases agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulAB w))).1 <;>
        cases agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulBA w))).1 <;>
        exact .pure _ 3
    · exact .pure _ 3
  | finalizeWire w op =>
    dsimp only [agmwSimNet]
    have hsub : OracleComp.IsQueryBounded (agmwSubmitCorruptVote C sS.hm w op) 1 := by
      dsimp only [agmwSubmitCorruptVote]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]
        exact ((qb_qAGMWIdealParty 0 _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
      · by_cases h1 : (1 : Fin 2) ∈ C
        · simp only [h0, h1, ↓reduceIte]
          exact ((qb_qAGMWIdealParty 1 _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
        · simp only [h0, h1, ↓reduceIte]; exact .pure _ 1
    split
    · exact .pure _ 3
    · by_cases hok : ((if (0 : Fin 2) ∈ C then true
            else agmwCanFinalizePure c 0 (sS.party 0) sS.hm w op) &&
          (if (1 : Fin 2) ∈ C then true
            else agmwCanFinalizePure c 1 (sS.party 1) sS.hm w op)) = true
      · simp only [ite_eq_left hok]
        exact (hsub.bind (m := 1) fun _ =>
          ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)).mono (by omega)
      · simp only [ite_eq_right hok]; exact .pure _ 3
  | sendOpen w r =>
    dsimp only [agmwSimNet]
    split
    · exact .pure _ 3
    · split
      · cases agmwExtractMulShare (sS.hm.stepInput (1 - r) (.queryMul (agmwMulPad w r))).1 with
        | none => exact .pure _ 3
        | some _ =>
          dsimp only; split
          · exact ((qb_qAGMWIdealParty r _).bind (m := 2) fun _ =>
              (qb_qAGMWIdealBack _).bind (m := 1) fun _ =>
                ((qb_qAGMWIdealParty r _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)).mono
              (by omega)
          · exact ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind (m := 0)
              fun _ => .pure _ 0).mono (by omega)
      · exact .pure _ 3
  | finalizeOpen w r =>
    dsimp only [agmwSimNet]
    split
    · exact .pure _ 3
    · split
      · cases agmwExtractMulShare (sS.hm.stepInput r (.queryMul (agmwMulPad w r))).1 <;>
          cases agmwExtractOpened (sS.hm.stepInput r (.queryOpen (agmwLinOpen w r))).1
        all_goals try exact .pure _ 3
        dsimp only
        by_cases hs : (1 - r) ∈ C <;> simp only [hs, ↓reduceIte]
        · exact ((qb_qAGMWIdealParty _ _).bind (m := 2) fun _ =>
            (OracleComp.IsCostBounded.pure () 0).bind (m := 2) fun _ =>
              ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)).mono
            (by omega)
        · exact ((OracleComp.IsCostBounded.pure () 0).bind (m := 1) fun _ =>
            ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)).mono
            (by omega)
      · exact .pure _ 3
  | abort =>
    dsimp only [agmwSimNet]; split_ifs
    · exact .pure _ 3
    · exact ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

/-- `authGMW2Sim cap κ C` makes at most `3` oracle or coin calls per activation. -/
theorem authGMW2Sim_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (authGMW2Sim cap κ C).IsBounded 3 := by
  refine ⟨.pure _ 3, fun q sS => ?_⟩
  rcases q with _ | q | _
  · exact .pure _ 3
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_agmwSimNet (cap κ) C q sS)
  · exact .pure _ 3

/-- `authGMW2Sim cap` has constant polynomial call budget `3`. -/
theorem authGMW2Sim_polyBounded (cap : ℕ → ℕ) : (authGMW2Sim cap).PolyBounded 3 := fun κ C => by
  have hev : (3 : Polynomial ℕ).eval κ = 3 := by simp
  rw [hev]
  exact authGMW2Sim_isBounded cap κ C

/-! ### Ideal-world step laws and simulation bridges -/

/-- Pure `fHComMul` backdoor equality when at least one party is corrupt. -/
private theorem agmw_stepBackdoor_eq_sim_of_ne_empty (q : HComMulBackdoor) (s : HComMulState)
    (hC : s.corrupt ≠ ∅) : s.stepBackdoor q = pure (agmwSimStepBackdoor q s) := by
  cases q with
  | hcomAnd _ => rfl
  | queryMul _ | abortMul _ _ =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor]; split_ifs <;> rfl
  | commitMulOut mId _ =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, agmwBank]
    by_cases hlt : mId < s.cap <;> simp only [hlt, ↓reduceIte]
    cases (s.mulSlots mId).req 0 <;> rcases (s.mulSlots mId).shares with _ | ⟨u, v⟩
    · rfl
    · rfl
    · rfl
    · exact (apply_ite (pure : _ → ProbComp _) _ _ _).symm
  | deliverMul mId i =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, agmwBank]
    by_cases hlt : mId < s.cap <;> simp only [hlt, ↓reduceIte]
    by_cases had : (!(s.mulSlots mId).aborted i && !(s.mulSlots mId).delivered i) = true
    · simp only [ite_eq_left had]
      cases (s.mulSlots mId).req 0 <;> rcases (s.mulSlots mId).shares with _ | ⟨u, v⟩
      · rfl
      · rfl
      · rfl
      · exact (apply_ite (pure : _ → ProbComp _) _ _ _).symm
    · simp only [ite_eq_right had]
  | computeMul mId _ =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, agmwBank]
    simp only [hC, ↓reduceIte]
    by_cases hlt : mId < s.cap
    · simp only [ite_eq_left hlt]
      by_cases hsh : (s.mulSlots mId).shares.isNone = true
      · simp only [ite_eq_left hsh]
        cases (s.mulSlots mId).req 0 with
        | none => rfl
        | some sp0 =>
          cases (s.mulSlots mId).req 1 with
          | none => rfl
          | some sp1 =>
            dsimp only
            by_cases hsp : sp0 = sp1
            · simp only [ite_eq_left hsp]
              cases (s.hcomAnd.hcom.bank 0).bits sp0.idA <;>
                cases (s.hcomAnd.hcom.bank 1).bits sp0.idB <;> rfl
            · simp only [ite_eq_right hsp]
      · simp only [ite_eq_right hsh]
    · simp only [ite_eq_right hlt]

/-- Closed evaluation of the ideal execution machine on a party-port input. -/
theorem closeEval_authGMW2Ideal_party (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : AuthGMWInput 2) (sS : AGMWSimState) (sF : AuthGMWState 2) :
    Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        (.inl (i, x))).run (sS, sF)) =
      if i ∈ C then PMF.pure (none, (sS, sF))
      else PMF.pure ((sF.onInput i x).1, (sS, (sF.onInput i x).2)) := by
  refine (closeEval_execMachine_ideal_inl (fAuthGMW 2 cap) (authGMW2Sim cap) κ C i x
    (sS, sF)).trans ?_
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceIte]
    change (PMF.pure (sF.onInput i x)).map (fun p => (p.1, (sS, p.2))) = _
    exact PMF.pure_map _ _

/-- Closed evaluation of the ideal execution machine on an adversary-routed party input. -/
theorem closeEval_authGMW2Ideal_routedParty (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : AuthGMWInput 2) (sS : AGMWSimState) (sF : AuthGMWState 2) :
    Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        (.inr (.inl (i, x)))).run (sS, sF)) =
      PMF.pure (.inl none, (sS, sF)) := by
  refine (closeEval_execMachine_ideal_inr (fAuthGMW 2 cap) (authGMW2Sim cap) κ C
    (.inl (i, x)) sS sF).trans ?_
  refine (congrArg (PMF.map _)
    (ProbOracleComp.runWith_pure (idealNetOracle (fAuthGMW 2 cap) C)
      ((.inl none : AGMWRealR), sS) sF)).trans (PMF.pure_map _ _)

/-- Closed evaluation of the ideal execution machine on a direct `fHComMul` subroutine query. -/
theorem closeEval_authGMW2Ideal_subNet (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComMulInput HComMulBackdoor)
    (sS : AGMWSimState) (sF : AuthGMWState 2) :
    Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        (.inr (.inr (.inr subQ)))).run (sS, sF)) =
      let res := routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ sS.hm
      PMF.pure (.inr (.inr res.1), ({ sS with hm := res.2 }, sF)) := by
  refine (closeEval_execMachine_ideal_inr (fAuthGMW 2 cap) (authGMW2Sim cap) κ C
    (.inr (.inr subQ)) sS sF).trans ?_
  let res := routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ sS.hm
  refine (congrArg (PMF.map _)
    (ProbOracleComp.runWith_pure (idealNetOracle (fAuthGMW 2 cap) C)
      ((.inr (.inr res.1) : AGMWRealR), { sS with hm := res.2 }) sF)).trans (PMF.pure_map _ _)

/-- Evaluate a simulator `AGMWIdealNetSpec` program against `fAuthGMW 2` for a given `sF`. -/
noncomputable def agmwSimRun (cap : ℕ → ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp AGMWIdealNetSpec α) (sF : AuthGMWState 2) :
    PMF (α × AuthGMWState 2) :=
  ProbOracleComp.runWith (idealNetOracle (fAuthGMW 2 cap) C) prog sF

theorem agmwSimRun_pure (cap : ℕ → ℕ) (C : Finset (Fin 2)) {α : Type} (a : α)
    (sF : AuthGMWState 2) : agmwSimRun cap C (pure a) sF = PMF.pure (a, sF) :=
  ProbOracleComp.runWith_pure _ a sF

theorem agmwSimRun_bind (cap : ℕ → ℕ) (C : Finset (Fin 2)) {α β : Type}
    (p : ProbOracleComp AGMWIdealNetSpec α) (k : α → ProbOracleComp AGMWIdealNetSpec β)
    (sF : AuthGMWState 2) :
    agmwSimRun cap C (p >>= k) sF =
      (agmwSimRun cap C p sF).bind fun y => agmwSimRun cap C (k y.1) y.2 :=
  ProbOracleComp.runWith_bind _ p k sF

theorem agmwSimRun_sample (cap : ℕ → ℕ) (C : Finset (Fin 2)) {α : Type}
    (p : ProbComp α) (sF : AuthGMWState 2) :
    agmwSimRun cap C (ProbOracleComp.sample p) sF = p.eval.map fun a => (a, sF) :=
  ProbOracleComp.runWith_sample _ p sF

theorem agmwSimRun_party_mem (cap : ℕ → ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (x : AuthGMWInput 2) (sF : AuthGMWState 2) :
    agmwSimRun cap C (qAGMWIdealParty i x) sF = PMF.pure (sF.onInput i x) := by
  dsimp only [agmwSimRun, qAGMWIdealParty, queryNet]
  refine (ProbOracleComp.runWith_bind (idealNetOracle (fAuthGMW 2 cap) C) _ _ sF).trans ?_
  have hq : ProbOracleComp.runWith (idealNetOracle (fAuthGMW 2 cap) C)
      (ProbOracleComp.query (.inl (i, x))) sF =
      PMF.pure (Sum.inl (sF.onInput i x).1, (sF.onInput i x).2) := by
    refine (ProbOracleComp.runWith_query _ _ sF).trans ?_
    refine (idealNetOracle_inl (fAuthGMW 2 cap) C i x sF).trans ?_
    simp only [hi, ↓reduceIte]
    exact PMF.pure_map _ _
  refine (congrFun (congrArg PMF.bind hq) _).trans ?_
  refine (PMF.pure_bind _ _).trans ?_
  exact ProbOracleComp.runWith_pure _ _ _

theorem agmwSimRun_back (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (bq : AuthGMWBackQ 2) (sF : AuthGMWState 2) :
    agmwSimRun cap C (qAGMWIdealBack bq) sF = PMF.pure (sF.onBackdoor bq) := by
  dsimp only [agmwSimRun, qAGMWIdealBack, queryNet]
  refine (ProbOracleComp.runWith_bind (idealNetOracle (fAuthGMW 2 cap) C) _ _ sF).trans ?_
  have hq : ProbOracleComp.runWith (idealNetOracle (fAuthGMW 2 cap) C)
      (ProbOracleComp.query (.inr bq)) sF =
      PMF.pure (Sum.inr (sF.onBackdoor bq).1, (sF.onBackdoor bq).2) := by
    refine (ProbOracleComp.runWith_query _ _ sF).trans ?_
    refine (idealNetOracle_inr (fAuthGMW 2 cap) C bq sF).trans ?_
    exact PMF.pure_map _ _
  refine (congrFun (congrArg PMF.bind hq) _).trans ?_
  refine (PMF.pure_bind _ _).trans ?_
  exact ProbOracleComp.runWith_pure _ _ _

/-- Closed evaluation of the ideal execution machine on an outer-network query `q : AGMWNetQ`. -/
theorem closeEval_authGMW2Ideal_net (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : AGMWNetQ) (sS : AGMWSimState) (sF : AuthGMWState 2) :
    Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        (.inr (.inr (.inl q)))).run (sS, sF)) =
      (agmwSimRun cap C (agmwSimNet (cap κ) C q sS) sF).map
        fun y => (.inr (.inl .ack), y) := by
  refine (closeEval_execMachine_ideal_inr (fAuthGMW 2 cap) (authGMW2Sim cap) κ C
    (.inr (.inl q)) sS sF).trans ?_
  refine (congrArg (PMF.map _)
    (ProbOracleComp.runWith_map (idealNetOracle (fAuthGMW 2 cap) C)
      (fun sS' => ((.inr (.inl .ack) : AGMWRealR), sS'))
      (agmwSimNet (cap κ) C q sS) sF)).trans ?_
  exact PMF.map_comp _ _ _

/-- Closed evaluation of the real execution machine on a routed `fHComMul` party input. -/
theorem closeEval_authGMW2Real_subNet_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComMulInput) (st : Fin 2 → AGMWPartyState) (hm : HComMulState) :
    Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle
        (.inr (.inr (.inr (.inl (i, x)))))).run (st, hm)) =
      if i ∈ C then
        PMF.pure (.inr (.inr (.inl (hm.stepInput i x).1)), (st, (hm.stepInput i x).2))
      else PMF.pure (.inr (.inr (.inl none)), (st, hm)) := by
  refine (closeEval_authGMW2Real_subNet cap κ C (.inl (i, x)) st hm).trans ?_
  have hIn : ((fHComMul (authGMW2MulCap cap)).onInput i x).run hm =
      pure (hm.stepInput i x) := rfl
  have hr : ((fHComMul (authGMW2MulCap cap)).routedStep C (.inl (i, x))).run hm =
      if i ∈ C then pure (.inl (hm.stepInput i x).1, (hm.stepInput i x).2)
      else pure (.inl none, hm) := by
    by_cases hi : i ∈ C
    · simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]
      exact (StateT.run_map Sum.inl ((fHComMul (authGMW2MulCap cap)).onInput i x) hm).trans
        ((congrArg (Functor.map _) hIn).trans (map_pure _ _))
    · simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]; rfl
  refine (congrArg (fun p : ProbComp _ => p.eval.map _) hr).trans ?_
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;>
    exact (congrArg (PMF.map _) (ProbComp.eval_pure _)).trans (PMF.pure_map _ _)

/-- Closed evaluation of the real execution machine on a direct `fHComMul` backdoor query. -/
theorem closeEval_authGMW2Real_subNet_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : HComMulBackdoor) (st : Fin 2 → AGMWPartyState) (hm : HComMulState) :
    Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle
        (.inr (.inr (.inr (.inr bq))))).run (st, hm)) =
      (hm.stepBackdoor bq).eval.map fun p => (.inr (.inr (.inr p.1)), (st, p.2)) := by
  refine (closeEval_authGMW2Real_subNet cap κ C (.inr bq) st hm).trans ?_
  have hr : (((fHComMul (authGMW2MulCap cap)).routedStep C (.inr bq)).run hm).eval =
      (hm.stepBackdoor bq).eval.map fun p => (Sum.inr p.1, p.2) := by
    simp only [IdealFunctionality.routedStep, routeNet]
    exact (congrArg ProbComp.eval
      (StateT.run_map Sum.inr ((fHComMul (authGMW2MulCap cap)).onBackdoor bq) hm)).trans
      (ProbComp.eval_map _ _)
  exact (congrArg (PMF.map _) hr).trans (PMF.map_comp _ _ _)

/-- When `hm.corrupt ≠ ∅`, a direct `fHComMul` subroutine query evaluates deterministically via
`routedPure` and `agmwSimStepBackdoor`. -/
theorem closeEval_authGMW2Real_subNet_of_ne_empty (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComMulInput HComMulBackdoor)
    (st : Fin 2 → AGMWPartyState) (hm : HComMulState) (hC : hm.corrupt ≠ ∅) :
    Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle
        (.inr (.inr (.inr subQ)))).run (st, hm)) =
      let res := routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ hm
      PMF.pure (.inr (.inr res.1), (st, res.2)) := by
  rcases subQ with ⟨i, x⟩ | bq
  · refine (closeEval_authGMW2Real_subNet_inl cap κ C i x st hm).trans ?_
    by_cases hi : i ∈ C <;> simp only [routedPure_inl, hi, ↓reduceIte] <;> rfl
  · refine (closeEval_authGMW2Real_subNet_inr cap κ C bq st hm).trans ?_
    dsimp only [routedPure]
    rw [agmw_stepBackdoor_eq_sim_of_ne_empty bq hm hC, ProbComp.eval_pure, PMF.pure_map]
    rfl

private theorem closeEval_runFrom_fst_of_det_rel {ιE α : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (R : M₁.State → M₂.State → Prop)
    (hstep : ∀ q s₁ s₂, R s₁ s₂ →
      ∃ r s₁' s₂',
        Machine.closeEval ((M₁.handle q).run s₁) = PMF.pure (r, s₁') ∧
        Machine.closeEval ((M₂.handle q).run s₂) = PMF.pure (r, s₂') ∧
        R s₁' s₂')
    (prog : ProbOracleComp E α) :
    ∀ s₁ s₂, R s₁ s₂ →
      (Machine.closeEval (M₁.runFrom prog s₁)).map Prod.fst =
        (Machine.closeEval (M₂.runFrom prog s₂)).map Prod.fst := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro s₁ s₂ _
    change (PMF.pure (a, s₁)).map Prod.fst = (PMF.pure (a, s₂)).map Prod.fst
    rw [PMF.pure_map, PMF.pure_map]
  | query_bind q cont ih =>
    intro s₁ s₂ hR
    simp only [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, Machine.runFrom_call,
      Machine.closeEval_bind, PMF.map_bind]
    rcases q with k | e
    · simp only [Machine.closeEval_handler_coin M₁, Machine.closeEval_handler_coin M₂,
        PMF.bind_bind, PMF.pure_bind]
      exact congrArg _ (funext fun x => ih x s₁ s₂ hR)
    · obtain ⟨r, s₁', s₂', h1, h2, hR'⟩ := hstep e s₁ s₂ hR
      change (Machine.closeEval ((M₁.handle e).run s₁)).bind _ =
        (Machine.closeEval ((M₂.handle e).run s₂)).bind _
      rw [h1, h2, PMF.pure_bind, PMF.pure_bind]
      exact ih r s₁' s₂' hR'

/-- Exact output-distribution equality for two closed machines with deterministic initial states
linked by a deterministic single-step bisimulation relation `R` (used for the corrupted-party
regimes where `fHComMul` and `authGMW2Sim` are pure). -/
theorem agmw_eval_run_eq_of_det_rel {ιE α : Type} {E : ιE → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) (s₁₀ : M₁.State) (s₂₀ : M₂.State)
    (R : M₁.State → M₂.State → Prop)
    (hinit₁ : M₁.init.eval = PMF.pure s₁₀)
    (hinit₂ : M₂.init.eval = PMF.pure s₂₀)
    (hR0 : R s₁₀ s₂₀)
    (hstep : ∀ q s₁ s₂, R s₁ s₂ →
      ∃ r s₁' s₂',
        Machine.closeEval ((M₁.handle q).run s₁) = PMF.pure (r, s₁') ∧
        Machine.closeEval ((M₂.handle q).run s₂) = PMF.pure (r, s₂') ∧
        R s₁' s₂')
    (prog : ProbOracleComp E α) :
    (M₁.run prog).eval = (M₂.run prog).eval := by
  rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval, hinit₁, hinit₂,
    PMF.pure_bind, PMF.pure_bind]
  exact closeEval_runFrom_fst_of_det_rel M₁ M₂ R hstep prog s₁₀ s₂₀ hR0

/-! ### Shared `HComMulState` public-equivalence and query lemmas -/

/-- Two directional `HComState` banks agree on all public metadata and commitment occupancy. -/
structure AGMWBankPubEq (b₁ b₂ : HComState) : Prop where
  /-- Equal slot capacities. -/
  cap_eq : b₁.cap = b₂.cap
  /-- Equal commitment occupancy at every slot. -/
  bits_isSome : ∀ id, (b₁.bits id).isSome = (b₂.bits id).isSome
  /-- Equal delivered-commitment flags. -/
  comDeliv_eq : b₁.comDelivered = b₂.comDelivered
  /-- Equal opened linear-combination tables. -/
  opened_eq : b₁.opened = b₂.opened
  /-- Equal delivered-opening flags. -/
  openDeliv_eq : b₁.openDelivered = b₂.openDelivered
  /-- Equal sticky abort flags. -/
  aborted_eq : b₁.aborted = b₂.aborted

/-- Two `HComMulState`s agree on all public metadata, commitment occupancy, openings, AND slots,
and multiplication-slot metadata. -/
structure AGMWMulPubEq (s₁ s₂ : HComMulState) : Prop where
  /-- Equal static corruption sets. -/
  corrupt_eq : s₁.corrupt = s₂.corrupt
  /-- Public equivalence of both directional banks. -/
  bank_eq : ∀ i, AGMWBankPubEq (agmwBank s₁ i) (agmwBank s₂ i)
  /-- Equal AND-proof slot tables. -/
  and_eq : s₁.hcomAnd.andSlots = s₂.hcomAnd.andSlots
  /-- Equal multiplication requests. -/
  mul_req : ∀ mId, (s₁.mulSlots mId).req = (s₂.mulSlots mId).req
  /-- Equal multiplication computed flags. -/
  mul_isSome : ∀ mId, (s₁.mulSlots mId).shares.isSome = (s₂.mulSlots mId).shares.isSome
  /-- Equal `outCommitted` flags. -/
  mul_out : ∀ mId, (s₁.mulSlots mId).outCommitted = (s₂.mulSlots mId).outCommitted
  /-- Equal `delivered` flags. -/
  mul_deliv : ∀ mId, (s₁.mulSlots mId).delivered = (s₂.mulSlots mId).delivered
  /-- Equal `aborted` flags. -/
  mul_abort : ∀ mId, (s₁.mulSlots mId).aborted = (s₂.mulSlots mId).aborted

theorem AGMWBankPubEq.refl (b : HComState) : AGMWBankPubEq b b :=
  ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

theorem AGMWBankPubEq.stepBackdoor {b₁ b₂ : HComState} (h : AGMWBankPubEq b₁ b₂)
    (cmd : HComBackdoor) :
    (b₁.stepBackdoor cmd).1 = (b₂.stepBackdoor cmd).1 ∧
      AGMWBankPubEq (b₁.stepBackdoor cmd).2 (b₂.stepBackdoor cmd).2 := by
  cases cmd with
  | queryCommit id =>
    exact ⟨by simp [HComState.stepBackdoor, h.bits_isSome id, h.aborted_eq], h⟩
  | queryOpen ids =>
    exact ⟨by simp [HComState.stepBackdoor, h.opened_eq, h.aborted_eq], h⟩
  | deliverCommit id =>
    dsimp only [HComState.stepBackdoor]
    rw [h.aborted_eq, h.bits_isSome id]
    split_ifs
    · exact ⟨rfl, h.cap_eq, h.bits_isSome, by dsimp; rw [h.comDeliv_eq], h.opened_eq,
        h.openDeliv_eq, rfl⟩
    · exact ⟨rfl, h⟩
  | deliverOpen ids =>
    dsimp only [HComState.stepBackdoor]
    rw [h.aborted_eq, h.opened_eq]
    split_ifs
    · exact ⟨rfl, h.cap_eq, h.bits_isSome, h.comDeliv_eq, rfl, by dsimp; rw [h.openDeliv_eq], rfl⟩
    · exact ⟨rfl, h⟩
  | abort =>
    exact ⟨rfl, h.cap_eq, h.bits_isSome, h.comDeliv_eq, h.opened_eq, h.openDeliv_eq, rfl⟩

theorem AGMWMulPubEq.cap_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂) :
    s₁.cap = s₂.cap := (h.bank_eq 0).cap_eq

theorem AGMWMulPubEq.queryCommit_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (id : ℕ) :
    (s₁.stepInput i (.queryCommit id)).1 = (s₂.stepInput i (.queryCommit id)).1 := by
  have hb := h.bank_eq (1 - i)
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver]
  simp only [agmwBank] at hb
  rw [h.cap_eq, hb.comDeliv_eq, hb.aborted_eq]
  split_ifs <;> rfl

theorem AGMWMulPubEq.queryOpen_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (ids : List ℕ) :
    (s₁.stepInput i (.queryOpen ids)).1 = (s₂.stepInput i (.queryOpen ids)).1 := by
  have hb := h.bank_eq (1 - i)
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver]
  simp only [agmwBank] at hb
  rw [h.cap_eq, hb.openDeliv_eq, hb.opened_eq, hb.aborted_eq]
  split_ifs <;> rfl

theorem AGMWMulPubEq.queryAnd_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (idA idB idD : ℕ) :
    (s₁.stepInput i (.queryAnd idA idB idD)).1 = (s₂.stepInput i (.queryAnd idA idB idD)).1 := by
  have hb := h.bank_eq (1 - i)
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
  simp only [agmwBank] at hb
  rw [h.cap_eq, h.and_eq, hb.aborted_eq]
  cases s₂.hcomAnd.andSlots (1 - i) idD <;> dsimp only <;> split_ifs <;> rfl

theorem AGMWMulPubEq.checkPeer_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) :
    agmwCheckPeerPure i s₁ w op = agmwCheckPeerPure i s₂ w op := by
  dsimp only [agmwCheckPeerPure]
  rcases agmwAsAnd op with _ | ⟨w₁, w₂⟩
  · rcases agmwGateOpen (1 - i) w op with _ | ⟨ids, exp⟩
    · dsimp only; rw [h.queryCommit_eq]
    · dsimp only; rw [h.queryOpen_eq]
  · dsimp only; rw [h.queryAnd_eq, h.queryOpen_eq]

theorem AGMWMulPubEq.extractMulShare_isSome {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (mId : ℕ) :
    (agmwExtractMulShare (s₁.stepInput i (.queryMul mId)).1).isSome =
      (agmwExtractMulShare (s₂.stepInput i (.queryMul mId)).1).isSome := by
  dsimp only [HComMulState.stepInput]
  rw [h.cap_eq, h.mul_deliv mId, h.mul_abort mId]
  have hs := h.mul_isSome mId
  by_cases hlt : mId < s₂.cap <;> simp only [hlt, ↓reduceIte]
  by_cases hd : (s₂.mulSlots mId).delivered i = true <;> simp only [hd, ↓reduceIte]
  · rcases h1 : (s₁.mulSlots mId).shares with _ | ⟨_, _⟩ <;>
      rcases h2 : (s₂.mulSlots mId).shares with _ | ⟨_, _⟩ <;>
      simp_all [agmwExtractMulShare]
  · by_cases ha : (s₂.mulSlots mId).aborted i = true <;> simp [ha]

theorem agmw_stepInput_commit_eq {hm : HComMulState} {i : Fin 2} {id : ℕ} {b : Bool}
    (hlt : id < (agmwBank hm i).cap) (hnone : (agmwBank hm i).bits id = none) :
    (hm.stepInput i (.commit id b)).2 = hm.setBankBit i id b := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, HComMulState.setBankBit]
  simp only [agmwBank] at hlt hnone
  simp [hlt, hnone]

theorem agmw_stepInput_openLin_eq {hm : HComMulState} {i : Fin 2} {ids : List ℕ}
    (hall : (agmwBank hm i).allCommitted ids = true) :
    (hm.stepInput i (.openLin ids)).2 =
      agmwSetBankOpened hm i ids (xorBits (agmwBank hm i).bits ids) := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, agmwSetBankOpened]
  simp only [agmwBank] at hall ⊢
  simp [hall]

theorem agmw_stepInput_proveAnd_eq {hm : HComMulState} {i : Fin 2} {idA idB idD : ℕ}
    (hh : bitsAndHolds (agmwBank hm i).bits idA idB idD = true) :
    (hm.stepInput i (.proveAnd idA idB idD)).2 = agmwSimProveAnd i idA idB idD hm := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HComAndState.andHolds, agmwSimProveAnd]
  simp only [agmwBank] at hh
  simp only [hh, Bool.and_true, decide_eq_true_eq]
  split_ifs <;> rfl

theorem agmw_stepInput_reqMul_eq {hm : HComMulState} {i : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hmId : mId < hm.cap) (hsp : sp.inBounds hm.cap = true)
    (hnone : (hm.mulSlots mId).req i = none) :
    (hm.stepInput i (.reqMul mId sp)).2 =
      hm.setMul mId
        { hm.mulSlots mId with req := Function.update (hm.mulSlots mId).req i (some sp) } := by
  dsimp only [HComMulState.stepInput]
  simp [hmId, hsp, hnone]

theorem agmw_extractMulShare_some {hm : HComMulState} {i : Fin 2} {mId : ℕ} {b : Bool}
    (h : agmwExtractMulShare (hm.stepInput i (.queryMul mId)).1 = some b) :
    mId < hm.cap ∧ (hm.mulSlots mId).delivered i = true ∧
      ∃ uv, (hm.mulSlots mId).shares = some uv ∧ agmwPickShare i uv = b := by
  dsimp only [HComMulState.stepInput] at h
  by_cases hlt : mId < hm.cap
  · simp only [hlt, ↓reduceIte] at h
    by_cases hd : (hm.mulSlots mId).delivered i = true
    · simp only [hd, ↓reduceIte] at h
      rcases hs : (hm.mulSlots mId).shares with _ | ⟨u, v⟩
      · simp [hs, agmwExtractMulShare] at h
      · simp only [hs, agmwExtractMulShare, Option.some.injEq] at h
        exact ⟨hlt, hd, (u, v), rfl, h⟩
    · simp only [ite_eq_right hd] at h
      split_ifs at h <;> simp [agmwExtractMulShare] at h
  · simp [hlt, agmwExtractMulShare] at h

theorem agmw_extractOpened_some {hm : HComMulState} {i : Fin 2} {ids : List ℕ} {d : Bool}
    (h : agmwExtractOpened (hm.stepInput i (.queryOpen ids)).1 = some d) :
    (agmwBank hm (1 - i)).openDelivered ids = true ∧
      (agmwBank hm (1 - i)).opened ids = some d := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver] at h
  by_cases hlt : ids.all (· < hm.cap) = true
  · simp only [hlt, ↓reduceIte] at h
    by_cases hd : (hm.hcomAnd.hcom.bank (1 - i)).openDelivered ids = true
    · simp only [hd, ↓reduceIte] at h
      cases ho : (hm.hcomAnd.hcom.bank (1 - i)).opened ids with
      | none => simp [ho, agmwExtractOpened] at h
      | some v =>
        simp only [ho, Option.map_some, HComOutput.toAnd, HComAndOutput.toMul, agmwExtractOpened,
          Option.some.injEq] at h
        exact ⟨hd, by simpa [agmwBank, h] using ho⟩
    · simp only [ite_eq_right hd] at h
      split_ifs at h <;> simp [agmwExtractOpened, HComOutput.toAnd, HComAndOutput.toMul] at h
  · simp [hlt, agmwExtractOpened] at h

theorem agmw_queryCommit_some {hm : HComMulState} {i : Fin 2} {id : ℕ}
    (h : (hm.stepInput i (.queryCommit id)).1 = some (.committed id)) :
    (agmwBank hm (1 - i)).comDelivered id = true := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver] at h
  by_cases hlt : id < hm.cap
  · simp only [hlt, ↓reduceIte] at h
    by_cases hd : (hm.hcomAnd.hcom.bank (1 - i)).comDelivered id = true
    · exact hd
    · simp only [ite_eq_right hd] at h
      split_ifs at h <;> simp [HComOutput.toAnd, HComAndOutput.toMul] at h
  · simp [hlt] at h

theorem agmw_queryAnd_some {hm : HComMulState} {i : Fin 2} {idA idB idD : ℕ}
    (h : (hm.stepInput i (.queryAnd idA idB idD)).1 =
      some (.andVerified (1 - i) idA idB idD)) :
    hm.hcomAnd.andSlots (1 - i) idD = .verified idA idB := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput] at h
  by_cases hlt : (decide (idA < hm.cap) && decide (idB < hm.cap) && decide (idD < hm.cap)) = true
  · simp only [hlt, ↓reduceIte] at h
    cases ha : hm.hcomAnd.andSlots (1 - i) idD with
    | verified a b =>
      simp only [ha] at h
      by_cases hab : (decide (a = idA) && decide (b = idB)) = true
      · obtain ⟨rfl, rfl⟩ := by simpa using hab
        rfl
      · simp only [ite_eq_right hab] at h
        split_ifs at h <;> simp [HComAndOutput.toMul] at h
    | aborted => simp [ha, HComAndOutput.toMul] at h
    | idle | pending _ _ =>
      simp only [ha] at h; split_ifs at h <;> simp [HComAndOutput.toMul] at h
  · simp [hlt] at h

theorem agmw_fin2_sub_sub (i : Fin 2) : 1 - (1 - i) = i := by fin_cases i <;> rfl

theorem agmw_fin2_sub_ne (i : Fin 2) : 1 - i ≠ i := by fin_cases i <;> decide

theorem agmw_fin2_eq_or_sub (i k : Fin 2) : k = i ∨ k = 1 - i := by
  fin_cases i <;> fin_cases k <;> simp

theorem agmw_upd_field {α β : Type} {f : Fin 2 → α} {i : Fin 2} {a : α} (g : α → β)
    (h : g a = g (f i)) (k : Fin 2) : g (Function.update f i a k) = g (f k) := by
  by_cases hk : k = i <;> simp [hk, h]

theorem agmw_bank_simProveAnd (hm : HComMulState) (i k : Fin 2) (a b d : ℕ) :
    agmwBank (agmwSimProveAnd i a b d hm) k = agmwBank hm k := by
  dsimp only [agmwSimProveAnd]; split <;> rfl

theorem agmw_mul_simProveAnd (hm : HComMulState) (i : Fin 2) (a b d : ℕ) :
    (agmwSimProveAnd i a b d hm).mulSlots = hm.mulSlots := by
  dsimp only [agmwSimProveAnd]; split <;> rfl

theorem agmw_corrupt_simProveAnd (hm : HComMulState) (i : Fin 2) (a b d : ℕ) :
    (agmwSimProveAnd i a b d hm).corrupt = hm.corrupt := by
  dsimp only [agmwSimProveAnd]; split <;> rfl

theorem agmw_hcom_stepBackdoor_bits (b : HComState) (cmd : HComBackdoor) :
    (b.stepBackdoor cmd).2.bits = b.bits ∧ (b.stepBackdoor cmd).2.cap = b.cap ∧
      (b.stepBackdoor cmd).2.opened = b.opened := by
  cases cmd with
  | deliverCommit _ | deliverOpen _ =>
    dsimp only [HComState.stepBackdoor]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem agmw_hcomAnd_stepBackdoor_bits (s : HComAndState) (bq : HComAndBackdoor) (k : Fin 2) :
    ((s.stepBackdoor bq).2.hcom.bank k).bits = (s.hcom.bank k).bits ∧
      ((s.stepBackdoor bq).2.hcom.bank k).cap = (s.hcom.bank k).cap ∧
      ((s.stepBackdoor bq).2.hcom.bank k).opened = (s.hcom.bank k).opened := by
  cases bq with
  | hcom q =>
    dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor]
    by_cases hk : k = q.sender
    · subst hk; simpa using agmw_hcom_stepBackdoor_bits (s.hcom.bank q.sender) q.cmd
    · simp [hk]
  | queryAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots sender idD <;> exact ⟨rfl, rfl, rfl⟩
  | deliverAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots sender idD <;> dsimp only <;> split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | abortAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots sender idD <;> exact ⟨rfl, rfl, rfl⟩

theorem agmw_localShare_congr {i : Fin 2} {iv : ℕ → Option Bool} {sh₁ sh₂ : ℕ → Bool}
    {w : ℕ} {op : AuthGMWWireOp 2} (hd : ∀ u ∈ op.deps, sh₁ u = sh₂ u) :
    agmwLocalShare i iv sh₁ w op = agmwLocalShare i iv sh₂ w op := by
  cases op with
  | input _ => rfl
  | gate g =>
    cases g with
    | const _ | and _ _ => rfl
    | not w₁ => simp [agmwLocalShare, hd w₁ (by simp [AuthGMWWireOp.deps])]
    | xor w₁ w₂ =>
      simp [agmwLocalShare, hd w₁ (by simp [AuthGMWWireOp.deps]),
        hd w₂ (by simp [AuthGMWWireOp.deps])]

/-! ### Both-corrupt exact simulation (`0 ∈ C ∧ 1 ∈ C`) -/

private theorem agmw_mem_of_both {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (h1 : (1 : Fin 2) ∈ C) (i : Fin 2) : i ∈ C := by
  fin_cases i <;> assumption

private theorem agmw_stepInput_corrupt (i : Fin 2) (x : HComMulInput) (hm : HComMulState) :
    (hm.stepInput i x).2.corrupt = hm.corrupt := by
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ => rfl
  | queryCommit id => rw [agmw_stepInput_queryCommit_snd]
  | queryOpen ids => rw [agmw_stepInput_queryOpen_snd]
  | queryAnd a b d => rw [agmw_stepInput_queryAnd_snd]
  | queryMul mId => rw [agmw_stepInput_queryMul_snd]
  | reqMul _ _ => dsimp only [HComMulState.stepInput]; split <;> rfl

private theorem agmw_simStepBackdoor_corrupt (q : HComMulBackdoor) (hm : HComMulState) :
    (agmwSimStepBackdoor q hm).2.corrupt = hm.corrupt := by
  cases q with
  | hcomAnd _ => rfl
  | queryMul _ | abortMul _ _ =>
    dsimp only [agmwSimStepBackdoor]; split_ifs <;> rfl
  | commitMulOut mId _ | deliverMul mId _ =>
    dsimp only [agmwSimStepBackdoor]
    repeat' (first | rfl | split)
  | computeMul mId _ =>
    dsimp only [agmwSimStepBackdoor]
    repeat' (first | rfl | split)

/-- Exact zero-error simulation of `authGMW2Protocol cap` when both parties are corrupted
(`0 ∈ C ∧ 1 ∈ C`). -/
theorem eval_exec_authGMW2_bothCorrupt (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR) (z : List Bool) :
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) C Z κ z).eval := by
  have hall := agmw_mem_of_both h0 h1
  have hne : C ≠ ∅ := Finset.ne_empty_of_mem h0
  rw [exec_dummyAdversary, exec]
  refine agmw_eval_run_eq_of_det_rel
    (corruptRouter C (authGMW2Protocol cap κ C))
    (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C)
    ((fun _ => {}), HComMulState.init (6 * cap κ + 1) C)
    (AGMWSimState.init (cap κ) C, { cap := cap κ })
    (fun (sR : AGMWRealState) (sI : AGMWIdealState) => sR.2 = sI.1.hm ∧ sR.2.corrupt = C)
    rfl rfl ⟨rfl, rfl⟩ ?_ (Z κ z)
  intro q (sR : AGMWRealState) (sI : AGMWIdealState)
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | subQ <;> rcases sR with ⟨st, hm⟩ <;>
    rcases sI with ⟨sS, sF⟩ <;> rintro ⟨hhm, hcor⟩
  · refine ⟨none, (st, hm), (sS, sF), ?_, ?_, hhm, hcor⟩
    · exact (closeEval_authGMW2Real_party cap κ C i x st hm).trans
        (by simp only [hall i, ↓reduceIte]; rfl)
    · exact (closeEval_authGMW2Ideal_party cap κ C i x sS sF).trans
        (by simp only [hall i, ↓reduceIte]; rfl)
  · exact ⟨.inl none, (st, hm), (sS, sF), closeEval_authGMW2Real_routedParty ..,
      closeEval_authGMW2Ideal_routedParty .., hhm, hcor⟩
  · have hR : agmwRealNetStep (cap κ) C q st hm = (st, hm) := by
      cases q with
      | finalizeWire _ _ =>
        simp only [agmwRealNetStep, h0, h1, ↓reduceIte, Bool.and_self, Prod.mk.injEq, and_true]
        funext i; simp [agmwSetReady, hall i]
      | abort =>
        simp only [agmwRealNetStep, Prod.mk.injEq, and_true]
        funext i; simp [agmwSetAbort, hall i]
      | _ => simp [agmwRealNetStep, hall]
    have hS : agmwSimNet (cap κ) C q sS = pure sS := by
      cases q <;> simp [agmwSimNet, hall]
    refine ⟨.inr (.inl .ack), (st, hm), (sS, sF), ?_, ?_, hhm, hcor⟩
    · exact (closeEval_authGMW2Real_net cap κ C q st hm).trans (by rw [hR]; rfl)
    · exact (closeEval_authGMW2Ideal_net cap κ C q sS sF).trans
        (by rw [hS, agmwSimRun_pure, PMF.pure_map]; rfl)
  · dsimp only at hhm hcor
    subst hhm
    let res := routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ sS.hm
    have hcor' : res.2.corrupt = C := by
      rcases subQ with ⟨i, x⟩ | bq
      · simp only [res, routedPure_inl, hall i, ↓reduceIte, agmw_stepInput_corrupt, hcor]
      · simp only [res, routedPure_inr, agmw_simStepBackdoor_corrupt, hcor]
    refine ⟨.inr (.inr res.1), (st, res.2), ({ sS with hm := res.2 }, sF), ?_,
      closeEval_authGMW2Ideal_subNet .., rfl, hcor'⟩
    exact closeEval_authGMW2Real_subNet_of_ne_empty cap κ C subQ st sS.hm (hcor ▸ hne)

end Cslib.Crypto.Protocols.UC
