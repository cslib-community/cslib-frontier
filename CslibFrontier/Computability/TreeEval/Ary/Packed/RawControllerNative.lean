/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerEncoding
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Native local computation of the uniform raw controller

All counters and arithmetic parameters are binary and runtime values. The bank updates use the
streamed checked native operations. Gate points use cyclic bank slices, so zero register width
never materializes a list of fan-in-many empty registers. The executable padding guard rejects
malformed storage before requesting data or transforming the bank.

## Main results

* `need_inSpace`: construct one request in native linear space.
* `step_inSpace`: apply one returned reply and retain the runtime parameter header.
* `halted_inSpace`: test completion or reject malformed storage.
* `point_getD`, `length_point`: the cyclic slices contain exactly the designated child registers.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.RawController

open Turing MultiTapeTM ComputableInSpace Reader

/-- An external node or gate-vector reply. -/
abbrev encReply : Reply ↪ List Bool := encProd encNat (encList encNat)

/-- Request tag, path, child-register point and first output chunk. -/
abbrev encNeed : Need ↪ List Bool :=
  encProd encNat (encProd (encList encNat) (encProd (encList encNat) encNat))

/-- Runtime parameters and state, together with one returned reply. -/
abbrev encStepArgs : ((Params × State) × Reply) ↪ List Bool :=
  encProd encFullState encReply

/-- The bank point is computed with binary slicing counters and linear retained output. -/
theorem point_inSpace :
    ComputableInSpace (fun q : (ℕ × ℕ × ℕ) × List ℕ =>
      point q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd encNat3 (encList encNat)) (encList encNat)
      (fun q => (encProd encNat3 (encList encNat) q).length) := by
  space [point]

/-- Runtime binary parameters `(p, d, r)` for the raw packed controller. -/
private structure RawParams where
  /-- Modulus `p` (binary `encNat`). -/
  p : ℕ
  /-- Fan-in `d` (binary `encNat`). -/
  d : ℕ
  /-- Register width `r` (binary `encNat`). -/
  r : ℕ

/-- Bit-for-bit encoding of `RawParams` matching `encParams`: framed binary `p`, framed binary
`d`, then binary `r`. -/
private enc_structure encRawParams : RawParams where
  p : encNat,
  d : encNat,
  r : encNat

/-- Continuation frame `(round, child, undo, coeff, target)` for the raw packed controller. -/
private structure RawFrame where
  /-- Current interpolation round index (binary `encNat`). -/
  round : ℕ
  /-- Current child slot index (binary `encNat`). -/
  child : ℕ
  /-- Whether this frame is in its undo phase (`encBool`). -/
  undo : Bool
  /-- Accumulated coefficient (binary `encNat`). -/
  coeff : ℕ
  /-- Target register slot index (binary `encNat`). -/
  target : ℕ

/-- Bit-for-bit encoding of `RawFrame` matching `encFrame`: framed binary `round`, framed binary
`child`, framed `encBool` `undo`, framed binary `coeff`, then binary `target`. -/
private enc_structure encRawFrame : RawFrame where
  round : encNat,
  child : encNat,
  undo : encBool,
  coeff : encNat,
  target : encNat

private def RawFrame.ofTuple : Frame → RawFrame
  | (round, child, undo, coeff, target) => ⟨round, child, undo, coeff, target⟩

private def RawFrame.toTuple (fr : RawFrame) : Frame :=
  (fr.round, fr.child, fr.undo, fr.coeff, fr.target)

private theorem encList_encRawFrame_map (st : List Frame) :
    encList encRawFrame (st.map RawFrame.ofTuple) = encList encFrame st := by
  induction st with
  | nil => rfl
  | cons fr st ih =>
    rcases fr with ⟨_, _, _, _, _⟩
    simp only [List.map_cons, encList_cons, ih]
    rfl

private theorem encList_encFrame_map (st : List RawFrame) :
    encList encFrame (st.map RawFrame.toTuple) = encList encRawFrame st := by
  induction st with
  | nil => rfl
  | cons fr st ih =>
    rcases fr with ⟨_, _, _, _, _⟩
    simp only [List.map_cons, encList_cons, ih]
    rfl

/-- Raw controller state `(bank, stack, mode)` with structured continuation frames. -/
private structure RawState where
  /-- Flat padded register bank (list of binary `encNat`). -/
  bank : List ℕ
  /-- Continuation stack of `RawFrame` entries. -/
  stack : List RawFrame
  /-- Optional active call parameters `(coeff, target)`. -/
  mode : Option (ℕ × ℕ)

/-- Bit-for-bit encoding of `RawState` matching `encState` (under `RawFrame.toTuple`): framed
`encList encNat` `bank`, framed `encList encRawFrame` `stack`, then
`encSilentOption (encProd encNat encNat)` `mode`. -/
private enc_structure encRawState : RawState where
  bank : (encList encNat),
  stack : (encList encRawFrame),
  mode : (encSilentOption (encProd encNat encNat))

private def RawState.ofTuple : State → RawState
  | (bank, stack, mode) => ⟨bank, stack.map RawFrame.ofTuple, mode⟩

private theorem encRawState_ofTuple (q : State) :
    encRawState (RawState.ofTuple q) = encState q := by
  rcases q with ⟨bank, stack, mode⟩
  simp only [RawState.ofTuple, encRawState_apply, encRawStateFields, encState, encProd_apply,
    encList_encRawFrame_map]

/-- Runtime parameters paired with `RawState`, matching `encFullState`. -/
private structure RawFullState where
  /-- Runtime parameters `(p, d, r)`. -/
  params : RawParams
  /-- Raw controller state `(bank, stack, mode)`. -/
  state : RawState

/-- Bit-for-bit encoding of `RawFullState` matching `encFullState` (under `RawState.ofTuple`):
framed `encRawParams` `params`, then `encRawState` `state`. -/
private enc_structure encRawFullState : RawFullState where
  params : encRawParams,
  state : encRawState

private def RawFullState.ofTuple : Params × State → RawFullState
  | ((p, d, r), q) => ⟨⟨p, d, r⟩, RawState.ofTuple q⟩

private theorem encRawFullState_ofTuple (q : Params × State) :
    encRawFullState (RawFullState.ofTuple q) = encFullState q := by
  rcases q with ⟨⟨p, d, r⟩, st⟩
  simp only [RawFullState.ofTuple, encRawFullState_apply, encRawFullStateFields, encFullState,
    encProd_apply, encRawState_ofTuple]
  rfl

/-- Full step input `(full, reply)` matching `encStepArgs`. -/
private structure RawStepArgs where
  /-- Runtime parameters and controller state. -/
  full : RawFullState
  /-- External reply `(tag, values)` being applied (`encReply`). -/
  reply : Reply

/-- Bit-for-bit encoding of `RawStepArgs` matching `encStepArgs` (under `RawFullState.ofTuple`):
framed `encRawFullState` `full`, then `encReply` `reply`. -/
private enc_structure encRawStepArgs : RawStepArgs where
  full : encRawFullState,
  reply : encReply

private def RawStepArgs.ofTuple : (Params × State) × Reply → RawStepArgs
  | (full, reply) => ⟨RawFullState.ofTuple full, reply⟩

private theorem encRawStepArgs_ofTuple (a : (Params × State) × Reply) :
    encRawStepArgs (RawStepArgs.ofTuple a) = encStepArgs a := by
  rcases a with ⟨full, reply⟩
  simp only [RawStepArgs.ofTuple, encRawStepArgs_apply, encRawStepArgsFields,
    encStepArgs, encProd_apply, encRawFullState_ofTuple]

private theorem rawFrame_toTuple_comp_ofTuple :
    RawFrame.toTuple ∘ RawFrame.ofTuple = id :=
  funext fun ⟨_, _, _, _, _⟩ => rfl

private def rawPath (st : List RawFrame) : List ℕ :=
  (st.map RawFrame.child).reverse

private theorem rawPath_map (st : List Frame) : rawPath (st.map RawFrame.ofTuple) = path st := by
  simp only [rawPath, path, List.map_reverse, List.map_map]
  exact congrArg List.reverse (List.map_congr_left fun ⟨_, _, _, _, _⟩ _ => rfl)

private theorem path_encoding_le (st : List RawFrame) :
    (encList encNat (rawPath st)).length ≤ (encList encRawFrame st).length := by
  induction st with
  | nil => simp [rawPath]
  | cons fr st ih =>
    have hp : rawPath (fr :: st) = rawPath st ++ [fr.child] := by simp [rawPath]
    rw [hp, encList_append, List.length_append]
    enc_len [encList_cons, encList_nil, List.append_nil, encRawFrame_apply, encRawFrameFields]
      at ih ⊢

private theorem rawPath_inSpace :
    ComputableInSpace rawPath (encList encRawFrame) (encList encNat)
      (fun st => (encList encRawFrame st).length) := by
  have hstep : ComputableInSpace (fun q : List ℕ × RawFrame => q.2.child :: q.1)
      (encProd (encList encNat) encRawFrame) (encList encNat)
      (fun q => (encProd (encList encNat) encRawFrame q).length) := by space
  have hstate (st : List RawFrame) (i : ℕ) (_hi : i ≤ st.length) :
      (encList encNat ((st.take i).foldl (fun acc fr => fr.child :: acc) [])).length ≤
        (encList encRawFrame st).length := by
    have hpath := path_encoding_le (st.take i)
    simp only [List.foldl_flip_cons_eq_append, List.append_nil]
    exact hpath.trans (length_encList_take_le encRawFrame st i)
  have hspace (st : List RawFrame) (i : ℕ) (hi : i < st.length) :
      (encProd (encList encNat) encRawFrame
        ((st.take i).foldl (fun acc fr => fr.child :: acc) [], st[i])).length ≤
          4 * ((encList encRawFrame st).length + 1) := by
    have hf := length_le_encList_of_mem encRawFrame (List.getElem_mem hi)
    have hs := hstate st i hi.le
    enc_len at hf hs ⊢
  have hfold := ComputableInSpace.foldl (budget_id (enc := encList encRawFrame) (.refl _))
    (budget_const (Bs := fun st => (encList encRawFrame st).length) []) hstep hspace hstate
  refine hfold.weaken (.of_le_linear 8 8 fun _ => by omega) |>.of_enc_eq ?_
  intro st
  simp [List.foldl_flip_cons_eq_append, rawPath]

/-- The executable shape and padding guard has a uniform native certificate. -/
theorem validBank_inSpace :
    ComputableInSpace (fun q : Params × State => validBank q.1.1 q.1.2.1 q.1.2.2 q.2.1)
      encFullState encBool (fun q => (encFullState q).length) := by
  have := budget_comp_linear bankPadding_inSpace
    (by space : ComputableInSpace (fun q : Params × State => (q.1.1, q.2.1))
      encFullState (encProd encNat (encList encNat)) _)
  space [validBank]

private theorem needCore_inSpace :
    ComputableInSpace (fun q : Params × State => needCore q.1.2.1 q.1.2.2 q.2)
      encFullState (encSilentOption encNeed) (fun q => (encFullState q).length) := by
  have := rawPath_inSpace
  have := budget_comp_linear point_inSpace
    (by space : ComputableInSpace (fun q : RawFullState =>
      ((q.params.d, q.params.r, (q.state.stack.headD ⟨0, 0, false, 0, 0⟩).target), q.state.bank))
      encRawFullState (encProd encNat3 (encList encNat)) _)
  have hraw : ComputableInSpace (fun q : RawFullState =>
      if q.state.mode.isSome then some (0, rawPath q.state.stack, [], 0)
      else if q.state.stack.isEmpty then none
      else if (q.state.stack.headD ⟨0, 0, false, 0, 0⟩).undo ||
          decide ((q.state.stack.headD ⟨0, 0, false, 0, 0⟩).child + 1 < q.params.d) then none
      else some (1, rawPath q.state.stack.tail,
        point q.params.d q.params.r (q.state.stack.headD ⟨0, 0, false, 0, 0⟩).target
          q.state.bank, 0))
      encRawFullState (encSilentOption encNeed) (fun q => (encRawFullState q).length) := by
    space
  refine (hraw.of_encIn_eq RawFullState.ofTuple (fun q => (encRawFullState_ofTuple q).symm)).weaken
      (.of_le_linear 1 0 fun q => by
        rw [encRawFullState_ofTuple]
        omega) |>.of_enc_eq ?_
  rintro ⟨⟨p, d, r⟩, bank, stack, mode⟩
  have hpath := rawPath_map stack
  rcases mode with _ | ct
  · rcases stack with _ | ⟨⟨_, _, _, _, _⟩, st⟩
    · simp [RawFullState.ofTuple, RawState.ofTuple, needCore]
    · simp [RawFullState.ofTuple, RawState.ofTuple, RawFrame.ofTuple, needCore,
        State.bank, Frame.undo, Frame.child, Frame.target, rawPath_map]
  · simp [RawFullState.ofTuple, RawState.ofTuple, needCore, State.stack, hpath]

/-- Requests have a native certificate linear in the actual encoded runtime state. -/
theorem need_inSpace :
    ComputableInSpace (fun q : Params × State => need q.1.1 q.1.2.1 q.1.2.2 q.2)
      encFullState (encSilentOption encNeed) (fun q => (encFullState q).length) :=
  (budget_ite validBank_inSpace needCore_inSpace
    (budget_const none)).of_enc_eq fun _ => rfl

attribute [local fun_prop] checkedScaleBank_inSpace checkedAddBank_inSpace checkedSubBank_inSpace
  unitInv_inSpace

private def checkedBeginRound (p d r round c t : ℕ) (bank : List ℕ)
    (stack : List RawFrame) : RawState :=
  ⟨checkedScaleBank ⟨⟨p, r, reg d t 0, round + 1⟩, bank⟩,
    ⟨round, 0, false, c, t⟩ :: stack, some (1, reg d t 0)⟩

@[local fun_prop]
private theorem beginRound_budget {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
    {p d r round c t : α → ℕ} {bank : α → List ℕ} {stack : α → List RawFrame}
    (hp : ComputableInSpace p encIn encNat S) (hd : ComputableInSpace d encIn encNat S)
    (hr : ComputableInSpace r encIn encNat S) (hi : ComputableInSpace round encIn encNat S)
    (hc : ComputableInSpace c encIn encNat S) (ht : ComputableInSpace t encIn encNat S)
    (hb : ComputableInSpace bank encIn (encList encNat) S)
    (hs : ComputableInSpace stack encIn (encList encRawFrame) S) :
    ComputableInSpace (fun a => checkedBeginRound (p a) (d a) (r a) (round a) (c a) (t a)
      (bank a) (stack a)) encIn encRawState S := by
  space [checkedBeginRound, reg]

private def checkedCall (p d r : ℕ) (reply : Reply) (bank : List ℕ) (stack : List RawFrame)
    (c t : ℕ) : RawState :=
  if reply.1 = 1 then ⟨checkedAddBank ⟨⟨p, r, t, c⟩, reply.2, bank⟩, stack, none⟩
  else if reply.1 = 2 then
    if p - 1 = 0 then ⟨bank, stack, none⟩ else checkedBeginRound p d r 0 c t bank stack
  else ⟨bank, stack, none⟩

private theorem call_budget {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
    {p d r c t tag : α → ℕ} {bank values : α → List ℕ} {stack : α → List RawFrame}
    (hp : ComputableInSpace p encIn encNat S) (hd : ComputableInSpace d encIn encNat S)
    (hr : ComputableInSpace r encIn encNat S) (hc : ComputableInSpace c encIn encNat S)
    (ht : ComputableInSpace t encIn encNat S) (htag : ComputableInSpace tag encIn encNat S)
    (hb : ComputableInSpace bank encIn (encList encNat) S)
    (hv : ComputableInSpace values encIn (encList encNat) S)
    (hs : ComputableInSpace stack encIn (encList encRawFrame) S) :
    ComputableInSpace (fun a => checkedCall (p a) (d a) (r a) (tag a, values a)
      (bank a) (stack a) (c a) (t a)) encIn encRawState S := by
  space [checkedCall]

private def checkedReturn (p d r : ℕ) (reply : Reply) (bank : List ℕ) (fr : RawFrame)
    (st : List RawFrame) : RawState :=
  if fr.undo then
    let scaled := checkedScaleBank ⟨⟨p, r, reg d fr.target fr.child,
      unitInv p fr.round⟩, bank⟩
    if fr.child + 1 < d then
      ⟨scaled, ⟨fr.round, fr.child + 1, true, fr.coeff, fr.target⟩ :: st,
        some (p - 1, reg d fr.target (fr.child + 1))⟩
    else if fr.round + 1 < p - 1 then
      checkedBeginRound p d r (fr.round + 1) fr.coeff fr.target scaled st
    else ⟨scaled, st, none⟩
  else
    if fr.child + 1 < d then
      ⟨checkedScaleBank ⟨⟨p, r, reg d fr.target (fr.child + 1), fr.round + 1⟩, bank⟩,
        ⟨fr.round, fr.child + 1, false, fr.coeff, fr.target⟩ :: st,
        some (1, reg d fr.target (fr.child + 1))⟩
    else
      ⟨checkedSubBank ⟨⟨p, r, fr.target, fr.coeff⟩, reply.2, bank⟩,
        ⟨fr.round, 0, true, fr.coeff, fr.target⟩ :: st,
        some (p - 1, reg d fr.target 0)⟩

private theorem return_budget {α : Type} {encIn : α ↪ List Bool} {S : α → ℕ}
    {p d r : α → ℕ} {bank values : α → List ℕ}
    {fr : α → RawFrame} {st : α → List RawFrame}
    (hp : ComputableInSpace p encIn encNat S) (hd : ComputableInSpace d encIn encNat S)
    (hr : ComputableInSpace r encIn encNat S)
    (hb : ComputableInSpace bank encIn (encList encNat) S)
    (hv : ComputableInSpace values encIn (encList encNat) S)
    (hf : ComputableInSpace fr encIn encRawFrame S)
    (hs : ComputableInSpace st encIn (encList encRawFrame) S) :
    ComputableInSpace (fun a => checkedReturn (p a) (d a) (r a) (0, values a)
      (bank a) (fr a) (st a)) encIn encRawState S := by
  space [checkedReturn, reg]

private def checkedStepCore (par : RawParams) (reply : Reply) (q : RawState) : RawState :=
  q.mode.elim
    (if q.stack.isEmpty then q else
      checkedReturn par.p par.d par.r reply q.bank
        (q.stack.headD ⟨0, 0, false, 0, 0⟩) q.stack.tail)
    (fun ct => checkedCall par.p par.d par.r reply q.bank q.stack ct.1 ct.2)

private def RawState.toTuple (q : RawState) : State :=
  (q.bank, q.stack.map RawFrame.toTuple, q.mode)

private theorem encState_toTuple (q : RawState) : encState q.toTuple = encRawState q := by
  rcases q with ⟨bank, stack, mode⟩
  simp only [RawState.toTuple, encState, encRawState_apply, encRawStateFields, encProd_apply,
    encList_encFrame_map]

private theorem checkedStepCore_inSpace :
    ComputableInSpace (fun a : (Params × State) × Reply =>
      (checkedStepCore (RawStepArgs.ofTuple a).full.params (RawStepArgs.ofTuple a).reply
        (RawStepArgs.ofTuple a).full.state).toTuple)
      encStepArgs encState (fun a => (encStepArgs a).length) := by
  have hret := return_budget (encIn := encRawStepArgs) (S := fun a => (encRawStepArgs a).length)
    (p := fun a => a.full.params.p) (d := fun a => a.full.params.d)
    (r := fun a => a.full.params.r) (bank := fun a => a.full.state.bank)
    (values := fun a => a.reply.2)
    (fr := fun a => a.full.state.stack.headD ⟨0, 0, false, 0, 0⟩)
    (st := fun a => a.full.state.stack.tail)
    (by space) (by space) (by space) (by space) (by space) (by space) (by space)
  have hcall := call_budget (encIn := encProd encRawStepArgs (encProd encNat encNat))
    (S := fun a => (encProd encRawStepArgs (encProd encNat encNat) a).length)
    (p := fun a => a.1.full.params.p) (d := fun a => a.1.full.params.d)
    (r := fun a => a.1.full.params.r) (c := fun a => a.2.1) (t := fun a => a.2.2)
    (tag := fun a => a.1.reply.1) (bank := fun a => a.1.full.state.bank)
    (values := fun a => a.1.reply.2) (stack := fun a => a.1.full.state.stack)
    (by space) (by space) (by space) (by space) (by space) (by space) (by space) (by space)
    (by space)
  have hnone : ComputableInSpace
      (fun a : RawStepArgs =>
        if a.full.state.stack.isEmpty then a.full.state else
          checkedReturn a.full.params.p a.full.params.d a.full.params.r (0, a.reply.2)
            a.full.state.bank (a.full.state.stack.headD ⟨0, 0, false, 0, 0⟩)
            a.full.state.stack.tail)
      encRawStepArgs encRawState (fun a => (encRawStepArgs a).length) :=
    budget_ite (by space) (by space) hret
  have hraw : ComputableInSpace (fun a : RawStepArgs =>
      checkedStepCore a.full.params a.reply a.full.state)
      encRawStepArgs encRawState (fun a => (encRawStepArgs a).length) := by
    have := hnone
    have := hcall
    refine (by space : ComputableInSpace (fun a : RawStepArgs =>
        a.full.state.mode.elim
          (if a.full.state.stack.isEmpty then a.full.state else
            checkedReturn a.full.params.p a.full.params.d a.full.params.r (0, a.reply.2)
              a.full.state.bank (a.full.state.stack.headD ⟨0, 0, false, 0, 0⟩)
              a.full.state.stack.tail)
          (fun ct => checkedCall a.full.params.p a.full.params.d a.full.params.r
            (a.reply.1, a.reply.2) a.full.state.bank a.full.state.stack ct.1 ct.2))
        encRawStepArgs encRawState (fun a => (encRawStepArgs a).length)).of_enc_eq fun a => by
      cases hm : a.full.state.mode <;> simp [checkedStepCore, hm, checkedReturn]
  exact ((hraw.of_enc_eq fun a => encState_toTuple _).of_encIn_eq RawStepArgs.ofTuple
      (fun a => (encRawStepArgs_ofTuple a).symm)).weaken
      (.of_le_linear 1 0 fun a => by
        rw [encRawStepArgs_ofTuple]
        omega)

private theorem checkedBeginRound_eq (p d r round c t : ℕ) (bank : List ℕ)
    (st : List Frame) (hbank : validBank p d r bank = true) :
    (checkedBeginRound p d r round c t bank (st.map RawFrame.ofTuple)).toTuple =
      beginRound p d r round c t bank st := by
  simp only [checkedBeginRound, RawState.toTuple, List.map_cons, List.map_map, RawFrame.toTuple,
    rawFrame_toTuple_comp_ofTuple, List.map_id, checkedScaleBank_eq p d r _ _ bank hbank]
  rfl

private theorem checkedStepCore_eq (p d r : ℕ) (reply : Reply) (q : State)
    (hbank : validBank p d r q.1 = true) :
    (checkedStepCore ⟨p, d, r⟩ reply (RawState.ofTuple q)).toTuple =
      stepCore p d r reply q := by
  rcases q with ⟨bank, stack, mode⟩
  rcases mode with _ | ⟨c, t⟩
  · rcases stack with _ | ⟨⟨round, child, undo, c, t⟩, st⟩
    · rfl
    · simp only [checkedStepCore, RawState.ofTuple, RawFrame.ofTuple, List.map_cons,
        Option.elim_none, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, checkedReturn, stepCore]
      cases undo
      · by_cases hj : child + 1 < d <;>
          simp [hj, RawState.toTuple, RawFrame.toTuple, rawFrame_toTuple_comp_ofTuple,
            checkedScaleBank_eq p d r _ _ bank hbank,
            checkedSubBank_eq p d r _ _ _ bank hbank]
      · simp only [↓reduceIte]
        rw [checkedScaleBank_eq p d r _ _ bank hbank]
        have hscaled := validBank_scaleBank p d r (reg d t child) (unitInv p round) bank hbank
        by_cases hj : child + 1 < d
        · simp [hj, RawState.toTuple, RawFrame.toTuple, rawFrame_toTuple_comp_ofTuple]
        · by_cases hi : round + 1 < p - 1
          · simpa [hj, hi] using checkedBeginRound_eq p d r (round + 1) c t
              (scaleBank p r (reg d t child) (unitInv p round) bank) st hscaled
          · simp [hj, hi, RawState.toTuple, rawFrame_toTuple_comp_ofTuple]
  · simp only [checkedStepCore, RawState.ofTuple, Option.elim_some, checkedCall, stepCore]
    split_ifs
    · simp [RawState.toTuple, rawFrame_toTuple_comp_ofTuple,
        checkedAddBank_eq p d r _ _ _ bank hbank]
    · simp [RawState.toTuple, rawFrame_toTuple_comp_ofTuple]
    · simpa using checkedBeginRound_eq p d r 0 c t bank stack hbank
    · simp [RawState.toTuple, rawFrame_toTuple_comp_ofTuple]

/-- One returned reply advances the actual raw controller in native linear work space. -/
theorem stepState_inSpace :
    ComputableInSpace (fun a : (Params × State) × Reply =>
      step a.1.1.1 a.1.1.2.1 a.1.1.2.2 a.2 a.1.2)
      encStepArgs encState (fun a => (encStepArgs a).length) := by
  have hfull := fst encFullState encReply
  have hq := snd' hfull
  have hguard := budget_comp_linear validBank_inSpace hfull
  refine (budget_ite hguard checkedStepCore_inSpace hq).of_enc_eq ?_
  rintro ⟨⟨⟨p, d, r⟩, q⟩, reply⟩
  by_cases h : validBank p d r q.1 = true <;>
    simp [step, h, RawStepArgs.ofTuple, RawFullState.ofTuple, checkedStepCore_eq]

/-- The runtime parameter header is retained beside the updated raw state. -/
theorem step_inSpace :
    ComputableInSpace (fun a : (Params × State) × Reply =>
      (a.1.1, step a.1.1.1 a.1.1.2.1 a.1.1.2.2 a.2 a.1.2))
      encStepArgs encFullState (fun a => (encStepArgs a).length) :=
  budget_prod (fst' (fst encFullState encReply)) stepState_inSpace

/-- The caller halts at an empty-stack return, and rejects malformed storage immediately. -/
theorem halted_inSpace :
    ComputableInSpace (fun q : Params × State =>
      !validBank q.1.1 q.1.2.1 q.1.2.2 q.2.1 || (q.2.2.2.isNone && q.2.2.1.isEmpty))
      encFullState encBool (fun q => (encFullState q).length) := by
  have := validBank_inSpace
  space

/-- A valid bank request retains exactly the child registers and omits the target. -/
theorem length_point {d r : ℕ} (bank : List ℕ) (hlen : bank.length = (d + 1) * r)
    (t : Fin (d + 1)) : (point d r t bank).length = d * r := by
  simp only [point, Nat.mod_eq_of_lt t.isLt, List.length_append, List.length_drop,
    List.length_take, hlen]
  rw [Nat.min_eq_left (Nat.mul_le_mul_right r t.isLt.le), ← Nat.sub_mul, ← Nat.add_mul]
  exact congrArg (· * r) (by omega)

/-- Every coordinate of a cyclic bank slice is the existing child's designated register. -/
theorem point_getD {d r : ℕ} (bank : List ℕ) (hlen : bank.length = (d + 1) * r)
    (t : Fin (d + 1)) (j : Fin d) (i : Fin r) :
    (point d r t bank).getD (index r j i) 0 =
      bank.getD (index r (reg d t j) i) 0 := by
  have htail : (bank.drop ((t.val + 1) * r)).length = (d - t.val) * r := by
    rw [List.length_drop, hlen, ← Nat.sub_mul]
    exact congrArg (· * r) (by omega)
  rw [point, Nat.mod_eq_of_lt t.isLt]
  by_cases hj : j.val < d - t.val
  · have hpos : index r j i < (bank.drop ((t.val + 1) * r)).length := by
      rw [htail]
      calc
        index r j i < (j.val + 1) * r := by unfold index; nlinarith [i.isLt]
        _ ≤ (d - t.val) * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hj)
    have hreg : reg d t j = t.val + (j.val + 1) := Nat.mod_eq_of_lt (by omega)
    have hindex : (t.val + 1) * r + index r j i = index r (reg d t j) i := by
      unfold index
      rw [hreg]; ring
    rw [List.getD_append _ _ 0 _ hpos]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, hindex]
  · have hjsmall : j.val - (d - t.val) < t.val := by omega
    have hpos : index r (j.val - (d - t.val)) i < t.val * r := by
      calc
        index r (j.val - (d - t.val)) i < (j.val - (d - t.val) + 1) * r := by
          unfold index
          nlinarith [i.isLt]
        _ ≤ t.val * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hjsmall)
    have hindex : index r j i = (d - t.val) * r + index r (j.val - (d - t.val)) i := by
      have hsplit : j.val = (d - t.val) + (j.val - (d - t.val)) := by omega
      calc
        index r j i = i.val + r * ((d - t.val) + (j.val - (d - t.val))) := by rw [← hsplit]; rfl
        _ = _ := by unfold index; ring
    have hright : (bank.drop ((t.val + 1) * r)).length ≤ index r j i := by
      rw [htail, hindex]; omega
    have hreg : reg d t j = j.val - (d - t.val) := by
      have hsum : t.val + (j.val + 1) = (d + 1) + (j.val - (d - t.val)) := by omega
      rw [reg, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [List.getD_append_right _ _ 0 _ hright, htail, hindex, Nat.add_sub_cancel_left]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hpos, hreg]

/-- The requested raw point has exactly the field coordinates consumed by the existing gate
extension. Modulus-offset padding contributes zero in the field. -/
theorem point_toRegs {p d r : ℕ} (bank : List ℕ) (hlen : bank.length = (d + 1) * r)
    (t : Fin (d + 1)) (j : Fin d) (i : Fin r) :
    ((point d r t bank).getD (index r j i) 0 : ZMod p) =
      toRegs p d r bank (Ary.reg t j) i := by
  rw [point_getD bank hlen, reg_eq]
  rfl

end Cslib.TreeEval.Ary.Packed.RawController
