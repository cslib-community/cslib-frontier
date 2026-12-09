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

private theorem encRawFull_eq (p d r : ℕ) (st : State) :
    encProd encRawParams encRawState (⟨p, d, r⟩, RawState.ofTuple st) =
      encFullState ((p, d, r), st) := by
  simp only [encFullState, encProd_apply, encRawState_ofTuple]
  rfl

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
  let eFull := encProd encRawParams encRawState
  have := rawPath_inSpace
  have := budget_comp_linear point_inSpace
    (by space : ComputableInSpace (fun q : RawParams × RawState =>
      ((q.1.d, q.1.r, (q.2.stack.headD ⟨0, 0, false, 0, 0⟩).target), q.2.bank))
      eFull (encProd encNat3 (encList encNat)) _)
  have hraw : ComputableInSpace (fun q : RawParams × RawState =>
      if q.2.mode.isSome then some (0, rawPath q.2.stack, [], 0)
      else if q.2.stack.isEmpty then none
      else if (q.2.stack.headD ⟨0, 0, false, 0, 0⟩).undo ||
          decide ((q.2.stack.headD ⟨0, 0, false, 0, 0⟩).child + 1 < q.1.d) then none
      else some (1, rawPath q.2.stack.tail,
        point q.1.d q.1.r (q.2.stack.headD ⟨0, 0, false, 0, 0⟩).target q.2.bank, 0))
      eFull (encSilentOption encNeed) (fun q => (eFull q).length) := by
    space
  let toRaw : Params × State → RawParams × RawState := fun ((p, d, r), st) =>
    (⟨p, d, r⟩, RawState.ofTuple st)
  have henc : ∀ q, encFullState q = eFull (toRaw q) := fun ⟨⟨p, d, r⟩, st⟩ =>
    (encRawFull_eq p d r st).symm
  refine ((hraw.of_encIn_eq toRaw henc).weaken
      (.of_le fun q => (congrArg List.length (henc q)).symm.le)).of_enc_eq ?_
  rintro ⟨⟨p, d, r⟩, bank, stack, mode⟩
  have hpath := rawPath_map stack
  rcases mode with _ | ct
  · rcases stack with _ | ⟨⟨_, _, _, _, _⟩, st⟩
    · simp [toRaw, RawState.ofTuple, needCore]
    · simp [toRaw, RawState.ofTuple, RawFrame.ofTuple, needCore,
        State.bank, Frame.undo, Frame.child, Frame.target, rawPath_map]
  · simp [toRaw, RawState.ofTuple, needCore, State.stack, hpath]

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
      (checkedStepCore ⟨a.1.1.1, a.1.1.2.1, a.1.1.2.2⟩ a.2 (RawState.ofTuple a.1.2)).toTuple)
      encStepArgs encState (fun a => (encStepArgs a).length) := by
  let eArgs := encProd (encProd encRawParams encRawState) encReply
  have hret := return_budget (encIn := eArgs) (S := fun a => (eArgs a).length)
    (p := fun a => a.1.1.p) (d := fun a => a.1.1.d) (r := fun a => a.1.1.r)
    (bank := fun a => a.1.2.bank) (values := fun a => a.2.2)
    (fr := fun a => a.1.2.stack.headD ⟨0, 0, false, 0, 0⟩) (st := fun a => a.1.2.stack.tail)
    (by space) (by space) (by space) (by space) (by space) (by space) (by space)
  have hcall := call_budget (encIn := encProd eArgs (encProd encNat encNat))
    (S := fun a => (encProd eArgs (encProd encNat encNat) a).length)
    (p := fun a => a.1.1.1.p) (d := fun a => a.1.1.1.d) (r := fun a => a.1.1.1.r)
    (c := fun a => a.2.1) (t := fun a => a.2.2) (tag := fun a => a.1.2.1)
    (bank := fun a => a.1.1.2.bank) (values := fun a => a.1.2.2) (stack := fun a => a.1.1.2.stack)
    (by space) (by space) (by space) (by space) (by space) (by space) (by space) (by space)
    (by space)
  have hraw : ComputableInSpace (fun a : (RawParams × RawState) × Reply =>
      checkedStepCore a.1.1 a.2 a.1.2) eArgs encRawState (fun a => (eArgs a).length) :=
    (linear_optionElim
      (o := fun a : (RawParams × RawState) × Reply => a.1.2.mode) (by space)
      (budget_ite (c := fun a : (RawParams × RawState) × Reply => a.1.2.stack.isEmpty) (by space)
        (f := fun a : (RawParams × RawState) × Reply => a.1.2) (by space) hret)
      (g := fun a ct => checkedCall a.1.1.p a.1.1.d a.1.1.r (a.2.1, a.2.2) a.1.2.bank
        a.1.2.stack ct.1 ct.2)
      hcall).of_enc_eq fun a => by
        cases hm : a.1.2.mode <;> simp [checkedStepCore, hm, checkedReturn]
  let toRaw : (Params × State) × Reply → (RawParams × RawState) × Reply :=
    fun (((p, d, r), st), reply) => ((⟨p, d, r⟩, RawState.ofTuple st), reply)
  have henc : ∀ a, encStepArgs a = eArgs (toRaw a) := fun ⟨⟨⟨p, d, r⟩, st⟩, reply⟩ => by
    simp only [toRaw, eArgs, encStepArgs, encProd_apply, encRawFull_eq p d r st]
  exact (((hraw.of_enc_eq fun _ => encState_toTuple _).of_encIn_eq toRaw henc).weaken
    (.of_le fun a => (congrArg List.length (henc a)).symm.le)).of_enc_eq
    fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => rfl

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
            checkedScaleBank_eq p d r _ _ bank hbank, checkedSubBank_eq p d r _ _ _ bank hbank]
      · simp only [↓reduceIte, checkedScaleBank_eq p d r _ _ bank hbank]
        have hscaled := validBank_scaleBank p d r (reg d t child) (unitInv p round) bank hbank
        split_ifs <;>
          first
          | exact checkedBeginRound_eq p d r (round + 1) c t _ st hscaled
          | simp [RawState.toTuple, RawFrame.toTuple, rawFrame_toTuple_comp_ofTuple]
  · simp only [checkedStepCore, RawState.ofTuple, Option.elim_some, checkedCall, stepCore]
    split_ifs <;>
      first
      | exact checkedBeginRound_eq p d r 0 c t bank stack hbank
      | simp [RawState.toTuple, rawFrame_toTuple_comp_ofTuple,
          checkedAddBank_eq p d r _ _ _ bank hbank]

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
  by_cases h : validBank p d r q.1 = true <;> simp [step, h, checkedStepCore_eq]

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
