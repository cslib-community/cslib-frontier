/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.FirstMatch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Replicate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Universal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Universal.FirstOrder

/-!
# Retained native first-order oracle-machine primitives

This module instantiates the lower named compiler constructions for the first-order probabilistic
description layer. It initializes `ICfg` by executing retained projection, comparison, unary-list
conversion, replication and pairing machines. It also retains transition-table first-match lookup
through the generic stream compiler, executes local actions, validates query commands and installs
replies with retained indexed list updates.

The external oracle execution, dynamic physical-channel dispatch and runtime iteration controller
remain outside this module. The public staged API separates lookup from the post-lookup tag, coin
and local-command work; the aggregate `commandAtCompiler` performs the table scan exactly once.

## Main definitions

* `Turing.MultiTapePTM.Universal.Desc.tapesCompiler`, `.statesCompiler`,
  `.operationsCompiler`, `.initialCompiler`, `.tableCompiler`: retained description projections.
* `Turing.MultiTapePTM.Universal.ICfg.initCompiler`: retained exact initialization.
* `Turing.MultiTapePTM.Universal.ICfg.localStepCompiler`, `.commandCompiler`: retained local and
  validated-query command construction.
* `Turing.MultiTapePTM.Universal.ICfg.commandAtLookupStageCompiler`,
  `.commandAtFromLookupCompiler`, `.commandAtCompiler`: separately chargeable lookup/post-lookup
  stages and their single-scan aggregate.
* `Turing.MultiTapePTM.Universal.ICfg.receiveCompiler`: retained indexed reply installation.
* `Turing.MultiTapePTM.Universal.eCommandAtInput`, `.eCommandAtLookupInput`: stable encodings of the
  command-at input and its captured lookup result.
-/

public section

namespace Turing.MultiTapePTM.Universal

open Turing.MultiTapeTM
open Turing.MultiTapeTM.Internal

/-- Compose a compiler emitting a framed pair with the retained first projection. -/
noncomputable def pairFst {α β γ : Type*} {f : α → β × γ}
    {encIn : α ↪ List Bool} {encLeft : β ↪ List Bool} {encRight : γ ↪ List Bool}
    (compiler : NativeCompiler f encIn (encProd encLeft encRight)) :
    NativeCompiler (fun x => (f x).1) encIn encLeft :=
  (NativeCompiler.first encLeft encRight).comp compiler

/-- Compose a compiler emitting a framed pair with the retained second projection. -/
noncomputable def pairSnd {α β γ : Type*} {f : α → β × γ}
    {encIn : α ↪ List Bool} {encLeft : β ↪ List Bool} {encRight : γ ↪ List Bool}
    (compiler : NativeCompiler f encIn (encProd encLeft encRight)) :
    NativeCompiler (fun x => (f x).2) encIn encRight :=
  (NativeCompiler.second encLeft encRight).comp compiler

/-- Prefix one raw constructor tag bit to the encoded output of a retained compiler. -/
private noncomputable def prefixEncodedBit {α β : Type*} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (tag : Bool)
    (compiler : NativeCompiler f encIn encOut) :
    NativeCompiler (fun x => tag :: encOut (f x)) encIn encBits :=
  (NativeCompiler.prefixBit tag).comp (compiler.ofOutputEq (encOut := encBits) fun _ => rfl)

private abbrev eDescTail₄ :=
  encProd encUnary (encProd encUnary (encProd encUnary (encList (encProd eKey eBranches))))
private abbrev eICfgTail₄ :=
  encProd encNat (encProd (encList Turing.MultiTapeTM.Universal.eTape)
    (encProd (encList encUnary) (encList eChannel)))
private abbrev StepPayload := Turing.MultiTapeTM.Universal.Act ×
  (List (Option ℕ) × List SignType)
private abbrev QueryPayload := ℕ × ℕ
private abbrev eStepPayload : StepPayload ↪ List Bool :=
  encProd Turing.MultiTapeTM.Universal.eAct
    (encProd (encList Turing.MultiTapeTM.Universal.eSym) (encList encSign))
private abbrev eQueryPayload : QueryPayload ↪ List Bool := encProd encUnary encUnary
private abbrev KeyInput := List ℕ × (ICfg × ℕ)
private abbrev eKeyInput : KeyInput ↪ List Bool :=
  encProd (encList encUnary) (encProd eICfg encUnary)
private abbrev ChannelStepInput := Channel × (Option ℕ × SignType)
private abbrev eChannelStepInput : ChannelStepInput ↪ List Bool :=
  encProd eChannel (encProd Turing.MultiTapeTM.Universal.eSym encSign)
private abbrev ChannelsStepInput := List Channel × (List (Option ℕ) × List SignType)
private abbrev eChannelsStepInput : ChannelsStepInput ↪ List Bool :=
  encProd (encList eChannel)
    (encProd (encList Turing.MultiTapeTM.Universal.eSym) (encList encSign))
private abbrev CommandAtInput := Desc × (List ℕ × (ICfg × Bool))

/-- Encoding of a description, input word, first-order configuration and branch coin. -/
abbrev eCommandAtInput : (Desc × (List ℕ × (ICfg × Bool))) ↪ List Bool :=
  encProd eDesc (encProd (encList encUnary) (encProd eICfg encBool))
private abbrev CommandAtLookupInput := CommandAtInput × Option Branches

/-- Encoding of one command-at input paired with its captured first-match result. -/
abbrev eCommandAtLookupInput :
    ((Desc × (List ℕ × (ICfg × Bool))) × Option Branches) ↪ List Bool :=
  encProd eCommandAtInput (encSilentOption eBranches)

@[simp] private theorem eAct_toSum_step (ordinary : Turing.MultiTapeTM.Universal.Act)
    (querySymbols : List (Option ℕ)) (answerMoves : List SignType) :
    eAct_toSum (.step ordinary querySymbols answerMoves) =
      .inl (ordinary, querySymbols, answerMoves) :=
  rfl

@[simp] private theorem eAct_toSum_query (operation next : ℕ) :
    eAct_toSum (.query operation next) = .inr (operation, next) :=
  rfl

/-- Retained projection of the declared work-tape count. -/
noncomputable def Desc.tapesCompiler : NativeCompiler Desc.tapes eDesc encUnary :=
  (NativeCompiler.first encUnary eDescTail₄).ofInputEq (encIn := eDesc)
    (fun d : Desc => (d.tapes, d.states, d.operations, d.q₀, d.table)) fun _ => rfl

/-- Retained projection of the description tail after the tape count. -/
private noncomputable def Desc.tail₄Compiler :=
  (NativeCompiler.second encUnary eDescTail₄).ofInputEq (encIn := eDesc)
    (fun d : Desc => (d.tapes, d.states, d.operations, d.q₀, d.table)) fun _ => rfl

/-- Retained projection of the declared user-state count. -/
noncomputable def Desc.statesCompiler : NativeCompiler Desc.states eDesc encUnary :=
  pairFst Desc.tail₄Compiler

/-- Retained projection of the declared oracle-operation count. -/
noncomputable def Desc.operationsCompiler : NativeCompiler Desc.operations eDesc encUnary :=
  pairFst (pairSnd Desc.tail₄Compiler)

/-- Retained projection of the initial-state tag. -/
noncomputable def Desc.initialCompiler : NativeCompiler Desc.q₀ eDesc encUnary :=
  pairFst (pairSnd (pairSnd Desc.tail₄Compiler))

/-- Retained projection of the complete transition table. -/
noncomputable def Desc.tableCompiler :
    NativeCompiler Desc.table eDesc (encList (encProd eKey eBranches)) :=
  pairSnd (pairSnd (pairSnd Desc.tail₄Compiler))

/-- Retained projection of the nested optional control. -/
noncomputable opaque ICfg.controlCompiler :
    NativeCompiler ICfg.control eICfg (encSilentOption (encSilentOption encUnary)) :=
  (NativeCompiler.first (encSilentOption (encSilentOption encUnary)) eICfgTail₄).ofInputEq
    (encIn := eICfg)
    (fun cfg : ICfg => (cfg.control, cfg.inputPos, cfg.workTapes, cfg.output, cfg.channels))
    fun _ => rfl

/-- Retained projection of the first-order configuration tail after control. -/
private noncomputable def ICfg.tail₄Compiler :=
  (NativeCompiler.second (encSilentOption (encSilentOption encUnary)) eICfgTail₄).ofInputEq
    (encIn := eICfg)
    (fun cfg : ICfg => (cfg.control, cfg.inputPos, cfg.workTapes, cfg.output, cfg.channels))
    fun _ => rfl

/-- Retained projection of the input-head position. -/
private noncomputable def ICfg.inputPosCompiler : NativeCompiler ICfg.inputPos eICfg encNat :=
  pairFst ICfg.tail₄Compiler

/-- Retained projection of the work-tape list. -/
private noncomputable def ICfg.workTapesCompiler :
    NativeCompiler ICfg.workTapes eICfg (encList Turing.MultiTapeTM.Universal.eTape) :=
  pairFst (pairSnd ICfg.tail₄Compiler)

/-- Retained projection of accumulated output. -/
noncomputable opaque ICfg.outputCompiler :
    NativeCompiler ICfg.output eICfg (encList encUnary) :=
  pairFst (pairSnd (pairSnd ICfg.tail₄Compiler))

/-- Retained projection of channel storage. -/
private noncomputable def ICfg.channelsCompiler :
    NativeCompiler ICfg.channels eICfg (encList eChannel) :=
  pairSnd (pairSnd (pairSnd ICfg.tail₄Compiler))

/-- Retained projection of a channel's pending query. -/
private noncomputable def Channel.queryCompiler :
    NativeCompiler Channel.query eChannel (encList encUnary) :=
  (NativeCompiler.first (encList encUnary)
    (encProd (encList encUnary) Turing.MultiTapeTM.encIntUnary)).ofInputEq (encIn := eChannel)
    (fun channel : Channel => (channel.query, channel.answer, channel.answerPos)) fun _ => rfl

/-- Retained projection of installed answer storage and its signed head position. -/
private noncomputable def Channel.tailCompiler :=
  (NativeCompiler.second (encList encUnary)
    (encProd (encList encUnary) Turing.MultiTapeTM.encIntUnary)).ofInputEq (encIn := eChannel)
    (fun channel : Channel => (channel.query, channel.answer, channel.answerPos)) fun _ => rfl

/-- Retained projection of installed answer storage. -/
private noncomputable def Channel.answerCompiler :
    NativeCompiler Channel.answer eChannel (encList encUnary) :=
  pairFst Channel.tailCompiler

/-- Retained projection of the signed answer-head position. -/
private noncomputable def Channel.answerPosCompiler :
    NativeCompiler Channel.answerPos eChannel Turing.MultiTapeTM.encIntUnary :=
  pairSnd Channel.tailCompiler

/-- Retained answer-head read. Negative and out-of-range positions emit blank; nonnegative
positions execute the charged unary-indexed suffix and head scans. -/
private noncomputable def Channel.readCompiler :
    NativeCompiler Channel.read eChannel Turing.MultiTapeTM.Universal.eSym :=
  let nonnegative := NativeCompiler.intUnaryNonnegativeTest.comp Channel.answerPosCompiler
  let index := NativeCompiler.intUnaryPayloadCompiler.comp Channel.answerPosCompiler
  let suffix := (NativeCompiler.dropUnary encUnary).comp
    (Channel.answerCompiler.pair index)
  let empty := NativeCompiler.listIsEmpty encUnary |>.comp suffix
  let value := NativeCompiler.listHeadD 0 encUnary |>.comp suffix
  let present := (NativeCompiler.optionSome encUnary).comp value
  let blank := NativeCompiler.const eChannel Turing.MultiTapeTM.Universal.eSym none
  let lookup := NativeCompiler.ite empty blank present
  (NativeCompiler.ite nonnegative lookup blank).ofOutputEq fun input => by
    rcases input with ⟨_, answer, answerPos⟩
    cases answerPos with
    | ofNat position =>
        by_cases h : position < answer.length
        · have hnot : ¬ answer.length ≤ position := Nat.not_le.mpr h
          simp [Channel.read, NativeCompiler.intUnaryPayload, h, hnot,
            List.headD_eq_head?_getD, List.head?_drop,
            Turing.MultiTapeTM.Universal.eSym, encSilentOption_some, encUnary_apply]
        · have hle : answer.length ≤ position := Nat.le_of_not_gt h
          simp [Channel.read, NativeCompiler.intUnaryPayload, h, hle,
            Turing.MultiTapeTM.Universal.eSym]
    | negSucc position =>
        simp [Channel.read]

/-- Retained reply installation for one channel: clear the query, install the reply and reset the
signed answer position to zero. -/
private noncomputable def Channel.receiveCompiler :
    NativeCompiler Channel.receive (encList encUnary) eChannel :=
  let query := NativeCompiler.const (encList encUnary) (encList encUnary) []
  let answer := NativeCompiler.identity (encList encUnary)
  let position := NativeCompiler.const (encList encUnary)
    Turing.MultiTapeTM.encIntUnary 0
  (query.pair (answer.pair position)).ofOutputEq fun _ => rfl

/-- Retained one-channel local step, including query append and signed answer-head movement. -/
private noncomputable def Channel.stepCompiler :
    NativeCompiler (fun input : ChannelStepInput =>
      let (channel, symbol, movement) := input
      channel.step symbol movement)
      eChannelStepInput eChannel :=
  let channel := NativeCompiler.first eChannel
    (encProd Turing.MultiTapeTM.Universal.eSym encSign)
  let action := NativeCompiler.second eChannel
    (encProd Turing.MultiTapeTM.Universal.eSym encSign)
  let appended := (NativeCompiler.listAppendCompiler encUnary).comp
    ((Channel.queryCompiler.comp channel).pair
      ((NativeCompiler.optionToListCompiler encUnary).comp (pairFst action)))
  let moved := NativeCompiler.intMove.comp
    ((Channel.answerPosCompiler.comp channel).pair (pairSnd action))
  (appended.pair ((Channel.answerCompiler.comp channel).pair moved)).ofOutputEq fun _ => rfl

private theorem channelsZip_eq_mapIdx (channels : List Channel)
    (querySymbols : List (Option ℕ)) (answerMoves : List SignType) :
    NativeCompiler.listZipWithLeft .zero
        (fun input : (Channel × Option ℕ) × SignType => input.1.1.step input.1.2 input.2)
        (NativeCompiler.listZipWithLeft none id channels querySymbols) answerMoves =
      channels.mapIdx fun operation channel =>
        channel.step (querySymbols.getD operation none) (answerMoves.getD operation 0) := by
  induction channels generalizing querySymbols answerMoves with
  | nil => rfl
  | cons channel channels ih =>
      cases querySymbols <;> cases answerMoves
      · simpa [NativeCompiler.listZipWithLeft] using ih [] []
      · simpa [NativeCompiler.listZipWithLeft] using ih [] _
      · simpa [NativeCompiler.listZipWithLeft] using ih _ []
      · simpa [NativeCompiler.listZipWithLeft] using ih _ _

/-- Retained per-channel local updates. The two explicit left-length scans pair query writes and
answer moves with every stored channel, including their defaults. -/
private noncomputable def ICfg.channelsStepCompiler :
    NativeCompiler
      (fun input : ChannelsStepInput =>
        let (channels, querySymbols, answerMoves) := input
        channels.mapIdx fun operation channel =>
          channel.step (querySymbols.getD operation none) (answerMoves.getD operation 0))
      eChannelsStepInput (encList eChannel) :=
  let channels := NativeCompiler.first (encList eChannel)
    (encProd (encList Turing.MultiTapeTM.Universal.eSym) (encList encSign))
  let actions := NativeCompiler.second (encList eChannel)
    (encProd (encList Turing.MultiTapeTM.Universal.eSym) (encList encSign))
  let encChannelSymbol := encProd eChannel Turing.MultiTapeTM.Universal.eSym
  let withQueries := (NativeCompiler.listZipWithLeftCompiler none eChannel
    Turing.MultiTapeTM.Universal.eSym encChannelSymbol
    (NativeCompiler.identity encChannelSymbol)).comp (channels.pair (pairFst actions))
  let channelSymbol := NativeCompiler.first encChannelSymbol encSign
  let channelSymbolStep : NativeCompiler
      (fun ((channel, symbol), move) => channel.step symbol move)
      (encProd encChannelSymbol encSign) eChannel :=
    Channel.stepCompiler.comp
      ((pairFst channelSymbol).pair ((pairSnd channelSymbol).pair
        (NativeCompiler.second encChannelSymbol encSign)))
  let stepped := (NativeCompiler.listZipWithLeftCompiler .zero encChannelSymbol encSign
    eChannel channelSymbolStep).comp (withQueries.pair (pairSnd actions))
  stepped.ofOutputEq fun (channels, querySymbols, answerMoves) =>
    congrArg (encList eChannel) (channelsZip_eq_mapIdx channels querySymbols answerMoves).symm

/-- Retained answer-head reads, executing the named channel-read callback once per channel. -/
private noncomputable def ICfg.answerSymbolsCompiler :
    NativeCompiler ICfg.answerSymbols eICfg
      (encList Turing.MultiTapeTM.Universal.eSym) :=
  (NativeCompiler.listMapCompiler eChannel Turing.MultiTapeTM.Universal.eSym
    Channel.readCompiler).comp
    ICfg.channelsCompiler

/-- Retained work-head reads, executing the named zipper-read callback once per work tape. -/
private noncomputable def ICfg.workSymbolsCompiler :
    NativeCompiler ICfg.workSymbols eICfg
      (encList Turing.MultiTapeTM.Universal.eSym) :=
  NativeCompiler.reads.comp ICfg.workTapesCompiler

/-- Retained first-order transition-key construction. Input, work-tape and answer-channel reads
are all named native scans; the supplied state tag is framed with their results. -/
private noncomputable def ICfg.keyCompiler :
    NativeCompiler (fun input : KeyInput =>
      let (word, cfg, state) := input
      cfg.key word state)
      eKeyInput eKey :=
  let word := NativeCompiler.first (encList encUnary) (encProd eICfg encUnary)
  let tail := NativeCompiler.second (encList encUnary) (encProd eICfg encUnary)
  let cfg := pairFst tail
  let inputHead := NativeCompiler.inputSymbol.comp (word.pair (ICfg.inputPosCompiler.comp cfg))
  ((pairSnd tail).pair (inputHead.pair
    ((ICfg.workSymbolsCompiler.comp cfg).pair (ICfg.answerSymbolsCompiler.comp cfg)))).ofOutputEq
      fun _ => rfl

/-- Retained checked-channel reply installation. The selected channel is replaced by a full
charged list scan; if first-order storage is malformed and too short, the list is unchanged just
as in `List.modify`. -/
noncomputable def ICfg.receiveCompiler (r : ℕ) :
    NativeCompiler
      (fun input : ICfg × (Fin r × (ℕ × List ℕ)) =>
        let (cfg, operation, next, reply) := input
        cfg.receive operation next reply)
      (encProd eICfg (encProd (eOperation r)
        (encProd encUnary (encList encUnary)))) eICfg :=
  let encTail := encProd (eOperation r) (encProd encUnary (encList encUnary))
  let cfg := NativeCompiler.first eICfg encTail
  let tail := NativeCompiler.second eICfg encTail
  let operationNat := (pairFst tail).ofOutputEq (encOut := encUnary)
    (g := fun input : ICfg × (Fin r × (ℕ × List ℕ)) =>
      let (_, operation, _, _) := input
      operation.val)
    fun (_, _, _, _) => rfl
  let nextReply := pairSnd tail
  let updatedChannels := (NativeCompiler.listReplaceUnaryCompiler eChannel).comp
    ((ICfg.channelsCompiler.comp cfg).pair
      (operationNat.pair (Channel.receiveCompiler.comp (pairSnd nextReply))))
  let control := (NativeCompiler.optionSome (encSilentOption encUnary)).comp
    ((NativeCompiler.optionSome encUnary).comp (pairFst nextReply))
  (control.pair ((ICfg.inputPosCompiler.comp cfg).pair
    ((ICfg.workTapesCompiler.comp cfg).pair
      ((ICfg.outputCompiler.comp cfg).pair updatedChannels)))).ofOutputEq
    fun (_, _, _, _) => rfl

/-- Retained first-order local halt, preserving every field except control. -/
private noncomputable def ICfg.haltCompiler : NativeCompiler ICfg.halt eICfg eICfg :=
  let halted := NativeCompiler.const eICfg (encSilentOption (encSilentOption encUnary)) none
  let fields := halted.pair (ICfg.inputPosCompiler.pair
    (ICfg.workTapesCompiler.pair (ICfg.outputCompiler.pair ICfg.channelsCompiler)))
  fields.ofOutputEq fun _ => rfl

/-- Total ordinary-step payload with the explicit inhabited default on query actions. -/
private def Act.stepPayload (action : Act) : StepPayload :=
  Sum.elim id (Function.const QueryPayload default) (eAct_toSum action)

/-- Total query payload with zero tags on ordinary-step actions. -/
private def Act.queryPayload (action : Act) : QueryPayload :=
  Sum.elim (Function.const StepPayload (0, 0)) id (eAct_toSum action)

/-- Retained ordinary-step payload extraction from the actual action constructor tag. -/
private noncomputable def Act.stepPayloadCompiler :
    NativeCompiler Act.stepPayload eAct eStepPayload :=
  (NativeCompiler.sumLeftD default eStepPayload eQueryPayload).ofInputEq eAct_toSum fun _ => rfl

/-- Retained query payload extraction from the actual action constructor tag. -/
private noncomputable def Act.queryPayloadCompiler :
    NativeCompiler Act.queryPayload eAct eQueryPayload :=
  (NativeCompiler.sumRightD (0, 0) eStepPayload eQueryPayload).ofInputEq eAct_toSum fun _ => rfl

private abbrev CommandInput := Desc × (List ℕ × (ICfg × Act))
private abbrev eCommandInput : CommandInput ↪ List Bool :=
  encProd eDesc (encProd (encList encUnary) (encProd eICfg eAct))

private noncomputable def commandDescCompiler :=
  NativeCompiler.first eDesc (encProd (encList encUnary) (encProd eICfg eAct))
private noncomputable def commandTailCompiler :=
  NativeCompiler.second eDesc (encProd (encList encUnary) (encProd eICfg eAct))
private noncomputable def commandCfgCompiler := pairFst (pairSnd commandTailCompiler)
private noncomputable def commandActCompiler := pairSnd (pairSnd commandTailCompiler)
private noncomputable def commandQueryPayloadCompiler :=
  Act.queryPayloadCompiler.comp commandActCompiler

/-- Retained validation of an optional ordinary successor tag. -/
private noncomputable def ICfg.nextIControlCompiler :
    NativeCompiler (fun input : ℕ × Option ℕ => nextIControl input.1 input.2)
      (encProd encUnary Turing.MultiTapeTM.Universal.eSym)
      (encSilentOption Turing.MultiTapeTM.Universal.eSym) :=
  let states := NativeCompiler.first encUnary Turing.MultiTapeTM.Universal.eSym
  let next := NativeCompiler.second encUnary Turing.MultiTapeTM.Universal.eSym
  let hasNext := (NativeCompiler.optionIsSomeTest encUnary).comp next
  let tag := (NativeCompiler.optionGetD 0 encUnary).comp next
  let inRange := NativeCompiler.unaryLtTest.comp (tag.pair states)
  let valid := (NativeCompiler.optionSome Turing.MultiTapeTM.Universal.eSym).comp
    ((NativeCompiler.optionSome encUnary).comp tag)
  let halt := NativeCompiler.const
    (encProd encUnary Turing.MultiTapeTM.Universal.eSym)
    (encSilentOption Turing.MultiTapeTM.Universal.eSym) none
  (NativeCompiler.ite hasNext (NativeCompiler.ite inRange valid halt) halt).ofOutputEq
    fun input => by
      rcases input with ⟨states, next⟩
      cases next with
      | none => rfl
      | some next => by_cases h : next < states <;> simp [nextIControl, h]

/-- Retained ordinary local step on the command input layout. Every field update remains a named
constituent compiler so phase-aware consumers can charge local execution separately. -/
noncomputable def ICfg.localStepCompiler :
    NativeCompiler
      (fun input : Desc × (List ℕ × (ICfg × Act)) =>
        let (description, word, cfg, action) := input
        let (ordinary, querySymbols, answerMoves) :=
          Sum.elim id (Function.const (ℕ × ℕ) default) (eAct_toSum action)
        cfg.step word description.states ordinary querySymbols answerMoves)
      (encProd eDesc (encProd (encList encUnary) (encProd eICfg eAct))) eICfg :=
  let stepPayload := Act.stepPayloadCompiler.comp commandActCompiler
  let ordinary := pairFst stepPayload
  let stepTail := pairSnd stepPayload
  let control := ICfg.nextIControlCompiler.comp
    ((Desc.statesCompiler.comp commandDescCompiler).pair (NativeCompiler.actState.comp ordinary))
  let position := ICfg.inputPosCompiler.comp commandCfgCompiler
  let inputHead := NativeCompiler.inputSymbol.comp
    ((pairFst commandTailCompiler).pair position)
  let movedInput := NativeCompiler.moveInput.comp
    (position.pair (inputHead.pair (NativeCompiler.actInputMove.comp ordinary)))
  let movedWork := NativeCompiler.applyTapes.comp
    ((ICfg.workTapesCompiler.comp commandCfgCompiler).pair
      (NativeCompiler.actWorkActions.comp ordinary))
  let output := (NativeCompiler.listAppendCompiler encUnary).comp
    ((ICfg.outputCompiler.comp commandCfgCompiler).pair
      ((NativeCompiler.optionToListCompiler encUnary).comp
        (NativeCompiler.actOutput.comp ordinary)))
  let channels := ICfg.channelsStepCompiler.comp
    ((ICfg.channelsCompiler.comp commandCfgCompiler).pair
      ((pairFst stepTail).pair (pairSnd stepTail)))
  (control.pair (movedInput.pair (movedWork.pair (output.pair channels)))).ofOutputEq
    fun input => by
      rcases input with ⟨_, _, _, action⟩
      cases action <;> rfl

/-- Retained validated query path. Invalid description counts, operation tags and successor tags
emit the exact locally halted command word. -/
private noncomputable def ICfg.queryCommandWordCompiler (r : ℕ) :
    NativeCompiler
      (fun input : CommandInput =>
        let (description, _word, cfg, action) := input
        let (operation, next) := Act.queryPayload action
        if description.operations = r then
          if operation < r then
            if next < description.states then
              true :: encProd encUnary
                (encProd (encList encUnary) (encProd encUnary eICfg))
                (operation, (cfg.channels.getD operation Channel.blank).query, next, cfg)
            else false :: eICfg cfg.halt
          else false :: eICfg cfg.halt
        else false :: eICfg cfg.halt)
      eCommandInput encBits :=
  let operation := pairFst commandQueryPayloadCompiler
  let next := pairSnd commandQueryPayloadCompiler
  let request := Channel.queryCompiler.comp
    ((NativeCompiler.listGetDUnary Channel.blank eChannel).comp
      ((ICfg.channelsCompiler.comp commandCfgCompiler).pair operation))
  let queryWord := prefixEncodedBit true
    (operation.pair (request.pair (next.pair commandCfgCompiler)))
  let haltWord := prefixEncodedBit false (ICfg.haltCompiler.comp commandCfgCompiler)
  let countEqual : NativeCompiler (fun input : ℕ × ℕ => decide (input.1 = input.2))
      (encProd encUnary encUnary) encTest :=
    (NativeCompiler.wordEqTest encUnary).ofOutputEq fun _ => by
      simp only [encUnary.injective.eq_iff]
  let countMatches := countEqual.comp
    ((Desc.operationsCompiler.comp commandDescCompiler).pair
      (NativeCompiler.const eCommandInput encUnary r))
  let operationInRange := NativeCompiler.unaryLtTest.comp
    (operation.pair (NativeCompiler.const eCommandInput encUnary r))
  let nextInRange := NativeCompiler.unaryLtTest.comp
    (next.pair (Desc.statesCompiler.comp commandDescCompiler))
  let assembled := NativeCompiler.ite countMatches
    (NativeCompiler.ite operationInRange
      (NativeCompiler.ite nextInRange queryWord haltWord) haltWord) haltWord
  assembled.ofOutputEq fun input => by
    rcases input with ⟨description, _, _, action⟩
    by_cases h1 : description.operations = r <;>
      by_cases h2 : (Act.queryPayload action).1 < r <;>
      by_cases h3 : (Act.queryPayload action).2 < description.states <;>
      simp [h1, h2, h3]

/-- Retained action-constructor dispatch test on the complete command input. -/
private noncomputable def ICfg.isQueryCompiler :
    NativeCompiler (fun input : CommandInput =>
      let (_description, _word, _cfg, action) := input
      (eAct_toSum action).isRight)
      eCommandInput Turing.MultiTapeTM.encTest :=
  NativeCompiler.boolToTest.comp
    (((NativeCompiler.sumTag eStepPayload eQueryPayload).ofInputEq eAct_toSum fun _ => rfl).comp
      commandActCompiler)

/-- Retained exact action interpreter. Constructor dispatch, local execution and validated query
execution are assembled from named internal constituent machines so their separate costs remain in
the aggregate accounting. -/
noncomputable def ICfg.commandCompiler (r : ℕ) :
    NativeCompiler
      (fun input : Desc × (List ℕ × (ICfg × Act)) =>
        let (description, word, cfg, action) := input
        cfg.command r description word action)
      (encProd eDesc (encProd (encList encUnary) (encProd eICfg eAct))) (eCommand r) :=
  let assembled := NativeCompiler.ite ICfg.isQueryCompiler
    (ICfg.queryCommandWordCompiler r) (prefixEncodedBit false ICfg.localStepCompiler)
  assembled.ofOutputEq fun input => by
    rcases input with ⟨description, _, _, action⟩
    cases action with
    | step ordinary querySymbols answerMoves => rfl
    | query operation next =>
        by_cases h1 : description.operations = r <;>
          by_cases h2 : operation < r <;>
          by_cases h3 : next < description.states <;>
          simp [ICfg.command, Act.queryPayload, h1, h2, h3, eCommand, Command.equivSum, eOperation]

/-- Retained selection of one explicitly stored probabilistic branch. -/
private noncomputable def Branches.getCompiler :
    NativeCompiler (fun input : Branches × Bool => input.1.get input.2)
      (encProd eBranches encBool) eAct :=
  let branches := NativeCompiler.first eBranches encBool
  let coin := NativeCompiler.second eBranches encBool
  let falseBranch := (NativeCompiler.first eAct eAct).ofInputEq (encIn := eBranches)
    (fun b : Branches => (b.falseBranch, b.trueBranch)) fun _ => rfl
  let trueBranch := (NativeCompiler.second eAct eAct).ofInputEq (encIn := eBranches)
    (fun b : Branches => (b.falseBranch, b.trueBranch)) fun _ => rfl
  (NativeCompiler.ite (NativeCompiler.boolToTest.comp coin)
    (trueBranch.comp branches) (falseBranch.comp branches)).ofOutputEq fun input => by
      rcases input with ⟨_, coin⟩
      cases coin <;> rfl

/-- Retained active-control key construction on the complete `commandAt` input layout. -/
private noncomputable def ICfg.commandAtKeyCompiler :
    NativeCompiler
      (fun input : CommandAtInput =>
        let (_description, word, cfg, _coin) := input
        cfg.key word ((cfg.control.getD none).getD 0))
      eCommandAtInput eKey :=
  let tail := NativeCompiler.second eDesc
    (encProd (encList encUnary) (encProd eICfg encBool))
  let cfg := pairFst (pairSnd tail)
  let inner := (NativeCompiler.optionGetD none Turing.MultiTapeTM.Universal.eSym).comp
    (ICfg.controlCompiler.comp cfg)
  let state := (NativeCompiler.optionGetD 0 encUnary).comp inner
  ICfg.keyCompiler.comp ((pairFst tail).pair (cfg.pair state))

/-- Retained first-match lookup stage on the complete `commandAt` input layout. -/
noncomputable opaque ICfg.commandAtLookupCompiler :
    NativeCompiler
      (fun input : Desc × (List ℕ × (ICfg × Bool)) =>
        let (description, word, cfg, _coin) := input
        NativeCompiler.firstMatch
          (description.table, cfg.key word ((cfg.control.getD none).getD 0)))
      eCommandAtInput (encSilentOption eBranches) :=
  let description := NativeCompiler.first eDesc
    (encProd (encList encUnary) (encProd eICfg encBool))
  let table := Desc.tableCompiler.comp description
  (NativeCompiler.firstMatchCompiler eKey eBranches).comp
    (table.pair ICfg.commandAtKeyCompiler)

/-- One `commandAt` input paired with its already-computed first-match result. -/
def commandAtFromLookup (r : ℕ) :
    (Desc × (List ℕ × (ICfg × Bool))) × Option Branches → Command r
  | ((description, word, cfg, coin), lookup) =>
      match cfg.control with
      | none => .local cfg
      | some none => .local cfg.halt
      | some (some _) =>
          match lookup with
          | none => .local cfg.halt
          | some branches => cfg.command r description word (branches.get coin)

/-- The source `commandAt` function factors through one captured first-match result. -/
theorem commandAtFromLookup_firstMatch (r : ℕ)
    (input : Desc × (List ℕ × (ICfg × Bool))) :
    let (description, word, cfg, coin) := input
    commandAtFromLookup r (input, NativeCompiler.firstMatch
      (description.table, cfg.key word ((cfg.control.getD none).getD 0))) =
      cfg.commandAt r description word coin := by
  rcases input with ⟨description, word, cfg, coin⟩
  cases hcontrol : cfg.control with
  | none => simp [commandAtFromLookup, ICfg.commandAt, hcontrol]
  | some control =>
      cases control with
      | none => simp [commandAtFromLookup, ICfg.commandAt, hcontrol]
      | some state =>
          cases hfind : description.table.find?
              (fun entry => decide (entry.1 = cfg.key word state)) <;>
            simp [commandAtFromLookup, ICfg.commandAt, hcontrol,
              Turing.MultiTapeTM.Internal.NativeCompiler.firstMatch, hfind]

/-- Execute key construction and the table scan once, then retain the result beside the original
input for all later tag and coin-dispatch stages. -/
noncomputable def ICfg.commandAtLookupStageCompiler :
    NativeCompiler
      (fun input : Desc × (List ℕ × (ICfg × Bool)) =>
        let (description, word, cfg, coin) := input
        ((description, word, cfg, coin), NativeCompiler.firstMatch
          (description.table, cfg.key word ((cfg.control.getD none).getD 0))))
      eCommandAtInput eCommandAtLookupInput :=
  (NativeCompiler.identity eCommandAtInput).pair ICfg.commandAtLookupCompiler

/-- Retained coin-selection stage consuming a captured lookup result. The inhabited default is
used only on the branch guarded by the enclosing post-lookup compiler's presence test. -/
private noncomputable def ICfg.commandAtActionCompiler :
    NativeCompiler
      (fun input : CommandAtLookupInput =>
        let ((_description, _word, _cfg, coin), lookup) := input
        lookup.getD default |>.get coin)
      eCommandAtLookupInput eAct :=
  let coin := pairSnd (pairSnd (pairSnd
    (NativeCompiler.first eCommandAtInput (encSilentOption eBranches))))
  let branches := (NativeCompiler.optionGetD default eBranches).comp
    (NativeCompiler.second eCommandAtInput (encSilentOption eBranches))
  Branches.getCompiler.comp (branches.pair coin)

/-- Retained tag/coin/command stages after lookup has been captured. This machine performs no key
construction or table scan. -/
noncomputable def ICfg.commandAtFromLookupCompiler (r : ℕ) :
    NativeCompiler (commandAtFromLookup r)
      eCommandAtLookupInput (eCommand r) :=
  let original := NativeCompiler.first eCommandAtInput (encSilentOption eBranches)
  let lookup := NativeCompiler.second eCommandAtInput (encSilentOption eBranches)
  let originalTail := pairSnd original
  let cfg := pairFst (pairSnd originalTail)
  let control := ICfg.controlCompiler.comp cfg
  let hasControl := (NativeCompiler.optionIsSomeTest Turing.MultiTapeTM.Universal.eSym).comp control
  let inner := (NativeCompiler.optionGetD none Turing.MultiTapeTM.Universal.eSym).comp control
  let hasState := (NativeCompiler.optionIsSomeTest encUnary).comp inner
  let hasEntry := (NativeCompiler.optionIsSomeTest eBranches).comp lookup
  let activeCommand := (ICfg.commandCompiler r).comp
    ((pairFst original).pair ((pairFst originalTail).pair (cfg.pair ICfg.commandAtActionCompiler)))
  let encQuery := encProd (eOperation r)
    (encProd (encList encUnary) (encProd encUnary eICfg))
  let keepCommand : NativeCompiler
      (fun input : CommandAtLookupInput =>
        let ((_, _, cfg, _), _) := input
        Command.local cfg)
      eCommandAtLookupInput (eCommand r) :=
    ((NativeCompiler.sumInl eICfg encQuery).comp cfg).ofOutputEq fun ((_, _, _, _), _) => rfl
  let haltCommand : NativeCompiler
      (fun input : CommandAtLookupInput =>
        let ((_, _, cfg, _), _) := input
        Command.local cfg.halt)
      eCommandAtLookupInput (eCommand r) :=
    ((NativeCompiler.sumInl eICfg encQuery).comp (ICfg.haltCompiler.comp cfg)).ofOutputEq
      fun ((_, _, _, _), _) => rfl
  let assembled := NativeCompiler.ite hasControl
    (NativeCompiler.ite hasState (NativeCompiler.ite hasEntry activeCommand haltCommand)
      haltCommand) keepCommand
  assembled.ofOutputEq fun input => by
    rcases input with ⟨⟨_, _, cfg, _⟩, lookup⟩
    cases hcontrol : cfg.control with
    | none => simp [commandAtFromLookup, hcontrol]
    | some control =>
        cases control with
        | none => simp [commandAtFromLookup, hcontrol]
        | some state => cases lookup <;> simp [commandAtFromLookup, hcontrol]

/-- Retained complete table/action interpreter with exactly one first-match table scan. The lookup
stage and the post-lookup tag/coin/local-command stage remain separately chargeable. -/
noncomputable def ICfg.commandAtCompiler (r : ℕ) :
    NativeCompiler
      (fun input : Desc × (List ℕ × (ICfg × Bool)) =>
        let (description, word, cfg, coin) := input
        cfg.commandAt r description word coin)
      eCommandAtInput (eCommand r) :=
  ((ICfg.commandAtFromLookupCompiler r).comp ICfg.commandAtLookupStageCompiler).ofOutputEq
    fun input => congrArg (eCommand r) (commandAtFromLookup_firstMatch r input).symm

/-- Retained initialization of the nested optional control. Invalid initial tags enter the
explicit trap control `some none`. -/
private noncomputable def ICfg.initControlCompiler :
    NativeCompiler (fun d : Desc => some ((Fin.ofNat? d.states d.q₀).map Fin.val))
      eDesc (encSilentOption (encSilentOption encUnary)) :=
  let initialAndStates := Desc.initialCompiler.pair Desc.statesCompiler
  let inRange := NativeCompiler.unaryLtTest.comp initialAndStates
  let valid := (NativeCompiler.optionSome encUnary).comp Desc.initialCompiler
  let invalid := NativeCompiler.const eDesc (encSilentOption encUnary) none
  let inner := NativeCompiler.ite inRange valid invalid
  ((NativeCompiler.optionSome (encSilentOption encUnary)).comp inner).ofOutputEq fun d => by
    by_cases h : d.q₀ < d.states
    · simp [h, Fin.ofNat?_eq_some_of_lt]
    · simp [h, Fin.ofNat?_eq_none_of_not_lt]

/-- Retained initialization of the blank work-tape list. -/
private noncomputable def ICfg.initWorkTapesCompiler :
    NativeCompiler (fun d : Desc => List.replicate d.tapes blankTape)
      eDesc (encList Turing.MultiTapeTM.Universal.eTape) :=
  let blank := NativeCompiler.const eDesc Turing.MultiTapeTM.Universal.eTape blankTape
  (NativeCompiler.replicateUnaryCompiler Turing.MultiTapeTM.Universal.eTape).comp
    (blank.pair Desc.tapesCompiler)

/-- Retained initialization of the blank channel list. -/
private noncomputable def ICfg.initChannelsCompiler :
    NativeCompiler (fun d : Desc => List.replicate d.operations Channel.blank)
      eDesc (encList eChannel) :=
  let blank := NativeCompiler.const eDesc eChannel Channel.blank
  (NativeCompiler.replicateUnaryCompiler eChannel).comp
    (blank.pair Desc.operationsCompiler)

/-- Retained exact initialization from a probabilistic description to first-order storage. -/
noncomputable def ICfg.initCompiler : NativeCompiler ICfg.init eDesc eICfg :=
  let inputPos := NativeCompiler.const eDesc encNat 1
  let output := NativeCompiler.const eDesc (encList encUnary) []
  let fields := ICfg.initControlCompiler.pair
    (inputPos.pair (ICfg.initWorkTapesCompiler.pair
      (output.pair ICfg.initChannelsCompiler)))
  fields.ofOutputEq fun _ => rfl

end Turing.MultiTapePTM.Universal
