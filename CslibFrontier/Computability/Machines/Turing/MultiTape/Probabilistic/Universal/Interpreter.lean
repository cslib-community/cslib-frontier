/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Universal.FirstOrder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportCongr
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases
import Init.Data.List.Nat.Modify

/-!
# Fixed-channel oracle interpretation and traffic accounting

The word program `run r` interprets a runtime `Desc` over the fixed operations `Fin r`.
It validates the description's operation count and the selected operation tag. A count mismatch
returns the empty word and preserves the handler state. On a matching count, the typed program
agrees with `Desc.runOracle`, including the joint law of the output and final handler state.

Requests and replies on each Boolean channel encode lists of naturals using framed unary
symbols. After `fuel` source instructions the machine can observe at most `fuel` reply symbols.
The run copies at most `RunInput.replyBits` bits of each reply. A single unary symbol can be
arbitrarily long, so the typed correspondence assumes that these bits contain the encoding of
the observable symbols for every supported handler reply. The codec answers malformed requests
locally.

The traffic bounds on the word program count private coins, calls, request symbols and
encoded bits, and the source-symbol and encoded-bit reply prefixes. The runtime word includes
one framed copy of the supplied description followed by the clock, input and reply budget.
`Turing.MultiTapePTM.Universal.NativeInterpreter.artifact` provides the retained machine,
its installed description and its construction clock. Executing a separately installed handler
has its own costs.

## Main definitions

* `Turing.MultiTapePTM.Universal.RunInput`: descriptor, source clock, input and reply-code budget.
* `Turing.MultiTapePTM.Universal.runParameterSize`: the non-description runtime-data coordinate.
* `Turing.MultiTapePTM.Universal.Channel`, `.ICfg`: first-order interpreter storage.
* `Turing.MultiTapePTM.Universal.run`: fixed-`Fin r` Boolean-channel interpretation.
* `Turing.MultiTapePTM.Universal.wordCodec`: unary-list word view of source oracle channels.

## Main results

* `Turing.MultiTapePTM.Universal.runWith_eq_runOracle`: exact joint output/state semantics.
* `Turing.MultiTapePTM.Universal.isCostBounded_run_privateCoins`: source fuel bounds private coins.
* `Turing.MultiTapePTM.Universal.isQueryBounded_run`: source fuel bounds physical calls.
* `Turing.MultiTapePTM.Universal.queriesSatisfy_run_requestBounds`: canonical source requests and
  their source-symbol and encoded-bit bounds.
* `Turing.MultiTapePTM.Universal.runInputSize_eq_framed`: the exact framed partition of the
  supplied descriptor and the other runtime parameters.

## References

The fixed-channel interpreter and its componentwise accounting are original to this module.
-/

@[expose] public section

namespace Turing.MultiTapePTM.Universal

open Cslib Cslib.Probability Turing.MultiTapeMachine
  Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Runtime input to the fixed interpreter. `fuel` counts source oracle-machine instructions;
`replyBits` separately bounds the Boolean prefix copied from each encoded external reply. -/
structure RunInput where
  /-- Supplied first-order oracle-machine description. -/
  desc : Desc
  /-- Number of source instructions to interpret. -/
  fuel : ℕ
  /-- Source input word. -/
  input : List ℕ
  /-- Maximum Boolean prefix copied from each encoded reply. -/
  replyBits : ℕ

/-- Runtime inputs are encoded in field order, with both numeric budgets in unary. -/
enc_structure eRunInput : RunInput where
  desc : eDesc, fuel : encUnary, input : (encList encUnary), replyBits : encUnary

/-- Encoding of the runtime source clock, source input and reply-copy budget after the separately
framed supplied description. -/
def eRunParameters : (ℕ × (List ℕ × ℕ)) ↪ List Bool :=
  encProd encUnary (encProd (encList encUnary) encUnary)

/-- The supplied descriptor's unary model-code size. This exposes its source/adversary program
size even though the descriptor is runtime data here. Hardwiring it moves this charge into the
generated static program rather than counting it in both coordinates. -/
def suppliedDescSize (i : RunInput) : ℕ := descLen i.desc

/-- The encoded runtime input size. This includes the supplied descriptor, source input, unary
clock and unary reply-code prefix budget exactly once, but not the fixed interpreter code. -/
def runInputSize (i : RunInput) : ℕ := (eRunInput i).length

/-- Exact size of the non-description runtime-data tail: source clock, source input and encoded
reply-prefix budget. This and the framed supplied description partition `eRunInput`; do not add
`suppliedDescSize` to `runInputSize`, which already contains both. -/
def runParameterSize (i : RunInput) : ℕ :=
  (eRunParameters (i.fuel, i.input, i.replyBits)).length

/-- The encoded runtime input is the framed supplied description followed by the remaining
runtime parameters. The factor `2` and delimiter bit are the actual `encProd` framing charge; in
particular, the supplied description is already included in `runInputSize`. -/
theorem runInputSize_eq_framed (i : RunInput) :
    runInputSize i = 2 * suppliedDescSize i + 1 + runParameterSize i := by
  simp only [runInputSize, suppliedDescSize, runParameterSize, eRunInput_apply,
    eRunParameters, descLen, length_encProd]

/-- Maximum unary framed bits in one encoded request. Each request has at most `fuel` symbols, and
every symbol written into a request buffer comes from the supplied description. This is a traffic
size coordinate, not a claim that encoding or copying the request takes constant time. -/
def encodedRequestBound (i : RunInput) : ℕ :=
  i.fuel * (2 * suppliedDescSize i + 1)

/-- Every pending channel request has at most `steps` source symbols, each bounded by
`descLen d`. -/
private def ICfg.RequestInv (d : Desc) (steps : ℕ) (cfg : ICfg) : Prop :=
  ∀ channel ∈ cfg.channels,
    channel.query.length ≤ steps ∧ ∀ symbol ∈ channel.query, symbol ≤ descLen d

/-- Blank interpreter channels satisfy the initial request invariant. -/
private theorem ICfg.requestInv_init (d : Desc) : (ICfg.init d).RequestInv d 0 := by
  intro channel hchannel
  simp only [ICfg.init] at hchannel
  rw [List.eq_of_mem_replicate hchannel]
  simp [Channel.blank]

/-- Either branch selected from a stored table entry is encoded within the complete supplied
description. -/
private theorem length_selectedAct_le {d : Desc} {entry : Key × Branches}
    (hentry : entry ∈ d.table) (coin : Bool) :
    (eAct (entry.2.get coin)).length ≤ descLen d := by
  have hentryLength := length_le_encList_of_mem (encProd eKey eBranches) hentry
  cases coin <;>
    enc_len [descLen, eDesc_apply, eBranches_apply, Branches.get_false, Branches.get_true]
      at hentryLength ⊢

/-- Every request symbol written by a selected stored action is bounded by the supplied
description's encoded length. -/
private theorem querySymbol_le_descLen {d : Desc} {entry : Key × Branches} {coin : Bool}
    {ordinary : Turing.MultiTapeTM.Universal.Act} {querySymbols : List (Option ℕ)}
    {answerMoves : List SignType} (hentry : entry ∈ d.table)
    (haction : entry.2.get coin = .step ordinary querySymbols answerMoves) :
    ∀ symbol ∈ querySymbols, symbol.getD 0 ≤ descLen d := by
  intro symbol hsymbol
  have hsymbolLength := length_le_encList_of_mem Turing.MultiTapeTM.Universal.eSym hsymbol
  have hvalueLength := Turing.MultiTapeTM.Universal.getD_le_length_eSym symbol
  have hactionLength := length_selectedAct_le hentry coin
  rw [haction] at hactionLength
  enc_len [eAct_apply, eActPayload, eAct_toSum] at hactionLength ⊢

/-- The request invariant is monotone in the step index. -/
private theorem ICfg.RequestInv.mono {d : Desc} {steps steps' : ℕ} {cfg : ICfg}
    (h : cfg.RequestInv d steps) (hle : steps ≤ steps') : cfg.RequestInv d steps' :=
  fun channel hchannel => ⟨(h channel hchannel).1.trans hle, (h channel hchannel).2⟩

/-- Local halting preserves the request invariant while permitting the step index to advance. -/
private theorem ICfg.RequestInv.halt {d : Desc} {steps : ℕ} {cfg : ICfg}
    (h : cfg.RequestInv d steps) : cfg.halt.RequestInv d (steps + 1) :=
  h.mono (Nat.le_succ steps)

/-- Installing a reply clears one request and preserves the invariant on every other channel. -/
private theorem ICfg.RequestInv.receive {d : Desc} {steps : ℕ} {cfg : ICfg} {r : ℕ}
    (h : cfg.RequestInv d steps) (operation : Fin r) (next : ℕ) (reply : List ℕ) :
    (cfg.receive operation next reply).RequestInv d (steps + 1) := by
  intro channel hchannel
  simp only [ICfg.receive] at hchannel
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hchannel
  rw [List.length_modify] at hi
  rw [List.getElem_modify]
  split_ifs
  · simp [Channel.receive]
  · exact (h.mono (Nat.le_succ steps)) _ (List.getElem_mem hi)

/-- A local source step advances the request-length bound by one and preserves the symbol bound when
each stored write symbol is bounded by the supplied description. -/
private theorem ICfg.RequestInv.step {d : Desc} {input : List ℕ} {cfg : ICfg} {steps : ℕ}
    (h : cfg.RequestInv d steps) (ordinary : Turing.MultiTapeTM.Universal.Act)
    (querySymbols : List (Option ℕ)) (answerMoves : List SignType)
    (hquerySymbols : ∀ symbol ∈ querySymbols, symbol.getD 0 ≤ descLen d) :
    (cfg.step input d.states ordinary querySymbols answerMoves).RequestInv d (steps + 1) := by
  intro channel hchannel
  simp only [ICfg.step] at hchannel
  obtain ⟨index, hindex, rfl⟩ := List.mem_mapIdx.mp hchannel
  obtain ⟨hlen, hsym⟩ := h cfg.channels[index] (List.getElem_mem hindex)
  constructor
  · cases querySymbols.getD index none <;> simp [Channel.step] <;> omega
  · intro symbol hsymbol
    simp only [Channel.step, List.mem_append, Option.mem_toList] at hsymbol
    rcases hsymbol with hmem | hwrite
    · exact hsym symbol hmem
    · rcases List.getD_mem_or querySymbols index none with hq | hdef
      · simpa only [hwrite, Option.getD_some] using hquerySymbols _ hq
      · rw [hdef] at hwrite
        contradiction

/-- A channel read with a default blank record inherits both request bounds. -/
private theorem ICfg.RequestInv.getD {d : Desc} {steps : ℕ} {cfg : ICfg}
    (h : cfg.RequestInv d steps) (index : ℕ) :
    (cfg.channels.getD index .blank).query.length ≤ steps ∧
      ∀ symbol ∈ (cfg.channels.getD index .blank).query, symbol ≤ descLen d := by
  rcases List.getD_mem_or cfg.channels index .blank with hmem | hblank
  · exact h _ hmem
  · rw [hblank]
    simp [Channel.blank]

/-- A decoded command at loop index `steps` either produces storage satisfying `RequestInv` at
`steps + 1`, or exposes a request bounded at `steps` with symbols bounded by `descLen d`. -/
private def Command.RequestInv {r : ℕ} (d : Desc) (steps : ℕ) : Command r → Prop
  | .local next => next.RequestInv d (steps + 1)
  | .query _ request _ pending =>
      pending.RequestInv d steps ∧
        request.length ≤ steps ∧ ∀ symbol ∈ request, symbol ≤ descLen d

/-- Every decoded command selected from bounded interpreter storage satisfies
`Command.RequestInv`. -/
private theorem ICfg.commandAt_requestInv {d : Desc} {input : List ℕ} {cfg : ICfg}
    {steps : ℕ} (h : cfg.RequestInv d steps) (r : ℕ) (coin : Bool) :
    (cfg.commandAt r d input coin).RequestInv d steps := by
  cases hcontrol : cfg.control with
  | none =>
    simpa only [ICfg.commandAt, hcontrol, Command.RequestInv] using h.mono (Nat.le_succ steps)
  | some control =>
    cases control with
    | none => simpa only [ICfg.commandAt, hcontrol, Command.RequestInv] using h.halt
    | some state =>
      simp only [ICfg.commandAt, hcontrol]
      cases hfind : d.table.find? (fun entry => entry.1 = cfg.key input state) with
      | none => simpa only [hfind, Command.RequestInv] using h.halt
      | some entry =>
        have hentry : entry ∈ d.table := List.mem_of_find?_eq_some hfind
        cases haction : entry.2.get coin with
        | step ordinary querySymbols answerMoves =>
          simp only [haction, ICfg.command, Command.RequestInv]
          exact h.step ordinary querySymbols answerMoves (querySymbol_le_descLen hentry haction)
        | query operation next =>
          simp only [haction, ICfg.command]
          split_ifs
          · exact ⟨h, h.getD operation⟩
          all_goals exact h.halt

/-- Proof relation between a decoded first-order command and the selected native action. -/
private inductive CommandCorresponds (d : Desc) (input : List ℕ) (cfg : ICfg) :
    Command d.operations →
      Turing.MultiTapeMachine.Action d.tapes ℕ (Option (Fin d.states))
        (Fin d.operations) → Prop where
  | isLocal (next : ICfg) (ordinary : Turing.Action d.tapes ℕ (Option (Fin d.states)))
      (querySymbols : Fin d.operations → Option ℕ) (answerMoves : Fin d.operations → SignType)
      (hvalid : next.Valid d input)
      (heq : next.toConfig d input =
        (cfg.toConfig d input).step ordinary querySymbols answerMoves) :
      CommandCorresponds d input cfg (.local next) (.step ordinary querySymbols answerMoves)
  | isQuery (operation : Fin d.operations) (request : List ℕ) (next : ℕ)
      (hnext : next < d.states)
      (hrequest : request = ((cfg.toConfig d input).channels operation).queryBuffer) :
      CommandCorresponds d input cfg (.query operation request next cfg)
        (.query operation (some ⟨next, hnext⟩))

/-- Decoding a valid live configuration selects exactly the native description action. -/
private theorem ICfg.commandAt_corresponds {d : Desc} {input : List ℕ} {cfg : ICfg}
    (h : cfg.Valid d input) {state : ℕ} (hcontrol : cfg.control = some (some state))
    (hstate : state < d.states) (coin : Bool) :
    CommandCorresponds d input cfg (cfg.commandAt d.operations d input coin)
      (d.toMachine.tr (some ⟨state, hstate⟩)
        (cfg.toConfig d input).tapes.inputSymbol
        (cfg.toConfig d input).tapes.workTapeSymbols
        (cfg.toConfig d input).answerSymbols coin) := by
  have hhalt : CommandCorresponds d input cfg (.local cfg.halt)
      (haltAction d.tapes d.states d.operations) :=
    .isLocal cfg.halt
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }
      (fun _ => none) (fun _ => 0) h.halt (cfg.toConfig_halt h)
  simp only [Desc.toMachine_tr, Desc.action, ICfg.commandAt, hcontrol]
  rw [← ICfg.key_toConfig h state]
  cases hfind : d.table.find? (fun entry => entry.1 = cfg.key input state) with
  | none => exact hhalt
  | some entry =>
    simp only
    cases haction : entry.2.get coin with
    | step ordinary querySymbols answerMoves =>
      simp only [ICfg.command, Act.toAction_step]
      exact .isLocal (cfg.step input d.states ordinary querySymbols answerMoves)
        (localAction d.tapes d.states ordinary)
        (fun operation => querySymbols.getD operation.val none)
        (fun operation => answerMoves.getD operation.val 0)
        (h.step ordinary querySymbols answerMoves)
        (cfg.toConfig_step h ordinary querySymbols answerMoves)
    | query operation next =>
      simp only [ICfg.command, Act.toAction, ↓reduceDIte]
      split_ifs with hop hnext
      · exact .isQuery ⟨operation, hop⟩ (cfg.channels.getD operation .blank).query next hnext rfl
      · exact hhalt
      · exact hhalt

/-- Execute a decoded typed command, truncating an external reply to the source-symbol budget. -/
private noncomputable def runCommand {r : ℕ} (fuel : ℕ) :
    Command r → ProbOracleComp (fun _ : Fin r × List ℕ => List ℕ) ICfg
  | .local next => pure next
  | .query operation request next pending => do
      let reply ← ProbOracleComp.query (operation, request)
      pure (pending.receive operation next (List.take fuel reply))

/-- The decoded and native commands selected by one coin have the same typed program. -/
private theorem ICfg.commandAt_program_eq {d : Desc} {input : List ℕ} {cfg : ICfg}
    (h : cfg.Valid d input) {state : ℕ} (hcontrol : cfg.control = some (some state))
    (hstate : state < d.states) (coin : Bool) (fuel : ℕ) :
    (do
      let next ← runCommand fuel (cfg.commandAt d.operations d input coin)
      pure (next.toConfig d input)) =
      (match d.toMachine.tr (some ⟨state, hstate⟩)
          (cfg.toConfig d input).tapes.inputSymbol
          (cfg.toConfig d input).tapes.workTapeSymbols
          (cfg.toConfig d input).answerSymbols coin with
      | .step ordinary querySymbols answerMoves =>
          pure ((cfg.toConfig d input).step ordinary querySymbols answerMoves)
      | .query operation next => do
          let reply ← ProbOracleComp.query
            (spec := fun _ : Fin d.operations × List ℕ => List ℕ)
            (operation, ((cfg.toConfig d input).channels operation).queryBuffer)
          pure ((cfg.toConfig d input).receive operation next (List.take fuel reply))) := by
  have hcorr := cfg.commandAt_corresponds h hcontrol hstate coin
  generalize hcommand : cfg.commandAt d.operations d input coin = command at hcorr ⊢
  generalize haction : d.toMachine.tr (some ⟨state, hstate⟩)
      (cfg.toConfig d input).tapes.inputSymbol
      (cfg.toConfig d input).tapes.workTapeSymbols
      (cfg.toConfig d input).answerSymbols coin = action at hcorr ⊢
  cases hcorr with
  | isLocal next ordinary querySymbols answerMoves hvalid heq =>
    simp only [runCommand, pure_bind, heq]
  | isQuery operation request next hnext hrequest =>
    simp only [runCommand, hrequest, bind_assoc, pure_bind,
      ICfg.toConfig_receive h operation hnext]

/-- Typed source-channel execution of one interpreted instruction. Replies are truncated to the
maximum source-symbol prefix that a `fuel`-instruction run can inspect. -/
private noncomputable def sourceStep (d : Desc) (input : List ℕ) (fuel : ℕ)
    (cfg : ICfg) :
    ProbOracleComp (fun _ : Fin d.operations × List ℕ => List ℕ) ICfg := do
  match cfg.control with
  | none => pure cfg
  | some _ =>
    let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
    runCommand fuel (cfg.commandAt d.operations d input coin)

/-- A command corresponding to a native action preserves the first-order storage invariant for
every possible oracle reply. -/
private theorem runCommand_valid {d : Desc} {input : List ℕ} {cfg : ICfg}
    (h : cfg.Valid d input) {command : Command d.operations}
    {action : Turing.MultiTapeMachine.Action d.tapes ℕ (Option (Fin d.states))
      (Fin d.operations)} (hcorr : CommandCorresponds d input cfg command action)
    (fuel : ℕ) :
    ∀ next ∈ (runCommand fuel command).support, next.Valid d input := by
  intro result hresult
  cases hcorr with
  | isLocal next _ _ _ hvalid _ =>
    supp_cases hresult [runCommand]
    exact hvalid
  | isQuery operation _ next hnext _ =>
    supp_cases hresult [runCommand] with ⟨reply, -, rfl⟩
    exact h.receive operation hnext (List.take fuel reply)

/-- Every possible typed source-channel step preserves valid interpreter storage. -/
private theorem ICfg.sourceStep_valid {d : Desc} {input : List ℕ} {cfg : ICfg}
    (h : cfg.Valid d input) (fuel : ℕ) :
    ∀ next ∈ (sourceStep d input fuel cfg).support, next.Valid d input := by
  intro next hnext
  cases hcontrol : cfg.control with
  | none =>
    supp_cases hnext [sourceStep, hcontrol]
    exact h
  | some control =>
    supp_cases hnext [sourceStep, hcontrol] with ⟨coin, -, hnext⟩
    cases control with
    | none =>
      supp_cases hnext [ICfg.commandAt, hcontrol, runCommand]
      exact h.halt
    | some state =>
      have hstate : state < d.states := h.control state hcontrol
      exact runCommand_valid h (cfg.commandAt_corresponds h hcontrol hstate coin) fuel next hnext

/-- One typed interpreter step, read as a native configuration, is one native description step
whose external reply is truncated to the source-symbol prefix budget. -/
private theorem ICfg.sourceStep_toConfig {d : Desc} {input : List ℕ} {cfg : ICfg}
    (h : cfg.Valid d input) (fuel : ℕ) :
    (do
      let next ← sourceStep d input fuel cfg
      pure (next.toConfig d input)) =
      d.toMachine.runConfigFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun operation request => List.take fuel <$>
          ProbOracleComp.query (operation, request)) 1 (cfg.toConfig d input) := by
  cases hcontrol : cfg.control with
  | none =>
    simp only [sourceStep, hcontrol, MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom,
      ICfg.toConfig_state, decodeControl, pure_bind]
  | some control =>
    cases control with
    | none =>
      simp only [sourceStep, hcontrol, MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom,
        ICfg.toConfig_state, decodeControl, bind_assoc, bind_map_left]
      congr 1
      funext coin
      simp only [ICfg.commandAt, hcontrol, runCommand, pure_bind, Desc.toMachine_tr,
        Desc.action, haltAction, cfg.toConfig_halt h]
    | some state =>
      have hstate : state < d.states := h.control state hcontrol
      simp only [sourceStep, hcontrol, MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom,
        ICfg.toConfig_state, decodeControl, Fin.ofNat?_eq_some_of_lt d.states state hstate,
        Option.map_some, bind_assoc, bind_map_left]
      congr 1
      funext coin
      rw [cfg.commandAt_program_eq h hcontrol hstate coin fuel]
      cases d.toMachine.tr (some ⟨state, hstate⟩)
          (cfg.toConfig d input).tapes.inputSymbol
          (cfg.toConfig d input).tapes.workTapeSymbols
          (cfg.toConfig d input).answerSymbols coin <;> rfl

/-- A bounded typed interpreter loop is exactly the native description run whose replies are
truncated to the supplied source-symbol prefix budget. -/
private theorem ICfg.sourceIterate_toConfig {d : Desc} {input : List ℕ} {cfg : ICfg}
    (h : cfg.Valid d input) (replyFuel count : ℕ) :
    (do
      let final ← OracleComp.iterate count (sourceStep d input replyFuel) cfg
      pure (final.toConfig d input)) =
      d.toMachine.runConfigFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun operation request => List.take replyFuel <$>
          ProbOracleComp.query (operation, request)) count (cfg.toConfig d input) := by
  induction count generalizing cfg with
  | zero =>
    simp only [OracleComp.iterate_zero, pure_bind, MultiTapePTM.runConfigFrom,
      MultiTapeMachine.runConfigFrom_zero]
  | succ count ih =>
    have hstep := cfg.sourceStep_toConfig h replyFuel
    simp only [MultiTapePTM.runConfigFrom] at hstep
    rw [OracleComp.iterate_succ_bind]
    simp only [bind_assoc, MultiTapePTM.runConfigFrom]
    rw [show count + 1 = 1 + count by omega, MultiTapeMachine.runConfigFrom_add, ← hstep]
    simp only [bind_assoc, pure_bind]
    exact OracleComp.bind_congr_on_support fun middle hmiddle =>
      ih (cfg.sourceStep_valid h replyFuel middle hmiddle)

/-- Typed source-channel execution of a description from blank interpreter storage. -/
private noncomputable def sourceRun (d : Desc) (fuel : ℕ) (input : List ℕ) :
    ProbOracleComp (fun _ : Fin d.operations × List ℕ => List ℕ) (List ℕ) := do
  let final ← OracleComp.iterate fuel (sourceStep d input fuel) (ICfg.init d)
  pure final.output

/-- Truncating every source reply to the instruction clock preserves the native open run. -/
private theorem run_take_eq_runOracle (d : Desc) (fuel : ℕ) (input : List ℕ) :
    d.toMachine.run (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun operation request => List.take fuel <$>
          ProbOracleComp.query (operation, request)) fuel input =
      d.runOracle fuel input := by
  change MultiTapeMachine.run d.toMachine
      (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun operation request => List.take fuel <$> ProbOracleComp.query (operation, request))
      fuel input = d.toMachine.runOracle fuel input
  rw [← MultiTapeMachine.finiteRunFrom_init,
    MultiTapePTM.finiteRunFrom_take_runOracle]

/-- The typed interpreter loop has exactly the original open semantics of the supplied
description. The external handler remains uninterpreted and may keep arbitrary shared state. -/
private theorem sourceRun_eq_runOracle (d : Desc) (fuel : ℕ) (input : List ℕ) :
    sourceRun d fuel input = d.runOracle fuel input := by
  have hrun := (ICfg.init d).sourceIterate_toConfig (ICfg.valid_init d input) fuel fuel
  have hout := congrArg
    (fun program => (fun final => final.tapes.output) <$> program) hrun
  rw [ICfg.toConfig_init d input] at hout
  have htruncated : sourceRun d fuel input =
      d.toMachine.run (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun operation request => List.take fuel <$>
          ProbOracleComp.query (operation, request)) fuel input := by
    simpa only [sourceRun, map_bind, map_pure, ICfg.toConfig, ICfg.toConfig_init,
      MultiTapePTM.run, MultiTapePTM.runFrom] using hout
  exact htruncated.trans (run_take_eq_runOracle d fuel input)

/-- Total decoder for unary lists, used for encoded oracle replies. -/
def unaryListDecoder : Turing.MultiTapeTM.Decoder (encList encUnary) :=
  .list .unary

/-- Source-level execution of one instruction on fixed Boolean channels. Semantically only
`replyBits` bits of the encoded reply and the first `fuel` decoded source symbols are observed.
The native witness must separately charge prefix copying and decoding; this definition does not
make either operation a constant-time step. Halted configurations consume no further coins. -/
noncomputable def wordStep (r : ℕ) (d : Desc) (input : List ℕ) (fuel replyBits : ℕ)
    (cfg : ICfg) : WordOracleComp (Fin r) ICfg := do
  match cfg.control with
  | none => pure cfg
  | some _ =>
    let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
    match cfg.commandAt r d input coin with
    | .local next => pure next
    | .query operation request next pending => do
        let reply ← ProbOracleComp.query (operation, encList encUnary request)
        let decoded := unaryListDecoder.decode (reply.take replyBits)
        pure (pending.receive operation next (decoded.take fuel))

/-- A source request of bounded length whose symbols come from the description has the declared
framed-unary bit bound. -/
private theorem length_encodedRequest_le {d : Desc} {request : List ℕ} {steps : ℕ}
    (hlength : request.length ≤ steps)
    (hsymbol : ∀ symbol ∈ request, symbol ≤ descLen d) :
    (encList encUnary request).length ≤ steps * (2 * descLen d + 1) := by
  refine (length_encList_le encUnary request (b := descLen d) ?_).trans ?_
  · intro symbol hmem
    simpa only [encUnary_apply, List.length_replicate] using hsymbol symbol hmem
  · exact Nat.mul_le_mul_right (2 * descLen d + 1) hlength

/-- Supported word steps advance the request invariant by one step. -/
private theorem ICfg.wordStep_preserves_requestInv {r : ℕ} {d : Desc} {input : List ℕ}
    {fuel replyBits steps : ℕ} {cfg : ICfg} (h : cfg.RequestInv d steps) {result : ICfg}
    (hresult : result ∈ (wordStep r d input fuel replyBits cfg).support) :
    result.RequestInv d (steps + 1) := by
  cases hcontrol : cfg.control with
  | none =>
    supp_cases hresult [wordStep, hcontrol]
    exact h.mono (Nat.le_succ steps)
  | some control =>
    supp_cases hresult [wordStep, hcontrol] with ⟨coin, -, hresult⟩
    have hcmd := cfg.commandAt_requestInv (input := input) h r coin
    cases heq : cfg.commandAt r d input coin with
    | «local» next =>
      supp_cases hresult [heq]
      simpa only [heq, Command.RequestInv] using hcmd
    | query operation request next pending =>
      supp_cases hresult [heq] with ⟨reply, -, rfl⟩
      simp only [heq, Command.RequestInv] at hcmd
      exact hcmd.1.receive operation next _

/-- One Boolean interpreter step at index `steps ≤ fuel` submits a canonical encoding of at most
`fuel` source symbols and fits the declared encoded-request budget. -/
private theorem wordStep_requestBounds {r : ℕ} {d : Desc} {input : List ℕ}
    {fuel replyBits steps : ℕ} {cfg : ICfg} (h : cfg.RequestInv d steps)
    (hsteps : steps ≤ fuel) :
    ProbOracleComp.QueriesSatisfy (fun request =>
      ∃ source, request.2 = encList encUnary source ∧ source.length ≤ fuel ∧
        request.2.length ≤ fuel * (2 * descLen d + 1))
      (wordStep r d input fuel replyBits cfg) := by
  cases hcontrol : cfg.control with
  | none =>
    simp only [wordStep, hcontrol]
    exact OracleComp.QueriesSatisfy.pure cfg
  | some control =>
    simp only [wordStep, hcontrol]
    refine (ProbOracleComp.QueriesSatisfy.sample (ProbComp.uniform Bool)).bind fun coin => ?_
    have hcmd := cfg.commandAt_requestInv (input := input) h r coin
    cases heq : cfg.commandAt r d input coin with
    | «local» next => exact OracleComp.QueriesSatisfy.pure next
    | query operation request next pending =>
      simp only [heq, Command.RequestInv] at hcmd
      refine (ProbOracleComp.QueriesSatisfy.query ?_).bind fun reply =>
        OracleComp.QueriesSatisfy.pure _
      exact ⟨request, rfl, hcmd.2.1.trans hsteps,
        (length_encodedRequest_le hcmd.2.1 hcmd.2.2).trans
          (Nat.mul_le_mul_right (2 * descLen d + 1) hsteps)⟩

/-- Every request in a suffix of the interpreter loop fits the full-run encoded-request budget. -/
private theorem wordIterate_requestBounds {r : ℕ} {d : Desc} {input : List ℕ}
    {fuel replyBits steps count : ℕ} {cfg : ICfg}
    (h : cfg.RequestInv d steps) (hcount : steps + count ≤ fuel) :
    ProbOracleComp.QueriesSatisfy
      (fun request => ∃ source, request.2 = encList encUnary source ∧ source.length ≤ fuel ∧
        request.2.length ≤ fuel * (2 * descLen d + 1))
      (OracleComp.iterate count (wordStep r d input fuel replyBits) cfg) := by
  induction count generalizing steps cfg with
  | zero => exact OracleComp.QueriesSatisfy.pure cfg
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind]
    exact OracleComp.IsCostBounded.bind_on_support (n := 0) (m := 0)
      (wordStep_requestBounds h (by omega))
      fun _ hnext => ih (cfg.wordStep_preserves_requestInv h hnext) (by omega)

/-- Fixed-channel Boolean interpreter word program. A channel-count mismatch is rejected before
sampling a coin or making a call. `Universal.NativeInterpreter.artifact` realizes this program and
charges its installed description and the total clock of the constructed machine. -/
noncomputable def run (r : ℕ) (i : RunInput) : WordOracleComp (Fin r) (List ℕ) :=
  if i.desc.operations = r then
    (fun cfg => cfg.output) <$> OracleComp.iterate i.fuel
      (wordStep r i.desc i.input i.fuel i.replyBits) (ICfg.init i.desc)
  else pure []

/-- A physical request fits both request coordinates when it is the canonical encoding of a
source request of bounded length and its Boolean length fits the encoded budget. -/
def RequestFits {r : ℕ} (i : RunInput) (request : Fin r × List Bool) : Prop :=
  ∃ source, request.2 = encList encUnary source ∧ source.length ≤ i.fuel ∧
    request.2.length ≤ encodedRequestBound i

/-- Every Boolean request submitted by the word program fits both the source-symbol and encoded-bit
traffic coordinates. This structural theorem does not charge native marshalling time. -/
theorem queriesSatisfy_run_requestBounds (r : ℕ) (i : RunInput) :
    ProbOracleComp.QueriesSatisfy (RequestFits i) (run r i) := by
  by_cases hcount : i.desc.operations = r
  · simp only [run, hcount, ↓reduceIte, OracleComp.queriesSatisfy_map_iff]
    exact wordIterate_requestBounds (r := r) (fuel := i.fuel) (replyBits := i.replyBits)
      (steps := 0) (count := i.fuel) (ICfg.requestInv_init i.desc) (by omega)
  · simp only [run, hcount, ↓reduceIte]
    exact OracleComp.QueriesSatisfy.pure []

/-- Generic per-step cost bound for `run r` when each uniform Boolean draw costs at most `a` and
each external query costs at most `b`. -/
private theorem isCostBounded_run_of_step {r : ℕ}
    (cost : ℕ ⊕ (Fin r × List Bool) → ℕ) (a b : ℕ)
    (hsample : OracleComp.IsCostBounded cost
      (ProbOracleComp.sample (spec := fun _ : Fin r × List Bool => List Bool)
        (ProbComp.uniform Bool)) a)
    (hquery : ∀ q, cost (.inr q) ≤ b) (i : RunInput) :
    OracleComp.IsCostBounded cost (run r i) (i.fuel * (a + b)) := by
  by_cases hcount : i.desc.operations = r
  · simp only [run, hcount, ↓reduceIte, OracleComp.isCostBounded_map_iff]
    refine OracleComp.IsCostBounded.iterate (fun cfg => ?_) i.fuel (ICfg.init i.desc)
    cases hcontrol : cfg.control with
    | none => simpa only [wordStep, hcontrol] using OracleComp.IsCostBounded.pure cfg (a + b)
    | some _ =>
      simp only [wordStep, hcontrol]
      refine OracleComp.IsCostBounded.bind hsample fun coin => ?_
      cases cfg.commandAt r i.desc i.input coin with
      | «local» next => exact OracleComp.IsCostBounded.pure next b
      | query operation request next pending =>
        simpa only [ProbOracleComp.query, Nat.add_zero] using
          ((OracleComp.IsCostBounded.query (cost := cost)
            (.inr (operation, encList encUnary request))).mono (hquery _)).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0
  · simp only [run, hcount, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure [] _

/-- A bounded interpreter loop consumes at most one private fair coin per source instruction. -/
theorem isCostBounded_run_privateCoins (r : ℕ) (i : RunInput) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ : Fin r × List Bool => 0))
      (run r i) i.fuel := by
  simpa only [Nat.add_zero, Nat.mul_one] using
    isCostBounded_run_of_step (Sum.elim (fun _ => 1) (fun _ : Fin r × List Bool => 0)) 1 0 (by
      rw [ProbComp.uniform, ProbOracleComp.sample_freeMMap, PFunctor.FreeM.map_eq_map,
        OracleComp.isCostBounded_map_iff, ProbOracleComp.sample_unifFin]
      exact OracleComp.IsCostBounded.query _) (fun _ => le_rfl) i

/-- The fixed-channel interpreter makes at most one external call per source instruction. -/
theorem isQueryBounded_run (r : ℕ) (i : RunInput) :
    ProbOracleComp.IsQueryBounded (run r i) i.fuel := by
  simpa only [Nat.zero_add, Nat.mul_one] using
    isCostBounded_run_of_step (Sum.elim (fun _ => 0) (fun _ : Fin r × List Bool => 1)) 0 1
      (ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform Bool)) (fun _ => le_rfl) i

/-- A channel-count mismatch is rejected without a coin or external call. -/
theorem run_of_operations_ne (r : ℕ) (i : RunInput) (h : i.desc.operations ≠ r) :
    run r i = pure [] := by
  simp only [run, h, ↓reduceIte]

/-- A zero instruction clock returns the empty output, including on a channel-count mismatch. -/
@[simp] theorem run_zero (r : ℕ) (d : Desc) (input : List ℕ) (replyBits : ℕ) :
    run r ⟨d, 0, input, replyBits⟩ = pure [] := by
  by_cases h : d.operations = r
  · simp only [run, h, ↓reduceIte, OracleComp.iterate_zero, map_pure, ICfg.init]
  · exact run_of_operations_ne r ⟨d, 0, input, replyBits⟩ h

/-- Source requests and replies as framed unary lists on the same fixed finite channels. Malformed
request words are not source queries; a word oracle answers them with `[]` without a typed call. -/
def wordCodec (r : ℕ) : OracleCodec (Fin r) (Fin r × List ℕ) fun _ => List ℕ where
  encodeQuery query := (query.1, encList encUnary query.2)
  decodeQuery request :=
    ((PartialDecoder.ofDecoder unaryListDecoder).decode request.2).map (request.1, ·)
  decodeQuery_eq_some_iff request query := by
    obtain ⟨op, word⟩ := request
    obtain ⟨tag, value⟩ := query
    simp only [Option.map_eq_some_iff, PartialDecoder.decode_eq_some_iff, Prod.mk.injEq]
    aesop
  encodeReply _ := encList encUnary

/-- A stateful source handler's replies fit the Boolean prefix copied by the interpreter. The
condition concerns only replies that the handler can actually return, and it keeps adaptive shared
state fully visible. -/
def ReplyPrefixFits {r : ℕ} {State : Type}
    (handler : Fin r × List ℕ → StateT State PMF (List ℕ))
    (fuel replyBits : ℕ) : Prop :=
  ∀ query state reply nextState,
    (reply, nextState) ∈ (handler query state).support →
      (encList encUnary (reply.take fuel)).length ≤ replyBits

/-- One encoded request/reply exchange agrees with the typed source exchange whenever the copied
Boolean prefix contains every source reply symbol that the clocked run can observe. -/
private theorem runWith_wordQuery_eq_sourceQuery {r : ℕ} {State : Type}
    (handler : Fin r × List ℕ → StateT State PMF (List ℕ))
    {fuel replyBits : ℕ} (hfit : ReplyPrefixFits handler fuel replyBits)
    (operation : Fin r) (request : List ℕ) (next : ℕ) (pending : ICfg) (state : State) :
    ProbOracleComp.runWith ((wordCodec r).wordOracle handler)
        (do
          let reply ← ProbOracleComp.query (operation, encList encUnary request)
          let decoded := unaryListDecoder.decode (reply.take replyBits)
          pure (pending.receive operation next (decoded.take fuel))) state =
      ProbOracleComp.runWith handler
        (do
          let reply ← ProbOracleComp.query (operation, request)
          pure (pending.receive operation next (reply.take fuel))) state := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  rw [show (operation, encList encUnary request) =
    (wordCodec r).encodeQuery (operation, request) from rfl,
    OracleCodec.wordOracle_encodeQuery]
  change ((handler (operation, request) state).map
      (fun replyState => (encList encUnary replyState.1, replyState.2))).bind
      (fun replyState => PMF.pure
        (pending.receive operation next
          ((unaryListDecoder.decode (replyState.1.take replyBits)).take fuel), replyState.2)) = _
  refine Probability.PMF.bind_map_congr_on_support fun ⟨reply, nextState⟩ hreply => ?_
  rw [unaryListDecoder, Decoder.list_decode_take .unary reply fuel replyBits
    (hfit (operation, request) state reply nextState hreply)]

/-- One fixed-channel Boolean interpreter step has the same complete output/private-state law as
the typed source step. This theorem includes halted and malformed local states; neither makes an
external call. -/
private theorem runWith_wordStep_eq_sourceStep {State : Type}
    (d : Desc)
    (handler : Fin d.operations × List ℕ → StateT State PMF (List ℕ))
    {fuel replyBits : ℕ} (hfit : ReplyPrefixFits handler fuel replyBits)
    (input : List ℕ) (cfg : ICfg) (state : State) :
    ProbOracleComp.runWith ((wordCodec d.operations).wordOracle handler)
        (wordStep d.operations d input fuel replyBits cfg) state =
      ProbOracleComp.runWith handler (sourceStep d input fuel cfg) state := by
  cases hcontrol : cfg.control with
  | none =>
    simp only [wordStep, sourceStep, hcontrol, ProbOracleComp.runWith_pure]
  | some control =>
    simp only [wordStep, sourceStep, hcontrol, ProbOracleComp.runWith_sample_bind]
    apply PMF.bind_congr_on_support
    intro coin _
    cases hcommand : cfg.commandAt d.operations d input coin with
    | «local» next =>
      simp only [runCommand, ProbOracleComp.runWith_pure]
    | query operation request next pending =>
      simpa only [hcommand, runCommand] using
        runWith_wordQuery_eq_sourceQuery handler hfit operation request next pending state

/-- The encoded and typed interpreter loops have identical adaptive stateful semantics. -/
private theorem runWith_wordIterate_eq_sourceIterate {State : Type}
    (d : Desc)
    (handler : Fin d.operations × List ℕ → StateT State PMF (List ℕ))
    {fuel replyBits : ℕ} (hfit : ReplyPrefixFits handler fuel replyBits)
    (input : List ℕ) (count : ℕ) (cfg : ICfg) (state : State) :
    ProbOracleComp.runWith ((wordCodec d.operations).wordOracle handler)
        (OracleComp.iterate count (wordStep d.operations d input fuel replyBits) cfg) state =
      ProbOracleComp.runWith handler
        (OracleComp.iterate count (sourceStep d input fuel) cfg) state := by
  induction count generalizing cfg state with
  | zero => simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      runWith_wordStep_eq_sourceStep d handler hfit input cfg state]
    apply PMF.bind_congr_on_support
    rintro ⟨next, nextState⟩ -
    exact ih next nextState

/-- **Exact fixed-channel open semantics.** Against every adaptive shared-state handler whose
encoded replies fit the declared copied prefix, adapting the Boolean interpreter through
`wordCodec` gives exactly `Desc.runOracle`, including the final handler state. -/
theorem runWith_eq_runOracle {State : Type} (i : RunInput)
    (handler : Fin i.desc.operations × List ℕ → StateT State PMF (List ℕ)) (state : State)
    (hfit : ReplyPrefixFits handler i.fuel i.replyBits) :
    ProbOracleComp.runWith handler
        ((wordCodec i.desc.operations).adapt (run i.desc.operations i)) state =
      ProbOracleComp.runWith handler (i.desc.runOracle i.fuel i.input) state := by
  obtain ⟨d, fuel, input, replyBits⟩ := i
  rw [OracleCodec.runWith_adapt, ← sourceRun_eq_runOracle d fuel input]
  simp only [run, ↓reduceIte, sourceRun, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  rw [PMF.map, runWith_wordIterate_eq_sourceIterate d handler hfit input fuel (ICfg.init d) state]
  rfl

end Turing.MultiTapePTM.Universal
