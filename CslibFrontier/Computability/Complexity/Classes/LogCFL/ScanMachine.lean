/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.WeightGenerator
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.BalancedEncoding
public import CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Tactic.Linarith

/-!
# Reinhardt–Allender double-counting `CountingStackMachine` and native space certificates

Defines the structured state space (`ScanConfig`, `OuterState`, `ScanAcc`, `DfsState`,
`ScanPhase`, `ScanState`), initial-state producer (`scanStart`), and `CountingStackMachine`
transition system (`scanMachine`) executing Reinhardt–Allender's layer-by-layer double-counting
min-isolation algorithm over the `balancedCircuitFin` contraction circuit of a logarithmic-space,
polynomial-time `AuxPDA`, together with native `ComputableInSpace` certificates for every local
machine callback.

Semantic correctness, the `O(log n)` reachable-state bound, the uniform polynomial clock, and the
final compilation to `Turing.CountingAuxPDA` are developed in downstream uniform-scan modules.

## References

* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Code.JustesenFamily Cslib.Complexity.LogCFL.BalancedEncoding
open Cslib.Reachability.Hoza
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace

/-! ### Machine phase, structured state, and binary encodings -/

/-- Control phase of the Reinhardt–Allender double-counting stack machine. -/
inductive ScanPhase where
  | initSeed
  | outerLoop
  | scanGate
  | scanBranch
  | dfsStep
  | dfsPushDelim
  | dfsPushBit
  | dfsPopBit
  | dfsPopDone
  | dfsGuessOr
  | dfsOrQ1
  | dfsOrQ2
  | orCheck1
  | orCheck2
  | scanReturn
  | haltReject
  | haltDone
  deriving DecidableEq

/-- Canonical natural-number code for `ScanPhase`. -/
@[expose] def phaseCode : ScanPhase → ℕ
  | .initSeed => 0
  | .outerLoop => 1
  | .scanGate => 2
  | .scanBranch => 3
  | .dfsStep => 4
  | .dfsPushDelim => 5
  | .dfsPushBit => 6
  | .dfsPopBit => 7
  | .dfsPopDone => 8
  | .dfsGuessOr => 9
  | .dfsOrQ1 => 10
  | .dfsOrQ2 => 11
  | .orCheck1 => 12
  | .orCheck2 => 13
  | .scanReturn => 14
  | .haltReject => 15
  | .haltDone => 16

/-- Ordered list of all control phases, matching `phaseCode`. -/
@[expose] def phaseList : List ScanPhase :=
  [.initSeed, .outerLoop, .scanGate, .scanBranch, .dfsStep, .dfsPushDelim, .dfsPushBit,
   .dfsPopBit, .dfsPopDone, .dfsGuessOr, .dfsOrQ1, .dfsOrQ2, .orCheck1, .orCheck2,
   .scanReturn, .haltReject, .haltDone]

theorem phaseCode_injective : Function.Injective phaseCode := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [phaseCode] at h)

theorem phaseList_getD_phaseCode (ph : ScanPhase) :
    phaseList.getD (phaseCode ph) .haltReject = ph := by
  cases ph <;> rfl

instance instFiniteScanPhase : Finite ScanPhase := by
  refine Finite.of_injective
    (fun ph : ScanPhase => (⟨phaseCode ph, by cases ph <;> decide⟩ : Fin 17))
    fun a b h => phaseCode_injective (congrArg Fin.val h)

/-- Step environment passed to `CountingStackMachine.next`: queried input bit, top stack symbol,
and nondeterministic choice bit. -/
abbrev StepEnv : Type := Option Bool × Option BitStackSym × Bool

/-- Binary encoding of `ScanPhase` via its canonical natural code. -/
abbrev encScanPhase : ScanPhase ↪ List Bool :=
  (⟨phaseCode, phaseCode_injective⟩ : ScanPhase ↪ ℕ).trans encNat

/-- Static input-dependent parameters of the balanced contraction circuit and Justesen generator. -/
structure ScanConfig where
  /-- Length `n` of the encoded input word. -/
  inputLen : ℕ
  /-- Surface-configuration universe size `S`. -/
  surfCount : ℕ
  /-- Balanced-contraction round count `R`. -/
  rounds : ℕ
  /-- Total gate count `N = balancedGateCount S R`. -/
  gateCount : ℕ
  /-- Binary width `Nat.size N` used when guessing OR-gate children. -/
  gateBits : ℕ
  /-- Packed initial surface configuration `startSurfID`. -/
  startSurf : ℕ
  /-- Justesen seed length `ℓ = codeLength N 0`. -/
  seedLen : ℕ
  /-- Padding power `2 ^ (ℓ + R + 2)` certifying linear-space weight evaluation. -/
  budgetPow : ℕ
  /-- Retained Justesen finite-field context `fieldContext N 0`. -/
  field : FieldContext

/-- Binary encoding of `ScanConfig`. -/
enc_structure encScanConfig : ScanConfig where
  inputLen : encNat, surfCount : encNat, rounds : encNat, gateCount : encNat,
  gateBits : encNat, startSurf : encNat, seedLen : encNat, budgetPow : encNat,
  field : encFieldContext

/-- Seed-loop and layer-loop registers (`O(log n)` bits, holding only the current AND-layer). -/
structure OuterState where
  /-- Current Justesen seed rank `seed < 2 ^ ℓ`. -/
  seed : ℕ
  /-- Current AND-layer index `m ∈ [0, R + 1]` (layer `2 * m + 1`). -/
  layerM : ℕ
  /-- Number of satisfied AND gates at layer `2 * m + 1`. -/
  curCount : ℕ
  /-- Sum of minimum proof-tree weights across layer `2 * m + 1`. -/
  curSum : ℕ
  /-- `0` = tie-check sweep on layer `2 * m + 2`; `1` = build-next sweep on layer `2 * m + 3`. -/
  outerMode : ℕ
  /-- Current gate index in the active outer sweep. -/
  outerGate : ℕ
  /-- Running count of satisfied AND gates at layer `2 * m + 3`. -/
  nextCount : ℕ
  /-- Running sum of minimum proof-tree weights at layer `2 * m + 3`. -/
  nextSum : ℕ
  /-- Saved minimum weight of the left OR child of a binary AND gate. -/
  andLeftW : ℕ

/-- Binary encoding of `OuterState`. -/
enc_structure encOuterState : OuterState where
  seed : encNat, layerM : encNat, curCount : encNat, curSum : encNat,
  outerMode : encNat, outerGate : encNat, nextCount : encNat, nextSum : encNat,
  andLeftW : encNat

/-- Inner double-counting scan registers for evaluating one OR gate `targetOr`. -/
structure ScanAcc where
  /-- OR gate currently being evaluated. -/
  targetOr : ℕ
  /-- Caller slot: `0` = tieCheck, `1` = unary AND, `2` = binary left, `3` = binary right. -/
  scanSlot : ℕ
  /-- Current candidate AND gate `candU ∈ [0, N]` at layer `2 * m + 1`. -/
  candU : ℕ
  /-- Number of layer-`(2 * m + 1)` gates verified so far in this scan. -/
  seenCount : ℕ
  /-- Sum of verified proof-tree weights accumulated so far in this scan. -/
  seenSum : ℕ
  /-- Whether a satisfied child of `targetOr` has been observed. -/
  gFound : Bool
  /-- Minimum observed child weight of `targetOr`. -/
  gMinW : ℕ
  /-- Whether two distinct satisfied children attained `gMinW`. -/
  gTie : Bool

/-- Binary encoding of `ScanAcc`. -/
enc_structure encScanAcc : ScanAcc where
  targetOr : encNat, scanSlot : encNat, candU : encNat, seenCount : encNat,
  seenSum : encNat, gFound : encBool, gMinW : encNat, gTie : encBool

/-- Stack-DFS and input-query registers for verifying one candidate proof tree. -/
structure DfsState where
  /-- Current gate being expanded in the pre-order DFS. -/
  dfsCur : ℕ
  /-- Accumulated AND-gate weight along the current DFS proof tree. -/
  dfsW : ℕ
  /-- Remaining value being shifted onto the binary pushdown stack. -/
  pushVal : ℕ
  /-- Current bit being pushed in `dfsPushBit`. -/
  pushBit : Bool
  /-- MSB-first accumulator while popping a gate index from the stack. -/
  popAcc : ℕ
  /-- Remaining bits to guess for an OR-gate child. -/
  guessRem : ℕ
  /-- Guessed child gate index built during `dfsGuessOr`. -/
  guessVal : ℕ
  /-- First input bit saved between `dfsOrQ1`/`dfsOrQ2` or `orCheck1`/`orCheck2`. -/
  qBit1 : Bool

/-- Binary encoding of `DfsState`. -/
enc_structure encDfsState : DfsState where
  dfsCur : encNat, dfsW : encNat, pushVal : encNat, pushBit : encBool,
  popAcc : encNat, guessRem : encNat, guessVal : encNat, qBit1 : encBool

/-- Full abstract state of the Reinhardt–Allender double-counting stack machine. -/
structure ScanState where
  /-- Immutable circuit and generator parameters. -/
  cfg : ScanConfig
  /-- Current control phase. -/
  phase : ScanPhase
  /-- Accepting verdict latched on reaching `haltDone`. -/
  resultAccept : Bool
  /-- Seed-loop and layer-loop registers. -/
  outer : OuterState
  /-- Active OR-gate double-counting scan registers. -/
  scan : ScanAcc
  /-- Active stack-DFS registers. -/
  dfs : DfsState

/-- Binary encoding of `ScanState`. -/
enc_structure encScanState : ScanState where
  cfg : encScanConfig, phase : encScanPhase, resultAccept : encBool,
  outer : encOuterState, scan : encScanAcc, dfs : encDfsState

/-! ### Clamped linear-space gate-weight evaluation and initial state -/

/-- Evaluate the Justesen AND-level-scaled gate weight using `cfg.field`, clamping `width` and
`andLevel` by `Nat.size cfg.budgetPow` so workspace stays strictly linear in `(encScanConfig cfg)`
on every input (including unreachable states). -/
@[expose] def evalGateWeight (cfg : ScanConfig) (seed g : ℕ) : ℕ :=
  let lay := gateLayer cfg.surfCount cfg.rounds g
  let isAnd := decide (lay % 2 = 1)
  let lim := Nat.size cfg.budgetPow
  WeightGenerator.gateWeightRank WeightGenerator.justesenCodeBit
    ⟨⟨(cfg.field, g), seed, min cfg.seedLen lim⟩, min (lay / 2) lim, isAnd⟩

/-- Construct the canonical static configuration for an `AuxPDA` on inputs of length `n`. -/
@[expose] noncomputable def scanStartConfig {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) (cSpace At Dt n : ℕ) : ScanConfig :=
  let M' := M.withEmptyStackHalt
  let s := cSpace * (Nat.log2 n + 1)
  let S := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n s
  let R := roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)
  let N := balancedGateCount S R
  let ℓ := codeLength N 0
  { inputLen := n
    surfCount := S
    rounds := R
    gateCount := N
    gateBits := Nat.size N
    startSurf := startSurfID M' n s
    seedLen := ℓ
    budgetPow := 2 ^ (ℓ + R + 2)
    field := fieldContext N 0 }

/-- Initial state of the Reinhardt–Allender stack machine on encoded input `a`. -/
@[expose] noncomputable def scanStart {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (a : α) : ScanState :=
  { cfg := scanStartConfig M cSpace At Dt (enc a).length
    phase := .initSeed
    resultAccept := false
    outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
    dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ }

/-! ### Transition callbacks and `CountingStackMachine` assembly -/

section MachineDef

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

/-- Input-tape query index issued in state `st`. -/
@[expose] noncomputable def scanQuery (cSpace : ℕ) (st : ScanState) : ℕ :=
  let cfg := st.cfg
  let s := cSpace * (Nat.log2 cfg.inputLen + 1)
  if st.phase = .dfsOrQ1 then
    orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
      cfg.surfCount cfg.rounds cfg.inputLen s st.dfs.dfsCur
  else if st.phase = .dfsOrQ2 then
    orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
      cfg.surfCount cfg.rounds cfg.inputLen s st.dfs.dfsCur
  else if st.phase = .orCheck1 then
    orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
      cfg.surfCount cfg.rounds cfg.inputLen s st.scan.targetOr
  else if st.phase = .orCheck2 then
    orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
      cfg.surfCount cfg.rounds cfg.inputLen s st.scan.targetOr
  else 0

/-- Halt flag of `scanMachine`. -/
@[expose] def scanHalted (st : ScanState) : Bool :=
  decide (st.phase = .haltReject) || decide (st.phase = .haltDone)

/-- Acceptance flag of `scanMachine`. -/
@[expose] def scanAccept (st : ScanState) : Bool :=
  decide (st.phase = .haltDone) && st.resultAccept

/-- Binary nondeterministic branching predicate of `scanMachine`. -/
@[expose] def scanBranches (st : ScanState) : Bool :=
  decide (st.phase = .scanBranch) ||
    (decide (st.phase = .dfsGuessOr) && decide (0 < st.dfs.guessRem))

/-- Stack operation executed upon entering state `st`. -/
@[expose] def scanStackOp (st : ScanState) : AuxPDA.StackOp BitStackSym :=
  if st.phase = .dfsPushDelim then .push none
  else if st.phase = .dfsPushBit then .push (some st.dfs.pushBit)
  else if st.phase = .dfsPopBit ∨ st.phase = .dfsPopDone then .pop
  else .stay

/-- Per-phase state transition function for `scanMachine`. -/
@[expose] noncomputable def scanNextPhase (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) (ph : ScanPhase) :
    ScanState × StepEnv → ScanState
  | (st, inpOpt, top, br) =>
    let cfg := st.cfg
    let o := st.outer
    let sc := st.scan
    let d := st.dfs
    let inpBit := inpOpt.getD false
    let M' := M.withEmptyStackHalt
    let s := cSpace * (Nat.log2 cfg.inputLen + 1)
    match ph with
  | .initSeed =>
      { st with
        phase := .outerLoop
        outer := { o with
          layerM := 0
          curCount := 1
          curSum := evalGateWeight cfg o.seed 1
          outerMode := 0
          outerGate := 0
          nextCount := 0
          nextSum := 0
          andLeftW := 0 } }
  | .outerLoop =>
      if o.outerMode = 0 then
        if o.outerGate < cfg.gateCount then
          if gateLayer cfg.surfCount cfg.rounds o.outerGate = 2 * o.layerM + 2 then
            { st with phase := .scanGate, scan := ⟨o.outerGate, 0, 0, 0, 0, false, 0, false⟩ }
          else
            { st with outer := { o with outerGate := o.outerGate + 1 } }
        else if o.layerM < cfg.rounds + 1 then
          { st with outer := { o with
              outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
        else
          { st with phase := .haltReject }
      else
        if o.outerGate < cfg.gateCount then
          if gateLayer cfg.surfCount cfg.rounds o.outerGate = 2 * o.layerM + 3 then
            let tag := gateKindTag cfg.surfCount cfg.rounds o.outerGate
            let c1 := gateChild1 cfg.surfCount cfg.rounds cfg.startSurf o.outerGate
            if tag = 1 then
              { st with phase := .scanGate, scan := ⟨c1, 1, 0, 0, 0, false, 0, false⟩ }
            else if tag = 2 then
              { st with phase := .scanGate, scan := ⟨c1, 2, 0, 0, 0, false, 0, false⟩ }
            else
              { st with phase := .haltReject }
          else
            { st with outer := { o with outerGate := o.outerGate + 1 } }
        else
          { st with outer := { o with
              layerM := o.layerM + 1
              curCount := o.nextCount
              curSum := o.nextSum
              outerMode := 0
              outerGate := 0
              nextCount := 0
              nextSum := 0
              andLeftW := 0 } }
  | .scanGate =>
      if sc.candU < cfg.gateCount then
        if gateLayer cfg.surfCount cfg.rounds sc.candU = 2 * o.layerM + 1 then
          { st with phase := .scanBranch }
        else
          { st with scan := { sc with candU := sc.candU + 1 } }
      else if sc.seenCount = o.curCount ∧ sc.seenSum = o.curSum then
        { st with phase := .scanReturn }
      else
        { st with phase := .haltReject }
  | .scanBranch =>
      if br then
        { st with phase := .dfsStep, dfs := { d with dfsCur := sc.candU, dfsW := 0 } }
      else
        { st with phase := .scanGate, scan := { sc with candU := sc.candU + 1 } }
  | .dfsStep =>
      let tag := gateKindTag cfg.surfCount cfg.rounds d.dfsCur
      if tag = 0 then
        match top with
        | none =>
            { st with
              phase := .orCheck1
              scan := { sc with seenCount := sc.seenCount + 1, seenSum := sc.seenSum + d.dfsW } }
        | some none =>
            { st with phase := .dfsPopDone, dfs := { d with dfsCur := 0 } }
        | some (some bit) =>
            { st with phase := .dfsPopBit, dfs := { d with popAcc := bit.toNat } }
      else if tag = 1 then
        let c1 := gateChild1 cfg.surfCount cfg.rounds cfg.startSurf d.dfsCur
        let w := evalGateWeight cfg o.seed d.dfsCur
        { st with dfs := { d with dfsCur := c1, dfsW := d.dfsW + w } }
      else if tag = 2 then
        let c1 := gateChild1 cfg.surfCount cfg.rounds cfg.startSurf d.dfsCur
        let c2 := gateChild2 cfg.surfCount cfg.rounds d.dfsCur
        let w := evalGateWeight cfg o.seed d.dfsCur
        { st with
          phase := .dfsPushDelim
          dfs := { d with dfsCur := c1, dfsW := d.dfsW + w, pushVal := c2 } }
      else if tag = 3 then
        { st with phase := .dfsGuessOr, dfs := { d with guessRem := cfg.gateBits, guessVal := 0 } }
      else
        { st with phase := .haltReject }
  | .dfsPushDelim | .dfsPushBit =>
      if d.pushVal = 0 then
        { st with phase := .dfsStep }
      else
        { st with
          phase := .dfsPushBit
          dfs := { d with
            pushBit := decide (d.pushVal % 2 = 1)
            pushVal := d.pushVal / 2 } }
  | .dfsPopBit =>
      match top with
      | some (some bit) =>
          { st with phase := .dfsPopBit, dfs := { d with popAcc := 2 * d.popAcc + bit.toNat } }
      | some none =>
          { st with phase := .dfsPopDone, dfs := { d with dfsCur := d.popAcc } }
      | none =>
          { st with phase := .haltReject }
  | .dfsPopDone =>
      { st with phase := .dfsStep }
  | .dfsGuessOr =>
      if 0 < d.guessRem then
        { st with dfs := { d with
            guessVal := 2 * d.guessVal + br.toNat
            guessRem := d.guessRem - 1 } }
      else if d.guessVal < cfg.gateCount then
        { st with phase := .dfsOrQ1 }
      else
        { st with phase := .haltReject }
  | .dfsOrQ1 =>
      { st with phase := .dfsOrQ2, dfs := { d with qBit1 := inpBit } }
  | .dfsOrQ2 =>
      if orChildBool M' cfg.surfCount cfg.rounds cfg.inputLen s d.dfsCur d.guessVal
          d.qBit1 inpBit then
        { st with phase := .dfsStep, dfs := { d with dfsCur := d.guessVal } }
      else
        { st with phase := .haltReject }
  | .orCheck1 =>
      { st with phase := .orCheck2, dfs := { d with qBit1 := inpBit } }
  | .orCheck2 =>
      let ok := orChildBool M' cfg.surfCount cfg.rounds cfg.inputLen s sc.targetOr sc.candU
        d.qBit1 inpBit
      let cur : ScanOrResult := ⟨sc.gFound, sc.gMinW, sc.gTie⟩
      let res := if ok then cur.update d.dfsW else cur
      { st with
        phase := .scanGate
        scan := { sc with
          candU := sc.candU + 1
          gFound := res.found
          gMinW := res.minW
          gTie := res.tie } }
  | .scanReturn =>
      if sc.scanSlot = 0 then
        if sc.gTie then
          if Nat.size (o.seed + 1) ≤ cfg.seedLen then
            { st with phase := .initSeed, outer := { o with seed := o.seed + 1 } }
          else
            { st with phase := .haltReject }
        else if o.layerM = cfg.rounds + 1 ∧ o.outerGate = bOffOutput cfg.surfCount cfg.rounds then
          { st with phase := .haltDone, resultAccept := (sc.gFound == targetAccept) }
        else
          { st with phase := .outerLoop, outer := { o with outerGate := o.outerGate + 1 } }
      else if sc.scanSlot = 1 then
        if sc.gFound then
          let w := evalGateWeight cfg o.seed o.outerGate
          { st with
            phase := .outerLoop
            outer := { o with
              nextCount := o.nextCount + 1
              nextSum := o.nextSum + (w + sc.gMinW)
              outerGate := o.outerGate + 1 } }
        else
          { st with phase := .outerLoop, outer := { o with outerGate := o.outerGate + 1 } }
      else if sc.scanSlot = 2 then
        if sc.gFound then
          let c2 := gateChild2 cfg.surfCount cfg.rounds o.outerGate
          { st with
            phase := .scanGate
            outer := { o with andLeftW := sc.gMinW }
            scan := ⟨c2, 3, 0, 0, 0, false, 0, false⟩ }
        else
          { st with phase := .outerLoop, outer := { o with outerGate := o.outerGate + 1 } }
      else if sc.scanSlot = 3 then
        if sc.gFound then
          let w := evalGateWeight cfg o.seed o.outerGate
          { st with
            phase := .outerLoop
            outer := { o with
              nextCount := o.nextCount + 1
              nextSum := o.nextSum + (w + o.andLeftW + sc.gMinW)
              outerGate := o.outerGate + 1 } }
        else
          { st with phase := .outerLoop, outer := { o with outerGate := o.outerGate + 1 } }
      else
        { st with phase := .haltReject }
  | .haltReject | .haltDone => st

/-- The Reinhardt–Allender double-counting `CountingStackMachine` for `M` with target verdict
`targetAccept`. -/
@[expose] noncomputable def scanMachine (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) : CountingStackMachine ScanState where
  init :=
    { cfg := ⟨0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 0, []⟩⟩
      phase := .haltReject
      resultAccept := false
      outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
      dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ }
  query := scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace
  halted := scanHalted
  accept := scanAccept
  branches := scanBranches
  stackOp := scanStackOp
  next p := scanNextPhase M cSpace targetAccept p.1.phase p

end MachineDef

/-! ### Native `ComputableInSpace` certificates -/

section InSpace

open scoped Cslib.Complexity.LogCFL.UniformScan

private theorem evalGateWeight_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {cfg : α → ScanConfig} {seed g : α → ℕ}
    (hcfg : ComputableInSpace cfg encIn encScanConfig Bs)
    (hseed : ComputableInSpace seed encIn encNat Bs)
    (hg : ComputableInSpace g encIn encNat Bs) :
    ComputableInSpace (fun x => evalGateWeight (cfg x) (seed x) (g x)) encIn encNat Bs := by
  have hS := encScanConfig_surfCount_budget hcfg
  have hR := encScanConfig_rounds_budget hcfg
  have hF := encScanConfig_field_budget hcfg
  have hSL := encScanConfig_seedLen_budget hcfg
  have hBP := encScanConfig_budgetPow_budget hcfg
  have hlay := gateLayer_inSpace hS hR hg
  have hisAnd : ComputableInSpace (fun x => decide (gateLayer (cfg x).surfCount (cfg x).rounds
      (g x) % 2 = 1)) encIn encBool Bs := by fun_prop
  have hlim : ComputableInSpace (fun x => Nat.size (cfg x).budgetPow) encIn encNat Bs :=
    budget_comp_linear natSize hBP
  have hwidth : ComputableInSpace (fun x => min (cfg x).seedLen (Nat.size (cfg x).budgetPow))
      encIn encNat Bs := budget_natMin hSL hlim
  have handLev : ComputableInSpace
      (fun x => min (gateLayer (cfg x).surfCount (cfg x).rounds (g x) / 2)
        (Nat.size (cfg x).budgetPow)) encIn encNat Bs :=
    budget_natMin (by fun_prop) hlim
  have hseedReq := SeedRank.encRequest_mk_budget (encProd encFieldContext encNat)
    (budget_prod hF hg) hseed hwidth
  have hreq := WeightGenerator.encGateRequest_mk_budget (encProd encFieldContext encNat)
    hseedReq handLev hisAnd
  have hlimLe : (fun x => Nat.size (cfg x).budgetPow) ≼ Bs :=
    (BigOLe.of_le fun x =>
      (length_encNat_eq_size _ ▸ encScanConfig_budgetPow_length_le (cfg x))).trans hcfg.length_le
  have hwLe : (fun x => min (cfg x).seedLen (Nat.size (cfg x).budgetPow)) ≼ Bs :=
    (BigOLe.of_le fun _ => Nat.min_le_right _ _).trans hlimLe
  have haLe : (fun x => min (gateLayer (cfg x).surfCount (cfg x).rounds (g x) / 2)
      (Nat.size (cfg x).budgetPow)) ≼ Bs :=
    (BigOLe.of_le fun _ => Nat.min_le_right _ _).trans hlimLe
  exact (budget_comp WeightGenerator.gateWeightRank_justesen_inSpace hreq
    ((hreq.length_le.add hwLe).add haLe)).of_enc_eq fun _ => rfl

private theorem scanStart_expBound {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (cSpace At Dt : ℕ) :
    let mState' := Fintype.card (Option State)
    let mStack := Fintype.card StackSym
    (fun a =>
      codeLength (balancedGateCount
        (surfBound k mState' mStack (enc a).length (cSpace * (Nat.log2 (enc a).length + 1)))
        (roundsForSize (4 * (At * ((enc a).length + 1) ^ Dt) + 3))) 0 +
      roundsForSize (4 * (At * ((enc a).length + 1) ^ Dt) + 3) + 2) ≼
      fun a => Nat.log2 (enc a).length + 1 := by
  intro mState' mStack
  obtain ⟨KR, hKR⟩ := rounds_le_mul_log At Dt
  have hpolyS := polynomiallyBounded_surfBound k mState' mStack cSpace
  have hpolyR : PolynomiallyBounded fun n => roundsForSize (4 * (At * (n + 1) ^ Dt) + 3) := by
    refine ((PolynomiallyBounded.const KR).mul
      (PolynomiallyBounded.id.add (.const 1))).mono_of_le fun n => ?_
    exact (hKR n).trans (Nat.mul_le_mul_left KR (Nat.add_le_add_right (Nat.log_le_self 2 n) 1))
  have hpolyN : PolynomiallyBounded fun n =>
      balancedGateCount (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
        (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)) :=
    (((PolynomiallyBounded.const 6).mul (hpolyR.add (.const 1))).mul
      ((hpolyS.add (.const 1)).pow 6)).mono_of_le fun n => balancedGateCount_le _ _
  obtain ⟨KN, hKN⟩ := size_poly_le_mul_log hpolyN
  refine BigOLe.of_le_linear (268435456 * (KN + 1) + KR + 2) 0 fun a => ?_
  set n := (enc a).length
  have h1 := hKR n
  have h2 := hKN n
  have h3 : codeLength (balancedGateCount
      (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
      (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3))) 0 ≤
      268435456 * (Nat.log 2 (balancedGateCount
        (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
        (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3))) + 1) := by
    simpa using (codeLength_bounds _ 0).2
  have h4 : Nat.log 2 (balancedGateCount
      (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
      (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3))) ≤
      Nat.size (balancedGateCount
        (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
        (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3))) := by
    rw [← Nat.log2_eq_log_two]
    exact Nat.log2_le_size _
  have h5 : Nat.log 2 n = Nat.log2 n := (Nat.log2_eq_log_two).symm
  have hL : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
  rw [h5] at h1 h2
  nlinarith

private theorem scanStart_len_inSpace {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpace (fun a => (enc a).length) enc encNat
      (fun a => Nat.log2 (enc a).length + 1) := by
  have h0 := (computableInLogSpace_bitsLength.inSpace_of_length_log length_bitsLength_log).mono_le
    (fun w => Nat.le_succ _)
  exact h0.of_encIn_eq enc fun _ => rfl

private theorem scanStart_rounds_inSpace {α : Type} (enc : α ↪ List Bool) (At Dt : ℕ) :
    ComputableInSpace (fun a => roundsForSize (4 * (At * ((enc a).length + 1) ^ Dt) + 3))
      enc encNat (fun a => Nat.log2 (enc a).length + 1) := by
  have hn := scanStart_len_inSpace enc
  have hpolyT : ComputableInSpace (fun a => 4 * (At * ((enc a).length + 1) ^ Dt) + 3)
      enc encNat (fun a => Nat.log2 (enc a).length + 1) :=
    budget_natAdd (budget_natMul (budget_const 4)
      (budget_natMul (budget_const At) (budget_natPow (budget_natSucc hn) Dt))) (budget_const 3)
  exact (budget_natMul (budget_const 6) (log2_add_one_inSpace hpolyT)).of_enc_eq fun _ =>
    congrArg encNat rfl

private theorem scanStart_gateCount_inSpace {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (cSpace At Dt : ℕ) :
    ComputableInSpace (fun a =>
      balancedGateCount
        (surfBound k (Fintype.card (Option State)) (Fintype.card StackSym)
          (enc a).length (cSpace * (Nat.log2 (enc a).length + 1)))
        (roundsForSize (4 * (At * ((enc a).length + 1) ^ Dt) + 3)))
      enc encNat (fun a => Nat.log2 (enc a).length + 1) :=
  balancedGateCount_inSpace
    (surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) cSpace
      (scanStart_len_inSpace enc))
    (scanStart_rounds_inSpace enc At Dt)

private theorem scanStartConfig_inSpace {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) :
    ComputableInSpace (fun a => scanStartConfig M cSpace At Dt (enc a).length) enc encScanConfig
      (fun a => Nat.log2 (enc a).length + 1) := by
  have hn := scanStart_len_inSpace enc
  have hS := surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) cSpace hn
  have hR := scanStart_rounds_inSpace enc At Dt
  have hN := scanStart_gateCount_inSpace (k := k) (StackSym := StackSym) (State := State)
    enc cSpace At Dt
  have hbits := budget_comp_linear natSize hN
  have hst := startSurfID_inSpace M.withEmptyStackHalt cSpace hn
  have hℓ := budget_comp_linear codeLength_inSpace (budget_prod hN (budget_const 0))
  have hfield := budget_comp_linear fieldContext_inSpace (budget_prod hN (budget_const 0))
  have hexpBound := scanStart_expBound (k := k) (StackSym := StackSym) (State := State)
    enc cSpace At Dt
  have hpow := budget_twoPow (budget_natAdd (budget_natAdd hℓ hR) (budget_const 2)) hexpBound
  exact (encScanConfig_mk_budget hn hS hR hN hbits hst hℓ hpow hfield).of_enc_eq fun _ =>
    congrArg encScanConfig rfl

/-- `scanStart` runs in logarithmic workspace `O(log n)`. -/
theorem scanStart_inSpace {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) :
    ComputableInSpace (scanStart enc M cSpace At Dt) enc encScanState
      (fun a => Nat.log2 (enc a).length + 1) :=
  (encScanState_mk_budget (scanStartConfig_inSpace enc M cSpace At Dt)
    (budget_const .initSeed) (budget_const false)
    (budget_const ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
    (budget_const ⟨0, 0, 0, 0, 0, false, 0, false⟩)
    (budget_const ⟨0, 0, 0, false, 0, 0, 0, false⟩)).of_enc_eq fun _ =>
      congrArg encScanState rfl

section Callbacks

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

theorem scanQuery_inSpace (cSpace : ℕ) :
    ComputableInSpace (scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace)
      encScanState encNat fun st => (encScanState st).length := by
  have hid := budget_id (enc := encScanState) (.refl _)
  have hcfg := encScanState_cfg_budget hid
  have hph := encScanState_phase_budget hid
  have hsc := encScanState_scan_budget hid
  have hd := encScanState_dfs_budget hid
  have hS := encScanConfig_surfCount_budget hcfg
  have hR := encScanConfig_rounds_budget hcfg
  have hn := encScanConfig_inputLen_budget hcfg
  have hdCur := encDfsState_dfsCur_budget hd
  have hTgt := encScanAcc_targetOr_budget hsc
  exact (budget_ite (budget_decideEq hph (budget_const .dfsOrQ1))
    (orChildQuery1_inSpace (k := k) (StackSym := StackSym) (State' := Option State)
      cSpace hS hR hn hdCur)
    (budget_ite (budget_decideEq hph (budget_const .dfsOrQ2))
      (orChildQuery2_inSpace (k := k) (StackSym := StackSym) (State' := Option State)
        cSpace hS hR hn hdCur)
    (budget_ite (budget_decideEq hph (budget_const .orCheck1))
      (orChildQuery1_inSpace (k := k) (StackSym := StackSym) (State' := Option State)
        cSpace hS hR hn hTgt)
    (budget_ite (budget_decideEq hph (budget_const .orCheck2))
      (orChildQuery2_inSpace (k := k) (StackSym := StackSym) (State' := Option State)
        cSpace hS hR hn hTgt)
      (budget_const 0))))).of_enc_eq fun st => by
        unfold scanQuery; simp only [decide_eq_true_eq]

theorem scanHalted_inSpace :
    ComputableInSpace scanHalted encScanState encBool fun st => (encScanState st).length := by
  have hid := budget_id (enc := encScanState) (.refl _)
  have hph := encScanState_phase_budget hid
  exact (budget_finite (encC := encBool) (fun ph =>
    decide (ph = .haltReject) || decide (ph = .haltDone)) hph).of_enc_eq fun _ => rfl

theorem scanAccept_inSpace :
    ComputableInSpace scanAccept encScanState encBool fun st => (encScanState st).length := by
  have hid := budget_id (enc := encScanState) (.refl _)
  have hph := encScanState_phase_budget hid
  have hres := encScanState_resultAccept_budget hid
  exact (budget_boolAnd (budget_decideEq hph (budget_const .haltDone)) hres).of_enc_eq fun _ => rfl

theorem scanBranches_inSpace :
    ComputableInSpace scanBranches encScanState encBool fun st => (encScanState st).length := by
  have hid := budget_id (enc := encScanState) (.refl _)
  have hph := encScanState_phase_budget hid
  have hrem := encDfsState_guessRem_budget (encScanState_dfs_budget hid)
  exact (budget_boolOr (budget_decideEq hph (budget_const .scanBranch))
    (budget_boolAnd (budget_decideEq hph (budget_const .dfsGuessOr))
      (budget_natLt (budget_const 0) hrem))).of_enc_eq fun _ => rfl

theorem scanStackOp_inSpace :
    ComputableInSpace scanStackOp encScanState encStackOp fun st => (encScanState st).length := by
  have hid := budget_id (enc := encScanState) (.refl _)
  have hph := encScanState_phase_budget hid
  have hpb := encDfsState_pushBit_budget (encScanState_dfs_budget hid)
  exact (budget_finite (encC := encStackOp) (fun p : ScanPhase × Bool =>
    if p.1 = .dfsPushDelim then .push none
    else if p.1 = .dfsPushBit then .push (some p.2)
    else if p.1 = .dfsPopBit ∨ p.1 = .dfsPopDone then .pop
    else .stay) (budget_prod hph hpb)).of_enc_eq fun _ => rfl

/-! ### Per-phase linear-space certificates for `scanNextPhase` -/

private def stepInpBit : StepEnv → Bool | (inp, _, _) => inp.getD false
private def stepTopSym : StepEnv → Option BitStackSym | (_, top, _) => top
private def stepBranch : StepEnv → Bool | (_, _, br) => br

private abbrev encNextIn := encProd encScanState encStepEnv
private abbrev nextBs (p : ScanState × StepEnv) : ℕ := (encNextIn p).length

private lemma next_st : ComputableInSpace Prod.fst encNextIn encScanState nextBs :=
  fst encScanState encStepEnv
private lemma next_env : ComputableInSpace Prod.snd encNextIn encStepEnv nextBs :=
  snd encScanState encStepEnv
private lemma next_inpBit :
    ComputableInSpace (fun p : ScanState × StepEnv => stepInpBit p.2) encNextIn encBool nextBs :=
  budget_finite (encC := encBool) stepInpBit next_env
private lemma next_top :
    ComputableInSpace (fun p : ScanState × StepEnv => stepTopSym p.2) encNextIn
      (encOption (encOption encBool)) nextBs :=
  budget_finite (encC := encOption (encOption encBool)) stepTopSym next_env
private lemma next_br :
    ComputableInSpace (fun p : ScanState × StepEnv => stepBranch p.2) encNextIn encBool nextBs :=
  budget_finite (encC := encBool) stepBranch next_env

private abbrev next_cfg := encScanState_cfg_budget next_st
private abbrev next_ph := encScanState_phase_budget next_st
private abbrev next_res := encScanState_resultAccept_budget next_st
private abbrev next_o := encScanState_outer_budget next_st
private abbrev next_sc := encScanState_scan_budget next_st
private abbrev next_d := encScanState_dfs_budget next_st

private abbrev next_inLen := encScanConfig_inputLen_budget next_cfg
private abbrev next_S := encScanConfig_surfCount_budget next_cfg
private abbrev next_R := encScanConfig_rounds_budget next_cfg
private abbrev next_N := encScanConfig_gateCount_budget next_cfg
private abbrev next_bits := encScanConfig_gateBits_budget next_cfg
private abbrev next_start := encScanConfig_startSurf_budget next_cfg
private abbrev next_sLen := encScanConfig_seedLen_budget next_cfg

private abbrev next_seed := encOuterState_seed_budget next_o
private abbrev next_M := encOuterState_layerM_budget next_o
private abbrev next_CC := encOuterState_curCount_budget next_o
private abbrev next_CS := encOuterState_curSum_budget next_o
private abbrev next_mode := encOuterState_outerMode_budget next_o
private abbrev next_OG := encOuterState_outerGate_budget next_o
private abbrev next_NC := encOuterState_nextCount_budget next_o
private abbrev next_NS := encOuterState_nextSum_budget next_o
private abbrev next_LW := encOuterState_andLeftW_budget next_o

private abbrev next_tgt := encScanAcc_targetOr_budget next_sc
private abbrev next_slot := encScanAcc_scanSlot_budget next_sc
private abbrev next_U := encScanAcc_candU_budget next_sc
private abbrev next_SC := encScanAcc_seenCount_budget next_sc
private abbrev next_SS := encScanAcc_seenSum_budget next_sc
private abbrev next_F := encScanAcc_gFound_budget next_sc
private abbrev next_MW := encScanAcc_gMinW_budget next_sc
private abbrev next_T := encScanAcc_gTie_budget next_sc

private abbrev next_dCur := encDfsState_dfsCur_budget next_d
private abbrev next_dW := encDfsState_dfsW_budget next_d
private abbrev next_PV := encDfsState_pushVal_budget next_d
private abbrev next_PB := encDfsState_pushBit_budget next_d
private abbrev next_PA := encDfsState_popAcc_budget next_d
private abbrev next_GR := encDfsState_guessRem_budget next_d
private abbrev next_GV := encDfsState_guessVal_budget next_d
private abbrev next_Q1 := encDfsState_qBit1_budget next_d

/-- Bundled `ComputableInSpace` function over `ScanState × StepEnv`, enabling default-field
frame builders (`mkState_inSpace`, `mkOuter_inSpace`, `mkScan_inSpace`, `mkDfs_inSpace`). -/
private structure NextFn (β : Type) (encB : β ↪ List Bool) where
  fn : ScanState × StepEnv → β
  inSpace : ComputableInSpace fn encNextIn encB nextBs

/-- Space-bounded `ScanState` frame builder with unchanged fields as defaults. -/
private lemma mkState_inSpace
    (phase : NextFn ScanPhase encScanPhase := ⟨_, next_ph⟩)
    (res : NextFn Bool encBool := ⟨_, next_res⟩)
    (outer : NextFn OuterState encOuterState := ⟨_, next_o⟩)
    (scan : NextFn ScanAcc encScanAcc := ⟨_, next_sc⟩)
    (dfs : NextFn DfsState encDfsState := ⟨_, next_d⟩) :
    ComputableInSpace
      (fun p => ScanState.mk p.1.cfg (phase.fn p) (res.fn p) (outer.fn p) (scan.fn p) (dfs.fn p))
      encNextIn encScanState nextBs :=
  encScanState_mk_budget next_cfg phase.inSpace res.inSpace outer.inSpace scan.inSpace dfs.inSpace

private lemma mkOuter_inSpace
    (seed : NextFn ℕ encNat := ⟨_, next_seed⟩)
    (layerM : NextFn ℕ encNat := ⟨_, next_M⟩)
    (curCount : NextFn ℕ encNat := ⟨_, next_CC⟩)
    (curSum : NextFn ℕ encNat := ⟨_, next_CS⟩)
    (outerMode : NextFn ℕ encNat := ⟨_, next_mode⟩)
    (outerGate : NextFn ℕ encNat := ⟨_, next_OG⟩)
    (nextCount : NextFn ℕ encNat := ⟨_, next_NC⟩)
    (nextSum : NextFn ℕ encNat := ⟨_, next_NS⟩)
    (andLeftW : NextFn ℕ encNat := ⟨_, next_LW⟩) :
    ComputableInSpace (fun p => OuterState.mk (seed.fn p) (layerM.fn p) (curCount.fn p)
        (curSum.fn p) (outerMode.fn p) (outerGate.fn p) (nextCount.fn p) (nextSum.fn p)
        (andLeftW.fn p))
      encNextIn encOuterState nextBs :=
  encOuterState_mk_budget seed.inSpace layerM.inSpace curCount.inSpace curSum.inSpace
    outerMode.inSpace outerGate.inSpace nextCount.inSpace nextSum.inSpace andLeftW.inSpace

private lemma mkScan_inSpace
    (targetOr : NextFn ℕ encNat := ⟨_, next_tgt⟩)
    (scanSlot : NextFn ℕ encNat := ⟨_, next_slot⟩)
    (candU : NextFn ℕ encNat := ⟨_, next_U⟩)
    (seenCount : NextFn ℕ encNat := ⟨_, next_SC⟩)
    (seenSum : NextFn ℕ encNat := ⟨_, next_SS⟩)
    (gFound : NextFn Bool encBool := ⟨_, next_F⟩)
    (gMinW : NextFn ℕ encNat := ⟨_, next_MW⟩)
    (gTie : NextFn Bool encBool := ⟨_, next_T⟩) :
    ComputableInSpace (fun p => ScanAcc.mk (targetOr.fn p) (scanSlot.fn p) (candU.fn p)
        (seenCount.fn p) (seenSum.fn p) (gFound.fn p) (gMinW.fn p) (gTie.fn p))
      encNextIn encScanAcc nextBs :=
  encScanAcc_mk_budget targetOr.inSpace scanSlot.inSpace candU.inSpace seenCount.inSpace
    seenSum.inSpace gFound.inSpace gMinW.inSpace gTie.inSpace

private lemma mkDfs_inSpace
    (dfsCur : NextFn ℕ encNat := ⟨_, next_dCur⟩)
    (dfsW : NextFn ℕ encNat := ⟨_, next_dW⟩)
    (pushVal : NextFn ℕ encNat := ⟨_, next_PV⟩)
    (pushBit : NextFn Bool encBool := ⟨_, next_PB⟩)
    (popAcc : NextFn ℕ encNat := ⟨_, next_PA⟩)
    (guessRem : NextFn ℕ encNat := ⟨_, next_GR⟩)
    (guessVal : NextFn ℕ encNat := ⟨_, next_GV⟩)
    (qBit1 : NextFn Bool encBool := ⟨_, next_Q1⟩) :
    ComputableInSpace (fun p => DfsState.mk (dfsCur.fn p) (dfsW.fn p) (pushVal.fn p) (pushBit.fn p)
        (popAcc.fn p) (guessRem.fn p) (guessVal.fn p) (qBit1.fn p))
      encNextIn encDfsState nextBs :=
  encDfsState_mk_budget dfsCur.inSpace dfsW.inSpace pushVal.inSpace pushBit.inSpace
    popAcc.inSpace guessRem.inSpace guessVal.inSpace qBit1.inSpace

private abbrev mkFreshScan_inSpace {tgt : ScanState × StepEnv → ℕ}
    (hTgt : ComputableInSpace tgt encNextIn encNat nextBs) (slot : ℕ) :=
  mkScan_inSpace (targetOr := ⟨_, hTgt⟩) (scanSlot := ⟨_, budget_const slot⟩)
    (candU := ⟨_, budget_const 0⟩) (seenCount := ⟨_, budget_const 0⟩)
    (seenSum := ⟨_, budget_const 0⟩) (gFound := ⟨_, budget_const false⟩)
    (gMinW := ⟨_, budget_const 0⟩) (gTie := ⟨_, budget_const false⟩)

private abbrev next_reject := mkState_inSpace (phase := ⟨_, budget_const .haltReject⟩)

private theorem nextPhase_initSeed_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .initSeed)
      encNextIn encScanState nextBs :=
  (mkState_inSpace (phase := ⟨_, budget_const .outerLoop⟩)
    (outer := ⟨_, mkOuter_inSpace (layerM := ⟨_, budget_const 0⟩) (curCount := ⟨_, budget_const 1⟩)
      (curSum := ⟨_, evalGateWeight_inSpace next_cfg next_seed (budget_const 1)⟩)
      (outerMode := ⟨_, budget_const 0⟩) (outerGate := ⟨_, budget_const 0⟩)
      (nextCount := ⟨_, budget_const 0⟩) (nextSum := ⟨_, budget_const 0⟩)
      (andLeftW := ⟨_, budget_const 0⟩)⟩)).of_enc_eq
    fun ⟨_, _, _, _⟩ => congrArg encScanState rfl

private theorem nextPhase_outerLoop_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .outerLoop)
      encNextIn encScanState nextBs := by
  have hM := next_M
  have hR := next_R
  have hlay := gateLayer_inSpace next_S next_R next_OG
  have htag := gateKindTag_inSpace next_S next_R next_OG
  have hc1 := gateChild1_inSpace next_S next_R next_start next_OG
  have hAdvanceOG :=
    mkState_inSpace (outer := ⟨_, mkOuter_inSpace (outerGate := ⟨_, budget_natSucc next_OG⟩)⟩)
  have hMode0 : ComputableInSpace (fun p =>
      let st := p.1; let cfg := st.cfg; let o := st.outer
      if o.outerGate < cfg.gateCount then
        if gateLayer cfg.surfCount cfg.rounds o.outerGate = 2 * o.layerM + 2 then
          { st with phase := .scanGate, scan := ⟨o.outerGate, 0, 0, 0, 0, false, 0, false⟩ }
        else
          { st with outer := { o with outerGate := o.outerGate + 1 } }
      else if o.layerM < cfg.rounds + 1 then
        { st with outer := { o with
            outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
      else
        { st with phase := .haltReject }) encNextIn encScanState nextBs := by
    have h2m2 : ComputableInSpace (fun p : ScanState × StepEnv => 2 * p.1.outer.layerM + 2)
        encNextIn encNat nextBs := by fun_prop
    have hR1 : ComputableInSpace (fun p : ScanState × StepEnv => p.1.cfg.rounds + 1)
        encNextIn encNat nextBs := by fun_prop
    exact (budget_ite (budget_natLt next_OG next_N)
      (budget_ite (budget_natEq hlay h2m2)
        (mkState_inSpace (phase := ⟨_, budget_const .scanGate⟩)
          (scan := ⟨_, mkFreshScan_inSpace next_OG 0⟩))
        hAdvanceOG)
      (budget_ite (budget_natLt next_M hR1)
        (mkState_inSpace (outer := ⟨_, mkOuter_inSpace (outerMode := ⟨_, budget_const 1⟩)
          (outerGate := ⟨_, budget_const 0⟩) (nextCount := ⟨_, budget_const 0⟩)
          (nextSum := ⟨_, budget_const 0⟩) (andLeftW := ⟨_, budget_const 0⟩)⟩))
        next_reject)).of_enc_eq fun p => by congr 1; simp only [decide_eq_true_eq]
  have hMode1 : ComputableInSpace (fun p =>
      let st := p.1; let cfg := st.cfg; let o := st.outer
      if o.outerGate < cfg.gateCount then
        if gateLayer cfg.surfCount cfg.rounds o.outerGate = 2 * o.layerM + 3 then
          let tag := gateKindTag cfg.surfCount cfg.rounds o.outerGate
          let c1 := gateChild1 cfg.surfCount cfg.rounds cfg.startSurf o.outerGate
          if tag = 1 then
            { st with phase := .scanGate, scan := ⟨c1, 1, 0, 0, 0, false, 0, false⟩ }
          else if tag = 2 then
            { st with phase := .scanGate, scan := ⟨c1, 2, 0, 0, 0, false, 0, false⟩ }
          else
            { st with phase := .haltReject }
        else
          { st with outer := { o with outerGate := o.outerGate + 1 } }
      else
        { st with outer := { o with
            layerM := o.layerM + 1, curCount := o.nextCount, curSum := o.nextSum,
            outerMode := 0, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } })
      encNextIn encScanState nextBs := by
    have h2m3 : ComputableInSpace (fun p : ScanState × StepEnv => 2 * p.1.outer.layerM + 3)
        encNextIn encNat nextBs := by fun_prop
    exact (budget_ite (budget_natLt next_OG next_N)
      (budget_ite (budget_natEq hlay h2m3)
        (budget_ite (budget_natEq htag (budget_const 1))
          (mkState_inSpace (phase := ⟨_, budget_const .scanGate⟩)
            (scan := ⟨_, mkFreshScan_inSpace hc1 1⟩))
          (budget_ite (budget_natEq htag (budget_const 2))
            (mkState_inSpace (phase := ⟨_, budget_const .scanGate⟩)
              (scan := ⟨_, mkFreshScan_inSpace hc1 2⟩))
            next_reject))
        hAdvanceOG)
      (mkState_inSpace (outer := ⟨_, mkOuter_inSpace (layerM := ⟨_, budget_natSucc next_M⟩)
        (curCount := ⟨_, next_NC⟩) (curSum := ⟨_, next_NS⟩) (outerMode := ⟨_, budget_const 0⟩)
        (outerGate := ⟨_, budget_const 0⟩) (nextCount := ⟨_, budget_const 0⟩)
        (nextSum := ⟨_, budget_const 0⟩) (andLeftW := ⟨_, budget_const 0⟩)⟩))).of_enc_eq
      fun p => by congr 1; simp only [decide_eq_true_eq]
  exact (budget_ite (budget_natEq next_mode (budget_const 0)) hMode0 hMode1).of_enc_eq
    fun ⟨_, _, _, _⟩ => by congr 1; unfold scanNextPhase; simp only [decide_eq_true_eq]

private theorem nextPhase_scanGate_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .scanGate)
      encNextIn encScanState nextBs := by
  have hM := next_M
  have hlay := gateLayer_inSpace next_S next_R next_U
  have h2m1 : ComputableInSpace (fun p : ScanState × StepEnv => 2 * p.1.outer.layerM + 1)
      encNextIn encNat nextBs := by fun_prop
  exact (budget_ite (budget_natLt next_U next_N)
    (budget_ite (budget_natEq hlay h2m1)
      (mkState_inSpace (phase := ⟨_, budget_const .scanBranch⟩))
      (mkState_inSpace (scan := ⟨_, mkScan_inSpace (candU := ⟨_, budget_natSucc next_U⟩)⟩)))
    (budget_ite (budget_boolAnd (budget_natEq next_SC next_CC) (budget_natEq next_SS next_CS))
      (mkState_inSpace (phase := ⟨_, budget_const .scanReturn⟩)) next_reject)).of_enc_eq
    fun ⟨_, _, _, _⟩ => by
      congr 1; unfold scanNextPhase; simp only [decide_eq_true_eq, Bool.and_eq_true]

private theorem nextPhase_scanBranch_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .scanBranch)
      encNextIn encScanState nextBs :=
  (budget_ite next_br
    (mkState_inSpace (phase := ⟨_, budget_const .dfsStep⟩)
      (dfs := ⟨_, mkDfs_inSpace (dfsCur := ⟨_, next_U⟩) (dfsW := ⟨_, budget_const 0⟩)⟩))
    (mkState_inSpace (phase := ⟨_, budget_const .scanGate⟩)
      (scan := ⟨_, mkScan_inSpace (candU := ⟨_, budget_natSucc next_U⟩)⟩))).of_enc_eq
    fun ⟨_, _, _, _⟩ => congrArg encScanState rfl

private theorem nextPhase_dfsStep_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .dfsStep)
      encNextIn encScanState nextBs := by
  have htag := gateKindTag_inSpace next_S next_R next_dCur
  have hc1 := gateChild1_inSpace next_S next_R next_start next_dCur
  have hc2 := gateChild2_inSpace next_S next_R next_dCur
  have hw := evalGateWeight_inSpace next_cfg next_seed next_dCur
  have hBitNat := budget_finite (encC := encNat) (fun t : Option BitStackSym =>
    match t with | some (some b) => b.toNat | _ => 0) next_top
  have hTopIsNone := budget_finite (encC := encBool)
    (fun t : Option BitStackSym => t.isNone) next_top
  have hTopIsDelim := budget_finite (encC := encBool)
    (fun t : Option BitStackSym => decide (t = some none)) next_top
  have hLeaf := budget_ite hTopIsNone
    (mkState_inSpace (phase := ⟨_, budget_const .orCheck1⟩)
      (scan := ⟨_, mkScan_inSpace (seenCount := ⟨_, budget_natSucc next_SC⟩)
        (seenSum := ⟨_, budget_natAdd next_SS next_dW⟩)⟩))
    (budget_ite hTopIsDelim
      (mkState_inSpace (phase := ⟨_, budget_const .dfsPopDone⟩)
        (dfs := ⟨_, mkDfs_inSpace (dfsCur := ⟨_, budget_const 0⟩)⟩))
      (mkState_inSpace (phase := ⟨_, budget_const .dfsPopBit⟩)
        (dfs := ⟨_, mkDfs_inSpace (popAcc := ⟨_, hBitNat⟩)⟩)))
  refine (budget_ite (budget_natEq htag (budget_const 0)) hLeaf
    (budget_ite (budget_natEq htag (budget_const 1))
      (mkState_inSpace (dfs := ⟨_, mkDfs_inSpace (dfsCur := ⟨_, hc1⟩)
        (dfsW := ⟨_, budget_natAdd next_dW hw⟩)⟩))
    (budget_ite (budget_natEq htag (budget_const 2))
      (mkState_inSpace (phase := ⟨_, budget_const .dfsPushDelim⟩)
        (dfs := ⟨_, mkDfs_inSpace (dfsCur := ⟨_, hc1⟩)
          (dfsW := ⟨_, budget_natAdd next_dW hw⟩) (pushVal := ⟨_, hc2⟩)⟩))
    (budget_ite (budget_natEq htag (budget_const 3))
      (mkState_inSpace (phase := ⟨_, budget_const .dfsGuessOr⟩)
        (dfs := ⟨_, mkDfs_inSpace (guessRem := ⟨_, next_bits⟩)
          (guessVal := ⟨_, budget_const 0⟩)⟩))
      next_reject)))).of_enc_eq fun ⟨_, _, top, _⟩ => ?_
  congr 1; unfold scanNextPhase stepTopSym
  cases top with
  | none => simp only [Option.isNone_none, ↓reduceIte, decide_eq_true_eq]
  | some s =>
    cases s with
    | none => simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    | some b =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        Option.some.injEq, reduceCtorEq]

private theorem nextPhase_dfsPush_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) (isDelim : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept
      (if isDelim then .dfsPushDelim else .dfsPushBit))
      encNextIn encScanState nextBs := by
  have hPV := next_PV
  have hBit : ComputableInSpace (fun p : ScanState × StepEnv => decide (p.1.dfs.pushVal % 2 = 1))
      encNextIn encBool nextBs := by fun_prop
  have hHalf : ComputableInSpace (fun p : ScanState × StepEnv => p.1.dfs.pushVal / 2)
      encNextIn encNat nextBs := by fun_prop
  refine (budget_ite (budget_natEq hPV (budget_const 0))
    (mkState_inSpace (phase := ⟨_, budget_const .dfsStep⟩))
    (mkState_inSpace (phase := ⟨_, budget_const .dfsPushBit⟩)
      (dfs := ⟨_, mkDfs_inSpace (pushVal := ⟨_, hHalf⟩) (pushBit := ⟨_, hBit⟩)⟩))).of_enc_eq
    fun ⟨_, _, _, _⟩ => ?_
  congr 1
  cases isDelim <;> simp only [scanNextPhase, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true]

private theorem nextPhase_dfsPopBit_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .dfsPopBit)
      encNextIn encScanState nextBs := by
  have hPA := next_PA
  have hBitNat := budget_finite (encC := encNat) (fun t : Option BitStackSym =>
    match t with | some (some b) => b.toNat | _ => 0) next_top
  have hNewPA : ComputableInSpace (fun p : ScanState × StepEnv =>
      2 * p.1.dfs.popAcc + match stepTopSym p.2 with | some (some b) => b.toNat | _ => 0)
      encNextIn encNat nextBs := by fun_prop
  have hIsBit := budget_finite (encC := encBool) (fun t : Option BitStackSym =>
    match t with | some (some _) => true | _ => false) next_top
  have hIsDelim := budget_finite (encC := encBool)
    (fun t : Option BitStackSym => decide (t = some none)) next_top
  refine (budget_ite hIsBit
    (mkState_inSpace (phase := ⟨_, budget_const .dfsPopBit⟩)
      (dfs := ⟨_, mkDfs_inSpace (popAcc := ⟨_, hNewPA⟩)⟩))
    (budget_ite hIsDelim
      (mkState_inSpace (phase := ⟨_, budget_const .dfsPopDone⟩)
        (dfs := ⟨_, mkDfs_inSpace (dfsCur := ⟨_, hPA⟩)⟩))
      next_reject)).of_enc_eq fun ⟨_, _, top, _⟩ => ?_
  congr 1; unfold scanNextPhase stepTopSym
  cases top with
  | none => simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, decide_false]
  | some s =>
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, decide_true]

private theorem nextPhase_dfsPopDone_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .dfsPopDone)
      encNextIn encScanState nextBs :=
  (mkState_inSpace (phase := ⟨_, budget_const .dfsStep⟩)).of_enc_eq
    fun ⟨_, _, _, _⟩ => congrArg encScanState rfl

private theorem nextPhase_dfsGuessOr_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .dfsGuessOr)
      encNextIn encScanState nextBs := by
  have hGV := next_GV
  have hBrNat := budget_finite (encC := encNat) Bool.toNat next_br
  have hNewGV : ComputableInSpace (fun p : ScanState × StepEnv =>
      2 * p.1.dfs.guessVal + (stepBranch p.2).toNat) encNextIn encNat nextBs := by fun_prop
  exact (budget_ite (budget_natLt (budget_const 0) next_GR)
    (mkState_inSpace (dfs := ⟨_, mkDfs_inSpace (guessRem := ⟨_, budget_natPred next_GR⟩)
      (guessVal := ⟨_, hNewGV⟩)⟩))
    (budget_ite (budget_natLt next_GV next_N)
      (mkState_inSpace (phase := ⟨_, budget_const .dfsOrQ1⟩)) next_reject)).of_enc_eq
    fun ⟨_, _, _, _⟩ => by congr 1; unfold scanNextPhase stepBranch; simp only [decide_eq_true_eq]

private theorem nextPhase_dfsOrQ1_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .dfsOrQ1)
      encNextIn encScanState nextBs :=
  (mkState_inSpace (phase := ⟨_, budget_const .dfsOrQ2⟩)
    (dfs := ⟨_, mkDfs_inSpace (qBit1 := ⟨_, next_inpBit⟩)⟩)).of_enc_eq
    fun ⟨_, _, _, _⟩ => congrArg encScanState rfl

private theorem nextPhase_dfsOrQ2_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .dfsOrQ2)
      encNextIn encScanState nextBs :=
  (budget_ite
    (orChildBool_inSpace M.withEmptyStackHalt cSpace next_S next_R next_inLen
      next_dCur next_GV next_Q1 next_inpBit)
    (mkState_inSpace (phase := ⟨_, budget_const .dfsStep⟩)
      (dfs := ⟨_, mkDfs_inSpace (dfsCur := ⟨_, next_GV⟩)⟩))
    next_reject).of_enc_eq fun ⟨_, _, _, _⟩ => congrArg encScanState rfl

private theorem nextPhase_orCheck1_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .orCheck1)
      encNextIn encScanState nextBs :=
  (mkState_inSpace (phase := ⟨_, budget_const .orCheck2⟩)
    (dfs := ⟨_, mkDfs_inSpace (qBit1 := ⟨_, next_inpBit⟩)⟩)).of_enc_eq
    fun ⟨_, _, _, _⟩ => congrArg encScanState rfl

private theorem nextPhase_orCheck2_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .orCheck2)
      encNextIn encScanState nextBs := by
  have hok := orChildBool_inSpace M.withEmptyStackHalt cSpace next_S next_R next_inLen
    next_tgt next_U next_Q1 next_inpBit
  have hUSucc := budget_natSucc next_U
  have hSkip := mkState_inSpace (phase := ⟨_, budget_const .scanGate⟩)
    (scan := ⟨_, mkScan_inSpace (candU := ⟨_, hUSucc⟩)⟩)
  have hUpdFirst := mkState_inSpace (phase := ⟨_, budget_const .scanGate⟩)
    (scan := ⟨_, mkScan_inSpace (candU := ⟨_, hUSucc⟩) (gFound := ⟨_, budget_const true⟩)
      (gMinW := ⟨_, next_dW⟩) (gTie := ⟨_, budget_const false⟩)⟩)
  have hUpdTie := mkState_inSpace (phase := ⟨_, budget_const .scanGate⟩)
    (scan := ⟨_, mkScan_inSpace (candU := ⟨_, hUSucc⟩) (gFound := ⟨_, budget_const true⟩)
      (gTie := ⟨_, budget_const true⟩)⟩)
  have hUpd := budget_ite (budget_boolNot next_F) hUpdFirst
    (budget_ite (budget_natLt next_dW next_MW) hUpdFirst
      (budget_ite (budget_natEq next_dW next_MW) hUpdTie hSkip))
  refine (budget_ite hok hUpd hSkip).of_enc_eq fun ⟨st, inpOpt, _, _⟩ => ?_
  congr 1; unfold scanNextPhase ScanOrResult.update stepInpBit
  by_cases h1 : orChildBool M.withEmptyStackHalt st.cfg.surfCount st.cfg.rounds st.cfg.inputLen
      (cSpace * (Nat.log2 st.cfg.inputLen + 1)) st.scan.targetOr st.scan.candU
      st.dfs.qBit1 (inpOpt.getD false) = true
  · simp only [h1, ↓reduceIte]
    cases st.scan.gFound <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true]
    by_cases hlt : st.dfs.dfsW < st.scan.gMinW
    · simp only [hlt, ↓reduceIte, decide_true]
    · by_cases heq : st.dfs.dfsW = st.scan.gMinW <;>
        simp only [hlt, heq, lt_irrefl, ↓reduceIte, decide_false, decide_true, Bool.false_eq_true,
          beq_iff_eq]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]

private theorem nextPhase_scanReturn_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanNextPhase M cSpace targetAccept .scanReturn)
      encNextIn encScanState nextBs := by
  have hOGSucc := budget_natSucc next_OG
  have hNextOG := mkState_inSpace (phase := ⟨_, budget_const .outerLoop⟩)
    (outer := ⟨_, mkOuter_inSpace (outerGate := ⟨_, hOGSucc⟩)⟩)
  have hSeedOk : ComputableInSpace
      (fun p : ScanState × StepEnv => decide (Nat.size (p.1.outer.seed + 1) ≤ p.1.cfg.seedLen))
      encNextIn encBool nextBs :=
    (budget_boolNot (budget_natLt next_sLen
      (budget_comp_linear natSize (budget_natSucc next_seed)))).of_enc_eq fun p => by
      congr 1; by_cases h : Nat.size (p.1.outer.seed + 1) ≤ p.1.cfg.seedLen
      · simp only [h, decide_true, Nat.not_lt_of_le, decide_false, Bool.not_false]
      · simp only [h, decide_false, show p.1.cfg.seedLen < Nat.size (p.1.outer.seed + 1) by omega,
          decide_true, Bool.not_true]
  have hSlot0 := budget_ite next_T
    (budget_ite hSeedOk
      (mkState_inSpace (phase := ⟨_, budget_const .initSeed⟩)
        (outer := ⟨_, mkOuter_inSpace (seed := ⟨_, budget_natSucc next_seed⟩)⟩))
      next_reject)
    (budget_ite
      (budget_boolAnd (budget_natEq next_M (budget_natSucc next_R))
        (budget_natEq next_OG (bOffOutput_inSpace next_S next_R)))
      (mkState_inSpace (phase := ⟨_, budget_const .haltDone⟩)
        (res := ⟨_, budget_finite (encC := encBool) (fun b : Bool => b == targetAccept) next_F⟩))
      hNextOG)
  have hw := evalGateWeight_inSpace next_cfg next_seed next_OG
  have hSlot1 := budget_ite next_F
    (mkState_inSpace (phase := ⟨_, budget_const .outerLoop⟩)
      (outer := ⟨_, mkOuter_inSpace (outerGate := ⟨_, hOGSucc⟩)
        (nextCount := ⟨_, budget_natSucc next_NC⟩)
        (nextSum := ⟨_, budget_natAdd next_NS (budget_natAdd hw next_MW)⟩)⟩)) hNextOG
  have hSlot2 := budget_ite next_F
    (mkState_inSpace (phase := ⟨_, budget_const .scanGate⟩)
      (outer := ⟨_, mkOuter_inSpace (andLeftW := ⟨_, next_MW⟩)⟩)
      (scan := ⟨_, mkFreshScan_inSpace (gateChild2_inSpace next_S next_R next_OG) 3⟩)) hNextOG
  have hSlot3 := budget_ite next_F
    (mkState_inSpace (phase := ⟨_, budget_const .outerLoop⟩)
      (outer := ⟨_, mkOuter_inSpace (outerGate := ⟨_, hOGSucc⟩)
        (nextCount := ⟨_, budget_natSucc next_NC⟩)
        (nextSum := ⟨_, budget_natAdd next_NS
          (budget_natAdd (budget_natAdd hw next_LW) next_MW)⟩)⟩))
    hNextOG
  exact (budget_ite (budget_natEq next_slot (budget_const 0)) hSlot0
    (budget_ite (budget_natEq next_slot (budget_const 1)) hSlot1
    (budget_ite (budget_natEq next_slot (budget_const 2)) hSlot2
    (budget_ite (budget_natEq next_slot (budget_const 3)) hSlot3 next_reject)))).of_enc_eq
    fun ⟨_, _, _, _⟩ => by
      congr 1; unfold scanNextPhase; simp only [decide_eq_true_eq, Bool.and_eq_true]

theorem scanNext_inSpace (M : AuxPDA k Bool StackSym State) (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpace (scanMachine M cSpace targetAccept).next
      (encProd encScanState encStepEnv) encScanState
      fun p => (encProd encScanState encStepEnv p).length := by
  have hphCode : ComputableInSpace (fun p : ScanState × StepEnv => phaseCode p.1.phase)
      encNextIn encNat nextBs :=
    (encScanState_phase_budget next_st).of_enc_eq fun _ => rfl
  have hdisp := ComputableInSpace.dispatch phaseList .haltReject
    (fun ph p => scanNextPhase M cSpace targetAccept ph p) (fun ph => by
      cases ph with
      | initSeed => exact nextPhase_initSeed_inSpace M cSpace targetAccept
      | outerLoop => exact nextPhase_outerLoop_inSpace M cSpace targetAccept
      | scanGate => exact nextPhase_scanGate_inSpace M cSpace targetAccept
      | scanBranch => exact nextPhase_scanBranch_inSpace M cSpace targetAccept
      | dfsStep => exact nextPhase_dfsStep_inSpace M cSpace targetAccept
      | dfsPushDelim => exact nextPhase_dfsPush_inSpace M cSpace targetAccept true
      | dfsPushBit => exact nextPhase_dfsPush_inSpace M cSpace targetAccept false
      | dfsPopBit => exact nextPhase_dfsPopBit_inSpace M cSpace targetAccept
      | dfsPopDone => exact nextPhase_dfsPopDone_inSpace M cSpace targetAccept
      | dfsGuessOr => exact nextPhase_dfsGuessOr_inSpace M cSpace targetAccept
      | dfsOrQ1 => exact nextPhase_dfsOrQ1_inSpace M cSpace targetAccept
      | dfsOrQ2 => exact nextPhase_dfsOrQ2_inSpace M cSpace targetAccept
      | orCheck1 => exact nextPhase_orCheck1_inSpace M cSpace targetAccept
      | orCheck2 => exact nextPhase_orCheck2_inSpace M cSpace targetAccept
      | scanReturn => exact nextPhase_scanReturn_inSpace M cSpace targetAccept
      | haltReject => exact next_st.of_enc_eq fun ⟨_, _, _, _⟩ => congrArg encScanState rfl
      | haltDone => exact next_st.of_enc_eq fun ⟨_, _, _, _⟩ => congrArg encScanState rfl) hphCode
  exact hdisp.of_enc_eq fun p => congrArg encScanState (by
    rw [phaseList_getD_phaseCode]; rfl)

end Callbacks

end InSpace

end Cslib.Complexity.LogCFL.UniformScan
