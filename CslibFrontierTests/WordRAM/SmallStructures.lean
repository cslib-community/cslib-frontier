/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.PrimeTable
import CslibFrontier.Computability.WordRAM.Multiword.Mul
import CslibFrontier.Computability.WordRAM.Multiword.Shift
import CslibFrontier.Computability.WordRAM.WordStack
import CslibFrontier.DataStructure.FusionTree.WordRAM.MSBProgram
import CslibFrontier.DataStructure.PrefixSums.WordRAM.Dynamic
import CslibFrontier.DataStructure.Queue.WordRAM.RegisterDynamic

set_option linter.privateModule false
/-! ## WordRAMMultiword -/

section WordRAMMultiwordSection

/-! Maximal digits, odd widths, zero-length operands, and actual instruction counts. -/

namespace WordRAMMultiwordTests

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.WordRAM.Multiword.Schoolbook

/-- Observe the output digits and charged instruction count of the actual interpreter. -/
def observed (w m n : ℕ) (a : Fin m → ℕ) (b : Fin n → ℕ) :
    Option (List ℕ × ℕ) :=
  ((fixedProgram m n).eval w 0 (input m n a b)).map fun (y, t) =>
    ((outputRegs m n).map y.regs, t)

/-- Maximal digits, odd widths, unequal lengths, internal zero digits, zero-length operands,
width exclusions below `2`, and code size of `fixedProgram 18 18`. -/
example :
    observed 2 2 2 ![1, 1] ![1, 1] = some ([1, 0, 0, 1], 41) ∧
    observed 3 3 3 ![1, 1, 1] ![1, 1, 1] = some ([1, 0, 0, 0, 1, 1], 80) ∧
    observed 4 3 2 ![3, 3, 3] ![3, 3] = some ([1, 0, 3, 2, 3], 64) ∧
    observed 2 3 2 ![1, 0, 1] ![1, 1] = some ([1, 1, 1, 1, 0], 64) ∧
    (observed 2 0 3 ![] ![1, 1, 1] = some ([0, 0, 0], 11) ∧
      observed 2 3 0 ![1, 1, 1] ![] = some ([0, 0, 0], 32) ∧
      observed 2 0 0 ![] ![] = some ([], 8)) ∧
    (observed 1 2 2 ![0, 0] ![0, 0] = none ∧
      observed 0 2 2 ![0, 0] ![0, 0] = none) ∧
    (fixedProgram 18 18).size = 2465 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, size_fixedProgram 18 18⟩

/-- The full six-word product contract has a bounded concrete instance at width two. -/
example : ∃ x y : Data 76, x.Bounded 2 ∧ y.Bounded 2 ∧
    Exec 2 (fixedProgram 18 18) x y 2465 ∧
    Multiword.value (radix 2) x (leftRegs 18 18) = 4095 ∧
    Multiword.value (radix 2) x (rightRegs 18 18) = 4095 ∧
    Multiword.Bounded (radix 2) y (outputRegs 18 18) ∧
    Multiword.value (radix 2) y (outputRegs 18 18) = 4095 * 4095 :=
  six_word_product (by decide) (by decide) (by decide)

end WordRAMMultiwordTests

end WordRAMMultiwordSection

/-! ## WordRAMMSB -/

section WordRAMMSBSection

/-! Actual shift/transfer regressions and nonvacuous MSB execution clients. Full MSB
interpretation is deliberately avoided here; the charged execution theorem covers it. -/

open Cslib.WordRAM Cslib.WordRAM.Multiword

namespace WordRAMMSBTests

def shiftInput (s : ℕ) : Data 9 := ⟨![7, 7, 7, 7, 3, 3, 7, 7, s], fun _ => 7⟩

/-- Whole-digit, residual, zero, and beyond-capacity shifts execute on real instructions. -/
example : ∀ s ∈ [0, 1, 2, 3, 4, 5, 6],
    ((Shift.program 4 [4, 5] [6, 7] 8).eval 4 0 (shiftInput s)).map
      (fun (y, _) => y.regs 6 + 4 * y.regs 7) = some (15 >>> s) := by decide

def oddShiftInput (s : ℕ) : Data 9 := ⟨![7, 7, 7, 7, 1, 1, 7, 7, s], fun _ => 3⟩

example : ∀ s ∈ [0, 1, 2, 3, 4, 5, 6, 7],
    ((Shift.program 3 [4, 5] [6, 7] 8).eval 3 0 (oddShiftInput s)).map
      (fun (y, _) => y.regs 6 + 2 * y.regs 7) = some (3 >>> s) := by decide

/-- Both conversions are charged, including radix setup. -/
def roundTrip : Code .standard 8 :=
  .seq (Transfer.split 4 [5, 6, 7]) (Transfer.assemble [5, 6, 7] 4)

example : ∀ q ∈ List.range 8,
    (roundTrip.eval 3 0 ⟨![7, 7, 7, 7, q, 7, 7, 7], fun _ => 5⟩).map
      (fun (y, t) => (y.regs 4, t, y.mem 12)) = some (q, 28, 5) := by decide

open Cslib.DataStructure.FusionTree.WordRAM.MSB

/-- The singleton-input endpoint includes a real width-two instance. -/
example : ∃ t ≤ 200001, Executes 2 (Program.program 2) (State.init [3]) 1 t := by
  simpa using Program.executes_program (by decide : 2 ≤ 2) (by decide : 3 < 2 ^ 2)

/-- Dirty but fitting workspace, a fitting scalar input, and nonzero memory. -/
def input (w q : ℕ) : Data (Bank.capacity 44 + 4) :=
  ⟨fun i => if i = Bank.inputReg then q else 2 ^ w - 1, fun a => (a + 1) % 2 ^ w⟩

/-- Scalar MSB execution on `31` at width `5` and `0` at width `3`, plus fixed register capacity
and code-size bounds. -/
example (w : ℕ) :
    (∃ y, ExecWithin 5 (Program.scalarCode 5) (input 5 31) y 200000 ∧
      y.regs Program.output = 4 ∧ y.mem = (input 5 31).mem) ∧
    (∃ y, ExecWithin 3 (Program.scalarCode 3) (input 3 0) y 200000 ∧
      y.regs Program.output = 0 ∧ y.mem = (input 3 0).mem) ∧
    Bank.capacity 44 + 4 = 836 ∧
    (Program.scalarCode w).size ≤ 200000 := by
  have hlog : (31 : ℕ).log2 = 4 := by decide
  refine ⟨?_, ?_, by decide, Program.size_scalarCode w⟩
  · simpa only [input, ↓reduceIte, hlog] using
      Program.exec_scalarCode (by decide : 3 ≤ 5) (input 5 31) (by decide)
  · simpa only [input, ↓reduceIte, Nat.log2_zero] using
      Program.exec_scalarCode (by decide : 3 ≤ 3) (input 3 0) (by decide)

end WordRAMMSBTests

end WordRAMMSBSection

/-! ## WordRAMPrimeTable -/

section WordRAMPrimeTableSection

/-! # Native trial division and prime bitmap regressions -/

namespace CslibFrontierTests.WordRAMPrimeTable

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM

private def trialInput (n : ℕ) : Data 6 := (Data.init []).set PrimeTrial.arg n

/-- The smallest candidate is prime; the first composite and a larger prime are distinguished. -/
example : (Code.eval 8 8 PrimeTrial.program (trialInput 2)).map
      (fun yn => yn.1.regs PrimeTrial.flag) = some 1 ∧
    (Code.eval 8 8 PrimeTrial.program (trialInput 4)).map
      (fun yn => yn.1.regs PrimeTrial.flag) = some 0 ∧
    (Code.eval 8 8 PrimeTrial.program (trialInput 7)).map
      (fun yn => yn.1.regs PrimeTrial.flag) = some 1 := by decide

/-- The generic trial-division theorem is admissible on a composite candidate. -/
example : ∃ y, ExecWithin 8 PrimeTrial.program (trialInput 4) y 20 ∧
    y.regs PrimeTrial.flag = 0 ∧ y.regs PrimeTrial.arg = 4 ∧ y.mem 0 = 0 := by
  obtain ⟨y, hy, hf, ha, hm⟩ := PrimeTrial.exec (w := 8) (trialInput 4)
    (by decide) (by decide)
  exact ⟨y, hy, hf.trans (by decide), ha, by rw [hm]; rfl⟩

private def tableInput (n : ℕ) : Data 15 :=
  ⟨fun i => if i = PrimeTable.limit then n else if i = PrimeTable.base then 20 else 0,
    fun _ => 79⟩

private def observe (n : ℕ) : Option (List ℕ × ℕ) :=
  (Code.eval 8 (n + 1) PrimeTable.program (tableInput n)).map fun yn =>
    ((List.range (n + 1)).map (fun i => yn.1.mem (20 + i)), yn.1.regs PrimeTable.count)

/-- Zero and one are not prime; the length-two boundary adds the first prime bit. -/
example : observe 0 = some ([0], 0) ∧ observe 1 = some ([0, 0], 0) ∧
    observe 2 = some ([0, 0, 1], 1) := by decide

attribute [local irreducible] observe in
/-- The complete bitmap overwrites nonzero memory and counts all four primes up to ten. -/
example : observe 10 = some ([0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0], 4) := by decide +kernel

/-- The quantitative complete-table contract has a satisfiable frame and fit instance. -/
example : ∃ y, ExecWithin 8 PrimeTable.program (tableInput 10) y 943 ∧
    y.regs PrimeTable.count = 4 ∧ y.mem 22 = 1 ∧ y.mem 24 = 0 ∧
    y.mem 19 = 79 ∧ y.mem 31 = 79 := by
  obtain ⟨y, hy, hm, hc, _⟩ := PrimeTable.exec (w := 8) (tableInput 10)
    (by decide) (by decide)
  refine ⟨y, hy, hc.trans (by decide), ?_, ?_, ?_, ?_⟩ <;> rw [hm] <;> decide

/-- A fitting base can still have a nonfitting bitmap endpoint, and then execution faults. -/
example : (Code.eval 8 6 PrimeTable.program
    ((tableInput 5).set PrimeTable.base 253)).map (fun yn => yn.1.regs PrimeTable.count) =
      none := by decide

end CslibFrontierTests.WordRAMPrimeTable

end WordRAMPrimeTableSection

/-! ## WordRAMPrefixSums -/

section WordRAMPrefixSumsSection

/-! Nonvacuity, boundary queries, persistence and actual interpreter checks for prefix sums. -/


open Cslib Cslib.WordRAM Cslib.DataStructure.PrefixSums.WordRAM

namespace WordRAMPrefixSumsTests

/-- The implementation has no code dependency on height or word width, and a represented
four-element array exists with its seven-word tree starting at address ten. -/
example (h w h' w' : ℕ) :
    (program h w).code = (program h' w').code ∧
    Rep 2 10 8 [0, 0, 0, 0] (zeroData 2 10) :=
  ⟨rfl, rep_zeroData (by decide)⟩

/-- Two updates followed by overlapping queries, preserving the array between calls. -/
def client : (spec 2 8).Client (List ℕ) :=
  .liftBind (.add 1 5) fun _ =>
  .liftBind (.add 3 7) fun _ =>
  .liftBind (.sum 2) fun a =>
  .liftBind (.sum 4) fun b => .pure [a, b]

/-- The generic adaptive theorem supplies the two answers, final array and cumulative bound. -/
example : ∃ y traces, DataStructure.Executes ((program 2 8).ExecOp 8) client
      (zeroData 2 10) [5, 12] y traces ∧ Rep 2 10 8 [0, 5, 0, 7] y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤ 204 :=
  client_spec (by decide) client (rep_zeroData (by decide)) (by
    change (1 < 4 ∧ Fits 8 5) ∧ (3 < 4 ∧ Fits 8 12) ∧ 2 ≤ 4 ∧ 4 ≤ 4 ∧ True
    decide)

/-- A second call can be selected from the answer actually observed by the first. -/
def adaptive : (spec 2 8).Client ℕ :=
  .liftBind (.sum 4) fun (total : ℕ) =>
  .liftBind (.add 0 (total + 1)) fun _ =>
  .liftBind (.sum 1) fun first => .pure first

example : ∃ y traces, DataStructure.Executes ((program 2 8).ExecOp 8) adaptive
      (zeroData 2 10) 1 y traces ∧ Rep 2 10 8 [1, 0, 0, 0] y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤ 153 :=
  client_spec (b := 10) (by decide) adaptive (rep_zeroData (by decide)) (by
    change 4 ≤ 4 ∧ (0 < 4 ∧ Fits 8 1) ∧ 1 ≤ 4 ∧ True
    decide)

/-- Run the actual structured interpreter repeatedly, retaining persistent memory and recording
prefix-sum query answers. -/
def runCalls : List (DataStructure.PrefixSums.Op ℕ) → Data 14 → Option (Data 14 × List ℕ × ℕ)
  | [], x => some (x, [], 0)
  | .add i δ :: os, x => do
    let (y, (), cost) ← (program 2 8).eval 8 4 (.add i δ) x
    let (z, answers, time) ← runCalls os y
    pure (z, answers, cost + time)
  | .sum i :: os, x => do
    let (y, answer, cost) ← (program 2 8).eval 8 4 (.sum i) x
    let (z, answers, time) ← runCalls os y
    pure (z, answer :: answers, cost + time)

/-- Boundary prefixes and both children are exercised on real machine execution. -/
example : ((runCalls [.sum 0, .add 0 2, .add 2 3, .sum 1, .sum 3, .sum 4]
    (zeroData 2 10)).map fun r => r.2.1) = some [0, 2, 5, 5] := by decide +kernel

/-- Out-of-range operations and overflowing updates are excluded by the specification, and the
bounded-word machine faults when an actual aggregate addition overflows. -/
example :
    ¬(spec 2 8).valid [0, 0, 0, 0] (.add 4 1) ∧
    ¬(spec 2 8).valid [255, 0, 0, 0] (.add 0 1) ∧
    (((zeroData 2 10).write 10 255) |> fun x =>
      (program 2 8).eval 8 4 (.add 0 1) x).isNone = true :=
  ⟨by simp, by simp [fits_iff], by decide⟩

end WordRAMPrefixSumsTests

end WordRAMPrefixSumsSection

/-! ## WordRAMQueue -/

section WordRAMQueueSection

/-!
# A worked adaptive FIFO example

Enqueue `a`, enqueue `b`, dequeue the oldest value, then enqueue the observed value again.
The final dequeue must return `b`, leaving `[a]`. The reinsertion is adaptive: it uses the
observed word, rather than reading the hidden FIFO list. This exercises a rear-to-front transfer,
a nonempty-front dequeue, and an enqueue while both stack regions contain live values.
-/


open Cslib Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Queue

namespace WordRAMQueueTest

-- A malformed option tag is rejected at the native queue's actual output boundary.
example : (Queue.WordRAM.implementation 2 1).decode .dequeue (fun _ => 2) = none := by
  rw [Queue.WordRAM.decode_dequeue]
  decide

/-- An adaptive FIFO client, with no access to either stack representation. -/
def cycle {w capacity : ℕ} (a b : ℕ) :
    (Queue.WordRAM.spec w capacity).Client (Option ℕ × Option ℕ) :=
  .liftBind (.enqueue a) fun _ =>
  .liftBind (.enqueue b) fun _ =>
  .liftBind .dequeue fun first =>
  .liftBind (.enqueue (first.getD 0)) fun _ =>
  .liftBind .dequeue fun second => .pure (first, second)

example {w capacity a b : ℕ} :
    (Queue.WordRAM.spec w capacity).runClient [] (cycle a b) =
      ((some a, some b), [a], [.enqueue a, .enqueue b, .dequeue, .enqueue a, .dequeue]) := rfl

theorem cycle_valid {w capacity a b : ℕ} (hc : 2 ≤ capacity) (ha : Fits w a) (hb : Fits w b) :
    (Queue.WordRAM.spec w capacity).ValidHistory []
      ((Queue.WordRAM.spec w capacity).clientHistory [] (cycle a b)) := by
  exact ⟨⟨by simpa using (show 0 < capacity by omega), ha⟩,
    ⟨⟨by simpa using (show 1 < capacity by omega), hb⟩,
    trivial, ⟨by simpa using (show 1 < capacity by omega), ha⟩, trivial, trivial⟩⟩

/-- The backend-independent FIFO trace becomes actual queue-operation executions. -/
example {w base capacity a b : ℕ} (h1 : Fits w 1)
    (hsize : 2 ≤ capacity)
    (ha : Fits w a) (hb : Fits w b) {x : Data Queue.WordRAM.registers}
    (hr : Queue.WordRAM.QueueRep w base capacity [] x) :
    ∃ y traces,
      DataStructure.Executes ((Queue.WordRAM.implementation w capacity).ExecOp w)
        (cycle a b) x (some a, some b) y traces ∧
      Queue.WordRAM.QueueRep w base capacity [a] y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces +
        Queue.WordRAM.potential y ≤
          5 * (4 * Backend.factor Queue.WordRAM.family + 6) + Queue.WordRAM.potential x := by
  have hv := cycle_valid hsize ha hb
  simpa only [cycle, DataStructure.StateTransitionSpec.clientResult,
    DataStructure.StateTransitionSpec.clientState,
    DataStructure.StateTransitionSpec.clientHistory,
    DataStructure.StateTransitionSpec.runClient_liftBind,
    DataStructure.StateTransitionSpec.runClient_pure,
    Queue.WordRAM.spec, queue,
    List.nil_append, List.cons_append, List.tail_cons, List.head?_cons,
    Option.getD_some, List.length_cons, List.length_nil] using
    Queue.WordRAM.run_client h1 (cycle a b) hr hv

-- Nonzero unused memory is legitimate: only live prefixes carry queue contents.
private def stale : Data Queue.WordRAM.registers := ⟨fun _ => 15, fun _ => 15⟩

private theorem stale_bounded : stale.Bounded 4 :=
  ⟨fun _ => (by decide : Fits 4 15), fun _ => (by decide : Fits 4 15)⟩

example : ∃ ready, Exec 4 (Queue.WordRAM.initializeCode 3 2) stale ready 6 ∧
    Queue.WordRAM.Rep 4 3 2 [] [] ready ∧ ready.mem = stale.mem :=
  ⟨Queue.WordRAM.initialized 3 2 stale,
    (Queue.WordRAM.initialize_exec stale_bounded (by decide)).1,
    Queue.WordRAM.initialized_rep stale_bounded (by decide), rfl⟩

-- All five adaptive calls work from an initialized representation, including a zero word.
example : ∃ ready y traces, Exec 4 (Queue.WordRAM.initializeCode 3 2) stale ready 6 ∧
    DataStructure.Executes ((Queue.WordRAM.implementation 4 2).ExecOp 4)
      (cycle 0 15) ready (some 0, some 15) y traces ∧
    Queue.WordRAM.QueueRep 4 3 2 [0] y ∧
    6 + DataStructure.total DynamicProgram.OperationTrace.instructions traces +
      Queue.WordRAM.potential y ≤
        6 + 5 * (4 * Backend.factor Queue.WordRAM.family + 6) := by
  exact Queue.WordRAM.run_initialized (w := 4) (base := 3) (capacity := 2)
    (by decide) (by decide) (cycle 0 15)
    stale_bounded (cycle_valid (by decide) (by decide) (by decide))

-- Capacity zero allows an empty dequeue, but no enqueue (even of zero), and capacity/width bounds
-- are enforced.
example :
    ¬(Queue.WordRAM.spec 4 0).valid [] (.enqueue 0) ∧
    (Queue.WordRAM.spec 4 0).valid [] .dequeue ∧
    ¬(Queue.WordRAM.spec 4 2).valid [0, 15] (.enqueue 1) ∧
    ¬(Queue.WordRAM.spec 4 2).valid [] (.enqueue 16) :=
  ⟨by decide, trivial, by decide, by decide⟩

-- The realized program has one uniform factor rather than the removed hand-code's exact28
-- refill clock. Its actual trace still pays control, commit and halt with terminal credit.
example {x y : Data Queue.WordRAM.registers} {a : Option ℕ}
    {trace : DynamicProgram.OperationTrace}
    (hr : Queue.WordRAM.Rep 4 3 2 [] [15, 0] x)
    (he : (Queue.WordRAM.implementation 4 2).ExecOp 4 x .dequeue a y trace) :
    trace.instructions + Queue.WordRAM.potential y ≤
      4 * Backend.factor Queue.WordRAM.family + 6 + Queue.WordRAM.potential x := by
  obtain ⟨z, n, hz, _, _, _, hp⟩ := Queue.WordRAM.execute (by decide) hr .dequeue trivial
  obtain ⟨rfl, hn⟩ := he.eq_of_exec hz
  rw [hn]
  exact hp

-- Empty and zero-valued observations are semantically distinct, and the footprint size is `2 * c`.
example :
    (Queue.WordRAM.pairStep ⟨[], []⟩ .dequeue).2 = none ∧
    (Queue.WordRAM.pairStep ⟨[], [0]⟩ .dequeue).2 = some 0 ∧
    (Queue.WordRAM.footprint 3 2).card = 4 :=
  ⟨rfl, rfl, Queue.WordRAM.footprint_card _ _⟩

end WordRAMQueueTest

end WordRAMQueueSection

/-! ## WordRAMRecordStack -/

section WordRAMRecordStackSection

/-!
# Flat memory records and register-top stacks

Checked instances and concrete symbolic-execution checks for `RecordSpec`, `storeRecord`,
`loadRecord`, `ram_keep` across `modifies_writeWords`, and `WordStack.push` / `WordStack.pop` on a
multi-field domain `structure` across the exported `module` boundary.
-/


namespace CslibFrontierTests.WordRAMRecordStack

open Cslib.WordRAM

/-- Three-word traversal frame used across the record and stack checks. -/
structure NodeFrame where
  /-- Current vertex index. -/
  vertex : ℕ
  /-- Current recursion depth. -/
  depth : ℕ
  /-- Accumulated edge weight. -/
  weight : ℕ
  deriving DecidableEq

/-- Nonvacuous `RecordSpec` instance for `NodeFrame`. -/
def nodeFrameSpec : RecordSpec NodeFrame 3 where
  toWords f := ![f.vertex, f.depth, f.weight]

theorem nodeFrameSpec_injective : Function.Injective nodeFrameSpec.toWords := by
  intro a b h
  cases a; cases b
  simp only [NodeFrame.mk.injEq]
  exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

example (mem : ℕ → ℕ) (u v : NodeFrame) :
    nodeFrameSpec.HoldsAt 40 u (nodeFrameSpec.write 40 v mem) ↔ u = v :=
  nodeFrameSpec.holdsAt_write_iff nodeFrameSpec_injective 40 u v mem

example (mem : ℕ → ℕ) (xs ys : List NodeFrame) (hlen : xs.length = ys.length)
    (hxs : WordStack.Holds nodeFrameSpec 100 xs mem)
    (hys : WordStack.Holds nodeFrameSpec 100 ys mem) : xs = ys :=
  hxs.unique nodeFrameSpec_injective hys hlen

example (mem : ℕ → ℕ) (f₀ f₁ : NodeFrame) :
    WordStack.Holds nodeFrameSpec 100 [f₁, f₀] mem ↔
      ∀ idx : Fin 2, nodeFrameSpec.HoldsAt (100 + idx.val * 3) ([f₁, f₀].reverse[idx.val]) mem :=
  WordStack.holds_iff_getElem_reverse nodeFrameSpec 100 [f₁, f₀] mem

example (mem mem' : ℕ → ℕ) (items : List NodeFrame)
    (h : WordStack.Holds nodeFrameSpec 100 items mem)
    (hmod : Modifies (Block.mk 0 50).footprint mem mem') :
    WordStack.Holds nodeFrameSpec 100 items mem' :=
  h.keep (Modifies.eqOn hmod (by
    rw [Set.disjoint_left]
    intro a ha hw
    rw [Finset.mem_coe, Block.mem_footprint] at hw
    simp only [Set.mem_Ico, Block.Owns] at ha hw
    omega)) Set.Subset.rfl

/-! ## `storeRecord`, `loadRecord`, and `ram_keep` -/

section RecordExec

private abbrev addrReg : Fin 8 := 0
private abbrev curReg : Fin 8 := 1
private abbrev oneReg : Fin 8 := 2
private abbrev vReg : Fin 8 := 3
private abbrev dReg : Fin 8 := 4
private abbrev wReg : Fin 8 := 5
private abbrev keepReg : Fin 8 := 6

private abbrev frameRegs : Fin 3 → Fin 8 := ![vReg, dReg, wReg]

/-- Store a `NodeFrame` at address `20` while keeping an earlier `NodeFrame` at address `10`
via `ram_keep`, then load the newly stored frame into registers in `6 + 6 = 12` exact steps. -/
example (x : Data 8) (haddr : x.regs addrReg = 20) (hone : x.regs oneReg = 1)
    (hv : x.regs vReg = 7) (hd : x.regs dReg = 2) (hw : x.regs wReg = 42)
    (hkeep : x.regs keepReg = 99)
    (hold : nodeFrameSpec.HoldsAt 10 ⟨3, 1, 15⟩ x.mem) :
    ∃ z, Exec 8
      (.seq (storeRecord addrReg curReg oneReg frameRegs)
            (loadRecord addrReg curReg oneReg frameRegs)) x z 12 ∧
      nodeFrameSpec.HoldsAt 10 ⟨3, 1, 15⟩ z.mem ∧
      nodeFrameSpec.HoldsAt 20 ⟨7, 2, 42⟩ z.mem ∧
      z.regs vReg = 7 ∧ z.regs dReg = 2 ∧ z.regs wReg = 42 ∧
      z.regs keepReg = 99 := by
  obtain ⟨y, hy, hynew, _, hymod, hyregs⟩ :=
    nodeFrameSpec.store_exec (w := 8) addrReg curReg oneReg frameRegs ⟨7, 2, 42⟩ x
      (by decide) (by decide) hone
      (fun i => by match i with | 0 => exact hv | 1 => exact hd | 2 => exact hw)
      (by rw [haddr]; decide)
  rw [haddr] at hynew hymod
  have hold_y : nodeFrameSpec.HoldsAt 10 ⟨3, 1, 15⟩ y.mem := by
    ram_keep hold using hymod
  have hy_addr : y.regs addrReg = 20 := (hyregs addrReg (by decide)).trans haddr
  have hy_one : y.regs oneReg = 1 := (hyregs oneReg (by decide)).trans hone
  obtain ⟨z, hz, hzmem, hzfields, hzregs⟩ :=
    nodeFrameSpec.load_exec (w := 8) addrReg curReg oneReg frameRegs ⟨7, 2, 42⟩ y
      (by decide) (by decide) (by decide) (by decide) hy_one
      (by rwa [hy_addr]) (by rw [hy_addr]; decide)
  refine ⟨z, hy.seq hz, hzmem ▸ hold_y, hzmem ▸ hynew,
    hzfields 0, hzfields 1, hzfields 2, ?_⟩
  exact (hzregs keepReg (by decide)).trans ((hyregs keepReg (by decide)).trans hkeep)

end RecordExec

/-! ## `WordStack.push` and `WordStack.pop` -/

section StackExec

private abbrev sBase : Fin 9 := 0
private abbrev sTop : Fin 9 := 1
private abbrev sCur : Fin 9 := 2
private abbrev sWidth : Fin 9 := 3
private abbrev sOne : Fin 9 := 4
private abbrev fV : Fin 9 := 5
private abbrev fD : Fin 9 := 6
private abbrev fW : Fin 9 := 7
private abbrev callerSaved : Fin 9 := 8

private abbrev sFields : Fin 3 → Fin 9 := ![fV, fD, fW]

/-- Push two `NodeFrame` records onto an initially empty dirty-memory `WordStack` of capacity `4`
at base `100`, then pop the top record back into `sFields` in `8 + 3 + 8 + 8 = 27` exact steps. -/
example (x : Data 9) (hb : x.regs sBase = 100) (ht : x.regs sTop = 0)
    (hw : x.regs sWidth = 3) (h1 : x.regs sOne = 1)
    (hv : x.regs fV = 11) (hd : x.regs fD = 4) (hwt : x.regs fW = 50)
    (hsaved : x.regs callerSaved = 77) :
    let pushProg := WordStack.push sBase sTop sCur sWidth sOne sFields
    let popProg := WordStack.pop sBase sTop sCur sWidth sOne sFields
    let setSecond : Code .standard 9 := ram[ fV ← #22; fD ← #5; fW ← #60 ]
    ∃ z, Exec 8 (.seq pushProg (.seq setSecond (.seq pushProg popProg))) x z 27 ∧
      z.regs sTop = 1 ∧
      WordStack.Holds nodeFrameSpec 100 [⟨11, 4, 50⟩] z.mem ∧
      z.regs fV = 22 ∧ z.regs fD = 5 ∧ z.regs fW = 60 ∧
      z.regs callerSaved = 77 ∧
      Modifies (Block.mk 100 12).footprint x.mem z.mem := by
  dsimp only
  obtain ⟨y₁, hy₁, hy₁_top, hy₁_stack, _, hy₁_mod, hy₁_regs⟩ :=
    WordStack.push_exec (w := 8) (cap := 4) nodeFrameSpec sBase sTop sCur sWidth sOne sFields
      [] ⟨11, 4, 50⟩ x
      (by decide) (by decide) (by decide) (by decide) hb ht hw h1
      (fun i => by match i with | 0 => exact hv | 1 => exact hd | 2 => exact hwt)
      trivial (by decide) (by decide)
  let y₂ := ((y₁.set fV 22).set fD 5).set fW 60
  have hset : Exec 8 (ram[ fV ← #22; fD ← #5; fW ← #60 ] : Code .standard 9) y₁ y₂ 3 := by
    ram_eval [y₂]
  obtain ⟨y₃, hy₃, hy₃_top, hy₃_stack, _, hy₃_mod, hy₃_regs⟩ :=
    WordStack.push_exec (w := 8) (cap := 4) nodeFrameSpec sBase sTop sCur sWidth sOne sFields
      [⟨11, 4, 50⟩] ⟨22, 5, 60⟩ y₂
      (by decide) (by decide) (by decide) (by decide)
      (by simp +decide [y₂, hy₁_regs sBase (by decide), hb])
      (by simp +decide [y₂, hy₁_top])
      (by simp +decide [y₂, hy₁_regs sWidth (by decide), hw])
      (by simp +decide [y₂, hy₁_regs sOne (by decide), h1])
      (fun i => by match i with | 0 => rfl | 1 => rfl | 2 => rfl)
      hy₁_stack (by decide) (by decide)
  obtain ⟨z, hz, hz_top, hz_stack, hz_fields, hz_mem, hz_regs⟩ :=
    WordStack.pop_exec (w := 8) nodeFrameSpec sBase sTop sCur sWidth sOne sFields
      [⟨11, 4, 50⟩] ⟨22, 5, 60⟩ y₃
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by simp +decide [y₂, hy₃_regs sBase (by decide), hy₁_regs sBase (by decide), hb])
      hy₃_top
      (by simp +decide [y₂, hy₃_regs sWidth (by decide), hy₁_regs sWidth (by decide), hw])
      (by simp +decide [y₂, hy₃_regs sOne (by decide), hy₁_regs sOne (by decide), h1])
      hy₃_stack (by decide)
  refine ⟨z, hy₁.seq (hset.seq (hy₃.seq hz)), hz_top, hz_stack,
    hz_fields 0, hz_fields 1, hz_fields 2, ?_, ?_⟩
  · have h3 := hz_regs callerSaved (by decide)
    have h2 := hy₃_regs callerSaved (by decide)
    have h1' := hy₁_regs callerSaved (by decide)
    simpa +decide [y₂, h3, h2, h1'] using hsaved
  · intro a ha
    rw [hz_mem]
    exact (hy₃_mod a ha).trans (hy₁_mod a ha)

end StackExec

end CslibFrontierTests.WordRAMRecordStack

end WordRAMRecordStackSection
