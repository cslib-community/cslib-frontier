/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PointerMachine.Assemble
import CslibFrontier.Computability.PointerMachine.Program
import CslibFrontier.Computability.PointerMachine.Simulation
import CslibFrontier.Computability.PointerMachine.SymbolicExec
import CslibFrontier.Computability.PointerMachine.Symbols
import CslibFrontier.Computability.PointerMachine.WordRAM.Correctness
import CslibFrontier.Computability.PointerMachine.WordRAM.Encoding
import CslibFrontier.Computability.PointerMachine.WordRAM.Natural
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option linter.privateModule false

namespace CslibFrontierTests.PointerMachine

/-!
# Pointer-machine clients

A checked run exercises creation, links, symbol and integer fields, arithmetic and equality.
Further examples cover null access, new records, invalid pointers and a pure pointer machine.
-/

-- This leaf contains examples and private fixtures, not a public library API.

open Cslib.PointerMachine

private inductive Name where
  | oak | ash
  deriving DecidableEq

/-- Three pointer registers, two data registers, one pointer field and two data fields. -/
private abbrev layout : Layout := ⟨3, 2, 1, 2⟩
private abbrev S := State (Symbols.model Name) layout

private def initial : S :=
  State.empty.setData 0 (Symbols.Value.symbol Name.oak)

private def prog : List (Instr (Symbols.model Name) layout) :=
  [.op (.const 3) 1 1 1, .create 0, .create 1, .storePtr 0 0 1,   -- record 0 links to record 1
   .storeData 0 1 0,                        -- record 1 holds the symbol
   .op .add 1 1 1, .storeData 1 1 1,        -- and the integer 3 + 3
   .null 1, .loadPtr 2 0 0,                 -- reach record 1 through the link only
   .moveData 0 1, .loadData 0 0 2,          -- overwrite the symbol, then read it back
   .ifTest .eq 0 0 13, .goto 99, .halt]

/-- The state after `n` steps. -/
private def state : ℕ → S
  | 0 => initial
  | n + 1 => (step prog (state n)).getD (state n)

private theorem transition (n : Fin 12) : step prog (state n) = some (state (n + 1)) := by
  fin_cases n <;> rfl

private theorem execution : Executes prog initial (state 12) 13 := by
  refine ⟨12, ?_, by rfl, rfl⟩
  have run (n : ℕ) (hn : n ≤ 12) : Runs prog initial (state n) n := by
    induction n with
    | zero => exact .refl _
    | succ n ih => exact .tail _ _ _ _ (ih (by omega)) (transition ⟨n, by omega⟩)
  exact run 12 le_rfl

-- The output: the symbol read back, the sum, the link, and two records of space.
example : (state 12).data 0 = Symbols.Value.symbol Name.oak := by rfl
example : (state 12).data 1 = Symbols.Value.int 6 := by rfl
example : (state 12).ptr 0 = some 0 ∧ (state 12).ptr 1 = none ∧ (state 12).ptr 2 = some 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl
example : (state 12).heap.length = 2 := by rfl

-- The same program and cost work after swapping the two names; integers are fixed.
example : Executes prog
    (initial.rename (Symbols.symbolRenaming (Equiv.swap Name.oak Name.ash)))
    ((state 12).rename (Symbols.symbolRenaming (Equiv.swap Name.oak Name.ash))) 13 :=
  (Executes.rename_iff _).2 execution

-- No symbol appears that was not in the input.
example : ¬Symbols.HasSymbol (state 12) Name.ash := fun h => by
  rcases Symbols.hasSymbol_of_executes execution h with ⟨s, hs⟩ | ⟨n, hn, -⟩
  · fin_cases s <;> simp [initial, State.setData, State.empty] at hs
  · simp [initial, State.setData, State.empty] at hn

-- Arithmetic on a symbol is undefined; it cannot produce or inspect a symbol.
example : Symbols.evalOp .add (.symbol Name.oak) (.int 1) = .undefined := rfl

-- Access through a null pointer does nothing.
example : (Instr.loadData 0 0 0).effect initial = initial := rfl
example : (Instr.storeData 0 0 0).effect initial = initial := rfl

-- A new record has null pointer fields and undefined data fields.
example : ((Instr.create 0).effect initial).deref 0 = some .blank := rfl

-- Validity is a hypothesis on input states, preserved by execution.
example : ¬({ initial with ptr := fun _ => some 0 } : S).Valid := by
  simp [State.Valid, initial, State.setData, State.empty, layout]

example : (state 12).Valid := execution.valid State.empty_valid

-- Access through a pointer that specifies no record also does nothing.
example : (Instr.loadPtr 1 0 0).effect ({ initial with ptr := fun _ => some 0 } : S) =
    { initial with ptr := fun _ => some 0 } := rfl

-- A pure pointer machine has no data.
private def pureModel : Model := ⟨Unit, (), Empty, Empty, nofun, nofun⟩

example : ((Instr.create 0).effect (.empty : State pureModel ⟨1, 0, 2, 0⟩)).heap.length = 1 := rfl

-- A reset data bank can construct a nonzero integer without a preseeded constant.
example : ((Instr.op (Symbols.Op.const 1) 0 0 0).effect
    (State.empty : S)).data 0 = Symbols.Value.int 1 := rfl

-- Initialize the size field of a newly allocated record to one.
example : (((Instr.storeData 0 0 0).effect
    ((Instr.op (Symbols.Op.const 1) 0 0 0).effect
      ((Instr.create 0).effect (State.empty : S)))).deref 0).map (fun n => n.data 0) =
    some (Symbols.Value.int 1) := rfl

-- Chase two parent links, retaining the last nonnull pointer in register 1.
private abbrev chaseLayout : Layout := ⟨3, 0, 1, 0⟩
private abbrev ChaseState := State pureModel chaseLayout
private def chaseInput : ChaseState :=
  ⟨0, (fun r => if r = 0 then some 0 else none), nofun,
    [⟨fun _ => some 1, nofun⟩, ⟨fun _ => none, nofun⟩]⟩
private def chaseCode : List (Instr pureModel chaseLayout) :=
  [.ifPtrEq 0 2 4, .movePtr 1 0, .loadPtr 0 0 0, .goto 0, .halt]
private def chaseState : ℕ → ChaseState
  | 0 => chaseInput
  | n + 1 => (step chaseCode (chaseState n)).getD (chaseState n)
private theorem chaseTransition (n : Fin 9) :
    step chaseCode (chaseState n) = some (chaseState (n + 1)) := by
  fin_cases n <;> rfl
private theorem chaseExecution : Executes chaseCode chaseInput (chaseState 9) 10 := by
  refine ⟨9, ?_, rfl, rfl⟩
  have run (n : ℕ) (hn : n ≤ 9) : Runs chaseCode chaseInput (chaseState n) n := by
    induction n with
    | zero => exact .refl _
    | succ n ih => exact .tail _ _ _ _ (ih (by omega)) (chaseTransition ⟨n, by omega⟩)
  exact run 9 le_rfl
example : (chaseState 9).ptr 0 = none ∧ (chaseState 9).ptr 1 = some 1 := ⟨rfl, rfl⟩
example {y : ChaseState} {t : ℕ} (h : Executes chaseCode chaseInput y t) :
    y = chaseState 9 ∧ t = 10 := h.unique chaseExecution

end CslibFrontierTests.PointerMachine

namespace CslibFrontierTests.PointerMachineBlocks

/-! Compose two independently proved blocks at nonzero offsets. The second block branches
over allocation, so incorrect branch relocation would change termination or the heap. -/

-- This regression module intentionally exports no declarations.

open Cslib.PointerMachine

private abbrev model : Model where
  Value := ℕ
  undefined := 0
  Op := Empty
  Test := Empty
  evalOp o := nomatch o
  evalTest t := nomatch t

private abbrev layout : Layout := ⟨2, 1, 1, 1⟩
private abbrev first : List (Instr model layout) := [.null 0, .halt]
private abbrev second : List (Instr model layout) :=
  [.ifPtrEq 0 0 2, .create 0, .halt]

private def program : List (Instr model layout) :=
  [.goto 1] ++ first.map (Instr.relocate 1 3) ++
    second.map (Instr.relocate 3 6) ++ [.halt]

example (s : State model layout) (pc : s.pc = 0) :
    Runs program { s with pc := 1 } { s.setPtr 0 none with pc := 6 } 4 := by
  let middle : State model layout := { s.setPtr 0 none with pc := 1 }
  have hfirst : Executes first s middle 2 :=
    ⟨1, .single (by simp [step, first, pc, middle, Instr.effect, Instr.next]), rfl, rfl⟩
  let start : State model layout := { middle with pc := 0 }
  let finish : State model layout := { start with pc := 2 }
  have hsecond : Executes second start finish 2 :=
    ⟨1, .single (by simp [step, second, start, finish, Instr.effect, Instr.next]), rfl, rfl⟩
  have a := hfirst.inBlock [.goto 1] (second.map (Instr.relocate 3 6) ++ [.halt]) 3
  have b := hsecond.inBlock ([.goto 1] ++ first.map (Instr.relocate 1 3)) [.halt] 6
  have a' : Runs program { s with pc := 1 } { middle with pc := 3 } 2 := by
    simpa [program, pc, List.append_assoc] using a
  have b' : Runs program { middle with pc := 3 } { s.setPtr 0 none with pc := 6 } 2 := by
    simpa [program, first, second, start, finish, middle, List.append_assoc] using b
  exact a'.trans b'

private def initial : State model layout :=
  { State.empty with ptr := fun _ => some 0, heap := [Record.blank] }

private def result : State model layout :=
  (fun x => (step program x).getD x)^[6] initial

example : result.pc = 6 := by decide
example : result.ptr 0 = none ∧ result.ptr 1 = some 0 := by decide
example : result.heap.length = 1 := by decide

private abbrev branchModel : Model :=
  { model with Test := Unit, evalTest := fun _ a _ => decide (a = 0) }

private abbrev yesCode : List (Instr branchModel layout) := [.halt]
private abbrev noCode : List (Instr branchModel layout) := [.create 0, .halt]

example (s : State branchModel layout) (pc : s.pc = 0) (zero : s.data 0 = 0) :
    Executes (branch () 0 0 yesCode noCode) s { s with pc := 4 } 3 := by
  have yes : Executes yesCode s s 1 := ⟨0, .refl _, by simp [yesCode, pc], rfl⟩
  have chosen : Executes
      (if branchModel.evalTest () (s.data 0) (s.data 0) then yesCode else noCode) s s 1 := by
    simpa [branchModel, zero] using yes
  exact Executes.branch () 0 0 yesCode noCode pc chosen

example (s : State branchModel layout) (pc : s.pc = 0) (nonzero : s.data 0 ≠ 0) :
    Executes (branch () 0 0 yesCode noCode) s
      { (Instr.create 0).effect s with pc := 4 } 4 := by
  let out : State branchModel layout := { (Instr.create 0).effect s with pc := 1 }
  have no : Executes noCode s out 2 :=
    ⟨1, .single (by simp [step, noCode, pc, Instr.next, out]), rfl, rfl⟩
  have chosen : Executes
      (if branchModel.evalTest () (s.data 0) (s.data 0) then yesCode else noCode) s out 2 := by
    simpa [branchModel, nonzero] using no
  exact Executes.branch () 0 0 yesCode noCode pc chosen

private def sequenced : State model layout :=
  (fun x => (step (sequence first second) x).getD x)^[5] initial

example : sequenced.pc = 5 := by decide
example : sequenced.ptr 0 = none ∧ sequenced.ptr 1 = initial.ptr 1 := by decide
example : sequenced.heap.length = 1 ∧ sequenced.data 0 = initial.data 0 := by decide

-- Fixed-size assembly embeds a certified routine after another block and skips padding.
private def padded (_ : ℕ) (_ : Bool) : List (Instr model layout) :=
  [.null 0, .goto 9, .goto 99]

example (s : State model layout) (pc : s.pc = 0) :
    Runs (Cslib.Program.compileBlocks padded 4 [false, true])
      { s with pc := 3 } { s.setPtr 0 none with pc := 9 } 2 := by
  let finish : State model layout := { s.setPtr 0 none with pc := 1 }
  have run : Executes first s finish 2 :=
    ⟨1, .single (by simp [step, first, pc, finish, Instr.effect, Instr.next]), rfl, rfl⟩
  have embedded := run.inCompiledBlock (block := padded) (k := 3)
    (start := 4) (j := 1) (next := 9) (source := [false, true])
    (suffix := [.goto 99]) (fun _ _ _ => rfl) (by rfl) (by rfl)
  simpa [pc, finish] using embedded

example : (Cslib.Program.compileBlocks padded 4 [false, true])[4]? = some (.goto 9) := by
  exact Cslib.Program.getElem?_compileBlocks (block := padded) (k := 3)
    (start := 4) (j := 1) (n := 1) (fun _ _ _ => rfl) (by rfl) (by rfl)

end CslibFrontierTests.PointerMachineBlocks

namespace CslibFrontierTests.PointerMachineEmbedding

/-!
# Heap-embedding clients

A two-node chain embeds in a larger, reordered heap with extra incoming links. A program
allocates a new head and follows the chain to null; simulation preserves its exact cost.
-/


open Cslib.PointerMachine

private def model : Model := ⟨Unit, (), Empty, Empty, nofun, nofun⟩
private abbrev layout : Layout := ⟨2, 0, 1, 0⟩
private abbrev S := State model layout
private def node (p : Pointer) : Record model layout := ⟨fun _ => p, nofun⟩

private def source : S :=
  ⟨0, (fun r => if r = 0 then some 0 else none), nofun, [node (some 1), node none]⟩

private def target : S :=
  ⟨0, (fun r => if r = 0 then some 2 else none), nofun,
    [node none, node (some 2), node (some 0), node (some 2)]⟩

-- Only the allocated source addresses must have distinct images.
private def address (a : ℕ) : ℕ := if a = 0 then 2 else 0

private theorem embedding : State.Embeds address source target := by
  constructor
  · constructor
    · intro r a h
      fin_cases r <;> simp_all [source]; omega
    · intro n hn f a ha
      simp only [source, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> simp_all [node, source]; omega
  · constructor
    · intro r a h
      fin_cases r <;> simp_all [target]; omega
    · intro n hn f a ha
      simp only [target, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> simp_all [node, target] <;> omega
  · rfl
  · rfl
  · intro r
    fin_cases r <;> rfl
  · intro a b ha hb hab
    have ha' : a < 2 := ha
    have hb' : b < 2 := hb
    interval_cases a <;> interval_cases b <;> simp_all [address]
  · intro a ha
    have ha' : a < 2 := ha
    interval_cases a <;> decide
  · intro a ha
    have ha' : a < 2 := ha
    interval_cases a <;> rfl

-- Allocation changes the previously irrelevant image of address 2, preserving both old images.
example : ∃ g, State.Embeds g ((Instr.create 1).effect source)
      ((Instr.create 1).effect target) ∧ g 0 = 2 ∧ g 1 = 0 ∧ g 2 = 4 := by
  obtain ⟨g, he, hg⟩ := embedding.effect (.create 1)
  refine ⟨g, hg, he 0 (by decide), he 1 (by decide), ?_⟩
  have hp := hg.ptr 1
  change some 4 = some (g 2) at hp
  exact (Option.some.inj hp).symm

private def prog : List (Instr model layout) :=
  [.create 1, .storePtr 0 1 0, .movePtr 0 1, .null 1,
   .ifPtrEq 0 1 7, .loadPtr 0 0 0, .goto 4, .halt]

private def state : ℕ → S
  | 0 => source
  | n + 1 => (step prog (state n)).getD (state n)

private theorem transition (n : Fin 14) : step prog (state n) = some (state (n + 1)) := by
  fin_cases n <;> rfl

private theorem execution : Executes prog source (state 14) 15 := by
  refine ⟨14, ?_, rfl, rfl⟩
  have run (n : ℕ) (hn : n ≤ 14) : Runs prog source (state n) n := by
    induction n with
    | zero => exact .refl _
    | succ n ih => exact .tail _ _ _ _ (ih (by omega)) (transition ⟨n, by omega⟩)
  exact run 14 le_rfl

example : (state 14).ptr 0 = none ∧ (state 14).heap.length = 3 := ⟨rfl, rfl⟩

-- The larger heap runs the same program in 15 instructions, including halt.
example : ∃ y g, Executes prog target y 15 ∧ State.Embeds g (state 14) y ∧
    ∀ a, a < source.heap.length → g a = address a := execution.embed embedding

-- Reflection and determinism rule out a different successful running time in the larger heap.
example {y : S} {time : ℕ} (h : Executes prog target y time) : time = 15 := by
  obtain ⟨x, _, hx, _, _⟩ := h.of_embed embedding
  exact (hx.unique execution).2

end CslibFrontierTests.PointerMachineEmbedding

namespace CslibFrontierTests.PointerMachineStructured

/-! Structured pointer-machine programs: the notation, the assembled instructions, evaluation,
the loop rule, symbolic execution and frames read off the program text. -/

-- This regression module intentionally exports no declarations.

open Cslib.PointerMachine

private abbrev model : Model where
  Value := ℕ
  undefined := 0
  Op := Unit
  Test := Unit
  evalOp _ a b := a + b
  evalTest _ a b := decide (a < b)

private abbrev L : Layout := ⟨2, 2, 1, 1⟩
private abbrev p : Fin 2 := 0
private abbrev q : Fin 2 := 1
private abbrev s : Fin 2 := 0
private abbrev t : Fin 2 := 1
private abbrev next : Fin 1 := 0
private abbrev val : Fin 1 := 0

/-! Every statement form unfolds to the constructors of `Code`. -/

example : (pm[ p ← null; q ← new; q[next] ← p; p ← q[next]; p ← q ] : Code model L) =
    .seq (.op (.null p)) (.seq (.op (.create q)) (.seq (.op (.storePtr next q p))
      (.seq (.op (.loadPtr p next q)) (.op (.movePtr p q))))) := rfl

example : (pm[ s := t; s := q[val]; q[val] := s; s := () s t ] : Code model L) =
    .seq (.op (.moveData s t)) (.seq (.op (.loadData s val q)) (.seq (.op (.storeData val q s))
      (.op (.op () s s t)))) := rfl

-- A negated test exchanges the alternatives of a conditional and selects the other loop.
example : (pm[ if p ≠ q then [ p ← q ] else [ q ← p ] ] : Code model L) =
    pm[ if p = q then [ q ← p ] else [ p ← q ] ] := rfl

example : (pm[ if ¬(()) s t then [ s := t ] ] : Code model L) =
    .branch (.data () s t) .skip (.op (.moveData s t)) := rfl

example : (pm[ while p ≠ q do [ p ← p[next] ] ] : Code model L) =
    .loopUntil (.ptrEq p q) (.op (.loadPtr p next p)) := rfl

example : (pm[ while ¬(()) s t do [ s := () s s ] ] : Code model L) =
    .loopUntil (.data () s t) (.op (.op () s s s)) := rfl

example : (pm[ while (()) s t do [ ⟪.skip⟫ ] ] : Code model L) =
    .loop (.data () s t) .skip := rfl

/-! Assembly: tests and jumps to absolute labels. -/

example : Code.program (pm[ while p ≠ q do [ p ← p[next] ] ] : Code model L) =
    [.ifPtrEq 0 1 3, .loadPtr 0 0 0, .goto 0, .halt] := rfl

example : Code.program (pm[ if p = q then [ s := t ] else [ t := s ]; p ← null ] : Code model L) =
    [.ifPtrEq 0 1 3, .moveData 1 0, .goto 4, .moveData 0 1, .null 0, .halt] := rfl

example (c : Code model L) : c.program.length = c.size + 1 := by simp [Code.program]

/-! Loops are evaluated with a budget of iterations; without it the interpreter gives up. -/

private def chain : State model L := ⟨0, fun i => if i = p then some 0 else none, fun _ => 0,
  [⟨fun _ => some 1, fun _ => 7⟩, ⟨fun _ => none, fun _ => 8⟩]⟩

example : (Code.eval (pm[ while p ≠ q do [ p ← p[next] ] ] : Code model L) 2 chain).map (·.2) =
    some 7 := by decide
example : (Code.eval (pm[ while p ≠ q do [ p ← p[next] ] ] : Code model L) 1 chain).map (·.2) =
    none := by decide

/-! Loop-free code is evaluated by `simp`, with the instruction count of each path. -/

example (x : State model L) (h : x.data s < x.data t) :
    ExecWithin pm[ if (()) s t then [ s := t ] else [ t := s ] ] x (x.setData s (x.data t)) 2 :=
  .of_eval (fuel := 0)
    (by simp [Cslib.Program.Code.eval, Test.Holds, Op.effect, Op.instr, Instr.effect, h])
    le_rfl

-- A list walk: the loop rule with an invariant and a measure, here the distance to null.
example (x : State model L) (k : ℕ) (hq : x.ptr q = none)
    (dist : State model L → ℕ)
    (step : ∀ y, y.ptr q = none → y.ptr p ≠ none →
      ((Op.loadPtr p next p).effect y).ptr q = none ∧
        dist ((Op.loadPtr p next p).effect y) < dist y)
    (hk : dist x = k) :
    ∃ y, ExecWithin pm[ while p ≠ q do [ p ← p[next] ] ] x y (k * 3 + 1) ∧ y.ptr p = none := by
  obtain ⟨y, run, inv, done⟩ := Cslib.Program.ExecWithin.loopUntil_invariant
    (I := instructionSet model L) (t := .ptrEq p q)
    (body := .op (.loadPtr p next p)) (fun y => y.ptr q = none) dist (T := 1)
    (fun y hy ht => ⟨_, ExecWithin.op, step y hy (by simpa [Test.Holds, hy] using ht)⟩) hq
  exact ⟨y, hk ▸ run, by simpa [Test.Holds, inv] using done⟩

/-! Symbolic execution: `pm_exec` runs the data instructions and takes the alternative that the
hypothesis decides, leaving the postcondition about a state in assignment form. -/

private abbrev swapMax : Code model L :=
  pm[ if (()) s t then [ s := t ]; p ← null ]

example (x : State model L) (h : x.data s < x.data t) :
    ∃ y, ExecWithin swapMax x y 3 ∧ y.data s = x.data t ∧ y.ptr p = none := by
  apply WP.exists_execWithin
  pm_exec [swapMax, h]
  simp

/-! Frames are read off the program text: what the program does not assign is unchanged. -/

example (x y : State model L) (run : ExecWithin swapMax x y 3) :
    y.heap = x.heap ∧ y.ptr q = x.ptr q ∧ y.data t = x.data t :=
  ⟨run.heap_eq (by pm_frame), run.ptr_keep [p] (by pm_frame) (by simp),
    run.data_keep [s] (by pm_frame) (by simp)⟩

end CslibFrontierTests.PointerMachineStructured

namespace CslibFrontierTests.PointerMachineWordRAM

/-!
# Pointer-machine compiler clients

A concrete natural-number scalar basis supplies actual standard word-RAM implementations.
The main client allocates and links nodes, stores and loads data, adds two values, tests scalar
equality and order, and follows pointers to null. Separate examples check empty records and
word overflow.
-/


open Cslib.PointerMachine Cslib.PointerMachine.WordRAM
open Cslib.WordRAM (Code ExecWithin)

private inductive Operation where
  | constant (n : ℕ) | add | sub

private inductive Test where
  | eq | lt

private abbrev model : Model where
  Value := ℕ
  undefined := 0
  Op := Operation
  Test := Test
  evalOp
    | .constant n, _, _ => n
    | .add, a, b => a + b
    | .sub, a, b => a - b
  evalTest
    | .eq, a, b => decide (a = b)
    | .lt, a, b => decide (a < b)

private def operation {L : Layout} (o : Operation) (d a b : Fin (regCount L)) :
    Code .standard (regCount L) :=
  match o with
  | .constant n => .op (.const d n)
  | .add => .op (.bin .add d a b)
  | .sub => .op (.bin .sub d a b)

private def condition {L : Layout} (p : Test) (a b : Fin (regCount L)) :
    Cslib.WordRAM.Cond (regCount L) :=
  match p with
  | .eq => .eq a b
  | .lt => .lt a b

private def scalars (L : Layout) : Scalars model L where
  encode := Function.Embedding.refl _
  op := operation
  test p d a b := .branch (condition p a b) (.op (.const d 1)) (.op (.const d 0))
  opTime _ := 1
  testTime _ := 3
  OpSafe _ _ _ _ := True
  TestSafe _ _ _ _ := True
  op_spec w o d a b x u v hu hv _ hfit := by
    change x.regs a = u at hu
    change x.regs b = v at hv
    change Cslib.WordRAM.Fits w (model.evalOp o u v) at hfit
    refine ⟨x.set d (model.evalOp o u v), ?_, ScalarResult.set ..⟩
    cases o with
    | constant n => exact ExecWithin.const hfit
    | add =>
      simpa [operation, model, hu, hv] using
        (ExecWithin.bin (w := w) (x := x) (f := .add) (d := d) (i := a) (j := b)
          (by simpa [model, hu, hv] using hfit))
    | sub =>
      simpa [operation, model, hu, hv] using
        (ExecWithin.bin (w := w) (x := x) (f := .sub) (d := d) (i := a) (j := b)
          (by simpa [model, hu, hv] using hfit))
  test_spec w p d a b x u v hu hv _ hwidth := by
    change x.regs a = u at hu
    change x.regs b = v at hv
    refine ⟨x.set d (if model.evalTest p u v then 1 else 0), ?_, ScalarResult.set ..⟩
    have heq : (condition p a b).Holds x ↔ model.evalTest p u v = true := by
      cases p <;> simp [condition, Cslib.WordRAM.Cond.holds_eq,
        Cslib.WordRAM.Cond.holds_lt, hu, hv]
    cases hb : model.evalTest p u v with
    | true =>
      have hc := heq.mpr hb
      have he : ExecWithin (B := .standard) w
          (.branch (condition p a b) (.op (.const d 1)) (.op (.const d 0)))
          x (x.set d 1) 3 :=
        ((ExecWithin.const (d := d) (x := x) hwidth).branch_pos hc).mono (by decide)
      simpa only [hb, ite_true] using he
    | false =>
      have hc : ¬(condition p a b).Holds x := by
        intro hc
        have ht := heq.mp hc
        rw [hb] at ht
        contradiction
      have he : ExecWithin (B := .standard) w
          (.branch (condition p a b) (.op (.const d 1)) (.op (.const d 0)))
          x (x.set d 0) 3 :=
        (ExecWithin.const (d := d) (x := x) (Cslib.WordRAM.fits_zero w)).branch_neg hc
      simpa only [hb, Bool.false_eq_true, ite_false] using he


private abbrev layout : Layout := ⟨2, 2, 1, 1⟩
private abbrev S := State model layout
private def initial : S := State.empty

private def sampleCode : List (Instr model layout) :=
  [.create 0, .create 1, .storePtr 0 0 1, .op (.constant 3) 0 0 0,
   .storeData 0 1 0, .loadData 1 0 1, .op .add 0 0 1,
   .ifTest .eq 1 1 9, .goto 99, .ifTest .lt 1 0 11, .goto 99, .null 1,
   .ifPtrEq 0 1 15, .loadPtr 0 0 0, .goto 12, .halt]

private def state : ℕ → S
  | 0 => initial
  | n + 1 => (step sampleCode (state n)).getD (state n)

private theorem transition (n : Fin 17) : step sampleCode (state n) = some (state (n + 1)) := by
  fin_cases n <;> rfl

private theorem run (n : ℕ) (hn : n ≤ 17) : Runs sampleCode initial (state n) n := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .tail _ _ _ _ (ih (by omega)) (transition ⟨n, by omega⟩)

private theorem execution : Executes sampleCode initial (state 17) 18 :=
  ⟨17, run 17 le_rfl, rfl, rfl⟩

private theorem traceFits (n : Fin 18) : Fits (scalars layout).encode 4 (state n) := by
  fin_cases n <;> constructor <;> decide

example : (state 17).data 0 = 6 ∧ (state 17).data 1 = 3 ∧ (state 17).ptr 0 = none :=
  ⟨rfl, rfl, rfl⟩

-- The actual compiler transfers the complete state, with a concrete target instruction bound.
example : ∃ z k, k + 1 ≤ 252 ∧
    Cslib.WordRAM.Runs 4 ((scalars layout).compile sampleCode)
      ⟨0, encodeState (scalars layout).encode initial⟩
      ⟨(scalars layout).blockSize sampleCode * 15, z⟩ k ∧
    z.regs (dataReg layout 0) = 6 ∧
    Cslib.WordRAM.step 4 ((scalars layout).compile sampleCode)
      ⟨(scalars layout).blockSize sampleCode * 15, z⟩ = .halt 0 := by
  obtain ⟨z, k, hk, hr, hz, hh⟩ := (scalars layout).executes_compile
    State.empty_valid execution
    (fun z m hm htime => by
      cases hm.deterministic (run m (by omega))
      exact traceFits ⟨m, htime⟩)
    (fun _ _ _ _ i _ => by cases i <;> trivial)
  exact ⟨z, k, hk, hr, hz.data 0, hh⟩

-- Even a fieldless record has an address and advances the allocation pointer.
private abbrev emptyLayout : Layout := ⟨1, 0, 0, 0⟩
private def emptyInput : State model emptyLayout := State.empty

example : ∃ z, ExecWithin 2 ((scalars emptyLayout).effect (.create 0))
      (encodeState (scalars emptyLayout).encode emptyInput) z 4 ∧
    Repr (scalars emptyLayout).encode ((Instr.create 0).effect emptyInput) z :=
  (scalars emptyLayout).create_spec 0 (repr_encodeState _ _) (by
    constructor <;> simp [Instr.effect, emptyInput, State.empty, Record.blank, scalars, model,
      nodeAddr, stride, emptyLayout, Cslib.WordRAM.Fits])

-- One bit cannot hold the post-allocation next-free address. The emitted sampleCode really faults.
example : ((scalars emptyLayout).effect (.create 0)).eval 1 0
    (encodeState (scalars emptyLayout).encode emptyInput) = none := rfl

-- Source natural arithmetic is unbounded; the compiler requires fitting results.
example : ((scalars layout).effect (.op (.constant 16) 0 0 0)).eval 4 0
    (encodeState (scalars layout).encode initial) = none := rfl

end CslibFrontierTests.PointerMachineWordRAM

namespace CslibFrontierTests.PointerMachineWordRAMNatural

/-! Natural scalar certificates satisfy their contracts for every register alias pattern.
Concrete assembled programs exercise both scratch-register destinations and word-boundary cases. -/


open Cslib.PointerMachine Cslib.PointerMachine.WordRAM
open Natural
open Cslib.WordRAM (Code ExecWithin)

private abbrev layout : Layout := ⟨1, 1, 1, 1⟩
private abbrev S := scalars layout

private def initial : Cslib.WordRAM.Data (regCount layout) where
  regs r := r.val + 1
  mem a := a % 16

-- These satisfying clients quantify over all registers, so d=a, d=b, a=b and aliases with
-- either temporary are included, without assumptions that rule those cases out.
example (o : Operation) (d a b : Fin (regCount layout)) :
    ∃ y, ExecWithin 4 (S.op o d a b) initial y (S.opTime o) ∧
      ScalarResult d (model.evalOp o (a.val + 1) (b.val + 1)) initial y := by
  apply S.op_spec 4 o d a b initial (a.val + 1) (b.val + 1) rfl rfl trivial
  have ha : a.val < 8 := a.isLt
  have hb : b.val < 8 := b.isLt
  change model.evalOp o (a.val + 1) (b.val + 1) < 16
  cases o <;> simp only [model] <;> omega

example (p : Test) (d a b : Fin (regCount layout)) :
    ∃ y, ExecWithin 4 (S.test p d a b) initial y (S.testTime p) ∧
      ScalarResult d (if model.evalTest p (a.val + 1) (b.val + 1) then 1 else 0) initial y := by
  apply S.test_spec 4 p d a b initial (a.val + 1) (b.val + 1) rfl rfl ?_ (by decide)
  cases p with
  | lt | le => trivial
  | heavy =>
    have ha : a.val < 8 := a.isLt
    change a.val + 1 - (b.val + 1) < 16
    omega

private def execute (code : Code .standard (regCount layout)) (dst : Fin (regCount layout))
    (x : Cslib.WordRAM.Data (regCount layout) := initial) : Option (ℕ × ℕ) :=
  Cslib.WordRAM.run 4 (code.assemble 0 ++ [.halt dst]) 10 ⟨0, x⟩

example : execute (S.op .zero 0 0 0) 0 = some (0, 2) := by decide +kernel
example : execute (S.op .maxSucc (addrReg layout) (valueReg layout) (addrReg layout))
    (addrReg layout) = some (7, 6) := by decide +kernel
example : execute (S.op .maxSucc (valueReg layout) (addrReg layout) (valueReg layout))
    (valueReg layout) = some (7, 5) := by decide +kernel
example : execute (S.op .maxSucc (addrReg layout) (addrReg layout) (addrReg layout))
    (addrReg layout) = some (6, 6) := by decide +kernel
example : execute (S.test .lt (addrReg layout) (addrReg layout) (valueReg layout))
    (addrReg layout) = some (1, 3) := by decide +kernel
example : execute (S.test .le (valueReg layout) (addrReg layout) (valueReg layout))
    (valueReg layout) = some (1, 4) := by decide +kernel

-- b is the largest word: computing b+1 would fault; the certified subtraction route succeeds.
example : execute (S.test .heavy (addrReg layout) (addrReg layout) (valueReg layout))
    (addrReg layout) ((initial.set (addrReg layout) 0).set (valueReg layout) 15) = some (0, 6) := by
  decide +kernel
example : execute (S.test .heavy (valueReg layout) (addrReg layout) (valueReg layout))
    (valueReg layout) ((initial.set (addrReg layout) 15).set (valueReg layout) 0) =
      some (1, 5) := by
  decide +kernel
example : execute (S.test .heavy (addrReg layout) (addrReg layout) (addrReg layout))
    (addrReg layout) = some (0, 6) := by decide +kernel

example : S.TestSafe 4 .heavy 0 15 ∧ ¬S.TestSafe 4 .heavy 16 0 := by
  change (0 : ℕ) < 16 ∧ ¬16 < 16
  decide
-- The maximum-plus-one certificate requires a fitting result; the machine faults at overflow.
example : execute (S.op .maxSucc (addrReg layout) (addrReg layout) (addrReg layout))
    (addrReg layout) (initial.set (addrReg layout) 15) = none := by decide +kernel

end CslibFrontierTests.PointerMachineWordRAMNatural
