/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.Spec
public import CslibFrontier.Computability.WordRAM.Subroutine
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.Program
import CslibFrontier.Tactic.WramOmega

/-!
# Fibonacci Heap with Handles: Program, Calling Convention, and Invariant

This file defines the `48`-register `Basis.exact` Word-RAM implementation
(`subroutineCode : SubroutineCode .exact rMinPQ 1`) of the relational priority-queue specification
`Cslib.DataStructure.PriorityQueue.minPQSpec` layered on top of
`Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap`, together with its register embedding
`f42`, calling convention (`encode`, `argMatch`, `decode`), representation invariants
(`AllocRep`, `Rep`), and framing lemmas.

Over capacity `n_max` in a contiguous memory block `[base, base + 11 * n_max + 1)`:
* `[base, base + 9 * n_max + 1)` holds the inner Fibonacci heap arrays (`key`, `par`, `child`,
  `left`, `right`, `deg`, `mark`, `inHeap`, `cons`);
* `[base + (9 * n_max + 1), base + (10 * n_max + 1))` holds satellite values `val[0..n_max-1]`;
* `[base + (10 * n_max + 1), base + (11 * n_max + 1))` holds the recycled-handle stack
  `freeStack[0..n_max-1]`, paired with persistent bump pointer `freshReg` and stack height
  `freeTopReg`.

## Main definitions

* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.rMinPQ`, `f42`, `space`:
  `48`-register file, injective embedding of the inner `42`-register Fibonacci heap, and
  `11 * n_max + 1` static memory footprint.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.charge`, `potential`:
  per-operation amortized instruction charges (`O(log n + 1)` on `extractMin` in the current
  number of stored elements `n = MinPQ.size s`) and concrete integer potential inherited from the
  inner heap.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.dispatchCode`, `subroutineCode`:
  structured `Basis.exact` dispatcher and `SubroutineCode .exact rMinPQ 1`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.encode`, `argMatch`, `decode`:
  3-bit-tagged calling convention for `minPQSpec`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ.AllocRep`, `Rep`:
  structured representation invariant over `AllocState n_max` and its existential projection over
  abstract states `MinPQ.State n_max`.

## Implementation notes

* `f42` relocates `FibonacciHeap.frontierReg` (`R[1]`) to `valBaseReg` (`R[42]`) so that
  `outerFrontierReg` (`R[1]`) remains outside `Set.range f42` and tracks `base + 11 * n_max + 1`
  while `valBaseReg` simultaneously marks the inner frontier `base + 9 * n_max + 1` and the start
  of `val[0..n_max-1]`.
* `encode U` clamps an out-of-range `decreaseKey` key `u' ≥ U` to `0` so `arguments_fit` holds on
  arbitrary states; on any valid operation in a represented state (`encode_eq_rawEncode_of_rep`),
  it coincides with `rawEncode`.
* `AllocRep` and `EntryInv` are defined as `Prop`-valued `structure`s with named fields so
  operation proofs avoid nested conjunction projections; `freeStack` stores `s.freeList` top-down
  so index `i` in `s.freeList` resides at offset `s.freeList.length - 1 - i`.

## References

* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network optimization
  algorithms*][FredmanTarjan1987]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 19][CLRS2009]
-/

@[expose] public section

namespace Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.PriorityQueue Cslib.DataStructure.WordRAM
open scoped Cslib.WordRAM

/-! ## Register file (`rMinPQ = 48`), embedding `f42`, and footprint size -/

/-- Total register count of the key–value Fibonacci heap with handle allocation. -/
abbrev rMinPQ : ℕ := 48

/-- Outer bump-pointer frontier register (`base` before `allocSpan`, `base + space n_max` after). -/
abbrev outerFrontierReg : Fin rMinPQ := ⟨1, by decide⟩
/-- Persistent base address of `val[0..n_max-1]` (`base + 9 * n_max + 1`). Also serves as the
relocated image of the inner `FibonacciHeap.frontierReg`. -/
abbrev valBaseReg : Fin rMinPQ := ⟨42, by decide⟩
/-- Persistent base address of `freeStack[0..n_max-1]` (`base + 10 * n_max + 1`). -/
abbrev freeBaseReg : Fin rMinPQ := ⟨43, by decide⟩
/-- Persistent bump-pointer watermark `fresh` for never-allocated handles. -/
abbrev freshReg : Fin rMinPQ := ⟨44, by decide⟩
/-- Persistent stack height `freeTop` for recycled handles in `freeStack`. -/
abbrev freeTopReg : Fin rMinPQ := ⟨45, by decide⟩
/-- Caller input register carrying the satellite value `v` on `insert`. -/
abbrev inValReg : Fin rMinPQ := ⟨46, by decide⟩
/-- Output register carrying the satellite value `v` on `get` and `extractMin`. -/
abbrev outValReg : Fin rMinPQ := ⟨47, by decide⟩

/-- Injective register embedding from the inner `rFib = 42` Fibonacci heap into `rMinPQ = 48`,
mapping `FibonacciHeap.frontierReg` (`R[1]`) to `valBaseReg` (`R[42]`) so `outerFrontierReg`
(`R[1]`) remains outside `Set.range f42`. -/
def f42 (i : Fin rFib) : Fin rMinPQ :=
  if i = FibonacciHeap.frontierReg then valBaseReg else Fin.castLE (by decide) i

theorem f42_injective : Function.Injective f42 := by
  decide

theorem outerFrontierReg_notMem_range : outerFrontierReg ∉ Set.range f42 := by
  decide

theorem freeBaseReg_notMem_range : freeBaseReg ∉ Set.range f42 := by
  decide

theorem freshReg_notMem_range : freshReg ∉ Set.range f42 := by
  decide

theorem freeTopReg_notMem_range : freeTopReg ∉ Set.range f42 := by
  decide

theorem inValReg_notMem_range : inValReg ∉ Set.range f42 := by
  decide

theorem outValReg_notMem_range : outValReg ∉ Set.range f42 := by
  decide

/-- Persistent register holding handle capacity `n_max` (`R[0]`). -/
abbrev nReg : Fin rMinPQ := ⟨0, by decide⟩
/-- Persistent base address of `key[0..n_max-1]` (`R[2]`). -/
abbrev baseReg : Fin rMinPQ := ⟨2, by decide⟩
/-- Persistent constant register `0` (`R[11]`). -/
abbrev zeroP : Fin rMinPQ := ⟨11, by decide⟩
/-- Persistent constant register `1` (`R[12]`). -/
abbrev oneP : Fin rMinPQ := ⟨12, by decide⟩
/-- Caller high tag bit (`R[17]`, `≠ 0` selects `extractMin`). -/
abbrev tag2 : Fin rMinPQ := ⟨17, by decide⟩
/-- Caller middle tag bit (`R[18]`). -/
abbrev tag1 : Fin rMinPQ := ⟨18, by decide⟩
/-- Caller low tag bit (`R[19]`). -/
abbrev tag0 : Fin rMinPQ := ⟨19, by decide⟩
/-- Handle register (`R[20]`, input for `get`/`decreaseKey`, scratch for `insert`). -/
abbrev argV : Fin rMinPQ := ⟨20, by decide⟩
/-- Key input register (`R[21]`, `u` for `insert`, `u'` for `decreaseKey`). -/
abbrev argK : Fin rMinPQ := ⟨21, by decide⟩
/-- Primary output flag register (`R[22]`). -/
abbrev outFlag : Fin rMinPQ := ⟨22, by decide⟩
/-- Output handle register (`R[23]`, `h.val` for `insert` and non-empty `extractMin`). -/
abbrev outV : Fin rMinPQ := ⟨23, by decide⟩
/-- Output key register (`R[24]`, `u` for present `get` and non-empty `extractMin`). -/
abbrev outK : Fin rMinPQ := ⟨24, by decide⟩
/-- Scratch pointer register for `zeroFillCode` (`R[25]`). -/
abbrev curReg : Fin rMinPQ := ⟨25, by decide⟩
/-- Scratch zero register for `zeroFillCode` (`R[26]`). -/
abbrev zeroReg : Fin rMinPQ := ⟨26, by decide⟩
/-- Scratch one register for `zeroFillCode` (`R[27]`). -/
abbrev oneReg : Fin rMinPQ := ⟨27, by decide⟩
/-- Scratch address register (`R[35]`). -/
abbrev s0 : Fin rMinPQ := ⟨35, by decide⟩

/-- Persistent registers are `0..16` and `42..45` (`false`); caller/scratch registers are `17..41`
and `46..47` (`true`). -/
def inputReg (i : Fin rMinPQ) : Bool :=
  decide ((17 ≤ i.val ∧ i.val < 42) ∨ 46 ≤ i.val)

theorem inputReg_f42_of_false :
    ∀ i : Fin rFib, FibonacciHeap.inputReg i = false → inputReg (f42 i) = false := by
  decide

/-- Static memory footprint on capacity `n_max`: `11 * n_max + 1` words (`9 * n_max + 1` for the
inner Fibonacci heap plus `n_max` for `val` and `n_max` for `freeStack`). -/
@[wram_arith]
def space (n_max : ℕ) : ℕ :=
  11 * n_max + 1

theorem space_eq_fib_add (n_max : ℕ) :
    space n_max = FibonacciHeap.space n_max + n_max + n_max := by
  wram_omega

theorem space_lower (n_max : ℕ) : n_max + 1 ≤ space n_max := by
  wram_omega

/-- Fresh-initialization instruction bound (`allocSpan` 15 + `initSetup` 18 = 33). -/
def tInit (_n_max : ℕ) : ℕ := 33
/-- Instruction bound for `isEmpty` (including dispatch). -/
def tEmpty (_n_max : ℕ) : ℕ := 12
/-- Instruction bound for `get` (including dispatch and value read). -/
def tGet (_n_max : ℕ) : ℕ := 20
/-- Amortized instruction bound for `insert` (including handle allocation, value write, and `+80`
root potential). -/
def tIns (_n_max : ℕ) : ℕ := 140
/-- Amortized instruction bound for `decreaseKey` (including dispatch and cascading cuts). -/
def tDec (_n_max : ℕ) : ℕ := 340
/-- Amortized instruction bound for `extractMin` (`420 * (Nat.log 2 n + 1)`). -/
def tExt (n : ℕ) : ℕ := 420 * (Nat.log 2 n + 1)

/-- Per-operation amortized instruction charge for the key–value Fibonacci heap, charging
`tExt (MinPQ.size s)` on `.extractMin` in terms of the current number of stored elements
`MinPQ.size s`. -/
def charge (n_max : ℕ) (s : PriorityQueue.MinPQ.State n_max) :
    PriorityQueue.MinPQ.Op n_max → ℕ
  | .isEmpty => tEmpty n_max
  | .get _ => tGet n_max
  | .insert _ _ => tIns n_max
  | .decreaseKey _ _ => tDec n_max
  | .extractMin => tExt (PriorityQueue.MinPQ.size s)

/-- Since `MinPQ.size s ≤ n_max`, `charge n_max s .extractMin ≤ tExt n_max`. -/
theorem charge_extractMin_le_tExt (n_max : ℕ) (s : PriorityQueue.MinPQ.State n_max) :
    charge n_max s .extractMin ≤ tExt n_max := by
  simp only [charge, tExt]
  have hlog : Nat.log 2 (PriorityQueue.MinPQ.size s) ≤ Nat.log 2 n_max :=
    Nat.log_mono_right (PriorityQueue.MinPQ.size_le s)
  omega

/-- Concrete integer potential `80 * (numRoots + 2 * numMarked)` inherited from the inner
Fibonacci heap. -/
def potential (x : Data rMinPQ) : ℕ :=
  FibonacciHeap.potential (x.comap f42)

/-! ## Structured `Basis.exact` subprograms and `subroutineCode` -/

/-- Copy `outerFrontierReg` into `valBaseReg`, run `FibonacciHeap.allocSpan.rename f42` to set
`baseReg = base` and `valBaseReg = base + 9 * n_max + 1`, then advance `freeBaseReg` and
`outerFrontierReg` by `n_max` each (`15` steps total). -/
def allocSpan : Code .exact rMinPQ :=
  ram_exact[
    valBaseReg ← outerFrontierReg;
    ⟪FibonacciHeap.allocSpan.rename f42⟫;
    freeBaseReg ← valBaseReg + nReg;
    outerFrontierReg ← freeBaseReg + nReg
  ]

/-- Initialize `freeBaseReg = outerFrontierReg - nReg`, `valBaseReg = freeBaseReg - nReg`,
`freshReg = 0`, `freeTopReg = 0`, and run `FibonacciHeap.initSetup.rename f42` (`18` steps
total). -/
def initSetup : Code .exact rMinPQ :=
  ram_exact[
    freeBaseReg ← outerFrontierReg - nReg;
    valBaseReg ← freeBaseReg - nReg;
    freshReg ← #0;
    freeTopReg ← #0;
    ⟪FibonacciHeap.initSetup.rename f42⟫
  ]

/-- `isEmpty`: delegates directly to `FibonacciHeap.isEmptyCode.rename f42`. -/
def isEmptyCode : Code .exact rMinPQ :=
  FibonacciHeap.isEmptyCode.rename f42

/-- `get h`: runs `FibonacciHeap.getKeyCode.rename f42` and, when `outFlag ≠ 0`, loads the
satellite value `outValReg ← val[argV]`. -/
def getCode : Code .exact rMinPQ :=
  ram_exact[
    ⟪FibonacciHeap.getKeyCode.rename f42⟫;
    if outFlag = zeroP then [
      s0 ← zeroP
    ] else [
      s0 ← valBaseReg + argV;
      outValReg ← *s0
    ]
  ]

/-- Handle-allocation branch of `insertCode`: pops a recycled handle from
`freeStack[freeTopReg - 1]` when `freeTopReg ≠ 0`, or allocates `freshReg` and increments
`freshReg` when `freeTopReg = 0`. -/
def allocHandleBranch : Code .exact rMinPQ :=
  ram_exact[
    if freeTopReg = zeroP then [
      argV ← freshReg;
      freshReg ← freshReg + oneP
    ] else [
      freeTopReg ← freeTopReg - oneP;
      s0 ← freeBaseReg + freeTopReg;
      argV ← *s0
    ]
  ]

/-- `insert u v`: allocates a handle `argV` from `freeStack` (if `freeTopReg > 0`) or bumps
`freshReg` via `allocHandleBranch`, stores `val[argV] ← inValReg`, runs
`FibonacciHeap.insertCode.rename f42` with key `argK = u`, and outputs `outV ← argV`. -/
def insertCode : Code .exact rMinPQ :=
  ram_exact[
    ⟪allocHandleBranch⟫;
    s0 ← valBaseReg + argV;
    *s0 ← inValReg;
    ⟪FibonacciHeap.insertCode.rename f42⟫;
    outV ← argV
  ]

/-- `decreaseKey h u'`: delegates directly to `FibonacciHeap.decreaseKeyCode.rename f42`. -/
def decreaseKeyCode : Code .exact rMinPQ :=
  FibonacciHeap.decreaseKeyCode.rename f42

/-- `extractMin`: runs `FibonacciHeap.extractMinCode.rename f42` and, when `outFlag ≠ 0`, loads
`outValReg ← val[outV]` and pushes `outV` onto `freeStack[freeTopReg]`. -/
def extractMinCode : Code .exact rMinPQ :=
  ram_exact[
    ⟪FibonacciHeap.extractMinCode.rename f42⟫;
    if outFlag = zeroP then [
      s0 ← zeroP
    ] else [
      s0 ← valBaseReg + outV;
      outValReg ← *s0;
      s0 ← freeBaseReg + freeTopReg;
      *s0 ← outV;
      freeTopReg ← freeTopReg + oneP
    ]
  ]

/-- Unified dispatcher over 1-bit tags `(tag2, tag1, tag0)`. -/
def dispatchCode : Code .exact rMinPQ :=
  ram_exact[
    if tag2 = zeroP then [
      if tag1 = zeroP then [
        if tag0 = zeroP then [
          ⟪isEmptyCode⟫
        ] else [
          ⟪getCode⟫
        ]
      ] else [
        if tag0 = zeroP then [
          ⟪insertCode⟫
        ] else [
          ⟪decreaseKeyCode⟫
        ]
      ]
    ] else [
      ⟪extractMinCode⟫
    ]
  ]

/-- Uniform `SubroutineCode .exact rMinPQ 1` for the key–value Fibonacci heap with handles. -/
def subroutineCode : SubroutineCode .exact rMinPQ 1 where
  allocSpan := allocSpan
  initSetup := initSetup
  code := dispatchCode
  frontierReg := outerFrontierReg
  baseReg := baseReg
  initParams := ![nReg]
  curReg := curReg
  zeroReg := zeroReg
  oneReg := oneReg
  incCur := .exactBin .add curReg curReg oneReg
  input := inputReg
  output := outFlag

/-! ## Calling convention: `encode`, `argMatch`, `decode` -/

/-- Raw register encoding for `PriorityQueue.MinPQ.Op n_max` using 1-bit tags
`(tag2, tag1, tag0)`. -/
def rawEncode {n_max : ℕ} : PriorityQueue.MinPQ.Op n_max → Fin rMinPQ → ℕ
  | .isEmpty => fun _ => 0
  | .get h => fun i => if i = tag0 then 1 else if i = argV then h.val else 0
  | .insert u v => fun i =>
      if i = tag1 then 1 else if i = argK then u else if i = inValReg then v else 0
  | .decreaseKey h u' => fun i =>
      if i = tag1 then 1 else if i = tag0 then 1
      else if i = argV then h.val else if i = argK then u' else 0
  | .extractMin => fun i => if i = tag2 then 1 else 0

/-- Register encoding for `PriorityQueue.MinPQ.Op n_max` bounded by `U` on `decreaseKey`
so `arguments_fit` holds on arbitrary states; coincides with `rawEncode` on every operation
valid in a represented state (`encode_eq_rawEncode_of_rep`). -/
def encode {n_max : ℕ} (U : ℕ) : PriorityQueue.MinPQ.Op n_max → Fin rMinPQ → ℕ
  | .decreaseKey h u' => fun i =>
      if i = tag1 then 1 else if i = tag0 then 1
      else if i = argV then h.val else if i = argK then (if u' < U then u' else 0) else 0
  | o => rawEncode o

/-- Standard argument-matching predicate for `PriorityQueue.MinPQ.Op n_max`. -/
def rawArgMatch {n_max : ℕ} : PriorityQueue.MinPQ.Op n_max → (Fin rMinPQ → ℕ) → Prop
  | .isEmpty => fun regs => regs tag2 = 0 ∧ regs tag1 = 0 ∧ regs tag0 = 0
  | .get h => fun regs =>
      regs tag2 = 0 ∧ regs tag1 = 0 ∧ regs tag0 ≠ 0 ∧ regs argV = h.val
  | .insert u v => fun regs =>
      regs tag2 = 0 ∧ regs tag1 ≠ 0 ∧ regs tag0 = 0 ∧ regs argK = u ∧ regs inValReg = v
  | .decreaseKey h u' => fun regs =>
      regs tag2 = 0 ∧ regs tag1 ≠ 0 ∧ regs tag0 ≠ 0 ∧ regs argV = h.val ∧ regs argK = u'
  | .extractMin => fun regs => regs tag2 ≠ 0

/-- Argument-matching predicate paired with `encode U` for `WordRAM.StateTransitionImpl`. -/
def argMatch {n_max : ℕ} (U : ℕ) : PriorityQueue.MinPQ.Op n_max → (Fin rMinPQ → ℕ) → Prop
  | .decreaseKey h u' => fun regs =>
      regs tag2 = 0 ∧ regs tag1 ≠ 0 ∧ regs tag0 ≠ 0 ∧ regs argV = h.val ∧
        regs argK = (if u' < U then u' else 0)
  | o => rawArgMatch o

/-- Output decoder for `minPQSpec n_max U V`. -/
def decode {n_max U V : ℕ} :
    (o : (minPQSpec n_max U V).Op) → (Fin rMinPQ → ℕ) →
      Option ((minPQSpec n_max U V).Result o)
  | .isEmpty, regs => some (decide (regs outFlag ≠ 0))
  | .get _, regs =>
      if regs outFlag = 0 then some none else some (some (regs outK, regs outValReg))
  | .insert _ _, regs =>
      if h : regs outV < n_max then some (some ⟨regs outV, h⟩) else none
  | .decreaseKey _ _, _ => some ()
  | .extractMin, regs =>
      if regs outFlag = 0 then some none
      else if h : regs outV < n_max then some (some (regs outK, regs outValReg, ⟨regs outV, h⟩))
      else none

section CallingConvention

variable {n_max U V w base : ℕ}

theorem arguments_fit
    (hS : Fits w (base + space n_max)) (hU : Fits w U) (hV : Fits w V)
    {s : PriorityQueue.MinPQ.State n_max} (o : PriorityQueue.MinPQ.Op n_max)
    (hv : (minPQSpec n_max U V).valid s o) (i : Fin rMinPQ) :
    Fits w (encode U o i) := by
  have hsp := space_lower n_max
  cases o with
  | insert u v =>
    obtain ⟨_, hu, hv_lt⟩ := hv
    simp only [encode, rawEncode]
    split_ifs <;> fits
  | _ =>
    simp only [encode, rawEncode]
    try split_ifs
    all_goals fits

/-- Any register state agreeing with `encode U o` on the six input registers satisfies
`argMatch U o`. -/
theorem argMatch_of_eq_encode (o : PriorityQueue.MinPQ.Op n_max)
    {f : Fin rMinPQ → ℕ}
    (h2 : f tag2 = encode U o tag2) (h1 : f tag1 = encode U o tag1)
    (h0 : f tag0 = encode U o tag0) (hv : f argV = encode U o argV)
    (hk : f argK = encode U o argK) (hval : f inValReg = encode U o inValReg) :
    argMatch U o f := by
  cases o with
  | isEmpty => exact ⟨h2, h1, h0⟩
  | get _ => exact ⟨h2, h1, ne_of_eq_of_ne h0 Nat.one_ne_zero, hv⟩
  | insert _ _ => exact ⟨h2, ne_of_eq_of_ne h1 Nat.one_ne_zero, h0, hk, hval⟩
  | decreaseKey _ _ =>
    exact ⟨h2, ne_of_eq_of_ne h1 Nat.one_ne_zero, ne_of_eq_of_ne h0 Nat.one_ne_zero, hv, hk⟩
  | extractMin => exact ne_of_eq_of_ne h2 Nat.one_ne_zero

theorem encode_matches (o : PriorityQueue.MinPQ.Op n_max) (regs : Fin rMinPQ → ℕ) :
    argMatch U o (fun i => if subroutineCode.input i then encode U o i else regs i) :=
  argMatch_of_eq_encode o rfl rfl rfl rfl rfl rfl

end CallingConvention

/-! ## Representation invariant (`AllocRep`, `Rep`) and framing lemmas -/

/-- Per-entry invariant for a stored `(u, v)` entry at handle `h`: key and satellite value lie
within bounds `U`, `V`, and `val[h]` stores `v`. -/
structure EntryInv (n_max U V base : ℕ) (x : Data rMinPQ) (h : Fin n_max) (u v : ℕ) : Prop where
  /-- The stored key lies strictly below `U`. -/
  key_lt : u < U
  /-- The stored satellite value lies strictly below `V`. -/
  val_lt : v < V
  /-- Satellite memory slot `val[h]` holds `v`. -/
  mem_val : x.mem (base + FibonacciHeap.space n_max + h.val) = v

/-- Transport `EntryInv` across a memory equality at `val[h]`. -/
theorem EntryInv.of_mem_eq {n_max U V base : ℕ} {x x' : Data rMinPQ} {h : Fin n_max} {u v : ℕ}
    (he : EntryInv n_max U V base x h u v)
    (hm : x'.mem (base + FibonacciHeap.space n_max + h.val) =
      x.mem (base + FibonacciHeap.space n_max + h.val)) :
    EntryInv n_max U V base x' h u v where
  key_lt := he.key_lt
  val_lt := he.val_lt
  mem_val := hm.trans he.mem_val

/-- Full machine-state representation invariant for an internal allocator state
`s : PriorityQueue.MinPQ.AllocState n_max`. -/
structure AllocRep (n_max U V w base : ℕ) (s : PriorityQueue.MinPQ.AllocState n_max)
    (x : Data rMinPQ) : Prop where
  /-- All registers and memory words fit in `w` bits. -/
  bounded : x.Bounded w
  /-- The embedded `rFib`-register view satisfies the inner Fibonacci heap invariant. -/
  fibInv : FibonacciHeap.FibInv n_max U w base (PriorityQueue.MinPQ.toIndexed s.entries)
    (x.comap f42)
  /-- The abstract handle allocator state is well-formed. -/
  wellFormed : s.WellFormed
  /-- `outerFrontierReg` holds the upper bound `base + space n_max` of the memory block. -/
  regs_outerFrontier : x.regs outerFrontierReg = base + space n_max
  /-- `freeBaseReg` holds the base address of `freeStack[0..n_max-1]`. -/
  regs_freeBase : x.regs freeBaseReg = base + FibonacciHeap.space n_max + n_max
  /-- `freshReg` tracks the bump-pointer watermark `s.fresh`. -/
  regs_fresh : x.regs freshReg = s.fresh
  /-- `freeTopReg` tracks the recycled-handle stack height `s.freeList.length`. -/
  regs_freeTop : x.regs freeTopReg = s.freeList.length
  /-- Every stored entry satisfies key/value bounds and matches `val[h]`. -/
  entry_ok : ∀ {h : Fin n_max} {u v : ℕ}, s.entries h = some (u, v) →
    EntryInv n_max U V base x h u v
  /-- The recycled-handle list `s.freeList` is stored top-down in `freeStack`. -/
  mem_free : ∀ (i : ℕ) (hi : i < s.freeList.length),
    x.mem (base + FibonacciHeap.space n_max + n_max + (s.freeList.length - 1 - i)) =
      (s.freeList[i]).val

/-- Existential relational representation invariant over abstract state
`e : PriorityQueue.MinPQ.State n_max`. -/
def Rep (n_max U V w base : ℕ) (e : PriorityQueue.MinPQ.State n_max)
    (x : Data rMinPQ) : Prop :=
  ∃ s : PriorityQueue.MinPQ.AllocState n_max,
    s.entries = e ∧ AllocRep n_max U V w base s x

section Framing

variable {n_max U V w base : ℕ}

theorem owns_val_addr {idx : ℕ} (hidx : idx < n_max) :
    (Block.mk base (space n_max)).Owns (base + FibonacciHeap.space n_max + idx) := by
  wram_omega

theorem owns_free_addr {idx : ℕ} (hidx : idx < n_max) :
    (Block.mk base (space n_max)).Owns (base + FibonacciHeap.space n_max + n_max + idx) := by
  wram_omega

theorem notMem_fib_footprint_of_ge {a : ℕ} (ha : base + FibonacciHeap.space n_max ≤ a) :
    a ∉ (Block.mk base (FibonacciHeap.space n_max)).footprint := by
  rw [Block.mem_footprint]
  wram_omega

theorem fib_footprint_subset :
    (Block.mk base (FibonacciHeap.space n_max)).footprint ⊆
      (Block.mk base (space n_max)).footprint := by
  intro a ha
  rw [Block.mem_footprint] at ha ⊢
  wram_omega

theorem modifies_of_fib {m₁ m₂ : ℕ → ℕ}
    (h : Modifies (Block.mk base (FibonacciHeap.space n_max)).footprint m₁ m₂) :
    Modifies (Block.mk base (space n_max)).footprint m₁ m₂ :=
  fun a ha => h a fun ha' => ha (fib_footprint_subset ha')

/-- Project the inner Fibonacci heap's `BaseRegs` invariant out of `AllocRep`. -/
private theorem AllocRep.baseRegs {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (hrep : AllocRep n_max U V w base s x) :
    FibonacciHeap.BaseRegs n_max base (x.comap f42) := by
  obtain ⟨_, hbase, _⟩ := hrep.fibInv
  exact hbase

theorem AllocRep.fits_stop {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (hrep : AllocRep n_max U V w base s x) : Fits w (base + space n_max) :=
  hrep.regs_outerFrontier ▸ hrep.bounded.1 outerFrontierReg

theorem AllocRep.valBase_eq {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (hrep : AllocRep n_max U V w base s x) :
    x.regs valBaseReg = base + FibonacciHeap.space n_max :=
  hrep.baseRegs.regs_frontierReg

theorem AllocRep.zeroP_eq {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (hrep : AllocRep n_max U V w base s x) : x.regs zeroP = 0 :=
  hrep.baseRegs.regs_zeroP

theorem AllocRep.oneP_eq {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    (hrep : AllocRep n_max U V w base s x) : x.regs oneP = 1 :=
  hrep.baseRegs.regs_oneP

theorem AllocRep.supported {s : PriorityQueue.MinPQ.AllocState n_max} {x x' : Data rMinPQ}
    (hreg : ∀ i : Fin rMinPQ, inputReg i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (space n_max)).footprint, x'.mem a = x.mem a)
    (hb' : x'.Bounded w) (h : AllocRep n_max U V w base s x) :
    AllocRep n_max U V w base s x' where
  bounded := hb'
  fibInv :=
    FibonacciHeap.FibInv.supported (x := x.comap f42) (x' := x'.comap f42)
      (fun j hj => hreg (f42 j) (inputReg_f42_of_false j hj))
      (fun a ha => hmem a (fib_footprint_subset ha)) (hb'.comap f42) h.fibInv
  wellFormed := h.wellFormed
  regs_outerFrontier := (hreg outerFrontierReg (by decide)).trans h.regs_outerFrontier
  regs_freeBase := (hreg freeBaseReg (by decide)).trans h.regs_freeBase
  regs_fresh := (hreg freshReg (by decide)).trans h.regs_fresh
  regs_freeTop := (hreg freeTopReg (by decide)).trans h.regs_freeTop
  entry_ok {h_handle _ _} hsh :=
    (h.entry_ok hsh).of_mem_eq (hmem _ (Block.mem_footprint.mpr (owns_val_addr h_handle.isLt)))
  mem_free i hi := by
    obtain ⟨hwf_le, _, _, _, hwf_sum⟩ := h.wellFormed
    have hlt : s.freeList.length - 1 - i < n_max := by omega
    exact (hmem _ (Block.mem_footprint.mpr (owns_free_addr hlt))).trans (h.mem_free i hi)

theorem Rep.bounded {e : PriorityQueue.MinPQ.State n_max} {x : Data rMinPQ}
    (hr : Rep n_max U V w base e x) : x.Bounded w := by
  obtain ⟨_, _, hrep⟩ := hr
  exact hrep.bounded

theorem Rep.zeroP_eq {e : PriorityQueue.MinPQ.State n_max} {x : Data rMinPQ}
    (hr : Rep n_max U V w base e x) : x.regs zeroP = 0 := by
  obtain ⟨_, _, hrep⟩ := hr
  exact hrep.zeroP_eq

theorem Rep.supported {e : PriorityQueue.MinPQ.State n_max} {x x' : Data rMinPQ}
    (hreg : ∀ i : Fin rMinPQ, inputReg i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (space n_max)).footprint, x'.mem a = x.mem a)
    (hb' : x'.Bounded w) (h : Rep n_max U V w base e x) :
    Rep n_max U V w base e x' := by
  obtain ⟨s, rfl, hs⟩ := h
  exact ⟨s, rfl, hs.supported hreg hmem hb'⟩

theorem potential_supported {x x' : Data rMinPQ}
    (hreg : ∀ i : Fin rMinPQ, inputReg i = false → x'.regs i = x.regs i) :
    potential x' = potential x :=
  FibonacciHeap.potential_supported fun j hj => hreg (f42 j) (inputReg_f42_of_false j hj)

private theorem AllocRep.key_lt_of_entries {s : PriorityQueue.MinPQ.AllocState n_max}
    {x : Data rMinPQ} (hrep : AllocRep n_max U V w base s x) {h : Fin n_max} {u' : ℕ}
    (hv : (minPQSpec n_max U V).valid s.entries (.decreaseKey h u')) : u' < U := by
  obtain ⟨u, v, hsh, hu'⟩ := hv
  exact Nat.lt_of_le_of_lt hu' (hrep.entry_ok hsh).key_lt

theorem rawArgMatch_of_argMatch {s : PriorityQueue.MinPQ.AllocState n_max} {x : Data rMinPQ}
    {o : PriorityQueue.MinPQ.Op n_max}
    (hrep : AllocRep n_max U V w base s x)
    (hv : (minPQSpec n_max U V).valid s.entries o)
    (harg : argMatch U o x.regs) :
    rawArgMatch o x.regs := by
  cases o with
  | isEmpty | get _ | insert _ _ | extractMin => exact harg
  | decreaseKey h u' =>
    have hu'_lt := hrep.key_lt_of_entries hv
    simp only [argMatch, hu'_lt, ↓reduceIte] at harg
    exact harg

theorem encode_eq_rawEncode_of_rep {e : PriorityQueue.MinPQ.State n_max} {x : Data rMinPQ}
    {o : PriorityQueue.MinPQ.Op n_max}
    (hr : Rep n_max U V w base e x)
    (hv : (minPQSpec n_max U V).valid e o) :
    encode U o = rawEncode o := by
  cases o with
  | isEmpty | get _ | insert _ _ | extractMin => rfl
  | decreaseKey h u' =>
    obtain ⟨s, rfl, hrep⟩ := hr
    funext i
    simp only [encode, rawEncode, hrep.key_lt_of_entries hv, ↓reduceIte]

end Framing

end Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.MinPQ
