/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Subroutine
public import CslibFrontier.DataStructure.WordRAM.StateTransition
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.LinkedLists
public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching.EvenShiloach.Spec
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap
import CslibFrontier.Tactic.WramOmega

/-!
# Even–Shiloach Decremental Bounded-Distance SSSP: Program, Memory Views, and Invariants

This module defines the internal Word-RAM register map, machine code, memory views, representation
invariants, and amortized potential for the deterministic Even–Shiloach decremental
bounded-distance shortest-path data structure [EvenShiloach1981] over positively weighted directed
multigraphs, using the canonical Word-RAM `FibonacciHeap` subroutine [FredmanTarjan1987] for
orphan prioritization.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.esAllocSpan`, `esInitSetup`, `esDispatchCode`: internal
  Word-RAM code blocks realizing the Even–Shiloach operations.
* `Cslib.DataStructure.DynamicGraph.ESBaseRegs`, `ESGraphInv`, `ESRepairInv`, `ESInv`,
  `ESQueueValid`, `evenShiloachPotential`: machine-state invariants and integer potential.

## Implementation notes

* **Arena layout (`13 * n + 6 * mCap + 1` words at `[base, base + 13 * n + 6 * mCap + 1)`):**
  - `[base, base + 9 * n + 1)`: embedded `FibonacciHeap` arena;
  - `base + (9 * n + 1) + [0..n)`: `dist[v]`;
  - `base + (10 * n + 1) + [0..n)`: `inHead[v]` (immutable singly-linked incoming adjacency);
  - `base + (11 * n + 1) + [0..n)`: `inCur[v]` (monotonic incoming parent scan cursor);
  - `base + (12 * n + 1) + [0..n)`: `outHead[v]` (immutable singly-linked outgoing adjacency);
  - `base + (13 * n + 1) + k * mCap + [0..mCap)` for `k = 0..5`: edge arrays `src`, `dst`,
    `weight`, `active` (tombstone flag), `inNext`, `outNext`.
* Representation invariants (`ESBaseRegs`, `ESGraphInv`, `ESRepairInv`, `ESInv`, `ESQueueValid`)
  are `Prop`-valued structures with named fields so downstream execution proofs project fields
  directly without positional tuple unpacking.
* This module is imported privately by `EvenShiloach.Finalize` so internal register aliases and
  code blocks do not leak into the public umbrella API.

## References

* [E. W. Dijkstra, *A note on two problems in connexion with graphs*][Dijkstra1959]
* [Y. Shiloach and S. Even, *An On-Line Edge-Deletion Problem*][EvenShiloach1981]
* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network
  optimization algorithms*][FredmanTarjan1987]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*][CLRS2009]
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.PriorityQueue
open Cslib.DataStructure.PriorityQueue.WordRAM
open scoped Cslib.WordRAM

/-! ### Even–Shiloach WordRAM Register Map and Machine Code -/

/-- Embedding of the 42 `FibonacciHeap` registers into `Fin rES`. -/
abbrev fFib : Fin FibonacciHeap.rFib → Fin rES := Fin.castLE (by decide)

theorem fFib_injective : Function.Injective fFib := Fin.castLE_injective _

/-- Embedded `FibonacciHeap` capacity register (`n`). -/
abbrev fibN : Fin rES := fFib FibonacciHeap.nReg
/-- Embedded `FibonacciHeap` frontier register. -/
abbrev fibFrontier : Fin rES := fFib FibonacciHeap.frontierReg
/-- Embedded `FibonacciHeap` status-flag output register. -/
abbrev fibOutFlag : Fin rES := fFib FibonacciHeap.outFlag
/-- Embedded `FibonacciHeap` extracted-vertex output register. -/
abbrev fibOutV : Fin rES := fFib FibonacciHeap.outV
/-- Embedded `FibonacciHeap` extracted-key output register. -/
abbrev fibOutK : Fin rES := fFib FibonacciHeap.outK
/-- Persistent vertex-count register `n`. -/
abbrev esN : Fin rES := ⟨42, by decide⟩
/-- Persistent edge-capacity register `mCap`. -/
abbrev esMCap : Fin rES := ⟨43, by decide⟩
/-- Persistent distance-cap register `capD`. -/
abbrev esCapD : Fin rES := ⟨44, by decide⟩
/-- Persistent source-vertex register `source`. -/
abbrev esSrc : Fin rES := ⟨45, by decide⟩
/-- Persistent arena base-address register. -/
abbrev esBase : Fin rES := ⟨46, by decide⟩
/-- Arena frontier register (`base + evenShiloachSpace n mCap`). -/
abbrev esFrontier : Fin rES := ⟨47, by decide⟩
/-- Persistent constant-`0` register. -/
abbrev esZeroP : Fin rES := ⟨48, by decide⟩
/-- Persistent constant-`1` register. -/
abbrev esOneP : Fin rES := ⟨49, by decide⟩
/-- Base address register for `dist[0..n)`. -/
abbrev esDistBase : Fin rES := ⟨50, by decide⟩
/-- Base address register for `inHead[0..n)`. -/
abbrev esInHeadBase : Fin rES := ⟨51, by decide⟩
/-- Base address register for `inCur[0..n)`. -/
abbrev esInCurBase : Fin rES := ⟨52, by decide⟩
/-- Base address register for `outHead[0..n)`. -/
abbrev esOutHeadBase : Fin rES := ⟨53, by decide⟩
/-- Base address register for `src[0..mCap)`. -/
abbrev esSrcBase : Fin rES := ⟨54, by decide⟩
/-- Base address register for `dst[0..mCap)`. -/
abbrev esDstBase : Fin rES := ⟨55, by decide⟩
/-- Base address register for `weight[0..mCap)`. -/
abbrev esWtBase : Fin rES := ⟨56, by decide⟩
/-- Base address register for `active[0..mCap)`. -/
abbrev esActBase : Fin rES := ⟨57, by decide⟩
/-- Base address register for `inNext[0..mCap)`. -/
abbrev esInNextBase : Fin rES := ⟨58, by decide⟩
/-- Base address register for `outNext[0..mCap)`. -/
abbrev esOutNextBase : Fin rES := ⟨59, by decide⟩
/-- Persistent lock-phase flag register (`0` = unlocked, `1` = locked). -/
abbrev esLocked : Fin rES := ⟨60, by decide⟩
/-- Operation tag bit 2. -/
abbrev esTag2 : Fin rES := ⟨61, by decide⟩
/-- Operation tag bit 1. -/
abbrev esTag1 : Fin rES := ⟨62, by decide⟩
/-- Operation tag bit 0. -/
abbrev esTag0 : Fin rES := ⟨63, by decide⟩
/-- Operation operand register 0. -/
abbrev esArg0 : Fin rES := ⟨64, by decide⟩
/-- Operation operand register 1. -/
abbrev esArg1 : Fin rES := ⟨65, by decide⟩
/-- Operation operand register 2. -/
abbrev esArg2 : Fin rES := ⟨66, by decide⟩
/-- Operation operand register 3. -/
abbrev esArg3 : Fin rES := ⟨67, by decide⟩
/-- Primary output register. -/
abbrev esOut : Fin rES := ⟨68, by decide⟩
/-- Memory-clear cursor register for `SubroutineCode`. -/
abbrev esCur : Fin rES := ⟨69, by decide⟩
/-- Memory-clear zero register for `SubroutineCode`. -/
abbrev esZ : Fin rES := ⟨70, by decide⟩
/-- Memory-clear one register for `SubroutineCode`. -/
abbrev esO : Fin rES := ⟨71, by decide⟩
/-- Scratch register `t0`. -/
abbrev esT0 : Fin rES := ⟨72, by decide⟩
/-- Scratch register `t1`. -/
abbrev esT1 : Fin rES := ⟨73, by decide⟩
/-- Scratch register `t2`. -/
abbrev esT2 : Fin rES := ⟨74, by decide⟩
/-- Scratch register `t3`. -/
abbrev esT3 : Fin rES := ⟨75, by decide⟩
/-- Scratch register `t4`. -/
abbrev esT4 : Fin rES := ⟨76, by decide⟩
/-- Scratch register `t5`. -/
abbrev esT5 : Fin rES := ⟨77, by decide⟩
/-- Scratch register `t6`. -/
abbrev esT6 : Fin rES := ⟨78, by decide⟩
/-- Scratch register `t7`. -/
abbrev esT7 : Fin rES := ⟨79, by decide⟩

/-- Input/scratch register mask for `evenShiloachSubroutine`. -/
@[expose] def esInputReg (i : Fin rES) : Bool :=
  decide ((17 ≤ i.val ∧ i.val < 42) ∨ 61 ≤ i.val)

theorem esSet_regs_of_gt {x : Data rES} {r i : Fin rES} {v : ℕ}
    (hr : 61 ≤ r.val) (hi : esInputReg i = false) : (x.set r v).regs i = x.regs i :=
  Data.set_regs_of_ne (fun h => by
    subst h
    simp [esInputReg] at hi
    omega) _

attribute [local wram_arith] FibonacciHeap.space esOutCredit esQueueCredit

/-- Arena allocation span advancing `esFrontier` by `evenShiloachSpace n mCap`. -/
@[expose] def esAllocSpan : Code .exact rES := ram_exact[ esBase ← esFrontier;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esMCap;
    esFrontier ← esFrontier + esMCap; esFrontier ← esFrontier + esMCap;
    esFrontier ← esFrontier + esMCap; esFrontier ← esFrontier + esMCap;
    esFrontier ← esFrontier + esMCap; esT0 ← #1; esFrontier ← esFrontier + esT0 ]

/-- Fresh initialization routine setting persistent base registers and initializing the embedded
`FibonacciHeap`. -/
@[expose] def esInitSetup : Code .exact rES := ram_exact[ esZeroP ← #0; esOneP ← #1; esLocked ← #0;
    fibN ← esN; fibFrontier ← esBase; ⟪FibonacciHeap.code.toSubroutineCode.initFresh.rename fFib⟫;
    esDistBase ← fibFrontier; esInHeadBase ← esDistBase + esN; esInCurBase ← esInHeadBase + esN;
    esOutHeadBase ← esInCurBase + esN; esSrcBase ← esOutHeadBase + esN;
    esDstBase ← esSrcBase + esMCap; esWtBase ← esDstBase + esMCap; esActBase ← esWtBase + esMCap;
    esInNextBase ← esActBase + esMCap; esOutNextBase ← esInNextBase + esMCap ]

/-- `queryDist v`: read `dist[v]` directly into `esOut` (2 instructions inside body,
`Modifies ∅`). -/
@[expose] def esQueryDistCode : Code .exact rES :=
  ram_exact[ esT0 ← esDistBase + esArg0; esOut ← *esT0 ]

/-- `loadEdge eid src dst wt`: write edge fields and prepend `eid` to `inAdj[dst]` and
`outAdj[src]` in `O(1)` instructions. -/
@[expose] def esLoadEdgeCode : Code .exact rES := ram_exact[ esT0 ← esSrcBase + esArg0;
    *esT0 ← esArg1; esT0 ← esDstBase + esArg0; *esT0 ← esArg2; esT0 ← esWtBase + esArg0;
    *esT0 ← esArg3; esT0 ← esActBase + esArg0; *esT0 ← esOneP; esT1 ← esArg0 + esOneP;
    esT0 ← esInHeadBase + esArg2; esT2 ← *esT0; *esT0 ← esT1; esT0 ← esInNextBase + esArg0;
    *esT0 ← esT2; esT0 ← esOutHeadBase + esArg1; esT2 ← *esT0; *esT0 ← esT1;
    esT0 ← esOutNextBase + esArg0; *esT0 ← esT2 ]

/-- Single iteration of the incoming cursor scan for vertex `esT0`. -/
@[expose] def esScanBody : Code .exact rES := ram_exact[ esT4 ← esT3 - esOneP;
    esT1 ← esActBase + esT4; esT5 ← *esT1; if esT5 = esZeroP then [ esT1 ← esInNextBase + esT4;
    esT3 ← *esT1; esT1 ← esInCurBase + esT0; *esT1 ← esT3;
    if esZeroP < esT3 then [ esT7 ← esOneP ] else [ esT7 ← esZeroP ] ] else [ esT1 ← esSrcBase +
    esT4; esT5 ← *esT1; esT1 ← esDistBase + esT5; esT5 ← *esT1; esT1 ← esWtBase + esT4;
    esT6 ← *esT1; esT5 ← esT5 + esT6; if esT2 < esT5 then [ esT1 ← esInNextBase + esT4;
    esT3 ← *esT1; esT1 ← esInCurBase + esT0; *esT1 ← esT3;
    if esZeroP < esT3 then [ esT7 ← esOneP ] else [ esT7 ← esZeroP ] ] else [ esT7 ← esZeroP ] ] ]

/-- Inner scan loop of Even-Shiloach for vertex `esT0` at distance `esT2 = dist[esT0]`. -/
@[expose] def esScanInCurCode : Code .exact rES := ram_exact[ esT1 ← esInCurBase + esT0;
    esT3 ← *esT1; if esZeroP < esT3 then [ esT7 ← esOneP ] else [ esT7 ← esZeroP ];
    while esZeroP < esT7 do [ ⟪esScanBody⟫ ] ]

/-- Outgoing notification step for vertex `esT0` whose distance was just incremented by `1`. -/
@[expose] def esNotifyBody : Code .exact rES := ram_exact[ esT4 ← esT3 - esOneP;
    esT1 ← esActBase + esT4; esT5 ← *esT1; if esZeroP < esT5 then [ esT1 ← esDstBase + esT4;
    esT5 ← *esT1; if esT5 = esT0 then [ esT1 ← esZeroP ] else [ esT1 ← esInCurBase + esT5;
    esT6 ← *esT1; if esT6 = esT3 then [ esT1 ← esInNextBase + esT4; esT6 ← *esT1;
    esT1 ← esInCurBase + esT5; *esT1 ← esT6;
    if esT5 = esSrc then [ esT1 ← esZeroP ] else [ esT1 ← esDistBase + esT5; esT6 ← *esT1;
    esT7 ← esCapD + esOneP;
    if esT6 < esT7 then [ ⟪FibonacciHeap.code.callGetKey fFib esZeroP esOneP esT5⟫;
    esT7 ← fibOutFlag;
    if esT7 = esZeroP then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT5 esT6⟫ ] else
    [ esT1 ← esZeroP ] ] else [ esT1 ← esZeroP ] ] ] else [ esT1 ← esZeroP ] ] ] else [ esT1 ←
    esZeroP ]; esT1 ← esOutNextBase + esT4; esT3 ← *esT1 ]

/-- Outgoing adjacency notification loop for vertex `esT0`. -/
@[expose] def esNotifyOutCode : Code .exact rES :=
  ram_exact[ esT1 ← esOutHeadBase + esT0; esT3 ← *esT1; while esZeroP < esT3 do [ ⟪esNotifyBody⟫ ] ]

/-- Distance increment and incoming-cursor reset for an orphaned vertex `esT0`. -/
@[expose] def esRepairInc : Code .exact rES := ram_exact[ esT2 ← esT2 + esOneP;
    esT1 ← esDistBase + esT0; *esT1 ← esT2; esT1 ← esInHeadBase + esT0; esT3 ← *esT1;
    esT1 ← esInCurBase + esT0; *esT1 ← esT3; esT7 ← esCapD + esOneP ]

/-- Post-scan branch: if `esT3 = 0`, increment `dist[esT0]`, re-enqueue if `≤ capD`, and notify
outgoing neighbors. -/
@[expose] def esRepairBranch : Code .exact rES := ram_exact[ if esT3 = esZeroP then [ ⟪esRepairInc⟫;
    if esT2 < esT7 then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT0 esT2⟫ ] else [
    esT1 ← esZeroP ]; ⟪esNotifyOutCode⟫ ] else [ esT1 ← esZeroP ] ]

/-- Single iteration of the orphan-repair loop: `extractMin`, scan incoming cursor, and repair. -/
@[expose] def esRepairBody : Code .exact rES := ram_exact[ ⟪FibonacciHeap.code.callExtractMin fFib
    esOneP⟫; esT0 ← fibOutV; esT2 ← fibOutK; ⟪esScanInCurCode⟫; ⟪esRepairBranch⟫;
    ⟪FibonacciHeap.code.callIsEmpty fFib esZeroP⟫; esT7 ← fibOutFlag ]

/-- Main Even-Shiloach orphan-repair loop draining the embedded `FibonacciHeap`. -/
@[expose] def esRepairLoopCode : Code .exact rES := ram_exact[ ⟪FibonacciHeap.code.callIsEmpty fFib
    esZeroP⟫; esT7 ← fibOutFlag; while esT7 = esZeroP do [ ⟪esRepairBody⟫ ] ]

/-- Shared post-modification orphan check for `deleteEdge` and `increaseWeight`. -/
@[expose] def esMaybeRepairCode : Code .exact rES := ram_exact[ esT1 ← esDstBase + esArg0;
    esT0 ← *esT1; esT1 ← esInCurBase + esT0; esT2 ← *esT1; esT3 ← esArg0 + esOneP;
    if esT2 = esT3 then [ esT1 ← esInNextBase + esArg0; esT2 ← *esT1; esT1 ← esInCurBase + esT0;
    *esT1 ← esT2; if esT0 = esSrc then [ esT1 ← esZeroP ] else [ esT1 ← esDistBase + esT0;
    esT2 ← *esT1; esT3 ← esCapD + esOneP;
    if esT2 < esT3 then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT0 esT2⟫;
    ⟪esRepairLoopCode⟫ ] else [ esT1 ← esZeroP ] ] ] else [ esT1 ← esZeroP ] ]

/-- `deleteEdge eid`: tombstone edge `eid` and invoke `esMaybeRepairCode`. -/
@[expose] def esDeleteEdgeCode : Code .exact rES :=
  ram_exact[ esT1 ← esActBase + esArg0; *esT1 ← esZeroP; ⟪esMaybeRepairCode⟫ ]

/-- `increaseWeight eid newW`: overwrite `weight[eid]` and invoke `esMaybeRepairCode`. -/
@[expose] def esIncreaseWeightCode : Code .exact rES :=
  ram_exact[ esT1 ← esWtBase + esArg0; *esT1 ← esArg1; ⟪esMaybeRepairCode⟫ ]

/-- Per-vertex initialization body during `finalize` setting `dist[v] := capD + 1` and
`inCur[v] := inHead[v]`. -/
@[expose] def esFinInitBody : Code .exact rES := ram_exact[
    esT1 ← esDistBase + esT0; *esT1 ← esT2; esT1 ← esInHeadBase + esT0; esT3 ← *esT1;
    esT1 ← esInCurBase + esT0; *esT1 ← esT3; esT0 ← esT0 + esOneP ]

/-- Vertex initialization loop of `finalize`. -/
@[expose] def esFinInitLoop : Code .exact rES :=
  ram_exact[ esT2 ← esCapD + esOneP; esT0 ← esZeroP; while esT0 < esN do [ ⟪esFinInitBody⟫ ] ]

/-- Single edge-relaxation step in the Bellman–Ford rounds of `finalize`. -/
@[expose] def esFinRelaxBody : Code .exact rES := ram_exact[ esT1 ← esActBase + esT2; esT3 ← *esT1;
    if esZeroP < esT3 then [ esT1 ← esSrcBase + esT2; esT3 ← *esT1; esT1 ← esDistBase + esT3;
    esT3 ← *esT1; esT1 ← esWtBase + esT2; esT4 ← *esT1; esT3 ← esT3 + esT4;
    esT1 ← esDstBase + esT2; esT4 ← *esT1; esT1 ← esDistBase + esT4; esT5 ← *esT1;
    if esT3 < esT5 then [ *esT1 ← esT3 ] else [ esT1 ← esZeroP ] ] else [ esT1 ← esZeroP ];
    esT2 ← esT2 + esOneP ]

/-- One full pass relaxing all `mCap` edge slots during `finalize`. -/
@[expose] def esFinRelaxRound : Code .exact rES :=
  ram_exact[ esT2 ← esZeroP; while esT2 < esMCap do [ ⟪esFinRelaxBody⟫ ] ]

/-- Per-vertex incoming-cursor alignment body during `finalize`. -/
@[expose] def esFinAlignBody : Code .exact rES := ram_exact[ if esT0 = esSrc then [ esT1 ← esZeroP ]
    else [ esT1 ← esDistBase + esT0; esT2 ← *esT1; esT3 ← esCapD + esOneP;
    if esT2 < esT3 then [ ⟪esScanInCurCode⟫ ] else [ esT1 ← esZeroP ] ]; esT0 ← esT0 + esOneP ]

/-- Incoming-cursor alignment loop across all vertices during `finalize`. -/
@[expose] def esFinAlignLoop : Code .exact rES :=
  ram_exact[ esT0 ← esZeroP; while esT0 < esN do [ ⟪esFinAlignBody⟫ ] ]

/-- Full `finalize` routine: initialize distances, run `capD` relaxation rounds, align incoming
cursors, and set `esLocked ← 1`. -/
@[expose] def esFinalizeCode : Code .exact rES := ram_exact[
    ⟪esFinInitLoop⟫; esT1 ← esDistBase + esSrc; *esT1 ← esZeroP; esT0 ← esZeroP;
    while esT0 < esCapD do [ ⟪esFinRelaxRound⟫; esT0 ← esT0 + esOneP ];
    ⟪esFinAlignLoop⟫; esLocked ← esOneP ]

/-- Unified 3-bit-tag dispatcher for `DecrementalSSSPOp`: `(0,0,0)` = `queryDist`,
`(0,0,1)` = `loadEdge`, `(0,1,0)` = `finalize`, `(0,1,1)` = `deleteEdge`,
`(1,0,0)` = `increaseWeight`. -/
@[expose] def esDispatchCode : Code .exact rES := ram_exact[ if esTag2 = esZeroP then [ if esTag1 =
    esZeroP then [ if esTag0 = esZeroP then [ ⟪esQueryDistCode⟫ ] else [ ⟪esLoadEdgeCode⟫ ] ] else
    [ if esTag0 = esZeroP then [ ⟪esFinalizeCode⟫ ] else [ ⟪esDeleteEdgeCode⟫ ] ] ] else [
    ⟪esIncreaseWeightCode⟫ ] ]

/-! ### Even–Shiloach Concrete State Views, Invariants, and Potential -/

/-- Memory view of `dist[v]` for `v : Fin n`. -/
@[expose] def esDistOf (n base : ℕ) (x : Data rES) (v : Fin n) : ℕ :=
  x.mem (base + (9 * n + 1) + v.val)

/-- Memory view of `inHead[v]` for `v : Fin n`. -/
@[expose] def esInHeadOf (n base : ℕ) (x : Data rES) (v : Fin n) : ℕ :=
  x.mem (base + (10 * n + 1) + v.val)

/-- Memory view of `inCur[v]` for `v : Fin n`. -/
@[expose] def esInCurOf (n base : ℕ) (x : Data rES) (v : Fin n) : ℕ :=
  x.mem (base + (11 * n + 1) + v.val)

/-- Memory view of `outHead[v]` for `v : Fin n`. -/
@[expose] def esOutHeadOf (n base : ℕ) (x : Data rES) (v : Fin n) : ℕ :=
  x.mem (base + (12 * n + 1) + v.val)

/-- Memory view of `src[e]` for `e : Fin mCap`. -/
@[expose] def esSrcOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + e.val)

/-- Memory view of `dst[e]` for `e : Fin mCap`. -/
@[expose] def esDstOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + mCap + e.val)

/-- Memory view of `weight[e]` for `e : Fin mCap`. -/
@[expose] def esWtOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + 2 * mCap + e.val)

/-- Memory view of `active[e]` for `e : Fin mCap`. -/
@[expose] def esActOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + 3 * mCap + e.val)

/-- Memory view of `inNext[e]` for `e : Fin mCap`. -/
@[expose] def esInNextOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + 4 * mCap + e.val)

/-- Memory view of `outNext[e]` for `e : Fin mCap`. -/
@[expose] def esOutNextOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + 5 * mCap + e.val)

/-- Amortized integer potential for `EvenShiloach` (`0` while unlocked; sum of heap potential,
queued-vertex credit, vertex distance credit, outgoing-edge credit, and incoming-cursor credit
once locked). -/
@[expose] def evenShiloachPotential (n mCap capD base : ℕ) (x : Data rES) : ℕ :=
  if x.regs esLocked = 0 then 0
  else
    let qPot := (x.comap fFib).regs FibonacciHeap.szReg
    let vertPot := ∑ v : Fin n, (capD + 1 - esDistOf n base x v)
    let outPot := ∑ v : Fin n,
      (walkList (esOutNextOf n mCap base x) mCap (esOutHeadOf n base x v)).length *
        (capD + 1 - esDistOf n base x v)
    let inPot := ∑ v : Fin n,
      (2 * (walkList (esInNextOf n mCap base x) mCap (esInHeadOf n base x v)).length *
        (capD + 1 - esDistOf n base x v) +
       (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base x v)).length)
    FibonacciHeap.potential (x.comap fFib) + esQueueCredit n * qPot +
      esVertCredit n * vertPot + esOutCredit n * outPot + esInCredit * inPot

/-- Persistent register invariant for `EvenShiloach` registers `42..59`. -/
structure ESBaseRegs (n mCap capD : ℕ) (source : Fin n) (base : ℕ) (x : Data rES) : Prop where
  /-- `esN` holds `n`. -/
  regs_n : x.regs esN = n
  /-- `esMCap` holds `mCap`. -/
  regs_mCap : x.regs esMCap = mCap
  /-- `esCapD` holds `capD`. -/
  regs_capD : x.regs esCapD = capD
  /-- `esSrc` holds `source.val`. -/
  regs_src : x.regs esSrc = source.val
  /-- `esBase` holds `base`. -/
  regs_base : x.regs esBase = base
  /-- `esFrontier` holds `base + evenShiloachSpace n mCap`. -/
  regs_frontier : x.regs esFrontier = base + evenShiloachSpace n mCap
  /-- `esZeroP` holds `0`. -/
  regs_zeroP : x.regs esZeroP = 0
  /-- `esOneP` holds `1`. -/
  regs_oneP : x.regs esOneP = 1
  /-- `esDistBase` holds `base + (9 * n + 1)`. -/
  regs_distBase : x.regs esDistBase = base + (9 * n + 1)
  /-- `esInHeadBase` holds `base + (10 * n + 1)`. -/
  regs_inHeadBase : x.regs esInHeadBase = base + (10 * n + 1)
  /-- `esInCurBase` holds `base + (11 * n + 1)`. -/
  regs_inCurBase : x.regs esInCurBase = base + (11 * n + 1)
  /-- `esOutHeadBase` holds `base + (12 * n + 1)`. -/
  regs_outHeadBase : x.regs esOutHeadBase = base + (12 * n + 1)
  /-- `esSrcBase` holds `base + (13 * n + 1)`. -/
  regs_srcBase : x.regs esSrcBase = base + (13 * n + 1)
  /-- `esDstBase` holds `base + (13 * n + 1) + mCap`. -/
  regs_dstBase : x.regs esDstBase = base + (13 * n + 1) + mCap
  /-- `esWtBase` holds `base + (13 * n + 1) + 2 * mCap`. -/
  regs_wtBase : x.regs esWtBase = base + (13 * n + 1) + 2 * mCap
  /-- `esActBase` holds `base + (13 * n + 1) + 3 * mCap`. -/
  regs_actBase : x.regs esActBase = base + (13 * n + 1) + 3 * mCap
  /-- `esInNextBase` holds `base + (13 * n + 1) + 4 * mCap`. -/
  regs_inNextBase : x.regs esInNextBase = base + (13 * n + 1) + 4 * mCap
  /-- `esOutNextBase` holds `base + (13 * n + 1) + 5 * mCap`. -/
  regs_outNextBase : x.regs esOutNextBase = base + (13 * n + 1) + 5 * mCap

/-- Static graph/list structure shared between building, finalizing, and decremental phases:
every loaded handle `e` (active or tombstoned) belongs to exactly one `inList (dst e)` and
one `outList (src e)`, with valid endpoints and positive weights `≤ WMax`. -/
structure ESGraphInv (n mCap WMax base : ℕ) (s : DecrementalSSSPState n mCap)
    (loaded : Finset (Fin mCap)) (inLists outLists : Fin n → List (Fin mCap))
    (x : Data rES) : Prop where
  /-- Incoming adjacency lists are valid `IndList`s. -/
  in_ind : ∀ v : Fin n, IndList (esInNextOf n mCap base x) (esInHeadOf n base x v) (inLists v)
  /-- Outgoing adjacency lists are valid `IndList`s. -/
  out_ind : ∀ v : Fin n, IndList (esOutNextOf n mCap base x) (esOutHeadOf n base x v) (outLists v)
  /-- Incoming adjacency list membership matches `loaded` and `dst`. -/
  in_mem : ∀ (v : Fin n) (e : Fin mCap),
    e ∈ inLists v ↔ e ∈ loaded ∧ esDstOf n mCap base x e = v.val
  /-- Outgoing adjacency list membership matches `loaded` and `src`. -/
  out_mem : ∀ (v : Fin n) (e : Fin mCap),
    e ∈ outLists v ↔ e ∈ loaded ∧ esSrcOf n mCap base x e = v.val
  /-- Every loaded handle has valid endpoints and positive weight `≤ WMax`. -/
  loaded_bounds : ∀ e ∈ loaded, esSrcOf n mCap base x e < n ∧ esDstOf n mCap base x e < n ∧
    0 < esWtOf n mCap base x e ∧ esWtOf n mCap base x e ≤ WMax
  /-- Active handles match `s.edges` and absent handles have `active = 0`. -/
  edges_match : ∀ e : Fin mCap,
    match s.edges e with
    | some arc =>
        e ∈ loaded ∧ esActOf n mCap base x e = 1 ∧ esSrcOf n mCap base x e = arc.src.val ∧
        esDstOf n mCap base x e = arc.dst.val ∧ esWtOf n mCap base x e = arc.weight
    | none => esActOf n mCap base x e = 0

/-- Priority-queue validity predicate: every queued vertex `v` is non-source with key equal to
`dist v ≤ capD`. -/
structure ESQueueValid {n : ℕ} (source : Fin n) (capD : ℕ) (dist : Fin n → ℕ)
    (qState : IndexedMinPQ.State n) : Prop where
  /-- Queued vertices are distinct from the source. -/
  ne_source : ∀ v k, qState v = some k → v ≠ source
  /-- Queued key equals the current distance estimate. -/
  key_eq : ∀ v k, qState v = some k → k = dist v
  /-- Queued key does not exceed the distance cap `capD`. -/
  key_le : ∀ v k, qState v = some k → k ≤ capD

/-- Active orphan-repair invariant (also holds at quiescence with `qState = empty`,
`locked = true`): all distances are bounded by `capD + 1`, `dist[source] = 0`, triangle inequality
holds everywhere, every incoming cursor splits `inLists v = pre ++ suf` where `pre` contains only
tombstones or strictly non-tight edges, and every non-source vertex `v ∉ dom qState` with
`dist v ≤ capD` has a tight active incoming parent right at the head of `suf`. -/
structure ESRepairInv (n mCap capD base : ℕ) (s : DecrementalSSSPState n mCap)
    (inLists : Fin n → List (Fin mCap)) (qState : IndexedMinPQ.State n) (x : Data rES) : Prop where
  /-- Source vertex stays at distance `0`. -/
  dist_source : esDistOf n base x s.source = 0
  /-- Every vertex distance is capped at `capD + 1`. -/
  dist_le : ∀ v : Fin n, esDistOf n base x v ≤ capD + 1
  /-- Triangle inequality holds across all active edges. -/
  tri : ∀ (e : Fin mCap) (arc : WeightedArc n), s.edges e = some arc →
    esDistOf n base x arc.dst ≤ esDistOf n base x arc.src + arc.weight
  /-- Priority-queue entries are non-source vertices with keys equal to `dist v ≤ capD`. -/
  q_spec : ∀ v : Fin n, ∀ k : ℕ, qState v = some k →
    v ≠ s.source ∧ k = esDistOf n base x v ∧ k ≤ capD
  /-- Incoming scan-cursor split and tight-parent witness for non-queued vertices. -/
  cur_split : ∀ v : Fin n, ∃ pre suf : List (Fin mCap), inLists v = pre ++ suf ∧
    IndList (esInNextOf n mCap base x) (esInCurOf n base x v) suf ∧
    (∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base x v < esDistOf n base x arc.src + arc.weight) ∧
    (v ≠ s.source → qState v = none → esDistOf n base x v ≤ capD →
      ∃ e rest arc, suf = e :: rest ∧ s.edges e = some arc ∧
        esDistOf n base x arc.src + arc.weight = esDistOf n base x v)

/-- Full quiescent representation invariant for `EvenShiloach` at `(n, mCap, capD, WMax, w,
base)`. -/
structure ESInv (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s : DecrementalSSSPState n mCap) (x : Data rES) : Prop where
  /-- All register and memory values fit in `w`-bit words. -/
  bounded : x.Bounded w
  /-- Abstract source matches `source`. -/
  source_eq : s.source = source
  /-- Abstract distance cap matches `capD`. -/
  capD_eq : s.capD = capD
  /-- Persistent base registers hold the arena offsets and parameters. -/
  baseRegs : ESBaseRegs n mCap capD source base x
  /-- Embedded `FibonacciHeap` is valid and empty at quiescence. -/
  fibInv : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib)
  /-- Lock register mirrors `s.locked`. -/
  locked_eq : x.regs esLocked = if s.locked then 1 else 0
  /-- Witnessed loaded edge set, adjacency lists, and phase-specific invariants. -/
  graph_phase : ∃ (loaded : Finset (Fin mCap)) (inLists outLists : Fin n → List (Fin mCap)),
    ESGraphInv n mCap WMax base s loaded inLists outLists x ∧
    (s.locked = false →
      (∀ e ∈ loaded, (s.edges e).isSome) ∧ FibonacciHeap.potential (x.comap fFib) = 0) ∧
    (s.locked = true → ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)

private theorem sum_lists_length_le {n mCap : ℕ} {loaded : Finset (Fin mCap)}
    {lists : Fin n → List (Fin mCap)} {key : Fin mCap → ℕ} (hnodup : ∀ v, (lists v).Nodup)
    (hmem : ∀ v e, e ∈ lists v ↔ e ∈ loaded ∧ key e = v.val) :
    (∑ v : Fin n, (lists v).length) ≤ mCap := by
  have hcard : ∀ v : Fin n, (lists v).length = (loaded.filter fun e => key e = v.val).card :=
    fun v => by
      rw [← List.toFinset_card_of_nodup (hnodup v)]
      congr 1
      ext e
      simp only [List.mem_toFinset, Finset.mem_filter, hmem v e]
  simp_rw [hcard]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun v : Fin n => loaded.filter fun e => key e = v.val) := fun u _ v _ huv => by
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    intro e hu hv
    exact huv (Fin.ext (hu.right.symm.trans hv.right))
  rw [← Finset.card_biUnion hdisj]
  have hsub : (Finset.univ.biUnion fun v : Fin n => loaded.filter fun e => key e = v.val) ⊆
      loaded := by
    intro e he
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at he
    exact he.choose_spec.left
  exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_le_univ loaded)

theorem sum_inLists_length_le {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    (∑ v : Fin n, (inLists v).length) ≤ mCap :=
  sum_lists_length_le (fun v => (hG.in_ind v).nodup) hG.in_mem

theorem sum_outLists_length_le {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    (∑ v : Fin n, (outLists v).length) ≤ mCap :=
  sum_lists_length_le (fun v => (hG.out_ind v).nodup) hG.out_mem

/-! ### Reusable Memory-View Congruence Lemmas -/

section ViewCongr

variable {n mCap base : ℕ} {x y : Data rES}

theorem esDistOf_eq_of_mem (h : ∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) :
    esDistOf n base y = esDistOf n base x :=
  funext fun v => h _ (by omega)

theorem esInCurOf_eq_of_mem (h : ∀ a, base + (11 * n + 1) ≤ a → y.mem a = x.mem a) :
    esInCurOf n base y = esInCurOf n base x :=
  funext fun v => h _ (by omega)

theorem esInNextOf_eq_of_mem
    (h : ∀ a, base + (13 * n + 1) + 4 * mCap ≤ a → y.mem a = x.mem a) :
    esInNextOf n mCap base y = esInNextOf n mCap base x :=
  funext fun e => h _ (by omega)

theorem esOutNextOf_eq_of_mem
    (h : ∀ a, base + (13 * n + 1) + 5 * mCap ≤ a → y.mem a = x.mem a) :
    esOutNextOf n mCap base y = esOutNextOf n mCap base x :=
  funext fun e => h _ (by omega)

end ViewCongr

end Cslib.DataStructure.DynamicGraph
