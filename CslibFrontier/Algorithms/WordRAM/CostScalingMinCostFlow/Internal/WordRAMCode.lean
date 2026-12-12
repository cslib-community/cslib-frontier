/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Refine
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Scaling
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM registers, structured solver code, memory layout, and context invariants

Defines the 38-register bank, all structured `Code .standard 38` subroutines for the two-phase
Goldberg–Tarjan integer cost-scaling Word-RAM solver (`setupCode` through `solver`), the flat
workspace address map (`inCostAddr` .. `outAddr`), word-width fit lemmas, the persistent context
invariant `CtxInv`, the matrix representation `WorkRep`, and the specs for `setupCode`,
`zeroNOutCode`, and `infeasOutCode`.

## Implementation notes

* Registers `0 .. 8` are scratch registers reserved for `Signed.add`/`Signed.subtract`; registers
  `9 .. 22` hold fixed constants and workspace base pointers preserved by `CtxInv`; registers
  `23 .. 37` hold mutable phase and loop state.
* `WorkRep` asserts that the workspace `cap`, `scCost`, and `flow` arrays faithfully store an
  `N × N` network `M` (for either Phase I with `N = n + 1` or Phase II with `N = n`) and a
  pseudoflow `f`.
* `zeroNOutCode_spec` proves `outputList y.mem (y.regs outBase) = [1]`, keeping this internal
  module decoupled from `CostFlowInstance.answerWords`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.WordRAM
open Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

/-! ### Register allocation (38 registers) -/

/-- Constant `0` register. -/
abbrev cZero : Fin 38 := ⟨9, by decide⟩
/-- Constant `1` register. -/
abbrev cOne : Fin 38 := ⟨10, by decide⟩
/-- Constant `2` register. -/
abbrev cTwo : Fin 38 := ⟨11, by decide⟩
/-- Original vertex count `inst.n`. -/
abbrev rNOrig : Fin 38 := ⟨12, by decide⟩
/-- Base address of input signed cost matrix. -/
abbrev rInCost : Fin 38 := ⟨13, by decide⟩
/-- Base address of input signed balance vector. -/
abbrev rInBal : Fin 38 := ⟨14, by decide⟩
/-- Base address of workspace capacity matrix. -/
abbrev baseCap : Fin 38 := ⟨15, by decide⟩
/-- Base address of workspace scaled-cost matrix. -/
abbrev baseScCost : Fin 38 := ⟨16, by decide⟩
/-- Base address of workspace flow matrix. -/
abbrev baseFlow : Fin 38 := ⟨17, by decide⟩
/-- Base address of workspace signed excess vector. -/
abbrev baseEx : Fin 38 := ⟨18, by decide⟩
/-- Base address of workspace signed potential vector. -/
abbrev basePi : Fin 38 := ⟨19, by decide⟩
/-- Base address of workspace current-arc cursor vector. -/
abbrev baseCur : Fin 38 := ⟨20, by decide⟩
/-- Base address of workspace vertex-order array. -/
abbrev baseOrd : Fin 38 := ⟨21, by decide⟩
/-- Output-list header register (`22`) holding the address of the output list. -/
abbrev outBase : Fin 38 := ⟨22, by decide⟩
/-- Active phase vertex count (`n + 1` in Phase I, `n` in Phase II). -/
abbrev rN : Fin 38 := ⟨23, by decide⟩
/-- Twice the active phase vertex count (`2 * N`). -/
abbrev rTwoN : Fin 38 := ⟨24, by decide⟩
/-- Current cost-scaling parameter `ε`. -/
abbrev rEps : Fin 38 := ⟨25, by decide⟩
/-- Signed encoding `2 * ε` of the current scaling parameter. -/
abbrev rEpsEnc : Fin 38 := ⟨26, by decide⟩
/-- Current position `pos` in the topological vertex order `ord`. -/
abbrev rPos : Fin 38 := ⟨27, by decide⟩
/-- Active/outer vertex index `u`. -/
abbrev rU : Fin 38 := ⟨28, by decide⟩
/-- Neighbor/inner vertex index `v`. -/
abbrev rV : Fin 38 := ⟨29, by decide⟩
/-- Current residual-arc scan cursor `cur[u]`. -/
abbrev rCur : Fin 38 := ⟨30, by decide⟩
/-- Boolean flag register (relabel occurred / balance check / Phase-I saturation). -/
abbrev rRel : Fin 38 := ⟨31, by decide⟩
/-- Scratch register for excess / signed-flag values. -/
abbrev rEx : Fin 38 := ⟨32, by decide⟩
/-- Scratch register for residual capacity / matrix size `N * N`. -/
abbrev rRc : Fin 38 := ⟨33, by decide⟩
/-- Scratch register for push delta / positive excess magnitude / max cost. -/
abbrev rDelta : Fin 38 := ⟨34, by decide⟩
/-- Flat array / loop index register. -/
abbrev rIdx : Fin 38 := ⟨35, by decide⟩
/-- Primary computed memory address register. -/
abbrev rAddr : Fin 38 := ⟨36, by decide⟩
/-- Secondary address / loaded word scratch register. -/
abbrev rAddr2 : Fin 38 := ⟨37, by decide⟩

/-! ### Structured Word-RAM solver code (`Code .standard 38`) -/

/-- Initialize constants and workspace array base addresses from `Data.init inst.encode`. -/
@[expose] def setupCode : Code .standard 38 := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2;
  rNOrig ← *cOne;
  rIdx ← rNOrig * rNOrig;
  rInCost ← cTwo + rIdx;
  rInBal ← rInCost + rIdx;
  baseCap ← rInBal + rNOrig;
  rAddr ← rNOrig + cOne;
  rAddr2 ← rAddr * rAddr;
  baseScCost ← baseCap + rAddr2;
  baseFlow ← baseScCost + rAddr2;
  baseEx ← baseFlow + rAddr2;
  basePi ← baseEx + rAddr;
  baseCur ← basePi + rAddr;
  baseOrd ← baseCur + rAddr;
  outBase ← baseOrd + rAddr
]

/-- Emit the feasible empty-graph answer `[1]` when `inst.n = 0`. -/
@[expose] def zeroNOutCode : Code .standard 38 := ram[
  *outBase ← cOne;
  rAddr ← outBase + cOne;
  *rAddr ← cOne
]

/-- Emit the empty infeasibility answer `[]`. -/
@[expose] def infeasOutCode : Code .standard 38 := ram[
  *outBase ← cZero
]

/-- Inner loop body summing outgoing capacities `cap[u][v]` for vertex `u`. -/
@[expose] def rowCapBody : Code .standard 38 := ram[
  rAddr ← rU * rNOrig; rAddr ← rAddr + rV; rAddr ← cTwo + rAddr;
  rAddr2 ← *rAddr; rPos ← rPos + rAddr2;
  rV ← rV + cOne
]

/-- Inner loop body summing incoming capacities `cap[v][u]` for vertex `u`. -/
@[expose] def colCapBody : Code .standard 38 := ram[
  rAddr ← rV * rNOrig; rAddr ← rAddr + rU; rAddr ← cTwo + rAddr;
  rAddr2 ← *rAddr; rPos ← rPos + rAddr2;
  rV ← rV + cOne
]

/-- Decode `balance[u]` into magnitude `rEx` and sign bit `rCur` and zero the capacity sum. -/
@[expose] def balCheckPre : Code .standard 38 := ram[
  rAddr ← rInBal + rU; rAddr2 ← *rAddr;
  rEx ← rAddr2 / cTwo; rCur ← rAddr2 % cTwo;
  rPos ← cZero; rV ← cZero
]

/-- Check capacity bound and accumulate positive/negative balance totals for vertex `u`. -/
@[expose] def balCheckBranch : Code .standard 38 :=
  Code.branch (.eq rCur cZero)
    ((Code.loop (.lt rV rNOrig) rowCapBody).seq
      (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rDelta ← rDelta + rEx ])))
    ((Code.loop (.lt rV rNOrig) colCapBody).seq
      (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rRc ← rRc + rEx ])))

/-- Single-vertex iteration of the pre-Phase-I balance check loop. -/
@[expose] def balCheckBody : Code .standard 38 :=
  balCheckPre.seq (balCheckBranch.seq (ram[ rU ← rU + cOne ]))

/-- Initialize balance-check accumulators before scanning vertices `0 .. n - 1`. -/
@[expose] def balCheckInit : Code .standard 38 := ram[
  rRel ← cOne; rDelta ← cZero; rRc ← cZero; rU ← cZero
]

/-- Finalize `balanceCheck` by comparing total positive and negative balance magnitudes. -/
@[expose] def balCheckFin : Code .standard 38 :=
  Code.branch (.eq rDelta rRc) (ram[ rRel ← rRel ]) (ram[ rRel ← cZero ])

/-- Complete linear/quadratic balance feasibility pre-check (`balanceCheck inst`). -/
@[expose] def balCheckCode : Code .standard 38 :=
  balCheckInit.seq ((Code.loop (.lt rU rNOrig) balCheckBody).seq balCheckFin)

/-- Zero one entry across `baseCap`, `baseScCost`, and `baseFlow`. -/
@[expose] def phase1ZeroBody : Code .standard 38 := ram[
  rAddr ← baseCap + rIdx; *rAddr ← cZero;
  rAddr ← baseScCost + rIdx; *rAddr ← cZero;
  rAddr ← baseFlow + rIdx; *rAddr ← cZero;
  rIdx ← rIdx + cOne
]

/-- Copy one original capacity entry `(u, v)` into the `(n + 1) × (n + 1)` Phase-I matrix. -/
@[expose] def phase1CopyRowBody : Code .standard 38 := ram[
  rAddr ← rU * rNOrig; rAddr ← rAddr + rV; rAddr ← cTwo + rAddr;
  rAddr2 ← *rAddr;
  rAddr ← rU * rN; rAddr ← rAddr + rV; rAddr ← baseCap + rAddr;
  *rAddr ← rAddr2;
  rV ← rV + cOne
]

/-- Outer row loop copying original capacities into the Phase-I capacity matrix. -/
@[expose] def phase1CopyOuterBody : Code .standard 38 :=
  (ram[ rV ← cZero ]).seq
    ((Code.loop (.lt rV rNOrig) phase1CopyRowBody).seq (ram[ rU ← rU + cOne ]))

/-- Write the Phase-I artificial supply or demand arc for vertex `v`. -/
@[expose] def phase1ArtBody : Code .standard 38 := ram[
  rAddr ← rInBal + rV; rAddr2 ← *rAddr;
  rEx ← rAddr2 / cTwo;
  rCur ← rAddr2 % cTwo;
  if cZero < rEx then [
    if rCur = cZero then [
      rIdx ← rNOrig * rN; rIdx ← rIdx + rV;
      rAddr ← baseCap + rIdx; *rAddr ← rEx;
      rAddr ← baseScCost + rIdx; *rAddr ← rDelta
    ] else [
      rIdx ← rV * rN; rIdx ← rIdx + rNOrig;
      rAddr ← baseCap + rIdx; *rAddr ← rEx;
      rAddr ← baseScCost + rIdx; *rAddr ← rDelta
    ]
  ] else [ rEx ← rEx ];
  rV ← rV + cOne
]

/-- Set active dimensions `rN := n + 1`, `rTwoN := 2 * (n + 1)`, `rRc := (n + 1)²`. -/
@[expose] def phase1PrepInit : Code .standard 38 := ram[
  rN ← rNOrig + cOne; rTwoN ← rN + rN; rRc ← rN * rN; rIdx ← cZero
]

/-- Precompute the signed-encoded scaled artificial cost `-(n + 2)` in `rDelta`. -/
@[expose] def phase1ArtInit : Code .standard 38 := ram[
  rDelta ← rN + cOne; rDelta ← rDelta + rDelta; rDelta ← rDelta + cOne; rV ← cZero
]

/-- Build the `(n + 1)`-vertex Phase-I workspace (`phase1Network inst`) with zero flow. -/
@[expose] def phase1PrepCode : Code .standard 38 :=
  phase1PrepInit.seq
    ((Code.loop (.lt rIdx rRc) phase1ZeroBody).seq
      ((ram[ rU ← cZero ]).seq
        ((Code.loop (.lt rU rNOrig) phase1CopyOuterBody).seq
          (phase1ArtInit.seq (Code.loop (.lt rV rNOrig) phase1ArtBody)))))

/-- Initialize `baseEx[i] := 0`, `baseCur[i] := 0`, and `baseOrd[i] := i`. -/
@[expose] def satInitBody : Code .standard 38 := ram[
  rAddr ← baseEx + rIdx; *rAddr ← cZero;
  rAddr ← baseCur + rIdx; *rAddr ← cZero;
  rAddr ← baseOrd + rIdx; *rAddr ← rIdx;
  rIdx ← rIdx + cOne
]

/-- Compute signed reduced cost `scCost[u, v] + π[u] - π[v]` and sign bit `rEx` for `(u, v)`. -/
@[expose] def satCellCalc : Code .standard 38 := ram[
  rIdx ← rU * rN; rIdx ← rIdx + rV;
  rAddr ← baseScCost + rIdx; left ← *rAddr;
  rAddr ← basePi + rU; right ← *rAddr;
  ⟪Signed.add⟫;
  left ← result;
  rAddr ← basePi + rV; right ← *rAddr;
  ⟪Signed.subtract⟫;
  rEx ← result % cTwo
]

/-- Update `baseEx[rVtx]` by `op (baseEx[rVtx]) (Signed.encode rDelta)`. -/
@[expose] def exUpdateCode (rVtx : Fin 38) (op : Code .standard 38) : Code .standard 38 := ram[
  rAddr ← baseEx + rVtx; left ← *rAddr; right ← rDelta + rDelta;
  ⟪op⟫;
  *rAddr ← result
]

/-- Excess update for saturating a negative-reduced-cost non-loop arc `(u, v)`. -/
@[expose] def satCellNegEx : Code .standard 38 :=
  (exUpdateCode rU Signed.subtract).seq (exUpdateCode rV Signed.add)

/-- Set `flow[u, v] := cap[u, v]` and store `δ := cap[u, v] - flow[u, v]` in `rDelta`. -/
@[expose] def satCellNegPre : Code .standard 38 := ram[
  rAddr ← baseCap + rIdx; rRc ← *rAddr;
  rAddr ← baseFlow + rIdx; rDelta ← *rAddr;
  *rAddr ← rRc;
  rDelta ← rRc - rDelta
]

/-- Saturate negative-reduced-cost arc `(u, v)` to full capacity. -/
@[expose] def satCellNeg : Code .standard 38 :=
  satCellNegPre.seq (Code.branch (.eq rU rV) (ram[ rDelta ← rDelta ]) satCellNegEx)

/-- Excess update for zeroing a positive-reduced-cost non-loop arc `(u, v)`. -/
@[expose] def satCellPosEx : Code .standard 38 :=
  (exUpdateCode rU Signed.add).seq (exUpdateCode rV Signed.subtract)

/-- Set `flow[u, v] := 0` and store previous `flow[u, v]` in `rDelta`. -/
@[expose] def satCellPosPre : Code .standard 38 := ram[
  rAddr ← baseFlow + rIdx; rDelta ← *rAddr;
  *rAddr ← cZero
]

/-- Zero positive-reduced-cost arc `(u, v)`. -/
@[expose] def satCellPos : Code .standard 38 :=
  satCellPosPre.seq (Code.branch (.eq rU rV) (ram[ rDelta ← rDelta ]) satCellPosEx)

/-- Saturate or zero cell `(u, v)` according to the sign of its reduced cost. -/
@[expose] def satCellCode : Code .standard 38 :=
  satCellCalc.seq
    (Code.branch (.eq rEx cOne) satCellNeg
      (Code.branch (.lt cZero Signed.result) satCellPos (ram[ rEx ← rEx ])))

/-- Inner loop body for saturating row `rU`. -/
@[expose] def satRowBody : Code .standard 38 :=
  satCellCode.seq (ram[ rV ← rV + cOne ])

/-- Outer loop body for saturating all cells `(rU, rV)`. -/
@[expose] def satOuterBody : Code .standard 38 :=
  (ram[ rV ← cZero ]).seq ((Code.loop (.lt rV rN) satRowBody).seq (ram[ rU ← rU + cOne ]))

/-- Initialize phase arrays (`ex`, `cur`, `ord`) and saturate all negative-reduced-cost arcs. -/
@[expose] def saturateCode : Code .standard 38 :=
  (ram[ rIdx ← cZero ]).seq
    ((Code.loop (.lt rIdx rN) satInitBody).seq
      ((ram[ rU ← cZero ]).seq (Code.loop (.lt rU rN) satOuterBody)))

/-- Load residual capacity and admissibility flag for forward slot `rCur < N`. -/
@[expose] def loadSlotFwdCode : Code .standard 38 := ram[
  rV ← rCur;
  rIdx ← rU * rN; rIdx ← rIdx + rV;
  rAddr ← baseCap + rIdx; rRc ← *rAddr;
  rAddr ← baseFlow + rIdx; rAddr2 ← *rAddr;
  rRc ← rRc - rAddr2;
  if cZero < rRc then [
    rAddr ← baseScCost + rIdx; left ← *rAddr;
    rAddr ← basePi + rU; right ← *rAddr;
    ⟪Signed.add⟫;
    left ← result;
    rAddr ← basePi + rV; right ← *rAddr;
    ⟪Signed.subtract⟫;
    rEx ← result % cTwo
  ] else [ rEx ← cZero ]
]

/-- Load residual capacity and admissibility flag for backward slot `N ≤ rCur < 2 * N`. -/
@[expose] def loadSlotBwdCode : Code .standard 38 := ram[
  rV ← rCur - rN;
  rIdx ← rV * rN; rIdx ← rIdx + rU;
  rAddr ← baseFlow + rIdx; rRc ← *rAddr;
  if cZero < rRc then [
    rAddr ← basePi + rU; left ← *rAddr;
    rAddr ← baseScCost + rIdx; right ← *rAddr;
    ⟪Signed.subtract⟫;
    left ← result;
    rAddr ← basePi + rV; right ← *rAddr;
    ⟪Signed.subtract⟫;
    rEx ← result % cTwo
  ] else [ rEx ← cZero ]
]

/-- Load residual arc info (`rV`, `rIdx`, `rRc`, admissibility bit `rEx`) for slot `rCur`. -/
@[expose] def loadSlotCode : Code .standard 38 :=
  Code.branch (.lt rCur rN) loadSlotFwdCode loadSlotBwdCode

/-- Compute push amount `rAddr2 := min rDelta rRc`. -/
@[expose] def pushMinCode : Code .standard 38 :=
  Code.branch (.lt rDelta rRc) (ram[ rAddr2 ← rDelta ]) (ram[ rAddr2 ← rRc ])

/-- Load current flow cell at `baseFlow + rIdx` into `rEx`. -/
@[expose] def pushFlowLoadCode : Code .standard 38 := ram[
  rAddr ← baseFlow + rIdx; rEx ← *rAddr
]

/-- Add or subtract push delta `rAddr2` depending on forward/backward slot direction. -/
@[expose] def pushFlowDeltaCode : Code .standard 38 :=
  Code.branch (.lt rCur rN) (ram[ rEx ← rEx + rAddr2 ]) (ram[ rEx ← rEx - rAddr2 ])

/-- Store updated flow cell and updated excess at active vertex `u`. -/
@[expose] def pushFlowExUTail : Code .standard 38 := ram[
  *rAddr ← rEx;
  rDelta ← rDelta - rAddr2;
  rEx ← rDelta + rDelta;
  rAddr ← baseEx + rU; *rAddr ← rEx
]

/-- Load, adjust, and write back `flow` and `excess[u]`. -/
@[expose] def pushFlowExUBody : Code .standard 38 :=
  pushFlowLoadCode.seq (pushFlowDeltaCode.seq pushFlowExUTail)

/-- Compute push delta and update `flow` and `excess[u]`. -/
@[expose] def pushFlowExUCode : Code .standard 38 :=
  pushMinCode.seq pushFlowExUBody

/-- Increment `baseEx[v]` by `+rAddr2` via `Signed.add`. -/
@[expose] def pushExVCode : Code .standard 38 := ram[
  rAddr ← baseEx + rV; left ← *rAddr; right ← rAddr2 + rAddr2;
  ⟪Signed.add⟫;
  *rAddr ← result
]

/-- Advance `cur[u]` when the push saturated the residual arc (`rAddr2 = rRc`). -/
@[expose] def pushCurUpdateCode : Code .standard 38 :=
  Code.branch (.eq rAddr2 rRc)
    (ram[ rCur ← rCur + cOne; rAddr ← baseCur + rU; *rAddr ← rCur ])
    (ram[ rEx ← rEx ])

/-- Update destination excess `baseEx[v]` and advance `cur[u]` on saturation. -/
@[expose] def pushExVCurCode : Code .standard 38 :=
  pushExVCode.seq pushCurUpdateCode

/-- Complete admissible push step on `(u, rCur)`. -/
@[expose] def pushStepCode : Code .standard 38 :=
  pushFlowExUCode.seq pushExVCurCode

/-- Advance cursor `cur[u]` after inspecting an inadmissible slot. -/
@[expose] def advanceCurCode : Code .standard 38 := ram[
  rCur ← rCur + cOne;
  rAddr ← baseCur + rU; *rAddr ← rCur
]

/-- Relabel `π[u] := π[u] - ε`, reset `cur[u] := 0`, and set `rRel := 1`. -/
@[expose] def relabelStepCode : Code .standard 38 := ram[
  rAddr ← basePi + rU; left ← *rAddr; right ← rEpsEnc;
  ⟪Signed.subtract⟫;
  *rAddr ← result;
  rCur ← cZero;
  rAddr ← baseCur + rU; *rAddr ← cZero;
  rRel ← cOne
]

/-- Inspect slot `rCur` and either push along it or advance `cur[u]`. -/
@[expose] def dischargeSlotCode : Code .standard 38 :=
  loadSlotCode.seq (Code.branch (.eq rEx cOne) pushStepCode advanceCurCode)

/-- Single iteration of the active-vertex `discharge` loop (relabel at `2 * N`, else scan slot). -/
@[expose] def dischargeBody : Code .standard 38 :=
  Code.branch (.eq rCur rTwoN) relabelStepCode dischargeSlotCode

/-- Load `rCur := cur[u]`, decode positive excess magnitude into `rDelta`, and clear `rRel`. -/
@[expose] def dischargeInitCode : Code .standard 38 := ram[
  rRel ← cZero;
  rAddr ← baseCur + rU; rCur ← *rAddr;
  rAddr ← baseEx + rU; rEx ← *rAddr;
  rAddr2 ← rEx % cTwo;
  if rAddr2 = cZero then [ rDelta ← rEx / cTwo ] else [ rDelta ← cZero ]
]

/-- Discharge active vertex `rU` until its excess is nonpositive. -/
@[expose] def dischargeCode : Code .standard 38 :=
  dischargeInitCode.seq (Code.loop (.lt cZero rDelta) dischargeBody)

/-- Shift one element of `baseOrd` right by one position during move-to-front. -/
@[expose] def shiftOrderBody : Code .standard 38 := ram[
  rAddr2 ← rIdx - cOne;
  rAddr ← baseOrd + rAddr2; rEx ← *rAddr;
  rAddr ← baseOrd + rIdx; *rAddr ← rEx;
  rIdx ← rAddr2
]

/-- Perform move-to-front of `rU` from `rPos` to index `0` and reset `rPos := 1`. -/
@[expose] def shiftOrderCode : Code .standard 38 := ram[
  rIdx ← rPos;
  ⟪.loop (.lt cZero rIdx) shiftOrderBody⟫;
  *baseOrd ← rU;
  rPos ← cOne
]

/-- One outer iteration of relabel-to-front `refine(ε)`. -/
@[expose] def outerRefineBody : Code .standard 38 := ram[
  rAddr ← baseOrd + rPos; rU ← *rAddr;
  ⟪dischargeCode⟫;
  if rRel = cOne then [ ⟪shiftOrderCode⟫ ] else [ rPos ← rPos + cOne ]
]

/-- Structured standard-basis Word-RAM code for one `refine(ε)` relabel-to-front phase. -/
@[expose] def refineCode : Code .standard 38 := ram[
  ⟪saturateCode⟫;
  rPos ← cZero;
  ⟪.loop (.lt rPos rN) outerRefineBody⟫
]

/-- Zero potential `basePi[rIdx] := 0`. -/
@[expose] def zeroPiBody : Code .standard 38 := ram[
  rAddr ← basePi + rIdx; *rAddr ← cZero;
  rIdx ← rIdx + cOne
]

/-- Load magnitude `|scCost[rIdx]|` into `rEx`. -/
@[expose] def maxScCostLoad : Code .standard 38 := ram[
  rAddr ← baseScCost + rIdx; rAddr2 ← *rAddr;
  rEx ← rAddr2 / cTwo
]

/-- Update running maximum `rDelta := max rDelta rEx`. -/
@[expose] def maxScCostCmp : Code .standard 38 :=
  Code.branch (.lt rDelta rEx) (ram[ rDelta ← rEx ]) (ram[ rEx ← rEx ])

/-- Single step scanning the scaled-cost matrix to compute `maxScaledCost M`. -/
@[expose] def maxScCostBody : Code .standard 38 :=
  maxScCostLoad.seq (maxScCostCmp.seq (ram[ rIdx ← rIdx + cOne ]))

/-- Prepare flat scan bounds for `maxScaledCost M`. -/
@[expose] def initScaleMid : Code .standard 38 := ram[
  rRc ← rN * rN; rDelta ← cZero; rIdx ← cZero
]

/-- Initialize the power-of-two doubling loop for `initScale M`. -/
@[expose] def initScaleTail : Code .standard 38 := ram[
  rDelta ← rDelta + cOne; rEps ← cOne
]

/-- Zero potentials `π := 0` and compute `rEps := 2 ^ (maxScaledCost M).size`. -/
@[expose] def initScaleCode : Code .standard 38 :=
  (ram[ rIdx ← cZero ]).seq
    ((Code.loop (.lt rIdx rN) zeroPiBody).seq
      (initScaleMid.seq
        ((Code.loop (.lt rIdx rRc) maxScCostBody).seq
          (initScaleTail.seq (Code.loop (.lt rEps rDelta) (ram[ rEps ← rEps + rEps ]))))))

/-- Halve `rEps`, encode `rEpsEnc := 2 * rEps`, and execute `refineCode`. -/
@[expose] def costScaleBody : Code .standard 38 :=
  (ram[ rEps ← rEps / cTwo; rEpsEnc ← rEps + rEps ]).seq refineCode

/-- Complete cost-scaling engine: initialize scale and refine while `1 < rEps`. -/
@[expose] def costScaleCode : Code .standard 38 :=
  initScaleCode.seq (Code.loop (.lt cOne rEps) costScaleBody)

/-- Check Phase-I artificial-arc saturation for vertex `rV`. -/
@[expose] def phase1SatCheckBody : Code .standard 38 := ram[
  rIdx ← rNOrig * rN; rIdx ← rIdx + rV;
  rAddr ← baseFlow + rIdx; rEx ← *rAddr;
  rAddr ← baseCap + rIdx; rAddr2 ← *rAddr;
  if rEx = rAddr2 then [ rRel ← rRel ] else [ rRel ← cZero ];
  rIdx ← rV * rN; rIdx ← rIdx + rNOrig;
  rAddr ← baseFlow + rIdx; rEx ← *rAddr;
  rAddr ← baseCap + rIdx; rAddr2 ← *rAddr;
  if rEx = rAddr2 then [ rRel ← rRel ] else [ rRel ← cZero ];
  rV ← rV + cOne
]

/-- Verify whether all Phase-I artificial arcs are saturated (`rRel = 1` iff feasible). -/
@[expose] def phase1SatCheckCode : Code .standard 38 :=
  (ram[ rRel ← cOne; rV ← cZero ]).seq (Code.loop (.lt rV rNOrig) phase1SatCheckBody)

/-- Compact Phase-I flow cell `(u, v)` from stride `n + 1` to stride `n` and restore `cap`. -/
@[expose] def phase2CompactFlowPart : Code .standard 38 := ram[
  rIdx ← rU * rN; rIdx ← rIdx + rV;
  rAddr ← baseFlow + rIdx; rAddr2 ← *rAddr;
  rIdx ← rU * rNOrig; rIdx ← rIdx + rV;
  rAddr ← baseFlow + rIdx; *rAddr ← rAddr2;
  rAddr ← cTwo + rIdx; rAddr2 ← *rAddr;
  rAddr ← baseCap + rIdx; *rAddr ← rAddr2
]

/-- Scale input cost `inst.cost u v` by `n + 1` and store in `baseScCost`. -/
@[expose] def phase2ScaleCostPart : Code .standard 38 := ram[
  rAddr ← rInCost + rIdx; rAddr2 ← *rAddr;
  rEx ← rAddr2 / cTwo; rCur ← rAddr2 % cTwo;
  rEx ← rEx * rN; rEx ← rEx + rEx; rEx ← rEx + rCur;
  rAddr ← baseScCost + rIdx; *rAddr ← rEx;
  rV ← rV + cOne
]

/-- Inner loop body preparing cell `(u, v)` of the Phase-II workspace. -/
@[expose] def phase2CompactRowBody : Code .standard 38 :=
  phase2CompactFlowPart.seq phase2ScaleCostPart

/-- Outer row loop preparing the `n × n` Phase-II workspace. -/
@[expose] def phase2CompactOuterBody : Code .standard 38 :=
  (ram[ rV ← cZero ]).seq
    ((Code.loop (.lt rV rNOrig) phase2CompactRowBody).seq (ram[ rU ← rU + cOne ]))

/-- Switch active dimensions to `rN := n`, `rTwoN := 2 * n` for Phase II. -/
@[expose] def phase2PrepTail : Code .standard 38 := ram[
  rN ← rNOrig; rTwoN ← rN + rN
]

/-- Compact the feasible Phase-I flow and load `(n + 1)`-scaled Phase-II costs. -/
@[expose] def phase2PrepCode : Code .standard 38 :=
  (ram[ rU ← cZero ]).seq
    ((Code.loop (.lt rU rNOrig) phase2CompactOuterBody).seq phase2PrepTail)

/-- Copy one optimal flow word to the output buffer. -/
@[expose] def copyFlowOutBody : Code .standard 38 := ram[
  rAddr ← baseFlow + rIdx; rAddr2 ← *rAddr;
  rAddr ← outBase + cTwo; rAddr ← rAddr + rIdx;
  *rAddr ← rAddr2;
  rIdx ← rIdx + cOne
]

/-- Copy one signed-encoded potential word to the output buffer. -/
@[expose] def copyPiOutBody : Code .standard 38 := ram[
  rAddr ← basePi + rIdx; rAddr2 ← *rAddr;
  rAddr ← outBase + cTwo; rAddr ← rAddr + rRc; rAddr ← rAddr + rIdx;
  *rAddr ← rAddr2;
  rIdx ← rIdx + cOne
]

/-- Write output length header `1 + n² + n` and feasibility tag `1`. -/
@[expose] def writeOutHdr : Code .standard 38 := ram[
  rRc ← rNOrig * rNOrig;
  rAddr2 ← rRc + rNOrig; rAddr2 ← rAddr2 + cOne;
  *outBase ← rAddr2;
  rAddr ← outBase + cOne; *rAddr ← cOne;
  rIdx ← cZero
]

/-- Serialize the feasible optimal `(flow, π)` answer to `outBase`. -/
@[expose] def writeOutCode : Code .standard 38 :=
  writeOutHdr.seq
    ((Code.loop (.lt rIdx rRc) copyFlowOutBody).seq
      ((ram[ rIdx ← cZero ]).seq (Code.loop (.lt rIdx rNOrig) copyPiOutBody)))

/-- Main two-phase solver body for `0 < inst.n`. -/
@[expose] def solveNonZeroCode : Code .standard 38 := ram[
  ⟪balCheckCode⟫;
  if rRel = cOne then [
    ⟪phase1PrepCode⟫;
    ⟪costScaleCode⟫;
    ⟪phase1SatCheckCode⟫;
    if rRel = cOne then [
      ⟪phase2PrepCode⟫;
      ⟪costScaleCode⟫;
      ⟪writeOutCode⟫
    ] else [ ⟪infeasOutCode⟫ ]
  ] else [ ⟪infeasOutCode⟫ ]
]

/-- Structured standard-basis Word-RAM minimum-cost flow solver (Phase I + Phase II). -/
@[expose] def solver : Code .standard 38 :=
  setupCode.seq (Code.branch (.eq rNOrig cZero) zeroNOutCode solveNonZeroCode)

/-! ### Workspace address layout and disjointness -/

/-- Base address of the encoded input cost matrix. -/
@[expose] def inCostAddr (n : ℕ) : ℕ := 2 + n * n
/-- Base address of the encoded input balance vector. -/
@[expose] def inBalAddr (n : ℕ) : ℕ := 2 + 2 * n * n
/-- Base address of the workspace capacity array. -/
@[expose] def capAddr (n : ℕ) : ℕ := 2 + 2 * n * n + n
/-- Base address of the workspace scaled-cost array. -/
@[expose] def scCostAddr (n : ℕ) : ℕ := capAddr n + (n + 1) * (n + 1)
/-- Base address of the workspace flow array. -/
@[expose] def flowAddr (n : ℕ) : ℕ := scCostAddr n + (n + 1) * (n + 1)
/-- Base address of the workspace signed excess vector. -/
@[expose] def exAddr (n : ℕ) : ℕ := flowAddr n + (n + 1) * (n + 1)
/-- Base address of the workspace signed potential vector. -/
@[expose] def piAddr (n : ℕ) : ℕ := exAddr n + (n + 1)
/-- Base address of the workspace current-arc cursor vector. -/
@[expose] def curAddr (n : ℕ) : ℕ := piAddr n + (n + 1)
/-- Base address of the workspace topological order array. -/
@[expose] def ordAddr (n : ℕ) : ℕ := curAddr n + (n + 1)
/-- Base address of the output list buffer. -/
@[expose] def outAddr (n : ℕ) : ℕ := ordAddr n + (n + 1)

attribute [local wram_arith]
  inCostAddr inBalAddr capAddr scCostAddr flowAddr exAddr piAddr curAddr ordAddr outAddr

theorem capAddr_le_scCost (n : ℕ) : capAddr n ≤ scCostAddr n := by wram_omega
theorem capAddr_le_flow (n : ℕ) : capAddr n ≤ flowAddr n := by wram_omega
theorem capAddr_le_ex (n : ℕ) : capAddr n ≤ exAddr n := by wram_omega
theorem capAddr_le_pi (n : ℕ) : capAddr n ≤ piAddr n := by wram_omega
theorem capAddr_le_cur (n : ℕ) : capAddr n ≤ curAddr n := by wram_omega
theorem capAddr_le_ord (n : ℕ) : capAddr n ≤ ordAddr n := by wram_omega
theorem capAddr_le_outAddr (n : ℕ) : capAddr n ≤ outAddr n := by wram_omega

theorem cap_ne_scCost {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    capAddr n + a ≠ scCostAddr n + b := by wram_omega
theorem cap_ne_flow {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    capAddr n + a ≠ flowAddr n + b := by wram_omega
theorem scCost_ne_flow {n a b : ℕ} (ha : a < (n + 1) * (n + 1)) :
    scCostAddr n + a ≠ flowAddr n + b := by wram_omega
theorem ex_ne_cur {n a b : ℕ} (ha : a < n + 1) :
    exAddr n + a ≠ curAddr n + b := by wram_omega
theorem ex_ne_ord {n a b : ℕ} (ha : a < n + 1) :
    exAddr n + a ≠ ordAddr n + b := by wram_omega
theorem cur_ne_ord {n a b : ℕ} (ha : a < n + 1) :
    curAddr n + a ≠ ordAddr n + b := by wram_omega

theorem flatMap_finRange_length {α : Type*} (n : ℕ) (f : Fin n → Fin n → α) :
    ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => f u v).length = n * n := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

/-! ### Initial memory readout and word-size fit lemmas -/

section InitMemAndFits

private theorem init_mem_n (inst : CostFlowInstance) :
    (Data.init inst.encode : Data 38).mem 1 = inst.n := rfl

private theorem init_mem_encode_tail (inst : CostFlowInstance) (k : ℕ) :
    (Data.init inst.encode : Data 38).mem (2 + k) =
      ((((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
          inst.cap a b) ++
        ((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
          Signed.encode (inst.cost a b))) ++
        ((List.finRange inst.n).map fun v => Signed.encode (inst.balance v)))[k]?.getD 0 := by
  have h2k : 2 + k = (1 + k) + 1 := by omega
  have h1k : 1 + k = k + 1 := by omega
  have h1 : (Data.init inst.encode : Data 38).mem (2 + k) = inst.encode.getD (1 + k) 0 := by
    rw [h2k]
    exact Data.init_mem_succ inst.encode _
  rw [h1, CostFlowInstance.encode, List.getD_eq_getElem?_getD, h1k, List.getElem?_cons_succ]

private theorem init_mem_cap (inst : CostFlowInstance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (2 + (u.val * inst.n + v.val)) = inst.cap u v := by
  rw [init_mem_encode_tail]
  set capL := (List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
    inst.cap a b
  have hcapLen : capL.length = inst.n * inst.n := flatMap_finRange_length _ _
  have hlt1 : u.val * inst.n + v.val < capL.length :=
    hcapLen.symm ▸ List.mul_add_lt_sq u.isLt v.isLt
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left hlt1, List.getElem?_eq_getElem hlt1, Option.getD_some]
  exact List.getElem_flatMap_finRange inst.cap u v hlt1

private theorem init_mem_cost (inst : CostFlowInstance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (inCostAddr inst.n + (u.val * inst.n + v.val)) =
      Signed.encode (inst.cost u v) := by
  have haddr : inCostAddr inst.n + (u.val * inst.n + v.val) =
      2 + (inst.n * inst.n + (u.val * inst.n + v.val)) := by
    unfold inCostAddr
    omega
  rw [haddr, init_mem_encode_tail]
  set capL := (List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
    inst.cap a b
  set costL := (List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
    Signed.encode (inst.cost a b)
  have hcapLen : capL.length = inst.n * inst.n := flatMap_finRange_length _ _
  have hcostLen : costL.length = inst.n * inst.n := flatMap_finRange_length _ _
  have hlt2 : u.val * inst.n + v.val < costL.length :=
    hcostLen.symm ▸ List.mul_add_lt_sq u.isLt v.isLt
  rw [List.getElem?_append_left (by simp only [List.length_append, hcapLen, hcostLen]; omega),
    List.getElem?_append_right (by omega), hcapLen, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hlt2, Option.getD_some]
  exact List.getElem_flatMap_finRange (fun a b => Signed.encode (inst.cost a b)) u v hlt2

private theorem init_mem_bal (inst : CostFlowInstance) (v : Fin inst.n) :
    (Data.init inst.encode : Data 38).mem (inBalAddr inst.n + v.val) =
      Signed.encode (inst.balance v) := by
  have haddr : inBalAddr inst.n + v.val = 2 + (2 * inst.n * inst.n + v.val) := by
    unfold inBalAddr
    omega
  rw [haddr, init_mem_encode_tail]
  have h12Len : (((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
      inst.cap a b) ++ ((List.finRange inst.n).flatMap fun a => (List.finRange inst.n).map fun b =>
      Signed.encode (inst.cost a b))).length = 2 * inst.n * inst.n := by
    rw [List.length_append, flatMap_finRange_length, flatMap_finRange_length]
    ring
  rw [List.getElem?_append_right (by omega), h12Len, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [v.isLt]), List.getElem_finRange]
  rfl

private theorem wordBound_ge_addr (inst : CostFlowInstance) :
    16 * (inst.n + 1) ^ 2 + 32 ≤ inst.wordBound := by
  unfold CostFlowInstance.wordBound
  have h1 : 16 * (inst.n + 1) ^ 2 * 1 ≤ 16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end InitMemAndFits

section FitsLemmas

variable {inst : CostFlowInstance} {w : ℕ}

theorem fits_addr (hw : Fits w inst.wordBound) {a : ℕ} (ha : a ≤ 16 * (inst.n + 1) ^ 2 + 32) :
    Fits w a :=
  hw.of_le (ha.trans (wordBound_ge_addr inst))

private theorem width_ge_six (hw : Fits w inst.wordBound) : 6 ≤ w := by
  have h32 : 32 < 2 ^ w := hw.of_le (by unfold CostFlowInstance.wordBound; omega)
  by_contra hlt
  have hpow : 2 ^ w ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem signed_fits_of_eight_mul (hw : Fits w inst.wordBound) {z : ℤ}
    (hz : 8 * (z.natAbs + 1) ≤ inst.wordBound) : GenericRAM.Signed.Fits (w - 2) z := by
  have hw6 := width_ge_six hw
  have hpow : 2 ^ w = 8 * 2 ^ (w - 2 - 1) := by
    have heq : w = (w - 2 - 1) + 3 := by omega
    conv_lhs => rw [heq, pow_add]
    ring
  have hlt8 : 8 * (z.natAbs + 1) < 2 ^ w := hw.of_le hz
  have habs_lt : z.natAbs < 2 ^ (w - 2 - 1) := by omega
  have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ (w - 2 - 1) := by positivity
  have hnat : GenericRAM.Signed.Fits (w - 2) ((z.natAbs : ℕ) : ℤ) :=
    ⟨by omega, by omega, by exact_mod_cast habs_lt⟩
  exact hnat.of_natAbs_le (by simp)

theorem signed_fits_cost_bound (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {z : ℤ}
    (hz : z.natAbs ≤ (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1)) :
    GenericRAM.Signed.Fits (w - 2) z := by
  refine signed_fits_of_eight_mul hw ?_
  unfold CostFlowInstance.wordBound
  have hA : 12 * inst.n + 14 ≤ 24 * inst.n + 2 := by omega
  have hB : (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) ≤
      (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 1) := by gcongr
  have hC : (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 1) + 1 ≤
      (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) := by nlinarith only []
  have hD : 8 * (z.natAbs + 1) ≤
      8 * ((24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2)) :=
    Nat.mul_le_mul_left 8 (by omega)
  have hE : 8 * ((24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2)) =
      8 * (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) := by ring
  omega

theorem signed_fits_ex_bound (hw : Fits w inst.wordBound) {z : ℤ}
    (hz : z.natAbs ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    GenericRAM.Signed.Fits (w - 2) z := by
  refine signed_fits_of_eight_mul hw ?_
  unfold CostFlowInstance.wordBound
  have h1 : 1 ≤ (inst.n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have h2 : 8 * (2 * (inst.n + 1) ^ 2 * inst.maxCap + 1) ≤
      16 * (inst.n + 1) ^ 2 * (inst.maxCap + 2) := by nlinarith only [h1]
  omega

theorem fits_val_of_ex_bound (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ 4 * (inst.n + 1) ^ 2 * inst.maxCap + 2) : Fits w k := by
  refine hw.of_le ?_
  unfold CostFlowInstance.wordBound
  have h1 : 1 ≤ (inst.n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  nlinarith only [hk, h1]

theorem fits_val_of_cost_bound (hw : Fits w inst.wordBound) (hn : 0 < inst.n) {k : ℕ}
    (hk : k ≤ 2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) + 2) :
    Fits w k := by
  refine hw.of_le ?_
  unfold CostFlowInstance.wordBound
  have hA : 2 * (12 * inst.n + 14) ≤ 8 * (24 * inst.n + 2) := by omega
  have hB : 2 * (12 * inst.n + 14) * (inst.n + 2) * (inst.maxAbsCost + 1) ≤
      8 * (24 * inst.n + 2) * (inst.n + 2) * (inst.maxAbsCost + 2) := by
    gcongr
    omega
  omega

theorem exec_signedAdd_w (hw : Fits w inst.wordBound) {a b : ℤ}
    (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x : Data 38) (hxa : x.regs Signed.left = Signed.encode a)
    (hxb : x.regs Signed.right = Signed.encode b) :
    ∃ y, ExecWithin w Signed.add x y 15 ∧
      y.regs Signed.result = Signed.encode (a + b) ∧ Signed.Frame x y := by
  have hw6 := width_ge_six hw
  have hw_eq : (w - 2) + 2 = w := by omega
  obtain ⟨y, hy_ex, hy_res, hy_fr⟩ := Signed.exec_add ha hb x hxa hxb
  rw [hw_eq] at hy_ex
  exact ⟨y, hy_ex, hy_res, hy_fr⟩

theorem exec_signedSub_w (hw : Fits w inst.wordBound) {a b : ℤ}
    (ha : GenericRAM.Signed.Fits (w - 2) a) (hb : GenericRAM.Signed.Fits (w - 2) b)
    (x : Data 38) (hxa : x.regs Signed.left = Signed.encode a)
    (hxb : x.regs Signed.right = Signed.encode b) :
    ∃ y, ExecWithin w Signed.subtract x y 17 ∧
      y.regs Signed.result = Signed.encode (a - b) ∧ Signed.Frame x y := by
  have hw6 := width_ge_six hw
  have hw_eq : (w - 2) + 2 = w := by omega
  obtain ⟨y, hy_ex, hy_res, hy_fr⟩ := Signed.exec_subtract ha hb x hxa hxb
  rw [hw_eq] at hy_ex
  exact ⟨y, hy_ex, hy_res, hy_fr⟩

theorem fits_addr_of_le_2n (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ 2 * inst.n + 2) :
    Fits w k :=
  fits_addr hw (by nlinarith only [hk])

theorem fits_addr_of_le_sq (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w k :=
  fits_addr hw (by nlinarith only [hk])

theorem fits_capAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (capAddr inst.n + k) :=
  fits_addr hw (by unfold capAddr; nlinarith only [hk])

theorem fits_scCostAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (scCostAddr inst.n + k) :=
  fits_addr hw (by unfold scCostAddr capAddr; nlinarith only [hk])

theorem fits_flowAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ (inst.n + 1) * (inst.n + 1)) : Fits w (flowAddr inst.n + k) :=
  fits_addr hw (by unfold flowAddr scCostAddr capAddr; nlinarith only [hk])

theorem fits_exAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (exAddr inst.n + k) :=
  fits_addr hw (by unfold exAddr flowAddr scCostAddr capAddr; nlinarith only [hk])

theorem fits_piAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (piAddr inst.n + k) :=
  fits_addr hw (by unfold piAddr exAddr flowAddr scCostAddr capAddr; nlinarith only [hk])

theorem fits_curAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (curAddr inst.n + k) :=
  fits_addr hw (by unfold curAddr piAddr exAddr flowAddr scCostAddr capAddr; nlinarith only [hk])

theorem fits_ordAddr_add (hw : Fits w inst.wordBound) {k : ℕ} (hk : k ≤ inst.n + 1) :
    Fits w (ordAddr inst.n + k) :=
  fits_addr hw (by
    unfold ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr
    nlinarith only [hk])

theorem fits_outAddr_add (hw : Fits w inst.wordBound) {k : ℕ}
    (hk : k ≤ inst.n * inst.n + inst.n + 4) : Fits w (outAddr inst.n + k) :=
  fits_addr hw (by
    unfold outAddr ordAddr curAddr piAddr exAddr flowAddr scCostAddr capAddr
    nlinarith only [hk])

end FitsLemmas

/-! ### Persistent context invariant `CtxInv`, `WorkRep`, and basic code specs -/

/-- Persistent register and read-only input-memory invariant maintained after `setupCode`. -/
structure CtxInv (inst : CostFlowInstance) (x : Data 38) : Prop where
  /-- Constant register `cZero` holds `0`. -/
  hcZero : x.regs cZero = 0
  /-- Constant register `cOne` holds `1`. -/
  hcOne : x.regs cOne = 1
  /-- Constant register `cTwo` holds `2`. -/
  hcTwo : x.regs cTwo = 2
  /-- `rNOrig` holds `inst.n`. -/
  hrNOrig : x.regs rNOrig = inst.n
  /-- `rInCost` holds `inCostAddr inst.n`. -/
  hrInCost : x.regs rInCost = inCostAddr inst.n
  /-- `rInBal` holds `inBalAddr inst.n`. -/
  hrInBal : x.regs rInBal = inBalAddr inst.n
  /-- `baseCap` holds `capAddr inst.n`. -/
  hbaseCap : x.regs baseCap = capAddr inst.n
  /-- `baseScCost` holds `scCostAddr inst.n`. -/
  hbaseScCost : x.regs baseScCost = scCostAddr inst.n
  /-- `baseFlow` holds `flowAddr inst.n`. -/
  hbaseFlow : x.regs baseFlow = flowAddr inst.n
  /-- `baseEx` holds `exAddr inst.n`. -/
  hbaseEx : x.regs baseEx = exAddr inst.n
  /-- `basePi` holds `piAddr inst.n`. -/
  hbasePi : x.regs basePi = piAddr inst.n
  /-- `baseCur` holds `curAddr inst.n`. -/
  hbaseCur : x.regs baseCur = curAddr inst.n
  /-- `baseOrd` holds `ordAddr inst.n`. -/
  hbaseOrd : x.regs baseOrd = ordAddr inst.n
  /-- `outBase` holds `outAddr inst.n`. -/
  houtBase : x.regs outBase = outAddr inst.n
  /-- Read-only input memory below `capAddr inst.n` agrees with `Data.init inst.encode`. -/
  mem_input : ∀ a < capAddr inst.n, x.mem a = (Data.init inst.encode : Data 38).mem a

theorem reg_ne_of_le_22 {i r : Fin 38} (hi : i.val ≤ 22) (hr : 23 ≤ r.val) : i ≠ r := by
  intro h
  rw [h] at hi
  omega

theorem reg_ne_of_ge_9 {i r : Fin 38} (hi : 9 ≤ i.val) (hr : r.val < 9) : i ≠ r := by
  intro h
  rw [h] at hi
  omega

theorem CtxInv.of_regs_mem {inst : CostFlowInstance} {x y : Data 38} (hx : CtxInv inst x)
    (hr : ∀ i : Fin 38, 9 ≤ i.val → i.val ≤ 22 → y.regs i = x.regs i)
    (hm : ∀ a < capAddr inst.n, y.mem a = x.mem a) : CtxInv inst y where
  hcZero := (hr cZero (by decide) (by decide)).trans hx.hcZero
  hcOne := (hr cOne (by decide) (by decide)).trans hx.hcOne
  hcTwo := (hr cTwo (by decide) (by decide)).trans hx.hcTwo
  hrNOrig := (hr rNOrig (by decide) (by decide)).trans hx.hrNOrig
  hrInCost := (hr rInCost (by decide) (by decide)).trans hx.hrInCost
  hrInBal := (hr rInBal (by decide) (by decide)).trans hx.hrInBal
  hbaseCap := (hr baseCap (by decide) (by decide)).trans hx.hbaseCap
  hbaseScCost := (hr baseScCost (by decide) (by decide)).trans hx.hbaseScCost
  hbaseFlow := (hr baseFlow (by decide) (by decide)).trans hx.hbaseFlow
  hbaseEx := (hr baseEx (by decide) (by decide)).trans hx.hbaseEx
  hbasePi := (hr basePi (by decide) (by decide)).trans hx.hbasePi
  hbaseCur := (hr baseCur (by decide) (by decide)).trans hx.hbaseCur
  hbaseOrd := (hr baseOrd (by decide) (by decide)).trans hx.hbaseOrd
  houtBase := (hr outBase (by decide) (by decide)).trans hx.houtBase
  mem_input a ha := (hm a ha).trans (hx.mem_input a ha)

theorem CtxInv.set {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    {r : Fin 38} (hr : r.val < 9 ∨ 23 ≤ r.val) (v : ℕ) : CtxInv inst (x.set r v) :=
  hx.of_regs_mem (fun i hi1 hi2 => by
    have hne : i ≠ r := fun heq => by
      rw [heq] at hi1 hi2
      omega
    simp [Data.set, Function.update_of_ne hne]) (fun _ _ => rfl)

theorem CtxInv.write_ge {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    {a : ℕ} (ha : capAddr inst.n ≤ a) (v : ℕ) : CtxInv inst (x.write a v) :=
  hx.of_regs_mem (fun _ _ _ => rfl) fun b hb => Data.write_mem_of_ne (by omega) _

theorem CtxInv.of_delimit {inst : CostFlowInstance} {x y : Data 38} (hx : CtxInv inst x)
    (hfr : Signed.Frame x y) : CtxInv inst y :=
  hx.of_regs_mem (fun i hi1 _ => hfr.2 i (Or.inr hi1)) fun a _ => congrFun hfr.1 a

theorem CtxInv.mem_cap {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (u v : Fin inst.n) : x.mem (2 + (u.val * inst.n + v.val)) = inst.cap u v := by
  have hlt : u.val * inst.n + v.val < inst.n * inst.n := List.mul_add_lt_sq u.isLt v.isLt
  have h2 : 2 * inst.n * inst.n = inst.n * inst.n + inst.n * inst.n := by ring
  rw [hx.mem_input _ (by unfold capAddr; omega)]
  exact init_mem_cap inst u v

theorem CtxInv.mem_cost {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (u v : Fin inst.n) :
    x.mem (inCostAddr inst.n + (u.val * inst.n + v.val)) = Signed.encode (inst.cost u v) := by
  have hlt : u.val * inst.n + v.val < inst.n * inst.n := List.mul_add_lt_sq u.isLt v.isLt
  have h2 : 2 * inst.n * inst.n = inst.n * inst.n + inst.n * inst.n := by ring
  rw [hx.mem_input _ (by wram_omega)]
  exact init_mem_cost inst u v

theorem CtxInv.mem_bal {inst : CostFlowInstance} {x : Data 38} (hx : CtxInv inst x)
    (v : Fin inst.n) : x.mem (inBalAddr inst.n + v.val) = Signed.encode (inst.balance v) := by
  rw [hx.mem_input _ (by wram_omega [v.isLt])]
  exact init_mem_bal inst v

/-- Workspace arrays `baseCap`, `baseScCost`, `baseFlow` represent `M : CostNetwork (Fin N) ℤ`
(with scaled costs `scaledNetwork M`) and pseudoflow `f`. -/
structure WorkRep (n N : ℕ) (M : CostNetwork (Fin N) ℤ) (f : Pseudoflow M)
    (mem : ℕ → ℕ) : Prop where
  /-- Capacity matrix stored row-major at `capAddr n`. -/
  hcap : ∀ u v : Fin N, mem (capAddr n + (u.val * N + v.val)) = M.cap u v
  /-- Signed-encoded scaled cost matrix stored row-major at `scCostAddr n`. -/
  hcost : ∀ u v : Fin N,
    mem (scCostAddr n + (u.val * N + v.val)) = Signed.encode ((scaledNetwork M).cost u v)
  /-- Pseudoflow matrix stored row-major at `flowAddr n`. -/
  hflow : ∀ u v : Fin N, mem (flowAddr n + (u.val * N + v.val)) = f.toFun u v

theorem WorkRep.of_agree_lt_ex {n N : ℕ} {M : CostNetwork (Fin N) ℤ} {f : Pseudoflow M}
    {m m' : ℕ → ℕ} (hrep : WorkRep n N M f m) (hN : N ≤ n + 1)
    (hlt : ∀ a < exAddr n, m' a = m a) : WorkRep n N M f m' := by
  have hsq : N * N ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hN hN
  refine ⟨fun u v => ?_, fun u v => ?_, fun u v => ?_⟩
  · have hlt_uv := List.mul_add_lt_sq u.isLt v.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hcap u v
  · have hlt_uv := List.mul_add_lt_sq u.isLt v.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hcost u v
  · have hlt_uv := List.mul_add_lt_sq u.isLt v.isLt
    rw [hlt _ (by wram_omega)]
    exact hrep.hflow u v

theorem exec_loop_count_zero (w : ℕ) {rLim : Fin 38} {bound : ℕ}
    (body : Code .standard 38) (rIdx : Fin 38) (stepB : ℕ)
    (P : ℕ → Data 38 → Prop)
    (hlim : ∀ s k, P k s → s.regs rLim = bound)
    (hstep : ∀ k (s : Data 38), k < bound → s.regs rIdx = k → P k s →
      ∃ s', ExecWithin w body s s' stepB ∧ P (k + 1) s' ∧ s'.regs rIdx = k + 1)
    {x : Data 38} (h0 : x.regs rIdx = 0) (hxP : P 0 x) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rLim) body) x y (bound * (stepB + 2) + 2) ∧
      P bound y := by
  obtain ⟨y, hy_ex, hy_P, _⟩ := ExecWithin.loop_count P (fun s hs => hlim s _ hs)
    (fun s hs hlt => hstep (s.regs rIdx) s hlt rfl hs)
    (by rw [h0]; exact Nat.zero_le _) (h0 ▸ hxP)
  rw [h0, Nat.sub_zero] at hy_ex
  exact ⟨y, hy_ex, hy_P⟩

theorem fin_filter_insert_sum_le {m : ℕ} (f : Fin m → ℕ) (B : ℕ)
    (hf : ∀ z, f z ≤ B) {k : ℕ} (hlt : k < m) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin m => z.val < k), f z) + f ⟨k, hlt⟩ ≤ m * B := by
  have hu : (⟨k, hlt⟩ : Fin m) ∉ Finset.univ.filter (fun z : Fin m => z.val < k) := by simp
  rw [Nat.add_comm, ← Finset.sum_insert hu]
  calc (∑ z ∈ insert ⟨k, hlt⟩ (Finset.univ.filter (fun z : Fin m => z.val < k)), f z)
      ≤ ∑ z : Fin m, f z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ _ : Fin m, B := Finset.sum_le_sum fun z _ => hf z
    _ = m * B := by simp

theorem exec_inc_reg {inst : CostFlowInstance} {w : ℕ} {x : Data 38}
    (hx : CtxInv inst x) (r : Fin 38) {k : ℕ} (hr : x.regs r = k) (hf : Fits w (k + 1)) :
    ExecWithin (B := .standard) w (ram[ r ← r + cOne ]) x (x.set r (k + 1)) 1 := by
  have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := r) (i := r) (j := cOne)
    (by simpa [BinOp.eval, hr, hx.hcOne] using hf)
  simpa [BinOp.eval, hr, hx.hcOne] using h

theorem exec_zero_reg {inst : CostFlowInstance} (w : ℕ) {x : Data 38}
    (hx : CtxInv inst x) (r : Fin 38) :
    ExecWithin (B := .standard) w (ram[ r ← cZero ]) x (x.set r 0) 1 := by
  simpa only [hx.hcZero] using ExecWithin.copy (B := .standard) (w := w) (x := x) (d := r)
    (s := cZero)

theorem forall_fin_lt_succ_iff {n k : ℕ} (hlt : k < n) {P : Fin n → Prop}
    (hP : P ⟨k, hlt⟩) :
    (∀ z : Fin n, z.val < k → P z) ↔ (∀ z : Fin n, z.val < k + 1 → P z) := by
  refine ⟨fun h z hz => ?_, fun h z hz => h z (by omega)⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz) with hz' | hze
  · exact h z hz'
  · exact (Fin.ext hze : z = ⟨k, hlt⟩) ▸ hP

theorem fits_balance_parts (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hin : InputFits w inst.encode) (u : Fin inst.n) :
    Fits w (inBalAddr inst.n + u.val) ∧ Fits w (inst.balance u).natAbs ∧
      Fits w (if inst.balance u < 0 then 1 else 0) := by
  have hbal_fit : Fits w (Signed.encode (inst.balance u)) :=
    hin.2 _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨u, List.mem_finRange u, rfl⟩)))
  exact ⟨fits_addr hw (by unfold inBalAddr; nlinarith only [u.isLt]),
    hbal_fit.of_le (by rw [← Signed.encode_div_two]; exact Nat.div_le_self _ 2),
    by split_ifs <;> exact fits_addr hw (by omega)⟩

theorem triple_write_step {m : ℕ → ℕ} {b1 b2 b3 L k v1 v2 v3 : ℕ}
    {f1 f2 f3 : ℕ → ℕ} (hk : k < L)
    (h12 : ∀ a b, a < L → b < L → b1 + a ≠ b2 + b)
    (h13 : ∀ a b, a < L → b < L → b1 + a ≠ b3 + b)
    (h23 : ∀ a b, a < L → b < L → b2 + a ≠ b3 + b)
    (hprev : ∀ i < k, m (b1 + i) = f1 i ∧ m (b2 + i) = f2 i ∧ m (b3 + i) = f3 i)
    (hk1 : v1 = f1 k) (hk2 : v2 = f2 k) (hk3 : v3 = f3 k) (i : ℕ) (hi : i < k + 1) :
    Function.update (Function.update (Function.update m (b1 + k) v1) (b2 + k) v2)
        (b3 + k) v3 (b1 + i) = f1 i ∧
      Function.update (Function.update (Function.update m (b1 + k) v1) (b2 + k) v2)
        (b3 + k) v3 (b2 + i) = f2 i ∧
      Function.update (Function.update (Function.update m (b1 + k) v1) (b2 + k) v2)
        (b3 + k) v3 (b3 + i) = f3 i := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hik
  · obtain ⟨hp1, hp2, hp3⟩ := hprev i hi'
    refine ⟨?_, ?_, ?_⟩
    · update_simp [h13 i k (by omega) hk, h12 i k (by omega) hk]
      exact hp1
    · update_simp [h23 i k (by omega) hk, h12 k i hk (by omega)]
      exact hp2
    · update_simp [h23 k i hk (by omega), h13 k i hk (by omega)]
      exact hp3
  · subst hik
    refine ⟨?_, ?_, ?_⟩
    · update_simp [h13 i i hk hk, h12 i i hk hk]
      exact hk1
    · update_simp [h23 i i hk hk]
      exact hk2
    · update_simp
      exact hk3

theorem setupCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init inst.encode) y 17 ∧ CtxInv inst y := by
  have h1 : 2 + inst.n * inst.n = inCostAddr inst.n := rfl
  have h2 : inCostAddr inst.n + inst.n * inst.n = inBalAddr inst.n := by
    unfold inCostAddr inBalAddr
    ring
  have h3 : inBalAddr inst.n + inst.n = capAddr inst.n := rfl
  have h4 : capAddr inst.n + (inst.n + 1) * (inst.n + 1) = scCostAddr inst.n := rfl
  have h5 : scCostAddr inst.n + (inst.n + 1) * (inst.n + 1) = flowAddr inst.n := rfl
  have h6 : flowAddr inst.n + (inst.n + 1) * (inst.n + 1) = exAddr inst.n := rfl
  have h7 : exAddr inst.n + (inst.n + 1) = piAddr inst.n := rfl
  have h8 : piAddr inst.n + (inst.n + 1) = curAddr inst.n := rfl
  have h9 : curAddr inst.n + (inst.n + 1) = ordAddr inst.n := rfl
  have h10 : ordAddr inst.n + (inst.n + 1) = outAddr inst.n := rfl
  have _ := fits_addr hw le_rfl
  wram_exec [setupCode, init_mem_n inst, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fits_addr hw (by unfold inCostAddr; nlinarith only [] : inCostAddr inst.n ≤ _),
    fits_addr hw (by unfold inBalAddr; nlinarith only [] : inBalAddr inst.n ≤ _),
    (by simpa using fits_capAddr_add hw (Nat.zero_le _) : Fits w (capAddr inst.n)),
    (by simpa using fits_scCostAddr_add hw (Nat.zero_le _) : Fits w (scCostAddr inst.n)),
    (by simpa using fits_flowAddr_add hw (Nat.zero_le _) : Fits w (flowAddr inst.n)),
    (by simpa using fits_exAddr_add hw (Nat.zero_le _) : Fits w (exAddr inst.n)),
    (by simpa using fits_piAddr_add hw (Nat.zero_le _) : Fits w (piAddr inst.n)),
    (by simpa using fits_curAddr_add hw (Nat.zero_le _) : Fits w (curAddr inst.n)),
    (by simpa using fits_ordAddr_add hw (Nat.zero_le _) : Fits w (ordAddr inst.n)),
    (by simpa using fits_outAddr_add hw (Nat.zero_le _) : Fits w (outAddr inst.n))]
  exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [h1], by wram_simp [h1, h2], by wram_simp [h1, h2, h3],
    by wram_simp [h1, h2, h3, h4], by wram_simp [h1, h2, h3, h4, h5],
    by wram_simp [h1, h2, h3, h4, h5, h6], by wram_simp [h1, h2, h3, h4, h5, h6, h7],
    by wram_simp [h1, h2, h3, h4, h5, h6, h7, h8],
    by wram_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9],
    by wram_simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10], fun _ _ => rfl⟩

theorem zeroNOutCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w zeroNOutCode x y 3 ∧ CtxInv inst y ∧
      outputList y.mem (y.regs outBase) = [1] := by
  have hf_o1 : Fits w (outAddr inst.n + 1) := fits_outAddr_add hw (by omega)
  wram_exec [zeroNOutCode, hx.houtBase, hx.hcOne, hf_o1]
  have hge := capAddr_le_outAddr inst.n
  have hy_ctx : CtxInv inst
      (((x.write (outAddr inst.n) 1).set rAddr (outAddr inst.n + 1)).write
        (outAddr inst.n + 1) 1) :=
    ((hx.write_ge hge 1).set (by decide) _).write_ge (by omega) 1
  refine ⟨hy_ctx, ?_⟩
  rw [hy_ctx.houtBase, outputList_eq_iff]
  refine ⟨?_, fun i => ?_⟩
  · simp [Data.write_mem_of_ne (by omega : outAddr inst.n ≠ outAddr inst.n + 1),
      Data.write_mem_self]
  · simp [Block.read, Data.write_mem_self]

theorem infeasOutCode_spec (inst : CostFlowInstance) {w : ℕ} {x : Data 38}
    (hx : CtxInv inst x) :
    ∃ y, ExecWithin w infeasOutCode x y 1 ∧ CtxInv inst y ∧
      outputList y.mem (y.regs outBase) = [] := by
  wram_exec [infeasOutCode, hx.houtBase, hx.hcZero]
  have hy_ctx : CtxInv inst (x.write (outAddr inst.n) 0) :=
    hx.write_ge (capAddr_le_outAddr inst.n) 0
  refine ⟨hy_ctx, ?_⟩
  rw [hy_ctx.houtBase, outputList_eq_iff]
  exact ⟨Data.write_mem_self _ _ _, fun i => Fin.elim0 i⟩

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
