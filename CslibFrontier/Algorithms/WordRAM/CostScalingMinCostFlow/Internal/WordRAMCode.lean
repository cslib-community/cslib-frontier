/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic

/-!
# Word-RAM registers and structured solver code (`Code .standard 38`)

Defines the 38-register bank (`cZero` .. `rAddr2`) and all structured `Code .standard 38`
subroutines for the two-phase Goldberg–Tarjan integer cost-scaling Word-RAM solver (`setupCode`
through `solver`).

## Implementation notes

* Registers `0 .. 8` are scratch registers reserved for `Signed.add`/`Signed.subtract`; registers
  `9 .. 22` hold fixed constants and workspace base pointers preserved by `CtxInv`; registers
  `23 .. 37` hold mutable phase and loop state.
* All code definitions are marked `@[expose]` inside this private `Internal` module so
  `Solver.not_readsWidth_program` and `Solver.isRandFree_program` close by `decide +kernel`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.WordRAM
open Cslib.WordRAM.Signed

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

/-- Inner loop body summing capacities `cap[rRow][rCol]` along `rV`. -/
@[expose] def capSumBody (rRow rCol : Fin 38) : Code .standard 38 := ram[
  rAddr ← rRow * rNOrig; rAddr ← rAddr + rCol; rAddr ← cTwo + rAddr;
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
    ((Code.loop (.lt rV rNOrig) (capSumBody rU rV)).seq
      (Code.branch (.lt rPos rEx) (ram[ rRel ← cZero ]) (ram[ rDelta ← rDelta + rEx ])))
    ((Code.loop (.lt rV rNOrig) (capSumBody rV rU)).seq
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

/-- Nested 2D counting loop over `(rU, rV) ∈ [0, rLim) × [0, rLim)` running `cellBody`. -/
@[expose] def loop2DCode (rLim : Fin 38) (cellBody : Code .standard 38) : Code .standard 38 :=
  (ram[ rU ← cZero ]).seq
    (Code.loop (.lt rU rLim)
      ((ram[ rV ← cZero ]).seq ((Code.loop (.lt rV rLim) cellBody).seq (ram[ rU ← rU + cOne ]))))

/-- Write the Phase-I artificial supply or demand arc for vertex `v`. -/
@[expose] def phase1ArtBody : Code .standard 38 := ram[
  rAddr ← rInBal + rV; rAddr2 ← *rAddr;
  rEx ← rAddr2 / cTwo;
  rCur ← rAddr2 % cTwo;
  if cZero < rEx then [
    if rCur = cZero then [
      rIdx ← rNOrig * rN; rIdx ← rIdx + rV
    ] else [
      rIdx ← rV * rN; rIdx ← rIdx + rNOrig
    ];
    rAddr ← baseCap + rIdx; *rAddr ← rEx;
    rAddr ← baseScCost + rIdx; *rAddr ← rDelta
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
      ((loop2DCode rNOrig phase1CopyRowBody).seq
        (phase1ArtInit.seq (Code.loop (.lt rV rNOrig) phase1ArtBody))))

/-- Initialize `baseEx[i] := 0`, `baseCur[i] := 0`, and `baseOrd[i] := i`. -/
@[expose] def satInitBody : Code .standard 38 := ram[
  rAddr ← baseEx + rIdx; *rAddr ← cZero;
  rAddr ← baseCur + rIdx; *rAddr ← cZero;
  rAddr ← baseOrd + rIdx; *rAddr ← rIdx;
  rIdx ← rIdx + cOne
]

/-- Subtract `π[rV]` from `Signed.result` via `Signed.subtract` and put its sign bit in `rEx`. -/
@[expose] def subPiVMod2Code : Code .standard 38 := ram[
  left ← result;
  rAddr ← basePi + rV; right ← *rAddr;
  ⟪Signed.subtract⟫;
  rEx ← result % cTwo
]

/-- Compute signed reduced cost `scCost[u, v] + π[u] - π[v]` and sign bit `rEx` for `(u, v)`. -/
@[expose] def satCellCalc : Code .standard 38 := ram[
  rIdx ← rU * rN; rIdx ← rIdx + rV;
  rAddr ← baseScCost + rIdx; left ← *rAddr;
  rAddr ← basePi + rU; right ← *rAddr;
  ⟪Signed.add⟫;
  ⟪subPiVMod2Code⟫
]

/-- Update `baseEx[rVtx]` by `op (baseEx[rVtx]) (Signed.encode rAmt)`. -/
@[expose] def exUpdateCode (rVtx rAmt : Fin 38) (op : Code .standard 38) : Code .standard 38 := ram[
  rAddr ← baseEx + rVtx; left ← *rAddr; right ← rAmt + rAmt;
  ⟪op⟫;
  *rAddr ← result
]

/-- Excess update for saturating a negative-reduced-cost non-loop arc `(u, v)`. -/
@[expose] def satCellNegEx : Code .standard 38 :=
  (exUpdateCode rU rDelta Signed.subtract).seq (exUpdateCode rV rDelta Signed.add)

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
  (exUpdateCode rU rDelta Signed.add).seq (exUpdateCode rV rDelta Signed.subtract)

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

/-- Initialize phase arrays (`ex`, `cur`, `ord`) and saturate all negative-reduced-cost arcs. -/
@[expose] def saturateCode : Code .standard 38 :=
  (ram[ rIdx ← cZero ]).seq
    ((Code.loop (.lt rIdx rN) satInitBody).seq (loop2DCode rN satRowBody))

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
    ⟪subPiVMod2Code⟫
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
    ⟪subPiVMod2Code⟫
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

/-- Advance cursor `cur[u]` by one and write it back to `baseCur[u]`. -/
@[expose] def advanceCurCode : Code .standard 38 := ram[
  rCur ← rCur + cOne;
  rAddr ← baseCur + rU; *rAddr ← rCur
]

/-- Advance `cur[u]` when the push saturated the residual arc (`rAddr2 = rRc`). -/
@[expose] def pushCurUpdateCode : Code .standard 38 :=
  Code.branch (.eq rAddr2 rRc) advanceCurCode (ram[ rEx ← rEx ])

/-- Update destination excess `baseEx[v]` and advance `cur[u]` on saturation. -/
@[expose] def pushExVCurCode : Code .standard 38 :=
  (exUpdateCode rV rAddr2 Signed.add).seq pushCurUpdateCode

/-- Complete admissible push step on `(u, rCur)`. -/
@[expose] def pushStepCode : Code .standard 38 :=
  pushFlowExUCode.seq pushExVCurCode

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

/-- Clear `rRel` if arc `(rRow, rCol)` is not saturated (`flow ≠ cap`). -/
@[expose] def checkArcSatCode (rRow rCol : Fin 38) : Code .standard 38 := ram[
  rIdx ← rRow * rN; rIdx ← rIdx + rCol;
  rAddr ← baseFlow + rIdx; rEx ← *rAddr;
  rAddr ← baseCap + rIdx; rAddr2 ← *rAddr;
  if rEx = rAddr2 then [ rRel ← rRel ] else [ rRel ← cZero ]
]

/-- Check Phase-I artificial-arc saturation for vertex `rV`. -/
@[expose] def phase1SatCheckBody : Code .standard 38 :=
  (checkArcSatCode rNOrig rV).seq ((checkArcSatCode rV rNOrig).seq (ram[ rV ← rV + cOne ]))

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

/-- Switch active dimensions to `rN := n`, `rTwoN := 2 * n` for Phase II. -/
@[expose] def phase2PrepTail : Code .standard 38 := ram[
  rN ← rNOrig; rTwoN ← rN + rN
]

/-- Compact the feasible Phase-I flow and load `(n + 1)`-scaled Phase-II costs. -/
@[expose] def phase2PrepCode : Code .standard 38 :=
  (loop2DCode rNOrig phase2CompactRowBody).seq phase2PrepTail

/-- Copy one word from `rSrc + rIdx` to `rPos + rIdx` and increment `rIdx`. -/
@[expose] def copyRangeBody (rSrc : Fin 38) : Code .standard 38 := ram[
  rAddr ← rSrc + rIdx; rAddr2 ← *rAddr;
  rAddr ← rPos + rIdx; *rAddr ← rAddr2;
  rIdx ← rIdx + cOne
]

/-- Copy `rLim` contiguous words from `rSrc` to `rPos`. -/
@[expose] def copyRangeCode (rSrc rLim : Fin 38) : Code .standard 38 :=
  (ram[ rIdx ← cZero ]).seq (Code.loop (.lt rIdx rLim) (copyRangeBody rSrc))

/-- Write length header `1 + n² + n`, feasibility tag `1`, and output cursor `outBase + 2`. -/
@[expose] def writeOutHdr : Code .standard 38 := ram[
  rRc ← rNOrig * rNOrig;
  rAddr2 ← rRc + rNOrig; rAddr2 ← rAddr2 + cOne;
  *outBase ← rAddr2;
  rAddr ← outBase + cOne; *rAddr ← cOne;
  rPos ← outBase + cTwo
]

/-- Serialize the feasible optimal `(flow, π)` answer to `outBase`. -/
@[expose] def writeOutCode : Code .standard 38 :=
  writeOutHdr.seq
    ((copyRangeCode baseFlow rRc).seq
      ((ram[ rPos ← rPos + rRc ]).seq (copyRangeCode basePi rNOrig)))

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

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
