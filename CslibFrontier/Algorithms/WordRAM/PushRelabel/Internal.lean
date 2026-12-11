/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.PushRelabel.Core
public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
public import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Internal register layout, structured `Code` subroutines, helpers, and invariants for push-relabel

Private implementation substrate for `Cslib.Algorithms.WordRAM.PushRelabel`: register assignments,
structured `Code .standard 32` blocks (including the factored residual-capacity snippet
`resCapCodeOf` and output header snippet `writeOutHdr`), pure-to-machine helper bridges, memory
representation invariants (`CtxInv`, `CAMem`, `OrderMem`, `RTFMem`), and `WP.of_fillConst`.
Imported by `PushRelabel.Discharge` and privately by `PushRelabel`.
-/

public section

namespace Cslib.Algorithms.WordRAM.PushRelabel.Internal

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network
open Cslib.Algorithms.Lean.MaxFlow.Network.Preflow
open Cslib.Algorithms.Lean.MaxFlow.Network.PushRelabel
open Cslib.Algorithms.Lean.MaxFlow.Network.RelabelToFront
open Cslib.Algorithms.WordRAM.PushRelabel

/-! ### Initial input memory layout -/

theorem init_mem_n {r : ℕ} (inst : Instance) :
    (Data.init inst.encode : Data r).mem 1 = inst.n := rfl

theorem init_mem_s {r : ℕ} (inst : Instance) :
    (Data.init inst.encode : Data r).mem 2 = inst.s.val := rfl

theorem init_mem_t {r : ℕ} (inst : Instance) :
    (Data.init inst.encode : Data r).mem 3 = inst.t.val := rfl

theorem init_mem_cap {r : ℕ} (inst : Instance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data r).mem (4 + (u.val * inst.n + v.val)) = inst.cap u v := by
  simpa [Instance.encode] using Data.init_mem_flatMap_finRange (r := r)
    [inst.n, inst.s.val, inst.t.val] (fun u' v' => inst.cap u' v') u v

/-! ### Register layout and structured Word-RAM subroutines -/

/-- Constant `0` register. -/
abbrev zero : Fin 32 := 0
/-- Constant `1` register. -/
abbrev one : Fin 32 := 1
/-- Vertex count `n` register. -/
abbrev rn : Fin 32 := 2
/-- Source vertex `s` register. -/
abbrev rs : Fin 32 := 3
/-- Sink vertex `t` register. -/
abbrev rt : Fin 32 := 4
/-- Matrix size `n * n` register. -/
abbrev rnn : Fin 32 := 5
/-- Double vertex count `2 * n` register. -/
abbrev rTwoN : Fin 32 := 6
/-- Active-list length limit (`n - 2` when `s ≠ t`, `0` otherwise). -/
abbrev rLim : Fin 32 := 7
/-- Capacity matrix base address (`4`). -/
abbrev rCapBase : Fin 32 := 8
/-- Flow matrix base address (`4 + n * n`). -/
abbrev baseF : Fin 32 := 9
/-- Excess array base address (`4 + 2 * n * n`). -/
abbrev baseE : Fin 32 := 10
/-- Height array base address (`4 + 2 * n * n + n`). -/
abbrev baseH : Fin 32 := 11
/-- Current-arc cursor array base address (`4 + 2 * n * n + 2 * n`). -/
abbrev baseC : Fin 32 := 12
/-- Active-list order array base address (`4 + 2 * n * n + 3 * n`). -/
abbrev baseO : Fin 32 := 13
/-- Constant `2` register. -/
abbrev rTwo : Fin 32 := 15

/-- Outer active-list cursor register. -/
abbrev rPos : Fin 32 := 16
/-- Current active vertex `u` register. -/
abbrev rU : Fin 32 := 17
/-- Relabel flag / gap-scan marker register. -/
abbrev rRel : Fin 32 := 18
/-- Current-arc neighbor index / gap level cursor register. -/
abbrev rCur : Fin 32 := 19
/-- Excess of `u` register. -/
abbrev rEx : Fin 32 := 20
/-- Height of `u` register. -/
abbrev rHU : Fin 32 := 21
/-- Inner loop index register. -/
abbrev rIdx : Fin 32 := 22
/-- Minimum residual neighbor height / gap height register. -/
abbrev rMinH : Fin 32 := 23
/-- Push amount `δ` register. -/
abbrev rDelta : Fin 32 := 24
/-- Residual capacity register. -/
abbrev rRc : Fin 32 := 25
/-- Reverse-flow cancellation amount register. -/
abbrev rRev : Fin 32 := 26
/-- Scratch memory address register 1. -/
abbrev rAddr : Fin 32 := 27
/-- Scratch memory address register 2. -/
abbrev rAddr2 : Fin 32 := 28
/-- Scratch value register 1. -/
abbrev rVal : Fin 32 := 29
/-- Scratch value register 2. -/
abbrev rVal2 : Fin 32 := 30

/-- Initialize constants, read `n, s, t`, and compute all workspace array base addresses. -/
@[expose] def setupCode : Code .standard 32 :=
  ram[
    zero ← #0;
    one ← #1;
    rTwo ← #2;
    rCapBase ← #4;
    rn ← *one;
    rs ← *rTwo;
    rAddr ← #3;
    rt ← *rAddr;
    rnn ← rn * rn;
    rTwoN ← rTwo * rn;
    if rs = rt then [ rLim ← zero ] else [ rLim ← rn - rTwo ];
    baseF ← rCapBase + rnn;
    baseE ← baseF + rnn;
    baseH ← baseE + rn;
    baseC ← baseH + rn;
    baseO ← baseC + rn;
    outBase ← baseO + rn
  ]

/-- Write output block header `[1 + n + n², flowVal]` at `outBase` and `outBase + 1`. -/
@[expose] def writeOutHdr (rFlowVal : Fin 32) : Code .standard 32 :=
  ram[
    rVal ← rn + rnn; rVal ← rVal + one; *outBase ← rVal;
    rAddr ← outBase + one; *rAddr ← rFlowVal
  ]

/-- Prefix of `zeroOutCode`: write header `[1 + n + n², 0]` and prepare zero-fill parameters. -/
@[expose] def zeroOutPfx : Code .standard 32 :=
  (writeOutHdr zero).seq (ram[ rAddr2 ← outBase + rTwo; rVal2 ← rn + rnn ])

/-- Output zero flow and empty cut when `s = t`. -/
@[expose] def zeroOutCode : Code .standard 32 :=
  (zeroOutPfx.seq (fillConst rAddr2 rVal2 zero one rIdx rAddr)).seq (ram[ acc ← zero ])

/-- Saturate one outgoing arc `(s, rIdx)` and initialize its target excess. -/
@[expose] def saturateBody : Code .standard 32 :=
  ram[
    rVal ← rAddr2 + rIdx;
    rAddr ← rCapBase + rVal; rVal2 ← *rAddr;
    rAddr ← baseF + rVal; *rAddr ← rVal2;
    if rIdx = rs then [ rVal ← rVal ] else [ rAddr ← baseE + rIdx; *rAddr ← rVal2 ];
    rIdx ← rIdx + one
  ]

/-- Append `rIdx` to the active-vertex list `baseO` when `rIdx ∉ {s, t}`. -/
@[expose] def buildOrderBody : Code .standard 32 :=
  ram[
    if rIdx = rs then [ rVal ← rVal ] else [
      if rIdx = rt then [ rVal ← rVal ] else [
        rAddr ← baseO + rPos; *rAddr ← rIdx; rPos ← rPos + one
      ]
    ];
    rIdx ← rIdx + one
  ]

/-- Compute zero-fill length `n² + 3 * n` for flow, excess, height, and current-arc arrays. -/
@[expose] def initPrefix1 : Code .standard 32 :=
  ram[ rVal ← rnn + rTwoN; rVal ← rVal + rn ]

/-- Set `height[s] = n` and initialize the source-row offset and scan index for saturation. -/
@[expose] def initMid : Code .standard 32 :=
  ram[
    rAddr ← baseH + rs; *rAddr ← rn;
    rAddr2 ← rs * rn;
    rIdx ← zero
  ]

/-- Initialize preflow, heights, current-arc pointers, and non-terminal vertex order (`s ≠ t`). -/
@[expose] def initNonTermCode : Code .standard 32 :=
  (initPrefix1.seq (fillConst baseF rVal zero one rIdx rAddr)).seq
    (initMid.seq ((Code.loop (.lt rIdx rn) saturateBody).seq
      ((ram[ rPos ← zero; rIdx ← zero ]).seq
        ((Code.loop (.lt rIdx rn) buildOrderBody).seq (ram[ rPos ← zero ])))))

/-- Compute residual capacity `cap[rU, rV] - flow[rU, rV] + flow[rV, rU]` into `rRc`. -/
@[expose] def resCapCodeOf (rV : Fin 32) : Code .standard 32 :=
  ram[
    rAddr ← rU * rn; rAddr ← rAddr + rV;
    rAddr2 ← rCapBase + rAddr; rRc ← *rAddr2;
    rAddr2 ← baseF + rAddr; rVal ← *rAddr2;
    rRc ← rRc - rVal;
    rAddr ← rV * rn; rAddr ← rAddr + rU;
    rAddr2 ← baseF + rAddr; rVal ← *rAddr2;
    rRc ← rRc + rVal
  ]

/-- Update `rMinH` if `0 < rRc` and advance `rIdx` during a relabel scan. -/
@[expose] def relabelStepTail : Code .standard 32 :=
  ram[
    if zero < rRc then [
      rAddr ← baseH + rIdx; rVal ← *rAddr;
      if rVal < rMinH then [ rMinH ← rVal ] else [ rVal ← rVal ]
    ] else [ rVal ← rVal ];
    rIdx ← rIdx + one
  ]

/-- One iteration of the relabel minimum-height scan over `rIdx`. -/
@[expose] def relabelBody : Code .standard 32 :=
  (resCapCodeOf rIdx).seq relabelStepTail

/-- Commit relabeled height `rMinH + 1`, reset `cur[u] = 0`, and set `rRel = 1`. -/
@[expose] def relabelTail : Code .standard 32 :=
  ram[
    rHU ← rMinH + one;
    rAddr ← baseH + rU; *rAddr ← rHU;
    rAddr ← baseC + rU; *rAddr ← zero;
    rCur ← zero;
    rRel ← one
  ]

/-- Relabel vertex `rU` by scanning all `n` candidate neighbors. -/
@[expose] def relabelCode : Code .standard 32 :=
  (ram[ rMinH ← rTwoN; rIdx ← zero ]).seq ((Code.loop (.lt rIdx rn) relabelBody).seq relabelTail)

/-- Check admissibility (`0 < rRc ∧ rHU = height[rCur] + 1`) into `rVal2`. -/
@[expose] def admissibleTail : Code .standard 32 :=
  ram[
    if zero < rRc then [
      rAddr ← baseH + rCur; rVal ← *rAddr; rVal2 ← rVal + one;
      if rHU = rVal2 then [ rVal2 ← one ] else [ rVal2 ← zero ]
    ] else [ rVal2 ← zero ]
  ]

/-- Compute residual capacity `rRc` and admissibility bit `rVal2` for `(rU, rCur)`. -/
@[expose] def admissibleCode : Code .standard 32 :=
  (resCapCodeOf rCur).seq admissibleTail

/-- Set `rDelta = min rEx rRc`. -/
@[expose] def pushDeltaCode : Code .standard 32 :=
  ram[ if rEx < rRc then [ rDelta ← rEx ] else [ rDelta ← rRc ] ]

/-- Load reverse arc flow `flow[rCur, rU]` into `rVal` (keeping its address in `rAddr2`). -/
@[expose] def pushMid1 : Code .standard 32 :=
  ram[
    rAddr2 ← rCur * rn; rAddr2 ← rAddr2 + rU; rAddr2 ← baseF + rAddr2;
    rVal ← *rAddr2
  ]

/-- Set `rRev = min rDelta flow[rCur, rU]`. -/
@[expose] def pushRevCode : Code .standard 32 :=
  ram[ if rDelta < rVal then [ rRev ← rDelta ] else [ rRev ← rVal ] ]

/-- Cancel `rRev` on `(rCur, rU)`, add `rDelta - rRev` on `(rU, rCur)`, and subtract `rDelta`
from `excess[rU]`. -/
@[expose] def pushMid2 : Code .standard 32 :=
  ram[
    rVal ← rVal - rRev; *rAddr2 ← rVal;
    rVal2 ← rDelta - rRev;
    rAddr ← rU * rn; rAddr ← rAddr + rCur; rAddr ← baseF + rAddr;
    rVal ← *rAddr; rVal ← rVal + rVal2; *rAddr ← rVal;
    rEx ← rEx - rDelta;
    rAddr ← baseE + rU; *rAddr ← rEx
  ]

/-- Flow and source-excess update part of a push along `(rU, rCur)`. -/
@[expose] def pushPart1 : Code .standard 32 :=
  pushDeltaCode.seq (pushMid1.seq (pushRevCode.seq pushMid2))

/-- Add `rDelta` to `excess[rCur]` when `rCur ≠ s`. -/
@[expose] def pushTail : Code .standard 32 :=
  ram[
    if rCur = rs then [ rVal ← rVal ] else [
      rAddr ← baseE + rCur; rVal ← *rAddr; rVal ← rVal + rDelta; *rAddr ← rVal
    ]
  ]

/-- Execute one push operation along admissible arc `(rU, rCur)`. -/
@[expose] def pushBody : Code .standard 32 :=
  pushPart1.seq pushTail

/-- Advance current-arc pointer `cur[rU]` by `1`. -/
@[expose] def advanceCode : Code .standard 32 :=
  ram[ rCur ← rCur + one; rAddr ← baseC + rU; *rAddr ← rCur ]

/-- Push if `(rU, rCur)` is admissible, else advance `cur[rU]`. -/
@[expose] def dischargeElse : Code .standard 32 :=
  admissibleCode.seq (Code.branch (.eq rVal2 one) pushBody advanceCode)

/-- One iteration of the discharge loop: relabel at end of neighbor list, else push or advance. -/
@[expose] def dischargeBody : Code .standard 32 :=
  Code.branch (.eq rCur rn) relabelCode dischargeElse

/-- Load `excess[rU]`, `height[rU]`, `cur[rU]` and clear `rRel` before discharging `rU`. -/
@[expose] def dischargeInit : Code .standard 32 :=
  ram[
    rRel ← zero;
    rAddr ← baseE + rU; rEx ← *rAddr;
    rAddr ← baseH + rU; rHU ← *rAddr;
    rAddr ← baseC + rU; rCur ← *rAddr
  ]

/-- Discharge active vertex `rU` until its excess drops to zero. -/
@[expose] def dischargeCode : Code .standard 32 :=
  dischargeInit.seq (Code.loop (.lt zero rEx) dischargeBody)

/-- Shift one element `baseO[rIdx - 1]` right into `baseO[rIdx]`. -/
@[expose] def shiftOrderBody : Code .standard 32 :=
  ram[
    rVal ← rIdx - one;
    rAddr ← baseO + rVal; rVal2 ← *rAddr;
    rAddr ← baseO + rIdx; *rAddr ← rVal2;
    rIdx ← rVal
  ]

/-- Place `rU` at `baseO[0]` and restart the outer cursor at `rPos = 1`. -/
@[expose] def shiftOrderTail : Code .standard 32 :=
  ram[ *baseO ← rU; rPos ← one ]

/-- Move `rU` from position `rPos` to the front of `baseO`. -/
@[expose] def shiftOrderCode : Code .standard 32 :=
  (ram[ rIdx ← rPos ]).seq ((Code.loop (.lt zero rIdx) shiftOrderBody).seq shiftOrderTail)

/-- Move `rU` to front if it was relabeled during discharge, else advance `rPos`. -/
@[expose] def outerBranch : Code .standard 32 :=
  Code.branch (.eq rRel one) shiftOrderCode (ram[ rPos ← rPos + one ])

/-- One step of the relabel-to-front outer loop at cursor `rPos`. -/
@[expose] def outerBody : Code .standard 32 :=
  (ram[ rAddr ← baseO + rPos; rU ← *rAddr ]).seq (dischargeCode.seq outerBranch)

/-- Outer relabel-to-front loop iterating until `rPos = rLim`. -/
@[expose] def outerCode : Code .standard 32 :=
  Code.loop (.lt rPos rLim) outerBody

/-- Test whether vertex `rIdx` has height `rCur`, setting `rRel = 1` if found. -/
@[expose] def scanGapInner : Code .standard 32 :=
  ram[
    rAddr ← baseH + rIdx; rVal ← *rAddr;
    if rVal = rCur then [ rRel ← one ] else [ rVal ← rVal ];
    rIdx ← rIdx + one
  ]

/-- Write minimum-cut indicator `height[rIdx] > rMinH` into output slot `outBase + 2 + rIdx`. -/
@[expose] def writeCutBody : Code .standard 32 :=
  ram[
    rAddr ← baseH + rIdx; rVal ← *rAddr;
    rAddr2 ← outBase + rTwo; rAddr2 ← rAddr2 + rIdx;
    if rMinH < rVal then [ *rAddr2 ← one ] else [ *rAddr2 ← zero ];
    rIdx ← rIdx + one
  ]

/-- Copy flow entry `baseF[rIdx]` into output slot `outBase + 2 + n + rIdx`. -/
@[expose] def copyFlowBody : Code .standard 32 :=
  ram[
    rAddr ← baseF + rIdx; rVal ← *rAddr;
    rAddr2 ← outBase + rTwo; rAddr2 ← rAddr2 + rn; rAddr2 ← rAddr2 + rIdx;
    *rAddr2 ← rVal;
    rIdx ← rIdx + one
  ]

/-- Record empty level `rCur` in `rMinH` and decrement `rCur`. -/
@[expose] def gapTail : Code .standard 32 :=
  ram[
    if rRel = zero then [ rMinH ← rCur ] else [ rVal ← rVal ];
    rCur ← rCur - one
  ]

/-- Check whether height level `rCur` is empty across all `n` vertices. -/
@[expose] def gapOuterBody : Code .standard 32 :=
  (ram[ rRel ← zero; rIdx ← zero ]).seq ((Code.loop (.lt rIdx rn) scanGapInner).seq gapTail)

/-- Load optimal flow value `excess[t]` into `acc` and initialize downward gap scan. -/
@[expose] def cutPfx : Code .standard 32 :=
  ram[
    rAddr ← baseE + rt; acc ← *rAddr;
    rMinH ← rn;
    rCur ← rn - one
  ]

/-- Write output block header `[1 + n + n², acc]` and reset `rIdx = 0`. -/
@[expose] def cutHdr : Code .standard 32 :=
  (writeOutHdr acc).seq (ram[ rIdx ← zero ])

/-- Find the minimum gap height and emit `[1 + n + n², value, cut..., flow...]` at `outBase`. -/
@[expose] def cutAndOutputCode : Code .standard 32 :=
  cutPfx.seq ((Code.loop (.lt zero rCur) gapOuterBody).seq
    (cutHdr.seq ((Code.loop (.lt rIdx rn) writeCutBody).seq
      ((ram[ rIdx ← zero ]).seq (Code.loop (.lt rIdx rnn) copyFlowBody)))))

/-! ### Helper bridges between `tabulate` and `id` in `RelabelToFront` -/

section Helpers

theorem dischargeLoop_tabulate {n : ℕ} {N : Network (Fin n)} (adj : Fin n → List (Fin n))
    (u : Fin n) :
    ∀ (fuel : ℕ) (s : CAState N),
      dischargeLoop adj tabulateCA u fuel s = dischargeLoop adj id u fuel s
  | 0, _ => by
    unfold dischargeLoop
    split_ifs <;> rfl
  | fuel + 1, s => by
    rw [dischargeLoop.eq_def (norm := tabulateCA), dischargeLoop.eq_def (norm := id)]
    dsimp only
    split_ifs with hact
    · cases s.cur u with
      | nil => simp only [id_eq, tabulateCA_eq, dischargeLoop_tabulate adj u fuel]
      | cons v vs =>
        dsimp only
        split_ifs <;>
          simp only [id_eq, tabulateCA_eq, dischargeLoop_tabulate adj u fuel]
    · rfl

theorem rtfLoop_tabulate {n : ℕ} {N : Network (Fin n)} (adj : Fin n → List (Fin n)) :
    ∀ (fuel : ℕ) (st : RTFState N),
      rtfLoop adj tabulateCA tabulateRTF fuel st = rtfLoop adj id id fuel st
  | fuel, st => by
    rw [rtfLoop.eq_def (caNorm := tabulateCA), rtfLoop.eq_def (caNorm := id)]
    dsimp only
    cases htodo : st.todo with
    | nil => rfl
    | cons u rest =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
        dsimp only
        have hdis : discharge adj tabulateCA u st.ca = discharge adj id u st.ca :=
          dischargeLoop_tabulate adj u _ st.ca
        rw [hdis]
        simp only [id_eq, tabulateRTF_eq, rtfLoop_tabulate adj fuel]

theorem out_eq_id (inst : Instance) (hst : inst.s ≠ inst.t) :
    inst.out = relabelToFrontWith inst.toNetwork (nonTermFin inst.toNetwork)
      (defaultAdj inst.n) id id := by
  have hst' : inst.toNetwork.s ≠ inst.toNetwork.t := hst
  unfold Instance.out relabelToFrontDense relabelToFront relabelToFrontWith
  rw [ite_eq_right hst', ite_eq_right hst', rtfLoop_tabulate]

/-- Base address of the flow matrix `flow[u, v]`. -/
@[wram_arith] abbrev fBase (n : ℕ) : ℕ := 4 + n * n
/-- Base address of the excess array `excess[v]`. -/
@[wram_arith] abbrev eBase (n : ℕ) : ℕ := 4 + 2 * (n * n)
/-- Base address of the height array `height[v]`. -/
@[wram_arith] abbrev hBase (n : ℕ) : ℕ := 4 + 2 * (n * n) + n
/-- Base address of the current-arc array `cur[v]`. -/
@[wram_arith] abbrev cBase (n : ℕ) : ℕ := 4 + 2 * (n * n) + 2 * n
/-- Base address of the active-vertex list array `order[i]`. -/
@[wram_arith] abbrev oBase (n : ℕ) : ℕ := 4 + 2 * (n * n) + 3 * n
/-- Base address of the output block `[len, value, cut..., flow...]`. -/
@[wram_arith] abbrev outAddr (n : ℕ) : ℕ := 4 + 2 * (n * n) + 4 * n

/-- Initial pure relabel-to-front state for `inst`. -/
abbrev initRTF (inst : Instance) : RTFState inst.toNetwork :=
  RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork)

/-- Un-tabulated pure relabel-to-front execution on `inst`. -/
abbrev runRTF (inst : Instance) : List (Op (Fin inst.n)) × RTFState inst.toNetwork :=
  rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) (initRTF inst)

theorem out_eq_ofState (inst : Instance) (hst : inst.s ≠ inst.t) :
    inst.out = RelabelToFrontOutput.ofState (runRTF inst).1 (runRTF inst).2 := by
  have hst' : inst.toNetwork.s ≠ inst.toNetwork.t := hst
  rw [out_eq_id inst hst]
  unfold relabelToFrontWith
  rw [ite_eq_right hst']

theorem two_le_n_of_ne (inst : Instance) (hst : inst.s ≠ inst.t) : 2 ≤ inst.n := by
  simpa [Finset.card_pair hst] using Finset.card_le_univ ({inst.s, inst.t} : Finset (Fin inst.n))

theorem drop_finRange_eq_cons {n k : ℕ} (hk : k < n) :
    (List.finRange n).drop k = ⟨k, hk⟩ :: (List.finRange n).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [hk]), List.getElem_finRange]
  simp

theorem drop_finRange_eq_nil {n : ℕ} :
    (List.finRange n).drop n = [] :=
  List.drop_of_length_le (by simp)

theorem preflow_excess_le (inst : Instance) (f : inst.toNetwork.Preflow)
    (v : Fin inst.n) (hvs : v ≠ inst.s) : (f.excess v).toNat ≤ inst.n * inst.maxCap := by
  have hnonneg : 0 ≤ f.excess v := f.excess_nonneg hvs
  have hin : ∑ u : Fin inst.n, (f u v : ℤ) ≤ inst.n * inst.maxCap := by
    simpa using Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Int.ofNat_le.mpr ((f.le_cap u v).trans (inst.cap_le_maxCap u v))
  have hout : (0 : ℤ) ≤ ∑ w : Fin inst.n, (f v w : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  unfold Preflow.excess at hnonneg ⊢
  omega

theorem resCap_le_two_maxCap (inst : Instance) (f : inst.toNetwork.Preflow)
    (u v : Fin inst.n) : f.resCap u v ≤ 2 * inst.maxCap := by
  rw [two_mul]
  exact (f.resCap_le_cap_add_cap u v).trans
    (Nat.add_le_add (inst.cap_le_maxCap u v) (inst.cap_le_maxCap v u))

theorem initial_excess_eq (inst : Instance) (v : Fin inst.n) (hvs : v ≠ inst.s) :
    (Preflow.initial inst.toNetwork).excess v = inst.cap inst.s v := by
  unfold Preflow.excess Preflow.initial
  rw [Finset.sum_eq_single inst.toNetwork.s (fun _ _ hu => by simp [hu])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_zero fun _ _ => by simp [show v ≠ inst.toNetwork.s from hvs]]
  simp [Instance.toNetwork]

theorem excess_sink_eq_value (inst : Instance) (f : inst.toNetwork.Preflow)
    (hst : inst.s ≠ inst.t) (hz : ∀ v, v ≠ inst.s → v ≠ inst.t → f.excess v = 0) :
    (f.toFlow hz).value = f.excess inst.t := by
  have hsum : ∑ v : Fin inst.n, f.excess v = 0 := by
    unfold Preflow.excess
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    omega
  rw [Fintype.sum_eq_add inst.s inst.t hst fun v hv => hz v hv.1 hv.2] at hsum
  unfold Preflow.excess at hsum
  unfold Network.Flow.value Network.Flow.netOut Preflow.excess
  change (∑ w : Fin inst.n, (f inst.s w : ℤ)) - ∑ u : Fin inst.n, (f u inst.s : ℤ) = _
  omega

theorem rtfInv_length_eq {inst : Instance} {st : RTFState inst.toNetwork}
    (hinv : RTFInv (defaultAdj inst.n) st) (hst : inst.s ≠ inst.t) :
    (st.done ++ st.todo).length = inst.n - 2 := by
  have hfs : (st.done ++ st.todo).toFinset = (Finset.univ.erase inst.s).erase inst.t := by
    ext v
    have hm : v ∈ st.done ++ st.todo ↔ v ≠ inst.s ∧ v ≠ inst.t := hinv.mem_iff v
    simpa [and_comm] using hm
  rw [← List.toFinset_card_of_nodup hinv.nodup, hfs]
  finset_card

theorem gapLevel_minimal {V : Type*} [Fintype V] {h : V → ℕ} {j : ℕ}
    (hj0 : 0 < j) (hjn : j < Fintype.card V) (hj : ∀ v, h v ≠ j) :
    gapLevel h ≤ j := by
  unfold gapLevel
  cases hfind : (List.range (Fintype.card V)).find? (fun k => decide (0 < k ∧ ∀ v, h v ≠ k)) with
  | none =>
    exact absurd (decide_eq_true ⟨hj0, hj⟩)
      (List.find?_eq_none.mp hfind j (List.mem_range.mpr hjn))
  | some g =>
    simp only [Option.getD_some]
    obtain ⟨_, i, _, hig, hbef⟩ := List.find?_eq_some_iff_getElem.mp hfind
    have hi_eq : i = g := by simpa using hig
    subst hi_eq
    by_contra hlt
    have hj_lt : j < i := by omega
    simpa [hj0, hj] using hbef j hj_lt

theorem outputList_eq_answerWords (inst : Instance) (mem : ℕ → ℕ)
    (hlen : mem (outAddr inst.n) = 1 + inst.n + inst.n * inst.n)
    (hval : mem (outAddr inst.n + 1) = inst.maxFlowValue)
    (hcut : ∀ v : Fin inst.n,
      mem (outAddr inst.n + 2 + v.val) = if v ∈ inst.out.cut then 1 else 0)
    (hflow : ∀ u v : Fin inst.n,
      mem (outAddr inst.n + 2 + inst.n + (u.val * inst.n + v.val)) = inst.out.flow u v) :
    outputList mem (outAddr inst.n) = inst.answerWords := by
  have hn := inst.s.pos
  rw [outputList_eq_iff, Instance.answerWords, ← Instance.answerWords]
  refine ⟨hlen.trans inst.length_answerWords.symm, ?_⟩
  rw [Instance.answerWords, Block.holdsList_cons_iff, Block.holdsList_append_iff]
  refine ⟨hval, fun i => ?_, fun i => ?_⟩
  · have hi : i.val < inst.n := by simpa using i.isLt
    change mem (outAddr inst.n + 1 + 1 + i.val) = _
    simpa [Nat.add_assoc, hi] using hcut ⟨i.val, hi⟩
  · have hi : i.val < inst.n * inst.n := by
      have hlen_fl :
          ((List.finRange inst.n).flatMap fun a =>
            (List.finRange inst.n).map fun b => inst.out.flow a b).length = inst.n * inst.n := by
        rw [List.length_flatMap_of_forall_length_eq (k := inst.n) (fun _ _ => by simp),
          List.length_finRange]
      simpa only [hlen_fl] using i.isLt
    let u : Fin inst.n := ⟨i.val / inst.n, Nat.div_lt_of_lt_mul hi⟩
    let v : Fin inst.n := ⟨i.val % inst.n, Nat.mod_lt _ hn⟩
    have hk : u.val * inst.n + v.val = i.val := by
      simpa [u, v, Nat.mul_comm] using Nat.div_add_mod i.val inst.n
    have haddr : outAddr inst.n + 1 + 1 +
        ((List.finRange inst.n).map (fun v => if v ∈ inst.out.cut then 1 else 0)).length + i.val =
        outAddr inst.n + 2 + inst.n + (u.val * inst.n + v.val) := by
      simp only [List.length_map, List.length_finRange]
      omega
    change mem _ = _
    rw [haddr, hflow u v]
    have hget := List.getElem_flatMap_finRange (fun a b => inst.out.flow a b) u v (hk ▸ i.isLt)
    exact (hget.symm).trans (getElem_congr_idx hk)

end Helpers

/-! ### Machine state invariants and representation uniqueness -/

section Invariants

/-- Fixed registers and untouched capacity-matrix memory `[0, 4 + n * n)` maintained after
`setupCode`. -/
structure CtxInv (inst : Instance) (x : Data 32) : Prop where
  /-- Register `zero` holds `0`. -/
  hzero : x.regs zero = 0
  /-- Register `one` holds `1`. -/
  hone : x.regs one = 1
  /-- Register `rTwo` holds `2`. -/
  hrTwo : x.regs rTwo = 2
  /-- Register `rn` holds `n`. -/
  hrn : x.regs rn = inst.n
  /-- Register `rs` holds `s`. -/
  hrs : x.regs rs = inst.s.val
  /-- Register `rt` holds `t`. -/
  hrt : x.regs rt = inst.t.val
  /-- Register `rnn` holds `n * n`. -/
  hrnn : x.regs rnn = inst.n * inst.n
  /-- Register `rTwoN` holds `2 * n`. -/
  hrTwoN : x.regs rTwoN = 2 * inst.n
  /-- Register `rLim` holds `0` if `s = t` and `n - 2` otherwise. -/
  hrLim : x.regs rLim = if inst.s = inst.t then 0 else inst.n - 2
  /-- Register `rCapBase` holds `4`. -/
  hrCapBase : x.regs rCapBase = 4
  /-- Register `baseF` holds `fBase n`. -/
  hbaseF : x.regs baseF = fBase inst.n
  /-- Register `baseE` holds `eBase n`. -/
  hbaseE : x.regs baseE = eBase inst.n
  /-- Register `baseH` holds `hBase n`. -/
  hbaseH : x.regs baseH = hBase inst.n
  /-- Register `baseC` holds `cBase n`. -/
  hbaseC : x.regs baseC = cBase inst.n
  /-- Register `baseO` holds `oBase n`. -/
  hbaseO : x.regs baseO = oBase inst.n
  /-- Register `outBase` holds `outAddr n`. -/
  houtBase : x.regs outBase = outAddr inst.n
  /-- Input memory below `fBase n` is preserved. -/
  mem_input : ∀ a < fBase inst.n, x.mem a = (Data.init inst.encode : Data 32).mem a

theorem CtxInv.cap_eq {inst : Instance} {x : Data 32} (hx : CtxInv inst x)
    (u v : Fin inst.n) : x.mem (4 + (u.val * inst.n + v.val)) = inst.cap u v := by
  have huv := List.mul_add_lt_sq u.isLt v.isLt
  rw [hx.mem_input _ (by wram_omega)]
  exact init_mem_cap inst u v

theorem fits_addrBound {inst : Instance} {w : ℕ} (hw : Fits w inst.wordBound) :
    Fits w (4 * (inst.n * inst.n) + 10 * inst.n + 16) :=
  hw.of_le (by
    unfold Instance.wordBound
    nlinarith)

theorem fits_two_maxCap {inst : Instance} {w : ℕ} (hw : Fits w inst.wordBound) :
    Fits w (2 * inst.maxCap) :=
  hw.of_le (by
    unfold Instance.wordBound
    nlinarith [inst.s.pos])

theorem fits_n_maxCap {inst : Instance} {w : ℕ} (hw : Fits w inst.wordBound) :
    Fits w (inst.n * inst.maxCap) :=
  hw.of_le (by
    unfold Instance.wordBound
    nlinarith)

theorem fits_resCap {inst : Instance} {w : ℕ} (hw : Fits w inst.wordBound)
    (f : inst.toNetwork.Preflow) (u v : Fin inst.n) :
    Fits w (inst.cap u v - f u v) ∧ Fits w (f.resCap u v) := by
  have := fits_two_maxCap hw
  have := inst.cap_le_maxCap u v
  have := resCap_le_two_maxCap inst f u v
  exact ⟨by fits, by fits⟩

theorem outerPot_step_le (n o₁ o₂ p₁ p₂ m₁ m₂ r₁ r₂ do' dr T_br : ℕ)
    (ho : o₁ = do' + o₂) (hp : p₂ ≤ p₁) (hm : m₂ + 1 ≤ m₁) (hr : r₁ = dr + r₂)
    (hT : T_br ≤ 3 + (8 * n + 7) * dr) :
    56 * o₂ + 32 * p₂ + 22 * m₂ + (33 * n + 38) * r₂ +
        (2 + (2 + 56 * do' + 32 * (p₁ - p₂) + (25 * n + 30) * dr + 9 + T_br)) ≤
      56 * o₁ + 32 * p₁ + 22 * m₁ + (33 * n + 38) * r₁ := by
  nlinarith [Nat.sub_add_cancel hp]

theorem outerPot_init_le (n ops pot meas rel : ℕ)
    (hrel : rel ≤ 2 * n ^ 2) (hpot : pot ≤ 2 * n ^ 3) (hmeas : meas ≤ 2 * n ^ 3)
    (hops : ops ≤ 4 * n ^ 3) :
    56 * ops + 32 * pot + 22 * meas + (33 * n + 38) * rel + 2 ≤
      590 * n ^ 3 + 76 * n ^ 2 + 2 := by
  nlinarith

theorem min_reg_exec {r : ℕ} {w : ℕ} (c a b : Fin r) (x : Data r) :
    ExecWithin (B := .standard) w (ram[ if a < b then [ c ← a ] else [ c ← b ] ]) x
      (x.set c (min (x.regs a) (x.regs b))) 3 := by
  refine WP.execWithin ?_
  by_cases hlt : x.regs a < x.regs b
  · rw [min_eq_left hlt.le]
    wram_exec [hlt]
    rfl
  · rw [min_eq_right (not_lt.mp hlt)]
    wram_exec [hlt]
    rfl

/-- In-memory representation of a `CAState` (`flow`, `excess`, `height`, `cur`). -/
structure CAMem (inst : Instance) (s : CAState inst.toNetwork) (mem : ℕ → ℕ) : Prop where
  /-- Flow matrix stored row-major at `fBase n`. -/
  hflow : ∀ u v : Fin inst.n, mem (fBase inst.n + (u.val * inst.n + v.val)) = s.pr.flow u v
  /-- Non-source excesses stored at `eBase n`. -/
  hexcess : ∀ v : Fin inst.n, v ≠ inst.s →
    mem (eBase inst.n + v.val) = (s.pr.flow.excess v).toNat
  /-- Heights stored at `hBase n`. -/
  hheight : ∀ v : Fin inst.n, mem (hBase inst.n + v.val) = s.pr.height v
  /-- Current-arc indices stored at `cBase n` matching `s.cur`. -/
  hcur : ∀ v : Fin inst.n, ∃ k ≤ inst.n,
    mem (cBase inst.n + v.val) = k ∧ s.cur v = (List.finRange inst.n).drop k

theorem CAMem.of_mem_eq {inst : Instance} {s : CAState inst.toNetwork} {m₁ m₂ : ℕ → ℕ}
    (h : CAMem inst s m₁)
    (hm : ∀ a, fBase inst.n ≤ a → a < oBase inst.n → m₂ a = m₁ a) :
    CAMem inst s m₂ :=
  { hflow := fun u v =>
      (hm _ (by omega)
        (by
          have := List.mul_add_lt_sq u.isLt v.isLt
          wram_omega)).trans (h.hflow u v)
    hexcess := fun v hv =>
      (hm _ (by wram_omega) (by
        have := v.isLt
        wram_omega)).trans (h.hexcess v hv)
    hheight := fun v => (hm _ (by wram_omega) (by
        have := v.isLt
        wram_omega)).trans (h.hheight v)
    hcur := fun v => by
      obtain ⟨k, hk, hm1, hdrop⟩ := h.hcur v
      exact ⟨k, hk, (hm _ (by wram_omega) (by
        have := v.isLt
        wram_omega)).trans hm1, hdrop⟩ }

theorem CAMem.update_cur {inst : Instance} {s : CAState inst.toNetwork} {m : ℕ → ℕ}
    (h : CAMem inst s m) (u : Fin inst.n) {k : ℕ} (hk : k ≤ inst.n) :
    CAMem inst ⟨s.pr, Function.update s.cur u ((List.finRange inst.n).drop k)⟩
      (Function.update m (cBase inst.n + u.val) k) :=
  { hflow := fun a b => by update_simp using h.hflow a b
    hexcess := fun v hv => by update_simp using h.hexcess v hv
    hheight := fun v => by update_simp using h.hheight v
    hcur := fun v => by
      by_cases hvu : v = u
      · subst hvu
        exact ⟨k, hk, by update_simp, by update_simp⟩
      · obtain ⟨j, hj, hjm, hdrop⟩ := h.hcur v
        exact ⟨j, hj, by update_simp using hjm, by update_simp using hdrop⟩ }

theorem CAMem.relabel {inst : Instance} {s : CAState inst.toNetwork} {m : ℕ → ℕ}
    (h : CAMem inst s m) (u : Fin inst.n) :
    CAMem inst ⟨s.pr.apply (.relabel u), Function.update s.cur u (defaultAdj inst.n u)⟩
      (Function.update
        (Function.update m (hBase inst.n + u.val) ((s.pr.apply (.relabel u)).height u))
        (cBase inst.n + u.val) 0) := by
  have hca_h : CAMem inst ⟨s.pr.apply (.relabel u), s.cur⟩
      (Function.update m (hBase inst.n + u.val) ((s.pr.apply (.relabel u)).height u)) :=
    { hflow := fun a b => by update_simp using h.hflow a b
      hexcess := fun v hv => by update_simp using h.hexcess v hv
      hheight := fun v => by
        by_cases hvu : v = u
        · subst hvu
          update_simp
        · update_simp
          rw [h.hheight v]
          exact (Preflow.relabel_of_ne _ _ hvu).symm
      hcur := fun v => by
        obtain ⟨j, hj, hjm, hdrop⟩ := h.hcur v
        exact ⟨j, hj, by update_simp using hjm, hdrop⟩ }
  exact hca_h.update_cur u (Nat.zero_le _)

theorem CAMem.push {inst : Instance} {s : CAState inst.toNetwork} {m mem : ℕ → ℕ}
    (h : CAMem inst s m) (u v : Fin inst.n)
    (hagree : ∀ a, a < eBase inst.n ∨ hBase inst.n ≤ a →
      mem a = Function.update (Function.update (Function.update m
        (fBase inst.n + (v.val * inst.n + u.val)) (s.pr.flow.push u v v u))
        (fBase inst.n + (u.val * inst.n + v.val)) (s.pr.flow.push u v u v))
        (eBase inst.n + u.val) ((s.pr.flow.push u v).excess u).toNat a)
    (hex : ∀ w : Fin inst.n, w ≠ inst.s →
      mem (eBase inst.n + w.val) = ((s.pr.flow.push u v).excess w).toNat) :
    CAMem inst ⟨s.pr.apply (.push u v), s.cur⟩ mem ∧
      ∀ a, a < fBase inst.n ∨ hBase inst.n ≤ a → mem a = m a := by
  have hout : ∀ a, a < fBase inst.n ∨ hBase inst.n ≤ a → mem a = m a := fun a ha => by
    rw [hagree _ (ha.imp (by wram_omega) id)]
    update_simp
  refine ⟨{ hflow := fun a b => by
              have := List.mul_add_lt_sq a.isLt b.isLt
              rw [hagree _ (Or.inl (by wram_omega))]
              by_cases hab : a = u ∧ b = v
              · obtain ⟨rfl, rfl⟩ := hab
                update_simp
              · by_cases hba : a = v ∧ b = u
                · obtain ⟨rfl, rfl⟩ := hba
                  update_simp
                · update_simp
                  rw [h.hflow a b]
                  change s.pr.flow a b =
                    Preflow.pushFun s.pr.flow u v (s.pr.flow.pushAmount u v) a b
                  simp [Preflow.pushFun, hab, hba]
            hexcess := hex
            hheight := fun w => (hout _ (Or.inr (by omega))).trans (h.hheight w)
            hcur := fun w => by
              obtain ⟨k, hk, hkm, hdrop⟩ := h.hcur w
              exact ⟨k, hk, (hout _ (Or.inr (by wram_omega))).trans hkm, hdrop⟩ }, hout⟩

theorem caMem_unique {inst : Instance} {s₁ s₂ : CAState inst.toNetwork} {m : ℕ → ℕ}
    (h₁ : CAMem inst s₁ m) (h₂ : CAMem inst s₂ m) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨f₁, h₁'⟩, c₁⟩
  rcases s₂ with ⟨⟨f₂, h₂'⟩, c₂⟩
  congr 1
  · congr 1
    · exact Preflow.ext (funext fun u => funext fun v => (h₁.hflow u v).symm.trans (h₂.hflow u v))
    · exact funext fun v => (h₁.hheight v).symm.trans (h₂.hheight v)
  · exact funext fun v => by
      obtain ⟨k₁, _, hm₁, hd₁⟩ := h₁.hcur v
      obtain ⟨k₂, _, hm₂, hd₂⟩ := h₂.hcur v
      exact (hd₁.trans (congrArg (List.drop · _) (hm₁.symm.trans hm₂))).trans hd₂.symm

/-- In-memory representation of the active vertex list `done ++ todo` and cursor `rPos`. -/
structure OrderMem (inst : Instance) (done todo : List (Fin inst.n)) (x : Data 32) : Prop where
  /-- Register `rPos` equals `done.length`. -/
  hrPos : x.regs rPos = done.length
  /-- Active list length equals `n - 2`. -/
  hlen : (done ++ todo).length = inst.n - 2
  /-- Active list entries stored at `oBase n`. -/
  hmem : ∀ (i : ℕ) (hi : i < (done ++ todo).length),
    x.mem (oBase inst.n + i) = ((done ++ todo)[i]'hi).val

/-- Combined outer invariant at step boundaries of `outerCode`. -/
structure RTFMem (inst : Instance) (st : RTFState inst.toNetwork) (x : Data 32) : Prop where
  /-- Pure relabel-to-front invariant. -/
  hinv : RTFInv (defaultAdj inst.n) st
  /-- Current-arc state memory representation. -/
  hca : CAMem inst st.ca x.mem
  /-- Active-vertex order array representation. -/
  hord : OrderMem inst st.done st.todo x

theorem rtfMem_unique {inst : Instance} {st₁ st₂ : RTFState inst.toNetwork} {x : Data 32}
    (h₁ : RTFMem inst st₁ x) (h₂ : RTFMem inst st₂ x) : st₁ = st₂ := by
  rcases st₁ with ⟨ca₁, done₁, todo₁⟩
  rcases st₂ with ⟨ca₂, done₂, todo₂⟩
  have hcat : done₁ ++ todo₁ = done₂ ++ todo₂ :=
    List.ext_getElem (h₁.hord.hlen.trans h₂.hord.hlen.symm) fun i hi₁ hi₂ =>
      Fin.ext ((h₁.hord.hmem i hi₁).symm.trans (h₂.hord.hmem i hi₂))
  obtain ⟨hd, ht⟩ := List.append_inj hcat (h₁.hord.hrPos.symm.trans h₂.hord.hrPos)
  simp only [RTFState.mk.injEq]
  exact ⟨caMem_unique h₁.hca h₂.hca, hd, ht⟩

end Invariants

/-! ### Shared WP helpers -/

theorem WP.of_fillConst {w b k val : ℕ} {m : ℕ → ℕ}
    {base len vreg one idx addr : Fin 32} {x : Data 32} {Q : Data 32 → ℕ → Prop}
    (hm : x.mem = m) (hb : x.regs base = b) (hk : x.regs len = k)
    (hv : x.regs vreg = val) (h1 : x.regs one = 1)
    (hfit_end : Fits w (b + k)) (hfit_len : Fits w k)
    (hib : idx ≠ base := by decide) (hil : idx ≠ len := by decide)
    (hiv : idx ≠ vreg := by decide) (hio : idx ≠ one := by decide)
    (hab : addr ≠ base := by decide) (hal : addr ≠ len := by decide)
    (hav : addr ≠ vreg := by decide) (hao : addr ≠ one := by decide)
    (hai : addr ≠ idx := by decide)
    (hQ : ∀ r, Q (x.havoc (fillConst base len vreg one idx addr) r (fill m b k val))
      (5 * k + 3)) :
    WP w (fillConst base len vreg one idx addr) x Q := by
  obtain ⟨y, hy, -, -, hmem⟩ := fillConst_exec hib hil hiv hio hab hal hav hao hai h1
    (hb ▸ hk ▸ hfit_end) (hk ▸ hfit_len)
  have he := hy.within.eq_havoc
  rw [hmem, hm, hb, hk, hv] at he
  exact WP.of_execWithin (hk ▸ hy.within) (he ▸ hQ y.regs)

theorem resCapCodeOf_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (rV : Fin 32)
    (hV_a : rV ≠ rAddr := by decide) (hV_a2 : rV ≠ rAddr2 := by decide)
    (hV_rc : rV ≠ rRc := by decide) (hV_val : rV ≠ rVal := by decide)
    {u v : Fin inst.n} {s : CAState inst.toNetwork}
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s x.mem)
    (hxu : x.regs rU = u.val) (hxv : x.regs rV = v.val) :
    ∃ y, ExecWithin w (resCapCodeOf rV) x y 12 ∧
      y.mem = x.mem ∧ y.regs rRc = s.pr.flow.resCap u v := by
  have hfa := fits_addrBound hw
  have huv_sq := List.mul_add_lt_sq u.isLt v.isLt
  have hvu_sq := List.mul_add_lt_sq v.isLt u.isLt
  obtain ⟨hf_rem, hf_rc⟩ := fits_resCap hw s.pr.flow u v
  have hrc_eq : inst.cap u v - s.pr.flow u v + s.pr.flow v u = s.pr.flow.resCap u v := rfl
  wram_exec * [resCapCodeOf, hx.cap_eq u v, hxca.hflow u v, hxca.hflow v u,
    s.pr.flow.le_cap u v, hrc_eq]
  exact ⟨rfl, by wram_simp⟩

end Cslib.Algorithms.WordRAM.PushRelabel.Internal
