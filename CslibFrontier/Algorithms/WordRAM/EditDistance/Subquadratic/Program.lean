/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.Params
public import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Deterministic 38-Register Four-Russians Word-RAM Program

Defines the named 38-register layout (`FourRussiansReg`), fixed `Code .standard 38` subroutines
(`FourRussiansCode`), and compiled program `fourRussiansEditDistProgram` for Masek–Paterson
Four-Russians edit distance, proves width-obliviousness (`¬ReadsWidth`) and determinism
(`IsRandFree`), and verifies the shared setup (`exec_setupCode`), single-cell update
(`exec_cellStepCode`), and base-`3` digit-unpacking (`exec_unpackBase3Digits`) primitives used by
the three parallel phase-execution submodules.

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansCode.setupCode`,
  `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansCode.buildTablesCode`,
  `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansCode.packBlocksCode`,
  `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansCode.radixAccumStep`,
  `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansCode.tileBlocksCode`,
  `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansCode.remainderAndSumCode`: exposed
  `Code .standard 38` phase subroutines.
* `Cslib.Algorithms.WordRAM.EditDistance.fourRussiansEditDistCode`,
  `Cslib.Algorithms.WordRAM.EditDistance.fourRussiansEditDistProgram`: structured and compiled
  38-register standard-basis Word-RAM program outputting `editDist Costs.unit` in `R[0]`.
* `Cslib.Algorithms.WordRAM.EditDistance.LayoutRegs`: invariant holding all precomputed parameter
  and base-address registers across execution phases.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.not_readsWidth_fourRussiansEditDistProgram`,
  `Cslib.Algorithms.WordRAM.EditDistance.isRandFree_fourRussiansEditDistProgram`: width-blindness
  and determinism of the compiled flat program.
* `Cslib.Algorithms.WordRAM.EditDistance.exec_setupCode`, `exec_cellStepCode`,
  `exec_unpackBase3Digits`: verified setup and shared execution primitives.
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.WordRAM
open FourRussiansTiling

attribute [local wram_arith] baseBufHAddr baseTHAddr baseTVAddr baseUAddr baseVAddr baseHAddr
  baseHRowAddr workspaceBound

/-! ## Register Layout -/

namespace FourRussiansReg

/-- Output register `R[0]` holding `editDist Costs.unit I.src I.tgt` on termination. -/
abbrev regAns : Fin 38 := 0
/-- Constant register `0`. -/
abbrev rZero : Fin 38 := 1
/-- Constant register `1`. -/
abbrev rOne : Fin 38 := 2
/-- Constant register `2`. -/
abbrev rTwo : Fin 38 := 3
/-- Constant register `3`. -/
abbrev rThree : Fin 38 := 4
/-- Register holding alphabet size `σ`. -/
abbrev rSigma : Fin 38 := 5
/-- Register holding source length `m`. -/
abbrev rM : Fin 38 := 6
/-- Register holding target length `n`. -/
abbrev rN : Fin 38 := 7
/-- Register holding block size `t = blockSize σ m n`. -/
abbrev rT : Fin 38 := 8
/-- Register holding `3 ^ t`. -/
abbrev rP3 : Fin 38 := 9
/-- Register holding `σ ^ t`. -/
abbrev rPS : Fin 38 := 10
/-- Register holding lookup-table size `S = (3 ^ t · σ ^ t)²`. -/
abbrev rS : Fin 38 := 11
/-- Register holding source block count `P = ⌊m / t⌋`. -/
abbrev rP : Fin 38 := 12
/-- Register holding target block count `Q = ⌈n / t⌉`. -/
abbrev rQ : Fin 38 := 13
/-- Register holding base address `4` of `x`. -/
abbrev rBaseX : Fin 38 := 14
/-- Register holding base address `4 + m` of `y`. -/
abbrev rBaseY : Fin 38 := 15
/-- Register holding `baseBufHAddr m n`. -/
abbrev rBaseBufH : Fin 38 := 16
/-- Register holding `baseTHAddr σ m n`. -/
abbrev rBaseTH : Fin 38 := 17
/-- Register holding `baseTVAddr σ m n`. -/
abbrev rBaseTV : Fin 38 := 18
/-- Register holding `baseUAddr σ m n`. -/
abbrev rBaseU : Fin 38 := 19
/-- Register holding `baseVAddr σ m n`. -/
abbrev rBaseV : Fin 38 := 20
/-- Register holding `baseHAddr σ m n`. -/
abbrev rBaseH : Fin 38 := 21
/-- Register holding `baseHRowAddr σ m n`. -/
abbrev rBaseHRow : Fin 38 := 22
/-- Outer loop index register. -/
abbrev rIdx : Fin 38 := 23
/-- Row counter / inner loop index register. -/
abbrev rRow : Fin 38 := 24
/-- Column counter register. -/
abbrev rCol : Fin 38 := 25
/-- Remaining source-block radix word register. -/
abbrev rRemU : Fin 38 := 26
/-- Current target-block code register. -/
abbrev rVCode : Fin 38 := 27
/-- Remaining target/horizontal radix word register. -/
abbrev rRemV : Fin 38 := 28
/-- Remaining vertical-difference radix word register. -/
abbrev rRemVIn : Fin 38 := 29
/-- Output packed-word / sum accumulator register. -/
abbrev rOutCode : Fin 38 := 30
/-- Current radix power register. -/
abbrev rPow : Fin 38 := 31
/-- Current source symbol register. -/
abbrev rA : Fin 38 := 32
/-- Current target symbol / scratch register. -/
abbrev rB : Fin 38 := 33
/-- Current vertical shifted-difference register. -/
abbrev rVCur : Fin 38 := 34
/-- Current horizontal shifted-difference register. -/
abbrev rHIn : Fin 38 := 35
/-- Single-cell diagonal increment / scratch register. -/
abbrev rDelta : Fin 38 := 36
/-- Address and arithmetic scratch register. -/
abbrev rAddr : Fin 38 := 37

end FourRussiansReg

open FourRussiansReg

/-- Invariant asserting that all read-only parameter and base-address registers hold their
expected layout values for `(σ, m, n)`. -/
structure LayoutRegs (σ m n : ℕ) (st : Data 38) : Prop where
  /-- `rZero = 0`. -/
  zero : st.regs rZero = 0
  /-- `rOne = 1`. -/
  one : st.regs rOne = 1
  /-- `rTwo = 2`. -/
  two : st.regs rTwo = 2
  /-- `rThree = 3`. -/
  three : st.regs rThree = 3
  /-- `rSigma = σ`. -/
  rsig : st.regs rSigma = σ
  /-- `rM = m`. -/
  rm : st.regs rM = m
  /-- `rN = n`. -/
  rn : st.regs rN = n
  /-- `rT = blockSize σ m n`. -/
  rt : st.regs rT = blockSize σ m n
  /-- `rP3 = 3 ^ blockSize σ m n`. -/
  rp3 : st.regs rP3 = 3 ^ blockSize σ m n
  /-- `rPS = σ ^ blockSize σ m n`. -/
  rps : st.regs rPS = σ ^ blockSize σ m n
  /-- `rS = tableSize σ m n`. -/
  rs : st.regs rS = tableSize σ m n
  /-- `rP = m / blockSize σ m n`. -/
  rp : st.regs rP = m / blockSize σ m n
  /-- `rQ = colBlocks (blockSize σ m n) n`. -/
  rq : st.regs rQ = colBlocks (blockSize σ m n) n
  /-- `rBaseX = 4`. -/
  baseX : st.regs rBaseX = 4
  /-- `rBaseY = 4 + m`. -/
  baseY : st.regs rBaseY = 4 + m
  /-- `rBaseBufH = baseBufHAddr m n`. -/
  baseBufH : st.regs rBaseBufH = baseBufHAddr m n
  /-- `rBaseTH = baseTHAddr σ m n`. -/
  baseTH : st.regs rBaseTH = baseTHAddr σ m n
  /-- `rBaseTV = baseTVAddr σ m n`. -/
  baseTV : st.regs rBaseTV = baseTVAddr σ m n
  /-- `rBaseU = baseUAddr σ m n`. -/
  baseU : st.regs rBaseU = baseUAddr σ m n
  /-- `rBaseV = baseVAddr σ m n`. -/
  baseV : st.regs rBaseV = baseVAddr σ m n
  /-- `rBaseH = baseHAddr σ m n`. -/
  baseH : st.regs rBaseH = baseHAddr σ m n
  /-- `rBaseHRow = baseHRowAddr σ m n`. -/
  baseHRow : st.regs rBaseHRow = baseHRowAddr σ m n

/-! ## Word-RAM Subroutines -/

namespace FourRussiansCode

/-- Loop computing `⌊log₂ rAddr⌋` by repeated halving into `dst`. -/
@[expose] def log2LoopCode (dst : Fin 38) : Code .standard 38 :=
  .loop (.lt rOne rAddr) ram[ rAddr ← rAddr / rTwo; dst ← dst + rOne ]

/-- Loop computing `rP3 = 3 ^ rT` and `rPS = σ ^ rT`. -/
@[expose] def powLoopCode : Code .standard 38 :=
  .loop (.lt rIdx rT) ram[
    rP3 ← rP3 * rThree;
    rPS ← rPS * rSigma;
    rIdx ← rIdx + rOne ]

/-- Phase 1a: initialize constants, load `(σ, m, n)`, and compute `rT = blockSize σ m n`. -/
@[expose] def setupPart1Code : Code .standard 38 := ram[
  rZero ← #0;
  rOne ← #1;
  rTwo ← #2;
  rThree ← #3;
  rSigma ← *rOne;
  rM ← *rTwo;
  rN ← *rThree;
  rAddr ← rM + rN;
  rAddr ← rAddr + rTwo;
  rRow ← #0;
  ⟪log2LoopCode rRow⟫;
  rAddr ← rThree * rSigma;
  rCol ← #0;
  ⟪log2LoopCode rCol⟫;
  rCol ← rCol + rOne;
  rAddr ← rCol + rCol;
  rAddr ← rAddr + rAddr;
  rT ← rRow / rAddr;
  if rT = rZero then [ rT ← #1 ] else [ rT ← rT ] ]

/-- Phase 1b: compute table sizes, block counts `(P, Q)`, and all workspace base addresses. -/
@[expose] def setupPart2Code : Code .standard 38 := ram[
  rP3 ← #1;
  rPS ← #1;
  rIdx ← #0;
  ⟪powLoopCode⟫;
  rAddr ← rP3 * rPS;
  rS ← rAddr * rAddr;
  rP ← rM / rT;
  rAddr ← rN + rT;
  rAddr ← rAddr - rOne;
  rQ ← rAddr / rT;
  rBaseX ← #4;
  rBaseY ← rBaseX + rM;
  rBaseBufH ← rBaseY + rN;
  rBaseTH ← rBaseBufH + rT;
  rBaseTV ← rBaseTH + rS;
  rBaseU ← rBaseTV + rS;
  rBaseV ← rBaseU + rP;
  rBaseH ← rBaseV + rQ;
  rBaseHRow ← rBaseH + rQ ]

/-- Phase 1 setup code computing `t`, `3^t`, `σ^t`, `S`, `P`, `Q`, and all layout base addresses. -/
@[expose] def setupCode : Code .standard 38 := ram[
  ⟪setupPart1Code⟫;
  ⟪setupPart2Code⟫ ]

/-- Single differential DP cell update: given `rA`, `rB`, `rHIn`, `rVCur`, `rAddr`, computes
`hOut = cellHOut (rA == rB) rHIn rVCur`, stores it at `*rAddr`, and updates `rVCur` to
`cellVOut (rA == rB) rHIn rVCur`. Modifies only `rDelta`, `rB`, `rVCur`, and memory at `rAddr`. -/
@[expose] def cellStepCode : Code .standard 38 := ram[
  rDelta ← #1;
  if rA = rB then [ rDelta ← #0 ] else [ rDelta ← rDelta ];
  if rHIn = rZero then [ rDelta ← #0 ] else [ rDelta ← rDelta ];
  if rVCur = rZero then [ rDelta ← #0 ] else [ rDelta ← rDelta ];
  rDelta ← rDelta + rTwo;
  rB ← rDelta - rVCur;
  *rAddr ← rB;
  rVCur ← rDelta - rHIn ]

/-- Shared radix-accumulation step: add `valReg * rPow` into `rOutCode`, scale `rPow` by `baseReg`,
and increment `idxReg`. -/
@[expose] def radixAccumStep (valReg baseReg idxReg : Fin 38) : Code .standard 38 := ram[
  rAddr ← valReg * rPow;
  rOutCode ← rOutCode + rAddr;
  rPow ← rPow * baseReg;
  idxReg ← idxReg + rOne ]

/-- Single step unpacking one base-`3` trit from `rRemV` into `rBaseBufH + rCol`. -/
@[expose] def unpackBufHBody : Code .standard 38 := ram[
  rHIn ← rRemV % rThree;
  rRemV ← rRemV / rThree;
  rAddr ← rBaseBufH + rCol;
  *rAddr ← rHIn;
  rCol ← rCol + rOne ]

/-- Unpack `t` base-`3` trits of `rRemV` into the scratch buffer `bufH`. -/
@[expose] def unpackBufHCode : Code .standard 38 := ram[
  rCol ← #0;
  while rCol < rT do [ ⟪unpackBufHBody⟫ ] ]

/-- Inner column step during table precomputation. -/
@[expose] def precompInnerBody : Code .standard 38 := ram[
  rB ← rRemV % rSigma;
  rRemV ← rRemV / rSigma;
  rAddr ← rBaseBufH + rCol;
  rHIn ← *rAddr;
  ⟪cellStepCode⟫;
  rCol ← rCol + rOne ]

/-- Inner column loop over `0, …, t - 1` during table precomputation. -/
@[expose] def precompInnerLoopCode : Code .standard 38 :=
  .loop (.lt rCol rT) precompInnerBody

/-- Outer row step during table precomputation. -/
@[expose] def precompOuterBody : Code .standard 38 := ram[
  rA ← rRemU % rSigma;
  rRemU ← rRemU / rSigma;
  rVCur ← rRemVIn % rThree;
  rRemVIn ← rRemVIn / rThree;
  rRemV ← rVCode;
  rCol ← #0;
  ⟪precompInnerLoopCode⟫;
  ⟪radixAccumStep rVCur rThree rRow⟫ ]

/-- Outer row loop over `0, …, t - 1` evaluating one `t × t` block transition. -/
@[expose] def precompOuterLoopCode : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rRow ← #0;
  while rRow < rT do [ ⟪precompOuterBody⟫ ] ]

/-- Single step packing one trit from `bufH` into `rOutCode`. -/
@[expose] def packBufHBody : Code .standard 38 := ram[
  rAddr ← rBaseBufH + rCol;
  rHIn ← *rAddr;
  ⟪radixAccumStep rHIn rThree rCol⟫ ]

/-- Pack the `t` horizontal differences in `bufH` into a base-`3` word in `rOutCode`. -/
@[expose] def packBufHCode : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rCol ← #0;
  while rCol < rT do [ ⟪packBufHBody⟫ ] ]

/-- One table-precomputation iteration filling `tableH[rIdx]` and `tableV[rIdx]`. -/
@[expose] def buildTablesBody : Code .standard 38 := ram[
  rRemVIn ← rIdx % rP3;
  rAddr ← rIdx / rP3;
  rRemV ← rAddr % rP3;
  rAddr ← rAddr / rP3;
  rVCode ← rAddr % rPS;
  rRemU ← rAddr / rPS;
  ⟪unpackBufHCode⟫;
  ⟪precompOuterLoopCode⟫;
  rAddr ← rBaseTV + rIdx;
  *rAddr ← rOutCode;
  ⟪packBufHCode⟫;
  rAddr ← rBaseTH + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

/-- Phase 2 code precomputing all `S = (3σ)^{2t}` entries of `tableH` and `tableV`. -/
@[expose] def buildTablesCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rS do [ ⟪buildTablesBody⟫ ] ]

/-- Generic outer loop body packing one length-`t` block into `baseReg + rIdx`. -/
@[expose] def packBlockBody (baseReg : Fin 38)
    (innerBody : Code .standard 38) : Code .standard 38 := ram[
  rOutCode ← #0;
  rPow ← #1;
  rCol ← #0;
  rRow ← rIdx * rT;
  while rCol < rT do [ ⟪innerBody⟫ ];
  rAddr ← baseReg + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

/-- Generic block-packing loop packing `limReg` consecutive length-`t` blocks into `baseReg`. -/
@[expose] def packBlocksCode (limReg baseReg : Fin 38)
    (innerBody : Code .standard 38) : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < limReg do [ ⟪packBlockBody baseReg innerBody⟫ ] ]

/-- Inner step packing one source symbol into `rOutCode`. -/
@[expose] def packUInnerBody : Code .standard 38 := ram[
  rAddr ← rRow + rCol;
  rAddr ← rBaseX + rAddr;
  rA ← *rAddr;
  ⟪radixAccumStep rA rSigma rCol⟫ ]

/-- Outer loop body packing source block `rIdx` into `U[rIdx]`. -/
@[expose] def packUBody : Code .standard 38 :=
  packBlockBody rBaseU packUInnerBody

/-- Phase 3 code packing `P = ⌊m / t⌋` source blocks into `U`. -/
@[expose] def packUCode : Code .standard 38 :=
  packBlocksCode rP rBaseU packUInnerBody

/-- Inner step packing one zero-padded target symbol into `rOutCode`. -/
@[expose] def packVInnerBody : Code .standard 38 := ram[
  rAddr ← rRow + rCol;
  if rAddr < rN then [
    rAddr ← rBaseY + rAddr;
    rB ← *rAddr
  ] else [
    rB ← #0
  ];
  ⟪radixAccumStep rB rSigma rCol⟫ ]

/-- Outer loop body packing padded target block `rIdx` into `V[rIdx]`. -/
@[expose] def packVBody : Code .standard 38 :=
  packBlockBody rBaseV packVInnerBody

/-- Phase 4 code packing `Q = ⌈n / t⌉` padded target blocks into `V`. -/
@[expose] def packVCode : Code .standard 38 :=
  packBlocksCode rQ rBaseV packVInnerBody

/-- Single step initializing `H[rIdx]` to all-`2`s (`3 ^ t - 1`). -/
@[expose] def initHBody : Code .standard 38 := ram[
  rAddr ← rBaseH + rIdx;
  *rAddr ← rOutCode;
  rIdx ← rIdx + rOne ]

/-- Phase 5 code initializing all `Q` entries of `H` to `3 ^ t - 1`. -/
@[expose] def initHCode : Code .standard 38 := ram[
  rOutCode ← rP3 - rOne;
  rIdx ← #0;
  while rIdx < rQ do [ ⟪initHBody⟫ ] ]

/-- Inner `O(1)` table-lookup step advancing one `t × t` block in Phase 6. -/
@[expose] def tileInnerBody : Code .standard 38 := ram[
  rAddr ← rBaseV + rRow;
  rVCode ← *rAddr;
  rAddr ← rBaseH + rRow;
  rRemV ← *rAddr;
  rAddr ← rRemU * rPS;
  rAddr ← rAddr + rVCode;
  rAddr ← rAddr * rP3;
  rAddr ← rAddr + rRemV;
  rAddr ← rAddr * rP3;
  rAddr ← rAddr + rRemVIn;
  rDelta ← rBaseTH + rAddr;
  rHIn ← *rDelta;
  rDelta ← rBaseTV + rAddr;
  rRemVIn ← *rDelta;
  rDelta ← rBaseH + rRow;
  *rDelta ← rHIn;
  rRow ← rRow + rOne ]

/-- Outer block-row sweep across all `Q` column blocks in Phase 6. -/
@[expose] def tileOuterBody : Code .standard 38 := ram[
  rAddr ← rBaseU + rIdx;
  rRemU ← *rAddr;
  rRemVIn ← rP3 - rOne;
  rRow ← #0;
  while rRow < rQ do [ ⟪tileInnerBody⟫ ];
  rIdx ← rIdx + rOne ]

/-- Phase 6 code evaluating the `P × Q` block grid via table lookups. -/
@[expose] def tileBlocksCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rP do [ ⟪tileOuterBody⟫ ] ]

/-- Inner step unpacking one base-`3` trit into `HRow[rRow + rCol]`. -/
@[expose] def unpackHInnerBody : Code .standard 38 := ram[
  rHIn ← rRemV % rThree;
  rRemV ← rRemV / rThree;
  rAddr ← rRow + rCol;
  rAddr ← rBaseHRow + rAddr;
  *rAddr ← rHIn;
  rCol ← rCol + rOne ]

/-- Outer step unpacking block `H[rIdx]` into `HRow[rIdx * t .. rIdx * t + t - 1]`. -/
@[expose] def unpackHBody : Code .standard 38 := ram[
  rAddr ← rBaseH + rIdx;
  rRemV ← *rAddr;
  rRow ← rIdx * rT;
  rCol ← #0;
  while rCol < rT do [ ⟪unpackHInnerBody⟫ ];
  rIdx ← rIdx + rOne ]

/-- Phase 7 code unpacking all `Q` packed horizontal-difference blocks into `HRow`. -/
@[expose] def unpackHCode : Code .standard 38 := ram[
  rIdx ← #0;
  while rIdx < rQ do [ ⟪unpackHBody⟫ ] ]

/-- Inner single-column update during the `< t` remainder rows of Phase 8. -/
@[expose] def remInnerBody : Code .standard 38 := ram[
  rAddr ← rBaseY + rRow;
  rB ← *rAddr;
  rAddr ← rBaseHRow + rRow;
  rHIn ← *rAddr;
  ⟪cellStepCode⟫;
  rRow ← rRow + rOne ]

/-- Outer single-row sweep for one remainder row `rIdx` in Phase 8. -/
@[expose] def remOuterBody : Code .standard 38 := ram[
  rAddr ← rBaseX + rIdx;
  rA ← *rAddr;
  rVCur ← #2;
  rRow ← #0;
  while rRow < rN do [ ⟪remInnerBody⟫ ];
  rIdx ← rIdx + rOne ]

/-- Single-column addition accumulating `HRow[rRow]` into `rOutCode`. -/
@[expose] def finalSumBody : Code .standard 38 := ram[
  rAddr ← rBaseHRow + rRow;
  rHIn ← *rAddr;
  rOutCode ← rOutCode + rHIn;
  rRow ← rRow + rOne ]

/-- Phase 8 code sweeping the `< t` remainder rows and summing the final horizontal differences
into `regAns`. -/
@[expose] def remainderAndSumCode : Code .standard 38 := ram[
  rIdx ← rP * rT;
  while rIdx < rM do [ ⟪remOuterBody⟫ ];
  rOutCode ← rM;
  rRow ← #0;
  while rRow < rN do [ ⟪finalSumBody⟫ ];
  regAns ← rOutCode - rN ]

end FourRussiansCode

open FourRussiansCode

/-- Complete structured 38-register Masek–Paterson Four-Russians Word-RAM edit-distance program,
leaving `editDist Costs.unit I.src I.tgt` in register `regAns` (`R[0]`). -/
@[expose] def fourRussiansEditDistCode : Code .standard 38 := ram[
  ⟪setupCode⟫;
  ⟪buildTablesCode⟫;
  ⟪packUCode⟫;
  ⟪packVCode⟫;
  ⟪initHCode⟫;
  ⟪tileBlocksCode⟫;
  ⟪unpackHCode⟫;
  ⟪remainderAndSumCode⟫ ]

/-- Compiled flat `Basis.standard` 38-register Word-RAM program halting with
`editDist Costs.unit I.src I.tgt` in register `regAns` (`R[0]`). -/
@[expose] def fourRussiansEditDistProgram : Program .standard 38 :=
  fourRussiansEditDistCode.program regAns

/-- `fourRussiansEditDistCode` never reads the physical word size `width%`. -/
private theorem not_readsWidth_fourRussiansEditDistCode :
    ¬fourRussiansEditDistCode.ReadsWidth := by decide

/-- The compiled flat program `fourRussiansEditDistProgram` never reads `width%`. -/
theorem not_readsWidth_fourRussiansEditDistProgram :
    ¬fourRussiansEditDistProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_fourRussiansEditDistCode regAns

/-- `fourRussiansEditDistCode` is completely deterministic (`rand`-free). -/
private theorem isRandFree_fourRussiansEditDistCode :
    fourRussiansEditDistCode.IsRandFree := by decide

/-- The compiled flat program `fourRussiansEditDistProgram` is deterministic (`rand`-free). -/
theorem isRandFree_fourRussiansEditDistProgram :
    fourRussiansEditDistProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_fourRussiansEditDistCode

/-! ## Setup, Single-Cell, and Base-3 Unpacking Verification -/

private theorem exec_log2LoopCode {w n : ℕ} (dst : Fin 38)
    (hd1 : dst ≠ rOne) (hd2 : dst ≠ rTwo) (hda : dst ≠ rAddr)
    {x : Data 38} (hn : 1 ≤ n)
    (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2)
    (ha : x.regs rAddr = n) (hd : x.regs dst = 0)
    (hn_fit : Fits w n) (hlg_fit : Fits w (Nat.log 2 n)) :
    ∃ y, ExecWithin w (log2LoopCode dst) x y (4 * Nat.log 2 n + 2) ∧
      y.mem = x.mem ∧ y.regs dst = Nat.log 2 n := by
  let I (y : Data 38) : Prop :=
    y.mem = x.mem ∧ 1 ≤ y.regs rAddr ∧ y.regs rAddr ≤ n ∧
    y.regs dst + Nat.log 2 (y.regs rAddr) = Nat.log 2 n
  let body : Code .standard 38 := ram[ rAddr ← rAddr / rTwo; dst ← dst + rOne ]
  have h1p : body.Preserves rOne := by
    simp only [body, Code.Preserves, Op.dest, Op.bin]
    exact ⟨by decide, by simpa⟩
  have h2p : body.Preserves rTwo := by
    simp only [body, Code.Preserves, Op.dest, Op.bin]
    exact ⟨by decide, by simpa⟩
  have hrap : ¬body.Preserves rAddr := by simp [body, Code.Preserves]
  have hdp : ¬body.Preserves dst := by simp [body, Code.Preserves]
  refine WP.exists_execWithin ?_
  unfold log2LoopCode
  refine WP.loop_invariant (T := 2) I (fun y => Nat.log 2 (y.regs rAddr))
    ⟨rfl, ha.symm ▸ hn, ha.le, by rw [hd, ha, Nat.zero_add]⟩ ?_ ?_
  · intro v m ⟨hym, _, hya_le, hy_sum⟩ hc
    wram_simp [Cond.holds_lt, h1p, h2p, hrap, hdp, h1, h2] at hym hya_le hy_sum hc
    have hlog : Nat.log 2 (v rAddr) = Nat.log 2 (v rAddr / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by decide) (by omega)
    wram_exec * [h1p, h2p, hrap, hdp, h1, h2]
    refine ⟨⟨by wram_simp [hym], ?_, ?_, ?_⟩, ?_⟩
    · wram_simp [hda.symm]
      omega
    · wram_simp [hda.symm]
      omega
    · wram_simp [hda.symm, hdp]
      omega
    · wram_simp [hda.symm]
      omega
  · intro v m ⟨hym, hya_ge, _, hy_sum⟩ hnc
    wram_simp [Cond.holds_lt, h1p, hrap, hdp, h1] at hym hya_ge hy_sum hnc
    have hya_eq1 : v rAddr = 1 := by omega
    rw [hya_eq1, Nat.log_one_right, Nat.add_zero] at hy_sum
    refine ⟨?_, by wram_simp [hym], by wram_simp [hdp, hy_sum]⟩
    rw [ha]
    omega

private theorem exec_powLoopCode {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {x : Data 38}
    (h1 : x.regs rOne = 1) (h3 : x.regs rThree = 3) (hsig : x.regs rSigma = σ)
    (ht : x.regs rT = blockSize σ m n) (hp3 : x.regs rP3 = 1) (hps : x.regs rPS = 1)
    (hidx : x.regs rIdx = 0) :
    ∃ y, ExecWithin w powLoopCode x y (5 * blockSize σ m n + 2) ∧
      y.mem = x.mem ∧ y.regs rP3 = 3 ^ blockSize σ m n ∧ y.regs rPS = σ ^ blockSize σ m n := by
  set t := blockSize σ m n
  have hfitP3 : Fits w (3 ^ t) := fits_pow_three hw
  have hfitPS : Fits w (σ ^ t) := fits_pow_sigma hw
  have hfitT : Fits w t := fits_blockSize hw
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    st.mem = x.mem ∧ st.regs rP3 = 3 ^ k ∧ st.regs rPS = σ ^ k
  refine WP.exists_execWithin ?_
  unfold powLoopCode
  refine WP.loop_count (N := t) (T := 3) Pinv (by decide) ht
    (by simp only [hidx, Nat.zero_le])
    ⟨rfl, by simp only [hidx, hp3, pow_zero], by simp only [hidx, hps, pow_zero]⟩ ?_ ?_
  · intro k hk _ _ hk_eq ⟨hm, hsp3, hsps⟩
    wram_simp at hk_eq hm hsp3 hsps
    have : 3 ^ k * 3 ≤ 3 ^ t := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have : σ ^ k * σ ≤ σ ^ t := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hσ (by omega)
    wram_exec * [h1, h3, hsig, hsp3, hsps, hk_eq]
    exact ⟨by wram_simp, by wram_simp [hm], by wram_simp [pow_succ], by wram_simp [pow_succ]⟩
  · intro _ _ _ ⟨hm, hyp3, hyps⟩
    refine ⟨?_, hm, hyp3, hyps⟩
    rw [hidx]
    omega

private theorem exec_setupPart1Code {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w) :
    ∃ s5, ExecWithin w setupPart1Code (.init I.encode) s5
        (4 * Nat.log 2 (I.src.length + I.tgt.length + 2) + 4 * Nat.log 2 (3 * I.sigma) + 24) ∧
      s5.mem = (Data.init I.encode : Data 38).mem ∧
      s5.regs rZero = 0 ∧ s5.regs rOne = 1 ∧ s5.regs rTwo = 2 ∧ s5.regs rThree = 3 ∧
      s5.regs rSigma = I.sigma ∧ s5.regs rM = I.src.length ∧ s5.regs rN = I.tgt.length ∧
      s5.regs rT = blockSize I.sigma I.src.length I.tgt.length := by
  dsimp only [FinAlphabetInstance.FitsWidth, workspaceBound] at hw
  set m := I.src.length
  set n := I.tgt.length
  let t := blockSize I.sigma m n
  have hσ : 1 ≤ I.sigma := I.sigma_pos
  have hm1 : (Data.init I.encode : Data 38).mem 1 = I.sigma := by
    simp [FinAlphabetInstance.encode]
  have hm2 : (Data.init I.encode : Data 38).mem 2 = m := by simp [FinAlphabetInstance.encode, m]
  have hm3 : (Data.init I.encode : Data 38).mem 3 = n := by simp [FinAlphabetInstance.encode, n]
  have hlg_le : Nat.log 2 (m + n + 2) ≤ m + n + 2 := Nat.log_le_self 2 _
  have h3s_le : 3 * I.sigma ≤ 9 * I.sigma ^ 2 := by nlinarith
  have hlg3s_le : Nat.log 2 (3 * I.sigma) ≤ 3 * I.sigma := Nat.log_le_self 2 (3 * I.sigma)
  have hb_le : alphabetBits I.sigma ≤ 3 * I.sigma + 1 := by
    dsimp only [alphabetBits]
    omega
  have h4b_le : 4 * alphabetBits I.sigma ≤ 12 * I.sigma ^ 2 + 4 := by nlinarith
  have hfb_eq : Nat.log 2 (3 * I.sigma) + 1 = alphabetBits I.sigma := rfl
  have h4b_eq : alphabetBits I.sigma + alphabetBits I.sigma +
      (alphabetBits I.sigma + alphabetBits I.sigma) = 4 * alphabetBits I.sigma := by ring
  have hdiv_le : Nat.log 2 (m + n + 2) / (4 * alphabetBits I.sigma) ≤ Nat.log 2 (m + n + 2) :=
    Nat.div_le_self _ _
  refine WP.exists_execWithin ?_
  wram_exec * [setupPart1Code, hm1, hm2, hm3]
  wram_call (exec_log2LoopCode rRow (by decide) (by decide) (by decide) (n := m + n + 2)
      (by omega) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by fits) (by fits)) framed with v₂ m₂ ⟨hm₂, hrow₂⟩
  wram_exec *
  wram_call (exec_log2LoopCode rCol (by decide) (by decide) (by decide) (n := 3 * I.sigma)
      (by omega) (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by fits) (by fits)) framed with v₄ m₄ ⟨hm₄, hcol₄⟩
  wram_exec * [hcol₄, hrow₂, hfb_eq, h4b_eq]
  · refine ⟨by wram_simp [hm₄, hm₂], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [m], by wram_simp [n], ?_⟩
    wram_simp [t, blockSize]
    dsimp only [m, n] at hc
    rw [hc]
    rfl
  · refine ⟨by wram_simp [hm₄, hm₂], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [m], by wram_simp [n], ?_⟩
    wram_simp [t, blockSize]
    exact (max_eq_right (Nat.pos_of_ne_zero hc)).symm

private theorem exec_setupPart2Code {σ m n w : ℕ} (hσ : 1 ≤ σ)
    (hw : Fits w (workspaceBound σ m n)) {s5 : Data 38}
    (h0 : s5.regs rZero = 0) (h1 : s5.regs rOne = 1) (h2 : s5.regs rTwo = 2)
    (h3 : s5.regs rThree = 3) (hsig : s5.regs rSigma = σ) (hm : s5.regs rM = m)
    (hn : s5.regs rN = n) (ht : s5.regs rT = blockSize σ m n) :
    ∃ x₁, ExecWithin w setupPart2Code s5 x₁ (5 * blockSize σ m n + 21) ∧
      x₁.mem = s5.mem ∧ LayoutRegs σ m n x₁ := by
  let t := blockSize σ m n
  have hS_le : tableSize σ m n ≤ m + n + 2 + 9 * σ ^ 2 := tableSize_le σ m n
  have : 3 ^ t * σ ^ t ≤ tableSize σ m n := Nat.le_mul_self _
  have := Nat.div_le_self m t
  have := blockSize_le_add σ m n
  have := colBlocks_le (n := n) (blockSize_pos σ m n)
  have := baseBufHAddr_add_t_le σ m n
  have := baseTHAddr_add_S_le σ m n
  have := baseTVAddr_add_S_le σ m n
  have := baseUAddr_add_P_le σ m n
  have := baseVAddr_add_Q_le σ m n
  have := baseHAddr_add_Q_le σ m n
  have hS_eq : (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) = tableSize σ m n := rfl
  have hQ_eq : (n + t - 1) / t = colBlocks t n := rfl
  have hws := hw
  dsimp only [workspaceBound] at hws
  refine WP.exists_execWithin ?_
  wram_exec * [setupPart2Code]
  wram_call (exec_powLoopCode hσ hw (by wram_simp [h1]) (by wram_simp [h3]) (by wram_simp [hsig])
      (by wram_simp [ht]) (by wram_simp) (by wram_simp) (by wram_simp)) framed
    with v₆ m₆ ⟨hm₆, hp3₆, hps₆⟩
  dsimp only [baseHAddr, baseVAddr, baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr] at *
  wram_exec * [h0, h1, h2, h3, hsig, hm, hn, ht, hp3₆, hps₆, hS_eq, hQ_eq]
  refine ⟨by wram_simp [hm₆], ?_⟩
  refine ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
    by wram_simp [hsig], by wram_simp [hm], by wram_simp [hn], by wram_simp [ht, t],
    by wram_simp [hp3₆], by wram_simp [hps₆], by wram_simp [hS_eq, t], by wram_simp [t],
    by wram_simp [hQ_eq, t], by wram_simp, by wram_simp, by wram_simp [baseBufHAddr],
    by wram_simp [baseTHAddr, baseBufHAddr, t],
    by wram_simp [baseTVAddr, baseTHAddr, baseBufHAddr, hS_eq, t],
    by wram_simp [baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr, hS_eq, t],
    by wram_simp [baseVAddr, baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr, hS_eq, t],
    by wram_simp [baseHAddr, baseVAddr, baseUAddr, baseTVAddr, baseTHAddr, baseBufHAddr,
      hS_eq, hQ_eq, t],
    by wram_simp [baseHRowAddr, baseHAddr, baseVAddr, baseUAddr, baseTVAddr, baseTHAddr,
      baseBufHAddr, hS_eq, hQ_eq, t]⟩

/-- Phase 1 execution: `setupCode` initializes all layout registers without modifying memory. -/
theorem exec_setupCode {w : ℕ} (I : FinAlphabetInstance) (hw : I.FitsWidth w) :
    ∃ x₁, ExecWithin w setupCode (.init I.encode) x₁
        (4 * Nat.log 2 (I.src.length + I.tgt.length + 2) + 4 * Nat.log 2 (3 * I.sigma) +
          5 * blockSize I.sigma I.src.length I.tgt.length + 45) ∧
      x₁.mem = (Data.init I.encode : Data 38).mem ∧
      LayoutRegs I.sigma I.src.length I.tgt.length x₁ := by
  obtain ⟨s5, he1, hm1, h0, h1, h2, h3, hsig, hm, hn, ht⟩ := exec_setupPart1Code I hw
  obtain ⟨x₁, he2, hm2, hlay⟩ := exec_setupPart2Code I.sigma_pos hw h0 h1 h2 h3 hsig hm hn ht
  exact ⟨x₁, (he1.seq he2).mono (by omega), hm2.trans hm1, hlay⟩

/-- Single differential DP cell execution: `cellStepCode` writes `cellHOut` to `*rAddr` and
updates `rVCur` to `cellVOut`. -/
theorem exec_cellStepCode {w : ℕ} {x : Data 38}
    (h0 : x.regs rZero = 0) (h2 : x.regs rTwo = 2) (hfit3 : Fits w 3) :
    ∃ y, ExecWithin w cellStepCode x y 14 ∧
      y.mem = Function.update x.mem (x.regs rAddr)
        (cellHOut (decide (x.regs rA = x.regs rB)) (x.regs rHIn) (x.regs rVCur)) ∧
      y.regs rVCur = cellVOut (decide (x.regs rA = x.regs rB)) (x.regs rHIn) (x.regs rVCur) := by
  by_cases hc1 : x.regs rA = x.regs rB <;>
    by_cases hc2 : x.regs rHIn = 0 <;>
    by_cases hc3 : x.regs rVCur = 0 <;>
    (wram_exec * [cellStepCode, h0, h2, hc1, hc2, hc3]
     refine ⟨?_, ?_⟩
     · wram_simp
       simp [cellHOut, cellDiag, hc1, hc2, hc3]
     · wram_simp
       simp [cellVOut, cellDiag, hc1, hc2, hc3])

/-- Shared base-`3` digit-unpacking loop: unpack `t = blockSize σ m n` trits of `code` from
`rRemV` into `dstBase + 0, …, dstBase + t - 1` using per-step `body` of cost `B`. -/
theorem exec_unpackBase3Digits {σ m n w code dstBase B : ℕ} {body : Code .standard 38}
    {x : Data 38} (hpres : body.Preserves rT)
    (hlay : LayoutRegs σ m n x) (hrem : x.regs rRemV = code) (hcol : x.regs rCol = 0)
    (hbody : ∀ (k : ℕ), k < blockSize σ m n → ∀ (st : Data 38),
      (∀ r, body.Preserves r → st.regs r = x.regs r) →
      st.regs rCol = k → st.regs rRemV = code / 3 ^ k →
      ∃ z, ExecWithin w body st z B ∧
        z.regs rCol = k + 1 ∧ z.regs rRemV = code / 3 ^ (k + 1) ∧
        z.mem = Function.update st.mem (dstBase + k) (code / 3 ^ k % 3)) :
    ∃ y, ExecWithin w (.loop (.lt rCol rT) body) x y (blockSize σ m n * (B + 2) + 2) ∧
      (∀ c : Fin (blockSize σ m n), y.mem (dstBase + c.val) = decodeDiff code c) ∧
      (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + blockSize σ m n) → y.mem a = x.mem a) := by
  let t := blockSize σ m n
  let Pinv (k : ℕ) (st : Data 38) : Prop :=
    st.regs rRemV = code / 3 ^ k ∧
    (∀ c < k, st.mem (dstBase + c) = code / 3 ^ c % 3) ∧
    (∀ a, ¬(dstBase ≤ a ∧ a < dstBase + t) → st.mem a = x.mem a)
  refine WP.exists_execWithin ?_
  refine WP.loop_count (N := t) (T := B) Pinv hpres hlay.rt
    (by
      rw [hcol]
      exact Nat.zero_le _)
    ⟨by wram_simp [hrem, hcol, pow_zero, Nat.div_one],
      fun _ hc => absurd (hcol ▸ hc) (Nat.not_lt_zero _),
      fun _ _ => rfl⟩ ?_ ?_
  · intro k hk v mem hk_eq ⟨hsrem, hsmem, hsout⟩
    let st := x.havoc body v mem
    have hfr : ∀ r, body.Preserves r → st.regs r = x.regs r := fun r hr => by
      simp [st, Data.havoc_regs_of_preserves hr]
    obtain ⟨z, hez, hzcol, hzrem, hzmem⟩ := hbody k hk st hfr hk_eq hsrem
    refine WP.of_execWithin hez ⟨le_rfl, hzcol, hzrem, fun c hc => ?_, fun a ha => ?_⟩
    · rw [hzmem]
      by_cases hck : c = k
      · subst hck
        update_simp
      · update_simp using hsmem c (by omega)
    · rw [hzmem]
      update_simp using hsout a ha
  · intro _ _ _ ⟨_, hymem, hyout⟩
    exact ⟨by simp [hcol, t], fun c => hymem c.val c.isLt, hyout⟩

end Cslib.Algorithms.WordRAM.EditDistance
