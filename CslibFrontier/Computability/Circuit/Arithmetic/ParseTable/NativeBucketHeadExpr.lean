/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalBucketScalars
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketInput

/-!
# The head of a cursor-zero bucket as scalar expressions

A cursor-zero bucket of the butterfly network of #8623 starts its verifier from a register image
of 1936 words, the header before `PhysicalBucket.inputBase`. Every word of that image is
elementary arithmetic in thirteen binary scalars (`Recipe.bucketBase`): the public dimensions
`h, low, k, w`, the clock length `t`, the advice length, the lane `ℓ`, its carry index
(`Recipe.laneCarry`), and the powers `2 ^ low, 2 ^ w, 2 ^ k, 2 ^ (h + low), 2 ^ h`. This file
writes each word as a fixed `Recipe.BucketExpr` over that bank. That these expressions give the
register image is part of the local proof of #8623; here they are data:

* words `0 … 176` are the launch keys, gathered from a bank of 41 keys by
  `NativeRetainedOldFactors.bucketLaunchSources`;
* words `177 … 443` are the chronological column template, gathered from a second bank of 41
  keys by `NativeRetainedOldFactors.bucketColumnTemplateSources`; its only lane-dependent
  address is the incoming carry edge;
* words `1255 … 1496` are the event template: four control words, the column geometry
  (`NativeRetainedOldFactors.bucketGeometrySources`) and a fixed tail;
* words `1735 … 1827` are the sorted-memory row, gathered from 24 seed words;
* words `1917 … 1935` are the terminal row;
* the remaining words are zero.

The serialized clock of the bucket is one more expression, `Recipe.bucketTicksExpr`. Since a
fixed expression is polynomial-time on a polynomial-time bank (`Recipe.BucketExpr.eval_polyTime`),
the head and the clock are computed in polynomial time from the scalars.

The widths and addresses of the physical layout that the expressions name (the tick and memory
widths, the cells of a slot, the port size, the fixed and clip addresses, the probe width) are
checked against their definitions by `rfl` at the end of the file. The gather tables and the
expressions are exposed, so that downstream proofs evaluate them by `rfl`.

## Main definitions

* `Recipe.bucketBase`: the thirteen scalars.
* `Recipe.bucketHeadExpr`, `Recipe.bucketHeadList`: the expression of each head word, and the head
  on a bank as a list.
* `Recipe.bucketTicksExpr`: the serialized clock.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

/-! ### Gather tables -/

/-- The launch keys of the 25 relay registers. -/
def relaySources : Fin 25 → Fin 41 :=
  ![0, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0, 9, 0, 10, 11, 12, 13, 14, 1, 1, 0, 0, 0, 0]

/-- The launch keys of the 10 copy registers. -/
def copiesSources : Fin 10 → Fin 41 := ![0, 15, 3, 16, 17, 1, 1, 0, 0, 0]

/-- The launch keys of the 22 event registers. -/
def eventsSources : Fin 22 → Fin 41 :=
  ![0, 18, 19, 3, 20, 21, 22, 23, 24, 25, 26, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The launch keys of the 25 literal registers. -/
def literalSources : Fin 25 → Fin 41 :=
  ![0, 0, 27, 23, 28, 29, 40, 30, 31, 32, 1, 0, 0, 0,
    0, 33, 22, 3, 20, 21, 1, 1, 0, 0, 0]

/-- The launch keys of the 81 comparator registers; the last 33 read key `0`. -/
def comparatorSources : Fin 81 → Fin 41 :=
  Fin.append (![
    0, 34, 4, 5, 8, 21, 3, 22, 35, 25, 1, 0, 11, 12, 13, 14, 8, 36, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      : Fin 48 → Fin 41) (fun _ : Fin 33 => 0)

/-- The launch keys of the 14 loop registers. -/
def loopSources : Fin 14 → Fin 41 :=
  ![0, 39, 1, 1, 0, 37, 38, 1, 2, 0, 0, 4, 1, 1]

/-- The launch key read by each of the first 177 words of a cursor-zero bucket head: the relay,
copy, event, literal, comparator and loop registers, in this order. -/
def bucketLaunchSources : Fin 177 → Fin 41 :=
  Fin.append (Fin.append
    (Fin.append (Fin.append relaySources copiesSources)
      (Fin.append eventsSources literalSources)) comparatorSources) loopSources

/-- The geometry keys of the 18 row-geometry words. -/
def rowGeometrySources : Fin 18 → Fin 41 :=
  ![0, 24, 25, 26, 27, 28, 29, 30, 0, 0, 0, 0, 0, 31, 32, 0, 0, 0]

/-- The geometry keys of the 16 header words. -/
def headerSources : Fin 16 → Fin 41 :=
  ![31, 31, 0, 1, 2, 0, 0, 1, 33, 31, 0, 1, 2, 0, 0, 1]

/-- The geometry keys of the 33 words of one operand layout. -/
def operandSources : Fin 33 → Fin 41 :=
  ![33, 31, 0, 1, 2, 0, 0, 1, 0, 34, 35, 0, 0, 0, 0,
    0, 0, 36, 31, 37, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The geometry keys of the 11 slot words. -/
def slotSources : Fin 11 → Fin 41 := ![38, 38, 0, 1, 2, 0, 0, 1, 37, 0, 0]

/-- The geometry keys of the 26 action words. -/
def actionSources : Fin 26 → Fin 41 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 0, 2]

/-- The geometry keys of the 25 words of the arithmetic template. -/
def arithmeticSources : Fin 25 → Fin 41 :=
  ![0, 0, 0, 0, 39, 37, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0, 0, 0, 0]

/-- The geometry key read by each of the 195 chronological geometry words: the row geometry,
the header, three operand layouts, the slot, the action and the arithmetic template. -/
def bucketGeometrySources : Fin 195 → Fin 41 :=
  Fin.append rowGeometrySources <|
    Fin.append
      (Fin.append headerSources <|
        Fin.append operandSources <| Fin.append operandSources <|
          Fin.append operandSources slotSources)
      (Fin.append actionSources arithmeticSources)

/-- The geometry keys of the 30 column-reader words. -/
def columnReaderSources : Fin 30 → Fin 41 :=
  ![0, 36, 36, 31, 40, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 36, 36, 0, 37, 0, 0, 0, 0]

/-- The geometry keys of the 40 column-comparison words. -/
def columnComparisonSources : Fin 40 → Fin 41 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 31, 31, 0, 1, 2, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 1, 2, 3, 4, 5, 6, 7, 13, 0, 0]

/-- The geometry keys of the 72 words after the geometry words: two words, the column reader
and the column comparison. -/
def columnTailSources : Fin 72 → Fin 41 :=
  Fin.append (Fin.append (![0, 31] : Fin 2 → Fin 41) columnReaderSources)
    columnComparisonSources

/-- The geometry key read by each of the 267 words of the chronological column template: the
195 geometry words, then the column reader and the column comparison. -/
def bucketColumnTemplateSources : Fin 267 → Fin 41 :=
  Fin.append bucketGeometrySources columnTailSources

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

end

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open BinaryLane.NativeRetainedOldFactors
open Butterfly.PhysicalBucket (inputBase)
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program)

/-- The thirteen scalars of a cursor-zero bucket head, in order: `h, low, k, w, t`, the advice
length, the lane, its carry index, `2 ^ low, 2 ^ w, 2 ^ k, 2 ^ (h + low)` and `2 ^ h`. -/
def bucketBase (h low k w t adviceLength lane : ℕ) : Fin 13 → ℕ :=
  ![h, low, k, w, t, adviceLength, lane, laneCarry h lane, 2 ^ low, 2 ^ w, 2 ^ k,
    2 ^ (h + low), 2 ^ h]

namespace BucketHead

/-- Expressions over the bank `bucketBase`. -/
abbrev E := BucketExpr 13

/-- The height `h`. -/
def vH : E := .var 0
/-- The bucket exponent `low`. -/
def vLow : E := .var 1
/-- The register count `k`. -/
def vK : E := .var 2
/-- The word width `w`. -/
def vW : E := .var 3
/-- The clock length `t`. -/
def vT : E := .var 4
/-- The advice length. -/
def vA : E := .var 5
/-- The lane. -/
def vLane : E := .var 6
/-- The carry index of the lane. -/
def vCarry : E := .var 7
/-- `2 ^ low`. -/
def vRows : E := .var 8
/-- `2 ^ w`. -/
def vRadix : E := .var 9
/-- `2 ^ k`. -/
def vKPow : E := .var 10
/-- `2 ^ (h + low)`. -/
def vSpan : E := .var 11
/-- `2 ^ h`. -/
def vLanes : E := .var 12

/-- `EventOutput.probeWidth w`. -/
def probeE : E := ((vW + 1) + vW) + 1
/-- The width `(115 + 2) * k + (w + 1)` of the fixed row. -/
def rowE : E := (115 + 2) * vK + (vW + 1)
/-- `Butterfly.Clock.tickWidth 115 k w`: the fixed row and the event output. -/
def tickE : E := rowE + (probeE + 3)
/-- `Butterfly.Clock.memoryWidth h low w`. -/
def memoryE : E := (vW + 1 + (vH + vLow)) + ((vW + 1 + (vW + vW)) + 1)
/-- `Butterfly.SlotDirection.cells h low`. -/
def cellsE : E := ((vH + vLow) * (vH + vLow) + 1) * vRows
/-- The row stride `tickWidth + memoryWidth`. -/
def strideE : E := tickE + memoryE
/-- `PhysicalBucket.inputPortSize h low 115 k w`. -/
def portE : E := (cellsE + vH) * strideE
/-- `PhysicalBucket.inputBase`. -/
def baseE : E := .lit inputBase
/-- `PhysicalBucket.inputFixed h low 115 k w`. -/
def fixedE : E := baseE + 4 * portE
/-- `PhysicalBucket.inputClip h low 115 k w`. -/
def clipE : E := fixedE + rowE
/-- The address of the terminal source row: `inputBase`, plus one port word when `low = 0`. -/
def terminalSourceE : E := baseE + .eqBit vLow 0 * portE
/-- `LiteralSlices.cut pad length row`. -/
def cutE (pad length row : E) : E := .min length (row - pad)
/-- `LiteralSlices.count pad length base size`. -/
def countE (pad length base size : E) : E :=
  cutE pad length (base + size) - cutE pad length base
/-- The incoming carry address of a positive lane. -/
def edgeBodyE : E := baseE + (2 + .leBit (vH - 1) vCarry) * portE + (cellsE + vCarry) * strideE
/-- The chronological edge: the fixed row at lane zero, else the incoming carry address. -/
def chronoEdgeE : E := .ifZero vLane fixedE edgeBodyE
/-- The sorted-memory edge: zero at lane zero, else the incoming carry address. -/
def sortedEdgeE : E := .ifZero vLane 0 edgeBodyE

/-- The 41 launch keys read through `bucketLaunchSources`. -/
def launchE : Fin 41 → E :=
  let depth := vH + vLow
  let previous := vH - 1
  let addrBits := vW + 1
  let key := addrBits + depth
  let time := vLane * vRows
  let pad := vSpan - (vA + vT)
  let first := cutE pad vA time
  let inactive : E := .min vRows (pad + vA - time)
  ![0, 1, 2, strideE, vRows, depth, cellsE, 0, vLow, previous, portE,
    baseE, baseE + portE, baseE + 2 * portE, baseE + 3 * portE,
    vH * strideE, (baseE + portE) + cellsE * strideE, baseE + (cellsE - 1) * strideE,
    vRows * memoryE, memoryE, terminalSourceE, time, tickE, rowE, addrBits, key,
    key + (addrBits + vW + 1), fixedE, pad, rowE + 1 + addrBits,
    pad + first, vW, clipE, inactive * tickE, depth * depth * vRows,
    memoryE, previous + vLow, vK, 115, 117, rowE + 1 + addrBits + vW]

/-- The 41 chronological keys read through `bucketGeometrySources` and
`bucketColumnTemplateSources`, with the edge `edge`. -/
def geomE (edge : E) : Fin 41 → E :=
  let depth := vH + vLow
  let pad := vSpan - (vA + vT)
  let pre := pad + vA
  let clip := countE pad vA (vLane * vRows) vRows
  Fin.append (fun i : Fin 24 => BucketExpr.lit i.val)
    (![vRows * vLane, strideE, baseE + (depth * depth * vRows) * strideE, edge, fixedE, pre,
      pre + vT, vK, rowE, vK + vK, clipE + clip * vW,
      .lit (program.map RegisterTrace.Jobs.Instruction.native).length, 115,
      vRadix, vW + 1, vW, vKPow] : Fin 17 → E)

/-- The 24 seed words of the sorted-memory row. They are the seed bank of the sorted-memory
startup, so `sortedColumns` reads only 15 of them. -/
def formedE : Fin 24 → E :=
  let addr := vW + 1
  let last := 1 + addr + vW + vW
  ![vLane, vH, vRows, strideE, baseE, vSpan, tickE + (vW + 1 + (vH + vLow)), vW, 0, 1, 2,
    vCarry, vRows * vLane, baseE + ((vH + vLow) * (vH + vLow) * vRows) * strideE, 0,
    cellsE, addr, 1 + addr, 1 + addr + vW, last, 0, (vH + vLow) * (vH + vLow) * vRows, vH - 1, 0]

/-- The seed word of each of the 93 words of the sorted-memory row; column `14` is the edge. -/
def sortedColumns : Fin 93 → Fin 24 :=
  Fin.append (![8, 2, 9, 9] : Fin 4 → Fin 24)
    (Fin.append
      (Fin.append (![8, 12, 3, 13, 14, 13, 8, 5, 8, 8, 8, 8, 8] : Fin 13 → Fin 24)
        (![6, 9, 17, 18, 19, 17, 18, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8] :
          Fin 18 → Fin 24))
      (Fin.append
        (Fin.append (![9, 9, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
          (Fin.append (![17, 16, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
          (Fin.append (![18, 7, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
          (Fin.append (![19, 7, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
            (Fin.append (![17, 16, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24)
              (![18, 7, 8, 9, 10, 8, 8, 9] : Fin 8 → Fin 24))))))
        (![8, 8, 8, 8, 8, 8, 8, 8, 9, 8] : Fin 10 → Fin 24)))

/-- The 93 words of the sorted-memory row: the edge at the edge column, else a seed word. -/
def sortedE (j : Fin 93) : E :=
  if (sortedColumns j).val = 14 then sortedEdgeE else formedE (sortedColumns j)

/-- The 19 words of the terminal row. -/
def terminalE : Fin 19 → E :=
  let atWord := BucketExpr.ifZero vT fixedE (terminalSourceE + (vRows - 1) * strideE)
  let flag : E := .eqBit vLane (vLanes - 1)
  fun j => Fin.addCases
    (fun i : Fin 16 => Fin.addCases (![atWord + vK, vK, 0, 1, 2, 0, 0, 1] : Fin 8 → E)
      ![atWord + vK + vK, vK, 0, 1, 2, 0, 0, 1] i) (![flag, 1, 0] : Fin 3 → E) j

/-- The four event control words. -/
def controlE : Fin 4 → E := ![0, vRows, 1, 1]

/-- The 43 fixed tail words of the event template. -/
def tailE : Fin 43 → E :=
  Fin.append (![rowE] : Fin 1 → E)
    (Fin.append (Fin.append (![0, 0, 0, 0, 0, vRadix, 0, 6, 8, 0, 0, 0] : Fin 12 → E)
      (![0, probeE, vW + 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] : Fin 14 → E))
      (Fin.append (![probeE + 3, 3, 0, 1, 2, 0, 0, 1] : Fin 8 → E)
        (![0, 0, 0, 8, 9, 13, 0, 0] : Fin 8 → E)))

end BucketHead

open BucketHead

/-- The expression of each word of the cursor-zero bucket head. -/
def bucketHeadExpr (j : Fin 1936) : BucketExpr 13 :=
  if h₁ : j.val < 177 then launchE (bucketLaunchSources ⟨j.val, h₁⟩)
  else if h₂ : j.val < 444 then
    geomE chronoEdgeE (bucketColumnTemplateSources ⟨j.val - 177, by omega⟩)
  else if j.val < 1255 then 0
  else if h₃ : j.val < 1259 then controlE ⟨j.val - 1255, by omega⟩
  else if h₄ : j.val < 1454 then
    geomE chronoEdgeE (bucketGeometrySources ⟨j.val - 1259, by omega⟩)
  else if h₅ : j.val < 1497 then tailE ⟨j.val - 1454, by omega⟩
  else if j.val < 1735 then 0
  else if h₆ : j.val < 1828 then sortedE ⟨j.val - 1735, by omega⟩
  else if j.val < 1917 then 0
  else terminalE ⟨j.val - 1917, by omega⟩

/-- The head of a cursor-zero bucket on the bank `b`, as a list of 1936 words. -/
def bucketHeadList (b : Fin 13 → ℕ) : List ℕ :=
  List.ofFn fun j => (bucketHeadExpr j).eval b

/-- The serialized clock of a cursor-zero bucket: `3878` plus its serialized ticks, as checked
downstream. -/
def bucketTicksExpr : BucketExpr 13 :=
  let pre := vSpan - (vA + vT) + vA
  let gRows : BucketExpr 13 := .min vRows (pre - vLane * vRows)
  let launchCost := 55 * portE + 11 * (vH * strideE) + 23 * (vRows * memoryE) +
    31 * (gRows * tickE) +
    (vH + vLow) * (vH + vLow) * vRows * (14 * (vW + 1 + (vH + vLow)) + 11 * strideE + 126) + 16
  let columnCost := 110 * vK + 3 * 13 + 11 * (vW + 1) + 533
  let eventCost := 88 * vK + 3 * 13 + 11 * (vW + 1) + 16 * probeE + 503
  let replayCost := launchCost + (((115 + 2) * (vRows * columnCost + 560) + 2) +
    (vRows * eventCost + 2) + 1) + 1
  let memoryCost := vRows * (22 * (vW + 1) + 33 * vW + 170) + 2
  3878 + (replayCost + (memoryCost + (22 * vK + 10) + 1) + 1)

/-! ### Checks against the physical layout -/

section Checks

variable (h low k w t A ℓ : ℕ)

local notation "B" => bucketBase h low k w t A ℓ

private example : probeE.eval B = EventOutput.probeWidth w := rfl
private example : tickE.eval B = Butterfly.Clock.tickWidth 115 k w := rfl
private example : memoryE.eval B = Butterfly.Clock.memoryWidth h low w := rfl
private example : cellsE.eval B = Butterfly.SlotDirection.cells h low := rfl
private example : portE.eval B = Butterfly.PhysicalBucket.inputPortSize h low 115 k w := rfl
private example : fixedE.eval B = Butterfly.PhysicalBucket.inputFixed h low 115 k w := rfl
private example : clipE.eval B = Butterfly.PhysicalBucket.inputClip h low 115 k w := rfl

end Checks

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
