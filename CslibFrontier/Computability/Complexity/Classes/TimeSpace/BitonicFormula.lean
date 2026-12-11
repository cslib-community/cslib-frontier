/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicCNF
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-width 3-CNF clause generator for `NTIME(n)`

Defines the explicit 3-CNF clause generators `LinTable.indepClauseAt` (depending only on `n`) and
`LinTable.inputClauseAt` (2 unit clauses per input bit), together with `LinTable.formula : CNF ℕ`,
proves that every framed clause under `encCNF` has exact constant bit-length `24 * B(n) + 55`, and
establishes the exact bit-length and clause-index formula for `encCNF (tbl.formula x)`.

## Main definitions

* `Cslib.Complexity.TimeSpace.LinTable.indepClauseAt`: input-independent 3-CNF clause at `idx`.
* `Cslib.Complexity.TimeSpace.LinTable.inputClauseAt`: input-bit 3-CNF clause at `(p, b, sub)`.
* `Cslib.Complexity.TimeSpace.LinTable.formula`: constant-width 3-CNF formula for input `x`.
* `Cslib.Complexity.TimeSpace.LinTable.frameClause`: framed `encCNF` encoding of a single clause.
* `Cslib.Complexity.TimeSpace.LinTable.IsBandClause`: predicate certifying exact 3-literal clause
  width with every variable in `[2 ^ B, 2 ^ (B + 1) - 1]`.

## Main results

* `Cslib.Complexity.TimeSpace.LinTable.isBandClause_of_mem_formula`,
  `Cslib.Complexity.TimeSpace.LinTable.length_eq_three_of_mem_formula`: every clause of `formula x`
  has exact length `3` and variables in `[2 ^ B(n), 2 ^ (B(n) + 1) - 1]`.
* `Cslib.Complexity.TimeSpace.LinTable.length_encCNF_formula`: exact bit-length of
  `encCNF (formula x)`.
* `Cslib.Complexity.TimeSpace.LinTable.getD_encCNF_formula`: `O(1)`-clause indexing of
  `encCNF (formula x)`.
-/

public section

namespace Cslib.Complexity.TimeSpace

open _root_.Turing _root_.Turing.MultiTapeTM
open Cslib.Circuits.Boolean.Tableau Cslib.BitonicSort Cslib.Logic.PL Cslib.Complexity

namespace LinTable

variable (tbl : LinTable)

/-! ### Part 1: Modular 3-CNF clause sub-block generators -/

/-- Auxiliary 3-clause gadget enforcing `o ↔ (a && !b)`. -/
@[expose] def andNotCl (n : ℕ) (a b o : ℕ) (off : ℕ) : Clause ℕ :=
  if off == 0 then binCl (o, false) (a, true)
  else if off == 1 then binCl (o, false) (b, false)
  else if off == 2 then triCl (a, false) (b, true) (o, true)
  else tbl.tautCl n

/-- Auxiliary 3-clause gadget enforcing `o ↔ (a && (b == target))`. -/
@[expose] def andEqBoolCl (n : ℕ) (a b o : ℕ) (target : Bool) (off : ℕ) : Clause ℕ :=
  if target then tbl.andCl n a b o off else tbl.andNotCl n a b o off

/-- Sub-block 0: transitions 1-hot, `init_state`, `accept_state`, `step_state`, and `outV`
(`blk ∈ {0, 1, 2}`). Per-step width `S0 = numTr * (numTr + 16) + 6`. -/
@[expose] def blk0PerStep : ℕ := tbl.numTr * (tbl.numTr + 16) + 6

/-- Total number of clauses in Sub-block 0 at input length `n`. -/
@[expose] def blk0Size (n : ℕ) : ℕ := 2 ^ tbl.m n * tbl.blk0PerStep

/-- Clause `idx` of Sub-block 0 (transitions, state steps, and output view). -/
@[expose] def blk0Cl (n idx : ℕ) : Clause ℕ :=
  let W := 2 ^ tbl.m n
  let N := tbl.numTr
  let t := idx / tbl.blk0PerStep
  let r := idx % tbl.blk0PerStep
  if t < W then
    if r < 5 * N then
      tbl.oneHotCl n t 0 1 N (r / 5) (r % 5)
    else if r < 6 * N then
      let a := r - 5 * N
      if t == 0 && !(tbl.initOk.getD a false) then
        unitCl (tbl.varIdx n t 0 0 0 a, false)
      else tbl.tautCl n
    else if r < 7 * N then
      let a := r - 6 * N
      if (t + 1 == W) && !(tbl.acceptOk.getD a false) then
        unitCl (tbl.varIdx n t 0 0 0 a, false)
      else tbl.tautCl n
    else if r < 7 * N + N * N then
      let q := r - 7 * N
      let a := q / N
      let b := q % N
      if (t + 1 < W) && !(tbl.stepStateOk.getD (a * N + b) false) then
        binCl (tbl.varIdx n t 0 0 0 a, false) (tbl.varIdx n (t + 1) 0 0 0 b, false)
      else tbl.tautCl n
    else if r < 7 * N + N * N + 6 then
      let c := r - (7 * N + N * N)
      if c == 0 then
        triCl (tbl.varIdx n t 2 0 0 0, true) (tbl.varIdx n t 2 0 0 1, true)
          (tbl.varIdx n t 2 0 0 2, true)
      else if c == 1 then
        binCl (tbl.varIdx n t 2 0 0 0, false) (tbl.varIdx n t 2 0 0 1, false)
      else if c == 2 then
        binCl (tbl.varIdx n t 2 0 0 0, false) (tbl.varIdx n t 2 0 0 2, false)
      else if c == 3 then
        binCl (tbl.varIdx n t 2 0 0 1, false) (tbl.varIdx n t 2 0 0 2, false)
      else if c == 4 && (t == 0) then unitCl (tbl.varIdx n t 2 0 0 0, true)
      else if c == 5 && (t + 1 == W) then unitCl (tbl.varIdx n t 2 0 0 1, true)
      else tbl.tautCl n
    else
      let q := r - (7 * N + N * N + 6)
      let v' := q % 3
      let q1 := q / 3
      let a := q1 % N
      let v := q1 / N
      if (t + 1 < W) && (v < 3) && !(tbl.outStepOk.getD ((v * N + a) * 3 + v') false) then
        triCl (tbl.varIdx n t 2 0 0 v, false) (tbl.varIdx n t 0 0 0 a, false)
          (tbl.varIdx n (t + 1) 2 0 0 v', false)
      else tbl.tautCl n
  else tbl.tautCl n

/-- Sub-block 1: `inDir` & `inSym` link from `trBit`, `init_inPos`, and binary clamped `step_inPos`
(`blk ∈ {3, 4, 5}`). Per-step width `5 * numTr + 28 * (m + 1) + 24`. -/
@[expose] def blk1PerStep (n : ℕ) : ℕ := 5 * tbl.numTr + 28 * (tbl.m n + 1) + 24

/-- Total number of clauses in Sub-block 1 at input length `n`. -/
@[expose] def blk1Size (n : ℕ) : ℕ := 2 ^ tbl.m n * tbl.blk1PerStep n

/-- Clause `idx` of Sub-block 1 (input direction, symbol, and clamped head movement). -/
@[expose] def blk1Cl (n idx : ℕ) : Clause ℕ :=
  let m := tbl.m n
  let W := 2 ^ m
  let N := tbl.numTr
  let P := tbl.blk1PerStep n
  let t := idx / P
  let r := idx % P
  if t < W then
    if r < 3 * N then
      let a := r / 3
      let d := r % 3
      binCl (tbl.varIdx n t 0 0 0 a, false)
        (tbl.varIdx n t 4 0 0 d, tbl.inDirOk.getD (a * 3 + d) false)
    else if r < 4 * N then
      let a := r - 3 * N
      binCl (tbl.varIdx n t 0 0 0 a, false)
        (tbl.varIdx n t 4 0 0 3, tbl.inRead0.getD a false)
    else if r < 5 * N then
      let a := r - 4 * N
      binCl (tbl.varIdx n t 0 0 0 a, false)
        (tbl.varIdx n t 4 0 0 4, tbl.inRead1.getD a false)
    else if r < 5 * N + 24 then
      let c := r - 5 * N
      let d0 := tbl.varIdx n t 4 0 0 0
      let d1 := tbl.varIdx n t 4 0 0 1
      let d2 := tbl.varIdx n t 4 0 0 2
      let inZ := tbl.varIdx n t 5 0 0 (m + 1)
      let inM := tbl.varIdx n t 5 0 1 (m + 1)
      let d0Z := tbl.varIdx n t 5 0 6 3
      let d2M := tbl.varIdx n t 5 0 6 4
      let st1 := tbl.varIdx n t 5 0 6 5
      let stF := tbl.varIdx n t 5 0 6 0
      let incF := tbl.varIdx n t 5 0 6 1
      let decF := tbl.varIdx n t 5 0 6 2
      if c == 0 then unitCl (tbl.varIdx n t 5 0 0 0, true)
      else if c == 1 then unitCl (tbl.varIdx n t 5 0 1 0, true)
      else if c == 2 then unitCl (tbl.varIdx n t 5 0 2 0, true)
      else if c == 3 then unitCl (tbl.varIdx n t 5 0 4 0, true)
      else if c == 4 && (t + 1 < W) then
        binCl (incF, false) (tbl.varIdx n t 5 0 2 (m + 1), false)
      else if c == 5 && (t + 1 < W) then
        binCl (decF, false) (tbl.varIdx n t 5 0 4 (m + 1), false)
      else if (6 ≤ c) && (c < 9) then tbl.andCl n d0 inZ d0Z (c - 6)
      else if (9 ≤ c) && (c < 12) then tbl.andCl n d2 inM d2M (c - 9)
      else if (12 ≤ c) && (c < 15) then tbl.orCl n d1 d0Z st1 (c - 12)
      else if (15 ≤ c) && (c < 18) then tbl.orCl n st1 d2M stF (c - 15)
      else if (18 ≤ c) && (c < 21) then tbl.andNotCl n d2 inM incF (c - 18)
      else tbl.andNotCl n d0 inZ decF (c - 21)
    else
      let q := r - (5 * N + 24)
      let b := q / 28
      let c := q % 28
      if b < m + 1 then
        let ip0 := tbl.varIdx n t 3 0 0 b
        let ip1 := tbl.varIdx n (t + 1) 3 0 0 b
        let incC0 := tbl.varIdx n t 5 0 2 b
        let incC1 := tbl.varIdx n t 5 0 2 (b + 1)
        let incS := tbl.varIdx n t 5 0 3 b
        let decC0 := tbl.varIdx n t 5 0 4 b
        let decC1 := tbl.varIdx n t 5 0 4 (b + 1)
        let decS := tbl.varIdx n t 5 0 5 b
        let stF := tbl.varIdx n t 5 0 6 0
        let incF := tbl.varIdx n t 5 0 6 1
        let decF := tbl.varIdx n t 5 0 6 2
        if c == 0 then
          if t == 0 then unitCl (ip0, b == 0) else tbl.tautCl n
        else if (1 ≤ c) && (c < 4) then
          tbl.andNotCl n (tbl.varIdx n t 5 0 0 b) ip0 (tbl.varIdx n t 5 0 0 (b + 1)) (c - 1)
        else if (4 ≤ c) && (c < 7) then
          tbl.andEqBoolCl n (tbl.varIdx n t 5 0 1 b) ip0 (tbl.varIdx n t 5 0 1 (b + 1))
            ((n + 1).testBit b) (c - 4)
        else if t + 1 < W then
          if (7 ≤ c) && (c < 11) then tbl.xorCl n ip0 incC0 incS (c - 7)
          else if (11 ≤ c) && (c < 14) then tbl.andCl n ip0 incC0 incC1 (c - 11)
          else if (14 ≤ c) && (c < 18) then tbl.xorCl n ip1 decC0 decS (c - 14)
          else if (18 ≤ c) && (c < 21) then tbl.andCl n ip1 decC0 decC1 (c - 18)
          else if (21 ≤ c) && (c < 23) then tbl.guardEqCl n (stF, false) ip0 ip1 (c - 21)
          else if (23 ≤ c) && (c < 25) then tbl.guardEqCl n (incF, false) incS ip1 (c - 23)
          else if (25 ≤ c) && (c < 27) then tbl.guardEqCl n (decF, false) decS ip0 (c - 25)
          else tbl.tautCl n
        else tbl.tautCl n
      else tbl.tautCl n
  else tbl.tautCl n

/-- Sub-block 2: `wkDir`, `init_workPos`, and `step_workPos` (`blk ∈ {6, 7}`). -/
@[expose] def blk2PerStep (n : ℕ) : ℕ := 3 * tbl.numTr + 22 * (tbl.m n + 1) + 4

/-- Total number of clauses in Sub-block 2 at input length `n`. -/
@[expose] def blk2Size (n : ℕ) : ℕ := tbl.k * 2 ^ tbl.m n * tbl.blk2PerStep n

/-- Clause `idx` of Sub-block 2 (work-tape head directions and binary movement). -/
@[expose] def blk2Cl (n idx : ℕ) : Clause ℕ :=
  let m := tbl.m n
  let W := 2 ^ m
  let N := tbl.numTr
  let P := tbl.blk2PerStep n
  let jt := idx / P
  let r := idx % P
  let j := jt / W
  let t := jt % W
  if (j < tbl.k) && (t < W) then
    if r < 3 * N then
      let a := r / 3
      let d := r % 3
      binCl (tbl.varIdx n t 0 0 0 a, false)
        (tbl.varIdx n t 6 j 1 d, tbl.wkDirOk.getD ((j * N + a) * 3 + d) false)
    else if r < 3 * N + 4 then
      let c := r - 3 * N
      if c == 0 then unitCl (tbl.varIdx n t 7 j 0 0, true)
      else if c == 1 then unitCl (tbl.varIdx n t 7 j 2 0, true)
      else if c == 2 && (t + 1 < W) then
        binCl (tbl.varIdx n t 6 j 1 2, false) (tbl.varIdx n t 7 j 0 (m + 1), false)
      else if c == 3 && (t + 1 < W) then
        binCl (tbl.varIdx n t 6 j 1 0, false) (tbl.varIdx n t 7 j 2 (m + 1), false)
      else tbl.tautCl n
    else
      let q := r - (3 * N + 4)
      let b := q / 22
      let c := q % 22
      if b < m + 1 then
        let wp0 := tbl.varIdx n t 6 j 0 b
        let wp1 := tbl.varIdx n (t + 1) 6 j 0 b
        let incC0 := tbl.varIdx n t 7 j 0 b
        let incC1 := tbl.varIdx n t 7 j 0 (b + 1)
        let incS := tbl.varIdx n t 7 j 1 b
        let decC0 := tbl.varIdx n t 7 j 2 b
        let decC1 := tbl.varIdx n t 7 j 2 (b + 1)
        let decS := tbl.varIdx n t 7 j 3 b
        if c == 0 then
          if t == 0 then unitCl (wp0, b == m) else tbl.tautCl n
        else if t + 1 < W then
          if (1 ≤ c) && (c < 5) then tbl.xorCl n wp0 incC0 incS (c - 1)
          else if (5 ≤ c) && (c < 8) then tbl.andCl n wp0 incC0 incC1 (c - 5)
          else if (8 ≤ c) && (c < 12) then tbl.xorCl n wp1 decC0 decS (c - 8)
          else if (12 ≤ c) && (c < 15) then tbl.andCl n wp1 decC0 decC1 (c - 12)
          else if (15 ≤ c) && (c < 17) then
            tbl.guardEqCl n (tbl.varIdx n t 6 j 1 1, false) wp0 wp1 (c - 15)
          else if (17 ≤ c) && (c < 19) then
            tbl.guardEqCl n (tbl.varIdx n t 6 j 1 2, false) incS wp1 (c - 17)
          else if (19 ≤ c) && (c < 21) then
            tbl.guardEqCl n (tbl.varIdx n t 6 j 1 0, false) decS wp0 (c - 19)
          else tbl.tautCl n
        else tbl.tautCl n
      else tbl.tautCl n
  else tbl.tautCl n

/-- Sub-block 3: work-tape `layer0` initialization (`blk = 8, tape = j < k, layer = 0`). -/
@[expose] def blk3PerStep (n : ℕ) : ℕ := 3 * (tbl.m n + 1) + 4 * tbl.numTr

/-- Total number of clauses in Sub-block 3 at input length `n`. -/
@[expose] def blk3Size (n : ℕ) : ℕ := tbl.k * 2 ^ tbl.m n * tbl.blk3PerStep n

/-- Clause `idx` of Sub-block 3 (work-tape layer-0 record initialization). -/
@[expose] def blk3Cl (n idx : ℕ) : Clause ℕ :=
  let m := tbl.m n
  let W := 2 ^ m
  let N := tbl.numTr
  let P := tbl.blk3PerStep n
  let jt := idx / P
  let r := idx % P
  let j := jt / W
  let t := jt % W
  if (j < tbl.k) && (t < W) then
    if r < 3 * (m + 1) then
      let b := r / 3
      let c := r % 3
      if c == 0 then
        if b < m then unitCl (tbl.varIdx n t 8 j 0 b, t.testBit b) else tbl.tautCl n
      else tbl.eqCl n (tbl.varIdx n t 8 j 0 (m + b)) (tbl.varIdx n t 6 j 0 b) (c - 1)
    else
      let q := r - 3 * (m + 1)
      let a := q / 4
      let c := q % 4
      let ti := j * N + a
      let tr := tbl.varIdx n t 0 0 0 a
      if c == 0 then
        binCl (tr, false) (tbl.varIdx n t 8 j 0 (2 * m + 1), tbl.wkRead0.getD ti false)
      else if c == 1 then
        binCl (tr, false) (tbl.varIdx n t 8 j 0 (2 * m + 2), tbl.wkRead1.getD ti false)
      else if c == 2 then
        binCl (tr, false) (tbl.varIdx n t 8 j 0 (2 * m + 3), tbl.wkWrite0.getD ti false)
      else
        binCl (tr, false) (tbl.varIdx n t 8 j 0 (2 * m + 4), tbl.wkWrite1.getD ti false)
  else tbl.tautCl n

/-- Sub-block 4: input-tape `layer0` initialization (`blk = 8, tape = k, layer = 0`), except the
`2 * n` bit-dependent `writtenSym` clauses for `p < n` (supplied by `inputClauseAt`). -/
@[expose] def blk4PerStep (n : ℕ) : ℕ := 5 * (tbl.m n + 2) + 14

/-- Total number of clauses in Sub-block 4 at input length `n`. -/
@[expose] def blk4Size (n : ℕ) : ℕ := 2 ^ tbl.m n * tbl.blk4PerStep n

/-- Clause `idx` of Sub-block 4 (input-tape layer-0 record initialization). -/
@[expose] def blk4Cl (n idx : ℕ) : Clause ℕ :=
  let m := tbl.m n
  let W := 2 ^ m
  let W2 := 2 ^ (m + 1)
  let L := m + 1
  let P := tbl.blk4PerStep n
  let p := idx / P
  let r := idx % P
  if p < W then
    if r < 5 * (m + 2) then
      let b := r / 5
      let c := r % 5
      if c == 0 then
        if b < L then unitCl (tbl.varIdx n p 8 tbl.k 0 b, false) else tbl.tautCl n
      else if c == 1 then
        let posVal := if p < n then p + 1 else W2 + p
        unitCl (tbl.varIdx n p 8 tbl.k 0 (L + b), posVal.testBit b)
      else if c == 2 then
        if b < L then unitCl (tbl.varIdx n (W + p) 8 tbl.k 0 b, (p + 1).testBit b)
        else unitCl (tbl.varIdx n (W + p) 8 tbl.k 0 (L + L), false)
      else
        if b < L then
          tbl.eqCl n (tbl.varIdx n (W + p) 8 tbl.k 0 (L + b)) (tbl.varIdx n p 3 0 0 b) (c - 3)
        else tbl.tautCl n
    else
      let c := r - 5 * (m + 2)
      let inS0 := tbl.varIdx n p 4 0 0 3
      let inS1 := tbl.varIdx n p 4 0 0 4
      if c == 0 then unitCl (tbl.varIdx n p 8 tbl.k 0 (2 * L + 1), false)
      else if c == 1 then unitCl (tbl.varIdx n p 8 tbl.k 0 (2 * L + 2), false)
      else if c == 2 then
        if n ≤ p then unitCl (tbl.varIdx n p 8 tbl.k 0 (2 * L + 3), false) else tbl.tautCl n
      else if c == 3 then
        if n ≤ p then unitCl (tbl.varIdx n p 8 tbl.k 0 (2 * L + 4), false) else tbl.tautCl n
      else if (4 ≤ c) && (c < 6) then
        tbl.eqCl n (tbl.varIdx n (W + p) 8 tbl.k 0 (2 * L + 1)) inS0 (c - 4)
      else if (6 ≤ c) && (c < 8) then
        tbl.eqCl n (tbl.varIdx n (W + p) 8 tbl.k 0 (2 * L + 2)) inS1 (c - 6)
      else if (8 ≤ c) && (c < 10) then
        tbl.eqCl n (tbl.varIdx n (W + p) 8 tbl.k 0 (2 * L + 3)) inS0 (c - 8)
      else if (10 ≤ c) && (c < 12) then
        tbl.eqCl n (tbl.varIdx n (W + p) 8 tbl.k 0 (2 * L + 4)) inS1 (c - 10)
      else tbl.tautCl n
  else tbl.tautCl n

/-- Unified Bitonic sorting network clause generator for tape `tape` of log-width `L` (`2 ^ L`
wires). Uses `blk = 8` (records), `blk = 9` (`lt` and `swap`), `blk = 10` (`eqv`), `blk = 11`
(`ltS` and `eqL`). -/
@[expose] def sortCl (n tape L stage h i sub csel : ℕ) : Clause ℕ :=
  let WL := 2 ^ L
  if (tape < tbl.rTape) && (stage < L) && (h ≤ stage) && (i < WL) && (!i.testBit h) &&
      (sub < 2 * L + 5) then
    let ℓ := stage * (stage + 1) / 2 + (stage - h)
    let p := i ^^^ 2 ^ h
    let asc := (stage + 1 == L) || (!i.testBit (stage + 1))
    let sw := tbl.varIdx n i 9 tape ℓ (2 * L + 2)
    if csel < 13 then
      if sub < 2 * L + 1 then
        let a := tbl.varIdx n p 8 tape ℓ sub
        let b := tbl.varIdx n i 8 tape ℓ sub
        let eqv := tbl.varIdx n i 10 tape ℓ sub
        let ltS := tbl.varIdx n i 11 tape ℓ sub
        let eqL := tbl.varIdx n i 11 tape ℓ (2 * L + 1 + sub)
        let lt0 := tbl.varIdx n i 9 tape ℓ sub
        let lt1 := tbl.varIdx n i 9 tape ℓ (sub + 1)
        if csel < 4 then tbl.xnorCl n a b eqv csel
        else if csel < 7 then tbl.andNotCl n b a ltS (csel - 4)
        else if csel < 10 then tbl.andCl n eqv lt0 eqL (csel - 7)
        else tbl.orCl n ltS eqL lt1 (csel - 10)
      else tbl.tautCl n
    else if csel < 16 then
      if sub == 0 then
        if csel == 13 then unitCl (tbl.varIdx n i 9 tape ℓ 0, false)
        else if csel == 14 then
          binCl (sw, false) (tbl.varIdx n i 9 tape ℓ (2 * L + 1), asc)
        else
          binCl (sw, true) (tbl.varIdx n i 9 tape ℓ (2 * L + 1), !asc)
      else tbl.tautCl n
    else
      let li := tbl.varIdx n i 8 tape ℓ sub
      let lp := tbl.varIdx n p 8 tape ℓ sub
      let ni := tbl.varIdx n i 8 tape (ℓ + 1) sub
      let np := tbl.varIdx n p 8 tape (ℓ + 1) sub
      if csel < 18 then tbl.guardEqCl n (sw, false) ni lp (csel - 16)
      else if csel < 20 then tbl.guardEqCl n (sw, true) ni li (csel - 18)
      else if csel < 22 then tbl.guardEqCl n (sw, false) np li (csel - 20)
      else if csel < 24 then tbl.guardEqCl n (sw, true) np lp (csel - 22)
      else tbl.tautCl n
  else tbl.tautCl n

/-- Unified sorted-adjacency clause generator for tape `tape` of log-width `L` (`2 ^ L` wires).
Uses `blk = 8` (final sorted layer `L * (L + 1) / 2`) and `blk = 12` (`be` and `pe`). -/
@[expose] def adjCl (n tape L u sub csel : ℕ) : Clause ℕ :=
  let WL := 2 ^ L
  let Llast := L * (L + 1) / 2
  if (tape < tbl.rTape) && (u < WL) && (sub < L + 1) then
    if csel == 0 then
      if (u == 0) && (sub == 0) then unitCl (tbl.varIdx n 0 8 tape Llast (2 * L + 1), false)
      else tbl.tautCl n
    else if csel == 1 then
      if (u == 0) && (sub == 0) then unitCl (tbl.varIdx n 0 8 tape Llast (2 * L + 2), false)
      else tbl.tautCl n
    else if u + 1 < WL then
      let p0 := tbl.varIdx n u 8 tape Llast (L + sub)
      let p1 := tbl.varIdx n (u + 1) 8 tape Llast (L + sub)
      let be := tbl.varIdx n u 12 tape 0 sub
      let pe0 := tbl.varIdx n u 12 tape 1 sub
      let pe1 := tbl.varIdx n u 12 tape 1 (sub + 1)
      let same := tbl.varIdx n u 12 tape 1 (L + 1)
      let r0 := tbl.varIdx n (u + 1) 8 tape Llast (2 * L + 1)
      let r1 := tbl.varIdx n (u + 1) 8 tape Llast (2 * L + 2)
      let w0 := tbl.varIdx n u 8 tape Llast (2 * L + 3)
      let w1 := tbl.varIdx n u 8 tape Llast (2 * L + 4)
      if csel == 2 then
        if sub == 0 then unitCl (tbl.varIdx n u 12 tape 1 0, true) else tbl.tautCl n
      else if (3 ≤ csel) && (csel < 7) then tbl.xnorCl n p0 p1 be (csel - 3)
      else if (7 ≤ csel) && (csel < 10) then tbl.andCl n pe0 be pe1 (csel - 7)
      else if sub == 0 then
        if (10 ≤ csel) && (csel < 12) then tbl.guardEqCl n (same, false) r0 w0 (csel - 10)
        else if (12 ≤ csel) && (csel < 14) then tbl.guardEqCl n (same, false) r1 w1 (csel - 12)
        else if csel == 14 then binCl (same, true) (r0, false)
        else if csel == 15 then binCl (same, true) (r1, false)
        else tbl.tautCl n
      else tbl.tautCl n
    else tbl.tautCl n
  else tbl.tautCl n

/-- Sub-block 5A: Bitonic sort for all `k` work tapes (`L = m`). -/
@[expose] def blk5aSize (n : ℕ) : ℕ :=
  let m := tbl.m n
  tbl.k * m * m * 2 ^ m * (2 * m + 5) * 24

/-- Clause `idx` of Sub-block 5A (Bitonic sorting network for all `k` work tapes). -/
@[expose] def blk5aCl (n idx : ℕ) : Clause ℕ :=
  let m := tbl.m n
  let W := 2 ^ m
  let S := 2 * m + 5
  let csel := idx % 24
  let q1 := idx / 24
  let sub := q1 % S
  let q2 := q1 / S
  let i := q2 % W
  let q3 := q2 / W
  let h := q3 % m
  let q4 := q3 / m
  let stage := q4 % m
  let j := q4 / m
  if j < tbl.k then tbl.sortCl n j m stage h i sub csel else tbl.tautCl n

/-- Sub-block 5B: Bitonic sort for the input tape (`tape = k, L = m + 1`). -/
@[expose] def blk5bSize (n : ℕ) : ℕ :=
  let L := tbl.m n + 1
  L * L * 2 ^ L * (2 * L + 5) * 24

/-- Clause `idx` of Sub-block 5B (Bitonic sorting network for the input tape). -/
@[expose] def blk5bCl (n idx : ℕ) : Clause ℕ :=
  let L := tbl.m n + 1
  let WL := 2 ^ L
  let S := 2 * L + 5
  let csel := idx % 24
  let q1 := idx / 24
  let sub := q1 % S
  let q2 := q1 / S
  let i := q2 % WL
  let q3 := q2 / WL
  let h := q3 % L
  let stage := q3 / L
  tbl.sortCl n tbl.k L stage h i sub csel

/-- Sub-block 6A: sorted-adjacency for all `k` work tapes (`L = m`). -/
@[expose] def blk6aSize (n : ℕ) : ℕ := tbl.k * 2 ^ tbl.m n * (tbl.m n + 1) * 16

/-- Clause `idx` of Sub-block 6A (sorted-adjacency memory checks for all `k` work tapes). -/
@[expose] def blk6aCl (n idx : ℕ) : Clause ℕ :=
  let m := tbl.m n
  let W := 2 ^ m
  let csel := idx % 16
  let q1 := idx / 16
  let sub := q1 % (m + 1)
  let q2 := q1 / (m + 1)
  let u := q2 % W
  let j := q2 / W
  if j < tbl.k then tbl.adjCl n j m u sub csel else tbl.tautCl n

/-- Sub-block 6B: sorted-adjacency for the input tape (`tape = k, L = m + 1`). -/
@[expose] def blk6bSize (n : ℕ) : ℕ := 2 ^ (tbl.m n + 1) * (tbl.m n + 2) * 16

/-- Clause `idx` of Sub-block 6B (sorted-adjacency memory checks for the input tape). -/
@[expose] def blk6bCl (n idx : ℕ) : Clause ℕ :=
  let L := tbl.m n + 1
  let WL := 2 ^ L
  let csel := idx % 16
  let q1 := idx / 16
  let sub := q1 % (L + 1)
  let u := q1 / (L + 1)
  if u < WL then tbl.adjCl n tbl.k L u sub csel else tbl.tautCl n

/-- Total number of input-independent clauses at input length `n`. -/
@[expose] def numIndepClauses (n : ℕ) : ℕ :=
  tbl.blk0Size n + tbl.blk1Size n + tbl.blk2Size n + tbl.blk3Size n + tbl.blk4Size n +
    tbl.blk5aSize n + tbl.blk5bSize n + tbl.blk6aSize n + tbl.blk6bSize n

/-- Input-independent clause `idx < tbl.numIndepClauses n` at input length `n`. -/
@[expose] def indepClauseAt (n idx : ℕ) : Clause ℕ :=
  let o1 := tbl.blk0Size n
  let o2 := o1 + tbl.blk1Size n
  let o3 := o2 + tbl.blk2Size n
  let o4 := o3 + tbl.blk3Size n
  let o5 := o4 + tbl.blk4Size n
  let o6 := o5 + tbl.blk5aSize n
  let o7 := o6 + tbl.blk5bSize n
  let o8 := o7 + tbl.blk6aSize n
  if idx < o1 then tbl.blk0Cl n idx
  else if idx < o2 then tbl.blk1Cl n (idx - o1)
  else if idx < o3 then tbl.blk2Cl n (idx - o2)
  else if idx < o4 then tbl.blk3Cl n (idx - o3)
  else if idx < o5 then tbl.blk4Cl n (idx - o4)
  else if idx < o6 then tbl.blk5aCl n (idx - o5)
  else if idx < o7 then tbl.blk5bCl n (idx - o6)
  else if idx < o8 then tbl.blk6aCl n (idx - o7)
  else tbl.blk6bCl n (idx - o8)

/-- Input-bit clause (`sub ∈ {0, 1}`) fixing wire `p`'s `writtenSym` at input-sort `layer 0` to
`some b`. -/
@[expose] def inputClauseAt (n p : ℕ) (b : Bool) (sub : ℕ) : Clause ℕ :=
  let L := tbl.m n + 1
  if p < 2 ^ tbl.m n then
    if sub == 0 then unitCl (tbl.varIdx n p 8 tbl.k 0 (2 * L + 3), true)
    else unitCl (tbl.varIdx n p 8 tbl.k 0 (2 * L + 4), b)
  else tbl.tautCl n

/-- Full constant-width 3-CNF formula for input `x`: `indepClauses` followed by `2 * x.length`
bit-dependent unit clauses. -/
@[expose] def formula (x : List Bool) : CNF ℕ :=
  (List.range (tbl.numIndepClauses x.length)).map (tbl.indepClauseAt x.length) ++
    (List.range (2 * x.length)).map fun idx =>
      tbl.inputClauseAt x.length (idx / 2) (x.getD (idx / 2) false) (idx % 2)

/-- Framed `encCNF` bit encoding of a single clause. -/
@[expose] def frameClause (cl : Clause ℕ) : List Bool :=
  delimit (encList (encProd encNat encBool) cl)

/-! ### Part 2: Exact constant-width encoding length & random-access bit formula -/

/-- Predicate asserting a clause has 3 literals whose variables all lie in the band
`[2 ^ B, 2 ^ (B + 1) - 1]`. -/
@[expose] def IsBandClause (B : ℕ) (cl : Clause ℕ) : Prop :=
  ∃ l₀ l₁ l₂, cl = [l₀, l₁, l₂] ∧
    (2 ^ B ≤ l₀.1 ∧ l₀.1 < 2 ^ (B + 1)) ∧
    (2 ^ B ≤ l₁.1 ∧ l₁.1 < 2 ^ (B + 1)) ∧
    (2 ^ B ≤ l₂.1 ∧ l₂.1 < 2 ^ (B + 1))

theorem IsBandClause.length_eq_three {B : ℕ} {cl : Clause ℕ} (h : IsBandClause B cl) :
    cl.length = 3 := by
  obtain ⟨_, _, _, rfl, -⟩ := h
  rfl

theorem IsBandClause.length_frameClause {B : ℕ} {cl : Clause ℕ} (h : IsBandClause B cl) :
    (frameClause cl).length = clauseBitWidth B := by
  obtain ⟨l₀, l₁, l₂, rfl, h0, h1, h2⟩ := h
  exact length_frame_encClause_eq h0 h1 h2

private theorem varIdx_in_band (n wire blk tape layer sub : ℕ)
    (hw : wire < 2 ^ (tbl.m n + 1)) (hb : blk < rBlk) (ht : tape < tbl.rTape)
    (hl : layer < tbl.rLay n) (hs : sub < tbl.rSub n) :
    2 ^ tbl.varBitWidth n ≤ tbl.varIdx n wire blk tape layer sub ∧
      tbl.varIdx n wire blk tape layer sub < 2 ^ (tbl.varBitWidth n + 1) := by
  have hr := tbl.rawVar_lt_maxRawVar n hw hb ht hl hs
  have hsz : tbl.maxRawVar n < 2 ^ tbl.varBitWidth n := Nat.lt_size_self _
  have hpow : 2 ^ (tbl.varBitWidth n + 1) = 2 ^ tbl.varBitWidth n + 2 ^ tbl.varBitWidth n := by
    rw [pow_succ]; ring
  dsimp only [varIdx]; omega

private theorem padVar_in_band (n : ℕ) :
    2 ^ tbl.varBitWidth n ≤ tbl.padVar n ∧ tbl.padVar n < 2 ^ (tbl.varBitWidth n + 1) := by
  have hpos : 0 < 2 ^ tbl.varBitWidth n := Nat.two_pow_pos _
  have hpow : 2 ^ (tbl.varBitWidth n + 1) = 2 ^ tbl.varBitWidth n + 2 ^ tbl.varBitWidth n := by
    rw [pow_succ]; ring
  dsimp only [padVar]; omega

private theorem isBand_tautCl (n : ℕ) : IsBandClause (tbl.varBitWidth n) (tbl.tautCl n) :=
  ⟨_, _, _, rfl, tbl.padVar_in_band n, tbl.padVar_in_band n, tbl.padVar_in_band n⟩

private theorem isBand_unitCl {B : ℕ} {l : Literal ℕ}
    (h : 2 ^ B ≤ l.1 ∧ l.1 < 2 ^ (B + 1)) : IsBandClause B (unitCl l) :=
  ⟨l, l, l, rfl, h, h, h⟩

private theorem isBand_binCl {B : ℕ} {l₀ l₁ : Literal ℕ}
    (h0 : 2 ^ B ≤ l₀.1 ∧ l₀.1 < 2 ^ (B + 1)) (h1 : 2 ^ B ≤ l₁.1 ∧ l₁.1 < 2 ^ (B + 1)) :
    IsBandClause B (binCl l₀ l₁) :=
  ⟨l₀, l₁, l₁, rfl, h0, h1, h1⟩

private theorem isBand_triCl {B : ℕ} {l₀ l₁ l₂ : Literal ℕ}
    (h0 : 2 ^ B ≤ l₀.1 ∧ l₀.1 < 2 ^ (B + 1)) (h1 : 2 ^ B ≤ l₁.1 ∧ l₁.1 < 2 ^ (B + 1))
    (h2 : 2 ^ B ≤ l₂.1 ∧ l₂.1 < 2 ^ (B + 1)) : IsBandClause B (triCl l₀ l₁ l₂) :=
  ⟨l₀, l₁, l₂, rfl, h0, h1, h2⟩

private theorem isBand_ite' {B : ℕ} {P : Prop} [Decidable P] {p q : Clause ℕ}
    (hp : IsBandClause B p) (hq : IsBandClause B q) : IsBandClause B (if P then p else q) := by
  by_cases h : P
  · simpa only [h, ↓reduceIte] using hp
  · simpa only [h, ↓reduceIte] using hq

private theorem isBand_ite {B : ℕ} {P : Prop} [Decidable P] {p q : Clause ℕ}
    (hp : P → IsBandClause B p) (hq : ¬P → IsBandClause B q) :
    IsBandClause B (if P then p else q) := by
  by_cases h : P
  · simpa only [h, ↓reduceIte] using hp h
  · simpa only [h, ↓reduceIte] using hq h

private theorem isBand_xorCl (n : ℕ) {a b s : ℕ}
    (ha : 2 ^ tbl.varBitWidth n ≤ a ∧ a < 2 ^ (tbl.varBitWidth n + 1))
    (hb : 2 ^ tbl.varBitWidth n ≤ b ∧ b < 2 ^ (tbl.varBitWidth n + 1))
    (hs : 2 ^ tbl.varBitWidth n ≤ s ∧ s < 2 ^ (tbl.varBitWidth n + 1)) (off : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.xorCl n a b s off) :=
  isBand_ite' (isBand_triCl ha hb hs) <| isBand_ite' (isBand_triCl ha hb hs) <|
  isBand_ite' (isBand_triCl ha hb hs) <| isBand_ite' (isBand_triCl ha hb hs) (tbl.isBand_tautCl n)

private theorem isBand_xnorCl (n : ℕ) {a b e : ℕ}
    (ha : 2 ^ tbl.varBitWidth n ≤ a ∧ a < 2 ^ (tbl.varBitWidth n + 1))
    (hb : 2 ^ tbl.varBitWidth n ≤ b ∧ b < 2 ^ (tbl.varBitWidth n + 1))
    (he : 2 ^ tbl.varBitWidth n ≤ e ∧ e < 2 ^ (tbl.varBitWidth n + 1)) (off : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.xnorCl n a b e off) :=
  isBand_ite' (isBand_triCl ha hb he) <| isBand_ite' (isBand_triCl ha hb he) <|
  isBand_ite' (isBand_triCl ha hb he) <| isBand_ite' (isBand_triCl ha hb he) (tbl.isBand_tautCl n)

private theorem isBand_andCl (n : ℕ) {a b o : ℕ}
    (ha : 2 ^ tbl.varBitWidth n ≤ a ∧ a < 2 ^ (tbl.varBitWidth n + 1))
    (hb : 2 ^ tbl.varBitWidth n ≤ b ∧ b < 2 ^ (tbl.varBitWidth n + 1))
    (ho : 2 ^ tbl.varBitWidth n ≤ o ∧ o < 2 ^ (tbl.varBitWidth n + 1)) (off : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.andCl n a b o off) :=
  isBand_ite' (isBand_binCl ho ha) <| isBand_ite' (isBand_binCl ho hb) <|
  isBand_ite' (isBand_triCl ha hb ho) (tbl.isBand_tautCl n)

private theorem isBand_andNotCl (n : ℕ) {a b o : ℕ}
    (ha : 2 ^ tbl.varBitWidth n ≤ a ∧ a < 2 ^ (tbl.varBitWidth n + 1))
    (hb : 2 ^ tbl.varBitWidth n ≤ b ∧ b < 2 ^ (tbl.varBitWidth n + 1))
    (ho : 2 ^ tbl.varBitWidth n ≤ o ∧ o < 2 ^ (tbl.varBitWidth n + 1)) (off : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.andNotCl n a b o off) :=
  isBand_ite' (isBand_binCl ho ha) <| isBand_ite' (isBand_binCl ho hb) <|
  isBand_ite' (isBand_triCl ha hb ho) (tbl.isBand_tautCl n)

private theorem isBand_andEqBoolCl (n : ℕ) {a b o : ℕ}
    (ha : 2 ^ tbl.varBitWidth n ≤ a ∧ a < 2 ^ (tbl.varBitWidth n + 1))
    (hb : 2 ^ tbl.varBitWidth n ≤ b ∧ b < 2 ^ (tbl.varBitWidth n + 1))
    (ho : 2 ^ tbl.varBitWidth n ≤ o ∧ o < 2 ^ (tbl.varBitWidth n + 1)) (t : Bool) (off : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.andEqBoolCl n a b o t off) :=
  isBand_ite' (tbl.isBand_andCl n ha hb ho off) (tbl.isBand_andNotCl n ha hb ho off)

private theorem isBand_orCl (n : ℕ) {a b o : ℕ}
    (ha : 2 ^ tbl.varBitWidth n ≤ a ∧ a < 2 ^ (tbl.varBitWidth n + 1))
    (hb : 2 ^ tbl.varBitWidth n ≤ b ∧ b < 2 ^ (tbl.varBitWidth n + 1))
    (ho : 2 ^ tbl.varBitWidth n ≤ o ∧ o < 2 ^ (tbl.varBitWidth n + 1)) (off : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.orCl n a b o off) :=
  isBand_ite' (isBand_binCl ha ho) <| isBand_ite' (isBand_binCl hb ho) <|
  isBand_ite' (isBand_triCl ho ha hb) (tbl.isBand_tautCl n)

private theorem isBand_guardEqCl (n : ℕ) {g : Literal ℕ} {a b : ℕ}
    (hg : 2 ^ tbl.varBitWidth n ≤ g.1 ∧ g.1 < 2 ^ (tbl.varBitWidth n + 1))
    (ha : 2 ^ tbl.varBitWidth n ≤ a ∧ a < 2 ^ (tbl.varBitWidth n + 1))
    (hb : 2 ^ tbl.varBitWidth n ≤ b ∧ b < 2 ^ (tbl.varBitWidth n + 1)) (off : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.guardEqCl n g a b off) :=
  isBand_ite' (isBand_triCl hg ha hb) <| isBand_ite' (isBand_triCl hg ha hb) (tbl.isBand_tautCl n)

private theorem isBand_eqCl (n : ℕ) {a b : ℕ}
    (ha : 2 ^ tbl.varBitWidth n ≤ a ∧ a < 2 ^ (tbl.varBitWidth n + 1))
    (hb : 2 ^ tbl.varBitWidth n ≤ b ∧ b < 2 ^ (tbl.varBitWidth n + 1)) (off : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.eqCl n a b off) :=
  isBand_ite' (isBand_binCl ha hb) <| isBand_ite' (isBand_binCl ha hb) (tbl.isBand_tautCl n)

private theorem vBand (n wire blk tape layer sub : ℕ)
    (hw : wire < 2 ^ (tbl.m n + 1) := by omega) (hb : blk < 16 := by omega)
    (ht : tape < tbl.k + 1 := by omega)
    (hl : layer < (tbl.m n + 3) * (tbl.m n + 3) := by nlinarith)
    (hs : sub < 6 * tbl.m n + tbl.numTr + 24 := by omega) :
    2 ^ tbl.varBitWidth n ≤ tbl.varIdx n wire blk tape layer sub ∧
      tbl.varIdx n wire blk tape layer sub < 2 ^ (tbl.varBitWidth n + 1) :=
  tbl.varIdx_in_band n wire blk tape layer sub hw hb ht hl hs

private theorem isBand_oneHotCl (n wire blkHot blkOr len idx csel : ℕ)
    (hw : wire < 2 ^ (tbl.m n + 1)) (hbh : blkHot < rBlk) (hbo : blkOr < rBlk)
    (hlen : len ≤ tbl.rSub n) :
    IsBandClause (tbl.varBitWidth n) (tbl.oneHotCl n wire blkHot blkOr len idx csel) := by
  dsimp only [rBlk, rSub] at hbh hbo hlen
  dsimp only [oneHotCl]
  refine isBand_ite (fun _ => ?_) (fun _ => tbl.isBand_tautCl n)
  refine isBand_ite (fun _ => ?_) (fun _ => ?_)
  · have v1 := tbl.vBand n wire blkOr 0 0 0
    have v2 := tbl.vBand n wire blkHot 0 0 0
    exact isBand_ite' (isBand_binCl v1 v2) <| isBand_ite' (isBand_binCl v1 v2) <|
      isBand_ite' (isBand_unitCl v1) (tbl.isBand_tautCl n)
  · have v1 := tbl.vBand n wire blkOr 0 0 idx
    have v2 := tbl.vBand n wire blkOr 0 0 (idx - 1)
    have v3 := tbl.vBand n wire blkHot 0 0 idx
    exact isBand_ite' (isBand_binCl v1 v2) <| isBand_ite' (isBand_binCl v1 v3) <|
      isBand_ite' (isBand_triCl v1 v2 v3) <| isBand_ite' (isBand_binCl v2 v3) <|
      isBand_ite' (isBand_unitCl v1) (tbl.isBand_tautCl n)

private theorem isBand_blk0Cl (n idx : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.blk0Cl n idx) := by
  have hpow : 2 ^ (tbl.m n + 1) = 2 ^ tbl.m n * 2 := pow_succ 2 (tbl.m n)
  have hNpos : 0 < tbl.numTr := tbl.hnumTr
  dsimp only [blk0Cl]
  set t := idx / tbl.blk0PerStep
  set r := idx % tbl.blk0PerStep
  refine isBand_ite (fun ht => ?_) (fun _ => tbl.isBand_tautCl n)
  refine isBand_ite (fun _ => tbl.isBand_oneHotCl n t 0 1 tbl.numTr (r / 5) (r % 5) (by omega)
      (by decide) (by decide) (by dsimp only [rSub]; omega)) (fun h1 => ?_)
  refine isBand_ite (fun h2 => isBand_ite'
      (isBand_unitCl (tbl.vBand n t 0 0 0 (r - 5 * tbl.numTr))) (tbl.isBand_tautCl n))
    (fun h2 => ?_)
  refine isBand_ite (fun h3 => isBand_ite'
      (isBand_unitCl (tbl.vBand n t 0 0 0 (r - 6 * tbl.numTr))) (tbl.isBand_tautCl n))
    (fun h3 => ?_)
  refine isBand_ite (fun h4 => ?_) (fun h4 => ?_)
  · have ha : (r - 7 * tbl.numTr) / tbl.numTr < tbl.numTr := Nat.div_lt_of_lt_mul (by omega)
    have hb : (r - 7 * tbl.numTr) % tbl.numTr < tbl.numTr := Nat.mod_lt _ hNpos
    refine isBand_ite (fun hstep => ?_) (fun _ => tbl.isBand_tautCl n)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
    exact isBand_binCl (tbl.vBand n t 0 0 0 _) (tbl.vBand n (t + 1) 0 0 0 _)
  · refine isBand_ite (fun _ => ?_) (fun _ => ?_)
    · have v0 := tbl.vBand n t 2 0 0 0; have v1 := tbl.vBand n t 2 0 0 1
      have v2 := tbl.vBand n t 2 0 0 2
      exact isBand_ite' (isBand_triCl v0 v1 v2) <| isBand_ite' (isBand_binCl v0 v1) <|
        isBand_ite' (isBand_binCl v0 v2) <| isBand_ite' (isBand_binCl v1 v2) <|
        isBand_ite' (isBand_unitCl v0) <| isBand_ite' (isBand_unitCl v1) (tbl.isBand_tautCl n)
    · refine isBand_ite (fun hstep => ?_) (fun _ => tbl.isBand_tautCl n)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
      have hv' : (r - (7 * tbl.numTr + tbl.numTr * tbl.numTr + 6)) % 3 < 3 :=
        Nat.mod_lt _ (by omega)
      have ha : (r - (7 * tbl.numTr + tbl.numTr * tbl.numTr + 6)) / 3 % tbl.numTr < tbl.numTr :=
        Nat.mod_lt _ hNpos
      exact isBand_triCl (tbl.vBand n t 2 0 0 _) (tbl.vBand n t 0 0 0 _)
        (tbl.vBand n (t + 1) 2 0 0 _)

private theorem isBand_blk1Cl (n idx : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.blk1Cl n idx) := by
  have hm := tbl.two_le_m n
  have hpow : 2 ^ (tbl.m n + 1) = 2 ^ tbl.m n * 2 := pow_succ 2 (tbl.m n)
  dsimp only [blk1Cl]
  set t := idx / tbl.blk1PerStep n
  set r := idx % tbl.blk1PerStep n
  refine isBand_ite (fun ht => ?_) (fun _ => tbl.isBand_tautCl n)
  refine isBand_ite (fun h1 => ?_) (fun h1 => ?_)
  · have ha : r / 3 < tbl.numTr := Nat.div_lt_of_lt_mul (by omega)
    have hd : r % 3 < 3 := Nat.mod_lt _ (by omega)
    exact isBand_binCl (tbl.vBand n t 0 0 0 _) (tbl.vBand n t 4 0 0 _)
  refine isBand_ite (fun h2 => isBand_binCl (tbl.vBand n t 0 0 0 _) (tbl.vBand n t 4 0 0 3))
    (fun h2 => ?_)
  refine isBand_ite (fun h3 => isBand_binCl (tbl.vBand n t 0 0 0 _) (tbl.vBand n t 4 0 0 4))
    (fun h3 => ?_)
  refine isBand_ite (fun _ => ?_) (fun _ => ?_)
  · exact isBand_ite' (isBand_unitCl (tbl.vBand n t 5 0 0 0)) <|
      isBand_ite' (isBand_unitCl (tbl.vBand n t 5 0 1 0)) <|
      isBand_ite' (isBand_unitCl (tbl.vBand n t 5 0 2 0)) <|
      isBand_ite' (isBand_unitCl (tbl.vBand n t 5 0 4 0)) <|
      isBand_ite' (isBand_binCl (tbl.vBand n t 5 0 6 1) (tbl.vBand n t 5 0 2 (tbl.m n + 1))) <|
      isBand_ite' (isBand_binCl (tbl.vBand n t 5 0 6 2) (tbl.vBand n t 5 0 4 (tbl.m n + 1))) <|
      isBand_ite' (tbl.isBand_andCl n (tbl.vBand n t 4 0 0 0)
        (tbl.vBand n t 5 0 0 (tbl.m n + 1)) (tbl.vBand n t 5 0 6 3) _) <|
      isBand_ite' (tbl.isBand_andCl n (tbl.vBand n t 4 0 0 2)
        (tbl.vBand n t 5 0 1 (tbl.m n + 1)) (tbl.vBand n t 5 0 6 4) _) <|
      isBand_ite' (tbl.isBand_orCl n (tbl.vBand n t 4 0 0 1)
        (tbl.vBand n t 5 0 6 3) (tbl.vBand n t 5 0 6 5) _) <|
      isBand_ite' (tbl.isBand_orCl n (tbl.vBand n t 5 0 6 5)
        (tbl.vBand n t 5 0 6 4) (tbl.vBand n t 5 0 6 0) _) <|
      isBand_ite' (tbl.isBand_andNotCl n (tbl.vBand n t 4 0 0 2)
        (tbl.vBand n t 5 0 1 (tbl.m n + 1)) (tbl.vBand n t 5 0 6 1) _) <|
      tbl.isBand_andNotCl n (tbl.vBand n t 4 0 0 0)
        (tbl.vBand n t 5 0 0 (tbl.m n + 1)) (tbl.vBand n t 5 0 6 2) _
  · refine isBand_ite (fun hb => ?_) (fun _ => tbl.isBand_tautCl n)
    set b := (r - (5 * tbl.numTr + 24)) / 28
    have hip0 := tbl.vBand n t 3 0 0 b
    refine isBand_ite' (isBand_ite' (isBand_unitCl hip0) (tbl.isBand_tautCl n)) <|
      isBand_ite' (tbl.isBand_andNotCl n (tbl.vBand n t 5 0 0 b) hip0
        (tbl.vBand n t 5 0 0 (b + 1)) _) <|
      isBand_ite' (tbl.isBand_andEqBoolCl n (tbl.vBand n t 5 0 1 b) hip0
        (tbl.vBand n t 5 0 1 (b + 1)) _ _) ?_
    refine isBand_ite (fun ht1 => ?_) (fun _ => tbl.isBand_tautCl n)
    have hip1 := tbl.vBand n (t + 1) 3 0 0 b
    exact isBand_ite' (tbl.isBand_xorCl n hip0 (tbl.vBand n t 5 0 2 b)
        (tbl.vBand n t 5 0 3 b) _) <|
      isBand_ite' (tbl.isBand_andCl n hip0 (tbl.vBand n t 5 0 2 b)
        (tbl.vBand n t 5 0 2 (b + 1)) _) <|
      isBand_ite' (tbl.isBand_xorCl n hip1 (tbl.vBand n t 5 0 4 b)
        (tbl.vBand n t 5 0 5 b) _) <|
      isBand_ite' (tbl.isBand_andCl n hip1 (tbl.vBand n t 5 0 4 b)
        (tbl.vBand n t 5 0 4 (b + 1)) _) <|
      isBand_ite' (tbl.isBand_guardEqCl n (tbl.vBand n t 5 0 6 0) hip0 hip1 _) <|
      isBand_ite' (tbl.isBand_guardEqCl n (tbl.vBand n t 5 0 6 1)
        (tbl.vBand n t 5 0 3 b) hip1 _) <|
      isBand_ite' (tbl.isBand_guardEqCl n (tbl.vBand n t 5 0 6 2)
        (tbl.vBand n t 5 0 5 b) hip0 _) (tbl.isBand_tautCl n)

private theorem isBand_blk2Cl (n idx : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.blk2Cl n idx) := by
  have hm := tbl.two_le_m n
  have hpow : 2 ^ (tbl.m n + 1) = 2 ^ tbl.m n * 2 := pow_succ 2 (tbl.m n)
  dsimp only [blk2Cl]
  refine isBand_ite (fun hjt => ?_) (fun _ => tbl.isBand_tautCl n)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hjt
  obtain ⟨hj, ht⟩ := hjt
  set t := idx / tbl.blk2PerStep n % 2 ^ tbl.m n
  set j := idx / tbl.blk2PerStep n / 2 ^ tbl.m n
  refine isBand_ite (fun h1 => ?_) (fun h1 => ?_)
  · have ha : idx % tbl.blk2PerStep n / 3 < tbl.numTr := Nat.div_lt_of_lt_mul (by omega)
    have hd : idx % tbl.blk2PerStep n % 3 < 3 := Nat.mod_lt _ (by omega)
    exact isBand_binCl (tbl.vBand n t 0 0 0 _) (tbl.vBand n t 6 j 1 _)
  refine isBand_ite (fun _ =>
      isBand_ite' (isBand_unitCl (tbl.vBand n t 7 j 0 0)) <|
      isBand_ite' (isBand_unitCl (tbl.vBand n t 7 j 2 0)) <|
      isBand_ite' (isBand_binCl (tbl.vBand n t 6 j 1 2) (tbl.vBand n t 7 j 0 (tbl.m n + 1))) <|
      isBand_ite' (isBand_binCl (tbl.vBand n t 6 j 1 0) (tbl.vBand n t 7 j 2 (tbl.m n + 1)))
        (tbl.isBand_tautCl n)) (fun _ => ?_)
  refine isBand_ite (fun hb => ?_) (fun _ => tbl.isBand_tautCl n)
  set b := (idx % tbl.blk2PerStep n - (3 * tbl.numTr + 4)) / 22
  have hwp0 := tbl.vBand n t 6 j 0 b
  refine isBand_ite' (isBand_ite' (isBand_unitCl hwp0) (tbl.isBand_tautCl n)) ?_
  refine isBand_ite (fun ht1 => ?_) (fun _ => tbl.isBand_tautCl n)
  have hwp1 := tbl.vBand n (t + 1) 6 j 0 b
  exact isBand_ite' (tbl.isBand_xorCl n hwp0 (tbl.vBand n t 7 j 0 b) (tbl.vBand n t 7 j 1 b) _) <|
    isBand_ite' (tbl.isBand_andCl n hwp0 (tbl.vBand n t 7 j 0 b)
      (tbl.vBand n t 7 j 0 (b + 1)) _) <|
    isBand_ite' (tbl.isBand_xorCl n hwp1 (tbl.vBand n t 7 j 2 b) (tbl.vBand n t 7 j 3 b) _) <|
    isBand_ite' (tbl.isBand_andCl n hwp1 (tbl.vBand n t 7 j 2 b)
      (tbl.vBand n t 7 j 2 (b + 1)) _) <|
    isBand_ite' (tbl.isBand_guardEqCl n (tbl.vBand n t 6 j 1 1) hwp0 hwp1 _) <|
    isBand_ite' (tbl.isBand_guardEqCl n (tbl.vBand n t 6 j 1 2) (tbl.vBand n t 7 j 1 b) hwp1 _) <|
    isBand_ite' (tbl.isBand_guardEqCl n (tbl.vBand n t 6 j 1 0) (tbl.vBand n t 7 j 3 b) hwp0 _)
      (tbl.isBand_tautCl n)

private theorem isBand_blk3Cl (n idx : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.blk3Cl n idx) := by
  have hpow : 2 ^ (tbl.m n + 1) = 2 ^ tbl.m n * 2 := pow_succ 2 (tbl.m n)
  dsimp only [blk3Cl]
  refine isBand_ite (fun hjt => ?_) (fun _ => tbl.isBand_tautCl n)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hjt
  obtain ⟨hj, ht⟩ := hjt
  set t := idx / tbl.blk3PerStep n % 2 ^ tbl.m n
  set j := idx / tbl.blk3PerStep n / 2 ^ tbl.m n
  refine isBand_ite (fun hr => ?_) (fun hr => ?_)
  · have hb : idx % tbl.blk3PerStep n / 3 < tbl.m n + 1 := Nat.div_lt_of_lt_mul (by omega)
    exact isBand_ite' (isBand_ite' (isBand_unitCl (tbl.vBand n t 8 j 0 _)) (tbl.isBand_tautCl n)) <|
      tbl.isBand_eqCl n (tbl.vBand n t 8 j 0 _) (tbl.vBand n t 6 j 0 _) _
  · have hmod : idx % tbl.blk3PerStep n < tbl.blk3PerStep n :=
      Nat.mod_lt _ (by dsimp only [blk3PerStep]; omega)
    have ha : (idx % tbl.blk3PerStep n - 3 * (tbl.m n + 1)) / 4 < tbl.numTr := by
      dsimp only [blk3PerStep] at hmod hr ⊢; exact Nat.div_lt_of_lt_mul (by omega)
    have htr := tbl.vBand n t 0 0 0 ((idx % tbl.blk3PerStep n - 3 * (tbl.m n + 1)) / 4)
    exact isBand_ite' (isBand_binCl htr (tbl.vBand n t 8 j 0 (2 * tbl.m n + 1))) <|
      isBand_ite' (isBand_binCl htr (tbl.vBand n t 8 j 0 (2 * tbl.m n + 2))) <|
      isBand_ite' (isBand_binCl htr (tbl.vBand n t 8 j 0 (2 * tbl.m n + 3)))
        (isBand_binCl htr (tbl.vBand n t 8 j 0 (2 * tbl.m n + 4)))

private theorem isBand_blk4Cl (n idx : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.blk4Cl n idx) := by
  have hpow : 2 ^ (tbl.m n + 1) = 2 ^ tbl.m n * 2 := pow_succ 2 (tbl.m n)
  dsimp only [blk4Cl]
  set p := idx / tbl.blk4PerStep n
  set r := idx % tbl.blk4PerStep n
  refine isBand_ite (fun hp => ?_) (fun _ => tbl.isBand_tautCl n)
  refine isBand_ite (fun hr => ?_) (fun _ => ?_)
  · have hb : r / 5 < tbl.m n + 2 := Nat.div_lt_of_lt_mul (by omega)
    exact isBand_ite' (isBand_ite' (isBand_unitCl (tbl.vBand n p 8 tbl.k 0 _))
        (tbl.isBand_tautCl n)) <|
      isBand_ite' (isBand_unitCl (tbl.vBand n p 8 tbl.k 0 _)) <|
      isBand_ite' (isBand_ite' (isBand_unitCl (tbl.vBand n (2 ^ tbl.m n + p) 8 tbl.k 0 _))
        (isBand_unitCl (tbl.vBand n (2 ^ tbl.m n + p) 8 tbl.k 0 _))) <|
      isBand_ite' (tbl.isBand_eqCl n (tbl.vBand n (2 ^ tbl.m n + p) 8 tbl.k 0 _)
        (tbl.vBand n p 3 0 0 _) _) (tbl.isBand_tautCl n)
  · have hs3 := tbl.vBand n p 4 0 0 3; have hs4 := tbl.vBand n p 4 0 0 4
    exact isBand_ite' (isBand_unitCl (tbl.vBand n p 8 tbl.k 0 _)) <|
      isBand_ite' (isBand_unitCl (tbl.vBand n p 8 tbl.k 0 _)) <|
      isBand_ite' (isBand_ite' (isBand_unitCl (tbl.vBand n p 8 tbl.k 0 _)) (tbl.isBand_tautCl n)) <|
      isBand_ite' (isBand_ite' (isBand_unitCl (tbl.vBand n p 8 tbl.k 0 _)) (tbl.isBand_tautCl n)) <|
      isBand_ite' (tbl.isBand_eqCl n (tbl.vBand n (2 ^ tbl.m n + p) 8 tbl.k 0 _) hs3 _) <|
      isBand_ite' (tbl.isBand_eqCl n (tbl.vBand n (2 ^ tbl.m n + p) 8 tbl.k 0 _) hs4 _) <|
      isBand_ite' (tbl.isBand_eqCl n (tbl.vBand n (2 ^ tbl.m n + p) 8 tbl.k 0 _) hs3 _) <|
      isBand_ite' (tbl.isBand_eqCl n (tbl.vBand n (2 ^ tbl.m n + p) 8 tbl.k 0 _) hs4 _)
        (tbl.isBand_tautCl n)

private theorem isBand_sortCl (n tape L stage h i sub csel : ℕ) (hL : L ≤ tbl.m n + 1) :
    IsBandClause (tbl.varBitWidth n) (tbl.sortCl n tape L stage h i sub csel) := by
  dsimp only [sortCl]
  refine isBand_ite (fun hcond => ?_) (fun _ => tbl.isBand_tautCl n)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨⟨⟨htape, hst⟩, hh⟩, hi⟩, _⟩, hsub⟩ := hcond
  dsimp only [rTape] at htape
  have hWL : 2 ^ L ≤ 2 ^ (tbl.m n + 1) := Nat.pow_le_pow_right (by omega) hL
  have hp_lt : i ^^^ 2 ^ h < 2 ^ L := by
    simpa only [Nat.shiftLeft_eq, one_mul] using xor_pow_two_lt hi (by omega : h < L)
  have hℓ_lt : stage * (stage + 1) / 2 + (stage - h) + 1 < (tbl.m n + 3) * (tbl.m n + 3) := by
    have := Nat.div_le_self (stage * (stage + 1)) 2
    have := Nat.sub_le stage h
    nlinarith
  set ℓ := stage * (stage + 1) / 2 + (stage - h)
  set p := i ^^^ 2 ^ h
  refine isBand_ite (fun _ => isBand_ite (fun hsub' =>
      isBand_ite' (tbl.isBand_xnorCl n (tbl.vBand n p 8 tape ℓ sub) (tbl.vBand n i 8 tape ℓ sub)
        (tbl.vBand n i 10 tape ℓ sub) _) <|
      isBand_ite' (tbl.isBand_andNotCl n (tbl.vBand n i 8 tape ℓ sub) (tbl.vBand n p 8 tape ℓ sub)
        (tbl.vBand n i 11 tape ℓ sub) _) <|
      isBand_ite' (tbl.isBand_andCl n (tbl.vBand n i 10 tape ℓ sub) (tbl.vBand n i 9 tape ℓ sub)
        (tbl.vBand n i 11 tape ℓ (2 * L + 1 + sub)) _)
        (tbl.isBand_orCl n (tbl.vBand n i 11 tape ℓ sub)
          (tbl.vBand n i 11 tape ℓ (2 * L + 1 + sub)) (tbl.vBand n i 9 tape ℓ (sub + 1)) _))
      (fun _ => tbl.isBand_tautCl n)) (fun _ => ?_)
  have hsw := tbl.vBand n i 9 tape ℓ (2 * L + 2)
  refine isBand_ite (fun _ => isBand_ite' (isBand_ite' (isBand_unitCl (tbl.vBand n i 9 tape ℓ 0)) <|
      isBand_ite' (isBand_binCl hsw (tbl.vBand n i 9 tape ℓ (2 * L + 1)))
        (isBand_binCl hsw (tbl.vBand n i 9 tape ℓ (2 * L + 1)))) (tbl.isBand_tautCl n))
    (fun _ => ?_)
  have hli := tbl.vBand n i 8 tape ℓ sub; have hlp := tbl.vBand n p 8 tape ℓ sub
  have hni := tbl.vBand n i 8 tape (ℓ + 1) sub; have hnp := tbl.vBand n p 8 tape (ℓ + 1) sub
  exact isBand_ite' (tbl.isBand_guardEqCl n hsw hni hlp _) <|
    isBand_ite' (tbl.isBand_guardEqCl n hsw hni hli _) <|
    isBand_ite' (tbl.isBand_guardEqCl n hsw hnp hli _) <|
    isBand_ite' (tbl.isBand_guardEqCl n hsw hnp hlp _) (tbl.isBand_tautCl n)

private theorem isBand_adjCl (n tape L u sub csel : ℕ) (hL : L ≤ tbl.m n + 1) :
    IsBandClause (tbl.varBitWidth n) (tbl.adjCl n tape L u sub csel) := by
  dsimp only [adjCl]
  refine isBand_ite (fun hcond => ?_) (fun _ => tbl.isBand_tautCl n)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨htape, hu⟩, hsub⟩ := hcond
  dsimp only [rTape] at htape
  have hWL : 2 ^ L ≤ 2 ^ (tbl.m n + 1) := Nat.pow_le_pow_right (by omega) hL
  have hm := tbl.two_le_m n
  have hlast_lt : L * (L + 1) / 2 < (tbl.m n + 3) * (tbl.m n + 3) := by
    have := Nat.div_le_self (L * (L + 1)) 2; nlinarith
  set Llast := L * (L + 1) / 2
  refine isBand_ite' (isBand_ite'
      (isBand_unitCl (tbl.vBand n 0 8 tape Llast (2 * L + 1))) (tbl.isBand_tautCl n)) <|
    isBand_ite' (isBand_ite'
      (isBand_unitCl (tbl.vBand n 0 8 tape Llast (2 * L + 2))) (tbl.isBand_tautCl n)) ?_
  refine isBand_ite (fun hu1 => ?_) (fun _ => tbl.isBand_tautCl n)
  have hsame := tbl.vBand n u 12 tape 1 (L + 1)
  have hr0 := tbl.vBand n (u + 1) 8 tape Llast (2 * L + 1)
  have hr1 := tbl.vBand n (u + 1) 8 tape Llast (2 * L + 2)
  exact isBand_ite'
      (isBand_ite' (isBand_unitCl (tbl.vBand n u 12 tape 1 0)) (tbl.isBand_tautCl n)) <|
    isBand_ite' (tbl.isBand_xnorCl n (tbl.vBand n u 8 tape Llast (L + sub))
      (tbl.vBand n (u + 1) 8 tape Llast (L + sub)) (tbl.vBand n u 12 tape 0 sub) _) <|
    isBand_ite' (tbl.isBand_andCl n (tbl.vBand n u 12 tape 1 sub) (tbl.vBand n u 12 tape 0 sub)
      (tbl.vBand n u 12 tape 1 (sub + 1)) _) <|
    isBand_ite' (isBand_ite' (tbl.isBand_guardEqCl n hsame hr0
        (tbl.vBand n u 8 tape Llast (2 * L + 3)) _) <|
      isBand_ite' (tbl.isBand_guardEqCl n hsame hr1 (tbl.vBand n u 8 tape Llast (2 * L + 4)) _) <|
      isBand_ite' (isBand_binCl hsame hr0) <|
      isBand_ite' (isBand_binCl hsame hr1) (tbl.isBand_tautCl n)) (tbl.isBand_tautCl n)

theorem isBand_indepClauseAt (n idx : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.indepClauseAt n idx) :=
  isBand_ite' (tbl.isBand_blk0Cl n _) <|
  isBand_ite' (tbl.isBand_blk1Cl n _) <|
  isBand_ite' (tbl.isBand_blk2Cl n _) <|
  isBand_ite' (tbl.isBand_blk3Cl n _) <|
  isBand_ite' (tbl.isBand_blk4Cl n _) <|
  isBand_ite' (isBand_ite' (tbl.isBand_sortCl n _ (tbl.m n) _ _ _ _ _ (Nat.le_succ _))
    (tbl.isBand_tautCl n)) <|
  isBand_ite' (tbl.isBand_sortCl n tbl.k (tbl.m n + 1) _ _ _ _ _ le_rfl) <|
  isBand_ite' (isBand_ite' (tbl.isBand_adjCl n _ (tbl.m n) _ _ _ (Nat.le_succ _))
    (tbl.isBand_tautCl n)) <|
  isBand_ite' (tbl.isBand_adjCl n tbl.k (tbl.m n + 1) _ _ _ le_rfl) (tbl.isBand_tautCl n)

theorem isBand_inputClauseAt (n p : ℕ) (b : Bool) (sub : ℕ) :
    IsBandClause (tbl.varBitWidth n) (tbl.inputClauseAt n p b sub) := by
  have hpow : 2 ^ (tbl.m n + 1) = 2 ^ tbl.m n * 2 := pow_succ 2 (tbl.m n)
  dsimp only [inputClauseAt]
  refine isBand_ite (fun hp => ?_) (fun _ => tbl.isBand_tautCl n)
  exact isBand_ite' (isBand_unitCl (tbl.vBand n p 8 tbl.k 0 _))
    (isBand_unitCl (tbl.vBand n p 8 tbl.k 0 _))

/-- Exact constant-width encoding length for any list of band-bounded 3-literal clauses. -/
theorem length_encCNF_of_isBand {B : ℕ} {φ : CNF ℕ} (h : ∀ cl ∈ φ, IsBandClause B cl) :
    (encCNF φ).length = φ.length * clauseBitWidth B := by
  induction φ with
  | nil => simp [encCNF]
  | cons cl tl ih =>
    have hcl := (h cl List.mem_cons_self).length_frameClause
    have htl := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    change (frameClause cl ++ encCNF tl).length = (tl.length + 1) * clauseBitWidth B
    rw [List.length_append, hcl, htl, Nat.succ_mul, Nat.add_comm]

/-- Every clause in `tbl.formula x` is a 3-literal band clause in `[2 ^ B(n), 2 ^ (B(n) + 1) - 1]`,
where `n = x.length`. -/
theorem isBandClause_of_mem_formula (x : List Bool) {cl : Clause ℕ} (hcl : cl ∈ tbl.formula x) :
    IsBandClause (tbl.varBitWidth x.length) cl := by
  simp only [formula, List.mem_append, List.mem_map, List.mem_range] at hcl
  rcases hcl with ⟨idx, _, rfl⟩ | ⟨idx, _, rfl⟩
  · exact tbl.isBand_indepClauseAt x.length idx
  · exact tbl.isBand_inputClauseAt x.length _ _ _

/-- Every clause in `tbl.formula x` has exact length `3`. -/
theorem length_eq_three_of_mem_formula (x : List Bool) {cl : Clause ℕ}
    (hcl : cl ∈ tbl.formula x) : cl.length = 3 :=
  (tbl.isBandClause_of_mem_formula x hcl).length_eq_three

/-- Exact bit-length of `encCNF (tbl.formula x)`. -/
theorem length_encCNF_formula (x : List Bool) :
    (encCNF (tbl.formula x)).length =
      (tbl.numIndepClauses x.length + 2 * x.length) *
        clauseBitWidth (tbl.varBitWidth x.length) := by
  rw [length_encCNF_of_isBand fun _ hcl => tbl.isBandClause_of_mem_formula x hcl]
  simp only [formula, List.length_append, List.length_map, List.length_range]

/-- Exact `O(1)`-clause bit lookup in `encCNF φ` for any constant-width list of clauses `φ`. -/
theorem getD_encCNF_of_isBand {B : ℕ} {φ : CNF ℕ} (h : ∀ cl ∈ φ, IsBandClause B cl)
    {q : ℕ} (hq : q < φ.length * clauseBitWidth B) :
    (encCNF φ).getD q false =
      (frameClause (φ.getD (q / clauseBitWidth B) [])).getD (q % clauseBitWidth B) false := by
  set W := clauseBitWidth B
  have hWpos : 0 < W := by dsimp only [W, clauseBitWidth]; omega
  induction φ generalizing q with
  | nil => simp at hq
  | cons cl tl ih =>
    have hcl_len : (frameClause cl).length = W := (h cl List.mem_cons_self).length_frameClause
    have htl : ∀ c ∈ tl, IsBandClause B c := fun c hc => h c (List.mem_cons_of_mem _ hc)
    change (frameClause cl ++ encCNF tl).getD q false = _
    by_cases hlt : q < W
    · have hdiv : q / W = 0 := Nat.div_eq_of_lt hlt
      have hmod : q % W = q := Nat.mod_eq_of_lt hlt
      rw [hdiv, hmod, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
    · have hge : W ≤ q := Nat.le_of_not_lt hlt
      have hdiv : q / W = (q - W) / W + 1 := by
        have hqeq : q = (q - W) + W := (Nat.sub_add_cancel hge).symm
        conv_lhs => rw [hqeq]
        rw [Nat.add_div_right _ hWpos]
      have hmod : q % W = (q - W) % W := by
        have hqeq : q = (q - W) + W := (Nat.sub_add_cancel hge).symm
        conv_lhs => rw [hqeq]
        rw [Nat.add_mod_right]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcl_len,
        ← List.getD_eq_getElem?_getD,
        ih htl (by simp only [List.length_cons, Nat.succ_mul] at hq; omega),
        hdiv, hmod, List.getD_cons_succ]

/-- Exact bit lookup at position `q < (encCNF (tbl.formula x)).length` via a single clause! -/
theorem getD_encCNF_formula (x : List Bool) {q : ℕ} (hq : q < (encCNF (tbl.formula x)).length) :
    let W := clauseBitWidth (tbl.varBitWidth x.length)
    let cIdx := q / W
    let bitOff := q % W
    (encCNF (tbl.formula x)).getD q false =
      if cIdx < tbl.numIndepClauses x.length then
        (frameClause (tbl.indepClauseAt x.length cIdx)).getD bitOff false
      else
        let j := cIdx - tbl.numIndepClauses x.length
        (frameClause (tbl.inputClauseAt x.length (j / 2) (x.getD (j / 2) false) (j % 2))).getD
          bitOff false := by
  have hband : ∀ cl ∈ tbl.formula x, IsBandClause (tbl.varBitWidth x.length) cl :=
    fun _ hcl => tbl.isBandClause_of_mem_formula x hcl
  have hlen := tbl.length_encCNF_formula x
  have hq' : q < (tbl.formula x).length * clauseBitWidth (tbl.varBitWidth x.length) := by
    rwa [length_encCNF_of_isBand hband] at hq
  rw [getD_encCNF_of_isBand hband hq']
  set W := clauseBitWidth (tbl.varBitWidth x.length)
  have hWpos : 0 < W := by dsimp only [W, clauseBitWidth]; omega
  have hc_lt : q / W < tbl.numIndepClauses x.length + 2 * x.length := by
    rw [Nat.div_lt_iff_lt_mul hWpos]; rwa [hlen] at hq
  dsimp only
  have hcl_eq : (tbl.formula x).getD (q / W) [] =
      if q / W < tbl.numIndepClauses x.length then tbl.indepClauseAt x.length (q / W)
      else
        let j := q / W - tbl.numIndepClauses x.length
        tbl.inputClauseAt x.length (j / 2) (x.getD (j / 2) false) (j % 2) := by
    rw [formula, List.getD_eq_getElem?_getD]
    by_cases hc : q / W < tbl.numIndepClauses x.length
    · rw [ite_eq_left hc, List.getElem?_append_left (by simp [hc]),
        List.getElem?_map, List.getElem?_range hc]; rfl
    · rw [ite_eq_right hc, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
  rw [hcl_eq]
  by_cases hc : q / W < tbl.numIndepClauses x.length
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- Asymptotic quasilinear upper bound on `numIndepClauses n`:
`O((n + 2) * (log₂ (n + 2) + 1) ^ 3)`. -/
theorem exists_numIndepClauses_le :
    ∃ C : ℕ, ∀ n, tbl.numIndepClauses n ≤ C * (n + 2) * (Nat.log2 (n + 2) + 1) ^ 3 := by
  let K0 := tbl.c₁ + tbl.c₂ + 4
  let Km := K0.size + 3
  have hm_le (n : ℕ) : tbl.m n + 2 ≤ (Km + 2) * (Nat.log2 (n + 2) + 1) := by
    have := tbl.m_le_log2 n
    have h1 : 1 ≤ Nat.log2 (n + 2) + 1 := by omega
    dsimp only [Km, K0]
    nlinarith
  have hW_le (n : ℕ) : 2 ^ tbl.m n ≤ 2 * K0 * (n + 2) := tbl.two_pow_m_le n
  let A := Km + 2
  let B0 := tbl.blk0PerStep + (5 * tbl.numTr + 28 * A + 24) +
    tbl.k * (3 * tbl.numTr + 22 * A + 4) + tbl.k * (3 * A + 4 * tbl.numTr) +
    (5 * A + 14) + tbl.k * A ^ 2 * (2 * A + 5) * 24 +
    2 * A ^ 2 * (2 * A + 5) * 24 + tbl.k * A * 16 + 2 * A * 16
  refine ⟨2 * K0 * (B0 + 1), fun n => ?_⟩
  set L := Nat.log2 (n + 2) + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have hL2 : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
  have hL3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by decide)
  have hL13 : L ≤ L ^ 3 := hL2.trans hL3
  have h1L3 : 1 ≤ L ^ 3 := hL1.trans hL13
  have hmA : tbl.m n + 2 ≤ A * L := hm_le n
  have hW := hW_le n
  have hW2 : 2 ^ (tbl.m n + 1) = 2 * 2 ^ tbl.m n := by rw [pow_succ]; ring
  have hcube (x : ℕ) (hx : x ≤ A * L) :
      x * x * (2 * x + 5) ≤ A ^ 2 * (2 * A + 5) * L ^ 3 := by
    calc x * x * (2 * x + 5)
        ≤ (A * L * (A * L)) * ((2 * A + 5) * L) :=
          Nat.mul_le_mul (Nat.mul_le_mul hx hx) (by nlinarith)
      _ = A ^ 2 * (2 * A + 5) * L ^ 3 := by ring
  have hc0 := hcube (tbl.m n) (by omega)
  have hc1 := hcube (tbl.m n + 1) (by omega)
  have hper : tbl.blk0PerStep + tbl.blk1PerStep n + tbl.k * tbl.blk2PerStep n +
      tbl.k * tbl.blk3PerStep n + tbl.blk4PerStep n +
      tbl.k * (tbl.m n * tbl.m n * (2 * tbl.m n + 5)) * 24 +
      2 * ((tbl.m n + 1) * (tbl.m n + 1) * (2 * (tbl.m n + 1) + 5)) * 24 +
      tbl.k * (tbl.m n + 1) * 16 + 2 * (tbl.m n + 2) * 16 ≤ B0 * L ^ 3 := by
    dsimp only [blk1PerStep, blk2PerStep, blk3PerStep, blk4PerStep, B0]
    have h0 : tbl.blk0PerStep ≤ tbl.blk0PerStep * L ^ 3 := Nat.le_mul_of_pos_right _ h1L3
    have h1 : 5 * tbl.numTr + 28 * (tbl.m n + 1) + 24 ≤ (5 * tbl.numTr + 28 * A + 24) * L ^ 3 := by
      nlinarith
    have h2 : tbl.k * (3 * tbl.numTr + 22 * (tbl.m n + 1) + 4) ≤
        tbl.k * (3 * tbl.numTr + 22 * A + 4) * L ^ 3 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)
    have h3 : tbl.k * (3 * (tbl.m n + 1) + 4 * tbl.numTr) ≤
        tbl.k * (3 * A + 4 * tbl.numTr) * L ^ 3 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)
    have h4 : 5 * (tbl.m n + 2) + 14 ≤ (5 * A + 14) * L ^ 3 := by nlinarith
    have h5a : tbl.k * (tbl.m n * tbl.m n * (2 * tbl.m n + 5)) * 24 ≤
        tbl.k * A ^ 2 * (2 * A + 5) * 24 * L ^ 3 := by
      have := Nat.mul_le_mul_right 24 (Nat.mul_le_mul_left tbl.k hc0); linarith
    have h5b : 2 * ((tbl.m n + 1) * (tbl.m n + 1) * (2 * (tbl.m n + 1) + 5)) * 24 ≤
        2 * A ^ 2 * (2 * A + 5) * 24 * L ^ 3 := by nlinarith
    have h6a : tbl.k * (tbl.m n + 1) * 16 ≤ tbl.k * A * 16 * L ^ 3 := by
      have : tbl.k * (tbl.m n + 1) ≤ tbl.k * (A * L ^ 3) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      linarith
    have h6b : 2 * (tbl.m n + 2) * 16 ≤ 2 * A * 16 * L ^ 3 := by nlinarith
    linarith
  have hsum : tbl.numIndepClauses n ≤ 2 ^ tbl.m n * (B0 * L ^ 3) := by
    have heq : tbl.numIndepClauses n = 2 ^ tbl.m n *
        (tbl.blk0PerStep + tbl.blk1PerStep n + tbl.k * tbl.blk2PerStep n +
          tbl.k * tbl.blk3PerStep n + tbl.blk4PerStep n +
          tbl.k * (tbl.m n * tbl.m n * (2 * tbl.m n + 5)) * 24 +
          2 * ((tbl.m n + 1) * (tbl.m n + 1) * (2 * (tbl.m n + 1) + 5)) * 24 +
          tbl.k * (tbl.m n + 1) * 16 + 2 * (tbl.m n + 2) * 16) := by
      dsimp only [numIndepClauses, blk0Size, blk1Size, blk2Size, blk3Size, blk4Size,
        blk5aSize, blk5bSize, blk6aSize, blk6bSize]
      rw [hW2]; ring
    rw [heq]; exact Nat.mul_le_mul_left _ hper
  calc tbl.numIndepClauses n ≤ 2 ^ tbl.m n * (B0 * L ^ 3) := hsum
    _ ≤ (2 * K0 * (n + 2)) * ((B0 + 1) * L ^ 3) :=
        Nat.mul_le_mul hW (Nat.mul_le_mul_right _ (Nat.le_succ _))
    _ = 2 * K0 * (B0 + 1) * (n + 2) * L ^ 3 := by ring

/-- Upper bound `varBitWidth n = O(log₂ (n + 2) + 1)`. -/
theorem exists_varBitWidth_le :
    ∃ C : ℕ, ∀ n, tbl.varBitWidth n + 1 ≤ C * (Nat.log2 (n + 2) + 1) := by
  let K0 := tbl.c₁ + tbl.c₂ + 4
  let A := K0.size + 5
  have hm_le (n : ℕ) : tbl.m n + 3 ≤ (A + 1) * (Nat.log2 (n + 2) + 1) := by
    have := tbl.m_le_log2 n
    have h1 : 1 ≤ Nat.log2 (n + 2) + 1 := by omega
    dsimp only [A, K0]; nlinarith
  let Kconst := rBlk * tbl.rTape * (A + 1) ^ 2 * (6 * (A + 1) + tbl.numTr + 24)
  refine ⟨2 * K0 + Kconst.size + 4 * (A + 1) + 10, fun n => ?_⟩
  set L := Nat.log2 (n + 2) + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have h2m : 2 ^ (tbl.m n + 1) ≤ 2 ^ (L + (K0.size + 4)) := by
    apply Nat.pow_le_pow_right (by omega)
    have := tbl.m_le_log2 n; dsimp only [L, K0]; omega
  have hmL : tbl.m n + 3 ≤ (A + 1) * L := hm_le n
  have hrl : tbl.rLay n ≤ (A + 1) ^ 2 * L ^ 2 := by
    dsimp only [rLay]
    calc (tbl.m n + 3) * (tbl.m n + 3) ≤ ((A + 1) * L) * ((A + 1) * L) := Nat.mul_le_mul hmL hmL
      _ = (A + 1) ^ 2 * L ^ 2 := by ring
  have hrs : tbl.rSub n ≤ (6 * (A + 1) + tbl.numTr + 24) * L := by
    dsimp only [rSub]; nlinarith
  have hL3 : L ^ 3 ≤ 2 ^ (3 * L) := by
    have hL2pow : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
    calc L ^ 3 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left hL2pow 3
      _ = 2 ^ (3 * L) := by rw [← pow_mul, mul_comm]
  have hmax : tbl.maxRawVar n < 2 ^ (L + (K0.size + 4) + Kconst.size + 3 * L) := by
    have hKc := Nat.lt_size_self Kconst
    have hprod : tbl.maxRawVar n ≤ 2 ^ (L + (K0.size + 4)) * Kconst * L ^ 3 := by
      dsimp only [maxRawVar, Kconst]
      calc 2 ^ (tbl.m n + 1) * rBlk * tbl.rTape * tbl.rLay n * tbl.rSub n
          ≤ 2 ^ (L + (K0.size + 4)) * rBlk * tbl.rTape * ((A + 1) ^ 2 * L ^ 2) *
              ((6 * (A + 1) + tbl.numTr + 24) * L) := by gcongr
        _ = 2 ^ (L + (K0.size + 4)) *
              (rBlk * tbl.rTape * (A + 1) ^ 2 * (6 * (A + 1) + tbl.numTr + 24)) * L ^ 3 := by ring
    have hlt : 2 ^ (L + (K0.size + 4)) * Kconst * L ^ 3 <
        2 ^ (L + (K0.size + 4)) * 2 ^ Kconst.size * 2 ^ (3 * L) := by
      have h1 : 2 ^ (L + (K0.size + 4)) * Kconst <
          2 ^ (L + (K0.size + 4)) * 2 ^ Kconst.size :=
        Nat.mul_lt_mul_of_pos_left hKc (Nat.two_pow_pos _)
      exact (Nat.mul_lt_mul_of_pos_right h1 (by positivity)).trans_le
        (Nat.mul_le_mul_left _ hL3)
    have hpow_eq : 2 ^ (L + (K0.size + 4) + Kconst.size + 3 * L) =
        2 ^ (L + (K0.size + 4)) * 2 ^ Kconst.size * 2 ^ (3 * L) := by
      rw [pow_add, pow_add]
    rw [hpow_eq]; exact hprod.trans_lt hlt
  have hsz : tbl.varBitWidth n ≤ L + (K0.size + 4) + Kconst.size + 3 * L :=
    Nat.size_le.2 hmax
  have hK0sz : K0.size ≤ K0 := Nat.size_le.2 Nat.lt_two_pow_self
  nlinarith

/-- Quasilinear encoded length bound
`|encCNF (tbl.formula x)| ≤ C * (|x| + 2) * (log₂ (|x| + 2) + 1) ^ 4`. -/
theorem exists_length_encCNF_formula_le :
    ∃ C : ℕ, ∀ x, (encCNF (tbl.formula x)).length ≤
      C * (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ 4 := by
  obtain ⟨C₁, hC₁⟩ := tbl.exists_numIndepClauses_le
  obtain ⟨C₂, hC₂⟩ := tbl.exists_varBitWidth_le
  refine ⟨(C₁ + 2) * (24 * C₂ + 55), fun x => ?_⟩
  rw [tbl.length_encCNF_formula x]
  set L := Nat.log2 (x.length + 2) + 1
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have h1L3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
  have h1 : tbl.numIndepClauses x.length ≤ C₁ * (x.length + 2) * L ^ 3 := hC₁ x.length
  have h2 : tbl.varBitWidth x.length + 1 ≤ C₂ * L := hC₂ x.length
  have hcnt : tbl.numIndepClauses x.length + 2 * x.length ≤ (C₁ + 2) * (x.length + 2) * L ^ 3 := by
    have h2x : 2 * x.length ≤ 2 * (x.length + 2) * L ^ 3 := by nlinarith
    nlinarith
  have hw : clauseBitWidth (tbl.varBitWidth x.length) ≤ (24 * C₂ + 55) * L := by
    dsimp only [clauseBitWidth]; nlinarith
  calc (tbl.numIndepClauses x.length + 2 * x.length) * clauseBitWidth (tbl.varBitWidth x.length)
      ≤ ((C₁ + 2) * (x.length + 2) * L ^ 3) * ((24 * C₂ + 55) * L) := Nat.mul_le_mul hcnt hw
    _ = (C₁ + 2) * (24 * C₂ + 55) * (x.length + 2) * L ^ 4 := by ring

end LinTable

end Cslib.Complexity.TimeSpace
