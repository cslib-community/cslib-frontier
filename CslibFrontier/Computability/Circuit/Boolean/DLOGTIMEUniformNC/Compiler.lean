/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Basic
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC.GateKit

import CslibFrontier.Computability.Circuit.Boolean.RevHeap
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power-of-2-aligned 5-stage De Morgan compiler for `TCⁱ` and `ACⁱ[q]`

Compiles any `Unbounded.extSignature` circuit `C` (with `n + C.size < 2 ^ r` and
`C.FanInAtMost (2 ^ r - 1)`, `4 ≤ r`) into a fan-in-2 De Morgan circuit of exact power-of-2 size
`2 ^ (r + blockBits mode r)` and depth `O((r + H) * C.depth)`, parameterized by an extended gate
mode (`ExtGateMode.maj` or `ExtGateMode.mod q`) and a Stage-4 delay-chain horizon `H`.

Every source gate `g < 2 ^ r` occupies an aligned block of `2 ^ blockBits` gates structured into
five power-of-2-aligned stages (`stage ∈ 0..4`):
* **Stage 0 (Leaves & constants):** `2 ^ (2 * r)` pairs `(j, v)` per side (`trueLeaf`, `falseLeaf`)
  querying edge existence `(2, n, g, j, v)` directly — requiring no search over `v` and no arity
  lookup — plus `falseWire` and `trueWire`.
* **Stage 1 (Dual CSA trees):** reverse-heap 4-to-2 carry-save trees over `2 ^ (2 * r)` leaves and
  word width `W = 2 * r + 1` for both `trueCount` (`side = 0`) and `falseCount` (`side = 1`).
* **Stage 2 (Dual `W`-bit ripple-carry adders):** resolves the carry-save pair into exact `W`-bit
  binary numerals for `trueCount` and `falseCount`.
* **Stage 3 (Uniform gate evaluator & selector):** computes `anyT` (`OR`), `anyF` (`AND`/`NOT`),
  `falseCount ≤ trueCount` (`MAJ`), and (for `q ≥ 2`) an MSB-to-LSB `q`-state residue automaton
  (`MOD_q`), then selects by `sourceKind C g ∈ 0..3` at `(step = W, gloc = 3)`.
* **Stage 4 (Length-`H` `AND(x, x)` delay chain):** ensures every external child wire enters the
  child block at delay depth `H`, so any Ruzzo `U_E` path of length `≤ H` crosses at most one
  source-gate boundary.
-/

public section

namespace Cslib.Circuits.Boolean.DLOGTIMEUniformNC

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.UniformTC

private theorem mul_add_div_right_eq {a b c : ℕ} (hc : c < b) : (a * b + c) / b = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]

/-! ### Part 1: Extended gate mode and power-of-2 block geometry -/

/-- Extended gate family supported by the uniform De Morgan compilers (`MAJ` or `MOD_q`). -/
inductive ExtGateMode where
  /-- Majority gates (`TCⁱ`). -/
  | maj
  /-- Modular counting gates (`ACⁱ[q]`). -/
  | mod (q : ℕ)
  deriving DecidableEq, Repr

/-- Boolean gate family associated with `ExtGateMode`. -/
@[expose] def ExtGateMode.gateFn : ExtGateMode → (m : ℕ) → BitString m → Bool
  | .maj => majority
  | .mod q => modGate q

/-- Extended unbounded interpretation associated with `ExtGateMode`. -/
@[expose] def ExtGateMode.interp (mode : ExtGateMode) :
    Interpretation Unbounded.extSignature Bool :=
  Unbounded.extInterpretation mode.gateFn

/-- Bit width of Stage-3 local gate index `gloc < 2 ^ mode.qPad`. -/
@[expose] def ExtGateMode.qPad : ExtGateMode → ℕ
  | .maj => 4
  | .mod q => Nat.size (8 * q * q + 16)

private theorem ExtGateMode.qPad_ge_four (mode : ExtGateMode) : 4 ≤ mode.qPad := by
  cases mode with
  | maj => exact le_rfl
  | mod q =>
    have hlt : 16 < 2 ^ Nat.size (8 * q * q + 16) := by
      have h1 : 8 * q * q + 16 < 2 ^ Nat.size (8 * q * q + 16) := Nat.size_le.mp le_rfl
      omega
    have hpow : 2 ^ 4 < 2 ^ Nat.size (8 * q * q + 16) := by simpa using hlt
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)

private theorem ExtGateMode.mod_gloc_bound (q : ℕ) :
    8 + 4 * q * q < 2 ^ (ExtGateMode.mod q).qPad := by
  have h1 : 8 * q * q + 16 < 2 ^ Nat.size (8 * q * q + 16) := Nat.size_le.mp le_rfl
  dsimp only [ExtGateMode.qPad]
  nlinarith

/-- Bit width of exact leaf counts (`2 ^ (2 * r) < 2 ^ (2 * r + 1)`). -/
@[expose] def wordWidth (r : ℕ) : ℕ := 2 * r + 1

/-- Bit width of the within-stage offset (`stageShift = 3 * r + 7 + qPad`). -/
@[expose] def stageShift (mode : ExtGateMode) (r : ℕ) : ℕ := 3 * r + 7 + mode.qPad

/-- Bit width of a single source-gate block (`blockBits = stageShift + 3`). -/
@[expose] def blockBits (mode : ExtGateMode) (r : ℕ) : ℕ := stageShift mode r + 3

/-- Power-of-2 stride of each compiled block (`2 ^ blockBits`). -/
@[expose] def blockStride (mode : ExtGateMode) (r : ℕ) : ℕ := 2 ^ blockBits mode r

/-- Within-block offset of stage `st ∈ 0..7`. -/
@[expose] def stageOffset (mode : ExtGateMode) (r st : ℕ) : ℕ := st * 2 ^ stageShift mode r

/-- Within-block offset of the Stage-4 output gate (`stage = 4, sub = H`). -/
@[expose] def outOff (mode : ExtGateMode) (r H : ℕ) : ℕ := stageOffset mode r 4 + H

/-- Total gate count of the compiled De Morgan circuit (`2 ^ (r + blockBits)`). -/
@[expose] def totalGates (mode : ExtGateMode) (r : ℕ) : ℕ := 2 ^ (r + blockBits mode r)

/-- Maps a source wire `v` to its compiled wire (`v` for inputs, block output for source gates). -/
@[expose] def mapWire (mode : ExtGateMode) (n r H v : ℕ) : ℕ :=
  if v < n then v else n + (v - n) * blockStride mode r + outOff mode r H

/-- Stage-0 `false` constant wire inside a block at base `base`. -/
@[expose] def falseWire (base r : ℕ) : ℕ := base + 2 ^ (2 * r + 1)

/-- Stage-0 `true` constant wire inside a block at base `base`. -/
@[expose] def trueWire (base r : ℕ) : ℕ := base + 2 ^ (2 * r + 1) + 1

/-- Stage-0 leaf wire `(side, idx)` (`side ∈ {0, 1}`, `idx < 2 ^ (2 * r)`). -/
@[expose] def leafWire (base r side idx : ℕ) : ℕ := base + side * 2 ^ (2 * r) + idx

/-- Stage-1 CSA gate wire `(k, side, bit, gate)`. -/
@[expose] def stage1Wire (mode : ExtGateMode) (base r k side bit gate : ℕ) : ℕ :=
  base + stageOffset mode r 1 + (((k * 2 + side) * 2 ^ r + bit) * 32 + gate)

/-- Stage-2 ripple-adder gate wire `(bit, side, gate)`. -/
@[expose] def stage2Wire (mode : ExtGateMode) (base r bit side gate : ℕ) : ℕ :=
  base + stageOffset mode r 2 + ((bit * 2 + side) * 16 + gate)

/-- Stage-3 evaluator gate wire `(step, gloc)`. -/
@[expose] def stage3Wire (mode : ExtGateMode) (base r step gloc : ℕ) : ℕ :=
  base + stageOffset mode r 3 + (step * 2 ^ mode.qPad + gloc)

/-- Stage-4 delay-chain wire at delay index `t`. -/
@[expose] def stage4Wire (mode : ExtGateMode) (base r t : ℕ) : ℕ :=
  base + stageOffset mode r 4 + t

/-- Output gate local index in Stage 3 for the `MOD_q` residue-zero state (`q ≥ 2`). -/
@[expose] def modOutGloc (q : ℕ) : ℕ := 8 + 4 * (q - 1) + 3

private theorem wordWidth_add_one_lt_two_pow {r : ℕ} (hr : 4 ≤ r) : wordWidth r + 1 < 2 ^ r := by
  unfold wordWidth
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

private theorem totalGates_eq (mode : ExtGateMode) (r : ℕ) :
    totalGates mode r = 2 ^ r * blockStride mode r := by
  rw [totalGates, blockStride, Nat.pow_add]

private theorem stage1_sub_lt (mode : ExtGateMode) (r : ℕ) {k side bit gate : ℕ}
    (hk : k < 2 ^ (2 * r)) (hside : side < 2) (hbit : bit < 2 ^ r) (hgate : gate < 32) :
    ((k * 2 + side) * 2 ^ r + bit) * 32 + gate < 2 ^ stageShift mode r := by
  have hks : k * 2 + side < 2 ^ (2 * r + 1) := by rw [pow_succ]; omega
  have hksb : (k * 2 + side) * 2 ^ r + bit < 2 ^ (3 * r + 1) := by
    have h1 := Nat.mul_le_mul_right (2 ^ r) hks
    rw [Nat.succ_mul, ← Nat.pow_add, show 2 * r + 1 + r = 3 * r + 1 by omega] at h1
    omega
  have h32 : ((k * 2 + side) * 2 ^ r + bit) * 32 + gate < 2 ^ (3 * r + 6) := by
    have h1 := Nat.mul_le_mul_right 32 hksb
    rw [Nat.succ_mul, show (32 : ℕ) = 2 ^ 5 by decide, ← Nat.pow_add,
      show 3 * r + 1 + 5 = 3 * r + 6 by omega] at h1
    omega
  have hle : 2 ^ (3 * r + 6) ≤ 2 ^ stageShift mode r :=
    Nat.pow_le_pow_right two_pos (by unfold stageShift; omega)
  omega

private theorem stage2_sub_lt (mode : ExtGateMode) (r : ℕ) {bit side gate : ℕ}
    (hbit : bit < 2 ^ r) (hside : side < 2) (hgate : gate < 16) :
    (bit * 2 + side) * 16 + gate < 2 ^ stageShift mode r := by
  have hbs : bit * 2 + side < 2 ^ (r + 1) := by rw [pow_succ]; omega
  have h16 : (bit * 2 + side) * 16 + gate < 2 ^ (r + 5) := by
    have h1 := Nat.mul_le_mul_right 16 hbs
    rw [Nat.succ_mul, show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add,
      show r + 1 + 4 = r + 5 by omega] at h1
    omega
  have hle : 2 ^ (r + 5) ≤ 2 ^ stageShift mode r :=
    Nat.pow_le_pow_right two_pos (by unfold stageShift; omega)
  omega

private theorem stage3_sub_lt (mode : ExtGateMode) (r : ℕ) {step gloc : ℕ}
    (hstep : step < 2 ^ r) (hgloc : gloc < 2 ^ mode.qPad) :
    step * 2 ^ mode.qPad + gloc < 2 ^ stageShift mode r := by
  have h1 := Nat.mul_le_mul_right (2 ^ mode.qPad) hstep
  rw [Nat.succ_mul, ← Nat.pow_add] at h1
  have hle : 2 ^ (r + mode.qPad) ≤ 2 ^ stageShift mode r :=
    Nat.pow_le_pow_right two_pos (by unfold stageShift; omega)
  omega

private theorem stage0_true_lt (mode : ExtGateMode) (r : ℕ) :
    2 ^ (2 * r + 1) + 1 < 2 ^ stageShift mode r := by
  have hle : 2 ^ (2 * r + 2) ≤ 2 ^ stageShift mode r :=
    Nat.pow_le_pow_right two_pos (by unfold stageShift; omega)
  have h2 : 2 ^ (2 * r + 2) = 2 * 2 ^ (2 * r + 1) := by rw [pow_succ']
  have hpos : 1 ≤ 2 ^ (2 * r + 1) := Nat.one_le_two_pow
  omega

private theorem stageOffset_add_lt_blockStride (mode : ExtGateMode) {r st sub : ℕ}
    (hst : st < 8) (hsub : sub < 2 ^ stageShift mode r) :
    stageOffset mode r st + sub < blockStride mode r := by
  unfold stageOffset blockStride blockBits
  have h1 := Nat.mul_le_mul_right (2 ^ stageShift mode r) hst
  rw [Nat.succ_mul] at h1
  rw [Nat.pow_add, Nat.mul_comm _ (2 ^ 3)]
  omega

private theorem outOff_lt_blockStride (mode : ExtGateMode) {r H : ℕ}
    (hH : H < 2 ^ stageShift mode r) : outOff mode r H < blockStride mode r :=
  stageOffset_add_lt_blockStride mode (by decide) hH

private theorem mapWire_lt_block_base (mode : ExtGateMode) {n r H g v : ℕ}
    (hH : H < 2 ^ stageShift mode r) (hv : v < n + g) :
    mapWire mode n r H v < n + g * blockStride mode r := by
  unfold mapWire
  split_ifs with hlt
  · omega
  · have hle : v - n + 1 ≤ g := by omega
    have hmul : (v - n + 1) * blockStride mode r ≤ g * blockStride mode r :=
      Nat.mul_le_mul_right _ hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hout := outOff_lt_blockStride mode hH
    omega

private theorem mapWire_lt_total (mode : ExtGateMode) {n r H v : ℕ}
    (hH : H < 2 ^ stageShift mode r) (hv : v < n + 2 ^ r) :
    mapWire mode n r H v < n + totalGates mode r := by
  rw [totalGates_eq]
  exact mapWire_lt_block_base mode hH hv

/-! ### Part 2: 5-stage block gate specification and compiled circuit -/

/-- Output wire of CSA tree node `nodeIdx < 2 * 2 ^ (2 * r) - 1` (`word = 0` sum, `word = 1`
carry, `side ∈ {0, 1}` selects trueCount vs falseCount, `bit < wordWidth r`). -/
@[expose] def csaNodeWire (mode : ExtGateMode) (base r side nodeIdx word bit : ℕ) : ℕ :=
  let P := 2 ^ (2 * r)
  if nodeIdx < P then
    if word = 0 ∧ bit = 0 then leafWire base r side nodeIdx else falseWire base r
  else
    let k := nodeIdx - P
    if word = 0 then stage1Wire mode base r k side bit 24
    else if bit = 0 then falseWire base r
    else stage1Wire mode base r k side (bit - 1) 29

/-- Previous-step residue wire `(step, u)` for the `MOD_q` automaton (`q ≥ 2`). -/
@[expose] def modPrevWire (mode : ExtGateMode) (base r q step u : ℕ) : ℕ :=
  if step = 0 then
    if u = 0 then trueWire base r else falseWire base r
  else
    stage3Wire mode base r (step - 1) (8 + 4 * (u * q + (q - 1)) + 3)

/-- Stage-3 body gate (`step < wordWidth r`) at local offset `gloc`. -/
@[expose] def stage3BodyGate (mode : ExtGateMode) (base r step : ℕ) : ℕ → Op × List ℕ
  | 0 => (.or, [stage2Wire mode base r step 0 9,
      if step = 0 then falseWire base r else stage3Wire mode base r (step - 1) 0])
  | 1 => (.or, [stage2Wire mode base r step 1 9,
      if step = 0 then falseWire base r else stage3Wire mode base r (step - 1) 1])
  | 2 => (.not, [stage2Wire mode base r step 1 9])
  | 3 => (.and, [stage2Wire mode base r step 0 9, stage3Wire mode base r step 2])
  | 4 => (.or, [stage2Wire mode base r step 0 9, stage3Wire mode base r step 2])
  | 5 => (.and, [stage3Wire mode base r step 4,
      if step = 0 then trueWire base r else stage3Wire mode base r (step - 1) 6])
  | 6 => (.or, [stage3Wire mode base r step 3, stage3Wire mode base r step 5])
  | gloc' + 7 =>
    match mode with
    | .mod (q' + 2) =>
      let q := q' + 2
      let gloc := gloc' + 7
      let bitW := stage2Wire (.mod q) base r (wordWidth r - 1 - step) 0 9
      if gloc = 7 then (.not, [bitW])
      else if gloc < 8 + 4 * q * q then
        let rem := gloc - 8
        let su := rem / 4
        let c := rem % 4
        let s := su / q
        let u := su % q
        let gBase := stage3Wire (.mod q) base r step (8 + 4 * su)
        let pW := modPrevWire (.mod q) base r q step u
        match c with
        | 0 => if (2 * u) % q = s then (.and, [pW, stage3Wire (.mod q) base r step 7])
               else (.const false, [])
        | 1 => if (2 * u + 1) % q = s then (.and, [pW, bitW])
               else (.const false, [])
        | 2 => (.or, [gBase, gBase + 1])
        | _ =>
          let prevAcc := if u = 0 then falseWire base r
            else stage3Wire (.mod q) base r step (8 + 4 * (s * q + (u - 1)) + 3)
          (.or, [prevAcc, gBase + 2])
      else (.const false, [])
    | _ => (.const false, [])

/-- Stage-3 selector-row gate (`step = wordWidth r`) at local offset `gloc`. -/
@[expose] def stage3RowWGate (mode : ExtGateMode) (base r kind : ℕ) : ℕ → Op × List ℕ
  | 0 => (.not, [stage3Wire mode base r (wordWidth r - 1) 0])
  | 1 => (.not, [stage3Wire mode base r (wordWidth r - 1) 1])
  | 2 =>
    match mode with
    | .maj => (.or, [stage3Wire .maj base r (wordWidth r - 1) 6,
        stage3Wire .maj base r (wordWidth r - 1) 6])
    | .mod 0 => (.or, [stage3Wire (.mod 0) base r (wordWidth r - 1) 0,
        stage3Wire (.mod 0) base r (wordWidth r - 1) 0])
    | .mod 1 => (.const false, [])
    | .mod (q' + 2) => (.not, [stage3Wire (.mod (q' + 2)) base r (wordWidth r - 1)
        (modOutGloc (q' + 2))])
  | 3 =>
    let selW := match kind with
      | 0 => stage3Wire mode base r (wordWidth r) 0
      | 1 => stage3Wire mode base r (wordWidth r) 1
      | 2 => stage3Wire mode base r (wordWidth r - 1) 0
      | _ => stage3Wire mode base r (wordWidth r) 2
    (.and, [selW, selW])
  | _ + 4 => (.const false, [])

/-- Stage-3 gate at `(step, gloc)` (`step < 2 ^ r`, `gloc < 2 ^ mode.qPad`). -/
@[expose] def stage3Gate (mode : ExtGateMode) (base r kind step gloc : ℕ) : Op × List ℕ :=
  if step < wordWidth r then stage3BodyGate mode base r step gloc
  else if step = wordWidth r then stage3RowWGate mode base r kind gloc
  else (.const false, [])

/-- Closed-form De Morgan gate at stage `stage` and sub-offset `sub` inside block `g`. -/
@[expose] def blockGateAt (mode : ExtGateMode) (n r H g : ℕ)
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ) : ℕ → ℕ → Op × List ℕ
  | 0, sub =>
    if sub < 2 ^ (2 * r + 1) then
      let side := sub / 2 ^ (2 * r)
      let idx := sub % 2 ^ (2 * r)
      let j := idx / 2 ^ r
      let v := idx % 2 ^ r
      if hasEdge j v then
        if side = 0 then (.and, [mapWire mode n r H v, mapWire mode n r H v])
        else (.not, [mapWire mode n r H v])
      else (.const false, [])
    else if sub = 2 ^ (2 * r + 1) + 1 then (.const true, [])
    else (.const false, [])
  | 1, sub =>
    let base := n + g * blockStride mode r
    let gate := sub % 32
    let q0 := sub / 32
    let bit := q0 % 2 ^ r
    let q1 := q0 / 2 ^ r
    let side := q1 % 2
    let k := q1 / 2
    if k < 2 ^ (2 * r) - 1 ∧ bit < wordWidth r ∧ gate < 30 then
      if gate < 15 then
        fullAdderGate (stage1Wire mode base r k side bit 0)
          (csaNodeWire mode base r side (2 * k) 0 bit)
          (csaNodeWire mode base r side (2 * k) 1 bit)
          (csaNodeWire mode base r side (2 * k + 1) 0 bit) gate
      else
        fullAdderGate (stage1Wire mode base r k side bit 15)
          (stage1Wire mode base r k side bit 9)
          (if bit = 0 then falseWire base r else stage1Wire mode base r k side (bit - 1) 14)
          (csaNodeWire mode base r side (2 * k + 1) 1 bit) (gate - 15)
    else (.const false, [])
  | 2, sub =>
    let base := n + g * blockStride mode r
    let gate := sub % 16
    let q0 := sub / 16
    let side := q0 % 2
    let bit := q0 / 2
    if bit < wordWidth r ∧ gate < 15 then
      let rootK := 2 ^ (2 * r) - 2
      fullAdderGate (stage2Wire mode base r bit side 0)
        (stage1Wire mode base r rootK side bit 24)
        (if bit = 0 then falseWire base r else stage1Wire mode base r rootK side (bit - 1) 29)
        (if bit = 0 then falseWire base r else stage2Wire mode base r (bit - 1) side 14) gate
    else (.const false, [])
  | 3, sub =>
    stage3Gate mode (n + g * blockStride mode r) r kind
      (sub / 2 ^ mode.qPad) (sub % 2 ^ mode.qPad)
  | 4, sub =>
    let base := n + g * blockStride mode r
    if sub = 0 then
      (.and, [stage3Wire mode base r (wordWidth r) 3, stage3Wire mode base r (wordWidth r) 3])
    else if sub ≤ H then
      (.and, [stage4Wire mode base r (sub - 1), stage4Wire mode base r (sub - 1)])
    else (.const false, [])
  | _ + 5, _ => (.const false, [])

/-- Closed-form De Morgan gate at local offset `loc < blockStride mode r` inside block `g`. -/
@[expose] def blockGate (mode : ExtGateMode) (n r H g : ℕ)
    (hasEdge : ℕ → ℕ → Bool) (kind loc : ℕ) : Op × List ℕ :=
  blockGateAt mode n r H g hasEdge kind
    (loc / 2 ^ stageShift mode r) (loc % 2 ^ stageShift mode r)

private theorem blockGate_stageOffset (mode : ExtGateMode) (n r H g st sub : ℕ)
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ) (hsub : sub < 2 ^ stageShift mode r) :
    blockGate mode n r H g hasEdge kind (stageOffset mode r st + sub) =
      blockGateAt mode n r H g hasEdge kind st sub := by
  unfold blockGate stageOffset
  rw [mul_add_div_right_eq hsub, Nat.mul_add_mod_of_lt hsub]

/-- Edge predicate of a source circuit `C`: `true` iff gate `g < C.size` reads wire `v` at slot `j`.
-/
@[expose] def sourceHasEdge {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g j v : ℕ) : Bool :=
  if hg : g < C.size then
    let line := C.program.lines ⟨g, hg⟩
    if hj : j < line.op.arity then
      decide ((line.wires ⟨j, hj⟩).toNat = v)
    else false
  else false

/-- Gate-kind code of a source circuit `C` (`0..3` for `g < C.size`, `0` for padded blocks). -/
@[expose] def sourceKind {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g : ℕ) : ℕ :=
  if hg : g < C.size then
    (TC0GateKind.ofExtOp (C.program.lines ⟨g, hg⟩).op).toNat
  else 0

/-- Complete compiled gate list of length `totalGates mode r`. -/
@[expose] def compileGates (mode : ExtGateMode) (n r H : ℕ)
    (C : Circuit Unbounded.extSignature n 1) : List (Op × List ℕ) :=
  (List.range (totalGates mode r)).map fun idx =>
    let S := blockStride mode r
    let g := idx / S
    let loc := idx % S
    blockGate mode n r H g (sourceHasEdge C g) (sourceKind C g) loc

private theorem length_compileGates (mode : ExtGateMode) (n r H : ℕ)
    (C : Circuit Unbounded.extSignature n 1) :
    (compileGates mode n r H C).length = totalGates mode r := by
  simp [compileGates]

private theorem getElem?_compileGates (mode : ExtGateMode) (H : ℕ) {n r g loc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r) (hloc : loc < blockStride mode r) :
    (compileGates mode n r H C)[g * blockStride mode r + loc]? =
      some (blockGate mode n r H g (sourceHasEdge C g) (sourceKind C g) loc) := by
  have hlt : g * blockStride mode r + loc < totalGates mode r := by
    rw [totalGates_eq]
    have h1 := Nat.mul_le_mul_right (blockStride mode r) hg
    rw [Nat.succ_mul] at h1
    omega
  simp only [compileGates, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
    mul_add_div_right_eq hloc, Nat.mul_add_mod_of_lt hloc]

private theorem csaNodeWire_lt (mode : ExtGateMode) {base r side nodeIdx word bit k : ℕ}
    (hr : 4 ≤ r) (hside : side < 2) (hbit : bit < wordWidth r)
    (hnode : nodeIdx < 2 ^ (2 * r) + k) :
    csaNodeWire mode base r side nodeIdx word bit < stage1Wire mode base r k side bit 0 := by
  have hW : wordWidth r < 2 ^ r := by have := wordWidth_add_one_lt_two_pow hr; omega
  have hbit_r : bit < 2 ^ r := lt_trans hbit hW
  have hfW : falseWire base r < base + stageOffset mode r 1 := by
    unfold falseWire stageOffset; rw [Nat.one_mul]
    have := stage0_true_lt mode r; omega
  unfold csaNodeWire
  by_cases hlt : nodeIdx < 2 ^ (2 * r)
  · rw [ite_eq_left hlt]
    by_cases hwb : word = 0 ∧ bit = 0
    · rw [ite_eq_left hwb]
      unfold leafWire stage1Wire stageOffset; rw [Nat.one_mul]
      have h1 : side * 2 ^ (2 * r) + nodeIdx < 2 ^ (2 * r + 1) := by
        rw [pow_succ']
        rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl
        · simp only [Nat.zero_mul, Nat.zero_add]; omega
        · simp only [Nat.one_mul]; omega
      have h2 := stage0_true_lt mode r
      omega
    · rw [ite_eq_right hwb]; unfold stage1Wire; omega
  · rw [ite_eq_right hlt]
    dsimp only
    have hk' : nodeIdx - 2 ^ (2 * r) < k := by omega
    have h1 : (nodeIdx - 2 ^ (2 * r)) * 2 + side + 1 ≤ k * 2 + side := by omega
    have hm := Nat.mul_le_mul_right (2 ^ r) h1
    rw [Nat.add_mul, Nat.one_mul] at hm
    by_cases hw : word = 0
    · rw [ite_eq_left hw]; unfold stage1Wire
      have hlt_mul : ((nodeIdx - 2 ^ (2 * r)) * 2 + side) * 2 ^ r + bit <
          (k * 2 + side) * 2 ^ r + bit := by omega
      omega
    · rw [ite_eq_right hw]
      by_cases hb : bit = 0
      · rw [ite_eq_left hb]; unfold stage1Wire; omega
      · rw [ite_eq_right hb]; unfold stage1Wire
        have hlt_mul : ((nodeIdx - 2 ^ (2 * r)) * 2 + side) * 2 ^ r + (bit - 1) <
            (k * 2 + side) * 2 ^ r + bit := by omega
        omega

private theorem stageOffset_le (mode : ExtGateMode) (r : ℕ) {s1 s2 : ℕ} (h12 : s1 ≤ s2) :
    stageOffset mode r s1 ≤ stageOffset mode r s2 :=
  Nat.mul_le_mul_right _ h12

private theorem stageOffset_mono (mode : ExtGateMode) (r : ℕ) {s1 s2 : ℕ} (h12 : s1 < s2) :
    stageOffset mode r s1 + 2 ^ stageShift mode r ≤ stageOffset mode r s2 := by
  unfold stageOffset
  have := Nat.mul_le_mul_right (2 ^ stageShift mode r) h12
  rw [Nat.succ_mul] at this
  exact this

private theorem blockGateAt_wf_0 (mode : ExtGateMode) {n r H g sub : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ)
    (hH : H < 2 ^ stageShift mode r) (hEdge : ∀ j v, hasEdge j v = true → v < n + g) :
    let gate := blockGateAt mode n r H g hasEdge kind 0 sub
    gate.2.length = signature.Arity gate.1 ∧
      ∀ w ∈ gate.2, w < n + g * blockStride mode r + (stageOffset mode r 0 + sub) := by
  dsimp only [blockGateAt]
  by_cases hsub0 : sub < 2 ^ (2 * r + 1)
  · rw [ite_eq_left hsub0]
    by_cases hedge : hasEdge (sub % 2 ^ (2 * r) / 2 ^ r) (sub % 2 ^ (2 * r) % 2 ^ r) = true
    · rw [ite_eq_left hedge]
      have hmw := (mapWire_lt_block_base mode hH (hEdge _ _ hedge)).trans_le
        (Nat.le_add_right _ (stageOffset mode r 0 + sub))
      by_cases hside : sub / 2 ^ (2 * r) = 0
      · rw [ite_eq_left hside]
        refine ⟨rfl, fun w hw => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact hmw
      · rw [ite_eq_right hside]
        refine ⟨rfl, fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hmw⟩
    · rw [ite_eq_right hedge]; exact ⟨rfl, fun _ h => by cases h⟩
  · rw [ite_eq_right hsub0]
    by_cases ht1 : sub = 2 ^ (2 * r + 1) + 1 <;>
      (simp only [ht1, ↓reduceIte]; exact ⟨rfl, fun _ h => by cases h⟩)

private theorem blockGateAt_wf_1 (mode : ExtGateMode) {n r H g sub : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ) (hr : 4 ≤ r) :
    let gate := blockGateAt mode n r H g hasEdge kind 1 sub
    gate.2.length = signature.Arity gate.1 ∧
      ∀ w ∈ gate.2, w < n + g * blockStride mode r + (stageOffset mode r 1 + sub) := by
  dsimp only [blockGateAt]
  set base := n + g * blockStride mode r
  have hfW_lt : falseWire base r < base + stageOffset mode r 1 := by
    unfold falseWire stageOffset; rw [Nat.one_mul]; have := stage0_true_lt mode r; omega
  set gate := sub % 32; set q0 := sub / 32; set bit := q0 % 2 ^ r
  set q1 := q0 / 2 ^ r; set side := q1 % 2; set k := q1 / 2
  have hsub_eq : sub = ((k * 2 + side) * 2 ^ r + bit) * 32 + gate := by
    have h1 := (Nat.div_add_mod' sub 32).symm; have h2 := (Nat.div_add_mod' q0 (2 ^ r)).symm
    have h3 := (Nat.div_add_mod' q1 2).symm
    dsimp only [gate, q0, bit, q1, side, k] at h1 h2 h3 ⊢; rw [h3] at h2; rw [h2] at h1; exact h1
  by_cases hcond : k < 2 ^ (2 * r) - 1 ∧ bit < wordWidth r ∧ gate < 30
  · rw [ite_eq_left hcond]; rcases hcond with ⟨hk, hbit, hgate⟩
    by_cases hfa : gate < 15
    · rw [ite_eq_left hfa, show base + (stageOffset mode r 1 + sub) =
          stage1Wire mode base r k side bit 0 + gate by unfold stage1Wire; rw [hsub_eq]; omega]
      exact fullAdderGate_wf
        (csaNodeWire_lt mode hr (Nat.mod_lt _ (by decide)) hbit (by omega))
        (csaNodeWire_lt mode hr (Nat.mod_lt _ (by decide)) hbit (by omega))
        (csaNodeWire_lt mode hr (Nat.mod_lt _ (by decide)) hbit (by omega)) hfa
    · rw [ite_eq_right hfa, show base + (stageOffset mode r 1 + sub) =
          stage1Wire mode base r k side bit 15 + (gate - 15) by
        unfold stage1Wire; rw [hsub_eq]; omega]
      refine fullAdderGate_wf (by unfold stage1Wire; omega)
        (by split_ifs <;> (unfold stage1Wire; omega))
        ((csaNodeWire_lt mode hr (k := k) (Nat.mod_lt _ (by decide)) hbit (by omega)).trans
          (by unfold stage1Wire; dsimp only [side]; omega)) (by omega)
  · rw [ite_eq_right hcond]; exact ⟨rfl, fun _ h => by cases h⟩

private theorem blockGateAt_wf_2 (mode : ExtGateMode) {n r H g sub : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ) (hr : 4 ≤ r) :
    let gate := blockGateAt mode n r H g hasEdge kind 2 sub
    gate.2.length = signature.Arity gate.1 ∧
      ∀ w ∈ gate.2, w < n + g * blockStride mode r + (stageOffset mode r 2 + sub) := by
  dsimp only [blockGateAt]
  set base := n + g * blockStride mode r
  have hW_lt : wordWidth r + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hfW_lt : falseWire base r < base + stageOffset mode r 1 := by
    unfold falseWire stageOffset; rw [Nat.one_mul]; have := stage0_true_lt mode r; omega
  set gate := sub % 16; set q0 := sub / 16; set side := q0 % 2; set bit := q0 / 2
  have hsub_eq : sub = (bit * 2 + side) * 16 + gate := by
    have h1 := (Nat.div_add_mod' sub 16).symm; have h2 := (Nat.div_add_mod' q0 2).symm
    dsimp only [gate, q0, side, bit] at h1 h2 ⊢; rw [h2] at h1; exact h1
  by_cases hcond : bit < wordWidth r ∧ gate < 15
  · rw [ite_eq_left hcond]; rcases hcond with ⟨hbit, hgate⟩
    rw [show base + (stageOffset mode r 2 + sub) = stage2Wire mode base r bit side 0 + gate by
      unfold stage2Wire; rw [hsub_eq]; omega]
    have h1_lt : ∀ {k' side' bit' g' : ℕ}, k' < 2 ^ (2 * r) → side' < 2 → bit' < 2 ^ r →
        g' < 32 → stage1Wire mode base r k' side' bit' g' < stage2Wire mode base r bit side 0 := by
      intro k' side' bit' g' hk' hs' hb' hg'; unfold stage1Wire stage2Wire
      have := stage1_sub_lt mode r hk' hs' hb' hg'
      have := stageOffset_mono mode r (s1 := 1) (s2 := 2) (by decide); omega
    have hP2 : 2 ≤ 2 ^ (2 * r) := by
      simpa only [pow_one] using Nat.pow_le_pow_right two_pos (show 1 ≤ 2 * r by omega)
    have hst12 := stageOffset_le mode r (s1 := 1) (s2 := 2) (by decide)
    refine fullAdderGate_wf (h1_lt (by omega) (Nat.mod_lt _ (by decide)) (by omega) (by decide))
      ?_ ?_ hgate
    · split_ifs
      · unfold stage2Wire; omega
      · exact h1_lt (by omega) (Nat.mod_lt _ (by decide)) (by omega) (by decide)
    · split_ifs <;> (unfold stage2Wire; omega)
  · rw [ite_eq_right hcond]; exact ⟨rfl, fun _ h => by cases h⟩

private theorem stage3BodyGate_wf_mod (q' base r step gloc' : ℕ)
    (hr : 4 ≤ r) (hstep : step < wordWidth r) :
    let gate := stage3BodyGate (.mod (q' + 2)) base r step (gloc' + 7)
    gate.2.length = signature.Arity gate.1 ∧
      ∀ w ∈ gate.2, w < stage3Wire (.mod (q' + 2)) base r step (gloc' + 7) := by
  dsimp only [stage3BodyGate]
  set q := q' + 2
  have hW_lt : wordWidth r + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hfW : falseWire base r < base + stageOffset (.mod q) r 1 := by
    unfold falseWire stageOffset; rw [Nat.one_mul]; have := stage0_true_lt (.mod q) r; omega
  have htW : trueWire base r < base + stageOffset (.mod q) r 1 := by
    unfold trueWire stageOffset; rw [Nat.one_mul]; have := stage0_true_lt (.mod q) r; omega
  have hf3 : falseWire base r < stage3Wire (.mod q) base r step (gloc' + 7) := by
    unfold stage3Wire
    have := stageOffset_le (.mod q) r (s1 := 1) (s2 := 3) (by decide); omega
  have ht3 : trueWire base r < stage3Wire (.mod q) base r step (gloc' + 7) := by
    unfold stage3Wire
    have := stageOffset_le (.mod q) r (s1 := 1) (s2 := 3) (by decide); omega
  have h2_lt : stage2Wire (.mod q) base r (wordWidth r - 1 - step) 0 9 <
      stage3Wire (.mod q) base r step (gloc' + 7) := by
    unfold stage2Wire stage3Wire
    have := stage2_sub_lt (.mod q) r (bit := wordWidth r - 1 - step) (side := 0) (gate := 9)
      (by omega) (by decide) (by decide)
    have := stageOffset_mono (.mod q) r (s1 := 2) (s2 := 3) (by decide)
    omega
  have hst3_lt : ∀ {s1 g1 : ℕ}, s1 < step → g1 < 2 ^ (ExtGateMode.mod q).qPad →
      stage3Wire (.mod q) base r s1 g1 < stage3Wire (.mod q) base r step (gloc' + 7) := by
    intro s1 g1 hs1 hg1
    unfold stage3Wire
    have hmul := Nat.mul_le_mul_right (2 ^ (ExtGateMode.mod q).qPad) hs1
    rw [Nat.succ_mul] at hmul; omega
  by_cases h7 : gloc' + 7 = 7
  · rw [ite_eq_left h7]
    exact ⟨rfl, fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact h2_lt⟩
  · rw [ite_eq_right h7]
    by_cases hqlt : gloc' + 7 < 8 + 4 * q * q
    · rw [ite_eq_left hqlt]
      set rem := gloc' + 7 - 8; set su := rem / 4; set c := rem % 4
      set s := su / q; set u := su % q
      have hrem_eq : gloc' + 7 = 8 + 4 * su + c := by
        have := (Nat.div_add_mod rem 4).symm; dsimp only [rem, su, c] at this ⊢; omega
      have h4q : 4 * (q * q) = 4 * q * q := by ring
      have hsu_lt : su < q * q := by dsimp only [su, rem]; omega
      have hs_lt : s < q := (Nat.div_lt_iff_lt_mul (by omega)).mpr hsu_lt
      have hu_lt : u < q := Nat.mod_lt _ (by omega)
      have hprev_lt : modPrevWire (.mod q) base r q step u <
          stage3Wire (.mod q) base r step (gloc' + 7) := by
        unfold modPrevWire; split_ifs
        · exact ht3
        · exact hf3
        · have hmul := Nat.mul_le_mul_right q hu_lt; rw [Nat.succ_mul] at hmul
          have hb := ExtGateMode.mod_gloc_bound q
          exact hst3_lt (by omega) (by omega)
      match hc : c with
      | 0 =>
        by_cases hm : 2 * u % q = s
        · rw [ite_eq_left hm]; refine ⟨rfl, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hprev_lt
          · unfold stage3Wire; omega
        · rw [ite_eq_right hm]; exact ⟨rfl, fun _ h => by cases h⟩
      | 1 =>
        by_cases hm : (2 * u + 1) % q = s
        · rw [ite_eq_left hm]; refine ⟨rfl, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hprev_lt
          · exact h2_lt
        · rw [ite_eq_right hm]; exact ⟨rfl, fun _ h => by cases h⟩
      | 2 =>
        refine ⟨rfl, fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> (unfold stage3Wire; omega)⟩
      | _ + 3 =>
        have hc3 : c = 3 := by have : c < 4 := Nat.mod_lt _ (by decide); omega
        refine ⟨rfl, fun w hw => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · split_ifs
          · exact hf3
          · unfold stage3Wire; have : s * q + u = su := Nat.div_add_mod' su q; omega
        · unfold stage3Wire; omega
    · rw [ite_eq_right hqlt]; exact ⟨rfl, fun _ h => by cases h⟩

private theorem blockGateAt_wf_3 (mode : ExtGateMode) {n r H g sub : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ) (hr : 4 ≤ r) :
    let gate := blockGateAt mode n r H g hasEdge kind 3 sub
    gate.2.length = signature.Arity gate.1 ∧
      ∀ w ∈ gate.2, w < n + g * blockStride mode r + (stageOffset mode r 3 + sub) := by
  dsimp only [blockGateAt]
  set base := n + g * blockStride mode r
  have hW_lt : wordWidth r + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hfW : falseWire base r < base + stageOffset mode r 1 := by
    unfold falseWire stageOffset; rw [Nat.one_mul]; have := stage0_true_lt mode r; omega
  have htW : trueWire base r < base + stageOffset mode r 1 := by
    unfold trueWire stageOffset; rw [Nat.one_mul]; have := stage0_true_lt mode r; omega
  set gloc := sub % 2 ^ mode.qPad
  set step := sub / 2 ^ mode.qPad
  have hsub_eq : sub = step * 2 ^ mode.qPad + gloc :=
    (Nat.div_add_mod' sub (2 ^ mode.qPad)).symm
  have hbase_eq : base + (stageOffset mode r 3 + sub) = stage3Wire mode base r step gloc := by
    unfold stage3Wire; rw [hsub_eq]; omega
  rw [hbase_eq]
  have h2_lt : ∀ {b s g' : ℕ}, b < 2 ^ r → s < 2 → g' < 16 →
      stage2Wire mode base r b s g' < stage3Wire mode base r step gloc := by
    intro b s g' hb hs hg'
    unfold stage2Wire stage3Wire
    have := stage2_sub_lt mode r hb hs hg'
    have := stageOffset_mono mode r (s1 := 2) (s2 := 3) (by decide)
    omega
  have hf3 : falseWire base r < stage3Wire mode base r step gloc := by
    unfold stage3Wire
    have := stageOffset_le mode r (s1 := 1) (s2 := 3) (by decide); omega
  have ht3 : trueWire base r < stage3Wire mode base r step gloc := by
    unfold stage3Wire
    have := stageOffset_le mode r (s1 := 1) (s2 := 3) (by decide); omega
  have hst3_lt : ∀ {s1 g1 : ℕ}, s1 < step → g1 < 2 ^ mode.qPad →
      stage3Wire mode base r s1 g1 < stage3Wire mode base r step gloc := by
    intro s1 g1 hs1 hg1
    unfold stage3Wire
    have hmul := Nat.mul_le_mul_right (2 ^ mode.qPad) hs1
    rw [Nat.succ_mul] at hmul; omega
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  unfold stage3Gate
  by_cases hstep : step < wordWidth r
  · rw [ite_eq_left hstep]
    match gloc with
    | 0 | 1 =>
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [stage3BodyGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact h2_lt (by omega) (by decide) (by decide)
      · split_ifs with h0
        · exact hf3
        · exact hst3_lt (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos) (by omega)
    | 2 =>
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [stage3BodyGate, List.mem_singleton] at hw; subst hw
      exact h2_lt (by omega) (by decide) (by decide)
    | 3 | 4 =>
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [stage3BodyGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact h2_lt (by omega) (by decide) (by decide)
      · unfold stage3Wire; omega
    | 5 =>
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [stage3BodyGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · unfold stage3Wire; omega
      · split_ifs with h0
        · exact ht3
        · exact hst3_lt (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos) (by omega)
    | 6 =>
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [stage3BodyGate, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> (unfold stage3Wire; omega)
    | gloc' + 7 =>
      match mode with
      | .maj | .mod 0 | .mod 1 => exact ⟨rfl, fun _ h => by cases h⟩
      | .mod (q' + 2) => exact stage3BodyGate_wf_mod q' base r step gloc' hr hstep
  · rw [ite_eq_right hstep]
    by_cases hstepW : step = wordWidth r
    · rw [ite_eq_left hstepW]
      have hWpos : 1 ≤ wordWidth r := by unfold wordWidth; omega
      match gloc with
      | 0 | 1 =>
        refine ⟨rfl, fun w hw => ?_⟩
        simp only [stage3RowWGate, List.mem_singleton] at hw; subst hw
        exact hst3_lt (by omega) (by omega)
      | 2 =>
        match mode with
        | .maj | .mod 0 =>
          refine ⟨rfl, fun w hw => ?_⟩
          simp only [stage3RowWGate, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> exact hst3_lt (by omega) (by omega)
        | .mod 1 => exact ⟨rfl, fun _ h => by cases h⟩
        | .mod (q' + 2) =>
          refine ⟨rfl, fun w hw => ?_⟩
          simp only [stage3RowWGate, List.mem_singleton] at hw; subst hw
          have hb := ExtGateMode.mod_gloc_bound (q' + 2)
          have h4q : 4 * (q' + 2) ≤ 4 * (q' + 2) * (q' + 2) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.le_mul_self _)
          exact hst3_lt (by omega) (by unfold modOutGloc; omega)
      | 3 =>
        refine ⟨rfl, fun w hw => ?_⟩
        simp only [stage3RowWGate, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> (
          match kind with
          | 0 => change stage3Wire mode base r (wordWidth r) 0 < _
                 rw [hstepW]; unfold stage3Wire; omega
          | 1 => change stage3Wire mode base r (wordWidth r) 1 < _
                 rw [hstepW]; unfold stage3Wire; omega
          | 2 => exact hst3_lt (by omega) (by omega)
          | _ + 3 => change stage3Wire mode base r (wordWidth r) 2 < _
                     rw [hstepW]; unfold stage3Wire; omega)
      | _ + 4 => exact ⟨rfl, fun _ h => by cases h⟩
    · rw [ite_eq_right hstepW]; exact ⟨rfl, fun _ h => by cases h⟩

private theorem blockGateAt_wf_4 (mode : ExtGateMode) {n r H g sub : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ) (hr : 4 ≤ r) :
    let gate := blockGateAt mode n r H g hasEdge kind 4 sub
    gate.2.length = signature.Arity gate.1 ∧
      ∀ w ∈ gate.2, w < n + g * blockStride mode r + (stageOffset mode r 4 + sub) := by
  dsimp only [blockGateAt]
  set base := n + g * blockStride mode r
  have hW_lt : wordWidth r + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hbase_eq : base + (stageOffset mode r 4 + sub) = stage4Wire mode base r sub := by
    unfold stage4Wire; omega
  rw [hbase_eq]
  by_cases h0 : sub = 0
  · rw [ite_eq_left h0]
    refine ⟨rfl, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have h3_lt : stage3Wire mode base r (wordWidth r) 3 < stage4Wire mode base r sub := by
      unfold stage3Wire stage4Wire
      have h16 : 3 < 2 ^ mode.qPad := by
        have := Nat.pow_le_pow_right two_pos mode.qPad_ge_four; omega
      have := stage3_sub_lt mode r (step := wordWidth r) (gloc := 3) (by omega) h16
      have := stageOffset_mono mode r (s1 := 3) (s2 := 4) (by decide)
      omega
    rcases hw with rfl | rfl <;> exact h3_lt
  · rw [ite_eq_right h0]
    by_cases hle : sub ≤ H
    · rw [ite_eq_left hle]
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> (unfold stage4Wire; omega)
    · rw [ite_eq_right hle]; exact ⟨rfl, fun _ h => by cases h⟩

private theorem blockGate_wf (mode : ExtGateMode) {n r H g loc : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ)
    (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hEdge : ∀ j v, hasEdge j v = true → v < n + g) :
    let gate := blockGate mode n r H g hasEdge kind loc
    gate.2.length = signature.Arity gate.1 ∧
      ∀ w ∈ gate.2, w < n + g * blockStride mode r + loc := by
  set stage := loc / 2 ^ stageShift mode r
  set sub := loc % 2 ^ stageShift mode r
  have hloc_eq : loc = stageOffset mode r stage + sub := by
    unfold stageOffset
    exact (Nat.div_add_mod' loc (2 ^ stageShift mode r)).symm
  have hbg : blockGate mode n r H g hasEdge kind loc =
      blockGateAt mode n r H g hasEdge kind stage sub := rfl
  rw [hbg, hloc_eq]
  match stage with
  | 0 => exact blockGateAt_wf_0 mode hasEdge kind hH hEdge
  | 1 => exact blockGateAt_wf_1 mode hasEdge kind hr
  | 2 => exact blockGateAt_wf_2 mode hasEdge kind hr
  | 3 => exact blockGateAt_wf_3 mode hasEdge kind hr
  | 4 => exact blockGateAt_wf_4 mode hasEdge kind hr
  | _ + 5 => exact ⟨rfl, fun _ h => by cases h⟩

private theorem isCodeFrom_compileGates (mode : ExtGateMode) {n r H : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r) :
    Program.IsCodeFrom signature n 0 (compileGates mode n r H C) := by
  refine Program.isCodeFrom_of_getElem fun idx hidx => ?_
  rw [length_compileGates] at hidx
  set S := blockStride mode r
  set g := idx / S
  set loc := idx % S
  have hS : 0 < S := Nat.two_pow_pos _
  have hloc : loc < S := Nat.mod_lt _ hS
  have hg : g < 2 ^ r := by
    rw [totalGates_eq] at hidx
    exact (Nat.div_lt_iff_lt_mul hS).mpr hidx
  have hidx_eq : idx = g * S + loc := (Nat.div_add_mod' idx S).symm
  have hget : (compileGates mode n r H C)[idx] =
      blockGate mode n r H g (sourceHasEdge C g) (sourceKind C g) loc := by
    have h := getElem?_compileGates mode H C hg hloc
    rw [← hidx_eq, List.getElem?_eq_getElem (by rw [length_compileGates]; exact hidx),
      Option.some.injEq] at h
    exact h
  rw [hget, Nat.add_zero, hidx_eq, ← Nat.add_assoc]
  refine blockGate_wf mode (sourceHasEdge C g) (sourceKind C g) hr hH fun j v hv => ?_
  unfold sourceHasEdge at hv
  split_ifs at hv with hcg
  · dsimp only at hv
    split_ifs at hv with hja
    · rw [decide_eq_true_eq] at hv
      subst hv
      cases hw : ((C.program.lines ⟨g, hcg⟩).wires ⟨j, hja⟩) with
      | input i => rw [Wire.toNat_input]; exact lt_of_lt_of_le i.isLt (Nat.le_add_right n g)
      | gate g' =>
        rw [Wire.toNat_gate]
        have hlt := Program.lt_of_lines_wires_eq_gate C.program ⟨g, hcg⟩ ⟨j, hja⟩ g' hw
        exact Nat.add_lt_add_left hlt n

private theorem isSome_ofCode_compiled (mode : ExtGateMode) {n r H : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r) (hC_sz : C.size ≤ 2 ^ r) :
    (Circuit.ofCode n 1 (compileGates mode n r H C,
      [mapWire mode n r H (C.outputs 0).toNat]) : Option (Circuit signature n 1)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_compileGates mode C hr hH, rfl, fun i hi => ?_⟩
  simp only [List.mem_singleton] at hi
  subst hi
  rw [length_compileGates]
  exact mapWire_lt_total mode hH ((C.outputs 0).toNat_lt.trans_le (Nat.add_le_add_left hC_sz n))

/-- The compiled power-of-2-aligned fan-in-2 De Morgan circuit for `C`. -/
def compiledCircuit (mode : ExtGateMode) {n r H : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r) (hC_sz : C.size ≤ 2 ^ r) :
    Circuit signature n 1 :=
  (Circuit.ofCode n 1 (compileGates mode n r H C,
    [mapWire mode n r H (C.outputs 0).toNat])).get
    (isSome_ofCode_compiled mode C hr hH hC_sz)

theorem code_compiledCircuit (mode : ExtGateMode) {n r H : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r) (hC_sz : C.size ≤ 2 ^ r) :
    (compiledCircuit mode C hr hH hC_sz).code =
      (compileGates mode n r H C, [mapWire mode n r H (C.outputs 0).toNat]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

private theorem outputs_compiledCircuit (mode : ExtGateMode) {n r H : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r) (hC_sz : C.size ≤ 2 ^ r) :
    ((compiledCircuit mode C hr hH hC_sz).outputs 0).toNat =
      mapWire mode n r H (C.outputs 0).toNat := by
  have h := congrArg Prod.snd (code_compiledCircuit mode C hr hH hC_sz)
  simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons.injEq,
    and_true] at h
  exact h

/-! ### Part 3: Stage getter helpers -/

private theorem blockGate_stage0_false (mode : ExtGateMode) (n r H g : ℕ)
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ) :
    blockGate mode n r H g hasEdge kind (2 ^ (2 * r + 1)) = (.const false, []) := by
  have hlt := stage0_true_lt mode r
  have h1 : (2 ^ (2 * r + 1)) = stageOffset mode r 0 + 2 ^ (2 * r + 1) := by simp [stageOffset]
  rw [h1, blockGate_stageOffset mode n r H g 0 _ hasEdge kind (by omega)]
  dsimp only [blockGateAt]
  simp only [lt_self_iff_false, show 2 ^ (2 * r + 1) ≠ 2 ^ (2 * r + 1) + 1 by omega, ↓reduceIte]

private theorem blockGate_stage0_true (mode : ExtGateMode) (n r H g : ℕ)
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ) :
    blockGate mode n r H g hasEdge kind (2 ^ (2 * r + 1) + 1) = (.const true, []) := by
  have hlt := stage0_true_lt mode r
  have h1 : 2 ^ (2 * r + 1) + 1 = stageOffset mode r 0 + (2 ^ (2 * r + 1) + 1) := by
    simp [stageOffset]
  rw [h1, blockGate_stageOffset mode n r H g 0 _ hasEdge kind hlt]
  dsimp only [blockGateAt]
  simp only [show ¬ 2 ^ (2 * r + 1) + 1 < 2 ^ (2 * r + 1) by omega, ↓reduceIte]

private theorem blockGate_stage0_leaf (mode : ExtGateMode) (n r H g side j v : ℕ)
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ)
    (hside : side < 2) (hj : j < 2 ^ r) (hv : v < 2 ^ r) :
    blockGate mode n r H g hasEdge kind (side * 2 ^ (2 * r) + (j * 2 ^ r + v)) =
      if hasEdge j v then
        if side = 0 then (.and, [mapWire mode n r H v, mapWire mode n r H v])
        else (.not, [mapWire mode n r H v])
      else (.const false, []) := by
  have hidx : j * 2 ^ r + v < 2 ^ (2 * r) := by
    have h1 := Nat.mul_le_mul_right (2 ^ r) hj
    rw [Nat.succ_mul, ← Nat.pow_add, show r + r = 2 * r by omega] at h1
    omega
  have hsub : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < 2 ^ (2 * r + 1) := by
    rw [pow_succ']
    rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.zero_add]; omega
    · simp only [Nat.one_mul]; omega
  have hsh : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < 2 ^ stageShift mode r := by
    have := stage0_true_lt mode r; omega
  have h1 : side * 2 ^ (2 * r) + (j * 2 ^ r + v) =
      stageOffset mode r 0 + (side * 2 ^ (2 * r) + (j * 2 ^ r + v)) := by simp [stageOffset]
  rw [h1, blockGate_stageOffset mode n r H g 0 _ hasEdge kind hsh]
  dsimp only [blockGateAt]
  simp only [hsub, ↓reduceIte, mul_add_div_right_eq hidx, Nat.mul_add_mod_of_lt hidx,
    mul_add_div_right_eq hv, Nat.mul_add_mod_of_lt hv]

private theorem blockGate_stage1 (mode : ExtGateMode) {n r H g k side bit gate : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ)
    (hr : 4 ≤ r) (hk : k < 2 ^ (2 * r) - 1) (hside : side < 2) (hbit : bit < wordWidth r)
    (hgate : gate < 30) :
    let base := n + g * blockStride mode r
    blockGate mode n r H g hasEdge kind
        (stageOffset mode r 1 + (((k * 2 + side) * 2 ^ r + bit) * 32 + gate)) =
      if gate < 15 then
        fullAdderGate (stage1Wire mode base r k side bit 0)
          (csaNodeWire mode base r side (2 * k) 0 bit)
          (csaNodeWire mode base r side (2 * k) 1 bit)
          (csaNodeWire mode base r side (2 * k + 1) 0 bit) gate
      else
        fullAdderGate (stage1Wire mode base r k side bit 15)
          (stage1Wire mode base r k side bit 9)
          (if bit = 0 then falseWire base r else stage1Wire mode base r k side (bit - 1) 14)
          (csaNodeWire mode base r side (2 * k + 1) 1 bit) (gate - 15) := by
  have hW : wordWidth r < 2 ^ r := by have := wordWidth_add_one_lt_two_pow hr; omega
  have hsub := stage1_sub_lt mode r (k := k) (side := side) (bit := bit) (gate := gate)
    (by omega) hside (by omega) (by omega)
  rw [blockGate_stageOffset mode n r H g 1 _ hasEdge kind hsub]
  dsimp only [blockGateAt]
  rw [Nat.mul_add_mod_of_lt (by omega : gate < 32), mul_add_div_right_eq (by omega : gate < 32),
    Nat.mul_add_mod_of_lt (by omega : bit < 2 ^ r),
    mul_add_div_right_eq (by omega : bit < 2 ^ r),
    Nat.mul_add_mod_of_lt hside, mul_add_div_right_eq hside]
  simp only [hk, hbit, hgate, and_self, ↓reduceIte]

private theorem blockGate_stage2 (mode : ExtGateMode) {n r H g bit side gate : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ)
    (hr : 4 ≤ r) (hbit : bit < wordWidth r) (hside : side < 2) (hgate : gate < 15) :
    let base := n + g * blockStride mode r
    let rootK := 2 ^ (2 * r) - 2
    blockGate mode n r H g hasEdge kind
        (stageOffset mode r 2 + ((bit * 2 + side) * 16 + gate)) =
      fullAdderGate (stage2Wire mode base r bit side 0)
        (stage1Wire mode base r rootK side bit 24)
        (if bit = 0 then falseWire base r else stage1Wire mode base r rootK side (bit - 1) 29)
        (if bit = 0 then falseWire base r else stage2Wire mode base r (bit - 1) side 14) gate := by
  have hW : wordWidth r < 2 ^ r := by have := wordWidth_add_one_lt_two_pow hr; omega
  have hsub := stage2_sub_lt mode r (bit := bit) (side := side) (gate := gate)
    (by omega) hside (by omega)
  rw [blockGate_stageOffset mode n r H g 2 _ hasEdge kind hsub]
  dsimp only [blockGateAt]
  rw [Nat.mul_add_mod_of_lt (by omega : gate < 16), mul_add_div_right_eq (by omega : gate < 16),
    Nat.mul_add_mod_of_lt hside, mul_add_div_right_eq hside]
  simp only [hbit, hgate, and_self, ↓reduceIte]

private theorem blockGate_stage3 (mode : ExtGateMode) {n r H g step gloc : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ)
    (hstep : step < 2 ^ r) (hgloc : gloc < 2 ^ mode.qPad) :
    blockGate mode n r H g hasEdge kind
        (stageOffset mode r 3 + (step * 2 ^ mode.qPad + gloc)) =
      stage3Gate mode (n + g * blockStride mode r) r kind step gloc := by
  have hsub := stage3_sub_lt mode r hstep hgloc
  rw [blockGate_stageOffset mode n r H g 3 _ hasEdge kind hsub]
  dsimp only [blockGateAt]
  rw [mul_add_div_right_eq hgloc, Nat.mul_add_mod_of_lt hgloc]

private theorem blockGate_stage4 (mode : ExtGateMode) {n r H g t : ℕ}
    (hasEdge : ℕ → ℕ → Bool) (kind : ℕ)
    (hH : H < 2 ^ stageShift mode r) (ht : t ≤ H) :
    let base := n + g * blockStride mode r
    blockGate mode n r H g hasEdge kind (stageOffset mode r 4 + t) =
      if t = 0 then
        (.and, [stage3Wire mode base r (wordWidth r) 3, stage3Wire mode base r (wordWidth r) 3])
      else
        (.and, [stage4Wire mode base r (t - 1), stage4Wire mode base r (t - 1)]) := by
  have hsub : t < 2 ^ stageShift mode r := lt_of_le_of_lt ht hH
  rw [blockGate_stageOffset mode n r H g 4 t hasEdge kind hsub]
  dsimp only [blockGateAt]
  by_cases h0 : t = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left ht]

/-! ### Part 5: Semantic correctness of `compiledCircuit` -/

private abbrev csaWordVal (mode : ExtGateMode) (tr : List Bool) (base r side nodeIdx word : ℕ) :
    ℕ :=
  traceWordVal tr (wordWidth r) (csaNodeWire mode base r side nodeIdx word)

private theorem eval_compiled_falseWire (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hg : g < 2 ^ r) {x : List Bool} (hx : x.length = n) :
    (evalCode interpretation false x (compileGates mode n r H C)).getD
      (falseWire (n + g * blockStride mode r) r) false = false := by
  have hwfD : Program.IsCodeFrom signature x.length 0 (compileGates mode n r H C) := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr hH
  have hS_lt : 2 ^ (2 * r + 1) < blockStride mode r := by
    have := stage0_true_lt mode r
    simpa [stageOffset] using stageOffset_add_lt_blockStride mode (r := r) (st := 0)
      (sub := 2 ^ (2 * r + 1)) (by decide) (by omega)
  have hget := getElem?_compileGates mode H C hg hS_lt
  rw [blockGate_stage0_false] at hget
  simpa only [falseWire, Nat.add_assoc] using getD_evalCode_const hwfD hx hget

private theorem eval_compiled_trueWire (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hg : g < 2 ^ r) {x : List Bool} (hx : x.length = n) :
    (evalCode interpretation false x (compileGates mode n r H C)).getD
      (trueWire (n + g * blockStride mode r) r) false = true := by
  have hwfD : Program.IsCodeFrom signature x.length 0 (compileGates mode n r H C) := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr hH
  have hS_lt : 2 ^ (2 * r + 1) + 1 < blockStride mode r := by
    simpa [stageOffset] using stageOffset_add_lt_blockStride mode (r := r) (st := 0)
      (by decide) (stage0_true_lt mode r)
  have hget := getElem?_compileGates mode H C hg hS_lt
  rw [blockGate_stage0_true] at hget
  simpa only [trueWire, Nat.add_assoc] using getD_evalCode_const hwfD hx hget

private theorem getElem?_compiled_stage1_fa0 (mode : ExtGateMode) {n r H g k side j : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hg : g < 2 ^ r)
    (hk : k < 2 ^ (2 * r) - 1) (hside : side < 2) (hj : j < wordWidth r) :
    let base := n + g * blockStride mode r
    ∀ off < 15, (compileGates mode n r H C)[stage1Wire mode base r k side j 0 - n + off]? =
      some (fullAdderGate (stage1Wire mode base r k side j 0)
        (csaNodeWire mode base r side (2 * k) 0 j)
        (csaNodeWire mode base r side (2 * k) 1 j)
        (csaNodeWire mode base r side (2 * k + 1) 0 j) off) := by
  intro base off hoff
  have hj_r : j < 2 ^ r := lt_trans hj (by have := wordWidth_add_one_lt_two_pow hr; omega)
  have hloc := stageOffset_add_lt_blockStride mode (r := r) (st := 1) (by decide)
    (stage1_sub_lt mode r (k := k) (side := side) (bit := j) (gate := off)
      (by omega) hside hj_r (by omega))
  have hget := getElem?_compileGates mode H C hg hloc
  rw [blockGate_stage1 mode _ _ hr hk hside hj (by omega), ite_eq_left hoff] at hget
  have hidx : stage1Wire mode base r k side j 0 - n + off =
      g * blockStride mode r +
        (stageOffset mode r 1 + (((k * 2 + side) * 2 ^ r + j) * 32 + off)) := by
    unfold stage1Wire base; omega
  rw [hidx]; exact hget

private theorem getElem?_compiled_stage1_fa1 (mode : ExtGateMode) {n r H g k side j : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hg : g < 2 ^ r)
    (hk : k < 2 ^ (2 * r) - 1) (hside : side < 2) (hj : j < wordWidth r) :
    let base := n + g * blockStride mode r
    ∀ off < 15, (compileGates mode n r H C)[stage1Wire mode base r k side j 15 - n + off]? =
      some (fullAdderGate (stage1Wire mode base r k side j 15)
        (stage1Wire mode base r k side j 9)
        (if j = 0 then falseWire base r else stage1Wire mode base r k side (j - 1) 14)
        (csaNodeWire mode base r side (2 * k + 1) 1 j) off) := by
  intro base off hoff
  have hj_r : j < 2 ^ r := lt_trans hj (by have := wordWidth_add_one_lt_two_pow hr; omega)
  have hloc := stageOffset_add_lt_blockStride mode (r := r) (st := 1) (by decide)
    (stage1_sub_lt mode r (k := k) (side := side) (bit := j) (gate := 15 + off)
      (by omega) hside hj_r (by omega))
  have hget := getElem?_compileGates mode H C hg hloc
  rw [blockGate_stage1 mode _ _ hr hk hside hj (by omega),
    ite_eq_right (by omega), Nat.add_sub_cancel_left] at hget
  have hidx : stage1Wire mode base r k side j 15 - n + off =
      g * blockStride mode r +
        (stageOffset mode r 1 + (((k * 2 + side) * 2 ^ r + j) * 32 + (15 + off))) := by
    unfold stage1Wire base; omega
  rw [hidx]; exact hget

private theorem getElem?_compiled_stage2_fa (mode : ExtGateMode) {n r H g side k : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hg : g < 2 ^ r)
    (hside : side < 2) (hk : k < wordWidth r) :
    let base := n + g * blockStride mode r
    ∀ off < 15, (compileGates mode n r H C)[stage2Wire mode base r k side 0 - n + off]? =
      some (fullAdderGate (stage2Wire mode base r k side 0)
        (stage1Wire mode base r (2 ^ (2 * r) - 2) side k 24)
        (if k = 0 then falseWire base r
          else stage1Wire mode base r (2 ^ (2 * r) - 2) side (k - 1) 29)
        (if k = 0 then falseWire base r else stage2Wire mode base r (k - 1) side 14) off) := by
  intro base off hoff
  have hk_r : k < 2 ^ r := lt_trans hk (by have := wordWidth_add_one_lt_two_pow hr; omega)
  have hloc := stageOffset_add_lt_blockStride mode (r := r) (st := 2) (by decide)
    (stage2_sub_lt mode r (bit := k) (side := side) (gate := off) hk_r hside (by omega))
  have hget := getElem?_compileGates mode H C hg hloc
  rw [blockGate_stage2 mode _ _ hr hk hside hoff] at hget
  have hidx : stage2Wire mode base r k side 0 - n + off =
      g * blockStride mode r + (stageOffset mode r 2 + ((k * 2 + side) * 16 + off)) := by
    unfold stage2Wire base; omega
  rw [hidx]; exact hget

private theorem eval_block_stage1_csa (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hg : g < 2 ^ r) {x : List Bool} (hx : x.length = n) (side : ℕ) (hside : side < 2) :
    let gs := compileGates mode n r H C
    let tr := evalCode interpretation false x gs
    let base := n + g * blockStride mode r
    let P := 2 ^ (2 * r)
    let W := wordWidth r
    let rootNode := P + (P - 2)
    (csaWordVal mode tr base r side rootNode 0 +
      csaWordVal mode tr base r side rootNode 1) % 2 ^ W =
      (∑ idx ∈ Finset.range P, (tr.getD (leafWire base r side idx) false).toNat) % 2 ^ W := by
  intro gs tr base P W rootNode
  have hwfD : Program.IsCodeFrom signature x.length 0 gs := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr hH
  have hfalse : tr.getD (falseWire base r) false = false :=
    eval_compiled_falseWire mode C hr hH hg hx
  have hW_pos : 1 ≤ W := by unfold W wordWidth; omega
  have hW_lt : W < 2 ^ r := by have := wordWidth_add_one_lt_two_pow hr; omega
  have hL_pos : 1 ≤ 2 * r := by omega
  have htree : ∀ lvl ≤ 2 * r, ∀ q < 2 ^ (2 * r - lvl),
      (csaWordVal mode tr base r side (revHeapNode (2 * r) lvl q) 0 +
        csaWordVal mode tr base r side (revHeapNode (2 * r) lvl q) 1) % 2 ^ W =
      (∑ idx ∈ Finset.Ico (q * 2 ^ lvl) ((q + 1) * 2 ^ lvl),
        (tr.getD (leafWire base r side idx) false).toNat) % 2 ^ W := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq
      have hqP : q < 2 ^ (2 * r) := by simpa only [Nat.sub_zero] using hq
      rw [revHeapNode_zero, pow_zero, mul_one, mul_one, Nat.Ico_succ_singleton,
        Finset.sum_singleton]
      have hB : csaWordVal mode tr base r side q 1 = 0 :=
        traceWordVal_eq_zero fun _ _ => by
          simp only [csaNodeWire, hqP, one_ne_zero, false_and, ↓reduceIte, hfalse]
      have hA : csaWordVal mode tr base r side q 0 =
          (tr.getD (leafWire base r side q) false).toNat := by
        rw [csaWordVal, traceWordVal_bit0 hW_pos fun b _ hb0 => by
          simp only [csaNodeWire, hqP, hb0, and_false, ↓reduceIte, hfalse]]
        simp only [csaNodeWire, hqP, true_and, ↓reduceIte]
      rw [hA, hB, Nat.add_zero]
    | succ lvl ih =>
      intro q hq
      set node := revHeapNode (2 * r) (lvl + 1) q
      have hge : 2 ^ (2 * r) ≤ node := revHeapNode_succ_ge hlvl
      set k := node - 2 ^ (2 * r)
      have hk_lt : k < 2 ^ (2 * r) - 1 := revHeapNode_succ_sub_lt hlvl hq
      have h2k : 2 * k = revHeapNode (2 * r) lvl (2 * q) := two_mul_revHeapNode_succ_sub hlvl
      have h2k1 : 2 * k + 1 = revHeapNode (2 * r) lvl (2 * q + 1) := by
        rw [h2k, revHeapNode_add_one]
      have hsum_eq : (csaWordVal mode tr base r side node 0 +
          csaWordVal mode tr base r side node 1) % 2 ^ W =
          ((csaWordVal mode tr base r side (2 * k) 0 + csaWordVal mode tr base r side (2 * k) 1) +
            (csaWordVal mode tr base r side (2 * k + 1) 0 +
              csaWordVal mode tr base r side (2 * k + 1) 1)) % 2 ^ W := by
        refine traceWordVal_csa42_mod
          (s1 := fun b => stage1Wire mode base r k side b 9)
          (c1 := fun b => stage1Wire mode base r k side b 14)
          (s2 := fun b => stage1Wire mode base r k side b 24)
          (c2 := fun b => stage1Wire mode base r k side b 29)
          (fun b hb => ?_) (fun b hb => ?_) (fun b _ => ?_) (fun b _ => ?_)
        · have hfa := eval_fullAdderGate hwfD hx (baseA := stage1Wire mode base r k side b 0)
            (by unfold stage1Wire base; omega)
            (getElem?_compiled_stage1_fa0 mode C hr hg hk_lt hside hb)
          rw [show stage1Wire mode base r k side b 0 + 9 = stage1Wire mode base r k side b 9
              by unfold stage1Wire; omega,
            show stage1Wire mode base r k side b 0 + 14 = stage1Wire mode base r k side b 14
              by unfold stage1Wire; omega] at hfa
          exact hfa
        · have hfa := eval_fullAdderGate hwfD hx (baseA := stage1Wire mode base r k side b 15)
            (by unfold stage1Wire base; omega)
            (getElem?_compiled_stage1_fa1 mode C hr hg hk_lt hside hb)
          have hc1_eq : (evalCode interpretation false x gs).getD
              (if b = 0 then falseWire (n + g * blockStride mode r) r
               else stage1Wire mode (n + g * blockStride mode r) r k side (b - 1) 14) false =
              if b = 0 then false
              else tr.getD (stage1Wire mode base r k side (b - 1) 14) false := by
            split_ifs with hb0 <;> [exact hfalse; rfl]
          rw [show stage1Wire mode base r k side b 15 + 9 = stage1Wire mode base r k side b 24
              by unfold stage1Wire; omega,
            show stage1Wire mode base r k side b 15 + 14 = stage1Wire mode base r k side b 29
              by unfold stage1Wire; omega] at hfa
          dsimp only [base, tr] at hfa ⊢
          rw [hc1_eq] at hfa; exact hfa
        · simp only [csaNodeWire, Nat.not_lt.mpr hge, ↓reduceIte, k]
        · dsimp only [csaNodeWire]
          rw [ite_eq_right (Nat.not_lt.mpr hge), ite_eq_right one_ne_zero]
          split_ifs with hb0 <;> [exact hfalse; rfl]
      have hq2 : 2 * q + 1 < 2 ^ (2 * r - lvl) := by
        have he : 2 * r - lvl = 2 * r - (lvl + 1) + 1 := by omega
        rw [he, pow_succ']; omega
      rw [hsum_eq, Nat.add_mod, h2k1, h2k, ih (by omega) (2 * q) (by omega),
        ih (by omega) (2 * q + 1) hq2, ← Nat.add_mod]
      have hlo : q * 2 ^ (lvl + 1) = 2 * q * 2 ^ lvl := by rw [pow_succ']; ring
      have hhi : (q + 1) * 2 ^ (lvl + 1) = (2 * q + 1 + 1) * 2 ^ lvl := by rw [pow_succ']; ring
      have hmid1 : 2 * q * 2 ^ lvl ≤ (2 * q + 1) * 2 ^ lvl := Nat.mul_le_mul_right _ (by omega)
      have hmid2 : (2 * q + 1) * 2 ^ lvl ≤ (2 * q + 1 + 1) * 2 ^ lvl :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hlo, hhi, Finset.sum_Ico_consecutive _ hmid1 hmid2]
  have htop := htree (2 * r) le_rfl 0 (by simp only [Nat.sub_self, pow_zero, Nat.one_pos])
  rw [revHeapNode_top hL_pos, Nat.zero_mul, Nat.zero_add, one_mul, Nat.Ico_zero_eq_range] at htop
  exact htop

private theorem eval_block_stage2_ripple (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hg : g < 2 ^ r) {x : List Bool} (hx : x.length = n) (side : ℕ) (hside : side < 2) :
    let gs := compileGates mode n r H C
    let tr := evalCode interpretation false x gs
    let base := n + g * blockStride mode r
    let P := 2 ^ (2 * r)
    let W := wordWidth r
    let sumBits : BitString W := fun b => tr.getD (stage2Wire mode base r b.val side 9) false
    (BitString.equivFin W sumBits : ℕ) =
      ∑ idx ∈ Finset.range P, (tr.getD (leafWire base r side idx) false).toNat := by
  intro gs tr base P W sumBits
  have hwfD : Program.IsCodeFrom signature x.length 0 gs := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr hH
  have hfalse : tr.getD (falseWire base r) false = false :=
    eval_compiled_falseWire mode C hr hH hg hx
  have hW_lt : W < 2 ^ r := by have := wordWidth_add_one_lt_two_pow hr; omega
  set rootK := 2 ^ (2 * r) - 2
  set rootNode := 2 ^ (2 * r) + (2 ^ (2 * r) - 2)
  have hP2 : 2 ≤ 2 ^ (2 * r) := by
    simpa only [pow_one] using Nat.pow_le_pow_right two_pos (show 1 ≤ 2 * r by omega)
  let A : BitString W := fun b => tr.getD (stage1Wire mode base r rootK side b.val 24) false
  let B : BitString W := fun b =>
    if b.val = 0 then false else tr.getD (stage1Wire mode base r rootK side (b.val - 1) 29) false
  have hA_eq : (BitString.equivFin W A : ℕ) = csaWordVal mode tr base r side rootNode 0 := by
    unfold csaWordVal
    congr 2; funext b
    simp only [csaNodeWire, show ¬ rootNode < 2 ^ (2 * r) by omega, ↓reduceIte, A, rootNode,
      Nat.add_sub_cancel_left, rootK]
  have hB_eq : (BitString.equivFin W B : ℕ) = csaWordVal mode tr base r side rootNode 1 := by
    unfold csaWordVal
    congr 2; funext b
    dsimp only [csaNodeWire, B]
    rw [ite_eq_right (show ¬ rootNode < 2 ^ (2 * r) by omega), ite_eq_right one_ne_zero]
    simp only [rootNode, Nat.add_sub_cancel_left, rootK]
    split_ifs with hb0
    · exact hfalse.symm
    · rfl
  have hrip : ∀ k ≤ W,
      (BitString.equivFin W sumBits : ℕ) % 2 ^ k +
        (if k = 0 then 0 else (tr.getD (stage2Wire mode base r (k - 1) side 14) false).toNat) *
          2 ^ k =
      (BitString.equivFin W A : ℕ) % 2 ^ k + (BitString.equivFin W B : ℕ) % 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp only [pow_zero, Nat.mod_one, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      have hk_lt : k < W := by omega
      have hfa := eval_fullAdderGate hwfD hx (baseA := stage2Wire mode base r k side 0)
        (by unfold stage2Wire base; omega)
        (getElem?_compiled_stage2_fa mode C hr hg hside hk_lt)
      rw [show stage2Wire mode base r k side 0 + 9 = stage2Wire mode base r k side 9
          by unfold stage2Wire; omega,
        show stage2Wire mode base r k side 0 + 14 = stage2Wire mode base r k side 14
          by unfold stage2Wire; omega] at hfa
      have hb_eq : tr.getD (if k = 0 then falseWire base r
          else stage1Wire mode base r rootK side (k - 1) 29) false = B ⟨k, hk_lt⟩ := by
        dsimp only [B]; split_ifs with hk0
        · exact hfalse
        · rfl
      have hc_eq : tr.getD (if k = 0 then falseWire base r
          else stage2Wire mode base r (k - 1) side 14) false =
          if k = 0 then false else tr.getD (stage2Wire mode base r (k - 1) side 14) false := by
        split_ifs with hk0
        · exact hfalse
        · rfl
      have hsum_k : (BitString.equivFin W sumBits : ℕ).testBit k =
          ((A ⟨k, hk_lt⟩ ^^ B ⟨k, hk_lt⟩) ^^
            (if k = 0 then false else tr.getD (stage2Wire mode base r (k - 1) side 14) false)) := by
        rw [BitString.testBit_equivFin sumBits ⟨k, hk_lt⟩]
        have h1 : sumBits ⟨k, hk_lt⟩ = tr.getD (stage2Wire mode base r k side 9) false := rfl
        rw [h1, hfa.1, hb_eq, hc_eq]
      have hcar_k : tr.getD (stage2Wire mode base r k side 14) false =
          maj3 (A ⟨k, hk_lt⟩) (B ⟨k, hk_lt⟩)
            (if k = 0 then false else tr.getD (stage2Wire mode base r (k - 1) side 14) false) := by
        have h2 := hfa.2; rwa [hb_eq, hc_eq] at h2
      have hbit_add : ∀ x y z : Bool,
          ((x ^^ y) ^^ z).toNat + 2 * (maj3 x y z).toNat = x.toNat + y.toNat + z.toNat := by
        decide
      have hmod (v m : ℕ) : v % 2 ^ (m + 1) = v % 2 ^ m + (v.testBit m).toNat * 2 ^ m := by
        rw [Nat.mod_pow_succ, Nat.mul_comm, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ m) with h | h <;> simp [h]
      have hprev := ih (by omega)
      rw [hmod _ k, hmod _ k, hmod _ k,
        BitString.testBit_equivFin A ⟨k, hk_lt⟩, BitString.testBit_equivFin B ⟨k, hk_lt⟩, hsum_k,
        ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, hcar_k, pow_succ']
      set cin := if k = 0 then false else tr.getD (stage2Wire mode base r (k - 1) side 14) false
      have hcin : (if k = 0 then 0 else
          (tr.getD (stage2Wire mode base r (k - 1) side 14) false).toNat) = cin.toNat := by
        dsimp only [cin]; split_ifs <;> rfl
      rw [hcin] at hprev
      have hba := hbit_add (A ⟨k, hk_lt⟩) (B ⟨k, hk_lt⟩) cin
      have hmul : (((A ⟨k, hk_lt⟩ ^^ B ⟨k, hk_lt⟩) ^^ cin).toNat +
          2 * (maj3 (A ⟨k, hk_lt⟩) (B ⟨k, hk_lt⟩) cin).toNat) * 2 ^ k =
          ((A ⟨k, hk_lt⟩).toNat + (B ⟨k, hk_lt⟩).toNat + cin.toNat) * 2 ^ k :=
        congrArg (· * 2 ^ k) hba
      linarith
  have hfin := hrip W le_rfl
  have hltS : (BitString.equivFin W sumBits : ℕ) < 2 ^ W := (BitString.equivFin W sumBits).isLt
  have hltA : (BitString.equivFin W A : ℕ) < 2 ^ W := (BitString.equivFin W A).isLt
  have hltB : (BitString.equivFin W B : ℕ) < 2 ^ W := (BitString.equivFin W B).isLt
  rw [Nat.mod_eq_of_lt hltS, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] at hfin
  have hmod_sum : (BitString.equivFin W sumBits : ℕ) % 2 ^ W =
      ((BitString.equivFin W A : ℕ) + (BitString.equivFin W B : ℕ)) % 2 ^ W := by
    rw [← hfin, Nat.add_mul_mod_self_right]
  rw [Nat.mod_eq_of_lt hltS, hA_eq, hB_eq,
    eval_block_stage1_csa mode C hr hH hg hx side hside] at hmod_sum
  have hsum_lt : (∑ idx ∈ Finset.range P, (tr.getD (leafWire base r side idx) false).toNat) <
      2 ^ W := by
    have hle : (∑ idx ∈ Finset.range P, (tr.getD (leafWire base r side idx) false).toNat) ≤
        ∑ _idx ∈ Finset.range P, 1 :=
      Finset.sum_le_sum fun _ _ => Bool.toNat_le _
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
    have hPW : P < 2 ^ W := by
      unfold P W wordWidth; rw [pow_succ']; have := Nat.two_pow_pos (2 * r); omega
    omega
  rwa [Nat.mod_eq_of_lt hsum_lt] at hmod_sum

private theorem eval_block_stage0_counts (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hC_sz : n + C.size < 2 ^ r) (hC_fi : C.FanInAtMost (2 ^ r - 1))
    (hg : g < C.size) {x : List Bool} (hx : x.length = n) :
    let gs := compileGates mode n r H C
    let tr := evalCode interpretation false x gs
    let base := n + g * blockStride mode r
    let line := C.program.lines ⟨g, hg⟩
    (∑ idx ∈ Finset.range (2 ^ (2 * r)), (tr.getD (leafWire base r 0 idx) false).toNat) =
      (Finset.univ.filter fun a : Fin line.op.arity =>
        tr.getD (mapWire mode n r H (line.wires a).toNat) false = true).card ∧
    (∑ idx ∈ Finset.range (2 ^ (2 * r)), (tr.getD (leafWire base r 1 idx) false).toNat) =
      (Finset.univ.filter fun a : Fin line.op.arity =>
        tr.getD (mapWire mode n r H (line.wires a).toNat) false = false).card := by
  intro gs tr base line
  have hwfD : Program.IsCodeFrom signature x.length 0 gs := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr hH
  have hg_lt : g < 2 ^ r := by omega
  have har : line.op.arity < 2 ^ r := by
    have h1 := Program.fanInAtMost_iff.mp hC_fi ⟨g, hg⟩
    have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    change line.op.arity ≤ 2 ^ r - 1 at h1
    omega
  have hbij : ∀ (f : ℕ → ℕ),
      ∑ idx ∈ Finset.range (2 ^ (2 * r)), f idx =
        ∑ j ∈ Finset.range (2 ^ r), ∑ v ∈ Finset.range (2 ^ r), f (j * 2 ^ r + v) := by
    intro f
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun idx _ => (idx / 2 ^ r, idx % 2 ^ r)) ?_ ?_ ?_ ?_
    · intro idx hidx
      rw [Finset.mem_range] at hidx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr ?_, Nat.mod_lt _ (Nat.two_pow_pos r)⟩
      rwa [← Nat.pow_add, show r + r = 2 * r by omega]
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have ha := (Nat.div_add_mod' a (2 ^ r)).symm
      have hb := (Nat.div_add_mod' b (2 ^ r)).symm
      rw [ha, hb, hab.1, hab.2]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨p.1 * 2 ^ r + p.2, Finset.mem_range.mpr ?_, ?_⟩
      · have h1 := Nat.mul_le_mul_right (2 ^ r) hp.1
        rw [Nat.succ_mul, ← Nat.pow_add, show r + r = 2 * r by omega] at h1
        omega
      · exact Prod.ext (mul_add_div_right_eq hp.2) (Nat.mul_add_mod_of_lt hp.2)
    · intro idx _
      rw [Nat.div_add_mod' idx (2 ^ r)]
  have hleaf_val (side j v : ℕ) (hside : side < 2) (hj : j < 2 ^ r) (hv : v < 2 ^ r) :
      tr.getD (leafWire base r side (j * 2 ^ r + v)) false =
        if sourceHasEdge C g j v then
          if side = 0 then tr.getD (mapWire mode n r H v) false
          else !tr.getD (mapWire mode n r H v) false
        else false := by
    have hidx : j * 2 ^ r + v < 2 ^ (2 * r) := by
      have h1 := Nat.mul_le_mul_right (2 ^ r) hj
      rw [Nat.succ_mul, ← Nat.pow_add, show r + r = 2 * r by omega] at h1
      omega
    have hloc_lt : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < blockStride mode r := by
      have hsub : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < 2 ^ stageShift mode r := by
        have hst0 := stage0_true_lt mode r
        have h2p : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < 2 ^ (2 * r + 1) := by
          rw [pow_succ']
          rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;> omega
        omega
      simpa [stageOffset] using stageOffset_add_lt_blockStride mode (r := r) (st := 0)
        (by decide) hsub
    have hget := getElem?_compileGates mode H C hg_lt hloc_lt
    rw [blockGate_stage0_leaf mode n r H g side j v _ _ hside hj hv] at hget
    have hwire : n + (g * blockStride mode r + (side * 2 ^ (2 * r) + (j * 2 ^ r + v))) =
        leafWire base r side (j * 2 ^ r + v) := by unfold leafWire base; omega
    by_cases he : sourceHasEdge C g j v = true
    · rw [ite_eq_left he] at hget ⊢
      by_cases hs0 : side = 0
      · rw [ite_eq_left hs0] at hget ⊢
        have h := getD_evalCode_and hwfD hx hget
        rw [hwire, Bool.and_self] at h; exact h
      · rw [ite_eq_right hs0] at hget ⊢
        have h := getD_evalCode_not hwfD hx hget
        rw [hwire] at h; exact h
    · rw [ite_eq_right he] at hget ⊢
      have h := getD_evalCode_const hwfD hx hget
      rw [hwire] at h; exact h
  have hcount (side : ℕ) (hside : side < 2) :
      (∑ idx ∈ Finset.range (2 ^ (2 * r)), (tr.getD (leafWire base r side idx) false).toNat) =
        (Finset.univ.filter fun a : Fin line.op.arity =>
          tr.getD (mapWire mode n r H (line.wires a).toNat) false = decide (side = 0)).card := by
    rw [hbij]
    have hinner : ∀ j ∈ Finset.range (2 ^ r),
        (∑ v ∈ Finset.range (2 ^ r),
          (tr.getD (leafWire base r side (j * 2 ^ r + v)) false).toNat) =
        if hj : j < line.op.arity then
          (decide (tr.getD (mapWire mode n r H (line.wires ⟨j, hj⟩).toNat) false =
            decide (side = 0))).toNat
        else 0 := by
      intro j hjR
      rw [Finset.mem_range] at hjR
      by_cases hj : j < line.op.arity
      · rw [dite_eq_left hj]
        set v0 := (line.wires ⟨j, hj⟩).toNat
        have hv0 : v0 < 2 ^ r := lt_trans (line.wires ⟨j, hj⟩).toNat_lt hC_sz
        rw [Finset.sum_eq_single v0]
        · rw [hleaf_val side j v0 hside hjR hv0]
          have he : sourceHasEdge C g j v0 = true := by
            unfold sourceHasEdge
            simp only [hg, ↓reduceDIte]
            change (if hj' : j < line.op.arity then decide ((line.wires ⟨j, hj'⟩).toNat = v0)
              else false) = true
            simp only [hj, ↓reduceDIte, v0, decide_true]
          rw [ite_eq_left he]
          by_cases hs0 : side = 0
          · simp only [hs0, ↓reduceIte, decide_true]
            cases tr.getD (mapWire mode n r H v0) false <;> rfl
          · simp only [hs0, ↓reduceIte, decide_false]
            cases tr.getD (mapWire mode n r H v0) false <;> rfl
        · intro v hvR hne
          rw [Finset.mem_range] at hvR
          rw [hleaf_val side j v hside hjR hvR]
          have he : sourceHasEdge C g j v = false := by
            unfold sourceHasEdge
            simp only [hg, ↓reduceDIte]
            change (if hj' : j < line.op.arity then decide ((line.wires ⟨j, hj'⟩).toNat = v)
              else false) = false
            simp only [hj, ↓reduceDIte, decide_eq_false_iff_not]
            exact Ne.symm hne
          rw [he]; rfl
        · intro h; exact absurd (Finset.mem_range.mpr hv0) h
      · rw [dite_eq_right hj]
        refine Finset.sum_eq_zero fun v hvR => ?_
        rw [Finset.mem_range] at hvR
        rw [hleaf_val side j v hside hjR hvR]
        have he : sourceHasEdge C g j v = false := by
          unfold sourceHasEdge
          simp only [hg, ↓reduceDIte]
          change (if hj' : j < line.op.arity then decide ((line.wires ⟨j, hj'⟩).toNat = v)
            else false) = false
          rw [dite_eq_right hj]
        rw [he]; rfl
    rw [Finset.sum_congr rfl hinner]
    have hsplit : Finset.range (2 ^ r) =
        Finset.range line.op.arity ∪ Finset.Ico line.op.arity (2 ^ r) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range line.op.arity) (Finset.Ico line.op.arity (2 ^ r)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hzero : ∑ j ∈ Finset.Ico line.op.arity (2 ^ r),
        (if hj : j < line.op.arity then
          (decide (tr.getD (mapWire mode n r H (line.wires ⟨j, hj⟩).toNat) false =
            decide (side = 0))).toNat
        else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [Finset.mem_Ico] at hj; exact dite_eq_right (by omega)
    rw [hsplit, Finset.sum_union hdisj, hzero, Nat.add_zero, Finset.card_filter]
    refine Finset.sum_bij (fun j hj => (⟨j, Finset.mem_range.mp hj⟩ : Fin line.op.arity))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
      (fun a _ => ⟨a.val, Finset.mem_range.mpr a.isLt, Fin.ext rfl⟩) fun j hj => ?_
    have hjlt : j < line.op.arity := Finset.mem_range.mp hj
    rw [dite_eq_left hjlt]
    by_cases heq : tr.getD (mapWire mode n r H (line.wires ⟨j, hjlt⟩).toNat) false =
        decide (side = 0)
    · simp only [heq, decide_true, Bool.toNat_true, ↓reduceIte]
    · simp only [heq, decide_false, Bool.toNat_false, ↓reduceIte]
  exact ⟨by simpa using hcount 0 (by decide), by simpa using hcount 1 (by decide)⟩

private def modSubGate (mode : ExtGateMode) (base r q t s u su : ℕ) : ℕ → Op × List ℕ
  | 0 => if (2 * u) % q = s then
      (.and, [modPrevWire mode base r q t u, stage3Wire mode base r t 7])
    else (.const false, [])
  | 1 => if (2 * u + 1) % q = s then
      (.and, [modPrevWire mode base r q t u, stage2Wire mode base r (wordWidth r - 1 - t) 0 9])
    else (.const false, [])
  | 2 => (.or, [stage3Wire mode base r t (8 + 4 * su),
      stage3Wire mode base r t (8 + 4 * su) + 1])
  | _ => (.or, [if u = 0 then falseWire base r
      else stage3Wire mode base r t (8 + 4 * (s * q + (u - 1)) + 3),
      stage3Wire mode base r t (8 + 4 * su) + 2])

private theorem extGateMode_cases (mode : ExtGateMode) :
    mode = .maj ∨ mode = .mod 0 ∨ mode = .mod 1 ∨ ∃ q', mode = .mod (q' + 2) := by
  cases mode with
  | maj => exact Or.inl rfl
  | mod q =>
    cases q with
    | zero => exact Or.inr (Or.inl rfl)
    | succ q1 =>
      cases q1 with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ q' => exact Or.inr (Or.inr (Or.inr ⟨q', rfl⟩))

private theorem stage3BodyGate_mod_seven {mode : ExtGateMode} {q' : ℕ}
    (hmode : mode = .mod (q' + 2)) (base r t : ℕ) :
    stage3BodyGate mode base r t 7 =
      (.not, [stage2Wire mode base r (wordWidth r - 1 - t) 0 9]) := by
  subst hmode; rfl

private theorem stage3BodyGate_mod_sub {mode : ExtGateMode} {q' : ℕ}
    (hmode : mode = .mod (q' + 2)) (base r t s u c : ℕ)
    (hs : s < q' + 2) (hu : u < q' + 2) (hc : c < 4) :
    stage3BodyGate mode base r t (8 + 4 * (s * (q' + 2) + u) + c) =
      modSubGate mode base r (q' + 2) t s u (s * (q' + 2) + u) c := by
  subst hmode
  set q := q' + 2
  set su := s * q + u
  have hsu_lt : su < q * q := by
    have hmul := Nat.mul_le_mul_right q hs
    rw [Nat.succ_mul] at hmul; omega
  have h4su : 4 * su + c < 4 * q * q := by
    have hmul : 4 * (q * q) = 4 * q * q := by ring
    omega
  have hge7 : 8 + 4 * su + c = (4 * su + c + 1) + 7 := by omega
  rw [hge7]
  dsimp only [stage3BodyGate]
  change (if 4 * su + c + 1 + 7 = 7 then _
    else if 4 * su + c + 1 + 7 < 8 + 4 * q * q then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have hrem : 4 * su + c + 1 + 7 - 8 = su * 4 + c := by omega
  rw [hrem, mul_add_div_right_eq hc, Nat.mul_add_mod_of_lt hc,
    show su / q = s from mul_add_div_right_eq hu,
    show su % q = u from Nat.mul_add_mod_of_lt hu]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> rfl

private theorem stage3RowWGate_two_maj {mode : ExtGateMode} (hmode : mode = .maj)
    (base r kind : ℕ) :
    stage3RowWGate mode base r kind 2 =
      (.or, [stage3Wire mode base r (wordWidth r - 1) 6,
        stage3Wire mode base r (wordWidth r - 1) 6]) := by
  subst hmode; rfl

private theorem stage3RowWGate_two_mod0 {mode : ExtGateMode} (hmode : mode = .mod 0)
    (base r kind : ℕ) :
    stage3RowWGate mode base r kind 2 =
      (.or, [stage3Wire mode base r (wordWidth r - 1) 0,
        stage3Wire mode base r (wordWidth r - 1) 0]) := by
  subst hmode; rfl

private theorem stage3RowWGate_two_mod1 {mode : ExtGateMode} (hmode : mode = .mod 1)
    (base r kind : ℕ) :
    stage3RowWGate mode base r kind 2 = (.const false, []) := by
  subst hmode; rfl

private theorem stage3RowWGate_two_mod_ge2 {mode : ExtGateMode} {q' : ℕ}
    (hmode : mode = .mod (q' + 2)) (base r kind : ℕ) :
    stage3RowWGate mode base r kind 2 =
      (.not, [stage3Wire mode base r (wordWidth r - 1) (modOutGloc (q' + 2))]) := by
  subst hmode; rfl

private def modeTargetBool : ExtGateMode → ℕ → ℕ → Bool
  | .maj, Tval, Fval => decide (Fval ≤ Tval)
  | .mod q, Tval, _ => decide (Tval % q ≠ 0)

private theorem modeTargetBool_maj {mode : ExtGateMode} (hmode : mode = .maj) (T F : ℕ) :
    modeTargetBool mode T F = decide (F ≤ T) := by subst hmode; rfl

private theorem modeTargetBool_mod {mode : ExtGateMode} {q : ℕ} (hmode : mode = .mod q) (T F : ℕ) :
    modeTargetBool mode T F = decide (T % q ≠ 0) := by subst hmode; rfl

private theorem getElem?_compiled_stage3 (mode : ExtGateMode) {n r H g step gloc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r)
    (hs : step < 2 ^ r) (hg3 : gloc < 2 ^ mode.qPad) :
    (compileGates mode n r H C)[g * blockStride mode r +
        (stageOffset mode r 3 + (step * 2 ^ mode.qPad + gloc))]? =
      some (stage3Gate mode (n + g * blockStride mode r) r (sourceKind C g) step gloc) := by
  have h := getElem?_compileGates mode H C hg
    (stageOffset_add_lt_blockStride mode (r := r) (st := 3) (by decide)
      (stage3_sub_lt mode r hs hg3))
  rwa [blockGate_stage3 mode _ _ hs hg3] at h

private theorem depth_compiled_falseWire (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hg : g < 2 ^ r) :
    (wireDepthsCode n (compileGates mode n r H C)).getD
      (falseWire (n + g * blockStride mode r) r) 0 = 1 := by
  have hS_lt : 2 ^ (2 * r + 1) < blockStride mode r := by
    have := stage0_true_lt mode r
    simpa [stageOffset] using stageOffset_add_lt_blockStride mode (r := r) (st := 0)
      (sub := 2 ^ (2 * r + 1)) (by decide) (by omega)
  have hget := getElem?_compileGates mode H C hg hS_lt
  rw [blockGate_stage0_false] at hget
  simpa only [falseWire, Nat.add_assoc] using
    getD_wireDepthsCode_const (isCodeFrom_compileGates mode C hr hH) hget

private theorem depth_compiled_trueWire (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hg : g < 2 ^ r) :
    (wireDepthsCode n (compileGates mode n r H C)).getD
      (trueWire (n + g * blockStride mode r) r) 0 = 1 := by
  have hS_lt : 2 ^ (2 * r + 1) + 1 < blockStride mode r := by
    simpa [stageOffset] using stageOffset_add_lt_blockStride mode (r := r) (st := 0)
      (by decide) (stage0_true_lt mode r)
  have hget := getElem?_compileGates mode H C hg hS_lt
  rw [blockGate_stage0_true] at hget
  simpa only [trueWire, Nat.add_assoc] using
    getD_wireDepthsCode_const (isCodeFrom_compileGates mode C hr hH) hget

private theorem eval_stage3_mod_ge2 {mode : ExtGateMode} {q' n r H g : ℕ}
    (hmode : mode = .mod (q' + 2))
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r)
    (hH : H < 2 ^ stageShift mode r)
    (hg_lt : g < 2 ^ r) {x : List Bool} (hx : x.length = n) :
    let gs := compileGates mode n r H C
    let tr := evalCode interpretation false x gs
    let base := n + g * blockStride mode r
    let W := wordWidth r
    let Tbits : BitString W := fun b => tr.getD (stage2Wire mode base r b.val 0 9) false
    tr.getD (stage3Wire mode base r W 2) false =
      decide ((BitString.equivFin W Tbits : ℕ) % (q' + 2) ≠ 0) := by
  intro gs tr base W Tbits
  set q := q' + 2
  set Tval := (BitString.equivFin W Tbits : ℕ)
  have hwfD : Program.IsCodeFrom signature x.length 0 gs := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr hH
  have hW_pos : 1 ≤ W := by unfold W wordWidth; omega
  have hW_lt : W + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hT_lt : Tval < 2 ^ W := (BitString.equivFin W Tbits).isLt
  have hq_pos : 0 < q := by omega
  have hqb : 8 + 4 * q * q < 2 ^ mode.qPad := hmode ▸ ExtGateMode.mod_gloc_bound q
  have hfalse : tr.getD (falseWire base r) false = false :=
    eval_compiled_falseWire mode C hr hH hg_lt hx
  have htrue : tr.getD (trueWire base r) false = true :=
    eval_compiled_trueWire mode C hr hH hg_lt hx
  have hget3 (step gloc : ℕ) (hs : step < 2 ^ r) (hg3 : gloc < 2 ^ mode.qPad) :=
    getElem?_compiled_stage3 mode (H := H) C hg_lt hs hg3
  have h3_idx (step gloc : ℕ) :
      n + (g * blockStride mode r + (stageOffset mode r 3 + (step * 2 ^ mode.qPad + gloc))) =
        stage3Wire mode base r step gloc := by unfold stage3Wire base; omega
  have hdfa : ∀ t ≤ W, ∀ s < q,
      tr.getD (modPrevWire mode base r q t s) false =
        decide ((Tval / 2 ^ (W - t)) % q = s) := by
    intro t ht
    induction t with
    | zero =>
      intro s _
      unfold modPrevWire
      rw [ite_eq_left rfl, Nat.sub_zero, Nat.div_eq_of_lt hT_lt, Nat.zero_mod]
      split_ifs with hs0
      · subst hs0; simpa using htrue
      · simpa [Ne.symm hs0] using hfalse
    | succ t iht =>
      intro s hs
      have ht_lt : t < W := by omega
      set bitW := stage2Wire mode base r (W - 1 - t) 0 9
      have hnot_bit : tr.getD (stage3Wire mode base r t 7) false = !tr.getD bitW false := by
        have hg7 := hget3 t 7 (by omega) (by omega)
        unfold stage3Gate at hg7; rw [ite_eq_left ht_lt, stage3BodyGate_mod_seven hmode] at hg7
        simpa only [h3_idx, bitW, W] using getD_evalCode_not hwfD hx hg7
      have hacc : ∀ k ≤ q,
          tr.getD (if k = 0 then falseWire base r
            else stage3Wire mode base r t (8 + 4 * (s * q + (k - 1)) + 3)) false = true ↔
          ∃ u < k, tr.getD (modPrevWire mode base r q t u) false = true ∧
            (2 * u + (tr.getD bitW false).toNat) % q = s := by
        intro k hk
        induction k with
        | zero =>
          simp only [↓reduceIte, hfalse, Bool.false_eq_true, false_iff, not_exists]
          intro _ h; exact Nat.not_lt_zero _ h.1
        | succ u ihu =>
          have hu_lt : u < q := by omega
          set su := s * q + u
          have hsu_lt : su < q * q := by
            have hmul := Nat.mul_le_mul_right q hs
            rw [Nat.succ_mul] at hmul; omega
          have hsub_get (c : ℕ) (hc : c < 4) :
              gs[g * blockStride mode r + (stageOffset mode r 3 +
                  (t * 2 ^ mode.qPad + (8 + 4 * su + c)))]? =
                some (modSubGate mode base r q t s u su c) := by
            have h4q : 4 * (q * q) = 4 * q * q := by ring
            have hgl : 8 + 4 * su + c < 2 ^ mode.qPad := by omega
            have hgm := hget3 t (8 + 4 * su + c) (by omega) hgl
            unfold stage3Gate at hgm; rw [ite_eq_left ht_lt] at hgm
            rw [stage3BodyGate_mod_sub hmode base r t s u c hs hu_lt hc] at hgm
            exact hgm
          have hc0 : tr.getD (stage3Wire mode base r t (8 + 4 * su)) false =
              if (2 * u) % q = s then
                (tr.getD (modPrevWire mode base r q t u) false &&
                  tr.getD (stage3Wire mode base r t 7) false)
              else false := by
            have hg0 := hsub_get 0 (by decide)
            dsimp only [modSubGate] at hg0
            split_ifs with hm0
            · rw [ite_eq_left hm0] at hg0
              simpa only [h3_idx, Nat.add_zero] using getD_evalCode_and hwfD hx hg0
            · rw [ite_eq_right hm0] at hg0
              simpa only [h3_idx, Nat.add_zero] using getD_evalCode_const hwfD hx hg0
          have hc1 : tr.getD (stage3Wire mode base r t (8 + 4 * su) + 1) false =
              if (2 * u + 1) % q = s then
                (tr.getD (modPrevWire mode base r q t u) false && tr.getD bitW false)
              else false := by
            have hg1 := hsub_get 1 (by decide)
            dsimp only [modSubGate] at hg1
            have hidx1 : n + (g * blockStride mode r + (stageOffset mode r 3 +
                (t * 2 ^ mode.qPad + (8 + 4 * su + 1)))) =
                stage3Wire mode base r t (8 + 4 * su) + 1 := by unfold stage3Wire base; omega
            split_ifs with hm1
            · rw [ite_eq_left hm1] at hg1
              simpa only [hidx1, bitW, W] using getD_evalCode_and hwfD hx hg1
            · rw [ite_eq_right hm1] at hg1
              simpa only [hidx1] using getD_evalCode_const hwfD hx hg1
          have hc2 : tr.getD (stage3Wire mode base r t (8 + 4 * su) + 2) false =
              (tr.getD (stage3Wire mode base r t (8 + 4 * su)) false ||
                tr.getD (stage3Wire mode base r t (8 + 4 * su) + 1) false) := by
            have hg2 := hsub_get 2 (by decide)
            dsimp only [modSubGate] at hg2
            have hidx2 : n + (g * blockStride mode r + (stageOffset mode r 3 +
                (t * 2 ^ mode.qPad + (8 + 4 * su + 2)))) =
                stage3Wire mode base r t (8 + 4 * su) + 2 := by unfold stage3Wire base; omega
            simpa only [hidx2] using getD_evalCode_or hwfD hx hg2
          have hc3 : tr.getD (stage3Wire mode base r t (8 + 4 * su + 3)) false =
              (tr.getD (if u = 0 then falseWire base r
                  else stage3Wire mode base r t (8 + 4 * (s * q + (u - 1)) + 3)) false ||
                tr.getD (stage3Wire mode base r t (8 + 4 * su) + 2) false) := by
            have hg3 := hsub_get 3 (by decide)
            dsimp only [modSubGate] at hg3
            simpa only [h3_idx] using getD_evalCode_or hwfD hx hg3
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [hc3, Bool.or_eq_true, ihu (by omega), hc2, Bool.or_eq_true, hc0, hc1]
          have hterm : ((if 2 * u % q = s then
              tr.getD (modPrevWire mode base r q t u) false &&
                tr.getD (stage3Wire mode base r t 7) false else false) = true ∨
              (if (2 * u + 1) % q = s then
                tr.getD (modPrevWire mode base r q t u) false &&
                  tr.getD bitW false else false) = true) ↔
              tr.getD (modPrevWire mode base r q t u) false = true ∧
                (2 * u + (tr.getD bitW false).toNat) % q = s := by
            rw [hnot_bit]
            cases hb : tr.getD bitW false
            · simp only [Bool.not_false, Bool.and_true, Bool.and_false, ite_self,
                Bool.false_eq_true, or_false, Bool.toNat_false, Nat.add_zero]
              by_cases hm : 2 * u % q = s <;> simp [hm]
            · simp only [Bool.not_true, Bool.and_false, Bool.and_true, ite_self,
                Bool.false_eq_true, false_or, Bool.toNat_true]
              by_cases hm : (2 * u + 1) % q = s <;> simp [hm]
          rw [hterm]
          constructor
          · rintro (⟨u', hu', h⟩ | h)
            · exact ⟨u', by omega, h⟩
            · exact ⟨u, Nat.lt_succ_self u, h⟩
          · rintro ⟨u', hu', h⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu') with hlt | rfl
            · exact Or.inl ⟨u', hlt, h⟩
            · exact Or.inr h
      have hstep := hacc q le_rfl
      rw [ite_eq_right (by omega)] at hstep
      unfold modPrevWire
      rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel, Bool.eq_iff_iff, hstep,
        decide_eq_true_iff]
      have hbit_eq : tr.getD bitW false = Tval.testBit (W - 1 - t) :=
        (BitString.testBit_equivFin Tbits ⟨W - 1 - t, by omega⟩).symm
      rw [Nat.div_two_pow_sub_succ Tval W t ht_lt, ← hbit_eq]
      constructor
      · rintro ⟨u, hu, htu, hmod⟩
        rw [iht (by omega) u hu, decide_eq_true_iff] at htu
        have : (2 * (Tval / 2 ^ (W - t)) + (tr.getD bitW false).toNat) % q =
            (2 * u + (tr.getD bitW false).toNat) % q := by
          rw [Nat.add_mod, Nat.mul_mod, htu, ← Nat.mod_eq_of_lt hu, ← Nat.mul_mod,
            ← Nat.add_mod, Nat.mod_eq_of_lt hu]
        exact this.trans hmod
      · intro hmod
        refine ⟨(Tval / 2 ^ (W - t)) % q, Nat.mod_lt _ hq_pos, ?_, ?_⟩
        · rw [iht (by omega) _ (Nat.mod_lt _ hq_pos), decide_eq_true_iff]
        · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hmod]
  have h0 := hdfa W le_rfl 0 hq_pos
  unfold modPrevWire at h0
  rw [ite_eq_right (by omega), Nat.sub_self, pow_zero, Nat.div_one, Nat.zero_mul,
    Nat.zero_add] at h0
  have hget := hget3 W 2 (by omega) (by omega)
  unfold stage3Gate at hget
  rw [ite_eq_right (lt_irrefl W), ite_eq_left rfl, stage3RowWGate_two_mod_ge2 hmode] at hget
  have hev := getD_evalCode_not hwfD hx hget
  rw [h3_idx] at hev
  change tr.getD (stage3Wire mode base r W 2) false =
    !tr.getD (stage3Wire mode base r (W - 1) (8 + 4 * (q - 1) + 3)) false at hev
  rw [hev, h0]
  simp only [ne_eq, decide_not]

private theorem eval_stage3_W2 (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hg_lt : g < 2 ^ r) {x : List Bool} (hx : x.length = n) :
    let gs := compileGates mode n r H C
    let tr := evalCode interpretation false x gs
    let base := n + g * blockStride mode r
    let W := wordWidth r
    let Tbits : BitString W := fun b => tr.getD (stage2Wire mode base r b.val 0 9) false
    let Fbits : BitString W := fun b => tr.getD (stage2Wire mode base r b.val 1 9) false
    tr.getD (stage3Wire mode base r (W - 1) 0) false =
      decide ((BitString.equivFin W Tbits : ℕ) ≠ 0) →
    tr.getD (stage3Wire mode base r (W - 1) 6) false =
      decide ((BitString.equivFin W Fbits : ℕ) ≤ (BitString.equivFin W Tbits : ℕ)) →
    tr.getD (stage3Wire mode base r W 2) false =
      modeTargetBool mode (BitString.equivFin W Tbits : ℕ) (BitString.equivFin W Fbits : ℕ) := by
  intro gs tr base W Tbits Fbits hanyT_W hge_W
  have hwfD : Program.IsCodeFrom signature x.length 0 gs := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr hH
  have hW_lt : W + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  have hget := getElem?_compileGates mode H C hg_lt
    (stageOffset_add_lt_blockStride mode (r := r) (st := 3) (by decide)
      (stage3_sub_lt mode r (by omega : W < 2 ^ r) (gloc := 2) (by omega)))
  rw [blockGate_stage3 mode _ _ (by omega : W < 2 ^ r) (by omega)] at hget
  unfold stage3Gate at hget; rw [ite_eq_right (lt_irrefl W), ite_eq_left rfl] at hget
  have hidx : n + (g * blockStride mode r +
      (stageOffset mode r 3 + (W * 2 ^ mode.qPad + 2))) =
      stage3Wire mode base r W 2 := by unfold stage3Wire base; omega
  rcases extGateMode_cases mode with hmode | hmode | hmode | ⟨q', hmode⟩
  · rw [stage3RowWGate_two_maj hmode] at hget
    have hev := getD_evalCode_or hwfD hx hget
    rw [hidx, Bool.or_self, hge_W] at hev
    rw [hev, modeTargetBool_maj hmode]
  · rw [stage3RowWGate_two_mod0 hmode] at hget
    have hev := getD_evalCode_or hwfD hx hget
    rw [hidx, Bool.or_self, hanyT_W] at hev
    rw [hev, modeTargetBool_mod hmode, Nat.mod_zero]
  · rw [stage3RowWGate_two_mod1 hmode] at hget
    have hev := getD_evalCode_const hwfD hx hget
    rw [hidx] at hev
    rw [hev, modeTargetBool_mod hmode, Nat.mod_one]
    rfl
  · rw [eval_stage3_mod_ge2 hmode C hr hH hg_lt hx, modeTargetBool_mod hmode]

private theorem eval_block_stage3_stage4 (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hC_sz : n + C.size < 2 ^ r) (hC_fi : C.FanInAtMost (2 ^ r - 1))
    (hg : g < C.size) {x : List Bool} (hx : x.length = n) :
    let gs := compileGates mode n r H C
    let tr := evalCode interpretation false x gs
    let line := C.program.lines ⟨g, hg⟩
    tr.getD (mapWire mode n r H (n + g)) false =
      mode.interp line.op fun a => tr.getD (mapWire mode n r H (line.wires a).toNat) false := by
  intro gs tr line
  have hwfD : Program.IsCodeFrom signature x.length 0 gs := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr hH
  set base := n + g * blockStride mode r
  set W := wordWidth r
  have hg_lt : g < 2 ^ r := by omega
  have hW_pos : 1 ≤ W := by unfold W wordWidth; omega
  have hW_lt : W + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  have hfalse : tr.getD (falseWire base r) false = false :=
    eval_compiled_falseWire mode C hr hH hg_lt hx
  have htrue : tr.getD (trueWire base r) false = true :=
    eval_compiled_trueWire mode C hr hH hg_lt hx
  let Tbits : BitString W := fun b => tr.getD (stage2Wire mode base r b.val 0 9) false
  let Fbits : BitString W := fun b => tr.getD (stage2Wire mode base r b.val 1 9) false
  set Tval := (BitString.equivFin W Tbits : ℕ)
  set Fval := (BitString.equivFin W Fbits : ℕ)
  obtain ⟨hcntT, hcntF⟩ := eval_block_stage0_counts mode C hr hH hC_sz hC_fi hg hx
  have hT_eq : Tval = (Finset.univ.filter fun a : Fin line.op.arity =>
      tr.getD (mapWire mode n r H (line.wires a).toNat) false = true).card :=
    (eval_block_stage2_ripple mode C hr hH hg_lt hx 0 (by decide)).trans hcntT
  have hF_eq : Fval = (Finset.univ.filter fun a : Fin line.op.arity =>
      tr.getD (mapWire mode n r H (line.wires a).toNat) false = false).card :=
    (eval_block_stage2_ripple mode C hr hH hg_lt hx 1 (by decide)).trans hcntF
  have hT_lt : Tval < 2 ^ W := (BitString.equivFin W Tbits).isLt
  have hF_lt : Fval < 2 ^ W := (BitString.equivFin W Fbits).isLt
  have hTF_sum : Tval + Fval = line.op.arity := by
    rw [hT_eq, hF_eq]
    have hdisj : Disjoint
        (Finset.univ.filter fun a : Fin line.op.arity =>
          tr.getD (mapWire mode n r H (line.wires a).toNat) false = true)
        (Finset.univ.filter fun a : Fin line.op.arity =>
          tr.getD (mapWire mode n r H (line.wires a).toNat) false = false) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hunion :
        (Finset.univ.filter fun a : Fin line.op.arity =>
          tr.getD (mapWire mode n r H (line.wires a).toNat) false = true) ∪
        (Finset.univ.filter fun a : Fin line.op.arity =>
          tr.getD (mapWire mode n r H (line.wires a).toNat) false = false) = Finset.univ := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases tr.getD (mapWire mode n r H (line.wires a).toNat) false <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hget3 (step gloc : ℕ) (hs : step < 2 ^ r) (hg3 : gloc < 2 ^ mode.qPad) :=
    getElem?_compiled_stage3 mode (H := H) C hg_lt hs hg3
  have h3_idx (step gloc : ℕ) :
      n + (g * blockStride mode r + (stageOffset mode r 3 + (step * 2 ^ mode.qPad + gloc))) =
        stage3Wire mode base r step gloc := by
    unfold stage3Wire base; omega
  -- Stage 3 `anyT` (`gloc = 0`) and `anyF` (`gloc = 1`):
  have hany (side : ℕ) (hside : side < 2) (B : BitString W)
      (hB : ∀ k (hk : k < W), tr.getD (stage2Wire mode base r k side 9) false = B ⟨k, hk⟩) :
      ∀ k ≤ W,
        tr.getD (if k = 0 then falseWire base r else stage3Wire mode base r (k - 1) side) false =
          decide ((BitString.equivFin W B : ℕ) % 2 ^ k ≠ 0) := by
    intro k hk; induction k with
    | zero => simp only [↓reduceIte, pow_zero, Nat.mod_one, ne_eq, not_true_eq_false, decide_false,
        hfalse]
    | succ k ih =>
      have hk_lt : k < W := by omega
      have hget := hget3 k side (by omega) (by omega)
      unfold stage3Gate at hget; rw [ite_eq_left hk_lt] at hget
      have hev : tr.getD (stage3Wire mode base r k side) false =
          (tr.getD (stage2Wire mode base r k side 9) false ||
            tr.getD (if k = 0 then falseWire base r
              else stage3Wire mode base r (k - 1) side) false) := by
        rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;>
          simpa only [h3_idx] using getD_evalCode_or hwfD hx hget
      have hmod (v m : ℕ) : v % 2 ^ (m + 1) = v % 2 ^ m + (v.testBit m).toNat * 2 ^ m := by
        rw [Nat.mod_pow_succ, Nat.mul_comm, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ m) with h | h <;> simp [h]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hev, ih (by omega), hB k hk_lt, ← BitString.testBit_equivFin B ⟨k, hk_lt⟩, hmod _ k]
      cases (BitString.equivFin W B : ℕ).testBit k <;> simp
  have hanyT_W : tr.getD (stage3Wire mode base r (W - 1) 0) false = decide (Tval ≠ 0) := by
    have h := hany 0 (by decide) Tbits (fun _ _ => rfl) W le_rfl
    rw [ite_eq_right (by omega), Nat.mod_eq_of_lt hT_lt] at h; exact h
  have hanyF_W : tr.getD (stage3Wire mode base r (W - 1) 1) false = decide (Fval ≠ 0) := by
    have h := hany 1 (by decide) Fbits (fun _ _ => rfl) W le_rfl
    rw [ite_eq_right (by omega), Nat.mod_eq_of_lt hF_lt] at h; exact h
  have hge : ∀ k ≤ W,
      tr.getD (if k = 0 then trueWire base r else stage3Wire mode base r (k - 1) 6) false =
        decide (Fval % 2 ^ k ≤ Tval % 2 ^ k) := by
    intro k hk; induction k with
    | zero => simp only [↓reduceIte, pow_zero, Nat.mod_one, le_refl, decide_true, htrue]
    | succ k ih =>
      have hk_lt : k < W := by omega
      have hg3 (gl : ℕ) (hgl : gl < 2 ^ mode.qPad) := by
        have h := hget3 k gl (by omega) hgl; unfold stage3Gate at h; rwa [ite_eq_left hk_lt] at h
      have hev2 := by simpa only [h3_idx] using getD_evalCode_not hwfD hx (hg3 2 (by omega))
      have hev3 := by simpa only [h3_idx] using getD_evalCode_and hwfD hx (hg3 3 (by omega))
      have hev4 := by simpa only [h3_idx] using getD_evalCode_or hwfD hx (hg3 4 (by omega))
      have hev5 := by simpa only [h3_idx] using getD_evalCode_and hwfD hx (hg3 5 (by omega))
      have hev6 := by simpa only [h3_idx] using getD_evalCode_or hwfD hx (hg3 6 (by omega))
      have hmod (v m : ℕ) : v % 2 ^ (m + 1) = v % 2 ^ m + (v.testBit m).toNat * 2 ^ m := by
        rw [Nat.mod_pow_succ, Nat.mul_comm, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ m) with h | h <;> simp [h]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hev6, hev3, hev5, hev4, hev2, ih (by omega),
        show tr.getD (stage2Wire mode base r k 0 9) false = Tval.testBit k from
          (BitString.testBit_equivFin Tbits ⟨k, hk_lt⟩).symm,
        show tr.getD (stage2Wire mode base r k 1 9) false = Fval.testBit k from
          (BitString.testBit_equivFin Fbits ⟨k, hk_lt⟩).symm,
        hmod Fval k, hmod Tval k]
      have hfm : Fval % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have htm : Tval % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      cases Tval.testBit k <;> cases Fval.testBit k
      · simp
      · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_self,
          Bool.toNat_true, one_mul, Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
        exact (decide_eq_false (by omega)).symm
      · simp only [Bool.not_false, Bool.and_true, Bool.true_or, Bool.toNat_false, Nat.zero_mul,
          Nat.add_zero, Bool.toNat_true, one_mul]
        exact (decide_eq_true (by omega)).symm
      · simp only [Bool.not_true, Bool.and_false, Bool.or_false, Bool.true_and, Bool.false_or,
          Bool.toNat_true, one_mul, Nat.add_le_add_iff_right]
  have hge_W : tr.getD (stage3Wire mode base r (W - 1) 6) false = decide (Fval ≤ Tval) := by
    have h := hge W le_rfl
    rw [ite_eq_right (by omega), Nat.mod_eq_of_lt hF_lt, Nat.mod_eq_of_lt hT_lt] at h; exact h
  have hW_0 : tr.getD (stage3Wire mode base r W 0) false = !decide (Tval ≠ 0) := by
    have hget := hget3 W 0 (by omega) (by omega)
    unfold stage3Gate at hget; rw [ite_eq_right (lt_irrefl W), ite_eq_left rfl] at hget
    simpa only [h3_idx, base, W] using (getD_evalCode_not hwfD hx hget).trans
      (congrArg Bool.not (by simpa only [base, W] using hanyT_W))
  have hW_1 : tr.getD (stage3Wire mode base r W 1) false = !decide (Fval ≠ 0) := by
    have hget := hget3 W 1 (by omega) (by omega)
    unfold stage3Gate at hget; rw [ite_eq_right (lt_irrefl W), ite_eq_left rfl] at hget
    simpa only [h3_idx, base, W] using (getD_evalCode_not hwfD hx hget).trans
      (congrArg Bool.not (by simpa only [base, W] using hanyF_W))
  have hW_2 : tr.getD (stage3Wire mode base r W 2) false = modeTargetBool mode Tval Fval :=
    eval_stage3_W2 mode C hr hH hg_lt hx hanyT_W hge_W
  -- Stage 3 final selector `(W, 3)`:
  have hW_3 : tr.getD (stage3Wire mode base r W 3) false =
      mode.interp line.op fun a => tr.getD (mapWire mode n r H (line.wires a).toNat) false := by
    have hget := hget3 W 3 (by omega) (by omega)
    unfold stage3Gate at hget; rw [ite_eq_right (lt_irrefl W), ite_eq_left rfl] at hget
    have hev := getD_evalCode_and hwfD hx hget
    rw [h3_idx, Bool.and_self] at hev
    rw [hev]
    have hsk : sourceKind C g = (TC0GateKind.ofExtOp line.op).toNat := by
      unfold sourceKind; simp only [hg, ↓reduceDIte]; rfl
    rw [hsk]
    have haux (L : Line Unbounded.extSignature n C.size) (hL : L = line) :
        tr.getD (stage3RowWGate mode base r (TC0GateKind.ofExtOp L.op).toNat 3).2[0]! false =
          mode.interp L.op fun a => tr.getD (mapWire mode n r H (L.wires a).toNat) false := by
      rcases L with ⟨op, wires⟩
      have hT_op : Tval = (Finset.univ.filter fun a : Fin op.arity =>
          tr.getD (mapWire mode n r H (wires a).toNat) false = true).card := by
        rw [hT_eq, ← hL]
      have hF_op : Fval = (Finset.univ.filter fun a : Fin op.arity =>
          tr.getD (mapWire mode n r H (wires a).toNat) false = false).card := by
        rw [hF_eq, ← hL]
      have hTF_op : Tval + Fval = op.arity := by
        rw [← hL] at hTF_sum; exact hTF_sum
      dsimp only [W] at hW_0 hW_1 hanyT_W hW_2
      cases op with
      | ac op =>
        cases op with
        | not =>
          simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, stage3RowWGate,
            List.getElem!_cons_zero, hW_0, ExtGateMode.interp, Unbounded.extInterpretation,
            Unbounded.interpretation]
          have hT1 : Tval = (tr.getD (mapWire mode n r H (wires 0).toNat) false).toNat := by
            rw [hT_op]
            cases hb : tr.getD (mapWire mode n r H (wires 0).toNat) false
            · rw [Bool.toNat_false, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro a _; rw [Fin.eq_zero a, hb]; decide
            · rw [Bool.toNat_true, Finset.card_eq_one]
              refine ⟨0, ?_⟩
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              rw [Fin.eq_zero a, hb]; simp
          rw [hT1]
          cases tr.getD (mapWire mode n r H (wires 0).toNat) false <;> rfl
        | and m =>
          simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, stage3RowWGate,
            List.getElem!_cons_zero, hW_1, ExtGateMode.interp, Unbounded.extInterpretation,
            Unbounded.interpretation_and]
          rw [hF_op, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
            Finset.card_eq_zero, Finset.filter_eq_empty_iff, decide_eq_true_iff]
          constructor
          · intro h a
            simpa only [Bool.eq_false_iff, not_not] using h (Finset.mem_univ a)
          · intro h a _ hf
            have ha := h a; rw [ha] at hf; cases hf
        | or m =>
          simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, stage3RowWGate,
            List.getElem!_cons_zero, hanyT_W, ExtGateMode.interp, Unbounded.extInterpretation,
            Unbounded.interpretation_or]
          rw [hT_op, Bool.eq_iff_iff, decide_eq_true_iff, Finset.card_ne_zero, Finset.Nonempty,
            decide_eq_true_iff]
          constructor
          · rintro ⟨a, ha⟩; exact ⟨a, (Finset.mem_filter.mp ha).2⟩
          · rintro ⟨a, ha⟩; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
      | gate m =>
        simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, stage3RowWGate,
          List.getElem!_cons_zero, hW_2, ExtGateMode.interp, Unbounded.extInterpretation,
          ExtGateMode.gateFn]
        cases mode with
        | maj =>
          dsimp only [modeTargetBool]
          rw [Bool.eq_iff_iff, decide_eq_true_iff, majority, threshold, decide_eq_true_iff,
            BitString.weight, ← hT_op]
          have hm_eq : Tval + Fval = m := hTF_op
          omega
        | mod q =>
          dsimp only [modeTargetBool]
          rw [Bool.eq_iff_iff, decide_eq_true_iff, modGate, decide_eq_true_iff, ← hT_op]
    have hres := haux line rfl
    generalize (TC0GateKind.ofExtOp line.op).toNat = k at hres ⊢
    rcases k with _ | _ | _ | k <;> exact hres
  have hdelay : ∀ t ≤ H, tr.getD (stage4Wire mode base r t) false =
      tr.getD (stage3Wire mode base r W 3) false := by
    intro t ht; induction t with
    | zero =>
      have hget := getElem?_compileGates mode H C hg_lt
        (stageOffset_add_lt_blockStride mode (r := r) (st := 4) (sub := 0) (by decide) (by omega))
      rw [blockGate_stage4 mode _ _ hH (Nat.zero_le H), ite_eq_left rfl] at hget
      have hev := getD_evalCode_and hwfD hx hget
      rw [show n + (g * blockStride mode r + (stageOffset mode r 4 + 0)) = stage4Wire mode base r 0
        by unfold stage4Wire base; omega, Bool.and_self] at hev; exact hev
    | succ t ih =>
      have hget := getElem?_compileGates mode H C hg_lt
        (stageOffset_add_lt_blockStride mode (r := r) (st := 4) (sub := t + 1) (by decide)
          (lt_of_le_of_lt ht hH))
      rw [blockGate_stage4 mode _ _ hH ht, ite_eq_right (Nat.succ_ne_zero t),
        Nat.add_sub_cancel] at hget
      have hev := getD_evalCode_and hwfD hx hget
      rw [show n + (g * blockStride mode r + (stageOffset mode r 4 + (t + 1))) =
        stage4Wire mode base r (t + 1) by unfold stage4Wire base; omega, Bool.and_self] at hev
      exact hev.trans (ih (by omega))
  rw [show mapWire mode n r H (n + g) = stage4Wire mode base r H by
    unfold mapWire outOff stage4Wire base; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    omega, hdelay H le_rfl, hW_3]

/-- **Exact semantic correctness of `compiledCircuit`**: for any `Unbounded.extSignature` circuit
`C` with `n + C.size < 2 ^ r` and `C.FanInAtMost (2 ^ r - 1)` (`4 ≤ r`, `H < 2 ^ stageShift`),
`compiledCircuit` computes the exact same Boolean function as `C` under `mode.interp`. -/
theorem eval_compiledCircuit (mode : ExtGateMode) {n r H : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hC_sz : n + C.size < 2 ^ r) (hC_fi : C.FanInAtMost (2 ^ r - 1))
    (x : BitString n) :
    (compiledCircuit mode C hr hH (by omega)).eval interpretation x = C.eval mode.interp x := by
  set D := compiledCircuit mode C hr hH (by omega)
  have hgs : D.code.1 = compileGates mode n r H C :=
    congrArg Prod.fst (code_compiledCircuit mode C hr hH (by omega))
  have htr : ∀ w : Wire n C.size,
      (evalCode interpretation false (List.ofFn x) (compileGates mode n r H C)).getD
          (mapWire mode n r H w.toNat) false =
        C.program.trace mode.interp x w := by
    refine C.program.wire_induction (fun i => ?_) (fun g ih => ?_)
    · rw [Wire.toNat_input]
      unfold mapWire
      rw [ite_eq_left i.isLt, getD_evalCode_of_lt _ _ _ _ (by simp)]
      simp [Program.trace]
    · rw [Wire.toNat_gate, eval_block_stage3_stage4 mode C hr hH hC_sz hC_fi g.isLt
        (List.length_ofFn (f := x)), C.program.trace_gate]
      congr 1 with a : 1
      exact ih a
  funext j
  rw [Subsingleton.elim j 0, Circuit.eval_eq_getD D interpretation false x 0, hgs,
    outputs_compiledCircuit, htr (C.outputs 0), Circuit.eval, Program.trace]
  rfl

/-! ### Part 6: Depth bound for `compiledCircuit` -/

/-- Uniform multiplicative depth factor per source gate layer. -/
@[expose] def blockDepth (mode : ExtGateMode) (r H : ℕ) : ℕ :=
  match mode with
  | .mod (q' + 2) => 30 * r + (2 * r + 1) * (q' + 6) + H + 25
  | _ => 40 * r + H + 25

private theorem depth_stage3_mod_ge2 {mode : ExtGateMode} {q' n r H g D_in : ℕ}
    (hmode : mode = .mod (q' + 2))
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hg_lt : g < 2 ^ r)
    (hsum_d : ∀ b < wordWidth r,
      (wireDepthsCode n (compileGates mode n r H C)).getD
        (stage2Wire mode (n + g * blockStride mode r) r b 0 9) 0 ≤
        D_in + 30 * r + 10) :
    let gs := compileGates mode n r H C
    let base := n + g * blockStride mode r
    (wireDepthsCode n gs).getD (stage3Wire mode base r (wordWidth r) 2) 0 ≤
      D_in + 30 * r + 12 + wordWidth r * (q' + 6) + 1 := by
  intro gs base
  set q := q' + 2
  set W := wordWidth r
  have hwfD : Program.IsCodeFrom signature n 0 gs := isCodeFrom_compileGates mode C hr hH
  have hW_lt : W + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hqb : 8 + 4 * q * q < 2 ^ mode.qPad := hmode ▸ ExtGateMode.mod_gloc_bound q
  have hfalse_d : (wireDepthsCode n gs).getD (falseWire base r) 0 = 1 :=
    depth_compiled_falseWire mode C hr hH hg_lt
  have htrue_d : (wireDepthsCode n gs).getD (trueWire base r) 0 = 1 :=
    depth_compiled_trueWire mode C hr hH hg_lt
  have hget3 (step gloc : ℕ) (hs : step < 2 ^ r) (hg3 : gloc < 2 ^ mode.qPad) :=
    getElem?_compiled_stage3 mode (H := H) C hg_lt hs hg3
  have h3_idx (step gloc : ℕ) :
      n + (g * blockStride mode r + (stageOffset mode r 3 + (step * 2 ^ mode.qPad + gloc))) =
        stage3Wire mode base r step gloc := by unfold stage3Wire base; omega
  have hdfa_d : ∀ t ≤ W, ∀ s < q,
      (wireDepthsCode n gs).getD (modPrevWire mode base r q t s) 0 ≤
        D_in + 30 * r + 12 + t * (q + 4) := by
    intro t ht
    induction t with
    | zero =>
      intro s _; unfold modPrevWire; rw [ite_eq_left rfl]
      split_ifs <;> omega
    | succ t iht =>
      intro s hs
      have ht_lt : t < W := by omega
      have hnot_d : (wireDepthsCode n gs).getD (stage3Wire mode base r t 7) 0 ≤
          D_in + 30 * r + 11 := by
        have hg7 := hget3 t 7 (by omega) (by omega)
        unfold stage3Gate at hg7; rw [ite_eq_left ht_lt, stage3BodyGate_mod_seven hmode] at hg7
        have hd := getD_wireDepthsCode_not hwfD hg7; rw [h3_idx] at hd
        have hs2 := hsum_d (W - 1 - t) (by omega)
        dsimp only [gs, base, W] at hd hs2 ⊢; omega
      have hacc_d : ∀ k ≤ q,
          (wireDepthsCode n gs).getD (if k = 0 then falseWire base r
            else stage3Wire mode base r t (8 + 4 * (s * q + (k - 1)) + 3)) 0 ≤
            D_in + 30 * r + 12 + t * (q + 4) + 3 + k := by
        intro k hk
        induction k with
        | zero => simp only [↓reduceIte, hfalse_d, Nat.add_zero]; omega
        | succ u ihu =>
          have hu_lt : u < q := by omega
          set su := s * q + u
          have hsu_lt : su < q * q := by
            have hmul := Nat.mul_le_mul_right q hs
            rw [Nat.succ_mul] at hmul; omega
          have hsub_get (c : ℕ) (hc : c < 4) :
              gs[g * blockStride mode r + (stageOffset mode r 3 +
                  (t * 2 ^ mode.qPad + (8 + 4 * su + c)))]? =
                some (modSubGate mode base r q t s u su c) := by
            have h4q : 4 * (q * q) = 4 * q * q := by ring
            have hgl : 8 + 4 * su + c < 2 ^ mode.qPad := by omega
            have hgm := hget3 t (8 + 4 * su + c) (by omega) hgl
            unfold stage3Gate at hgm; rw [ite_eq_left ht_lt] at hgm
            rw [stage3BodyGate_mod_sub hmode base r t s u c hs hu_lt hc] at hgm
            exact hgm
          have hpu := iht (by omega) u hu_lt
          have hc0 : (wireDepthsCode n gs).getD (stage3Wire mode base r t (8 + 4 * su)) 0 ≤
              D_in + 30 * r + 12 + t * (q + 4) + 1 := by
            have hg0 := hsub_get 0 (by decide)
            dsimp only [modSubGate] at hg0
            by_cases hm0 : 2 * u % q = s
            · rw [ite_eq_left hm0] at hg0
              have hd := getD_wireDepthsCode_and hwfD hg0
              rw [h3_idx, Nat.add_zero] at hd; omega
            · rw [ite_eq_right hm0] at hg0
              have hd := getD_wireDepthsCode_const hwfD hg0
              rw [h3_idx, Nat.add_zero] at hd; omega
          have hc1 : (wireDepthsCode n gs).getD (stage3Wire mode base r t (8 + 4 * su) + 1) 0 ≤
              D_in + 30 * r + 12 + t * (q + 4) + 1 := by
            have hg1 := hsub_get 1 (by decide)
            dsimp only [modSubGate] at hg1
            have hidx1 : n + (g * blockStride mode r + (stageOffset mode r 3 +
                (t * 2 ^ mode.qPad + (8 + 4 * su + 1)))) =
                stage3Wire mode base r t (8 + 4 * su) + 1 := by unfold stage3Wire base; omega
            by_cases hm1 : (2 * u + 1) % q = s
            · rw [ite_eq_left hm1] at hg1
              have hd := getD_wireDepthsCode_and hwfD hg1; rw [hidx1] at hd
              have hs2 := hsum_d (W - 1 - t) (by omega)
              dsimp only [gs, base, W, q] at hd hs2 hpu ⊢; omega
            · rw [ite_eq_right hm1] at hg1
              have hd := getD_wireDepthsCode_const hwfD hg1; rw [hidx1] at hd; omega
          have hc2 : (wireDepthsCode n gs).getD (stage3Wire mode base r t (8 + 4 * su) + 2) 0 ≤
              D_in + 30 * r + 12 + t * (q + 4) + 2 := by
            have hg2 := hsub_get 2 (by decide)
            dsimp only [modSubGate] at hg2
            have hidx2 : n + (g * blockStride mode r + (stageOffset mode r 3 +
                (t * 2 ^ mode.qPad + (8 + 4 * su + 2)))) =
                stage3Wire mode base r t (8 + 4 * su) + 2 := by unfold stage3Wire base; omega
            have hd := getD_wireDepthsCode_or hwfD hg2; rw [hidx2] at hd; omega
          have hc3 : (wireDepthsCode n gs).getD (stage3Wire mode base r t (8 + 4 * su + 3)) 0 ≤
              D_in + 30 * r + 12 + t * (q + 4) + 3 + (u + 1) := by
            have hg3 := hsub_get 3 (by decide)
            dsimp only [modSubGate] at hg3
            have hd := getD_wireDepthsCode_or hwfD hg3; rw [h3_idx] at hd
            have hp := ihu (by omega); omega
          simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using hc3
      have hfin := hacc_d q le_rfl
      rw [ite_eq_right (by omega)] at hfin
      unfold modPrevWire
      rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel,
        show (t + 1) * (q + 4) = t * (q + 4) + (q + 4) by ring]
      omega
  have h0 := hdfa_d W le_rfl 0 (by omega)
  unfold modPrevWire at h0
  rw [ite_eq_right (by unfold W wordWidth; omega), Nat.zero_mul, Nat.zero_add] at h0
  have hget := hget3 W 2 (by omega) (by omega)
  unfold stage3Gate at hget
  rw [ite_eq_right (lt_irrefl W), ite_eq_left rfl, stage3RowWGate_two_mod_ge2 hmode] at hget
  have hd := getD_wireDepthsCode_not hwfD hget; rw [h3_idx] at hd
  change (wireDepthsCode n gs).getD (stage3Wire mode base r W 2) 0 =
    (wireDepthsCode n gs).getD (stage3Wire mode base r (W - 1) (8 + 4 * (q - 1) + 3)) 0 + 1 at hd
  have hq6 : q + 4 = q' + 6 := by omega
  rw [hq6] at h0
  omega

private def stage3W2Depth : ExtGateMode → ℕ → ℕ → ℕ
  | .mod (q' + 2), D_in, r => D_in + 30 * r + 12 + wordWidth r * (q' + 6) + 1
  | _, D_in, r => D_in + 30 * r + 12 + 4 * wordWidth r + 1

private theorem blockDepth_sub_ge_stage3W2 (mode : ExtGateMode) (D_in r H sel : ℕ)
    (hsel : sel ≤ D_in + 30 * r + 10 + wordWidth r + 1 ∨
      sel ≤ stage3W2Depth mode D_in r) :
    sel + 1 ≤ D_in + blockDepth mode r H - (H + 1) := by
  have hW_eq : wordWidth r = 2 * r + 1 := rfl
  match mode with
  | .maj | .mod 0 | .mod 1 =>
    dsimp only [blockDepth, stage3W2Depth] at *; rcases hsel with h | h <;> omega
  | .mod (q' + 2) =>
    dsimp only [blockDepth, stage3W2Depth] at *
    have hW6 : wordWidth r ≤ wordWidth r * (q' + 6) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hW_eq] at hsel hW6; rcases hsel with h | h <;> omega

private theorem add_one_le_blockDepth (mode : ExtGateMode) (r H : ℕ) :
    H + 1 ≤ blockDepth mode r H := by
  match mode with
  | .maj | .mod 0 | .mod 1 | .mod (_ + 2) => dsimp only [blockDepth]; omega

private theorem depth_stage3_W2 (mode : ExtGateMode) {n r H g D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hg_lt : g < 2 ^ r)
    (hsum_d : ∀ b < wordWidth r,
      (wireDepthsCode n (compileGates mode n r H C)).getD
        (stage2Wire mode (n + g * blockStride mode r) r b 0 9) 0 ≤ D_in + 30 * r + 10)
    (hanyT_W : (wireDepthsCode n (compileGates mode n r H C)).getD
      (stage3Wire mode (n + g * blockStride mode r) r (wordWidth r - 1) 0) 0 ≤
      D_in + 30 * r + 10 + wordWidth r)
    (hge_W : (wireDepthsCode n (compileGates mode n r H C)).getD
      (stage3Wire mode (n + g * blockStride mode r) r (wordWidth r - 1) 6) 0 ≤
      D_in + 30 * r + 12 + 4 * wordWidth r) :
    (wireDepthsCode n (compileGates mode n r H C)).getD
      (stage3Wire mode (n + g * blockStride mode r) r (wordWidth r) 2) 0 ≤
      stage3W2Depth mode D_in r := by
  have hwfD := isCodeFrom_compileGates mode C hr hH
  have hW_lt : wordWidth r + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  have hget := getElem?_compileGates mode H C hg_lt
    (stageOffset_add_lt_blockStride mode (r := r) (st := 3) (by decide)
      (stage3_sub_lt mode r (by omega : wordWidth r < 2 ^ r) (gloc := 2) (by omega)))
  rw [blockGate_stage3 mode _ _ (by omega : wordWidth r < 2 ^ r) (by omega)] at hget
  unfold stage3Gate at hget; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hget
  have hidx : n + (g * blockStride mode r + (stageOffset mode r 3 +
      (wordWidth r * 2 ^ mode.qPad + 2))) =
      stage3Wire mode (n + g * blockStride mode r) r (wordWidth r) 2 := by
    unfold stage3Wire; omega
  rcases extGateMode_cases mode with hmode | hmode | hmode | ⟨q', hmode⟩
  · rw [stage3RowWGate_two_maj hmode] at hget
    have hd := getD_wireDepthsCode_or hwfD hget; rw [hidx] at hd
    rw [show stage3W2Depth mode D_in r = D_in + 30 * r + 12 + 4 * wordWidth r + 1 by
      rw [hmode]; rfl]; omega
  · rw [stage3RowWGate_two_mod0 hmode] at hget
    have hd := getD_wireDepthsCode_or hwfD hget; rw [hidx] at hd
    rw [show stage3W2Depth mode D_in r = D_in + 30 * r + 12 + 4 * wordWidth r + 1 by
      rw [hmode]; rfl]; omega
  · rw [stage3RowWGate_two_mod1 hmode] at hget
    have hd := getD_wireDepthsCode_const hwfD hget; rw [hidx] at hd
    rw [show stage3W2Depth mode D_in r = D_in + 30 * r + 12 + 4 * wordWidth r + 1 by
      rw [hmode]; rfl]; omega
  · rw [show stage3W2Depth mode D_in r = D_in + 30 * r + 12 + wordWidth r * (q' + 6) + 1 by
      rw [hmode]; rfl]
    exact depth_stage3_mod_ge2 hmode C hr hH hg_lt hsum_d

private theorem depth_block_le (mode : ExtGateMode) {n r H g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r)
    (hC_sz : n + C.size < 2 ^ r) (hg : g < C.size) {D_in : ℕ}
    (hchild : ∀ a : Fin (C.program.lines ⟨g, hg⟩).op.arity,
      (wireDepthsCode n (compileGates mode n r H C)).getD
        (mapWire mode n r H ((C.program.lines ⟨g, hg⟩).wires a).toNat) 0 ≤ D_in) :
    (wireDepthsCode n (compileGates mode n r H C)).getD (mapWire mode n r H (n + g)) 0 ≤
      D_in + blockDepth mode r H := by
  set gs := compileGates mode n r H C
  let wd := wireDepthsCode n gs
  set base := n + g * blockStride mode r
  set P := 2 ^ (2 * r)
  set W := wordWidth r
  have hwfD : Program.IsCodeFrom signature n 0 gs := isCodeFrom_compileGates mode C hr hH
  have hg_lt : g < 2 ^ r := by omega
  have hW_lt : W + 1 < 2 ^ r := wordWidth_add_one_lt_two_pow hr
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  have hfalse_d : wd.getD (falseWire base r) 0 = 1 :=
    depth_compiled_falseWire mode C hr hH hg_lt
  have htrue_d : wd.getD (trueWire base r) 0 = 1 :=
    depth_compiled_trueWire mode C hr hH hg_lt
  -- Stage 0 leaf depths: ≤ D_in + 1.
  have hleaf_d (side idx : ℕ) (hside : side < 2) (hidx : idx < 2 ^ (2 * r)) :
      wd.getD (leafWire base r side idx) 0 ≤ D_in + 1 := by
    set j := idx / 2 ^ r
    set v := idx % 2 ^ r
    have hv : v < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
    have hj : j < 2 ^ r := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr (by
      rwa [← Nat.pow_add, show r + r = 2 * r by omega])
    have hidx_eq : idx = j * 2 ^ r + v := (Nat.div_add_mod' idx (2 ^ r)).symm
    have hloc : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < blockStride mode r := by
      have hsub : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < 2 ^ stageShift mode r := by
        have hst0 := stage0_true_lt mode r
        have h2p : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < 2 ^ (2 * r + 1) := by
          rw [pow_succ']
          rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl
          · simp only [Nat.zero_mul, Nat.zero_add]; omega
          · simp only [Nat.one_mul]; omega
        omega
      simpa [stageOffset] using stageOffset_add_lt_blockStride mode (r := r) (st := 0)
        (by decide) hsub
    have hget := getElem?_compileGates mode H C hg_lt hloc
    rw [blockGate_stage0_leaf mode n r H g side j v _ _ hside hj hv] at hget
    have hwire : n + (g * blockStride mode r + (side * 2 ^ (2 * r) + (j * 2 ^ r + v))) =
        leafWire base r side idx := by unfold leafWire base; rw [hidx_eq]; omega
    by_cases he : sourceHasEdge C g j v = true
    · have hv_le : wd.getD (mapWire mode n r H v) 0 ≤ D_in := by
        unfold sourceHasEdge at he
        rw [dite_eq_left hg] at he
        dsimp only at he
        split_ifs at he with hja
        · rw [decide_eq_true_eq] at he; rw [← he]; exact hchild ⟨j, hja⟩
      rw [ite_eq_left he] at hget
      by_cases hs0 : side = 0
      · rw [ite_eq_left hs0] at hget
        have h := getD_wireDepthsCode_and hwfD hget
        rw [hwire] at h; dsimp only [wd] at hv_le ⊢; omega
      · rw [ite_eq_right hs0] at hget
        have h := getD_wireDepthsCode_not hwfD hget
        rw [hwire] at h; dsimp only [wd] at hv_le ⊢; omega
    · rw [ite_eq_right he] at hget
      have h := getD_wireDepthsCode_const hwfD hget
      rw [hwire] at h; dsimp only [wd]; omega
  -- Stage 1 CSA depths: ≤ D_in + 1 + 12 * lvl.
  have hcsa_d (side : ℕ) (hside : side < 2) :
      ∀ lvl ≤ 2 * r, ∀ q < 2 ^ (2 * r - lvl), ∀ word < 2, ∀ b < W,
        wd.getD (csaNodeWire mode base r side (revHeapNode (2 * r) lvl q) word b) 0 ≤
          D_in + 1 + 12 * lvl := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq word _ b _
      have hqP : q < 2 ^ (2 * r) := by simpa only [Nat.sub_zero] using hq
      rw [revHeapNode_zero]
      unfold csaNodeWire
      rw [ite_eq_left hqP]
      split_ifs
      · simpa using hleaf_d side q hside hqP
      · omega
    | succ lvl ih =>
      intro q hq word hword b hb
      set node := revHeapNode (2 * r) (lvl + 1) q
      have hge : 2 ^ (2 * r) ≤ node := revHeapNode_succ_ge hlvl
      set k := node - 2 ^ (2 * r)
      have hk_lt : k < 2 ^ (2 * r) - 1 := revHeapNode_succ_sub_lt hlvl hq
      have h2k : 2 * k = revHeapNode (2 * r) lvl (2 * q) := two_mul_revHeapNode_succ_sub hlvl
      have h2k1 : 2 * k + 1 = revHeapNode (2 * r) lvl (2 * q + 1) := by
        rw [h2k, revHeapNode_add_one]
      have hq2 : 2 * q + 1 < 2 ^ (2 * r - lvl) := by
        have he : 2 * r - lvl = 2 * r - (lvl + 1) + 1 := by omega
        rw [he, pow_succ']; omega
      have hlay0 (j : ℕ) (hj : j < W) :
          wd.getD (stage1Wire mode base r k side j 9) 0 ≤ D_in + 1 + 12 * lvl + 6 ∧
          wd.getD (stage1Wire mode base r k side j 14) 0 ≤ D_in + 1 + 12 * lvl + 3 := by
        have hfa := depth_fullAdderGate hwfD (baseA := stage1Wire mode base r k side j 0)
          (by unfold stage1Wire base; omega)
          (getElem?_compiled_stage1_fa0 mode C hr hg_lt hk_lt hside hj)
        rw [show stage1Wire mode base r k side j 0 + 9 = stage1Wire mode base r k side j 9
            by unfold stage1Wire; omega,
          show stage1Wire mode base r k side j 0 + 14 = stage1Wire mode base r k side j 14
            by unfold stage1Wire; omega] at hfa
        have ha := ih (by omega) (2 * q) (by omega) 0 (by decide) j hj
        have hb1 := ih (by omega) (2 * q) (by omega) 1 (by decide) j hj
        have hc := ih (by omega) (2 * q + 1) hq2 0 (by decide) j hj
        rw [← h2k] at ha hb1; rw [← h2k1] at hc
        dsimp only [wd, base] at ha hb1 hc hfa ⊢; omega
      have hlay1 (j : ℕ) (hj : j < W) :
          wd.getD (stage1Wire mode base r k side j 24) 0 ≤ D_in + 1 + 12 * (lvl + 1) ∧
          wd.getD (stage1Wire mode base r k side j 29) 0 ≤ D_in + 1 + 12 * (lvl + 1) := by
        have hfa := depth_fullAdderGate hwfD (baseA := stage1Wire mode base r k side j 15)
          (by unfold stage1Wire base; omega)
          (getElem?_compiled_stage1_fa1 mode C hr hg_lt hk_lt hside hj)
        rw [show stage1Wire mode base r k side j 15 + 9 = stage1Wire mode base r k side j 24
            by unfold stage1Wire; omega,
          show stage1Wire mode base r k side j 15 + 14 = stage1Wire mode base r k side j 29
            by unfold stage1Wire; omega] at hfa
        have ha := (hlay0 j hj).1
        have hb1 : wd.getD (if j = 0 then falseWire base r
            else stage1Wire mode base r k side (j - 1) 14) 0 ≤ D_in + 1 + 12 * lvl + 6 := by
          split_ifs with hj0
          · omega
          · have := (hlay0 (j - 1) (by omega)).2; omega
        have hc := ih (by omega) (2 * q + 1) hq2 1 (by decide) j hj
        rw [← h2k1] at hc; dsimp only [wd, base] at ha hb1 hc hfa ⊢; omega
      unfold csaNodeWire
      rw [ite_eq_right (Nat.not_lt.mpr hge)]
      dsimp only
      split_ifs with hw0 hb0
      · exact (hlay1 b hb).1
      · dsimp only [wd] at hfalse_d ⊢; omega
      · exact (hlay1 (b - 1) (by omega)).2
  -- Stage 2 ripple-adder depths: `sum[b] ≤ D_in + 30 * r + 10`.
  have hsum_d (side : ℕ) (hside : side < 2) (b : ℕ) (hb : b < W) :
      wd.getD (stage2Wire mode base r b side 9) 0 ≤ D_in + 30 * r + 10 := by
    have hP2 : 2 ≤ 2 ^ (2 * r) := by
      simpa only [pow_one] using Nat.pow_le_pow_right two_pos (show 1 ≤ 2 * r by omega)
    have hrootA (j : ℕ) (hj : j < W) :
        wd.getD (stage1Wire mode base r (2 ^ (2 * r) - 2) side j 24) 0 ≤ D_in + 1 + 24 * r := by
      have h := hcsa_d side hside (2 * r) le_rfl 0 (by simp) 0 (by decide) j hj
      rw [revHeapNode_top (by omega)] at h
      unfold csaNodeWire at h
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left rfl] at h
      omega
    have hrootB (j : ℕ) (hj : j < W) :
        wd.getD (if j = 0 then falseWire base r
          else stage1Wire mode base r (2 ^ (2 * r) - 2) side (j - 1) 29) 0 ≤ D_in + 1 + 24 * r := by
      have h := hcsa_d side hside (2 * r) le_rfl 0 (by simp) 1 (by decide) j hj
      rw [revHeapNode_top (by omega)] at h
      unfold csaNodeWire at h
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_right one_ne_zero] at h
      omega
    have hrip_c : ∀ k ≤ W,
        wd.getD (if k = 0 then falseWire base r else stage2Wire mode base r (k - 1) side 14) 0 ≤
          D_in + 1 + 24 * r + 3 * k := by
      intro k hk
      induction k with
      | zero => simp only [↓reduceIte, hfalse_d, Nat.mul_zero, Nat.add_zero]; omega
      | succ k ih =>
        have hk_lt : k < W := by omega
        have hfa := depth_fullAdderGate hwfD (baseA := stage2Wire mode base r k side 0)
          (by unfold stage2Wire base; omega)
          (getElem?_compiled_stage2_fa mode C hr hg_lt hside hk_lt)
        rw [show stage2Wire mode base r k side 0 + 9 = stage2Wire mode base r k side 9
            by unfold stage2Wire; omega,
          show stage2Wire mode base r k side 0 + 14 = stage2Wire mode base r k side 14
            by unfold stage2Wire; omega] at hfa
        have hA := hrootA k hk_lt; have hB := hrootB k hk_lt; have hC := ih (by omega)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        dsimp only [wd, base] at hA hB hC hfa ⊢; omega
    have hfa := depth_fullAdderGate hwfD (baseA := stage2Wire mode base r b side 0)
      (by unfold stage2Wire base; omega)
      (getElem?_compiled_stage2_fa mode C hr hg_lt hside hb)
    rw [show stage2Wire mode base r b side 0 + 9 = stage2Wire mode base r b side 9
      by unfold stage2Wire; omega] at hfa
    have hA := hrootA b hb; have hB := hrootB b hb; have hC := hrip_c b (by omega)
    have hW_eq : W = 2 * r + 1 := rfl
    dsimp only [wd, base] at hA hB hC hfa ⊢; omega
  -- Stage 3 depths:
  have hget3 (step gloc : ℕ) (hs : step < 2 ^ r) (hg3 : gloc < 2 ^ mode.qPad) :=
    getElem?_compiled_stage3 mode (H := H) C hg_lt hs hg3
  have h3_idx (step gloc : ℕ) :
      n + (g * blockStride mode r + (stageOffset mode r 3 + (step * 2 ^ mode.qPad + gloc))) =
        stage3Wire mode base r step gloc := by unfold stage3Wire base; omega
  have hany_d (side : ℕ) (hside : side < 2) : ∀ k ≤ W,
      wd.getD (if k = 0 then falseWire base r else stage3Wire mode base r (k - 1) side) 0 ≤
        D_in + 30 * r + 10 + k := by
    intro k hk; induction k with
    | zero => simp only [↓reduceIte, hfalse_d, Nat.add_zero]; omega
    | succ k ih =>
      have hk_lt : k < W := by omega
      have hget := hget3 k side (by omega) (by omega)
      unfold stage3Gate at hget; rw [ite_eq_left hk_lt] at hget
      have hd : wd.getD (stage3Wire mode base r k side) 0 =
          max (wd.getD (stage2Wire mode base r k side 9) 0)
            (wd.getD (if k = 0 then falseWire base r
              else stage3Wire mode base r (k - 1) side) 0) + 1 := by
        rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;>
          simpa only [h3_idx] using getD_wireDepthsCode_or hwfD hget
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hS := hsum_d side hside k hk_lt; have hp := ih (by omega)
      dsimp only [wd] at hS hp hd ⊢; omega
  have hanyT_d := hany_d 0 (by decide)
  have hanyF_d := hany_d 1 (by decide)
  have hge_d : ∀ k ≤ W,
      wd.getD (if k = 0 then trueWire base r else stage3Wire mode base r (k - 1) 6) 0 ≤
        D_in + 30 * r + 12 + 4 * k := by
    intro k hk; induction k with
    | zero => simp only [↓reduceIte, htrue_d, Nat.mul_zero, Nat.add_zero]; omega
    | succ k ih =>
      have hk_lt : k < W := by omega
      have hg3 (gl : ℕ) (hgl : gl < 2 ^ mode.qPad) := by
        have h := hget3 k gl (by omega) hgl; unfold stage3Gate at h; rwa [ite_eq_left hk_lt] at h
      have h2 := by simpa only [h3_idx] using getD_wireDepthsCode_not hwfD (hg3 2 (by omega))
      have h3 := by simpa only [h3_idx] using getD_wireDepthsCode_and hwfD (hg3 3 (by omega))
      have h4 := by simpa only [h3_idx] using getD_wireDepthsCode_or hwfD (hg3 4 (by omega))
      have h5 := by simpa only [h3_idx] using getD_wireDepthsCode_and hwfD (hg3 5 (by omega))
      have h6 := by simpa only [h3_idx] using getD_wireDepthsCode_or hwfD (hg3 6 (by omega))
      have hT := hsum_d 0 (by decide) k hk_lt; have hF := hsum_d 1 (by decide) k hk_lt
      have hp := ih (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      dsimp only [wd, base] at hT hF hp h2 h3 h4 h5 h6 ⊢; omega
  have hW_0_d : wd.getD (stage3Wire mode base r W 0) 0 ≤ D_in + 30 * r + 10 + W + 1 := by
    have hget := hget3 W 0 (by omega) (by omega)
    unfold stage3Gate at hget; rw [ite_eq_right (lt_irrefl W), ite_eq_left rfl] at hget
    have hd := getD_wireDepthsCode_not hwfD hget; rw [h3_idx] at hd
    have h1 := hanyT_d W le_rfl; rw [ite_eq_right (by unfold W wordWidth; omega)] at h1
    dsimp only [wd, base, W] at hd h1 ⊢; omega
  have hW_1_d : wd.getD (stage3Wire mode base r W 1) 0 ≤ D_in + 30 * r + 10 + W + 1 := by
    have hget := hget3 W 1 (by omega) (by omega)
    unfold stage3Gate at hget; rw [ite_eq_right (lt_irrefl W), ite_eq_left rfl] at hget
    have hd := getD_wireDepthsCode_not hwfD hget; rw [h3_idx] at hd
    have h1 := hanyF_d W le_rfl; rw [ite_eq_right (by unfold W wordWidth; omega)] at h1
    dsimp only [wd, base, W] at hd h1 ⊢; omega
  have hW_2_d : wd.getD (stage3Wire mode base r W 2) 0 ≤ stage3W2Depth mode D_in r := by
    have hT_W := hanyT_d W le_rfl; rw [ite_eq_right (by unfold W wordWidth; omega)] at hT_W
    have hge_W := hge_d W le_rfl; rw [ite_eq_right (by unfold W wordWidth; omega)] at hge_W
    exact depth_stage3_W2 mode C hr hH hg_lt (fun b hb => hsum_d 0 (by decide) b hb) hT_W hge_W
  have hW_3_d : wd.getD (stage3Wire mode base r W 3) 0 ≤
      D_in + blockDepth mode r H - (H + 1) := by
    have hget := hget3 W 3 (by omega) (by omega)
    unfold stage3Gate at hget; rw [ite_eq_right (lt_irrefl W), ite_eq_left rfl] at hget
    have hd := getD_wireDepthsCode_and hwfD hget; rw [h3_idx, max_self] at hd
    have hT := hanyT_d W le_rfl; rw [ite_eq_right (by unfold W wordWidth; omega)] at hT
    dsimp only [wd]; rw [hd]
    match sourceKind C g with
    | 0 => exact blockDepth_sub_ge_stage3W2 mode D_in r H _ (Or.inl hW_0_d)
    | 1 => exact blockDepth_sub_ge_stage3W2 mode D_in r H _ (Or.inl hW_1_d)
    | 2 => exact blockDepth_sub_ge_stage3W2 mode D_in r H _ (Or.inl (le_trans hT (by omega)))
    | _ + 3 => exact blockDepth_sub_ge_stage3W2 mode D_in r H _ (Or.inr hW_2_d)
  have hdelay_d : ∀ t ≤ H, wd.getD (stage4Wire mode base r t) 0 ≤
      wd.getD (stage3Wire mode base r W 3) 0 + (t + 1) := by
    intro t ht; induction t with
    | zero =>
      have hget := getElem?_compileGates mode H C hg_lt
        (stageOffset_add_lt_blockStride mode (r := r) (st := 4) (sub := 0) (by decide) (by omega))
      rw [blockGate_stage4 mode _ _ hH (Nat.zero_le H), ite_eq_left rfl] at hget
      have hd := getD_wireDepthsCode_and hwfD hget
      rw [show n + (g * blockStride mode r + (stageOffset mode r 4 + 0)) = stage4Wire mode base r 0
        by unfold stage4Wire base; omega, max_self] at hd; dsimp only [wd, base, W] at hd ⊢; omega
    | succ t ih =>
      have hget := getElem?_compileGates mode H C hg_lt
        (stageOffset_add_lt_blockStride mode (r := r) (st := 4) (sub := t + 1) (by decide)
          (lt_of_le_of_lt ht hH))
      rw [blockGate_stage4 mode _ _ hH ht, ite_eq_right (Nat.succ_ne_zero t),
        Nat.add_sub_cancel] at hget
      have hd := getD_wireDepthsCode_and hwfD hget
      rw [show n + (g * blockStride mode r + (stageOffset mode r 4 + (t + 1))) =
        stage4Wire mode base r (t + 1) by unfold stage4Wire base; omega, max_self] at hd
      have hp := ih (by omega); dsimp only [wd, base, W] at hd hp ⊢; omega
  rw [show mapWire mode n r H (n + g) = stage4Wire mode base r H by
    unfold mapWire outOff stage4Wire base; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    omega]
  have hfin := hdelay_d H le_rfl; have := add_one_le_blockDepth mode r H
  dsimp only [wd] at hfin hW_3_d; omega

/-- **Multiplicative depth bound for `compiledCircuit`**:
`(compiledCircuit mode C ...).depth ≤ blockDepth mode r H * C.depth`. -/
theorem depth_compiledCircuit_le (mode : ExtGateMode) {n r H : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hr : 4 ≤ r) (hH : H < 2 ^ stageShift mode r) (hC_sz : n + C.size < 2 ^ r) :
    (compiledCircuit mode C hr hH (by omega)).depth ≤ blockDepth mode r H * C.depth := by
  set D := compiledCircuit mode C hr hH (by omega)
  rw [← depthCode_code, code_compiledCircuit]
  simp only [depthCode, List.foldl_cons, List.foldl_nil, Nat.zero_max]
  set gs := compileGates mode n r H C; let wd := wireDepthsCode n gs
  have hwire : ∀ w : Wire n C.size,
      wd.getD (mapWire mode n r H w.toNat) 0 ≤ blockDepth mode r H * C.program.wireDepths w := by
    refine C.program.wire_induction (fun i => ?_) (fun g ih => ?_)
    · rw [Wire.toNat_input, Program.wireDepths_input, Nat.mul_zero]
      unfold mapWire wd wireDepthsCode
      rw [ite_eq_left i.isLt, getD_evalCode_of_lt _ _ _ _ (by simp [i.isLt])]; simp
    · rw [Wire.toNat_gate]
      change wd.getD (mapWire mode n r H (n + g.val)) 0 ≤ blockDepth mode r H * C.program.depths g
      have hchild : ∀ a : Fin (C.program.lines g).op.arity,
          wd.getD (mapWire mode n r H ((C.program.lines g).wires a).toNat) 0 ≤
            blockDepth mode r H * (C.program.depths g - 1) := fun a =>
        (ih a).trans (Nat.mul_le_mul_left _ (by have := C.program.wireDepths_lines_lt g a; omega))
      exact (depth_block_le mode C hr hH hC_sz g.isLt hchild).trans_eq
        (by rw [← Nat.mul_add_one, Nat.sub_add_cancel (C.program.depths_pos g)])
  refine (hwire (C.outputs 0)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← Circuit.depthWith_one, Circuit.depthWith_eq_sup]
  simpa only [Program.wireDepthsWith_one] using
    Finset.le_sup (f := fun j => Program.wireDepthsWith 1 C.program (C.outputs j))
      (Finset.mem_univ (0 : Fin 1))

end Cslib.Circuits.Boolean.DLOGTIMEUniformNC
