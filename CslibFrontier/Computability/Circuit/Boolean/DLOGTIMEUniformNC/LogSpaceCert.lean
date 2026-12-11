/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Compiler

import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace uniformity certificate for the shared power-of-2 `TCⁱ` / `ACⁱ[q]` compiler

Certifies `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.compiledCircuit` directly in deterministic
logarithmic space at delay horizon `H = 0` and block parameter
`r = logSpaceParam C n = max 4 (Nat.size ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1))`,
giving a single-compiler proof of the `L`-uniform depth reductions
`LogspaceUniformTC i ⊆ LogspaceUniformNC (i + 1)` and
`LogspaceUniformACMod q i ⊆ LogspaceUniformNC (i + 1)` without
duplicating the `extSignature → De Morgan` circuit compiler.

## Bounds certified

For an `L`-uniform family `C : ∀ n, Circuit Unbounded.extSignature n 1` whose binary encoding has
polynomial length `L(n) = (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length = O((n + 1)^e)`:
* `r = logSpaceParam C n = O(⌊log₂ n⌋ + 1)` satisfies `4 ≤ r`, `n + (C n).size < 2 ^ r`, and
  `(C n).FanInAtMost (2 ^ r - 1)`.
* **Size:** `totalGates mode r = 2 ^ (4 * r + 10 + mode.qPad) = O(L(n)^4)` (polynomial in `n`).
* **Depth:** `(compiledCircuit mode (C n) ...).depth ≤ blockDepth mode r 0 * (C n).depth`,
  where `blockDepth mode r 0 = O(r) = O(⌊log₂ n⌋ + 1)`, hence depth `O((⌊log₂ n⌋ + 1)^(i + 1))`.
* **Uniformity:** `computableInLogSpace_compiledCircuit` composes `ComputableInLogSpace.map_range`,
  `ComputableInLogSpace.getElem?'` (extracting `sourceKind` and `sourceHasEdge` from
  `Unbounded.encExtCircuit 1`), and a linear-space `ComputableInSpace` certificate for `blockGate`
  using `powR = 2 ^ r` (pure power-of-2 polynomial arithmetic, no variable exponentiation inside
  the gate evaluator).

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.logSpaceParam`
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.computableInLogSpace_compiledCircuit`
* `DLOGTIMEUniformNC.LogspaceUniformDepthClass_ext_subset_LogspaceUniformNC_succ`
-/

public section

namespace Cslib.Circuits.Boolean.DLOGTIMEUniformNC

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.UniformTC
open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-! ### Part 1: Block-parameter bounds for `L`-uniform extended circuits -/

/-- Block parameter `r = max 4 (Nat.size ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1))`
for compiling an `L`-uniform extended circuit family `C` at delay horizon `H = 0`. -/
@[expose] def logSpaceParam (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) : ℕ :=
  max 4 (Nat.size ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1))

theorem four_le_logSpaceParam (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    4 ≤ logSpaceParam C n :=
  le_max_left 4 _

private theorem rawLen_add_one_lt_two_pow_logSpaceParam
    (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 < 2 ^ logSpaceParam C n :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right two_pos (le_max_right 4 _))

private theorem inputs_add_size_le_rawLen (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    n + (C n).size ≤ (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length := by
  have hsz : (C n).size ≤
      (encList (Circuit.encGate Unbounded.encExtOp) (C n).code.1).length := by
    rw [← Circuit.length_code_fst]
    exact length_le_length_encList (Circuit.encGate Unbounded.encExtOp) (C n).code.1
  change n + (C n).size ≤
    (encProd encUnary (Circuit.encCode Unbounded.encExtOp) (n, (C n).code)).length
  enc_len [Circuit.encCode]

private theorem inputs_add_size_lt_two_pow_logSpaceParam
    (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    n + (C n).size < 2 ^ logSpaceParam C n :=
  lt_of_le_of_lt (Nat.le_succ_of_le (inputs_add_size_le_rawLen C n))
    (rawLen_add_one_lt_two_pow_logSpaceParam C n)

theorem size_le_two_pow_logSpaceParam (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    (C n).size ≤ 2 ^ logSpaceParam C n := by
  have := inputs_add_size_lt_two_pow_logSpaceParam C n
  omega

private theorem fanInAtMost_two_pow_logSpaceParam_sub_one
    (C : ∀ n, Circuit Unbounded.extSignature n 1) (n : ℕ) :
    (C n).FanInAtMost (2 ^ logSpaceParam C n - 1) := by
  refine Program.fanInAtMost_iff.mpr fun g => ?_
  have hwf : Program.IsCodeFrom Unbounded.extSignature n 0 (C n).code.1 :=
    Program.isSome_ofCode_iff.mp (by rw [Circuit.code, Program.ofCode_code]; rfl)
  have hg_len : g.val < (C n).code.1.length := by rw [Circuit.length_code_fst]; exact g.isLt
  have har : (C n).code.1[g.val].2.length = ((C n).program.lines g).op.arity := by
    have h1 := (hwf.getElem g.val hg_len).1
    have h2 : (C n).code.1[g.val] = ((C n).program.lines g).code := by
      simp only [Circuit.code, Program.code_eq_ofFn_lines, List.getElem_ofFn]
    have hop : (C n).code.1[g.val].1 = ((C n).program.lines g).op := congrArg Prod.fst h2
    rwa [hop] at h1
  have hlist_le : (C n).code.1[g.val].2.length ≤ (encList encNat (C n).code.1[g.val].2).length :=
    SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _
  have hgate_le : (encList encNat (C n).code.1[g.val].2).length ≤
      (Circuit.encGate Unbounded.encExtOp (C n).code.1[g.val]).length := by
    enc_len [Circuit.encGate]
  have hall_le : (Circuit.encGate Unbounded.encExtOp (C n).code.1[g.val]).length ≤
      (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length := by
    have hmem := length_le_encList_of_mem (Circuit.encGate Unbounded.encExtOp)
      (List.getElem_mem hg_len)
    refine hmem.trans ?_
    change _ ≤ (encProd encUnary (Circuit.encCode Unbounded.encExtOp) (n, (C n).code)).length
    rw [length_encProd, Circuit.encCode, length_encProd]
    dsimp only
    omega
  have hlt := rawLen_add_one_lt_two_pow_logSpaceParam C n
  exact Nat.le_sub_one_of_lt (by change ((C n).program.lines g).op.arity < _; omega)

/-! ### Part 2: Linear-space certificate for `blockGate` at `H = 0` -/

/-- Binary arguments for the linear-space `blockGate` evaluator at `H = 0`, with `powR = 2 ^ r`
precomputed so every stage stride is a fixed polynomial in `powR`. -/
private structure GateArgs where
  n : ℕ
  r : ℕ
  powR : ℕ
  g : ℕ
  loc : ℕ
  kind : ℕ
  edge : Bool

private enc_structure encGateArgs : GateArgs where
  n : encNat, r : encNat, powR : encNat, g : encNat, loc : encNat, kind : encNat, edge : encBool

private def pow2R (a : GateArgs) : ℕ := a.powR * a.powR
private def stagePowOf (mode : ExtGateMode) (a : GateArgs) : ℕ :=
  pow2R a * a.powR * 2 ^ (7 + mode.qPad)
private def strideOf (mode : ExtGateMode) (a : GateArgs) : ℕ := 8 * stagePowOf mode a
private def baseOf (mode : ExtGateMode) (a : GateArgs) : ℕ := a.n + a.g * strideOf mode a
private def falseWOf (mode : ExtGateMode) (a : GateArgs) : ℕ := baseOf mode a + 2 * pow2R a
private def trueWOf (mode : ExtGateMode) (a : GateArgs) : ℕ := falseWOf mode a + 1
private def s1WOf (mode : ExtGateMode) (a : GateArgs) (k side bit gate : ℕ) : ℕ :=
  baseOf mode a + stagePowOf mode a + (((k * 2 + side) * a.powR + bit) * 32 + gate)
private def s2WOf (mode : ExtGateMode) (a : GateArgs) (bit side gate : ℕ) : ℕ :=
  baseOf mode a + 2 * stagePowOf mode a + ((bit * 2 + side) * 16 + gate)
private def s3WOf (mode : ExtGateMode) (a : GateArgs) (step gloc : ℕ) : ℕ :=
  baseOf mode a + 3 * stagePowOf mode a + (step * 2 ^ mode.qPad + gloc)

private def csaNodeWOf (mode : ExtGateMode) (a : GateArgs) (side nodeIdx word bit : ℕ) : ℕ :=
  if nodeIdx < pow2R a then
    if word = 0 ∧ bit = 0 then baseOf mode a + side * pow2R a + nodeIdx else falseWOf mode a
  else
    let k := nodeIdx - pow2R a
    if word = 0 then s1WOf mode a k side bit 24
    else if bit = 0 then falseWOf mode a
    else s1WOf mode a k side (bit - 1) 29

private def stage3BodyOf (mode : ExtGateMode) (a : GateArgs) (step gloc : ℕ) : Op × List ℕ :=
  let W := 2 * a.r + 1
  if gloc = 0 then
    (.or, [s2WOf mode a step 0 9, if step = 0 then falseWOf mode a else s3WOf mode a (step - 1) 0])
  else if gloc = 1 then
    (.or, [s2WOf mode a step 1 9, if step = 0 then falseWOf mode a else s3WOf mode a (step - 1) 1])
  else if gloc = 2 then (.not, [s2WOf mode a step 1 9])
  else if gloc = 3 then (.and, [s2WOf mode a step 0 9, s3WOf mode a step 2])
  else if gloc = 4 then (.or, [s2WOf mode a step 0 9, s3WOf mode a step 2])
  else if gloc = 5 then
    (.and, [s3WOf mode a step 4, if step = 0 then trueWOf mode a else s3WOf mode a (step - 1) 6])
  else if gloc = 6 then (.or, [s3WOf mode a step 3, s3WOf mode a step 5])
  else
    match mode with
    | .mod (q' + 2) =>
      let q := q' + 2
      let bitW := s2WOf (.mod q) a (W - 1 - step) 0 9
      if gloc = 7 then (.not, [bitW])
      else if gloc < 8 + 4 * q * q then
        let rem := gloc - 8
        let su := rem / 4
        let c := rem % 4
        let s := su / q
        let u := su % q
        let gBase := s3WOf (.mod q) a step (8 + 4 * su)
        let pW := if step = 0 then (if u = 0 then trueWOf (.mod q) a else falseWOf (.mod q) a)
          else s3WOf (.mod q) a (step - 1) (8 + 4 * (u * q + (q - 1)) + 3)
        if c = 0 then
          if (2 * u) % q = s then (.and, [pW, s3WOf (.mod q) a step 7]) else (.const false, [])
        else if c = 1 then
          if (2 * u + 1) % q = s then (.and, [pW, bitW]) else (.const false, [])
        else if c = 2 then (.or, [gBase, gBase + 1])
        else
          let prevAcc := if u = 0 then falseWOf (.mod q) a
            else s3WOf (.mod q) a step (8 + 4 * (s * q + (u - 1)) + 3)
          (.or, [prevAcc, gBase + 2])
      else (.const false, [])
    | _ => (.const false, [])

private def stage3RowWOf (mode : ExtGateMode) (a : GateArgs) (gloc : ℕ) : Op × List ℕ :=
  let W := 2 * a.r + 1
  if gloc = 0 then (.not, [s3WOf mode a (W - 1) 0])
  else if gloc = 1 then (.not, [s3WOf mode a (W - 1) 1])
  else if gloc = 2 then
    match mode with
    | .maj => (.or, [s3WOf .maj a (W - 1) 6, s3WOf .maj a (W - 1) 6])
    | .mod 0 => (.or, [s3WOf (.mod 0) a (W - 1) 0, s3WOf (.mod 0) a (W - 1) 0])
    | .mod 1 => (.const false, [])
    | .mod (q' + 2) => (.not, [s3WOf (.mod (q' + 2)) a (W - 1) (modOutGloc (q' + 2))])
  else if gloc = 3 then
    let selW := if a.kind = 0 then s3WOf mode a W 0
      else if a.kind = 1 then s3WOf mode a W 1
      else if a.kind = 2 then s3WOf mode a (W - 1) 0
      else s3WOf mode a W 2
    (.and, [selW, selW])
  else (.const false, [])

private def blockGateOfArgs (mode : ExtGateMode) (a : GateArgs) : Op × List ℕ :=
  let stPow := stagePowOf mode a
  let st := a.loc / stPow
  let sub := a.loc % stPow
  let W := 2 * a.r + 1
  if st = 0 then
    if sub < 2 * pow2R a then
      let side := sub / pow2R a
      let idx := sub % pow2R a
      let v := idx % a.powR
      let mv := if v < a.n then v else a.n + (v - a.n) * strideOf mode a + 4 * stPow
      if a.edge then
        if side = 0 then (.and, [mv, mv]) else (.not, [mv])
      else (.const false, [])
    else if sub = 2 * pow2R a + 1 then (.const true, [])
    else (.const false, [])
  else if st = 1 then
    let gate := sub % 32
    let q0 := sub / 32
    let bit := q0 % a.powR
    let q1 := q0 / a.powR
    let side := q1 % 2
    let k := q1 / 2
    if k < pow2R a - 1 ∧ bit < W ∧ gate < 30 then
      if gate < 15 then
        fullAdderGate (s1WOf mode a k side bit 0)
          (csaNodeWOf mode a side (2 * k) 0 bit)
          (csaNodeWOf mode a side (2 * k) 1 bit)
          (csaNodeWOf mode a side (2 * k + 1) 0 bit) gate
      else
        fullAdderGate (s1WOf mode a k side bit 15)
          (s1WOf mode a k side bit 9)
          (if bit = 0 then falseWOf mode a else s1WOf mode a k side (bit - 1) 14)
          (csaNodeWOf mode a side (2 * k + 1) 1 bit) (gate - 15)
    else (.const false, [])
  else if st = 2 then
    let gate := sub % 16
    let q0 := sub / 16
    let side := q0 % 2
    let bit := q0 / 2
    if bit < W ∧ gate < 15 then
      let rootK := pow2R a - 2
      fullAdderGate (s2WOf mode a bit side 0)
        (s1WOf mode a rootK side bit 24)
        (if bit = 0 then falseWOf mode a else s1WOf mode a rootK side (bit - 1) 29)
        (if bit = 0 then falseWOf mode a else s2WOf mode a (bit - 1) side 14) gate
    else (.const false, [])
  else if st = 3 then
    let step := sub / 2 ^ mode.qPad
    let gloc := sub % 2 ^ mode.qPad
    if step < W then stage3BodyOf mode a step gloc
    else if step = W then stage3RowWOf mode a gloc
    else (.const false, [])
  else if st = 4 then
    if sub = 0 then (.and, [s3WOf mode a W 3, s3WOf mode a W 3]) else (.const false, [])
  else (.const false, [])

private theorem pow2R_eq {a : GateArgs} (hp : a.powR = 2 ^ a.r) :
    pow2R a = 2 ^ (2 * a.r) := by
  dsimp only [pow2R]; rw [hp, ← pow_add, two_mul]

private theorem stagePowOf_eq (mode : ExtGateMode) {a : GateArgs} (hp : a.powR = 2 ^ a.r) :
    stagePowOf mode a = 2 ^ stageShift mode a.r := by
  dsimp only [stagePowOf, stageShift]
  rw [pow2R_eq hp, hp, ← pow_add, ← pow_add]
  congr 1; omega

private theorem strideOf_eq (mode : ExtGateMode) {a : GateArgs} (hp : a.powR = 2 ^ a.r) :
    strideOf mode a = blockStride mode a.r := by
  dsimp only [strideOf, blockStride, blockBits]
  rw [stagePowOf_eq mode hp, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_comm]

private theorem s2WOf_eq (mode : ExtGateMode) {a : GateArgs} (hp : a.powR = 2 ^ a.r)
    (b s g : ℕ) :
    s2WOf mode a b s g = stage2Wire mode (a.n + a.g * blockStride mode a.r) a.r b s g := by
  dsimp only [s2WOf, baseOf, stage2Wire, stageOffset]
  rw [strideOf_eq mode hp, stagePowOf_eq mode hp]

private theorem s3WOf_eq (mode : ExtGateMode) {a : GateArgs} (hp : a.powR = 2 ^ a.r)
    (s g : ℕ) :
    s3WOf mode a s g = stage3Wire mode (a.n + a.g * blockStride mode a.r) a.r s g := by
  dsimp only [s3WOf, baseOf, stage3Wire, stageOffset]
  rw [strideOf_eq mode hp, stagePowOf_eq mode hp]

private theorem stage3BodyOf_eq (mode : ExtGateMode) {a : GateArgs} (hp : a.powR = 2 ^ a.r)
    (step gloc : ℕ) :
    stage3BodyOf mode a step gloc =
      stage3BodyGate mode (a.n + a.g * blockStride mode a.r) a.r step gloc := by
  have hp2 := pow2R_eq hp
  have h2r1 : 2 * pow2R a = 2 ^ (2 * a.r + 1) := by rw [hp2, pow_succ']
  have hb : baseOf mode a = a.n + a.g * blockStride mode a.r := by
    dsimp only [baseOf]; rw [strideOf_eq mode hp]
  have hf : falseWOf mode a = falseWire (a.n + a.g * blockStride mode a.r) a.r := by
    dsimp only [falseWOf, falseWire]; rw [hb, h2r1]
  have ht : trueWOf mode a = trueWire (a.n + a.g * blockStride mode a.r) a.r := by
    dsimp only [trueWOf, trueWire]; rw [hf]; rfl
  have hs2 := s2WOf_eq mode hp
  have hs3 := s3WOf_eq mode hp
  have hcases : gloc = 0 ∨ gloc = 1 ∨ gloc = 2 ∨ gloc = 3 ∨ gloc = 4 ∨ gloc = 5 ∨ gloc = 6 ∨
      ∃ gloc', gloc = gloc' + 7 := by
    by_cases h : gloc < 7
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨gloc - 7, by omega⟩))))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨gloc', rfl⟩
  · simp [stage3BodyOf, stage3BodyGate, hs2, hs3, hf]
  · simp [stage3BodyOf, stage3BodyGate, hs2, hs3, hf]
  · simp [stage3BodyOf, stage3BodyGate, hs2]
  · simp [stage3BodyOf, stage3BodyGate, hs2, hs3]
  · simp [stage3BodyOf, stage3BodyGate, hs2, hs3]
  · simp [stage3BodyOf, stage3BodyGate, hs3, ht]
  · simp [stage3BodyOf, stage3BodyGate, hs3]
  · dsimp only [stage3BodyOf, stage3BodyGate]
    simp only [show gloc' + 7 ≠ 0 by omega, show gloc' + 7 ≠ 1 by omega,
      show gloc' + 7 ≠ 2 by omega, show gloc' + 7 ≠ 3 by omega, show gloc' + 7 ≠ 4 by omega,
      show gloc' + 7 ≠ 5 by omega, show gloc' + 7 ≠ 6 by omega, ↓reduceIte]
    cases mode with
    | maj => rfl
    | mod q =>
      match q with
      | 0 => rfl
      | 1 => rfl
      | q' + 2 =>
        dsimp only [modPrevWire, wordWidth]
        simp only [hs2, hs3, hf, ht]
        by_cases h7 : gloc' + 7 = 7
        · simp [h7]
        · by_cases hlt : gloc' + 7 < 8 + 4 * (q' + 2) * (q' + 2)
          · simp only [h7, hlt, ↓reduceIte]
            have hc : (gloc' + 7 - 8) % 4 = 0 ∨ (gloc' + 7 - 8) % 4 = 1 ∨
                (gloc' + 7 - 8) % 4 = 2 ∨ (gloc' + 7 - 8) % 4 = 3 := by omega
            rcases hc with h | h | h | h
            · simp only [h, ↓reduceIte]
            · simp only [h, Nat.one_ne_zero, ↓reduceIte]
            · simp only [h, Nat.reduceEqDiff, ↓reduceIte]
            · simp only [h, Nat.reduceEqDiff, ↓reduceIte]
          · simp [hlt]

private theorem stage3RowWOf_eq (mode : ExtGateMode) {a : GateArgs} (hp : a.powR = 2 ^ a.r)
    (gloc : ℕ) :
    stage3RowWOf mode a gloc =
      stage3RowWGate mode (a.n + a.g * blockStride mode a.r) a.r a.kind gloc := by
  have hst := stagePowOf_eq mode hp
  have hstr := strideOf_eq mode hp
  have hs3 (s g : ℕ) : s3WOf mode a s g =
      stage3Wire mode (a.n + a.g * blockStride mode a.r) a.r s g := by
    dsimp only [s3WOf, baseOf, stage3Wire, stageOffset]; rw [hstr, hst]
  have hcases : gloc = 0 ∨ gloc = 1 ∨ gloc = 2 ∨ gloc = 3 ∨ ∃ gloc', gloc = gloc' + 4 := by
    by_cases h : gloc < 4
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨gloc - 4, by omega⟩)))
  rcases hcases with rfl | rfl | rfl | rfl | ⟨gloc', rfl⟩
  · simp [stage3RowWOf, stage3RowWGate, wordWidth, hs3]
  · simp [stage3RowWOf, stage3RowWGate, wordWidth, hs3]
  · dsimp only [stage3RowWOf, stage3RowWGate]
    cases mode with
    | maj => simp [wordWidth, hs3]
    | mod q =>
      match q with
      | 0 => simp [wordWidth, hs3]
      | 1 => simp
      | q' + 2 => simp [wordWidth, hs3]
  · dsimp only [stage3RowWOf, stage3RowWGate, wordWidth]
    match hk : a.kind with
    | 0 => simp [hs3]
    | 1 => simp [hs3]
    | 2 => simp [hs3]
    | _ + 3 => simp [hs3]
  · dsimp only [stage3RowWOf, stage3RowWGate]
    simp [show gloc' + 4 ≠ 1 by omega, show gloc' + 4 ≠ 2 by omega, show gloc' + 4 ≠ 3 by omega]

private theorem blockGateOfArgs_eq (mode : ExtGateMode) {a : GateArgs}
    {hasEdge : ℕ → ℕ → Bool} (hp : a.powR = 2 ^ a.r)
    (hedge : a.edge = hasEdge
      ((a.loc % 2 ^ stageShift mode a.r % 2 ^ (2 * a.r)) / 2 ^ a.r)
      ((a.loc % 2 ^ stageShift mode a.r % 2 ^ (2 * a.r)) % 2 ^ a.r)) :
    blockGateOfArgs mode a = blockGate mode a.n a.r 0 a.g hasEdge a.kind a.loc := by
  have hst := stagePowOf_eq mode hp
  have hstr := strideOf_eq mode hp
  have hp2 := pow2R_eq hp
  have h2r1 : 2 * 2 ^ (2 * a.r) = 2 ^ (2 * a.r + 1) := (pow_succ' 2 (2 * a.r)).symm
  have hb : baseOf mode a = a.n + a.g * blockStride mode a.r := by dsimp only [baseOf]; rw [hstr]
  have hf : falseWOf mode a = falseWire (a.n + a.g * blockStride mode a.r) a.r := by
    dsimp only [falseWOf, falseWire]; rw [hb, hp2, h2r1]
  have hs1 (k s b g : ℕ) : s1WOf mode a k s b g =
      stage1Wire mode (a.n + a.g * blockStride mode a.r) a.r k s b g := by
    dsimp only [s1WOf, stage1Wire, stageOffset]; rw [hb, hst, hp, Nat.one_mul]
  have hs2 := s2WOf_eq mode hp
  have hs3 := s3WOf_eq mode hp
  have hcsa (s ni w b : ℕ) : csaNodeWOf mode a s ni w b =
      csaNodeWire mode (a.n + a.g * blockStride mode a.r) a.r s ni w b := by
    dsimp only [csaNodeWOf, csaNodeWire, leafWire]
    simp only [hp2, hb, hf, hs1]
  dsimp only [blockGate, blockGateOfArgs]
  rw [hst]
  generalize a.loc / 2 ^ stageShift mode a.r = st
  match st with
  | 0 =>
    simp only [↓reduceIte, blockGateAt, hp2, h2r1, hp, hstr, hedge, mapWire, outOff, stageOffset,
      Nat.add_zero]
  | 1 =>
    simp only [Nat.one_ne_zero, ↓reduceIte, blockGateAt, hp, hp2, wordWidth, hs1, hcsa, hf]
    rfl
  | 2 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, blockGateAt, hp2, wordWidth, hs1, hs2, hf]
    rfl
  | 3 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, blockGateAt, stage3Gate, wordWidth,
      stage3BodyOf_eq mode hp, stage3RowWOf_eq mode hp]
    rfl
  | 4 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte, blockGateAt, wordWidth, hs3]
    split_ifs with h0 hle <;> try rfl
    omega
  | st' + 5 =>
    simp only [show st' + 5 ≠ 0 by omega, show st' + 5 ≠ 1 by omega, show st' + 5 ≠ 2 by omega,
      show st' + 5 ≠ 3 by omega, show st' + 5 ≠ 4 by omega, ↓reduceIte, blockGateAt]

/-! #### `ComputableInSpace` lemmas for `blockGateOfArgs` -/

section GateInSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem unaryGate_inSpace (op : Op) {a : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x => (op, [a x])) encIn encGate Bs := by
  have hlist : ComputableInSpace (fun x => [a x]) encIn (encList encNat) Bs :=
    (budget_comp_linear (ComputableInSpace.delimit encNat) ha).of_enc_eq fun x => by
      simp only [encList_cons, encList_nil, List.append_nil, encBits_apply]
  exact budget_prod (budget_const (encB := encOp) op) hlist

private theorem fullAdderGate_inSpace {baseA a b c off : α → ℕ}
    (hbaseA : ComputableInSpace baseA encIn encNat Bs)
    (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs)
    (hc : ComputableInSpace c encIn encNat Bs)
    (hoff : ComputableInSpace off encIn encNat Bs) :
    ComputableInSpace (fun x => fullAdderGate (baseA x) (a x) (b x) (c x) (off x))
      encIn encGate Bs := by
  have hk (k : ℕ) := budget_natAdd hbaseA (budget_const k)
  have h14 := MatrixSquaring.binaryGate_inSpace .or (hk 10) (hk 13)
  have h13 := budget_ite (budget_natEq hoff (budget_const 13))
    (MatrixSquaring.binaryGate_inSpace .or (hk 11) (hk 12)) h14
  have h12 := budget_ite (budget_natEq hoff (budget_const 12))
    (MatrixSquaring.binaryGate_inSpace .and hb hc) h13
  have h11 := budget_ite (budget_natEq hoff (budget_const 11))
    (MatrixSquaring.binaryGate_inSpace .and ha hc) h12
  have h10 := budget_ite (budget_natEq hoff (budget_const 10))
    (MatrixSquaring.binaryGate_inSpace .and ha hb) h11
  have h9 := budget_ite (budget_natEq hoff (budget_const 9))
    (MatrixSquaring.binaryGate_inSpace .or (hk 7) (hk 8)) h10
  have h8 := budget_ite (budget_natEq hoff (budget_const 8))
    (MatrixSquaring.binaryGate_inSpace .and (hk 5) hc) h9
  have h7 := budget_ite (budget_natEq hoff (budget_const 7))
    (MatrixSquaring.binaryGate_inSpace .and (hk 4) (hk 6)) h8
  have h6 := budget_ite (budget_natEq hoff (budget_const 6)) (unaryGate_inSpace .not hc) h7
  have h5 := budget_ite (budget_natEq hoff (budget_const 5)) (unaryGate_inSpace .not (hk 4)) h6
  have h4 := budget_ite (budget_natEq hoff (budget_const 4))
    (MatrixSquaring.binaryGate_inSpace .or (hk 2) (hk 3)) h5
  have h3 := budget_ite (budget_natEq hoff (budget_const 3))
    (MatrixSquaring.binaryGate_inSpace .and hbaseA hb) h4
  have h2 := budget_ite (budget_natEq hoff (budget_const 2))
    (MatrixSquaring.binaryGate_inSpace .and ha (hk 1)) h3
  have h1 := budget_ite (budget_natEq hoff (budget_const 1)) (unaryGate_inSpace .not hb) h2
  have h0 := budget_ite (budget_natEq hoff (budget_const 0)) (unaryGate_inSpace .not ha) h1
  refine h0.of_enc_eq fun x => ?_
  have hcases : off x = 0 ∨ off x = 1 ∨ off x = 2 ∨ off x = 3 ∨ off x = 4 ∨ off x = 5 ∨
      off x = 6 ∨ off x = 7 ∨ off x = 8 ∨ off x = 9 ∨ off x = 10 ∨ off x = 11 ∨ off x = 12 ∨
      off x = 13 ∨ 14 ≤ off x := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · simp [h, fullAdderGate]
  · have hne (m : ℕ) (hm : m < 14) : off x ≠ m := by omega
    simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
      hne 8 (by decide), hne 9 (by decide), hne 10 (by decide), hne 11 (by decide),
      hne 12 (by decide), hne 13 (by decide), decide_false, Bool.false_eq_true, ↓reduceIte]
    match hm : off x with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => omega
    | _ + 14 => rfl

end GateInSpace

private theorem blockGateOfArgs_inSpace (mode : ExtGateMode) :
    ComputableInSpace (blockGateOfArgs mode) encGateArgs encGate
      fun a => (encGateArgs a).length := by
  let B : GateArgs → ℕ := fun a => (encGateArgs a).length
  have hid : ComputableInSpace (fun a : GateArgs => a) encGateArgs encGateArgs B :=
    of_inO (.of_eq fun _ => rfl)
  have hn := encGateArgs_n_budget hid
  have hr := encGateArgs_r_budget hid
  have hpowR := encGateArgs_powR_budget hid
  have hg := encGateArgs_g_budget hid
  have hloc := encGateArgs_loc_budget hid
  have hkind := encGateArgs_kind_budget hid
  have hedge := encGateArgs_edge_budget hid
  have hp2 : ComputableInSpace pow2R encGateArgs encNat B := budget_natMul hpowR hpowR
  have hstPow : ComputableInSpace (stagePowOf mode) encGateArgs encNat B :=
    budget_natMul (budget_natMul hp2 hpowR) (budget_const (2 ^ (7 + mode.qPad)))
  have hstride : ComputableInSpace (strideOf mode) encGateArgs encNat B :=
    budget_natMul (budget_const 8) hstPow
  have hbase : ComputableInSpace (baseOf mode) encGateArgs encNat B :=
    budget_natAdd hn (budget_natMul hg hstride)
  have hfW : ComputableInSpace (falseWOf mode) encGateArgs encNat B :=
    budget_natAdd hbase (budget_natMul (budget_const 2) hp2)
  have htW : ComputableInSpace (trueWOf mode) encGateArgs encNat B :=
    budget_natAdd hfW (budget_const 1)
  have hW := budget_natAdd (budget_natMul (budget_const 2) hr) (budget_const 1)
  have hst := budget_natDiv hloc hstPow
  have hsub := budget_natMod hloc hstPow
  have hs1 {k side bit gate : GateArgs → ℕ}
      (hk : ComputableInSpace k encGateArgs encNat B)
      (hsi : ComputableInSpace side encGateArgs encNat B)
      (hbi : ComputableInSpace bit encGateArgs encNat B)
      (hga : ComputableInSpace gate encGateArgs encNat B) :
      ComputableInSpace (fun a => s1WOf mode a (k a) (side a) (bit a) (gate a))
        encGateArgs encNat B :=
    budget_natAdd (budget_natAdd hbase hstPow)
      (budget_natAdd (budget_natMul (budget_natAdd
        (budget_natMul (budget_natAdd (budget_natMul hk (budget_const 2)) hsi) hpowR) hbi)
        (budget_const 32)) hga)
  have hs2 {bit side gate : GateArgs → ℕ}
      (hbi : ComputableInSpace bit encGateArgs encNat B)
      (hsi : ComputableInSpace side encGateArgs encNat B)
      (hga : ComputableInSpace gate encGateArgs encNat B) :
      ComputableInSpace (fun a => s2WOf mode a (bit a) (side a) (gate a))
        encGateArgs encNat B :=
    budget_natAdd (budget_natAdd hbase (budget_natMul (budget_const 2) hstPow))
      (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hbi (budget_const 2)) hsi)
        (budget_const 16)) hga)
  have hs3 {step gloc : GateArgs → ℕ}
      (hsp : ComputableInSpace step encGateArgs encNat B)
      (hgl : ComputableInSpace gloc encGateArgs encNat B) :
      ComputableInSpace (fun a => s3WOf mode a (step a) (gloc a)) encGateArgs encNat B :=
    budget_natAdd (budget_natAdd hbase (budget_natMul (budget_const 3) hstPow))
      (budget_natAdd (budget_natMul hsp (budget_const (2 ^ mode.qPad))) hgl)
  have hcsa {side nodeIdx word bit : GateArgs → ℕ}
      (hsi : ComputableInSpace side encGateArgs encNat B)
      (hni : ComputableInSpace nodeIdx encGateArgs encNat B)
      (hwo : ComputableInSpace word encGateArgs encNat B)
      (hbi : ComputableInSpace bit encGateArgs encNat B) :
      ComputableInSpace (fun a => csaNodeWOf mode a (side a) (nodeIdx a) (word a) (bit a))
        encGateArgs encNat B := by
    have hlt := budget_natLt hni hp2
    have hwb := budget_boolAnd (budget_natEq hwo (budget_const 0))
      (budget_natEq hbi (budget_const 0))
    have hleaf := budget_natAdd (budget_natAdd hbase (budget_natMul hsi hp2)) hni
    have hk := budget_natSub hni hp2
    have hres := budget_ite hlt
      (budget_ite hwb hleaf hfW)
      (budget_ite (budget_natEq hwo (budget_const 0))
        (hs1 hk hsi hbi (budget_const 24))
        (budget_ite (budget_natEq hbi (budget_const 0)) hfW
          (hs1 hk hsi (budget_natSub hbi (budget_const 1)) (budget_const 29))))
    refine hres.of_enc_eq fun a => ?_
    simp only [csaNodeWOf, decide_eq_true_eq, Bool.and_eq_true]
  have hcF : ComputableInSpace (fun _ : GateArgs => (Op.const false, ([] : List ℕ)))
      encGateArgs encGate B := budget_const (encB := encGate) (Op.const false, [])
  have hcT : ComputableInSpace (fun _ : GateArgs => (Op.const true, ([] : List ℕ)))
      encGateArgs encGate B := budget_const (encB := encGate) (Op.const true, [])
  -- Stage 0
  have hst0 : ComputableInSpace (fun a =>
      let sub := a.loc % stagePowOf mode a
      if sub < 2 * pow2R a then
        let side := sub / pow2R a
        let idx := sub % pow2R a
        let v := idx % a.powR
        let mv := if v < a.n then v else a.n + (v - a.n) * strideOf mode a + 4 * stagePowOf mode a
        if a.edge then (if side = 0 then (.and, [mv, mv]) else (.not, [mv]))
        else (.const false, [])
      else if sub = 2 * pow2R a + 1 then (.const true, []) else (.const false, []))
      encGateArgs encGate B := by
    have h2p2 := budget_natMul (budget_const 2) hp2
    have hside := budget_natDiv hsub hp2
    have hidx := budget_natMod hsub hp2
    have hv := budget_natMod hidx hpowR
    have hmv := budget_ite (budget_natLt hv hn) hv
      (budget_natAdd (budget_natAdd hn (budget_natMul (budget_natSub hv hn) hstride))
        (budget_natMul (budget_const 4) hstPow))
    have hbr := budget_ite hedge
      (budget_ite (budget_natEq hside (budget_const 0))
        (MatrixSquaring.binaryGate_inSpace .and hmv hmv) (unaryGate_inSpace .not hmv))
      hcF
    have hres := budget_ite (budget_natLt hsub h2p2) hbr
      (budget_ite (budget_natEq hsub (budget_natAdd h2p2 (budget_const 1))) hcT hcF)
    exact hres.of_enc_eq fun _ => by simp only [decide_eq_true_eq]
  -- Stage 1
  have hst1 : ComputableInSpace (fun a =>
      let sub := a.loc % stagePowOf mode a
      let gate := sub % 32
      let q0 := sub / 32
      let bit := q0 % a.powR
      let q1 := q0 / a.powR
      let side := q1 % 2
      let k := q1 / 2
      if k < pow2R a - 1 ∧ bit < 2 * a.r + 1 ∧ gate < 30 then
        if gate < 15 then
          fullAdderGate (s1WOf mode a k side bit 0)
            (csaNodeWOf mode a side (2 * k) 0 bit)
            (csaNodeWOf mode a side (2 * k) 1 bit)
            (csaNodeWOf mode a side (2 * k + 1) 0 bit) gate
        else
          fullAdderGate (s1WOf mode a k side bit 15)
            (s1WOf mode a k side bit 9)
            (if bit = 0 then falseWOf mode a else s1WOf mode a k side (bit - 1) 14)
            (csaNodeWOf mode a side (2 * k + 1) 1 bit) (gate - 15)
      else (.const false, []))
      encGateArgs encGate B := by
    have hgate := budget_natMod hsub (budget_const 32)
    have hq0 := budget_natDiv hsub (budget_const 32)
    have hbit := budget_natMod hq0 hpowR
    have hq1 := budget_natDiv hq0 hpowR
    have hside := budget_natMod hq1 (budget_const 2)
    have hk := budget_natDiv hq1 (budget_const 2)
    have h2k := budget_natMul (budget_const 2) hk
    have h2k1 := budget_natAdd h2k (budget_const 1)
    have hcond := budget_boolAnd (budget_natLt hk (budget_natSub hp2 (budget_const 1)))
      (budget_boolAnd (budget_natLt hbit hW) (budget_natLt hgate (budget_const 30)))
    have hfa0 := fullAdderGate_inSpace (hs1 hk hside hbit (budget_const 0))
      (hcsa hside h2k (budget_const 0) hbit) (hcsa hside h2k (budget_const 1) hbit)
      (hcsa hside h2k1 (budget_const 0) hbit) hgate
    have hcarry := budget_ite (budget_natEq hbit (budget_const 0)) hfW
      (hs1 hk hside (budget_natSub hbit (budget_const 1)) (budget_const 14))
    have hfa1 := fullAdderGate_inSpace (hs1 hk hside hbit (budget_const 15))
      (hs1 hk hside hbit (budget_const 9)) hcarry
      (hcsa hside h2k1 (budget_const 1) hbit) (budget_natSub hgate (budget_const 15))
    have hres := budget_ite hcond (budget_ite (budget_natLt hgate (budget_const 15)) hfa0 hfa1) hcF
    exact hres.of_enc_eq fun _ => by simp only [decide_eq_true_eq, Bool.and_eq_true]
  -- Stage 2
  have hst2 : ComputableInSpace (fun a =>
      let sub := a.loc % stagePowOf mode a
      let gate := sub % 16
      let q0 := sub / 16
      let side := q0 % 2
      let bit := q0 / 2
      if bit < 2 * a.r + 1 ∧ gate < 15 then
        let rootK := pow2R a - 2
        fullAdderGate (s2WOf mode a bit side 0)
          (s1WOf mode a rootK side bit 24)
          (if bit = 0 then falseWOf mode a else s1WOf mode a rootK side (bit - 1) 29)
          (if bit = 0 then falseWOf mode a else s2WOf mode a (bit - 1) side 14) gate
      else (.const false, []))
      encGateArgs encGate B := by
    have hgate := budget_natMod hsub (budget_const 16)
    have hq0 := budget_natDiv hsub (budget_const 16)
    have hside := budget_natMod hq0 (budget_const 2)
    have hbit := budget_natDiv hq0 (budget_const 2)
    have hrootK := budget_natSub hp2 (budget_const 2)
    have hcond := budget_boolAnd (budget_natLt hbit hW) (budget_natLt hgate (budget_const 15))
    have hfa := fullAdderGate_inSpace (hs2 hbit hside (budget_const 0))
      (hs1 hrootK hside hbit (budget_const 24))
      (budget_ite (budget_natEq hbit (budget_const 0)) hfW
        (hs1 hrootK hside (budget_natSub hbit (budget_const 1)) (budget_const 29)))
      (budget_ite (budget_natEq hbit (budget_const 0)) hfW
        (hs2 (budget_natSub hbit (budget_const 1)) hside (budget_const 14)))
      hgate
    exact (budget_ite hcond hfa hcF).of_enc_eq fun _ => by
      simp only [decide_eq_true_eq, Bool.and_eq_true]
  -- Stage 3
  have hstep := budget_natDiv hsub (budget_const (2 ^ mode.qPad))
  have hgloc := budget_natMod hsub (budget_const (2 ^ mode.qPad))
  have hbody : ComputableInSpace (fun a => stage3BodyOf mode a
      (a.loc % stagePowOf mode a / 2 ^ mode.qPad) (a.loc % stagePowOf mode a % 2 ^ mode.qPad))
      encGateArgs encGate B := by
    have hstep1 := budget_natSub hstep (budget_const 1)
    have htail : ComputableInSpace (fun a =>
        let step := a.loc % stagePowOf mode a / 2 ^ mode.qPad
        let gloc := a.loc % stagePowOf mode a % 2 ^ mode.qPad
        match mode with
        | .mod (q' + 2) =>
          let q := q' + 2
          let bitW := s2WOf (.mod q) a (2 * a.r + 1 - 1 - step) 0 9
          if gloc = 7 then (.not, [bitW])
          else if gloc < 8 + 4 * q * q then
            let rem := gloc - 8
            let su := rem / 4
            let c := rem % 4
            let s := su / q
            let u := su % q
            let gBase := s3WOf (.mod q) a step (8 + 4 * su)
            let pW := if step = 0 then (if u = 0 then trueWOf (.mod q) a else falseWOf (.mod q) a)
              else s3WOf (.mod q) a (step - 1) (8 + 4 * (u * q + (q - 1)) + 3)
            if c = 0 then
              if (2 * u) % q = s then (.and, [pW, s3WOf (.mod q) a step 7]) else (.const false, [])
            else if c = 1 then
              if (2 * u + 1) % q = s then (.and, [pW, bitW]) else (.const false, [])
            else if c = 2 then (.or, [gBase, gBase + 1])
            else
              let prevAcc := if u = 0 then falseWOf (.mod q) a
                else s3WOf (.mod q) a step (8 + 4 * (s * q + (u - 1)) + 3)
              (.or, [prevAcc, gBase + 2])
          else (.const false, [])
        | _ => (.const false, [])) encGateArgs encGate B := by
      cases mode with
      | maj => exact hcF
      | mod q =>
        match q with
        | 0 => exact hcF
        | 1 => exact hcF
        | q' + 2 =>
          let q := q' + 2
          have hbitW := hs2 (budget_natSub (budget_natSub hW (budget_const 1)) hstep)
            (budget_const 0) (budget_const 9)
          have hrem := budget_natSub hgloc (budget_const 8)
          have hsu := budget_natDiv hrem (budget_const 4)
          have hc := budget_natMod hrem (budget_const 4)
          have hs := budget_natDiv hsu (budget_const q)
          have hu := budget_natMod hsu (budget_const q)
          have hgBase := hs3 hstep
            (budget_natAdd (budget_const 8) (budget_natMul (budget_const 4) hsu))
          have hpW := budget_ite (budget_natEq hstep (budget_const 0))
            (budget_ite (budget_natEq hu (budget_const 0)) htW hfW)
            (hs3 hstep1 (budget_natAdd (budget_natAdd (budget_const 8)
              (budget_natMul (budget_const 4) (budget_natAdd (budget_natMul hu (budget_const q))
                (budget_const (q - 1))))) (budget_const 3)))
          have hprevAcc := budget_ite (budget_natEq hu (budget_const 0)) hfW
            (hs3 hstep (budget_natAdd (budget_natAdd (budget_const 8)
              (budget_natMul (budget_const 4) (budget_natAdd (budget_natMul hs (budget_const q))
                (budget_natSub hu (budget_const 1))))) (budget_const 3)))
          have hc3 := MatrixSquaring.binaryGate_inSpace .or hprevAcc
            (budget_natAdd hgBase (budget_const 2))
          have hc2 := budget_ite (budget_natEq hc (budget_const 2))
            (MatrixSquaring.binaryGate_inSpace .or hgBase (budget_natAdd hgBase (budget_const 1)))
            hc3
          have hc1 := budget_ite (budget_natEq hc (budget_const 1))
            (budget_ite (budget_natEq (budget_natMod (budget_natAdd
              (budget_natMul (budget_const 2) hu) (budget_const 1)) (budget_const q)) hs)
              (MatrixSquaring.binaryGate_inSpace .and hpW hbitW) hcF)
            hc2
          have hc0 := budget_ite (budget_natEq hc (budget_const 0))
            (budget_ite (budget_natEq (budget_natMod (budget_natMul (budget_const 2) hu)
              (budget_const q)) hs)
              (MatrixSquaring.binaryGate_inSpace .and hpW (hs3 hstep (budget_const 7))) hcF)
            hc1
          have hall := budget_ite (budget_natEq hgloc (budget_const 7))
            (unaryGate_inSpace .not hbitW)
            (budget_ite (budget_natLt hgloc (budget_const (8 + 4 * q * q))) hc0 hcF)
          exact hall.of_enc_eq fun _ => by simp only [decide_eq_true_eq]; rfl
    have hg6 := budget_ite (budget_natEq hgloc (budget_const 6))
      (MatrixSquaring.binaryGate_inSpace .or (hs3 hstep (budget_const 3))
        (hs3 hstep (budget_const 5))) htail
    have hg5 := budget_ite (budget_natEq hgloc (budget_const 5))
      (MatrixSquaring.binaryGate_inSpace .and (hs3 hstep (budget_const 4))
        (budget_ite (budget_natEq hstep (budget_const 0)) htW (hs3 hstep1 (budget_const 6)))) hg6
    have hg4 := budget_ite (budget_natEq hgloc (budget_const 4))
      (MatrixSquaring.binaryGate_inSpace .or (hs2 hstep (budget_const 0) (budget_const 9))
        (hs3 hstep (budget_const 2))) hg5
    have hg3 := budget_ite (budget_natEq hgloc (budget_const 3))
      (MatrixSquaring.binaryGate_inSpace .and (hs2 hstep (budget_const 0) (budget_const 9))
        (hs3 hstep (budget_const 2))) hg4
    have hg2 := budget_ite (budget_natEq hgloc (budget_const 2))
      (unaryGate_inSpace .not (hs2 hstep (budget_const 1) (budget_const 9))) hg3
    have hg1 := budget_ite (budget_natEq hgloc (budget_const 1))
      (MatrixSquaring.binaryGate_inSpace .or (hs2 hstep (budget_const 1) (budget_const 9))
        (budget_ite (budget_natEq hstep (budget_const 0)) hfW (hs3 hstep1 (budget_const 1)))) hg2
    have hg0 := budget_ite (budget_natEq hgloc (budget_const 0))
      (MatrixSquaring.binaryGate_inSpace .or (hs2 hstep (budget_const 0) (budget_const 9))
        (budget_ite (budget_natEq hstep (budget_const 0)) hfW (hs3 hstep1 (budget_const 0)))) hg1
    exact hg0.of_enc_eq fun _ => by simp only [stage3BodyOf, decide_eq_true_eq]
  have hrowW : ComputableInSpace (fun a => stage3RowWOf mode a
      (a.loc % stagePowOf mode a % 2 ^ mode.qPad)) encGateArgs encGate B := by
    have hW1 := budget_natSub hW (budget_const 1)
    have hselW := budget_ite (budget_natEq hkind (budget_const 0)) (hs3 hW (budget_const 0))
      (budget_ite (budget_natEq hkind (budget_const 1)) (hs3 hW (budget_const 1))
        (budget_ite (budget_natEq hkind (budget_const 2)) (hs3 hW1 (budget_const 0))
          (hs3 hW (budget_const 2))))
    have hr3 := budget_ite (budget_natEq hgloc (budget_const 3))
      (MatrixSquaring.binaryGate_inSpace .and hselW hselW) hcF
    have hr2Branch : ComputableInSpace (fun a =>
        match mode with
        | .maj => (.or, [s3WOf .maj a (2 * a.r + 1 - 1) 6, s3WOf .maj a (2 * a.r + 1 - 1) 6])
        | .mod 0 =>
            (.or, [s3WOf (.mod 0) a (2 * a.r + 1 - 1) 0, s3WOf (.mod 0) a (2 * a.r + 1 - 1) 0])
        | .mod 1 => (.const false, [])
        | .mod (q' + 2) =>
            (.not, [s3WOf (.mod (q' + 2)) a (2 * a.r + 1 - 1) (modOutGloc (q' + 2))]))
        encGateArgs encGate B := by
      cases mode with
      | maj =>
        exact MatrixSquaring.binaryGate_inSpace .or (hs3 hW1 (budget_const 6))
          (hs3 hW1 (budget_const 6))
      | mod q =>
        cases q with
        | zero =>
          exact MatrixSquaring.binaryGate_inSpace .or (hs3 hW1 (budget_const 0))
            (hs3 hW1 (budget_const 0))
        | succ q1 =>
          cases q1 with
          | zero => exact hcF
          | succ q' => exact unaryGate_inSpace .not (hs3 hW1 (budget_const (modOutGloc (q' + 2))))
    have hr2 := budget_ite (budget_natEq hgloc (budget_const 2)) hr2Branch hr3
    have hr1 := budget_ite (budget_natEq hgloc (budget_const 1))
      (unaryGate_inSpace .not (hs3 hW1 (budget_const 1))) hr2
    have hr0 := budget_ite (budget_natEq hgloc (budget_const 0))
      (unaryGate_inSpace .not (hs3 hW1 (budget_const 0))) hr1
    exact hr0.of_enc_eq fun _ => by simp only [stage3RowWOf, decide_eq_true_eq]
  have hst3 := budget_ite (budget_natLt hstep hW) hbody
    (budget_ite (budget_natEq hstep hW) hrowW hcF)
  -- Stage 4 (`H = 0`)
  have hst4 := budget_ite (budget_natEq hsub (budget_const 0))
    (MatrixSquaring.binaryGate_inSpace .and (hs3 hW (budget_const 3)) (hs3 hW (budget_const 3)))
    hcF
  have hall := budget_ite (budget_natEq hst (budget_const 0)) hst0
    (budget_ite (budget_natEq hst (budget_const 1)) hst1
      (budget_ite (budget_natEq hst (budget_const 2)) hst2
        (budget_ite (budget_natEq hst (budget_const 3)) hst3
          (budget_ite (budget_natEq hst (budget_const 4)) hst4 hcF))))
  exact hall.of_enc_eq fun _ => by simp only [blockGateOfArgs, decide_eq_true_eq]

/-! ### Part 3: Logspace uniformity of `compiledCircuit` at `H = 0` -/

private theorem two_pow_max_four_size (m : ℕ) : max 16 (2 ^ m.size) = 2 ^ max 4 m.size := by
  by_cases h : m.size ≤ 4
  · rw [max_eq_left h,
      max_eq_left ((Nat.pow_le_pow_right two_pos h).trans_eq (by decide : 2 ^ 4 = 16))]
    decide
  · have h4 : 4 ≤ m.size := by omega
    rw [max_eq_right h4, max_eq_right]
    exact (show (16 : ℕ) = 2 ^ 4 by decide).trans_le (Nat.pow_le_pow_right two_pos h4)

private theorem two_pow_max_four_size_le (m : ℕ) : 2 ^ max 4 m.size ≤ 16 * (m + 1) := by
  by_cases h : m.size ≤ 4
  · rw [max_eq_left h]
    have h16 : (2 ^ 4 : ℕ) = 16 := by decide
    omega
  · rw [max_eq_right (by omega : 4 ≤ m.size)]
    have hle : 2 ^ (m.size - 1) ≤ m :=
      Nat.not_lt.mp (by rw [← Nat.size_le]; omega)
    have hpow : 2 ^ m.size = 2 * 2 ^ (m.size - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega

private theorem opToKind_eq (op : Unbounded.ExtOp) :
    (if op.toNat = 0 then 0 else (op.toNat - 1) % 3 + 1) = (TC0GateKind.ofExtOp op).toNat := by
  cases op with
  | ac a =>
    cases a with
    | not => rfl
    | and m => simp [Unbounded.ExtOp.toNat, TC0GateKind.ofExtOp, TC0GateKind.toNat]
    | or m => simp [Unbounded.ExtOp.toNat, TC0GateKind.ofExtOp, TC0GateKind.toNat]
  | gate m => simp [Unbounded.ExtOp.toNat, TC0GateKind.ofExtOp, TC0GateKind.toNat]

private theorem sourceKind_eq_code {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g : ℕ) :
    sourceKind C g =
      let k := (C.code.1[g]?.getD (.ac .not, [])).1.toNat
      if k = 0 then 0 else (k - 1) % 3 + 1 := by
  dsimp only [sourceKind]
  by_cases hg : g < C.size
  · rw [dite_eq_left hg]
    have hg' : g < C.code.1.length := by rw [Circuit.length_code_fst]; exact hg
    rw [List.getElem?_eq_getElem hg', Option.getD_some]
    have hline : C.code.1[g]'hg' = (C.program.lines ⟨g, hg⟩).code := by
      simp only [Circuit.code, Program.code_eq_ofFn_lines, List.getElem_ofFn]
    rw [hline, Line.code, opToKind_eq]
  · rw [dite_eq_right hg]
    have hg' : C.code.1.length ≤ g := by rw [Circuit.length_code_fst]; omega
    rw [List.getElem?_eq_none hg', Option.getD_none]
    rfl

private theorem sourceHasEdge_eq_code {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    (g j v : ℕ) :
    sourceHasEdge C g j v =
      let wOpt := (C.code.1[g]?.getD (.ac .not, [])).2[j]?
      wOpt.isSome && decide (wOpt.getD 0 = v) := by
  dsimp only [sourceHasEdge]
  by_cases hg : g < C.size
  · rw [dite_eq_left hg]
    have hg' : g < C.code.1.length := by rw [Circuit.length_code_fst]; exact hg
    rw [List.getElem?_eq_getElem hg', Option.getD_some]
    have hline : C.code.1[g]'hg' = (C.program.lines ⟨g, hg⟩).code := by
      simp only [Circuit.code, Program.code_eq_ofFn_lines, List.getElem_ofFn]
    rw [hline, Line.code]
    by_cases hj : j < (C.program.lines ⟨g, hg⟩).op.arity
    · rw [dite_eq_left hj]
      have hj' : j < (List.ofFn fun i => ((C.program.lines ⟨g, hg⟩).wires i).toNat).length := by
        simpa only [List.length_ofFn] using hj
      rw [List.getElem?_eq_getElem hj', List.getElem_ofFn]
      rfl
    · rw [dite_eq_right hj]
      have hj' : (List.ofFn fun i => ((C.program.lines ⟨g, hg⟩).wires i).toNat).length ≤ j := by
        simpa only [List.length_ofFn] using Nat.le_of_not_lt hj
      rw [List.getElem?_eq_none hj']
      rfl
  · rw [dite_eq_right hg]
    have hg' : C.code.1.length ≤ g := by rw [Circuit.length_code_fst]; omega
    rw [List.getElem?_eq_none hg', Option.getD_none]
    rfl

private theorem rAndPow_inSpace :
    ComputableInSpace (fun m : ℕ => (max 4 m.size, 2 ^ max 4 m.size))
      encNat (encProd encNat encNat) fun m => (encNat m).length := by
  have hid : ComputableInSpace (fun m : ℕ => m) encNat encNat fun m => (encNat m).length :=
    of_inO (.of_eq fun _ => rfl)
  have hsz := budget_comp_linear natSize hid
  have hpow := budget_twoPow hsz (.of_le fun m => by simp only [length_encNat_eq_size, le_rfl])
  have hr := budget_ite (budget_natLt (budget_const 4) hsz) hsz (budget_const 4)
  have hp := budget_ite (budget_natLt (budget_const 16) hpow) hpow (budget_const 16)
  refine (budget_prod hr hp).of_enc_eq fun m => ?_
  rw [← two_pow_max_four_size]
  simp only [decide_eq_true_eq]
  congr 1
  ext <;> simp only [max_def] <;> split_ifs <;> omega

/-- Intermediate binary geometry extracted from `(n, idx, r, powR)` for one compiled gate index. -/
private structure GeomOut where
  n : ℕ
  r : ℕ
  powR : ℕ
  g : ℕ
  loc : ℕ
  j : ℕ
  v : ℕ

private enc_structure encGeomOut : GeomOut where
  n : encNat, r : encNat, powR : encNat, g : encNat, loc : encNat, j : encNat, v : encNat

private def geomOutOf (mode : ExtGateMode) (p : (ℕ × ℕ) × (ℕ × ℕ)) : GeomOut :=
  let n := p.1.1
  let idx := p.1.2
  let r := p.2.1
  let powR := p.2.2
  let p2 := powR * powR
  let stPow := p2 * powR * 2 ^ (7 + mode.qPad)
  let stride := 8 * stPow
  let g := idx / stride
  let loc := idx % stride
  let sub := loc % stPow
  let idx0 := sub % p2
  ⟨n, r, powR, g, loc, idx0 / powR, idx0 % powR⟩

private theorem geomOutOf_inSpace (mode : ExtGateMode) :
    ComputableInSpace (geomOutOf mode)
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encGeomOut
      fun p => (encProd (encProd encNat encNat) (encProd encNat encNat) p).length := by
  have h1 := fst (encProd encNat encNat) (encProd encNat encNat)
  have h2 := snd (encProd encNat encNat) (encProd encNat encNat)
  have hn := fst' h1
  have hidx := snd' h1
  have hr := fst' h2
  have hpowR := snd' h2
  have hp2 := budget_natMul hpowR hpowR
  have hstPow := budget_natMul (budget_natMul hp2 hpowR) (budget_const (2 ^ (7 + mode.qPad)))
  have hstride := budget_natMul (budget_const 8) hstPow
  have hg := budget_natDiv hidx hstride
  have hloc := budget_natMod hidx hstride
  have hsub := budget_natMod hloc hstPow
  have hidx0 := budget_natMod hsub hp2
  have hj := budget_natDiv hidx0 hpowR
  have hv := budget_natMod hidx0 hpowR
  exact encGeomOut_mk_budget hn hr hpowR hg hloc hj hv

private theorem opNatToKind_inSpace :
    ComputableInSpace (fun k : ℕ => if k = 0 then 0 else (k - 1) % 3 + 1)
      encNat encNat fun k => (encNat k).length := by
  have hid : ComputableInSpace (fun k : ℕ => k) encNat encNat fun k => (encNat k).length :=
    of_inO (.of_eq fun _ => rfl)
  exact (budget_ite (budget_natEq hid (budget_const 0)) (budget_const 0)
    (budget_natAdd (budget_natMod (budget_natSub hid (budget_const 1)) (budget_const 3))
      (budget_const 1))).of_enc_eq fun _ => by simp only [decide_eq_true_eq]

private theorem optEqNat_inSpace :
    ComputableInSpace (fun p : Option ℕ × ℕ => p.1.isSome && decide (p.1.getD 0 = p.2))
      (encProd (encOption encNat) encNat) encBool
      fun p => (encProd (encOption encNat) encNat p).length := by
  have ho := fst (encOption encNat) encNat
  have hv := snd (encOption encNat) encNat
  exact budget_boolAnd (budget_optionIsSome ho) (budget_natEq (budget_optionGetD 0 ho) hv)

private theorem blockGateFromParts_inSpace (mode : ExtGateMode) :
    ComputableInSpace (fun p : GeomOut × (ℕ × Bool) =>
        blockGateOfArgs mode ⟨p.1.n, p.1.r, p.1.powR, p.1.g, p.1.loc, p.2.1, p.2.2⟩)
      (encProd encGeomOut (encProd encNat encBool)) encGate
      fun p => (encProd encGeomOut (encProd encNat encBool) p).length := by
  have hgeom := fst encGeomOut (encProd encNat encBool)
  have hke := snd encGeomOut (encProd encNat encBool)
  have hargs := encGateArgs_mk_budget (encGeomOut_n_budget hgeom) (encGeomOut_r_budget hgeom)
    (encGeomOut_powR_budget hgeom) (encGeomOut_g_budget hgeom) (encGeomOut_loc_budget hgeom)
    (fst' hke) (snd' hke)
  exact budget_comp_linear (blockGateOfArgs_inSpace mode) hargs

private theorem mapWire0_inSpace (mode : ExtGateMode) :
    ComputableInSpace (fun p : (ℕ × ℕ) × ℕ =>
        let n := p.1.1; let powR := p.1.2; let v := p.2
        let stPow := powR * powR * powR * 2 ^ (7 + mode.qPad)
        if v < n then v else n + (v - n) * (8 * stPow) + 4 * stPow)
      (encProd (encProd encNat encNat) encNat) encNat
      fun p => (encProd (encProd encNat encNat) encNat p).length := by
  have h1 := fst (encProd encNat encNat) encNat
  have hn := fst' h1
  have hpowR := snd' h1
  have hv := snd (encProd encNat encNat) encNat
  have hstPow := budget_natMul (budget_natMul (budget_natMul hpowR hpowR) hpowR)
    (budget_const (2 ^ (7 + mode.qPad)))
  have hstride := budget_natMul (budget_const 8) hstPow
  exact (budget_ite (budget_natLt hv hn) hv
    (budget_natAdd (budget_natAdd hn (budget_natMul (budget_natSub hv hn) hstride))
      (budget_natMul (budget_const 4) hstPow))).of_enc_eq fun _ => by simp only [decide_eq_true_eq]

private theorem two_pow_cube_stageShift (mode : ExtGateMode) (r : ℕ) :
    2 ^ r * 2 ^ r * 2 ^ r * 2 ^ (7 + mode.qPad) = 2 ^ stageShift mode r := by
  dsimp only [stageShift]
  rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

private theorem eight_mul_stageShift_eq_blockStride (mode : ExtGateMode) (r : ℕ) :
    8 * 2 ^ stageShift mode r = blockStride mode r := by
  rw [blockStride, blockBits, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_comm]

private theorem rPow_logSpace (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1)) :
    ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat) ∧
    (∃ K, ∀ n, (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
      K * (Nat.log2 (encUnary n).length + 1)) ∧
    (∃ A e, ∀ n, (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e ∧
      2 ^ logSpaceParam C n ≤ 32 * (A + 1) * (n + 1) ^ e) := by
  obtain ⟨A, e, hlen_raw⟩ := hgen.polyBounded_length.exists_le
  have hraw1_poly (n : ℕ) :
      (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e := by
    have hpos : 1 ≤ (n + 1) ^ e := Nat.one_le_pow e (n + 1) (Nat.succ_pos n)
    have h1 : (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length ≤ A * (n + 1) ^ e := by
      simpa only [encUnary_apply, List.length_replicate] using hlen_raw n
    nlinarith
  have hpowR_poly (n : ℕ) : 2 ^ logSpaceParam C n ≤ 32 * (A + 1) * (n + 1) ^ e := by
    have h1 := two_pow_max_four_size_le ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1)
    have h2 := hraw1_poly n
    have hpos : 1 ≤ (n + 1) ^ e := Nat.one_le_pow e (n + 1) (Nat.succ_pos n)
    dsimp only [logSpaceParam]
    nlinarith
  have hraw1_log_len : ∃ K, ∀ n,
      (encNat ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1)).length ≤
        K * (Nat.log2 (encUnary n).length + 1) := by
    refine ⟨(A + 1).size + 2 * e + 1, fun n => ?_⟩
    simpa only [encUnary_apply, List.length_replicate] using
      length_encNat_le_of_le_mul_pow (hraw1_poly n)
  have hraw1_bin : ComputableInLogSpace
      (fun n => (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1) encUnary encNat :=
    ((ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.bitsLength.comp hgen.encoding_comp)
      (ComputableInLogSpace.const 1)).unaryToBinary).congr_fun fun _ => rfl
  have hrPow_ls : ComputableInLogSpace
      (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n)) encUnary (encProd encNat encNat) :=
    (comp_logSpace_of_length_log hraw1_bin hraw1_log_len rAndPow_inSpace).congr_fun fun _ => rfl
  have hrPow_len : ∃ K, ∀ n,
      (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
        K * (Nat.log2 (encUnary n).length + 1) := by
    obtain ⟨K, hK⟩ := length_log_of_inSpace
      (f := fun n => (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1)
      hraw1_log_len rAndPow_inSpace
    exact ⟨K, fun n => by dsimp only [logSpaceParam]; exact hK n⟩
  exact ⟨hrPow_ls, hrPow_len, ⟨A, e, fun n => ⟨hraw1_poly n, hpowR_poly n⟩⟩⟩

private theorem totalGates_logSpace (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hrPow : ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat))
    (hrPow_len : ∃ K, ∀ n,
      (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
        K * (Nat.log2 (encUnary n).length + 1))
    {A e : ℕ} (hpowR_poly : ∀ n, 2 ^ logSpaceParam C n ≤ 32 * (A + 1) * (n + 1) ^ e) :
    ComputableInLogSpace (fun n => totalGates mode (logSpaceParam C n)) encUnary encUnary := by
  have htotal_inSpace : ComputableInSpace
      (fun q : ℕ × ℕ => q.2 * q.2 * q.2 * q.2 * 2 ^ (10 + mode.qPad))
      (encProd encNat encNat) encNat fun q => (encProd encNat encNat q).length := by
    have hp := snd encNat encNat
    exact budget_natMul (budget_natMul (budget_natMul (budget_natMul hp hp) hp) hp)
      (budget_const (2 ^ (10 + mode.qPad)))
  have htotal_eq (n : ℕ) : totalGates mode (logSpaceParam C n) =
      2 ^ logSpaceParam C n * 2 ^ logSpaceParam C n * 2 ^ logSpaceParam C n *
        2 ^ logSpaceParam C n * 2 ^ (10 + mode.qPad) := by
    dsimp only [totalGates, blockBits, stageShift]
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have htotal_bin : ComputableInLogSpace
      (fun n => totalGates mode (logSpaceParam C n)) encUnary encNat :=
    (comp_logSpace_of_length_log hrPow hrPow_len htotal_inSpace).congr_fun fun n =>
      htotal_eq n
  let B := (32 * (A + 1)) ^ 4 * 2 ^ (10 + mode.qPad)
  refine htotal_bin.toUnary_of_polyBounded
    ⟨fun x => B * (x + 1) ^ (4 * e), by fun_prop, fun n => ?_⟩
  dsimp only
  rw [htotal_eq n, encUnary_apply, List.length_replicate]
  have h4 : (2 ^ logSpaceParam C n) ^ 4 ≤ (32 * (A + 1) * (n + 1) ^ e) ^ 4 :=
    Nat.pow_le_pow_left (hpowR_poly n) 4
  have hmul : 2 ^ logSpaceParam C n * 2 ^ logSpaceParam C n * 2 ^ logSpaceParam C n *
      2 ^ logSpaceParam C n = (2 ^ logSpaceParam C n) ^ 4 := by ring
  have hrhs : (32 * (A + 1) * (n + 1) ^ e) ^ 4 * 2 ^ (10 + mode.qPad) =
      B * (n + 1) ^ (4 * e) := by dsimp only [B]; ring
  rw [hmul, ← hrhs]
  exact Nat.mul_le_mul_right _ h4

private theorem geomFn_logSpace (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hrPow : ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat))
    (hrPow_len : ∃ K, ∀ n,
      (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
        K * (Nat.log2 (encUnary n).length + 1)) :
    let geomFn : ℕ × ℕ → GeomOut :=
      fun p => geomOutOf mode ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1))
    ComputableInLogSpace geomFn (encProd encUnary encUnary) encGeomOut ∧
    (∃ K, ∀ p, (encGeomOut (geomFn p)).length ≤
      K * (Nat.log2 (encProd encUnary encUnary p).length + 1)) := by
  intro geomFn
  let encP : ℕ × ℕ ↪ List Bool := encProd encUnary encUnary
  have hcore_p : ComputableInLogSpace
      (fun p : ℕ × ℕ => ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1)))
      encP (encProd (encProd encNat encNat) (encProd encNat encNat)) :=
    ComputableInLogSpace.pair
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.fst encUnary encUnary).unaryToBinary
        (ComputableInLogSpace.snd encUnary encUnary).unaryToBinary)
      (hrPow.comp (ComputableInLogSpace.fst encUnary encUnary))
  have hcore_len : ∃ K, ∀ p : ℕ × ℕ,
      (encProd (encProd encNat encNat) (encProd encNat encNat)
        ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1))).length ≤
        K * (Nat.log2 (encP p).length + 1) := by
    obtain ⟨Kr, hKr⟩ := hrPow_len
    refine ⟨9 + Kr, fun p => ?_⟩
    have hfst := length_le_encProd_left encUnary encUnary p
    have hsnd := length_le_encProd_right encUnary encUnary p
    have hlog1 : Nat.log2 (encUnary p.1).length ≤ Nat.log2 (encP p).length := Nat.log2_mono_le hfst
    have hnL : (encNat p.1).length ≤ Nat.log2 (encP p).length + 1 :=
      length_encNat_le_log2 (by simpa only [encUnary_apply, List.length_replicate] using hfst)
    have hiL : (encNat p.2).length ≤ Nat.log2 (encP p).length + 1 :=
      length_encNat_le_log2 (by simpa only [encUnary_apply, List.length_replicate] using hsnd)
    have hrL := (hKr p.1).trans (Nat.mul_le_mul_left Kr (Nat.succ_le_succ hlog1))
    simp only [length_encProd] at hrL ⊢
    nlinarith
  exact ⟨comp_logSpace_of_length_log hcore_p hcore_len (geomOutOf_inSpace mode),
    length_log_of_inSpace
      (f := fun p : ℕ × ℕ => ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1)))
      hcore_len (geomOutOf_inSpace mode)⟩

private theorem wireOpt_length_log (C : ∀ n, Circuit Unbounded.extSignature n 1)
    {A e : ℕ}
    (hraw1_poly : ∀ n, (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e)
    (gFn jFn : ℕ × ℕ → ℕ) :
    ∃ K, ∀ p : ℕ × ℕ,
      (encOption encNat (((C p.1).code.1[gFn p]?.getD (.ac .not, [])).2[jFn p]?)).length ≤
        K * (Nat.log2 (encProd encUnary encUnary p).length + 1) := by
  let encP : ℕ × ℕ ↪ List Bool := encProd encUnary encUnary
  let Kw := (A + 1).size + 2 * e + 1
  refine ⟨Kw + 2, fun p => ?_⟩
  have hfst := length_le_encProd_left encUnary encUnary p
  have hlog1 : Nat.log2 (encUnary p.1).length ≤ Nat.log2 (encP p).length := Nat.log2_mono_le hfst
  have hKw : (encNat ((Unbounded.encExtCircuit 1 ⟨p.1, C p.1⟩).length + 1)).length ≤
      Kw * (Nat.log2 (encP p).length + 1) := by
    have h1 : (encNat ((Unbounded.encExtCircuit 1 ⟨p.1, C p.1⟩).length + 1)).length ≤
        Kw * (Nat.log2 (encUnary p.1).length + 1) := by
      simpa only [encUnary_apply, List.length_replicate] using
        length_encNat_le_of_le_mul_pow (hraw1_poly p.1)
    exact h1.trans (Nat.mul_le_mul_left Kw (Nat.succ_le_succ hlog1))
  by_cases hg : gFn p < (C p.1).size
  · have hg' : gFn p < (C p.1).code.1.length := by rw [Circuit.length_code_fst]; exact hg
    rw [List.getElem?_eq_getElem hg', Option.getD_some]
    let line := (C p.1).program.lines ⟨gFn p, hg⟩
    have hline : (C p.1).code.1[gFn p]'hg' = line.code := by
      simp only [Circuit.code, Program.code_eq_ofFn_lines, List.getElem_ofFn, line]
    rw [hline, Line.code]
    by_cases hj : jFn p < line.op.arity
    · have hj' : jFn p < (List.ofFn fun i => (line.wires i).toNat).length := by
        simpa only [List.length_ofFn] using hj
      rw [List.getElem?_eq_getElem hj', List.getElem_ofFn]
      have hw_lt : (line.wires ⟨jFn p, hj⟩).toNat <
          (Unbounded.encExtCircuit 1 ⟨p.1, C p.1⟩).length + 1 := by
        have h1 := (line.wires ⟨jFn p, hj⟩).toNat_lt
        have h2 := inputs_add_size_le_rawLen C p.1
        omega
      have hsz_le : (encNat (line.wires ⟨jFn p, hj⟩).toNat).length ≤
          (encNat ((Unbounded.encExtCircuit 1 ⟨p.1, C p.1⟩).length + 1)).length := by
        simp only [length_encNat_eq_size]
        exact Nat.size_le_size hw_lt.le
      simp only [encOption_some, List.length_cons]
      nlinarith
    · have hj' : (List.ofFn fun i => (line.wires i).toNat).length ≤ jFn p := by
        simpa only [List.length_ofFn] using Nat.le_of_not_lt hj
      rw [List.getElem?_eq_none hj']
      simp only [encOption_none, List.length_nil]
      exact Nat.zero_le _
  · have hg' : (C p.1).code.1.length ≤ gFn p := by rw [Circuit.length_code_fst]; omega
    rw [List.getElem?_eq_none hg', Option.getD_none]
    simp only [List.getElem?_nil, encOption_none, List.length_nil]
    exact Nat.zero_le _

private theorem gateFn_logSpace (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1))
    (hrPow : ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat))
    (hrPow_len : ∃ K, ∀ n,
      (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
        K * (Nat.log2 (encUnary n).length + 1))
    {A e : ℕ}
    (hbounds : ∀ n, (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e ∧
      2 ^ logSpaceParam C n ≤ 32 * (A + 1) * (n + 1) ^ e) :
    ComputableInLogSpace
      (fun p : ℕ × ℕ =>
        let S := blockStride mode (logSpaceParam C p.1)
        blockGate mode p.1 (logSpaceParam C p.1) 0 (p.2 / S)
          (sourceHasEdge (C p.1) (p.2 / S)) (sourceKind (C p.1) (p.2 / S)) (p.2 % S))
      (encProd encUnary encUnary) encGate := by
  let encP : ℕ × ℕ ↪ List Bool := encProd encUnary encUnary
  let geomFn (p : ℕ × ℕ) : GeomOut :=
    geomOutOf mode ((p.1, p.2), (logSpaceParam C p.1, 2 ^ logSpaceParam C p.1))
  obtain ⟨hgeom_p, hgeom_p_len⟩ := geomFn_logSpace mode C hrPow hrPow_len
  have hgeomId : ComputableInSpace (fun g : GeomOut => g) encGeomOut encGeomOut
      fun g => (encGeomOut g).length := of_inO (.of_eq fun _ => rfl)
  have hg_bin := comp_logSpace_of_length_log hgeom_p hgeom_p_len (encGeomOut_g_budget hgeomId)
  have hj_bin := comp_logSpace_of_length_log hgeom_p hgeom_p_len (encGeomOut_j_budget hgeomId)
  have hv_bin := comp_logSpace_of_length_log hgeom_p hgeom_p_len (encGeomOut_v_budget hgeomId)
  have hv_len := length_log_of_inSpace hgeom_p_len (encGeomOut_v_budget hgeomId)
  have hg_un : ComputableInLogSpace (fun p => (geomFn p).g) encP encUnary := by
    refine hg_bin.toUnary_of_polyBounded ⟨fun x => x + 1, by fun_prop, fun p => ?_⟩
    dsimp only
    have hdiv : (geomFn p).g ≤ p.2 := Nat.div_le_self _ _
    have hp2 : p.2 ≤ (encP p).length := by
      simpa only [encUnary_apply, List.length_replicate] using
        length_le_encProd_right encUnary encUnary p
    dsimp only [geomFn, encP] at hdiv hp2 ⊢
    omega
  have hj_un : ComputableInLogSpace (fun p => (geomFn p).j) encP encUnary := by
    refine hj_bin.toUnary_of_polyBounded
      ⟨fun x => 32 * (A + 1) * (x + 1) ^ e, by fun_prop, fun p => ?_⟩
    dsimp only
    have hpos : 0 < 2 ^ logSpaceParam C p.1 := Nat.two_pow_pos _
    have hj_lt : (geomFn p).j < 2 ^ logSpaceParam C p.1 := by
      dsimp only [geomFn, geomOutOf]
      exact (Nat.div_lt_iff_lt_mul hpos).mpr (Nat.mod_lt _ (Nat.mul_pos hpos hpos))
    have hp1 : p.1 ≤ (encProd encUnary encUnary p).length := by
      simpa only [encUnary_apply, List.length_replicate] using
        length_le_encProd_left encUnary encUnary p
    exact (hj_lt.le.trans (hbounds p.1).2).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e))
  have hcode_p : ComputableInLogSpace (fun p : ℕ × ℕ => (C p.1).code) encP
      (Circuit.encCode Unbounded.encExtOp) :=
    (ComputableInLogSpace.snd encUnary (Circuit.encCode Unbounded.encExtOp)).comp
      ((ComputableInLogSpace.of_eq
        (f := fun c : Σ n, Circuit Unbounded.extSignature n 1 => (c.1, c.2.code))
        (encIn := Unbounded.encExtCircuit 1)
        (encMid := encProd encUnary (Circuit.encCode Unbounded.encExtOp)) fun _ => rfl).comp
        (hgen.comp (ComputableInLogSpace.fst encUnary encUnary)))
  have hgates_p : ComputableInLogSpace (fun p : ℕ × ℕ => (C p.1).code.1) encP
      (encList (Circuit.encGate Unbounded.encExtOp)) :=
    (ComputableInLogSpace.fst _ _).comp hcode_p
  have hgate_p : ComputableInLogSpace
      (fun p => (C p.1).code.1[(geomFn p).g]?.getD (.ac .not, [])) encP
      (Circuit.encGate Unbounded.encExtOp) :=
    (ComputableInLogSpace.optionGetD
      ((Unbounded.ExtOp.ac .not, []) : Unbounded.ExtOp × List ℕ)).comp'
      (ComputableInLogSpace.getElem?' hgates_p hg_un)
  have hopNat_un : ComputableInLogSpace
      (fun p => ((C p.1).code.1[(geomFn p).g]?.getD (.ac .not, [])).1.toNat) encP encUnary :=
    (ComputableInLogSpace.of_eq (encIn := Unbounded.encExtOp) (encMid := encUnary)
      fun _ => rfl).comp' (ComputableInLogSpace.fst' hgate_p)
  have hopNat_len : ∃ K, ∀ p,
      (encNat ((C p.1).code.1[(geomFn p).g]?.getD (.ac .not, [])).1.toNat).length ≤
        K * (Nat.log2 (encP p).length + 1) := by
    obtain ⟨_, K, -, hK⟩ := hopNat_un.unaryToBinary_inSpace
    exact ⟨K, hK⟩
  have hkind_p : ComputableInLogSpace (fun p => sourceKind (C p.1) (geomFn p).g) encP encNat :=
    (comp_logSpace_of_length_log hopNat_un.unaryToBinary hopNat_len opNatToKind_inSpace).congr_fun
      fun p => sourceKind_eq_code (C p.1) (geomFn p).g
  have hwireOpt_p : ComputableInLogSpace
      (fun p => ((C p.1).code.1[(geomFn p).g]?.getD (.ac .not, [])).2[(geomFn p).j]?) encP
      (encOption encNat) :=
    ComputableInLogSpace.getElem?' (ComputableInLogSpace.snd' hgate_p) hj_un
  have hwireOpt_len := wireOpt_length_log C (fun n => (hbounds n).1)
    (fun p => (geomFn p).g) (fun p => (geomFn p).j)
  have hwirePair_len : ∃ K, ∀ p,
      (encProd (encOption encNat) encNat
        (((C p.1).code.1[(geomFn p).g]?.getD (.ac .not, [])).2[(geomFn p).j]?,
          (geomFn p).v)).length ≤ K * (Nat.log2 (encP p).length + 1) := by
    obtain ⟨K1, hK1⟩ := hwireOpt_len
    obtain ⟨K2, hK2⟩ := hv_len
    refine ⟨2 * K1 + K2 + 1, fun p => ?_⟩
    simp only [length_encProd]
    have h1 := hK1 p; have h2 := hK2 p
    nlinarith
  have hedge_p : ComputableInLogSpace
      (fun p => sourceHasEdge (C p.1) (geomFn p).g (geomFn p).j (geomFn p).v) encP encBool :=
    (comp_logSpace_of_length_log (ComputableInLogSpace.pair hwireOpt_p hv_bin) hwirePair_len
      optEqNat_inSpace).congr_fun fun p =>
      sourceHasEdge_eq_code (C p.1) (geomFn p).g (geomFn p).j (geomFn p).v
  have hparts_p := ComputableInLogSpace.pair hgeom_p (ComputableInLogSpace.pair hkind_p hedge_p)
  have hparts_len : ∃ K, ∀ p,
      (encProd encGeomOut (encProd encNat encBool)
        (geomFn p, (sourceKind (C p.1) (geomFn p).g,
          sourceHasEdge (C p.1) (geomFn p).g (geomFn p).j (geomFn p).v))).length ≤
        K * (Nat.log2 (encP p).length + 1) := by
    obtain ⟨Kg, hKg⟩ := hgeom_p_len
    refine ⟨2 * Kg + 10, fun p => ?_⟩
    have hkind_le : sourceKind (C p.1) (geomFn p).g ≤ 3 := by
      dsimp only [sourceKind]
      split_ifs with hg
      · cases TC0GateKind.ofExtOp ((C p.1).program.lines ⟨(geomFn p).g, hg⟩).op <;> decide
      · omega
    have hkl : (encNat (sourceKind (C p.1) (geomFn p).g)).length ≤ 2 := by
      rw [length_encNat_eq_size, Nat.size_le]; omega
    have hgl := hKg p
    simp only [length_encProd, encBool_apply, List.length_singleton]
    nlinarith
  refine (comp_logSpace_of_length_log hparts_p hparts_len
    (blockGateFromParts_inSpace mode)).congr_fun fun p => ?_
  have hst := two_pow_cube_stageShift mode (logSpaceParam C p.1)
  have hstr : 8 * (2 ^ logSpaceParam C p.1 * 2 ^ logSpaceParam C p.1 * 2 ^ logSpaceParam C p.1 *
      2 ^ (7 + mode.qPad)) = blockStride mode (logSpaceParam C p.1) := by
    rw [hst, eight_mul_stageShift_eq_blockStride]
  have hp2 : 2 ^ logSpaceParam C p.1 * 2 ^ logSpaceParam C p.1 = 2 ^ (2 * logSpaceParam C p.1) := by
    rw [← pow_add, two_mul]
  have hg_eq : (geomFn p).g = p.2 / blockStride mode (logSpaceParam C p.1) := by
    dsimp only [geomFn, geomOutOf]; rw [hstr]
  have hloc_eq : (geomFn p).loc = p.2 % blockStride mode (logSpaceParam C p.1) := by
    dsimp only [geomFn, geomOutOf]; rw [hstr]
  have hj_eq : (geomFn p).j =
      ((geomFn p).loc % 2 ^ stageShift mode (logSpaceParam C p.1) %
        2 ^ (2 * logSpaceParam C p.1)) / 2 ^ logSpaceParam C p.1 := by
    dsimp only [geomFn, geomOutOf]; rw [hst, hp2]
  have hv_eq : (geomFn p).v =
      ((geomFn p).loc % 2 ^ stageShift mode (logSpaceParam C p.1) %
        2 ^ (2 * logSpaceParam C p.1)) % 2 ^ logSpaceParam C p.1 := by
    dsimp only [geomFn, geomOutOf]; rw [hst, hp2]
  have hmain := blockGateOfArgs_eq mode
    (a := ⟨p.1, logSpaceParam C p.1, 2 ^ logSpaceParam C p.1, (geomFn p).g, (geomFn p).loc,
      sourceKind (C p.1) (geomFn p).g,
      sourceHasEdge (C p.1) (geomFn p).g (geomFn p).j (geomFn p).v⟩)
    (hasEdge := sourceHasEdge (C p.1) (geomFn p).g) rfl (by rw [hj_eq, hv_eq])
  dsimp only
  rw [← hg_eq, ← hloc_eq]
  exact hmain.symm

private theorem outWire_logSpace (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1))
    (hrPow : ComputableInLogSpace (fun n => (logSpaceParam C n, 2 ^ logSpaceParam C n))
      encUnary (encProd encNat encNat))
    (hrPow_len : ∃ K, ∀ n,
      (encProd encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).length ≤
        K * (Nat.log2 (encUnary n).length + 1))
    {A e : ℕ}
    (hraw1_poly : ∀ n, (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e) :
    ComputableInLogSpace
      (fun n => [mapWire mode n (logSpaceParam C n) 0 ((C n).outputs 0).toNat])
      encUnary (encList encNat) := by
  have hout0 : ComputableInLogSpace (fun n => ((C n).outputs 0).toNat) encUnary encNat := by
    have hcode : ComputableInLogSpace (fun n => (C n).code) encUnary
        (encProd (encList (Circuit.encGate Unbounded.encExtOp)) (encList encNat)) :=
      (ComputableInLogSpace.snd encUnary (Circuit.encCode Unbounded.encExtOp)).comp
        ((ComputableInLogSpace.of_eq
          (f := fun c : Σ n, Circuit Unbounded.extSignature n 1 => (c.1, c.2.code))
          (encIn := Unbounded.encExtCircuit 1)
          (encMid := encProd encUnary (Circuit.encCode Unbounded.encExtOp))
          fun _ => rfl).comp hgen)
    have houts : ComputableInLogSpace (fun n => (C n).code.2) encUnary (encList encNat) :=
      (ComputableInLogSpace.snd (encList (Circuit.encGate Unbounded.encExtOp))
        (encList encNat)).comp hcode
    refine ((ComputableInLogSpace.listHeadD 0).comp houts).congr_fun fun n => ?_
    simp only [Function.comp_apply, Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
      List.headD_cons]
  have houtArgs : ComputableInLogSpace
      (fun n => ((n, 2 ^ logSpaceParam C n), ((C n).outputs 0).toNat))
      encUnary (encProd (encProd encNat encNat) encNat) :=
    ComputableInLogSpace.pair
      (ComputableInLogSpace.pair ComputableInLogSpace.id.unaryToBinary
        (ComputableInLogSpace.snd' hrPow))
      hout0
  have houtArgs_len : ∃ K, ∀ n,
      (encProd (encProd encNat encNat) encNat
        ((n, 2 ^ logSpaceParam C n), ((C n).outputs 0).toNat)).length ≤
        K * (Nat.log2 (encUnary n).length + 1) := by
    obtain ⟨Kr, hKr⟩ := hrPow_len
    let Kraw := (A + 1).size + 2 * e + 1
    refine ⟨7 + 2 * Kr + Kraw, fun n => ?_⟩
    have hnL : (encNat n).length ≤ Nat.log2 (encUnary n).length + 1 := by
      simpa only [encUnary_apply, List.length_replicate] using length_encNat_le_log2 (j := n) le_rfl
    have hpL : (encNat (2 ^ logSpaceParam C n)).length ≤ Kr * (Nat.log2 (encUnary n).length + 1) :=
      (length_le_encProd_right encNat encNat (logSpaceParam C n, 2 ^ logSpaceParam C n)).trans
        (hKr n)
    have ho_lt : ((C n).outputs 0).toNat < (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 :=
      lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.le_succ_of_le (inputs_add_size_le_rawLen C n))
    have hoL : (encNat ((C n).outputs 0).toNat).length ≤
        Kraw * (Nat.log2 (encUnary n).length + 1) := by
      have h1 : (encNat ((C n).outputs 0).toNat).length ≤
          (encNat ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1)).length := by
        simp only [length_encNat_eq_size]
        exact Nat.size_le_size ho_lt.le
      exact h1.trans (by simpa only [encUnary_apply, List.length_replicate] using
        length_encNat_le_of_le_mul_pow (hraw1_poly n))
    simp only [length_encProd]
    nlinarith
  have houtW : ComputableInLogSpace
      (fun n => mapWire mode n (logSpaceParam C n) 0 ((C n).outputs 0).toNat) encUnary encNat := by
    refine (comp_logSpace_of_length_log houtArgs houtArgs_len (mapWire0_inSpace mode)).congr_fun
      fun n => ?_
    dsimp only [mapWire, outOff, stageOffset]
    rw [two_pow_cube_stageShift, eight_mul_stageShift_eq_blockStride, Nat.add_zero]
  exact ComputableInLogSpace.listSingleton.comp houtW

/-- **Logspace uniformity certificate for `DLOGTIMEUniformNC.compiledCircuit` at `H = 0`**:
for any `L`-uniform extended-circuit family `C`, compiling `C n` with `r = logSpaceParam C n` and
`H = 0` produces a `ComputableInLogSpace` fan-in-2 De Morgan circuit family
(`encUnary → encCircuit 1`). -/
theorem computableInLogSpace_compiledCircuit (mode : ExtGateMode)
    (C : ∀ n, Circuit Unbounded.extSignature n 1)
    (hgen : ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1)) :
    ComputableInLogSpace
      (fun n =>
        (⟨n, compiledCircuit mode (C n) (four_le_logSpaceParam C n)
          (Nat.two_pow_pos _) (size_le_two_pow_logSpaceParam C n)⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  obtain ⟨hrPow, hrPow_len, A, e, hbounds⟩ := rPow_logSpace C hgen
  have htotal_un := totalGates_logSpace mode C hrPow hrPow_len fun n => (hbounds n).2
  have hgateFn_p := gateFn_logSpace mode C hgen hrPow hrPow_len hbounds
  have hcompileGates : ComputableInLogSpace
      (fun n => compileGates mode n (logSpaceParam C n) 0 (C n)) encUnary (encList encGate) :=
    ComputableInLogSpace.map_range .unary htotal_un hgateFn_p
  have houtList := outWire_logSpace mode C hgen hrPow hrPow_len fun n => (hbounds n).1
  have hfull : ComputableInLogSpace
      (fun n => (n, (compileGates mode n (logSpaceParam C n) 0 (C n),
        [mapWire mode n (logSpaceParam C n) 0 ((C n).outputs 0).toNat])))
      encUnary (encProd encUnary encCode) :=
    ComputableInLogSpace.pair ComputableInLogSpace.id
      (ComputableInLogSpace.pair hcompileGates houtList)
  refine hfull.congr fun n => ?_
  rw [encCircuit_apply, code_compiledCircuit]

/-! ### Part 4: `L`-uniform depth-reduction headlines via the shared compiler -/

/-- Unified `L`-uniform depth reduction via the shared power-of-2 compiler at `H = 0`:
every `L`-uniform `O((log n)^i)`-depth extended circuit family (`ExtGateMode.maj` or `.mod q`)
compiles in logarithmic space to an equivalent `L`-uniform `NC^{i+1}` De Morgan family. -/
theorem LogspaceUniformDepthClass_ext_subset_LogspaceUniformNC_succ (mode : ExtGateMode) (i : ℕ) :
    LogspaceUniformDepthClass mode.interp Unbounded.encExtOp (fun n => (Nat.log 2 n + 1) ^ i) ⊆
      LogspaceUniformNC (i + 1) := by
  rintro L ⟨C, hgen, d, hC⟩
  obtain ⟨A, e, hlen_raw⟩ := hgen.polyBounded_length.exists_le
  let D : ∀ n, Circuit signature n 1 := fun n =>
    compiledCircuit mode (C n) (four_le_logSpaceParam C n)
      (Nat.two_pow_pos _) (size_le_two_pow_logSpaceParam C n)
  let K_r : ℕ := (A + 1).size + 2 * e + 5
  have hr_le (n : ℕ) : logSpaceParam C n ≤ K_r * (Nat.log 2 n + 1) := by
    have hpos : 1 ≤ (n + 1) ^ e := Nat.one_le_pow e (n + 1) (Nat.succ_pos n)
    have hraw : (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1 ≤ (A + 1) * (n + 1) ^ e := by
      have h1 : (Unbounded.encExtCircuit 1 ⟨n, C n⟩).length ≤ A * (n + 1) ^ e := by
        simpa only [encUnary_apply, List.length_replicate] using hlen_raw n
      nlinarith
    have hsz : ((Unbounded.encExtCircuit 1 ⟨n, C n⟩).length + 1).size ≤
        ((A + 1).size + 2 * e + 1) * (Nat.log 2 n + 1) := by
      have h := length_encNat_le_of_le_mul_pow hraw
      rwa [length_encNat_eq_size, Nat.log2_eq_log_two] at h
    dsimp only [logSpaceParam, K_r]
    exact max_le (by nlinarith [Nat.succ_pos (Nat.log 2 n)])
      (hsz.trans (Nat.mul_le_mul_right _ (by omega)))
  let D_blk : ℕ :=
    match mode with
    | .mod (q' + 2) => 30 * K_r + (2 * K_r + 1) * (q' + 6) + 25
    | _ => 40 * K_r + 25
  have hD_blk (n : ℕ) : blockDepth mode (logSpaceParam C n) 0 ≤ D_blk * (Nat.log 2 n + 1) := by
    have hL : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    have hr := hr_le n
    cases mode with
    | maj => unfold blockDepth; dsimp only [D_blk]; nlinarith
    | mod q =>
      cases q with
      | zero => unfold blockDepth; dsimp only [D_blk]; nlinarith
      | succ q1 =>
        cases q1 with
        | zero => unfold blockDepth; dsimp only [D_blk]; nlinarith
        | succ q' => unfold blockDepth; dsimp only [D_blk]; nlinarith
  refine ⟨D, computableInLogSpace_compiledCircuit mode C hgen, D_blk * d,
    fun n => ⟨fun x => ?_, ?_⟩⟩
  · exact (eval_compiledCircuit mode (C n) (four_le_logSpaceParam C n) (Nat.two_pow_pos _)
      (inputs_add_size_lt_two_pow_logSpaceParam C n)
      (fanInAtMost_two_pow_logSpaceParam_sub_one C n) x).trans ((hC n).1 x)
  · calc (D n).depth
        ≤ blockDepth mode (logSpaceParam C n) 0 * (C n).depth :=
          depth_compiledCircuit_le mode (C n) (four_le_logSpaceParam C n) (Nat.two_pow_pos _)
            (inputs_add_size_lt_two_pow_logSpaceParam C n)
      _ ≤ (D_blk * (Nat.log 2 n + 1)) * (d * (Nat.log 2 n + 1) ^ i) :=
          Nat.mul_le_mul (hD_blk n) (hC n).2
      _ = D_blk * d * (Nat.log 2 n + 1) ^ (i + 1) := by rw [pow_succ']; ring

end Cslib.Circuits.Boolean.DLOGTIMEUniformNC
