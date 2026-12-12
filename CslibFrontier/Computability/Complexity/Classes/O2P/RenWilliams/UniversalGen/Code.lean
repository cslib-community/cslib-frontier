/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Ring

/-!
# Universal De Morgan Truth-Table Generator: Layout, Size Bounds, and Validity

This module defines the flat gate-list layout `rwGenCode` of the universal De Morgan truth-table
generator for Ren–Williams, proves its cubic size bound and well-formedness
(`isSome_ofCode_rwGenCode`), and packages the resulting certified circuit `rwGenCircuit`.

## Main definitions

* `Cslib.Complexity.RenWilliams.rwGateBudget`: gate-size budget `(2 * N) / (5 * (n + 1))` for
  `n`-input circuits encoded in `N = 2 ^ (n - 1)` bits.
* `Cslib.Complexity.RenWilliams.rwGenCode`: explicit gate list and output-wire list `(gates, outs)`
  evaluating an encoded `n`-input De Morgan circuit on all `2 * N = 2 ^ n` Boolean inputs.
* `Cslib.Complexity.RenWilliams.rwGenCircuit`: the certified
  `Circuit signature (2 ^ (n - 1)) (2 ^ n)` obtained from `rwGenCode` for every `n ≥ 6`.

## Main results

* `Cslib.Complexity.RenWilliams.rwCompactBudgetLe`: for `n ≥ 6`, the compact circuit description
  fits inside `N = 2 ^ (n - 1)` input bits (`n + rwGateBudget n N * (3 + 2 * n) ≤ N`).
* `Cslib.Complexity.RenWilliams.length_rwGenCode_fst`,
  `Cslib.Complexity.RenWilliams.length_rwGenCode_snd`,
  `Cslib.Complexity.RenWilliams.length_rwGenCode_le`: exact gate/output counts and the bound
  `|(rwGenCode n (2 ^ (n - 1))).1| ≤ 32 * (2 ^ n) ^ 3`.
* `Cslib.Complexity.RenWilliams.isSome_ofCode_rwGenCode`,
  `Cslib.Complexity.RenWilliams.code_rwGenCircuit`,
  `Cslib.Complexity.RenWilliams.size_rwGenCircuit_le`: well-formedness and cubic size bound of
  `rwGenCircuit`.

## Implementation notes

`rwGenCode n N` concatenates four contiguous gate blocks after the `N` input wires:

1. `rwConstBlock` (2 gates): constants `false` and `true` at wires `N` and `N + 1`.
2. `rwNegBlock N` (`N` gates): negations of all `N` input wires at wires `N + 2 .. 2 * N + 1`.
3. `rwEqBlock n N`: equality comparators testing each `n`-bit wire-pointer slot against every
   simulated wire index `u < rwNumWires n N`.
4. `rwEvalBlock n N`: for each input assignment `idx < 2 * N`, a block `rwIdxGates` that loads
   the `n` bits of `idx`, simulates `rwGateBudget n N` universal De Morgan gates via two one-hot
   selectors and a 15-gate opcode evaluator (`rwOpGates`), and selects the designated output wire.

Well-formedness (`Program.IsCodeFrom`) is proved compositionally block by block using
`Program.isCodeFrom_append` and constant-length `flatMap` induction (`isCodeFrom_flatMap_range`),
exposing the indexed gate-lookup lemmas needed by `UniversalGen.Completeness`.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Arithmetic budget and named blocks of `rwGenCode` -/

/-- Gate-size budget `(2 * N) / (5 * (n + 1))` for `n`-input circuits encoded in `N` bits. -/
@[expose] def rwGateBudget (n N : ℕ) : ℕ := (2 * N) / (5 * (n + 1))

private theorem two_mul_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : 2 * 2 ^ (n - 1) = 2 ^ n := by
  rw [← pow_succ', Nat.sub_add_cancel hn]

private theorem fifteen_mul_succ_le_two_pow {m : ℕ} (hm : 8 ≤ m) : 15 * (m + 1) ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm8 : 8 ≤ m
    · have hih := ih hm8
      rw [pow_succ]
      omega
    · have hm7 : m = 7 := by omega
      subst hm7
      decide

theorem rwCompactBudgetLe {n : ℕ} (hn : 6 ≤ n) :
    n + rwGateBudget n (2 ^ (n - 1)) * (3 + 2 * n) ≤ 2 ^ (n - 1) := by
  have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := two_mul_two_pow_sub_one (by omega)
  unfold rwGateBudget
  rw [h2pow]
  set s := 2 ^ n / (5 * (n + 1))
  have hsMul : s * (5 * (n + 1)) ≤ 2 ^ n := Nat.div_mul_le_self (2 ^ n) (5 * (n + 1))
  by_cases h6 : n = 6
  · subst h6
    decide
  · by_cases h7 : n = 7
    · subst h7
      decide
    · have hn8 : 8 ≤ n := by omega
      have hge15 : 15 * (n + 1) ≤ 2 ^ n := fifteen_mul_succ_le_two_pow hn8
      have hs3 : 3 ≤ s := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have h2nLe : 2 * n ≤ s * (n - 1) := by
        have hmul := Nat.mul_le_mul_right (n - 1) hs3
        omega
      have hfive : (n - 1) + (4 * n + 6) = 5 * (n + 1) := by omega
      have hdouble : 2 * (n + s * (3 + 2 * n)) ≤ 2 ^ n :=
        calc
          2 * (n + s * (3 + 2 * n)) = 2 * n + s * (4 * n + 6) := by ring
          _ ≤ s * (n - 1) + s * (4 * n + 6) := Nat.add_le_add_right h2nLe _
          _ = s * ((n - 1) + (4 * n + 6)) := (Nat.mul_add s _ _).symm
          _ = s * (5 * (n + 1)) := by rw [hfive]
          _ ≤ 2 ^ n := hsMul
      omega

/-- Wire index of constant `false` in `rwGenCode`. -/
@[expose] def rwConstFalse (N : ℕ) : ℕ := N
/-- Wire index of constant `true` in `rwGenCode`. -/
@[expose] def rwConstTrue (N : ℕ) : ℕ := N + 1
/-- Wire index of input bit `i` (positive if `b`, negated otherwise). -/
@[expose] def rwInLit (N i : ℕ) (b : Bool) : ℕ := if b then i else N + 2 + i
/-- Starting wire index of the equality-decoder block in `rwGenCode`. -/
@[expose] def rwEqBase (N : ℕ) : ℕ := 2 * N + 2
/-- Total number of simulated circuit wires `n + rwGateBudget n N`. -/
@[expose] def rwNumWires (n N : ℕ) : ℕ := n + rwGateBudget n N
/-- Number of wire-pointer equality slots `1 + 2 * rwGateBudget n N`. -/
@[expose] def rwNumEqSlots (n N : ℕ) : ℕ := 1 + 2 * rwGateBudget n N

/-- Starting input-bit position of pointer slot `slot` in the compact circuit encoding. -/
@[expose] def rwSlotBitBase (n slot : ℕ) : ℕ :=
  if slot = 0 then 0
  else
    let t := (slot - 1) / 2
    if (slot - 1) % 2 = 0 then n + t * (3 + 2 * n) + 3
    else n + t * (3 + 2 * n) + 3 + n

/-- Output wire index of the equality test `slot = u` in `rwGenCode`. -/
@[expose] def rwEqWire (n N slot u : ℕ) : ℕ :=
  rwEqBase N + (slot * rwNumWires n N + u) * n + (n - 1)

/-- Starting wire index of the truth-table evaluation block in `rwGenCode`. -/
@[expose] def rwEvalBase (n N : ℕ) : ℕ :=
  rwEqBase N + rwNumEqSlots n N * rwNumWires n N * n

/-- Number of gates per simulated gate in `rwGenCode`. -/
@[expose] def rwGateBlockLen (n N : ℕ) : ℕ := 4 * rwNumWires n N + 15

/-- Number of gates per input assignment `idx < 2 * N` in `rwGenCode`. -/
@[expose] def rwIdxBlockLen (n N : ℕ) : ℕ :=
  n + rwGateBudget n N * rwGateBlockLen n N + 2 * rwNumWires n N

/-- Starting wire index of the evaluation block for input `idx`. -/
@[expose] def rwIdxStart (n N idx : ℕ) : ℕ :=
  rwEvalBase n N + idx * rwIdxBlockLen n N

/-- Wire index holding simulated wire `u` during evaluation on input `idx`. -/
@[expose] def rwValWire (n N idx u : ℕ) : ℕ :=
  if u < n then rwIdxStart n N idx + u
  else rwIdxStart n N idx + n + (u - n) * rwGateBlockLen n N + (rwGateBlockLen n N - 1)

/-- Output wire index holding the simulated circuit output on input `idx`. -/
@[expose] def rwOutWire (n N idx : ℕ) : ℕ :=
  rwIdxStart n N idx + rwIdxBlockLen n N - 1

/-- Gate list testing whether the `n`-bit input slice at `base` equals `u`. -/
@[expose] def rwEqGates (N n start base u : ℕ) : List (Op × List ℕ) :=
  (List.range n).map fun r =>
    let prev := if r = 0 then rwConstTrue N else start + r - 1
    (Op.and, [prev, rwInLit N (base + r) (u.testBit r)])

/-- Gate list multiplexing simulated wire values `0 .. limit - 1` selected by `slot`. -/
@[expose] def rwSelectGates (n N idx slot limit start : ℕ) : List (Op × List ℕ) :=
  (List.range (rwNumWires n N)).flatMap fun u =>
    let wVal := if u < limit then rwValWire n N idx u else rwConstFalse N
    let andWire := start + 2 * u
    let prevOr := if u = 0 then rwConstFalse N else start + 2 * (u - 1) + 1
    [(Op.and, [rwEqWire n N slot u, wVal]), (Op.or, [prevOr, andWire])]

/-- Four-gate 2-to-1 multiplexer selecting `hi` when `sel` is `true` and `lo` otherwise. -/
@[expose] def rwMuxGates (start sel lo hi : ℕ) : List (Op × List ℕ) :=
  [(Op.not, [sel]), (Op.and, [start, lo]), (Op.and, [sel, hi]),
   (Op.or, [start + 1, start + 2])]

/-- Fifteen-gate universal De Morgan gate evaluator controlled by opcode bits `(op0, op1, op2)`. -/
@[expose] def rwOpGates (start op0 op1 op2 valA valB : ℕ) : List (Op × List ℕ) :=
  [(Op.not, [valA]), (Op.and, [valA, valB]), (Op.or, [valA, valB])] ++
  rwMuxGates (start + 3) op0 start (start + 1) ++
  rwMuxGates (start + 7) op1 op0 (start + 6) ++
  rwMuxGates (start + 11) op2 (start + 10) (start + 2)

/-- Gate list simulating gate `t` on input `idx` inside `rwGenCode`. -/
@[expose] def rwSimGateGates (n N idx t : ℕ) : List (Op × List ℕ) :=
  let W := rwNumWires n N
  let start := rwIdxStart n N idx + n + t * rwGateBlockLen n N
  let baseOp := n + t * (3 + 2 * n)
  rwSelectGates n N idx (1 + 2 * t) (n + t) start ++
  rwSelectGates n N idx (2 + 2 * t) (n + t) (start + 2 * W) ++
  rwOpGates (start + 4 * W) baseOp (baseOp + 1) (baseOp + 2)
    (start + 2 * W - 1) (start + 4 * W - 1)

/-- Gate list evaluating the encoded circuit on input assignment `idx`. -/
@[expose] def rwIdxGates (n N idx : ℕ) : List (Op × List ℕ) :=
  let W := rwNumWires n N
  let s := rwGateBudget n N
  ((List.range n).map fun r => (Op.const (idx.testBit r), [])) ++
  ((List.range s).flatMap fun t => rwSimGateGates n N idx t) ++
  rwSelectGates n N idx 0 W (rwIdxStart n N idx + n + s * rwGateBlockLen n N)

/-- Constant `false`/`true` gate block of `rwGenCode`. -/
@[expose] def rwConstBlock : List (Op × List ℕ) := [(Op.const false, []), (Op.const true, [])]
/-- Input-negation gate block of `rwGenCode`. -/
@[expose] def rwNegBlock (N : ℕ) : List (Op × List ℕ) := (List.range N).map fun i => (Op.not, [i])

/-- Equality-decoder gate block of `rwGenCode`. -/
@[expose] def rwEqBlock (n N : ℕ) : List (Op × List ℕ) :=
  (List.range (rwNumEqSlots n N)).flatMap fun slot =>
    (List.range (rwNumWires n N)).flatMap fun u =>
      rwEqGates N n (rwEqBase N + (slot * rwNumWires n N + u) * n) (rwSlotBitBase n slot) u

/-- Truth-table evaluation gate block of `rwGenCode`. -/
@[expose] def rwEvalBlock (n N : ℕ) : List (Op × List ℕ) :=
  (List.range (2 * N)).flatMap fun idx => rwIdxGates n N idx

/-- Circuit code `(gates, outputs)` for the universal De Morgan truth-table generator. -/
@[expose] def rwGenCode (n N : ℕ) : List (Op × List ℕ) × List ℕ :=
  (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N ++ rwEvalBlock n N,
    (List.range (2 * N)).map fun idx => rwOutWire n N idx)

/-! ### 2. Lengths, size bounds, and indexed gate lookup lemmas -/

section Lengths

variable (n N : ℕ)

/-- Bit offset of the left-argument wire-pointer slot for simulated gate `t`. -/
theorem rwSlotBitBase_left (t : ℕ) :
    rwSlotBitBase n (1 + 2 * t) = n + t * (3 + 2 * n) + 3 := by
  unfold rwSlotBitBase
  have hne : 1 + 2 * t ≠ 0 := by omega
  have hmod : (1 + 2 * t - 1) % 2 = 0 := by omega
  have hdiv : (1 + 2 * t - 1) / 2 = t := by omega
  rw [ite_eq_right hne]
  dsimp only
  rw [ite_eq_left hmod, hdiv]

/-- Bit offset of the right-argument wire-pointer slot for simulated gate `t`. -/
theorem rwSlotBitBase_right (t : ℕ) :
    rwSlotBitBase n (2 + 2 * t) = n + t * (3 + 2 * n) + 3 + n := by
  unfold rwSlotBitBase
  have hne : 2 + 2 * t ≠ 0 := by omega
  have hmod : (2 + 2 * t - 1) % 2 ≠ 0 := by omega
  have hdiv : (2 + 2 * t - 1) / 2 = t := by omega
  rw [ite_eq_right hne]
  dsimp only
  rw [ite_eq_right hmod, hdiv]

private theorem length_rwEqGates (start base u : ℕ) :
    (rwEqGates N n start base u).length = n := by
  simp [rwEqGates]

private theorem length_rwSelectGates (idx slot limit start : ℕ) :
    (rwSelectGates n N idx slot limit start).length = 2 * rwNumWires n N := by
  simp [rwSelectGates, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem length_rwOpGates (start op0 op1 op2 valA valB : ℕ) :
    (rwOpGates start op0 op1 op2 valA valB).length = 15 := rfl

private theorem length_rwSimGateGates (idx t : ℕ) :
    (rwSimGateGates n N idx t).length = rwGateBlockLen n N := by
  unfold rwSimGateGates rwGateBlockLen
  rw [List.length_append, List.length_append, length_rwSelectGates, length_rwSelectGates,
    length_rwOpGates]
  omega

private theorem length_rwIdxGates (idx : ℕ) :
    (rwIdxGates n N idx).length = rwIdxBlockLen n N := by
  unfold rwIdxGates rwIdxBlockLen
  simp [length_rwSimGateGates, length_rwSelectGates, List.length_flatMap, List.map_const',
    List.sum_replicate, Nat.add_assoc]

private theorem length_rwConstBlock : rwConstBlock.length = 2 := rfl

private theorem length_rwNegBlock : (rwNegBlock N).length = N := by
  simp [rwNegBlock]

private theorem length_rwEqBlock :
    (rwEqBlock n N).length = rwNumEqSlots n N * rwNumWires n N * n := by
  simp [rwEqBlock, List.length_flatMap, length_rwEqGates, List.map_const', List.sum_replicate,
    Nat.mul_assoc]

private theorem length_rwEvalBlock :
    (rwEvalBlock n N).length = 2 * N * rwIdxBlockLen n N := by
  simp [rwEvalBlock, List.length_flatMap, length_rwIdxGates, List.map_const', List.sum_replicate]

end Lengths

theorem length_rwGenCode_fst (n N : ℕ) :
    (rwGenCode n N).1.length =
      2 + N + rwNumEqSlots n N * rwNumWires n N * n + 2 * N * rwIdxBlockLen n N := by
  simp [rwGenCode, rwConstBlock, rwNegBlock, length_rwEqBlock, length_rwEvalBlock]
  ring

theorem length_rwGenCode_snd (n N : ℕ) : (rwGenCode n N).2.length = 2 * N := by
  simp [rwGenCode]

theorem length_rwGenCode_le {n : ℕ} (hn : 6 ≤ n) :
    (rwGenCode n (2 ^ (n - 1))).1.length ≤ 32 * (2 ^ n) ^ 3 := by
  set N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := two_mul_two_pow_sub_one (by omega)
  have hNpos : 1 ≤ N := Nat.one_le_two_pow
  have hbud := rwCompactBudgetLe hn
  set s := rwGateBudget n N
  have hn_le : n ≤ N := by omega
  have hs_le_N : s ≤ N := by
    have hmul : s * 1 ≤ s * (3 + 2 * n) := Nat.mul_le_mul_left s (by omega)
    omega
  -- Bound each block size by a clean multiple of powers of `N`.
  have hW : rwNumWires n N ≤ 2 * N := by
    unfold rwNumWires
    omega
  have hEqSlots : rwNumEqSlots n N ≤ 3 * N := by
    unfold rwNumEqSlots
    omega
  have hEqTot : rwNumEqSlots n N * rwNumWires n N * n ≤ 6 * N ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul hEqSlots hW) hn_le).trans_eq (by ring)
  have hGB : rwGateBlockLen n N ≤ 23 * N := by
    unfold rwGateBlockLen
    omega
  have hsGB : s * rwGateBlockLen n N ≤ 23 * N ^ 2 :=
    (Nat.mul_le_mul hs_le_N hGB).trans_eq (by ring)
  have hIdx : rwIdxBlockLen n N ≤ 28 * N ^ 2 := by
    unfold rwIdxBlockLen
    dsimp only [s] at hsGB
    have hN2 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    omega
  have h2NIdx : 2 * N * rwIdxBlockLen n N ≤ 56 * N ^ 3 :=
    (Nat.mul_le_mul_left (2 * N) hIdx).trans_eq (by ring)
  -- Combine all four blocks against `32 * (2 * N) ^ 3 = 256 * N ^ 3`.
  rw [length_rwGenCode_fst, ← h2N]
  have hN1 : N ≤ N ^ 3 := Nat.le_self_pow (by decide) N
  have h1N3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hNpos
  have hcube : (2 * N) ^ 3 = 8 * N ^ 3 := by ring
  rw [hcube]
  omega

section Lookup

variable (n N : ℕ)

/-- Gate `0` of `rwGenCode` is the constant-`false` gate. -/
theorem rwGenCode_getElem?_const0 :
    (rwGenCode n N).1[0]? = some (Op.const false, []) := by
  simp [rwGenCode, rwConstBlock]

/-- Gate `1` of `rwGenCode` is the constant-`true` gate. -/
theorem rwGenCode_getElem?_const1 :
    (rwGenCode n N).1[1]? = some (Op.const true, []) := by
  simp [rwGenCode, rwConstBlock]

/-- Gate `2 + i` (`i < N`) of `rwGenCode` negates input wire `i`. -/
theorem rwGenCode_getElem?_neg (i : ℕ) (hi : i < N) :
    (rwGenCode n N).1[2 + i]? = some (Op.not, [i]) := by
  unfold rwGenCode
  have h1 : 2 + i < (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N).length := by
    simp [rwConstBlock, rwNegBlock]
    omega
  have h2 : 2 + i < (rwConstBlock ++ rwNegBlock N).length := by
    simp [rwConstBlock, rwNegBlock]
    omega
  rw [List.getElem?_append_left h1, List.getElem?_append_left h2,
    List.getElem?_append_right (by simp [rwConstBlock])]
  simp [rwConstBlock, rwNegBlock, hi]

/-- Gate lookup inside the equality-comparator block `rwEqBlock` of `rwGenCode`. -/
theorem rwGenCode_getElem?_eq (slot u r : ℕ)
    (hslot : slot < rwNumEqSlots n N) (hu : u < rwNumWires n N) (hr : r < n) :
    (rwGenCode n N).1[2 + N + (slot * rwNumWires n N + u) * n + r]? =
      some (Op.and, [if r = 0 then rwConstTrue N
        else rwEqBase N + (slot * rwNumWires n N + u) * n + r - 1,
        rwInLit N (rwSlotBitBase n slot + r) (u.testBit r)]) := by
  set W := rwNumWires n N
  have h1 : (slot * W + u) * n + r < rwNumEqSlots n N * rwNumWires n N * n := by
    have ha : slot * W + u < rwNumEqSlots n N * W := by
      have hmul := Nat.mul_le_mul_right W hslot
      rw [Nat.add_one_mul] at hmul
      omega
    have hb := Nat.mul_le_mul_right n ha
    rw [Nat.add_one_mul] at hb
    dsimp only [W] at hb ⊢
    omega
  unfold rwGenCode
  dsimp only
  have hlt_pre : 2 + N + (slot * W + u) * n + r <
      (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N).length := by
    simp [rwConstBlock, rwNegBlock, length_rwEqBlock]
    omega
  have hge_neg : (rwConstBlock ++ rwNegBlock N).length ≤ 2 + N + (slot * W + u) * n + r := by
    simp [rwConstBlock, rwNegBlock]
    omega
  rw [List.getElem?_append_left hlt_pre, List.getElem?_append_right hge_neg]
  have hsub : 2 + N + (slot * W + u) * n + r - (rwConstBlock ++ rwNegBlock N).length =
      slot * (W * n) + (u * n + r) := by
    rw [List.length_append, length_rwConstBlock, length_rwNegBlock]
    ring_nf
    omega
  rw [hsub]
  have hinner_len (sl : ℕ) :
      ((List.range W).flatMap fun u' =>
        rwEqGates N n (rwEqBase N + (sl * W + u') * n) (rwSlotBitBase n sl) u').length = W * n := by
    simp [List.length_flatMap, length_rwEqGates, List.map_const', List.sum_replicate]
  have hu_rem : u * n + r < W * n := by
    have hmul := Nat.mul_le_mul_right n hu
    rw [Nat.add_one_mul] at hmul
    omega
  unfold rwEqBlock
  rw [List.getElem?_flatMap_mul_add (List.range (rwNumEqSlots n N)) _ (W * n)
    (fun sl _ => hinner_len sl) (by simpa using hslot) hu_rem]
  simp only [List.getElem_range]
  rw [List.getElem?_flatMap_mul_add (List.range W) _ n (fun _ _ => length_rwEqGates ..)
    (by simpa using hu) hr]
  simp [rwEqGates, hr]

private theorem rwGenCode_getElem?_eval (idx rem : ℕ)
    (hidx : idx < 2 * N) (hrem : rem < rwIdxBlockLen n N) :
    (rwGenCode n N).1[rwIdxStart n N idx - N + rem]? = (rwIdxGates n N idx)[rem]? := by
  have hpre : (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N).length = rwEvalBase n N - N := by
    simp [rwConstBlock, rwNegBlock, length_rwEqBlock, rwEvalBase, rwEqBase]
    omega
  unfold rwGenCode
  dsimp only
  have hge : (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N).length ≤
      rwIdxStart n N idx - N + rem := by
    rw [hpre]
    unfold rwIdxStart rwEvalBase rwEqBase
    omega
  rw [List.getElem?_append_right hge]
  have hsub : rwIdxStart n N idx - N + rem -
      (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N).length =
      idx * rwIdxBlockLen n N + rem := by
    rw [hpre]
    unfold rwIdxStart rwEvalBase rwEqBase
    omega
  rw [hsub]
  unfold rwEvalBlock
  rw [List.getElem?_flatMap_mul_add (List.range (2 * N)) _ (rwIdxBlockLen n N)
    (fun _ _ => length_rwIdxGates n N _) (by simpa using hidx) hrem]
  simp

/-- Even gate lookup in the one-hot wire selector `rwSelectGates`. -/
theorem rwSelectGates_getElem?_even (idx slot limit start u : ℕ)
    (hu : u < rwNumWires n N) :
    (rwSelectGates n N idx slot limit start)[2 * u]? =
      some (Op.and, [rwEqWire n N slot u,
        if u < limit then rwValWire n N idx u else rwConstFalse N]) := by
  unfold rwSelectGates
  have hidx : 2 * u = u * 2 + 0 := by omega
  rw [hidx, List.getElem?_flatMap_mul_add (List.range (rwNumWires n N)) _ 2 (fun _ _ => rfl)
    (by simpa using hu) (by omega)]
  simp

/-- Odd gate lookup in the one-hot wire selector `rwSelectGates`. -/
theorem rwSelectGates_getElem?_odd (idx slot limit start u : ℕ)
    (hu : u < rwNumWires n N) :
    (rwSelectGates n N idx slot limit start)[2 * u + 1]? =
      some (Op.or, [if u = 0 then rwConstFalse N else start + 2 * (u - 1) + 1,
        start + 2 * u]) := by
  unfold rwSelectGates
  have hidx : 2 * u + 1 = u * 2 + 1 := by omega
  rw [hidx, List.getElem?_flatMap_mul_add (List.range (rwNumWires n N)) _ 2 (fun _ _ => rfl)
    (by simpa using hu) (by omega)]
  simp

/-- Input-bit constant gate lookup in `rwGenCode` for input assignment `idx` and bit `u < n`. -/
theorem rwGenCode_getElem?_idxInput (idx u : ℕ) (hidx : idx < 2 * N) (hu : u < n) :
    (rwGenCode n N).1[rwIdxStart n N idx - N + u]? = some (Op.const (idx.testBit u), []) := by
  have hrem : u < rwIdxBlockLen n N := by
    unfold rwIdxBlockLen
    omega
  rw [rwGenCode_getElem?_eval n N idx u hidx hrem]
  unfold rwIdxGates
  have hlen_i :
      ((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))).length = n := by
    simp
  have hlt1 : u < (((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))) ++
      ((List.range (rwGateBudget n N)).flatMap fun t => rwSimGateGates n N idx t)).length := by
    rw [List.length_append, hlen_i]
    omega
  rw [List.getElem?_append_left hlt1, List.getElem?_append_left (hlen_i.symm ▸ hu)]
  simp [hu]

/-- Gate lookup inside simulated gate block `t` of `rwGenCode` for input assignment `idx`. -/
theorem rwGenCode_getElem?_simGate (idx t off : ℕ) (hidx : idx < 2 * N)
    (ht : t < rwGateBudget n N) (hoff : off < rwGateBlockLen n N) :
    (rwGenCode n N).1[rwIdxStart n N idx + n + t * rwGateBlockLen n N - N + off]? =
      (rwSimGateGates n N idx t)[off]? := by
  have hmul : (t + 1) * rwGateBlockLen n N ≤ rwGateBudget n N * rwGateBlockLen n N :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
  rw [Nat.add_one_mul] at hmul
  have hrem : n + t * rwGateBlockLen n N + off < rwIdxBlockLen n N := by
    unfold rwIdxBlockLen
    omega
  have haddr : rwIdxStart n N idx + n + t * rwGateBlockLen n N - N + off =
      rwIdxStart n N idx - N + (n + t * rwGateBlockLen n N + off) := by
    unfold rwIdxStart rwEvalBase rwEqBase
    omega
  rw [haddr, rwGenCode_getElem?_eval n N idx (n + t * rwGateBlockLen n N + off) hidx hrem]
  unfold rwIdxGates
  have hlen_i :
      ((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))).length = n := by
    simp
  have hlen_s : ((List.range (rwGateBudget n N)).flatMap fun t' =>
      rwSimGateGates n N idx t').length = rwGateBudget n N * rwGateBlockLen n N := by
    simp [List.length_flatMap, length_rwSimGateGates, List.map_const', List.sum_replicate]
  have hsub : n + t * rwGateBlockLen n N + off - n = t * rwGateBlockLen n N + off := by omega
  have hlt1 : n + t * rwGateBlockLen n N + off <
      (((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))) ++
        ((List.range (rwGateBudget n N)).flatMap fun t' => rwSimGateGates n N idx t')).length := by
    rw [List.length_append, hlen_i, hlen_s]
    omega
  have hge_i :
      ((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))).length ≤
        n + t * rwGateBlockLen n N + off := by
    rw [hlen_i]
    omega
  rw [List.getElem?_append_left hlt1, List.getElem?_append_right hge_i, hlen_i, hsub,
    List.getElem?_flatMap_mul_add (List.range (rwGateBudget n N)) _ (rwGateBlockLen n N)
      (fun _ _ => length_rwSimGateGates n N idx _) (by simpa using ht) hoff]
  simp

/-- Gate lookup inside the output-wire selector block of `rwGenCode`. -/
theorem rwGenCode_getElem?_outSelect (idx off : ℕ) (hidx : idx < 2 * N)
    (hoff : off < 2 * rwNumWires n N) :
    (rwGenCode n N).1[
        rwIdxStart n N idx + n + rwGateBudget n N * rwGateBlockLen n N - N + off]? =
      (rwSelectGates n N idx 0 (rwNumWires n N)
        (rwIdxStart n N idx + n + rwGateBudget n N * rwGateBlockLen n N))[off]? := by
  have hrem : n + rwGateBudget n N * rwGateBlockLen n N + off < rwIdxBlockLen n N := by
    unfold rwIdxBlockLen
    omega
  have haddr : rwIdxStart n N idx + n + rwGateBudget n N * rwGateBlockLen n N - N + off =
      rwIdxStart n N idx - N + (n + rwGateBudget n N * rwGateBlockLen n N + off) := by
    unfold rwIdxStart rwEvalBase rwEqBase
    omega
  rw [haddr, rwGenCode_getElem?_eval n N idx _ hidx hrem]
  unfold rwIdxGates
  have hlen_i :
      ((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))).length = n := by
    simp
  have hlen_s : ((List.range (rwGateBudget n N)).flatMap fun t' =>
      rwSimGateGates n N idx t').length = rwGateBudget n N * rwGateBlockLen n N := by
    simp [List.length_flatMap, length_rwSimGateGates, List.map_const', List.sum_replicate]
  have hsub :
      n + rwGateBudget n N * rwGateBlockLen n N + off -
        (n + rwGateBudget n N * rwGateBlockLen n N) = off := by omega
  have hge_is :
      (((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))) ++
        ((List.range (rwGateBudget n N)).flatMap fun t' => rwSimGateGates n N idx t')).length ≤
        n + rwGateBudget n N * rwGateBlockLen n N + off := by
    rw [List.length_append, hlen_i, hlen_s]
    omega
  rw [List.getElem?_append_right hge_is, List.length_append, hlen_i, hlen_s, hsub]

/-- Gate lookup inside the first argument selector of `rwSimGateGates`. -/
theorem rwSimGateGates_getElem?_selA (idx t off : ℕ) (hoff : off < 2 * rwNumWires n N) :
    (rwSimGateGates n N idx t)[off]? =
      (rwSelectGates n N idx (1 + 2 * t) (n + t)
        (rwIdxStart n N idx + n + t * rwGateBlockLen n N))[off]? := by
  unfold rwSimGateGates
  dsimp only
  set st := rwIdxStart n N idx + n + t * rwGateBlockLen n N
  have h12 : off < (rwSelectGates n N idx (1 + 2 * t) (n + t) st ++
      rwSelectGates n N idx (2 + 2 * t) (n + t) (st + 2 * rwNumWires n N)).length := by
    rw [List.length_append, length_rwSelectGates, length_rwSelectGates]
    omega
  rw [List.getElem?_append_left h12,
    List.getElem?_append_left ((length_rwSelectGates n N idx (1 + 2 * t) (n + t) st).symm ▸ hoff)]

/-- Gate lookup inside the second argument selector of `rwSimGateGates`. -/
theorem rwSimGateGates_getElem?_selB (idx t off : ℕ) (hoff : off < 2 * rwNumWires n N) :
    (rwSimGateGates n N idx t)[2 * rwNumWires n N + off]? =
      (rwSelectGates n N idx (2 + 2 * t) (n + t)
        (rwIdxStart n N idx + n + t * rwGateBlockLen n N + 2 * rwNumWires n N))[off]? := by
  unfold rwSimGateGates
  dsimp only
  set st := rwIdxStart n N idx + n + t * rwGateBlockLen n N
  have h12 : 2 * rwNumWires n N + off < (rwSelectGates n N idx (1 + 2 * t) (n + t) st ++
      rwSelectGates n N idx (2 + 2 * t) (n + t) (st + 2 * rwNumWires n N)).length := by
    rw [List.length_append, length_rwSelectGates, length_rwSelectGates]
    omega
  have hge1 : (rwSelectGates n N idx (1 + 2 * t) (n + t) st).length ≤ 2 * rwNumWires n N + off := by
    rw [length_rwSelectGates]
    omega
  have hsub : 2 * rwNumWires n N + off - 2 * rwNumWires n N = off := by omega
  rw [List.getElem?_append_left h12, List.getElem?_append_right hge1, length_rwSelectGates, hsub]

/-- Gate lookup inside the opcode evaluator of `rwSimGateGates`. -/
theorem rwSimGateGates_getElem?_op (idx t k : ℕ) :
    (rwSimGateGates n N idx t)[4 * rwNumWires n N + k]? =
      (rwOpGates (rwIdxStart n N idx + n + t * rwGateBlockLen n N + 4 * rwNumWires n N)
        (n + t * (3 + 2 * n)) (n + t * (3 + 2 * n) + 1) (n + t * (3 + 2 * n) + 2)
        (rwIdxStart n N idx + n + t * rwGateBlockLen n N + 2 * rwNumWires n N - 1)
        (rwIdxStart n N idx + n + t * rwGateBlockLen n N + 4 * rwNumWires n N - 1))[k]? := by
  unfold rwSimGateGates
  dsimp only
  set st := rwIdxStart n N idx + n + t * rwGateBlockLen n N
  have hlen12 : (rwSelectGates n N idx (1 + 2 * t) (n + t) st ++
      rwSelectGates n N idx (2 + 2 * t) (n + t) (st + 2 * rwNumWires n N)).length =
      4 * rwNumWires n N := by
    rw [List.length_append, length_rwSelectGates, length_rwSelectGates]
    omega
  have hge12 : (rwSelectGates n N idx (1 + 2 * t) (n + t) st ++
      rwSelectGates n N idx (2 + 2 * t) (n + t) (st + 2 * rwNumWires n N)).length ≤
      4 * rwNumWires n N + k := by
    rw [hlen12]
    omega
  have hsub : 4 * rwNumWires n N + k - 4 * rwNumWires n N = k := by omega
  rw [List.getElem?_append_right hge12, hlen12, hsub]

end Lookup

/-! ### 3. Compositional well-formedness (`isSome_ofCode_rwGenCode`) and `rwGenCircuit` -/

/-- Every equality-comparator pointer slot lies inside the `2 ^ (n - 1)` input bits. -/
theorem rwSlotBitBase_add_le {n : ℕ} (hn : 6 ≤ n) {slot : ℕ}
    (hslot : slot < rwNumEqSlots n (2 ^ (n - 1))) :
    rwSlotBitBase n slot + n ≤ 2 ^ (n - 1) := by
  have hbud := rwCompactBudgetLe hn
  unfold rwSlotBitBase
  unfold rwNumEqSlots at hslot
  split_ifs with h0 h1
  · omega
  · have ht : (slot - 1) / 2 + 1 ≤ rwGateBudget n (2 ^ (n - 1)) := by omega
    have hm := Nat.mul_le_mul_right (3 + 2 * n) ht
    rw [Nat.add_one_mul] at hm
    dsimp only
    omega
  · have ht : (slot - 1) / 2 + 1 ≤ rwGateBudget n (2 ^ (n - 1)) := by omega
    have hm := Nat.mul_le_mul_right (3 + 2 * n) ht
    rw [Nat.add_one_mul] at hm
    dsimp only
    omega

private theorem rwEqWire_lt_rwEvalBase {n N slot u : ℕ} (hn : 0 < n)
    (hslot : slot < rwNumEqSlots n N) (hu : u < rwNumWires n N) :
    rwEqWire n N slot u < rwEvalBase n N := by
  unfold rwEqWire rwEvalBase
  have ha : slot * rwNumWires n N + u < rwNumEqSlots n N * rwNumWires n N := by
    have hmul := Nat.mul_le_mul_right (rwNumWires n N) hslot
    rw [Nat.add_one_mul] at hmul
    omega
  have hb := Nat.mul_le_mul_right n ha
  rw [Nat.add_one_mul] at hb
  omega

private theorem isCodeFrom_map_range {N m k : ℕ} {f : ℕ → Op × List ℕ}
    (hok : ∀ i < m, (f i).2.length = signature.Arity (f i).1 ∧ ∀ w ∈ (f i).2, w < N + k + i) :
    Program.IsCodeFrom signature N k ((List.range m).map f) := by
  refine Program.isCodeFrom_of_getElem fun j hj => ?_
  have hjm : j < m := by simpa using hj
  simpa [List.getElem_map, List.getElem_range] using hok j hjm

private theorem isCodeFrom_cons_const {N k : ℕ} {b : Bool} {rest : List (Op × List ℕ)}
    (hrest : Program.IsCodeFrom signature N (k + 1) rest) :
    Program.IsCodeFrom signature N k ((Op.const b, []) :: rest) :=
  (Program.isCodeFrom_cons (σ := signature) k (Op.const b, []) rest).mpr ⟨⟨rfl, by simp⟩, hrest⟩

private theorem isCodeFrom_cons_not {N k a : ℕ} {rest : List (Op × List ℕ)}
    (ha : a < N + k) (hrest : Program.IsCodeFrom signature N (k + 1) rest) :
    Program.IsCodeFrom signature N k ((Op.not, [a]) :: rest) :=
  (Program.isCodeFrom_cons (σ := signature) k (Op.not, [a]) rest).mpr
    ⟨⟨rfl, fun w hw => by
      rw [List.mem_singleton.mp hw]
      exact ha⟩, hrest⟩

private theorem isCodeFrom_cons_bin {N k a b : ℕ} {op : Op} (hop : signature.Arity op = 2)
    {rest : List (Op × List ℕ)} (ha : a < N + k) (hb : b < N + k)
    (hrest : Program.IsCodeFrom signature N (k + 1) rest) :
    Program.IsCodeFrom signature N k ((op, [a, b]) :: rest) :=
  (Program.isCodeFrom_cons (σ := signature) k (op, [a, b]) rest).mpr
    ⟨⟨hop.symm, fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ha
      · exact hb⟩, hrest⟩

private theorem isCodeFrom_flatMap_range {N m k K : ℕ} {f : ℕ → List (Op × List ℕ)}
    (hlen : ∀ i < m, (f i).length = K)
    (hok : ∀ i < m, Program.IsCodeFrom signature N (k + i * K) (f i)) :
    Program.IsCodeFrom signature N k ((List.range m).flatMap f) := by
  induction m with
  | zero =>
    rw [List.range_zero, List.flatMap_nil]
    exact Program.isCodeFrom_nil k
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Program.isCodeFrom_append]
    have hpref_len : ((List.range m).flatMap f).length = m * K := by
      rw [List.length_flatMap,
        List.map_congr_left fun i hi => hlen i (Nat.lt_succ_of_lt (List.mem_range.mp hi))]
      simp [List.map_const', List.sum_replicate]
    refine ⟨ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi))
      (fun i hi => hok i (Nat.lt_succ_of_lt hi)), ?_⟩
    rw [hpref_len]
    exact hok m (Nat.lt_succ_self m)

private theorem isCodeFrom_rwEqGates {N n k start base u : ℕ}
    (hstart : N + k = start) (hge : rwEqBase N ≤ start) (hbase : base + n ≤ N) :
    Program.IsCodeFrom signature N k (rwEqGates N n start base u) := by
  refine isCodeFrom_map_range fun r hr => ⟨rfl, fun w hw => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  unfold rwEqBase at hge
  rcases hw with rfl | rfl
  · unfold rwConstTrue
    split_ifs <;> omega
  · unfold rwInLit
    cases u.testBit r <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem isCodeFrom_rwEqBlock {n : ℕ} (hn : 6 ≤ n) :
    Program.IsCodeFrom signature (2 ^ (n - 1)) (2 + 2 ^ (n - 1)) (rwEqBlock n (2 ^ (n - 1))) := by
  set N := 2 ^ (n - 1)
  set W := rwNumWires n N
  unfold rwEqBlock
  refine isCodeFrom_flatMap_range (K := W * n) (fun slot _ => ?_) (fun slot hslot => ?_)
  · dsimp only [W]
    simp [List.length_flatMap, length_rwEqGates, List.map_const', List.sum_replicate]
  · refine isCodeFrom_flatMap_range (K := n) (fun u _ => length_rwEqGates n N ..) fun u _ => ?_
    refine isCodeFrom_rwEqGates ?_ ?_ (rwSlotBitBase_add_le hn hslot)
    · unfold rwEqBase
      ring
    · omega

private theorem isCodeFrom_rwSelectGates {n N idx slot limit start k : ℕ}
    (hn : 0 < n) (hslot : slot < rwNumEqSlots n N)
    (hstart : N + k = start) (hst : rwEvalBase n N ≤ start)
    (hval : ∀ u < limit, rwValWire n N idx u < start) :
    Program.IsCodeFrom signature N k (rwSelectGates n N idx slot limit start) := by
  unfold rwSelectGates
  refine isCodeFrom_flatMap_range (K := 2) (fun _ _ => rfl) fun u hu => ?_
  have heq_lt : rwEqWire n N slot u < start := (rwEqWire_lt_rwEvalBase hn hslot hu).trans_le hst
  have hcf_lt : rwConstFalse N < start := by
    unfold rwConstFalse rwEvalBase rwEqBase at *
    omega
  refine isCodeFrom_cons_bin rfl (by omega) ?_
    (isCodeFrom_cons_bin rfl ?_ (by omega) (Program.isCodeFrom_nil _))
  · split_ifs with hul
    · have hv := hval u hul
      omega
    · omega
  · split_ifs <;> omega

private theorem isCodeFrom_rwMuxGates {N k start sel lo hi : ℕ}
    (hstart : N + k = start) (hsel : sel < start) (hlo : lo < start) (hhi : hi < start) :
    Program.IsCodeFrom signature N k (rwMuxGates start sel lo hi) :=
  isCodeFrom_cons_not (by omega)
    (isCodeFrom_cons_bin rfl (by omega) (by omega)
      (isCodeFrom_cons_bin rfl (by omega) (by omega)
        (isCodeFrom_cons_bin rfl (by omega) (by omega) (Program.isCodeFrom_nil _))))

private theorem isCodeFrom_rwOpGates {N k start op0 op1 op2 valA valB : ℕ}
    (hstart : N + k = start) (h0 : op0 < start) (h1 : op1 < start) (h2 : op2 < start)
    (hvA : valA < start) (hvB : valB < start) :
    Program.IsCodeFrom signature N k (rwOpGates start op0 op1 op2 valA valB) := by
  unfold rwOpGates
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append, Program.isCodeFrom_append]
  have hhead : Program.IsCodeFrom signature N k
      [(Op.not, [valA]), (Op.and, [valA, valB]), (Op.or, [valA, valB])] :=
    isCodeFrom_cons_not (by omega)
      (isCodeFrom_cons_bin rfl (by omega) (by omega)
        (isCodeFrom_cons_bin rfl (by omega) (by omega) (Program.isCodeFrom_nil _)))
  refine ⟨⟨⟨hhead, ?_⟩, ?_⟩, ?_⟩ <;>
    · refine isCodeFrom_rwMuxGates ?_ (by omega) (by omega) (by omega)
      simp only [rwMuxGates, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem isCodeFrom_rwSimGateGates {n : ℕ} (hn : 6 ≤ n) (idx t k : ℕ)
    (ht : t < rwGateBudget n (2 ^ (n - 1)))
    (hk : 2 ^ (n - 1) + k =
      rwIdxStart n (2 ^ (n - 1)) idx + n + t * rwGateBlockLen n (2 ^ (n - 1))) :
    Program.IsCodeFrom signature (2 ^ (n - 1)) k (rwSimGateGates n (2 ^ (n - 1)) idx t) := by
  set N := 2 ^ (n - 1)
  set W := rwNumWires n N
  set st := rwIdxStart n N idx + n + t * rwGateBlockLen n N
  have hWpos : 0 < W := by
    dsimp only [W, rwNumWires]
    omega
  have hGBpos : 0 < rwGateBlockLen n N := by
    unfold rwGateBlockLen
    omega
  have hval_lt : ∀ u < n + t, rwValWire n N idx u < st := by
    intro u hu
    unfold rwValWire
    split_ifs with hun
    · dsimp only [st]
      omega
    · have hmul := Nat.mul_le_mul_right (rwGateBlockLen n N) (by omega : u - n + 1 ≤ t)
      rw [Nat.add_one_mul] at hmul
      dsimp only [st]
      omega
  have hst_ge : rwEvalBase n N ≤ st := by
    dsimp only [st, rwIdxStart]
    omega
  have hbud : n + rwGateBudget n N * (3 + 2 * n) ≤ N := rwCompactBudgetLe hn
  have hbaseOp : n + t * (3 + 2 * n) + 2 < N := by
    have hmul := Nat.mul_le_mul_right (3 + 2 * n) (Nat.succ_le_of_lt ht)
    rw [Nat.add_one_mul] at hmul
    omega
  have hN_le : N ≤ st := by
    dsimp only [st, rwIdxStart, rwEvalBase, rwEqBase]
    omega
  unfold rwSimGateGates
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append, List.length_append,
    length_rwSelectGates, length_rwSelectGates]
  have hslotA : 1 + 2 * t < rwNumEqSlots n N := by
    unfold rwNumEqSlots
    omega
  have hslotB : 2 + 2 * t < rwNumEqSlots n N := by
    unfold rwNumEqSlots
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact isCodeFrom_rwSelectGates (by omega) hslotA hk hst_ge hval_lt
  · exact isCodeFrom_rwSelectGates (by omega) hslotB (by omega)
      (hst_ge.trans (Nat.le_add_right _ _))
      (fun u hu => (hval_lt u hu).trans_le (Nat.le_add_right _ _))
  · exact isCodeFrom_rwOpGates (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem isCodeFrom_rwIdxGates {n : ℕ} (hn : 6 ≤ n) (idx k : ℕ)
    (hk : 2 ^ (n - 1) + k = rwIdxStart n (2 ^ (n - 1)) idx) :
    Program.IsCodeFrom signature (2 ^ (n - 1)) k (rwIdxGates n (2 ^ (n - 1)) idx) := by
  set N := 2 ^ (n - 1)
  set s := rwGateBudget n N
  set W := rwNumWires n N
  have hk' : N + k = rwIdxStart n N idx := hk
  unfold rwIdxGates
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
  have hlen_i :
      ((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))).length = n := by
    simp
  have hlen_s : ((List.range s).flatMap fun t => rwSimGateGates n N idx t).length =
      s * rwGateBlockLen n N := by
    simp [List.length_flatMap, length_rwSimGateGates, List.map_const', List.sum_replicate]
  refine ⟨⟨isCodeFrom_map_range fun _ _ => ⟨rfl, by simp⟩, ?_⟩, ?_⟩
  · rw [hlen_i]
    refine isCodeFrom_flatMap_range (K := rwGateBlockLen n N)
      (fun t _ => length_rwSimGateGates n N idx t) fun t ht => ?_
    exact isCodeFrom_rwSimGateGates hn idx t (k + n + t * rwGateBlockLen n N) ht (by
      dsimp only [N] at hk' ⊢
      omega)
  · rw [List.length_append, hlen_i, hlen_s]
    have hval_lt :
        ∀ u < W, rwValWire n N idx u < rwIdxStart n N idx + n + s * rwGateBlockLen n N := by
      intro u hu
      unfold rwValWire
      split_ifs with hun
      · omega
      · have hu_le : u - n + 1 ≤ s := by
          dsimp only [W, rwNumWires] at hu
          omega
        have hmul := Nat.mul_le_mul_right (rwGateBlockLen n N) hu_le
        rw [Nat.add_one_mul] at hmul
        have hpos : 0 < rwGateBlockLen n N := by
          unfold rwGateBlockLen
          omega
        omega
    have hslot0 : 0 < rwNumEqSlots n N := by
      unfold rwNumEqSlots
      omega
    have hstartO : N + (k + (n + s * rwGateBlockLen n N)) =
        rwIdxStart n N idx + n + rwGateBudget n N * rwGateBlockLen n N := by
      dsimp only [s]
      omega
    have hstO_ge : rwEvalBase n N ≤
        rwIdxStart n N idx + n + rwGateBudget n N * rwGateBlockLen n N := by
      unfold rwIdxStart
      omega
    exact isCodeFrom_rwSelectGates (by omega) hslot0 hstartO hstO_ge hval_lt

theorem isSome_ofCode_rwGenCode {n : ℕ} (hn : 6 ≤ n) :
    (Circuit.ofCode (σ := signature) (2 ^ (n - 1)) (2 ^ n)
      (rwGenCode n (2 ^ (n - 1)))).isSome := by
  set N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := two_mul_two_pow_sub_one (by omega)
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨?_, by rw [length_rwGenCode_snd, h2N], ?_⟩
  · -- Verify `Program.IsCodeFrom` across the four concatenated gate blocks.
    unfold rwGenCode
    dsimp only
    rw [Program.isCodeFrom_append, Program.isCodeFrom_append, Program.isCodeFrom_append]
    have hconst : Program.IsCodeFrom signature N 0 rwConstBlock :=
      isCodeFrom_cons_const (isCodeFrom_cons_const (Program.isCodeFrom_nil _))
    have hneg : Program.IsCodeFrom signature N (0 + rwConstBlock.length) (rwNegBlock N) := by
      refine isCodeFrom_map_range fun i hi => ⟨rfl, fun w hw => ?_⟩
      rw [List.mem_singleton.mp hw]
      omega
    have heq : Program.IsCodeFrom signature N (0 + (rwConstBlock ++ rwNegBlock N).length)
        (rwEqBlock n N) := by
      have hlen : 0 + (rwConstBlock ++ rwNegBlock N).length = 2 + N := by
        simp [rwConstBlock, rwNegBlock]
        omega
      rw [hlen]
      exact isCodeFrom_rwEqBlock hn
    have heval : Program.IsCodeFrom signature N
        (0 + (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N).length) (rwEvalBlock n N) := by
      unfold rwEvalBlock
      refine isCodeFrom_flatMap_range (K := rwIdxBlockLen n N)
        (fun idx _ => length_rwIdxGates n N idx) fun idx _ => ?_
      refine isCodeFrom_rwIdxGates hn idx _ ?_
      dsimp only [N]
      rw [List.length_append, List.length_append, length_rwConstBlock, length_rwNegBlock,
        length_rwEqBlock]
      unfold rwIdxStart rwEvalBase rwEqBase
      omega
    exact ⟨⟨⟨hconst, hneg⟩, heq⟩, heval⟩
  · -- Verify every output wire lies strictly below `N + |(rwGenCode n N).1|`.
    intro o ho
    simp only [rwGenCode, List.mem_map, List.mem_range] at ho
    obtain ⟨idx, hidx, rfl⟩ := ho
    rw [length_rwGenCode_fst]
    unfold rwOutWire rwIdxStart rwEvalBase rwEqBase
    have hmul := Nat.mul_le_mul_right (rwIdxBlockLen n N) hidx
    rw [Nat.add_one_mul] at hmul
    have hpos : 0 < rwIdxBlockLen n N := by
      unfold rwIdxBlockLen
      omega
    omega

/-- Universal De Morgan circuit generator mapping `2 ^ (n - 1)`-bit descriptions to `2 ^ n`-bit
truth tables covering every circuit of size `≤ 2 ^ n / (5 * (n + 1))`. -/
@[expose] def rwGenCircuit (n : ℕ) (hn : 6 ≤ n) : Circuit signature (2 ^ (n - 1)) (2 ^ n) :=
  (Circuit.ofCode (σ := signature) (2 ^ (n - 1)) (2 ^ n) (rwGenCode n (2 ^ (n - 1)))).get
    (isSome_ofCode_rwGenCode hn)

@[simp] theorem code_rwGenCircuit {n : ℕ} (hn : 6 ≤ n) :
    (rwGenCircuit n hn).code = rwGenCode n (2 ^ (n - 1)) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_rwGenCode hn)).symm

theorem size_rwGenCircuit_le {n : ℕ} (hn : 6 ≤ n) :
    (rwGenCircuit n hn).size ≤ 32 * (2 ^ n) ^ 3 := by
  rw [← Circuit.length_code_fst, code_rwGenCircuit]
  exact length_rwGenCode_le hn

end Cslib.Complexity.RenWilliams
