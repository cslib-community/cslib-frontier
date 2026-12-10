/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal De Morgan Truth-Table Generator and GGM Compression Circuits

1. **Flat universal De Morgan truth-table generator (`rwGenCode`, `rwGenCircuit`)**:
   for every `n ≥ 6`, `rwGenCircuit n hn` is an explicit De Morgan circuit with `N = 2 ^ (n - 1)`
   inputs and `2 * N = 2 ^ n` outputs, size at most `32 * (2 ^ n) ^ 3`, polynomial-time computable
   gate list in unary `(n, N)`, hitting the truth table of every `n`-input De Morgan circuit of
   size at most `2 ^ n / (5 * (n + 1))`.
2. **Mux tree, trivial synthesis, and Korten GGM compression (`rwMuxTreeCircuit`,
   `exists_circuit_trivial_of_truthTable`, `rwGGMTreeCircuit`, `exists_circuit_of_ggm_layers`)**.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### 1. Arithmetic budget and named blocks of `rwGenCode` -/

/-- Gate-size budget `(2 * N) / (5 * (n + 1))` for `n`-input circuits encoded in `N` bits. -/
@[expose] def rwGateBudget (n N : ℕ) : ℕ := (2 * N) / (5 * (n + 1))

theorem rwCompactBudgetLe {n : ℕ} (hn : 6 ≤ n) :
    n + rwGateBudget n (2 ^ (n - 1)) * (3 + 2 * n) ≤ 2 ^ (n - 1) := by
  have h2pow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  unfold rwGateBudget; rw [h2pow]
  set s := 2 ^ n / (5 * (n + 1))
  have hsMul : s * (5 * (n + 1)) ≤ 2 ^ n := Nat.div_mul_le_self (2 ^ n) (5 * (n + 1))
  by_cases h6 : n = 6
  · subst h6; norm_num [s]
  · by_cases h7 : n = 7
    · subst h7; norm_num [s]
    · have hn8 : 8 ≤ n := by omega
      have hge15 : ∀ m, 8 ≤ m → 15 * (m + 1) ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm8 : 8 ≤ m
          · have := ih hm8; rw [pow_succ]; omega
          · have hm7 : m = 7 := by omega
            subst hm7
            norm_num
      have hs3 : 3 ≤ s := (Nat.le_div_iff_mul_le (by omega)).2 (by have := hge15 n hn8; omega)
      have h2nLe : 2 * n ≤ s * (n - 1) := by
        have := Nat.mul_le_mul_right (n - 1) hs3; omega
      have hdouble : 2 * (n + s * (3 + 2 * n)) ≤ 2 ^ n := by
        calc 2 * (n + s * (3 + 2 * n)) = 2 * n + s * (4 * n + 6) := by ring
          _ ≤ s * (n - 1) + s * (4 * n + 6) := Nat.add_le_add_right h2nLe _
          _ = s * (5 * (n + 1)) := by
              rw [← Nat.mul_add, show (n - 1) + (4 * n + 6) = 5 * (n + 1) by omega]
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

/-! ### 2. Lengths and indexed gate lookup lemmas -/

private theorem length_rwEqGates (N n start base u : ℕ) :
    (rwEqGates N n start base u).length = n := by
  simp [rwEqGates]

private theorem length_rwSelectGates (n N idx slot limit start : ℕ) :
    (rwSelectGates n N idx slot limit start).length = 2 * rwNumWires n N := by
  simp [rwSelectGates, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem length_rwSimGateGates (n N idx t : ℕ) :
    (rwSimGateGates n N idx t).length = rwGateBlockLen n N := by
  simp only [rwSimGateGates, List.length_append, length_rwSelectGates, rwOpGates, rwMuxGates,
    List.length_cons, List.length_nil, rwGateBlockLen]
  omega

private theorem length_rwIdxGates (n N idx : ℕ) :
    (rwIdxGates n N idx).length = rwIdxBlockLen n N := by
  simp only [rwIdxGates, List.length_append, List.length_map, List.length_range,
    List.length_flatMap, length_rwSimGateGates, length_rwSelectGates, List.map_const',
    List.sum_replicate, smul_eq_mul, rwIdxBlockLen]

private theorem length_rwEqBlock (n N : ℕ) :
    (rwEqBlock n N).length = rwNumEqSlots n N * rwNumWires n N * n := by
  simp [rwEqBlock, List.length_flatMap, length_rwEqGates, List.map_const', List.sum_replicate,
    Nat.mul_assoc]

private theorem length_rwEvalBlock (n N : ℕ) :
    (rwEvalBlock n N).length = 2 * N * rwIdxBlockLen n N := by
  simp [rwEvalBlock, List.length_flatMap, length_rwIdxGates, List.map_const', List.sum_replicate]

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
  have h2N : 2 * N = 2 ^ n := by dsimp only [N]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hNpos : 1 ≤ N := Nat.one_le_two_pow
  have hbud := rwCompactBudgetLe hn
  set s := rwGateBudget n N
  have hn_le : n ≤ N := by omega
  have hs_le_N : s ≤ N := by
    have : s * 1 ≤ s * (3 + 2 * n) := Nat.mul_le_mul_left s (by omega)
    omega
  have hW : rwNumWires n N ≤ 2 * N := by unfold rwNumWires; omega
  have hEqSlots : rwNumEqSlots n N ≤ 3 * N := by unfold rwNumEqSlots; omega
  have hEqTot : rwNumEqSlots n N * rwNumWires n N * n ≤ 6 * N ^ 3 := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hEqSlots hW) hn_le
    nlinarith [pow_three N]
  have hGB : rwGateBlockLen n N ≤ 23 * N := by unfold rwGateBlockLen; omega
  have hsGB : s * rwGateBlockLen n N ≤ 23 * N ^ 2 := by
    have := Nat.mul_le_mul hs_le_N hGB; nlinarith [pow_two N]
  have hIdx : rwIdxBlockLen n N ≤ 28 * N ^ 2 := by
    unfold rwIdxBlockLen; have := Nat.le_self_pow two_ne_zero N; nlinarith [pow_two N]
  have h2NIdx : 2 * N * rwIdxBlockLen n N ≤ 56 * N ^ 3 := by
    have := Nat.mul_le_mul_left (2 * N) hIdx; nlinarith [pow_three N, pow_two N]
  rw [length_rwGenCode_fst, ← h2N]
  have hN1 : N ≤ N ^ 3 := Nat.le_self_pow (by decide) N
  have h1N3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hNpos
  have hcube : (2 * N) ^ 3 = 8 * N ^ 3 := by ring
  rw [hcube]; omega

private theorem getElem?_flatMap_constLen {α β : Type*} (l : List α) (f : α → List β) (K : ℕ)
    (_hK : 0 < K) (hlen : ∀ a ∈ l, (f a).length = K) {q r : ℕ} (hq : q < l.length) (hr : r < K) :
    (l.flatMap f)[q * K + r]? = (f l[q])[r]? := by
  induction l generalizing q with
  | nil => simp at hq
  | cons a l ih =>
    have hfa : (f a).length = K := hlen a (by simp)
    rw [List.flatMap_cons]
    cases q with
    | zero =>
      simp only [Nat.zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ q =>
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm K r, ← Nat.add_assoc,
        List.getElem?_append_right (by omega), hfa, show q * K + r + K - K = q * K + r by omega]
      simpa only [List.getElem_cons_succ] using
        ih (fun b hb => hlen b (by simp [hb])) (by simpa using hq)

private theorem rwGenCode_getElem?_const0 (n N : ℕ) :
    (rwGenCode n N).1[0]? = some (Op.const false, []) := by
  simp [rwGenCode, rwConstBlock]

private theorem rwGenCode_getElem?_const1 (n N : ℕ) :
    (rwGenCode n N).1[1]? = some (Op.const true, []) := by
  simp [rwGenCode, rwConstBlock]

private theorem rwGenCode_getElem?_neg (n N i : ℕ) (hi : i < N) :
    (rwGenCode n N).1[2 + i]? = some (Op.not, [i]) := by
  unfold rwGenCode
  rw [List.getElem?_append_left (by simp [rwConstBlock, rwNegBlock]; omega),
    List.getElem?_append_left (by simp [rwConstBlock, rwNegBlock]; omega),
    List.getElem?_append_right (by simp [rwConstBlock])]
  simp [rwConstBlock, rwNegBlock, hi]

private theorem rwGenCode_getElem?_eq (n N slot u r : ℕ)
    (hslot : slot < rwNumEqSlots n N) (hu : u < rwNumWires n N) (hr : r < n) :
    (rwGenCode n N).1[2 + N + (slot * rwNumWires n N + u) * n + r]? =
      some (Op.and, [if r = 0 then rwConstTrue N
        else rwEqBase N + (slot * rwNumWires n N + u) * n + r - 1,
        rwInLit N (rwSlotBitBase n slot + r) (u.testBit r)]) := by
  set W := rwNumWires n N
  have h1 : (slot * W + u) * n + r < rwNumEqSlots n N * rwNumWires n N * n := by
    have ha : slot * W + u < rwNumEqSlots n N * W := by
      have := Nat.mul_le_mul_right W hslot; rw [Nat.add_one_mul] at this; omega
    have hb := Nat.mul_le_mul_right n ha; rw [Nat.add_one_mul] at hb; dsimp only [W] at hb ⊢; omega
  unfold rwGenCode; dsimp only
  rw [List.getElem?_append_left (by simp [rwConstBlock, rwNegBlock, length_rwEqBlock]; omega),
    List.getElem?_append_right (by simp [rwConstBlock, rwNegBlock]; omega)]
  have hsub : 2 + N + (slot * W + u) * n + r - (rwConstBlock ++ rwNegBlock N).length =
      slot * (W * n) + (u * n + r) := by
    simp [rwConstBlock, rwNegBlock]; ring_nf; omega
  rw [hsub]
  have hinner_len (sl : ℕ) :
      ((List.range W).flatMap fun u' =>
        rwEqGates N n (rwEqBase N + (sl * W + u') * n) (rwSlotBitBase n sl) u').length = W * n := by
    simp [List.length_flatMap, length_rwEqGates, List.map_const', List.sum_replicate]
  have hWn : 0 < W * n := Nat.mul_pos (by omega) (by omega)
  have hu_rem : u * n + r < W * n := by
    have := Nat.mul_le_mul_right n hu; rw [Nat.add_one_mul] at this; omega
  unfold rwEqBlock
  rw [getElem?_flatMap_constLen (List.range (rwNumEqSlots n N)) _ (W * n) hWn
    (fun sl _ => hinner_len sl) (by simpa using hslot) hu_rem]
  simp only [List.getElem_range]
  rw [getElem?_flatMap_constLen (List.range W) _ n (by omega) (fun _ _ => length_rwEqGates ..)
    (by simpa using hu) hr]
  simp [rwEqGates, hr]

private theorem rwGenCode_getElem?_eval (n N idx rem : ℕ)
    (hidx : idx < 2 * N) (hrem : rem < rwIdxBlockLen n N) :
    (rwGenCode n N).1[rwIdxStart n N idx - N + rem]? = (rwIdxGates n N idx)[rem]? := by
  have hpre : (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N).length = rwEvalBase n N - N := by
    simp [rwConstBlock, rwNegBlock, length_rwEqBlock, rwEvalBase, rwEqBase]; omega
  unfold rwGenCode; dsimp only
  rw [List.getElem?_append_right (by rw [hpre]; unfold rwIdxStart rwEvalBase rwEqBase; omega)]
  have hsub : rwIdxStart n N idx - N + rem -
      (rwConstBlock ++ rwNegBlock N ++ rwEqBlock n N).length =
      idx * rwIdxBlockLen n N + rem := by
    rw [hpre]; unfold rwIdxStart rwEvalBase rwEqBase; omega
  rw [hsub]
  unfold rwEvalBlock
  rw [getElem?_flatMap_constLen (List.range (2 * N)) _ (rwIdxBlockLen n N) (by omega)
    (fun _ _ => length_rwIdxGates n N _) (by simpa using hidx) hrem]
  simp

private theorem rwSelectGates_getElem?_even (n N idx slot limit start u : ℕ)
    (hu : u < rwNumWires n N) :
    (rwSelectGates n N idx slot limit start)[u * 2 + 0]? =
      some (Op.and, [rwEqWire n N slot u,
        if u < limit then rwValWire n N idx u else rwConstFalse N]) := by
  unfold rwSelectGates
  rw [getElem?_flatMap_constLen (List.range (rwNumWires n N)) _ 2 two_pos (fun _ _ => rfl)
    (by simpa using hu) (by omega)]
  simp

private theorem rwSelectGates_getElem?_odd (n N idx slot limit start u : ℕ)
    (hu : u < rwNumWires n N) :
    (rwSelectGates n N idx slot limit start)[u * 2 + 1]? =
      some (Op.or, [if u = 0 then rwConstFalse N else start + 2 * (u - 1) + 1,
        start + 2 * u]) := by
  unfold rwSelectGates
  rw [getElem?_flatMap_constLen (List.range (rwNumWires n N)) _ 2 two_pos (fun _ _ => rfl)
    (by simpa using hu) (by omega)]
  simp

/-! ### 3. Validity (`isSome_ofCode_rwGenCode`) and semantic completeness -/

private theorem rwSlotBitBase_add_le {n : ℕ} (hn : 6 ≤ n) {slot : ℕ}
    (hslot : slot < rwNumEqSlots n (2 ^ (n - 1))) :
    rwSlotBitBase n slot + n ≤ 2 ^ (n - 1) := by
  have hbud := rwCompactBudgetLe hn
  unfold rwSlotBitBase; unfold rwNumEqSlots at hslot
  split_ifs with h0 h1
  · omega
  · have ht : (slot - 1) / 2 + 1 ≤ rwGateBudget n (2 ^ (n - 1)) := by omega
    have hm := Nat.mul_le_mul_right (3 + 2 * n) ht; rw [Nat.add_one_mul] at hm; dsimp only; omega
  · have ht : (slot - 1) / 2 + 1 ≤ rwGateBudget n (2 ^ (n - 1)) := by omega
    have hm := Nat.mul_le_mul_right (3 + 2 * n) ht; rw [Nat.add_one_mul] at hm; dsimp only; omega

theorem isSome_ofCode_rwGenCode {n : ℕ} (hn : 6 ≤ n) :
    (Circuit.ofCode (σ := signature) (2 ^ (n - 1)) (2 ^ n)
      (rwGenCode n (2 ^ (n - 1)))).isSome := by
  set N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := by dsimp only [N]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hbud := rwCompactBudgetLe hn
  set s := rwGateBudget n N
  set W := rwNumWires n N
  have hWpos : 0 < W := by dsimp only [W, rwNumWires]; omega
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨Program.isCodeFrom_of_getElem fun j hj => ?_, by rw [length_rwGenCode_snd, h2N], ?_⟩
  · -- Check arity and wire bounds at gate `j` by casing on which of the 4 blocks `j` lies in.
    have hgate_of_some : ∀ {g : Op × List ℕ}, (rwGenCode n N).1[j]? = some g →
        (g.2.length = signature.Arity g.1 ∧ ∀ w ∈ g.2, w < N + j) →
        (rwGenCode n N).1[j].2.length = signature.Arity (rwGenCode n N).1[j].1 ∧
          ∀ w ∈ (rwGenCode n N).1[j].2, w < N + 0 + j := by
      intro g hg hok
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hg
      simpa only [← hg, Nat.add_zero] using hok
    by_cases h0 : j = 0
    · subst h0; exact hgate_of_some (rwGenCode_getElem?_const0 n N) ⟨rfl, by simp⟩
    · by_cases h1 : j = 1
      · subst h1; exact hgate_of_some (rwGenCode_getElem?_const1 n N) ⟨rfl, by simp⟩
      · by_cases hneg : j < 2 + N
        · have hge := rwGenCode_getElem?_neg n N (j - 2) (by omega)
          rw [show 2 + (j - 2) = j by omega] at hge
          exact hgate_of_some hge ⟨rfl, fun w hw => by rw [List.mem_singleton.mp hw]; omega⟩
        · by_cases heq : j < 2 + N + rwNumEqSlots n N * W * n
          · set rem := j - (2 + N)
            have hWn : 0 < W * n := Nat.mul_pos hWpos (by omega)
            set slot := rem / (W * n)
            set u := (rem % (W * n)) / n
            set r := (rem % (W * n)) % n
            have hslot : slot < rwNumEqSlots n N :=
              (Nat.div_lt_iff_lt_mul hWn).2 (by
                have := Nat.mul_assoc (rwNumEqSlots n N) W n; dsimp only [rem]; omega)
            have hu : u < W :=
              (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).2 (Nat.mod_lt rem hWn)
            have hr : r < n := Nat.mod_lt _ (by omega)
            have hrem_eq : rem = (slot * W + u) * n + r := by
              have h1' := Nat.div_add_mod rem (W * n)
              have h2' := Nat.div_add_mod (rem % (W * n)) n
              dsimp only [slot, u, r]; nlinarith
            have hge := rwGenCode_getElem?_eq n N slot u r hslot hu hr
            rw [show 2 + N + (slot * W + u) * n + r = j by
              dsimp only [rem] at hrem_eq; omega] at hge
            refine hgate_of_some hge ⟨rfl, fun w hw => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            have hsbl := rwSlotBitBase_add_le hn hslot
            rcases hw with rfl | rfl
            · unfold rwConstTrue rwEqBase
              have haddr : 2 * N + 2 + (slot * W + u) * n + r = N + j := by
                dsimp only [rem] at hrem_eq; omega
              dsimp only [W] at haddr
              split_ifs <;> omega
            · unfold rwInLit
              cases u.testBit r <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
          · -- Eval block
            have hIdxPos : 0 < rwIdxBlockLen n N := by unfold rwIdxBlockLen; omega
            set j' := j - (2 + N + rwNumEqSlots n N * W * n)
            set idx := j' / rwIdxBlockLen n N
            set rem := j' % rwIdxBlockLen n N
            have hidx : idx < 2 * N := by
              rw [length_rwGenCode_fst] at hj
              exact (Nat.div_lt_iff_lt_mul hIdxPos).2 (by dsimp only [j', W] at *; omega)
            have hrem : rem < rwIdxBlockLen n N := Nat.mod_lt _ hIdxPos
            have hj_eq : rwIdxStart n N idx - N + rem = j := by
              have hdm := Nat.div_add_mod j' (rwIdxBlockLen n N)
              have hcomm : rwIdxBlockLen n N * idx = idx * rwIdxBlockLen n N := Nat.mul_comm ..
              unfold rwIdxStart rwEvalBase rwEqBase
              dsimp only [idx, rem, j', W] at hdm hcomm heq ⊢
              omega
            have hge := rwGenCode_getElem?_eval n N idx rem hidx hrem
            rw [hj_eq] at hge
            have hsel_ok : ∀ (slot limit start off : ℕ) (hoff : off < 2 * W),
                slot < rwNumEqSlots n N →
                (∀ u < limit, rwValWire n N idx u < start) →
                rwEvalBase n N ≤ start →
                (rwGenCode n N).1[j]? = (rwSelectGates n N idx slot limit start)[off]? →
                start + off = N + j →
                (rwGenCode n N).1[j].2.length = signature.Arity (rwGenCode n N).1[j].1 ∧
                  ∀ w ∈ (rwGenCode n N).1[j].2, w < N + 0 + j := by
              intro slot limit start off hoff hslot hval hst hmatch haddr
              set u := off / 2
              have hu : u < W :=
                (Nat.div_lt_iff_lt_mul two_pos).2 (by rw [Nat.mul_comm]; exact hoff)
              have heq_lt : rwEqWire n N slot u < start := by
                unfold rwEqWire; unfold rwEvalBase at hst
                have ha : slot * W + u < rwNumEqSlots n N * W := by
                  have := Nat.mul_le_mul_right W hslot; rw [Nat.add_one_mul] at this; omega
                have hb := Nat.mul_le_mul_right n ha; rw [Nat.add_one_mul] at hb
                dsimp only [W] at hb; omega
              have hcf_lt : rwConstFalse N < start := by
                unfold rwConstFalse rwEvalBase rwEqBase at *; omega
              rcases Nat.mod_two_eq_zero_or_one off with hm | hm
              · have hoff_eq : off = u * 2 + 0 := by dsimp only [u]; omega
                rw [hoff_eq, rwSelectGates_getElem?_even n N idx slot limit start u hu] at hmatch
                refine hgate_of_some hmatch ⟨rfl, fun w hw => ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · omega
                · split_ifs with hul
                  · have := hval u hul; omega
                  · omega
              · have hoff_eq : off = u * 2 + 1 := by dsimp only [u]; omega
                rw [hoff_eq, rwSelectGates_getElem?_odd n N idx slot limit start u hu] at hmatch
                refine hgate_of_some hmatch ⟨rfl, fun w hw => ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · split_ifs <;> omega
                · omega
            -- Split `rwIdxGates` into `initIn`, `simGates`, `outSel`
            have hlen_i :
                ((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))).length =
                n := by
              simp
            have hlen_s : ((List.range s).flatMap fun t => rwSimGateGates n N idx t).length =
                s * rwGateBlockLen n N := by
              simp [List.length_flatMap, length_rwSimGateGates, List.map_const', List.sum_replicate]
            by_cases hr1 : rem < n
            · unfold rwIdxGates at hge
              rw [List.getElem?_append_left (by rw [List.length_append, hlen_i]; omega),
                List.getElem?_append_left (by rw [hlen_i]; exact hr1)] at hge
              simp only [List.getElem?_map, List.getElem?_range hr1, Option.map_some] at hge
              exact hgate_of_some hge ⟨rfl, by simp⟩
            · by_cases hr2 : rem < n + s * rwGateBlockLen n N
              · have hGB : 0 < rwGateBlockLen n N := by unfold rwGateBlockLen; omega
                set t := (rem - n) / rwGateBlockLen n N
                set off := (rem - n) % rwGateBlockLen n N
                have ht : t < s := (Nat.div_lt_iff_lt_mul hGB).2 (by omega)
                have hoff : off < rwGateBlockLen n N := Nat.mod_lt _ hGB
                have hrem_eq : rem - n = t * rwGateBlockLen n N + off := by
                  have := Nat.div_add_mod (rem - n) (rwGateBlockLen n N)
                  dsimp only [t, off]; linarith
                unfold rwIdxGates at hge
                rw [List.getElem?_append_left (by rw [List.length_append, hlen_i, hlen_s]; omega),
                  List.getElem?_append_right (by rw [hlen_i]; omega), hlen_i, hrem_eq,
                  getElem?_flatMap_constLen (List.range s) _ (rwGateBlockLen n N) hGB
                    (fun _ _ => length_rwSimGateGates n N idx _) (by simpa using ht) hoff] at hge
                simp only [List.getElem_range] at hge
                set st := rwIdxStart n N idx + n + t * rwGateBlockLen n N
                have hst_addr : st + off = N + j := by
                  dsimp only [st]; unfold rwIdxStart rwEvalBase rwEqBase at hj_eq ⊢; omega
                have hval_lt : ∀ u < n + t, rwValWire n N idx u < st := by
                  intro u hu; unfold rwValWire; split_ifs with hun
                  · dsimp only [st]; omega
                  · have := Nat.mul_le_mul_right (rwGateBlockLen n N) (by omega : u - n + 1 ≤ t)
                    rw [Nat.add_one_mul] at this; dsimp only [st]; omega
                have hst_ge : rwEvalBase n N ≤ st := by dsimp only [st, rwIdxStart]; omega
                unfold rwSimGateGates at hge
                have hsel_len12 : ((rwSelectGates n N idx (1 + 2 * t) (n + t) st) ++
                    (rwSelectGates n N idx (2 + 2 * t) (n + t) (st + 2 * W))).length = 4 * W := by
                  rw [List.length_append, length_rwSelectGates, length_rwSelectGates]; omega
                by_cases ho1 : off < 2 * W
                · rw [List.getElem?_append_left (by rw [hsel_len12]; omega),
                    List.getElem?_append_left (by rw [length_rwSelectGates]; exact ho1)] at hge
                  exact hsel_ok (1 + 2 * t) (n + t) st off ho1 (by unfold rwNumEqSlots; omega)
                    hval_lt hst_ge hge hst_addr
                · by_cases ho2 : off < 4 * W
                  · rw [List.getElem?_append_left (by rw [hsel_len12]; omega),
                      List.getElem?_append_right (by rw [length_rwSelectGates]; omega),
                      length_rwSelectGates] at hge
                    exact hsel_ok (2 + 2 * t) (n + t) (st + 2 * W) (off - 2 * W) (by omega)
                      (by unfold rwNumEqSlots; omega)
                      (fun u hu => (hval_lt u hu).trans_le (Nat.le_add_right _ _))
                      (hst_ge.trans (Nat.le_add_right _ _)) hge (by omega)
                  · rw [List.getElem?_append_right (by rw [hsel_len12]; omega), hsel_len12] at hge
                    have hbaseOp : n + t * (3 + 2 * n) + 2 < N := by
                      have := Nat.mul_le_mul_right (3 + 2 * n) (Nat.succ_le_of_lt ht)
                      rw [Nat.add_one_mul] at this; omega
                    have hN_le : N ≤ st := by
                      dsimp only [st, rwIdxStart, rwEvalBase, rwEqBase]; omega
                    set k := off - 4 * W
                    have hk : k < 15 := by unfold rwGateBlockLen at hoff; omega
                    let opL : List (Op × List ℕ) :=
                      [(Op.not, [st + 2 * W - 1]),
                       (Op.and, [st + 2 * W - 1, st + 4 * W - 1]),
                       (Op.or, [st + 2 * W - 1, st + 4 * W - 1]),
                       (Op.not, [n + t * (3 + 2 * n)]),
                       (Op.and, [st + 4 * W + 3, st + 4 * W]),
                       (Op.and, [n + t * (3 + 2 * n), st + 4 * W + 1]),
                       (Op.or, [st + 4 * W + 3 + 1, st + 4 * W + 3 + 2]),
                       (Op.not, [n + t * (3 + 2 * n) + 1]),
                       (Op.and, [st + 4 * W + 7, n + t * (3 + 2 * n)]),
                       (Op.and, [n + t * (3 + 2 * n) + 1, st + 4 * W + 6]),
                       (Op.or, [st + 4 * W + 7 + 1, st + 4 * W + 7 + 2]),
                       (Op.not, [n + t * (3 + 2 * n) + 2]),
                       (Op.and, [st + 4 * W + 11, st + 4 * W + 10]),
                       (Op.and, [n + t * (3 + 2 * n) + 2, st + 4 * W + 2]),
                       (Op.or, [st + 4 * W + 11 + 1, st + 4 * W + 11 + 2])]
                    have hopL_eq : rwOpGates (st + 4 * W) (n + t * (3 + 2 * n))
                        (n + t * (3 + 2 * n) + 1) (n + t * (3 + 2 * n) + 2)
                        (st + 2 * W - 1) (st + 4 * W - 1) = opL := rfl
                    rw [hopL_eq] at hge
                    have hfin_op : ∀ (m : ℕ) (g' : Op × List ℕ), m < 15 → st + 4 * W + m = N + j →
                        opL[m]? = some g' →
                        g'.2.length = signature.Arity g'.1 ∧ ∀ w ∈ g'.2, w < N + j := by
                      intro m g' hm hmj hg'
                      rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
                      all_goals first
                        | omega
                        | (simp only [opL, List.getElem?_cons_zero, List.getElem?_cons_succ,
                            Option.some.injEq] at hg';
                           subst hg'; refine ⟨rfl, fun w hw => ?_⟩;
                           simp only [List.mem_cons, List.not_mem_nil, or_false] at hw;
                           rcases hw with rfl | rfl <;> omega)
                    rcases hk' : opL[k]? with _ | g'
                    · rw [hk'] at hge; rw [List.getElem?_eq_getElem hj] at hge; cases hge
                    · rw [hk'] at hge
                      exact hgate_of_some hge (hfin_op k g' hk (by dsimp only [k]; omega) hk')
              · -- `outSel`
                set st := rwIdxStart n N idx + n + s * rwGateBlockLen n N
                set off := rem - (n + s * rwGateBlockLen n N)
                have hoff : off < 2 * W := by
                  unfold rwIdxBlockLen at hrem; dsimp only [off, s, W] at *; omega
                unfold rwIdxGates at hge
                rw [List.getElem?_append_right (by rw [List.length_append, hlen_i, hlen_s]; omega),
                  List.length_append, hlen_i, hlen_s] at hge
                have hval_lt : ∀ u < W, rwValWire n N idx u < st := by
                  intro u hu; unfold rwValWire; split_ifs with hun
                  · dsimp only [st]; omega
                  · have := Nat.mul_le_mul_right (rwGateBlockLen n N)
                      (by dsimp only [W, rwNumWires] at hu; omega : u - n + 1 ≤ s)
                    rw [Nat.add_one_mul] at this
                    have hpos : 0 < rwGateBlockLen n N := by unfold rwGateBlockLen; omega
                    dsimp only [st]; omega
                exact hsel_ok 0 W st off hoff (by unfold rwNumEqSlots; omega) hval_lt
                  (by dsimp only [st, rwIdxStart]; omega) hge
                  (by dsimp only [st, off]; unfold rwIdxStart rwEvalBase rwEqBase at hj_eq ⊢; omega)
  · intro o ho
    simp only [rwGenCode, List.mem_map, List.mem_range] at ho
    obtain ⟨idx, hidx, rfl⟩ := ho
    rw [length_rwGenCode_fst]
    unfold rwOutWire rwIdxStart rwEvalBase rwEqBase
    have hmul := Nat.mul_le_mul_right (rwIdxBlockLen n N) hidx
    rw [Nat.add_one_mul] at hmul
    have hpos : 0 < rwIdxBlockLen n N := by unfold rwIdxBlockLen; omega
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
  rw [← Circuit.length_code_fst, code_rwGenCircuit]; exact length_rwGenCode_le hn

private def rwCompactGateRow (n : ℕ) (g : Op × List ℕ) : List Bool :=
  g.1.bits ++ BitString.lowBits n (g.2.getD 0 0) ++ BitString.lowBits n (g.2.getD 1 0)

private theorem length_rwCompactGateRow (n : ℕ) (g : Op × List ℕ) :
    (rwCompactGateRow n g).length = 3 + 2 * n := by
  simp [rwCompactGateRow]; omega

private theorem testBit_inj_of_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ r < n, a.testBit r = b.testBit r) : a = b := by
  refine Nat.eq_of_testBit_eq fun r => ?_
  by_cases hr : r < n
  · exact h r hr
  · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]

private theorem eval_rwMux {trace : List Bool} {start sel lo hi : ℕ}
    (h0 : trace.getD start false = !(trace.getD sel false))
    (h1 : trace.getD (start + 1) false = (trace.getD start false && trace.getD lo false))
    (h2 : trace.getD (start + 2) false = (trace.getD sel false && trace.getD hi false))
    (h3 : trace.getD (start + 3) false =
      (trace.getD (start + 1) false || trace.getD (start + 2) false)) :
    trace.getD (start + 3) false =
      if trace.getD sel false then trace.getD hi false else trace.getD lo false := by
  rw [h3, h1, h2, h0]
  cases trace.getD sel false <;> cases trace.getD lo false <;> cases trace.getD hi false <;> rfl

/-- **Completeness of `rwGenCircuit`**: every `n`-input De Morgan circuit (`n ≥ 6`) of size at most
`2 ^ n / (5 * (n + 1))` has its `2 ^ n`-bit truth table in the range of `rwGenCircuit n hn`. -/
theorem rwGenCircuit_hits_of_size_le {n : ℕ} (hn : 6 ≤ n)
    (D : Circuit signature n 1) (hD : D.size ≤ 2 ^ n / (5 * (n + 1))) :
    ∃ w : BitString (2 ^ (n - 1)),
      List.ofFn ((rwGenCircuit n hn).eval interpretation w) =
        List.ofFn (MCSP.truthTable n (fun x => D.eval interpretation x 0)) := by
  set N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := by dsimp only [N]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  set s := rwGateBudget n N
  have hs_eq : s = 2 ^ n / (5 * (n + 1)) := by dsimp only [s, rwGateBudget]; rw [h2N]
  have hD' : D.size ≤ s := hs_eq ▸ hD
  have hbud : n + s * (3 + 2 * n) ≤ N := rwCompactBudgetLe hn
  set W := rwNumWires n N
  have hW_lt : W < 2 ^ n := by
    dsimp only [W, rwNumWires]
    have hs_le : s ≤ N := by
      have := Nat.mul_le_mul_left s (by omega : 1 ≤ 3 + 2 * n); omega
    have hn_lt : n < N := by
      have h2 : ∀ m, 5 ≤ m → m + 1 < 2 ^ m := by
        intro m hm; induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm5 : 5 ≤ m
          · have := ih hm5; rw [pow_succ]; omega
          · have hm4 : m = 4 := by omega
            subst hm4
            norm_num
      have := h2 (n - 1) (by omega); dsimp only [N]; omega
    omega
  have hout_lt : (D.outputs 0).toNat < n + D.size := (D.outputs 0).toNat_lt
  have hout_2n : (D.outputs 0).toNat < 2 ^ n := by
    have : n + D.size ≤ W := by dsimp only [W, rwNumWires]; omega
    omega
  have hD_code : Program.IsCodeFrom signature n 0 D.code.1 :=
    (Circuit.isSome_ofCode_iff.mp (by rw [Circuit.ofCode_code]; rfl)).1
  let oBits := BitString.lowBits n (D.outputs 0).toNat
  let gBits := D.code.1.flatMap (rwCompactGateRow n)
  let padGates := List.replicate ((s - D.size) * (3 + 2 * n)) false
  let tailPad := List.replicate (N - (n + s * (3 + 2 * n))) false
  let xList := oBits ++ gBits ++ padGates ++ tailPad
  have ho_len : oBits.length = n := BitString.length_lowBits n _
  have hg_len : gBits.length = D.size * (3 + 2 * n) := by
    rw [show gBits = D.code.1.flatMap (rwCompactGateRow n) from rfl, List.length_flatMap,
      List.map_congr_left fun g _ => length_rwCompactGateRow n g, List.map_const',
      Circuit.length_code_fst D, List.sum_replicate, smul_eq_mul]
  have hx_len : xList.length = N := by
    simp only [xList, List.length_append, ho_len, hg_len, padGates, tailPad, List.length_replicate]
    have hsum : D.size * (3 + 2 * n) + (s - D.size) * (3 + 2 * n) = s * (3 + 2 * n) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hD']
    omega
  let w : BitString N := BitString.ofList N xList
  have hw_ofFn : List.ofFn w = xList := BitString.ofFn_ofList hx_len
  refine ⟨w, ?_⟩
  have hcode : Program.IsCodeFrom signature N 0 (rwGenCode n N).1 :=
    (Circuit.isSome_ofCode_iff.mp (isSome_ofCode_rwGenCode hn)).1
  set trace := evalCode interpretation false xList (rwGenCode n N).1
  have hgt : ∀ {j : ℕ} {g : Op × List ℕ}, (rwGenCode n N).1[j]? = some g →
      trace.getD (N + j) false =
        interpretation g.1 fun a => g.2[a.val]?.elim false (trace.getD · false) := fun hg => by
    simpa only [hx_len] using getD_evalCode interpretation false xList (hx_len.symm ▸ hcode) hg
  have hin : ∀ i < N, trace.getD i false = xList.getD i false := fun i hi =>
    getD_evalCode_of_lt interpretation false xList _ (by omega)
  have hcf : trace.getD (rwConstFalse N) false = false := by
    simpa [rwConstFalse, interpretation] using hgt (rwGenCode_getElem?_const0 n N)
  have hct : trace.getD (rwConstTrue N) false = true := by
    simpa [rwConstTrue, interpretation] using hgt (rwGenCode_getElem?_const1 n N)
  have hneg : ∀ i < N, trace.getD (N + 2 + i) false = !(xList.getD i false) := fun i hi => by
    have h := hgt (rwGenCode_getElem?_neg n N i hi)
    rw [show N + (2 + i) = N + 2 + i by omega] at h
    simp only [interpretation, Fin.val_zero, List.getElem?_cons_zero, Option.elim_some,
      hin i hi] at h
    exact h
  have hlit : ∀ i < N, ∀ b : Bool,
      trace.getD (rwInLit N i b) false = (xList.getD i false == b) := by
    intro i hi b; unfold rwInLit
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hneg i hi]; cases xList.getD i false <;> rfl
    · simp only [↓reduceIte, hin i hi, beq_true]
  -- Equality decoders
  have heq_dec : ∀ slot < rwNumEqSlots n N, ∀ u < W,
      trace.getD (rwEqWire n N slot u) false =
        decide (∀ r < n, xList.getD (rwSlotBitBase n slot + r) false = u.testBit r) := by
    intro slot hslot u hu
    have hsbl := rwSlotBitBase_add_le hn hslot
    have hstep_r : ∀ r < n,
        trace.getD (rwEqBase N + (slot * W + u) * n + r) false =
          decide (∀ k ≤ r, xList.getD (rwSlotBitBase n slot + k) false = u.testBit k) := by
      intro r hr
      induction r with
      | zero =>
        have h := hgt (rwGenCode_getElem?_eq n N slot u 0 hslot hu hr)
        rw [show N + (2 + N + (slot * W + u) * n + 0) = rwEqBase N + (slot * W + u) * n + 0 by
          unfold rwEqBase; omega] at h
        have hb0 := hlit (rwSlotBitBase n slot + 0) (by omega) (u.testBit 0)
        simp only [↓reduceIte, interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.elim_some, hct, hb0, Bool.true_and] at h
        rw [h, Bool.eq_iff_iff]
        simp only [beq_iff_eq, decide_eq_true_eq, Nat.le_zero, forall_eq]
      | succ r ih =>
        have h := hgt (rwGenCode_getElem?_eq n N slot u (r + 1) hslot hu hr)
        rw [show N + (2 + N + (slot * rwNumWires n N + u) * n + (r + 1)) =
          rwEqBase N + (slot * W + u) * n + (r + 1) by unfold rwEqBase; dsimp only [W]; omega] at h
        have hbr := hlit (rwSlotBitBase n slot + (r + 1)) (by omega) (u.testBit (r + 1))
        have hsub_r : rwEqBase N + (slot * rwNumWires n N + u) * n + (r + 1) - 1 =
            rwEqBase N + (slot * W + u) * n + r := by dsimp only [W]; omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hsub_r,
          interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.elim_some, ih (by omega), hbr] at h
        rw [h, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro ⟨hp, hc⟩ k hk
          rcases Nat.eq_or_lt_of_le hk with rfl | hl
          · exact hc
          · exact hp k (by omega)
        · intro ha; exact ⟨fun k hk => ha k (by omega), ha (r + 1) le_rfl⟩
    unfold rwEqWire; rw [hstep_r (n - 1) (by omega), Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun h k hk => h k (by omega), fun h k hk => h k (by omega)⟩
  -- Selector evaluation helper
  have hsel_eval : ∀ (idx slot limit start : ℕ),
      limit ≤ W → N ≤ start →
      (∀ off < 2 * W,
        (rwGenCode n N).1[start - N + off]? = (rwSelectGates n N idx slot limit start)[off]?) →
      ∀ uT < limit,
        (∀ u < W, trace.getD (rwEqWire n N slot u) false = decide (u = uT)) →
        trace.getD (start + 2 * W - 1) false = trace.getD (rwValWire n N idx uT) false := by
    intro idx slot limit start hlim hNst hmatch uT huT heq_u
    have hloop : ∀ k < W,
        trace.getD (start + 2 * k + 1) false =
          if uT ≤ k then trace.getD (rwValWire n N idx uT) false else false := by
      intro k hk
      induction k with
      | zero =>
        have h0 := hgt ((hmatch 0 (by omega)).trans
          (rwSelectGates_getElem?_even n N idx slot limit start 0 hk))
        have h1 := hgt ((hmatch 1 (by omega)).trans
          (rwSelectGates_getElem?_odd n N idx slot limit start 0 hk))
        rw [show N + (start - N + 0) = start by omega] at h0
        rw [show N + (start - N + 1) = start + 2 * 0 + 1 by omega] at h1
        simp only [interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.elim_some, ↓reduceIte, hcf, Bool.false_or] at h0 h1
        rw [h1, show start + 2 * 0 = start by omega, h0, heq_u 0 hk]
        by_cases hz : uT = 0
        · subst hz; simp [huT]
        · simp [Ne.symm hz, show ¬ uT ≤ 0 by omega]
      | succ k ih =>
        have hev0 := rwSelectGates_getElem?_even n N idx slot limit start (k + 1) hk
        rw [show (k + 1) * 2 + 0 = 2 * (k + 1) by omega] at hev0
        have hev1 := rwSelectGates_getElem?_odd n N idx slot limit start (k + 1) hk
        rw [show (k + 1) * 2 + 1 = 2 * (k + 1) + 1 by omega] at hev1
        have h0 := hgt ((hmatch (2 * (k + 1)) (by omega)).trans hev0)
        have h1 := hgt ((hmatch (2 * (k + 1) + 1) (by omega)).trans hev1)
        rw [show N + (start - N + 2 * (k + 1)) = start + 2 * (k + 1) by omega] at h0
        rw [show N + (start - N + (2 * (k + 1) + 1)) = start + 2 * (k + 1) + 1 by omega] at h1
        simp only [interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.elim_some, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel] at h0 h1
        rw [h1, h0, ih (by omega), heq_u (k + 1) hk]
        by_cases heqk : uT = k + 1
        · subst heqk; simp [huT, Nat.not_le.mpr (Nat.lt_succ_self k)]
        · by_cases hle : uT ≤ k
          · simp [hle, show uT ≤ k + 1 by omega, Ne.symm heqk]
          · simp [hle, show ¬ uT ≤ k + 1 by omega, Ne.symm heqk]
    have hWpos : 0 < W := by dsimp only [W, rwNumWires]; omega
    have hlast := hloop (W - 1) (by omega)
    rw [show start + 2 * (W - 1) + 1 = start + 2 * W - 1 by omega] at hlast
    rw [hlast, ite_eq_left (by omega)]
  -- Bits of `xList`
  have ho_bits : ∀ r < n, xList.getD r false = (D.outputs 0).toNat.testBit r := fun r hr => by
    simp only [xList, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp [oBits, BitString.lowBits]
  have heq_out : ∀ u < W,
      trace.getD (rwEqWire n N 0 u) false = decide (u = (D.outputs 0).toNat) := by
    intro u hu
    rw [heq_dec 0 (by unfold rwNumEqSlots; omega) u hu]
    simp only [rwSlotBitBase, ↓reduceIte, zero_add]
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ⟨fun h => testBit_inj_of_lt (hu.trans hW_lt) hout_2n fun r hr =>
          (h r hr).symm.trans (ho_bits r hr),
        fun e r hr => e ▸ ho_bits r hr⟩)
  have hgate_row_bits : ∀ t (ht : t < D.size) (k : ℕ) (hk : k < 3 + 2 * n),
      xList.getD (n + t * (3 + 2 * n) + k) false =
        (rwCompactGateRow n (D.code.1[t]'(Circuit.length_code_fst D ▸ ht))).getD k false := by
    intro t ht k hk
    have htk : t * (3 + 2 * n) + k < gBits.length := by
      rw [hg_len]; have := Nat.mul_le_mul_right (3 + 2 * n) ht; rw [Nat.add_one_mul] at this; omega
    simp only [xList, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega), show n + t * (3 + 2 * n) + k - oBits.length =
      t * (3 + 2 * n) + k by omega, List.getD_append _ _ _ _ htk, List.getD_eq_getElem?_getD]
    have hgq := getElem?_flatMap_constLen D.code.1 (rwCompactGateRow n) (3 + 2 * n) (by omega)
      (fun g _ => length_rwCompactGateRow n g) (Circuit.length_code_fst D ▸ ht) hk
    rw [show gBits = D.code.1.flatMap (rwCompactGateRow n) from rfl, hgq,
      ← List.getD_eq_getElem?_getD]
  -- Evaluate each output `idx < 2 ^ n`
  apply List.ext_getElem (by simp)
  intro idx h1 h2
  simp only [List.length_ofFn] at h1
  simp only [List.getElem_ofFn, MCSP.truthTable_apply]
  have hidx_2N : idx < 2 * N := h2N.symm ▸ h1
  rw [Circuit.eval_eq_evalOutput, code_rwGenCircuit, hw_ofFn]
  unfold evalOutput
  have hcode_out : ((rwGenCircuit n hn).outputs ⟨idx, h1⟩).toNat = rwOutWire n N idx := by
    have hco : (rwGenCircuit n hn).code.2.getD idx 0 =
        ((rwGenCircuit n hn).outputs ⟨idx, h1⟩).toNat := by
      rw [List.getD_eq_getElem _ _ (by simp [Circuit.code, h1])]
      simp [Circuit.code]
    rw [← hco, code_rwGenCircuit]
    rw [List.getD_eq_getElem _ _ (by rw [length_rwGenCode_snd]; exact hidx_2N)]
    simp only [rwGenCode, List.getElem_map, List.getElem_range]
    rfl
  rw [hcode_out]
  let xIdx := BitString.lowBits n idx
  have hxIdx_len : xIdx.length = n := BitString.length_lowBits n idx
  let dTrace := evalCode interpretation false xIdx D.code.1
  have hlen_i :
      ((List.range n).map fun r => (Op.const (idx.testBit r), ([] : List ℕ))).length = n := by
    simp
  have hlen_s : ((List.range s).flatMap fun t => rwSimGateGates n N idx t).length =
      s * rwGateBlockLen n N := by
    simp [List.length_flatMap, length_rwSimGateGates, List.map_const', List.sum_replicate]
  have hval_agree : ∀ u < n + D.size,
      trace.getD (rwValWire n N idx u) false = dTrace.getD u false := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      by_cases hun : u < n
      · have hge := rwGenCode_getElem?_eval n N idx u hidx_2N (by unfold rwIdxBlockLen; omega)
        unfold rwIdxGates at hge
        rw [List.getElem?_append_left (by rw [List.length_append, hlen_i]; omega),
          List.getElem?_append_left (by rw [hlen_i]; exact hun)] at hge
        simp only [List.getElem?_map, List.getElem?_range hun, Option.map_some] at hge
        have hev := hgt hge
        rw [show N + (rwIdxStart n N idx - N + u) = rwValWire n N idx u by
          unfold rwValWire rwIdxStart rwEvalBase rwEqBase; rw [ite_eq_left hun]; omega] at hev
        rw [hev, getD_evalCode_of_lt interpretation false xIdx _ (by omega)]
        simp [interpretation, xIdx, BitString.lowBits, hun]
      · set t := u - n
        have ht_lt : t < D.size := by omega
        have ht_s : t < s := ht_lt.trans_le hD'
        set g := D.code.1[t]'(Circuit.length_code_fst D ▸ ht_lt)
        have hga := (hD_code.getElem t (Circuit.length_code_fst D ▸ ht_lt)).1
        have hgw := (hD_code.getElem t (Circuit.length_code_fst D ▸ ht_lt)).2
        have harg0_lt : g.2.getD 0 0 < n + t := by
          by_cases h0 : 0 < g.2.length
          · rw [List.getD_eq_getElem _ _ h0]; exact hgw _ (List.getElem_mem h0)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h0)]; omega
        have harg1_lt : g.2.getD 1 0 < n + t := by
          by_cases h1' : 1 < g.2.length
          · rw [List.getD_eq_getElem _ _ h1']; exact hgw _ (List.getElem_mem h1')
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h1')]; omega
        have harg0_2n : g.2.getD 0 0 < 2 ^ n := harg0_lt.trans (by
          have : n + t < W := by dsimp only [W, rwNumWires]; omega
          omega)
        have harg1_2n : g.2.getD 1 0 < 2 ^ n := harg1_lt.trans (by
          have : n + t < W := by dsimp only [W, rwNumWires]; omega
          omega)
        set st := rwIdxStart n N idx + n + t * rwGateBlockLen n N
        have hsim_match : ∀ off < rwGateBlockLen n N,
            (rwGenCode n N).1[st - N + off]? = (rwSimGateGates n N idx t)[off]? := by
          intro off hoff
          have hrem_lt : n + t * rwGateBlockLen n N + off < rwIdxBlockLen n N := by
            unfold rwIdxBlockLen
            have := Nat.mul_le_mul_right (rwGateBlockLen n N) (Nat.succ_le_of_lt ht_s)
            rw [Nat.add_one_mul] at this
            dsimp only [s] at this
            omega
          have hge := rwGenCode_getElem?_eval n N idx
            (n + t * rwGateBlockLen n N + off) hidx_2N hrem_lt
          rw [show rwIdxStart n N idx - N + (n + t * rwGateBlockLen n N + off) = st - N + off by
            dsimp only [st]; unfold rwIdxStart rwEvalBase rwEqBase; omega] at hge
          rw [hge]; unfold rwIdxGates
          have hmul_s : (t + 1) * rwGateBlockLen n N ≤ s * rwGateBlockLen n N :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht_s)
          rw [Nat.add_one_mul] at hmul_s
          rw [List.getElem?_append_left (by rw [List.length_append, hlen_i, hlen_s]; omega),
            List.getElem?_append_right (by rw [hlen_i]; omega), hlen_i,
            show n + t * rwGateBlockLen n N + off - n = t * rwGateBlockLen n N + off by omega,
            getElem?_flatMap_constLen (List.range s) _ (rwGateBlockLen n N)
              (by unfold rwGateBlockLen; omega)
              (fun _ _ => length_rwSimGateGates n N idx _) (by simpa using ht_s) hoff]
          simp
        have heqA : ∀ u' < W, trace.getD (rwEqWire n N (1 + 2 * t) u') false =
            decide (u' = g.2.getD 0 0) := by
          intro u' hu'
          rw [heq_dec (1 + 2 * t) (by unfold rwNumEqSlots; omega) u' hu']
          rw [show rwSlotBitBase n (1 + 2 * t) = n + t * (3 + 2 * n) + 3 by
            unfold rwSlotBitBase; simp [Nat.mul_div_cancel_left _ two_pos]]
          have hbit : ∀ r < n, xList.getD (n + t * (3 + 2 * n) + 3 + r) false =
              (g.2.getD 0 0).testBit r := by
            intro r hr
            rw [show n + t * (3 + 2 * n) + 3 + r = n + t * (3 + 2 * n) + (3 + r) by omega,
              hgate_row_bits t ht_lt (3 + r) (by omega)]
            unfold rwCompactGateRow
            rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp), Op.length_bits,
              show 3 + r - 3 = r by omega,
              List.getD_append _ _ _ _ (by rw [BitString.length_lowBits]; exact hr),
              List.getD_eq_getElem _ _ (by rw [BitString.length_lowBits]; exact hr)]
            simp only [BitString.lowBits, List.getElem_map, List.getElem_range]
            rfl
          exact Bool.eq_iff_iff.mpr (by
            simp only [decide_eq_true_eq]
            exact ⟨fun h => testBit_inj_of_lt (hu'.trans hW_lt) harg0_2n fun r hr =>
                (h r hr).symm.trans (hbit r hr), fun e r hr => e ▸ hbit r hr⟩)
        have heqB : ∀ u' < W, trace.getD (rwEqWire n N (2 + 2 * t) u') false =
            decide (u' = g.2.getD 1 0) := by
          intro u' hu'
          rw [heq_dec (2 + 2 * t) (by unfold rwNumEqSlots; omega) u' hu']
          have hsb2 : rwSlotBitBase n (2 + 2 * t) = n + t * (3 + 2 * n) + 3 + n := by
            unfold rwSlotBitBase
            rw [ite_eq_right (by omega : ¬ 2 + 2 * t = 0)]
            dsimp only
            rw [ite_eq_right (by omega : ¬ (2 + 2 * t - 1) % 2 = 0),
              show (2 + 2 * t - 1) / 2 = t by omega]
          rw [hsb2]
          have hbit : ∀ r < n, xList.getD (n + t * (3 + 2 * n) + 3 + n + r) false =
              (g.2.getD 1 0).testBit r := by
            intro r hr
            rw [show n + t * (3 + 2 * n) + 3 + n + r = n + t * (3 + 2 * n) + (3 + n + r) by omega,
              hgate_row_bits t ht_lt (3 + n + r) (by omega)]
            unfold rwCompactGateRow
            have hlen3n : (g.1.bits ++ BitString.lowBits n (g.2.getD 0 0)).length = 3 + n := by
              rw [List.length_append, Op.length_bits, BitString.length_lowBits]
            rw [List.getD_append_right _ _ _ _ (by rw [hlen3n]; omega), hlen3n,
              show 3 + n + r - (3 + n) = r by omega,
              List.getD_eq_getElem _ _ (by rw [BitString.length_lowBits]; exact hr)]
            simp only [BitString.lowBits, List.getElem_map, List.getElem_range]
            rfl
          exact Bool.eq_iff_iff.mpr (by
            simp only [decide_eq_true_eq]
            exact ⟨fun h => testBit_inj_of_lt (hu'.trans hW_lt) harg1_2n fun r hr =>
                (h r hr).symm.trans (hbit r hr), fun e r hr => e ▸ hbit r hr⟩)
        have hN_le_st : N ≤ st := by dsimp only [st, rwIdxStart, rwEvalBase, rwEqBase]; omega
        have hsel_len12 : ((rwSelectGates n N idx (1 + 2 * t) (n + t) st) ++
            (rwSelectGates n N idx (2 + 2 * t) (n + t) (st + 2 * W))).length = 4 * W := by
          rw [List.length_append, length_rwSelectGates, length_rwSelectGates]; omega
        have hvalA : trace.getD (st + 2 * W - 1) false = dTrace.getD (g.2.getD 0 0) false := by
          rw [hsel_eval idx (1 + 2 * t) (n + t) st (by dsimp only [W, rwNumWires]; omega) hN_le_st
            (fun off hoff => by
              rw [hsim_match off (by unfold rwGateBlockLen; omega)]; unfold rwSimGateGates
              rw [List.getElem?_append_left (by rw [hsel_len12]; omega),
                List.getElem?_append_left (by rw [length_rwSelectGates]; exact hoff)])
            (g.2.getD 0 0) harg0_lt heqA, ih (g.2.getD 0 0) (by omega) (by omega)]
        have hvalB : trace.getD (st + 4 * W - 1) false = dTrace.getD (g.2.getD 1 0) false := by
          have hsB := hsel_eval idx (2 + 2 * t) (n + t) (st + 2 * W)
            (by dsimp only [W, rwNumWires]; omega) (by omega)
            (fun off hoff => by
              rw [show st + 2 * W - N + off = st - N + (2 * W + off) by omega,
                hsim_match (2 * W + off) (by unfold rwGateBlockLen; omega)]
              unfold rwSimGateGates
              rw [List.getElem?_append_left (by rw [hsel_len12]; omega),
                List.getElem?_append_right (by rw [length_rwSelectGates]; omega),
                length_rwSelectGates, show 2 * W + off - 2 * W = off by omega])
            (g.2.getD 1 0) harg1_lt heqB
          rw [show st + 2 * W + 2 * W - 1 = st + 4 * W - 1 by omega] at hsB
          rw [hsB, ih (g.2.getD 1 0) (by omega) (by omega)]
        set opS := st + 4 * W
        set baseOp := n + t * (3 + 2 * n)
        have hbaseOp_lt : baseOp + 2 < N := by
          have := Nat.mul_le_mul_right (3 + 2 * n) (Nat.succ_le_of_lt ht_s)
          rw [Nat.add_one_mul] at this
          dsimp only [baseOp]; omega
        have hop_g : ∀ k < 15,
            (rwGenCode n N).1[opS - N + k]? =
              (rwOpGates opS baseOp (baseOp + 1) (baseOp + 2)
                (st + 2 * W - 1) (st + 4 * W - 1))[k]? := by
          intro k hk
          rw [show opS - N + k = st - N + (4 * W + k) by dsimp only [opS]; omega,
            hsim_match (4 * W + k) (by unfold rwGateBlockLen; omega)]
          unfold rwSimGateGates
          rw [List.getElem?_append_right (by rw [hsel_len12]; omega), hsel_len12,
            show 4 * W + k - 4 * W = k by omega]
        have hop_eval (k : ℕ) (hk : k < 15) :
            ∀ g', (rwOpGates opS baseOp (baseOp + 1) (baseOp + 2)
                (st + 2 * W - 1) (st + 4 * W - 1))[k]? = some g' →
              trace.getD (opS + k) false =
                interpretation g'.1 fun a => g'.2[a.val]?.elim false (trace.getD · false) := by
          intro g' hg'
          have h := hgt ((hop_g k hk).trans hg')
          rwa [show N + (opS - N + k) = opS + k by dsimp only [opS]; omega] at h
        have hg0 : trace.getD opS false = !(dTrace.getD (g.2.getD 0 0) false) := by
          rw [← hvalA]
          simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero] using
            hop_eval 0 (by omega) _ rfl
        have hg1 : trace.getD (opS + 1) false =
            (dTrace.getD (g.2.getD 0 0) false && dTrace.getD (g.2.getD 1 0) false) := by
          rw [← hvalA, ← hvalB]
          simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
            hop_eval 1 (by omega) _ rfl
        have hg2 : trace.getD (opS + 2) false =
            (dTrace.getD (g.2.getD 0 0) false || dTrace.getD (g.2.getD 1 0) false) := by
          rw [← hvalA, ← hvalB]
          simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
            hop_eval 2 (by omega) _ rfl
        have hm1 : trace.getD (opS + 6) false =
            if trace.getD baseOp false then trace.getD (opS + 1) false else trace.getD opS false :=
          eval_rwMux (start := opS + 3)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero] using
              hop_eval 3 (by omega) _ rfl)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
              hop_eval 4 (by omega) _ rfl)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
              hop_eval 5 (by omega) _ rfl)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
              hop_eval 6 (by omega) _ rfl)
        have hm2 : trace.getD (opS + 10) false =
            if trace.getD (baseOp + 1) false then trace.getD (opS + 6) false
            else trace.getD baseOp false :=
          eval_rwMux (start := opS + 7)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero] using
              hop_eval 7 (by omega) _ rfl)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
              hop_eval 8 (by omega) _ rfl)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
              hop_eval 9 (by omega) _ rfl)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
              hop_eval 10 (by omega) _ rfl)
        have hm3 : trace.getD (opS + 14) false =
            if trace.getD (baseOp + 2) false then trace.getD (opS + 2) false
            else trace.getD (opS + 10) false :=
          eval_rwMux (start := opS + 11)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero] using
              hop_eval 11 (by omega) _ rfl)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
              hop_eval 12 (by omega) _ rfl)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
              hop_eval 13 (by omega) _ rfl)
            (by simpa [rwOpGates, rwMuxGates, interpretation, Fin.val_zero, Fin.val_one] using
              hop_eval 14 (by omega) _ rfl)
        have hop_bit (k : ℕ) (hk : k < 3) :
            trace.getD (baseOp + k) false = g.1.bits.getD k false := by
          rw [hin (baseOp + k) (by omega), hgate_row_bits t ht_lt k (by omega)]
          unfold rwCompactGateRow; rw [List.append_assoc, List.getD_append _ _ _ _ (by simp [hk])]
        have hop0 : trace.getD baseOp false = g.1.bits.getD 0 false := by
          simpa only [add_zero] using hop_bit 0 (by omega)
        rw [show rwValWire n N idx u = opS + 14 by
          unfold rwValWire; rw [ite_eq_right hun]
          dsimp only [opS, st, t, W]; unfold rwGateBlockLen; omega,
          hm3, hm2, hm1, hg0, hg1, hg2, hop0, hop_bit 1 (by omega), hop_bit 2 (by omega)]
        have hd_step := getD_evalCode interpretation false xIdx (hxIdx_len.symm ▸ hD_code)
          (List.getElem?_eq_getElem (Circuit.length_code_fst D ▸ ht_lt))
        rw [hxIdx_len, show n + t = u by dsimp only [t]; omega] at hd_step
        rw [hd_step]
        change _ = interpretation g.1 fun a => g.2[a.val]?.elim false (dTrace.getD · false)
        cases hgop : g.1 with
        | const b => cases b <;> rfl
        | not =>
          have h0 : 0 < g.2.length := by rw [hga, hgop]; decide
          rw [List.getD_eq_getElem _ _ h0]
          simp [Op.bits, interpretation, List.getElem?_eq_getElem h0]
        | and =>
          have h0 : 0 < g.2.length := by rw [hga, hgop]; decide
          have h1' : 1 < g.2.length := by rw [hga, hgop]; decide
          rw [List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ h1']
          simp [Op.bits, interpretation,
            List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1']
        | or =>
          have h0 : 0 < g.2.length := by rw [hga, hgop]; decide
          have h1' : 1 < g.2.length := by rw [hga, hgop]; decide
          rw [List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ h1']
          simp [Op.bits, interpretation,
            List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1']
  -- Output selector evaluation
  set stO := rwIdxStart n N idx + n + s * rwGateBlockLen n N
  have hstO_out : stO + 2 * W - 1 = rwOutWire n N idx := by
    unfold rwOutWire rwIdxBlockLen; dsimp only [stO, s, W]; omega
  rw [← hstO_out, hsel_eval idx 0 W stO le_rfl
    (by dsimp only [stO, rwIdxStart, rwEvalBase, rwEqBase]; omega)
    (fun off hoff => by
      have hge := rwGenCode_getElem?_eval n N idx (n + s * rwGateBlockLen n N + off) hidx_2N
        (by unfold rwIdxBlockLen; dsimp only [s, W] at *; omega)
      rw [show rwIdxStart n N idx - N + (n + s * rwGateBlockLen n N + off) = stO - N + off by
        dsimp only [stO]; unfold rwIdxStart rwEvalBase rwEqBase; omega] at hge
      rw [hge]; unfold rwIdxGates
      rw [List.getElem?_append_right (by rw [List.length_append, hlen_i, hlen_s]; omega),
        List.length_append, hlen_i, hlen_s,
        show n + s * rwGateBlockLen n N + off - (n + s * rwGateBlockLen n N) = off by omega])
    (D.outputs 0).toNat (by dsimp only [W, rwNumWires]; omega) heq_out,
    hval_agree (D.outputs 0).toNat hout_lt, Circuit.eval_eq_evalOutput]
  unfold evalOutput
  dsimp only [dTrace, xIdx]
  rw [BitString.lowBits_eq_ofFn_equivFin_symm n ⟨idx, h1⟩]

/-! ### 4. Modular polynomial-time computability of `rwGenCode` -/

section PolyTimeGen

open ComputableInPolyTime

private theorem rwGateBudget_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwGateBudget p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold rwGateBudget; fun_prop

private theorem rwNumWires_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwNumWires p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold rwNumWires; exact unary_add' (fst _ _) rwGateBudget_pt

private theorem rwNumEqSlots_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwNumEqSlots p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold rwNumEqSlots; exact unary_add' (const 1) (unary_mul' (const 2) rwGateBudget_pt)

private theorem rwEvalBase_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwEvalBase p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold rwEvalBase rwEqBase
  exact unary_add' (unary_add' (unary_mul' (const 2) (snd _ _)) (const 2))
    (unary_mul' (unary_mul' rwNumEqSlots_pt rwNumWires_pt) (fst _ _))

private theorem rwGateBlockLen_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwGateBlockLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold rwGateBlockLen; exact unary_add' (unary_mul' (const 4) rwNumWires_pt) (const 15)

private theorem rwIdxBlockLen_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwIdxBlockLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold rwIdxBlockLen
  exact unary_add' (unary_add' (fst _ _) (unary_mul' rwGateBudget_pt rwGateBlockLen_pt))
    (unary_mul' (const 2) rwNumWires_pt)

private theorem rwIdxStart_pt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rwIdxStart p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) encUnary := by
  unfold rwIdxStart
  exact unary_add' (rwEvalBase_pt.comp (fst _ _))
    (unary_mul' (snd _ _) (rwIdxBlockLen_pt.comp (fst _ _)))

private theorem rwValWire_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => rwValWire p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary := by
  let encIn := encProd (encProd (encProd encUnary encUnary) encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) encIn encUnary := by
    fun_prop
  have hu : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  have hst : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => rwIdxStart p.1.1.1 p.1.1.2 p.1.2) encIn encUnary :=
    rwIdxStart_pt.comp (fst (encProd (encProd encUnary encUnary) encUnary) encUnary)
  have hgb : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => rwGateBlockLen p.1.1.1 p.1.1.2) encIn encUnary :=
    rwGateBlockLen_pt.comp (fst (encProd (encProd encUnary encUnary) encUnary) encUnary).fst'
  have hbr1 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => rwIdxStart p.1.1.1 p.1.1.2 p.1.2 + p.2)
      encIn encUnary := unary_add' hst hu
  have hbr2 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
      rwIdxStart p.1.1.1 p.1.1.2 p.1.2 + p.1.1.1 +
        (p.2 - p.1.1.1) * rwGateBlockLen p.1.1.1 p.1.1.2 + (rwGateBlockLen p.1.1.1 p.1.1.2 - 1))
      encIn encUnary :=
    unary_add' (unary_add' (unary_add' hst hn) (unary_mul' (unary_sub' hu hn) hgb))
      (unary_sub' hgb (const 1))
  unfold rwValWire
  exact (ite' (unary_lt' hu hn) hbr1 hbr2).of_enc_eq fun p => by
    by_cases h : p.2 < p.1.1.1 <;> simp [h]

private theorem rwEqWire_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => rwEqWire p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary := by
  let encIn := encProd (encProd (encProd encUnary encUnary) encUnary) encUnary
  unfold rwEqWire rwEqBase
  have hW : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => rwNumWires p.1.1.1 p.1.1.2) encIn encUnary :=
    rwNumWires_pt.comp (fst (encProd (encProd encUnary encUnary) encUnary) encUnary).fst'
  exact unary_add' (unary_add' (unary_add' (unary_mul' (const 2) (by fun_prop)) (const 2))
    (unary_mul' (unary_add' (unary_mul' (by fun_prop) hW) (snd _ _)) (by fun_prop)))
    (unary_sub' (by fun_prop) (const 1))

private theorem rwSlotBitBase_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwSlotBitBase p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  unfold rwSlotBitBase
  have hc0 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 ≤ 0))
      (encProd encUnary encUnary) encBool := unary_le' (snd _ _) (const 0)
  have hc1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide ((p.2 - 1) % 2 ≤ 0))
      (encProd encUnary encUnary) encBool := unary_le' (by fun_prop) (const 0)
  have hb1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + (p.2 - 1) / 2 * (3 + 2 * p.1) + 3)
      (encProd encUnary encUnary) encUnary := by fun_prop
  have hb2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + (p.2 - 1) / 2 * (3 + 2 * p.1) + 3 + p.1)
      (encProd encUnary encUnary) encUnary := by fun_prop
  have hbr : ComputableInPolyTime (fun p : ℕ × ℕ =>
      if (p.2 - 1) % 2 = 0 then p.1 + (p.2 - 1) / 2 * (3 + 2 * p.1) + 3
      else p.1 + (p.2 - 1) / 2 * (3 + 2 * p.1) + 3 + p.1)
      (encProd encUnary encUnary) encUnary :=
    (ite' hc1 hb1 hb2).of_enc_eq fun p => by by_cases h : (p.2 - 1) % 2 = 0 <;> simp [h]
  exact (ite' hc0 (const 0) hbr).of_enc_eq fun p => by by_cases h : p.2 = 0 <;> simp [h]

private theorem rwEqGates_pt :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => rwEqGates q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encUnary)
      (encList encGate) := by
  let encQ := encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encUnary
  unfold rwEqGates
  refine mapWithInput (range.comp (by fun_prop : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2) encQ encUnary)) ?_
  have hc0 : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => decide (p.2 ≤ 0))
      (encProd encQ encUnary) encBool := unary_le' (snd _ _) (const 0)
  have hprev : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        if p.2 = 0 then rwConstTrue p.1.1.1.1 else p.1.1.2.1 + p.2 - 1)
      (encProd encQ encUnary) encNat := by
    unfold rwConstTrue
    exact unary_to_binary.comp ((ite' hc0
      (by fun_prop : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.1.1 + 1)
        (encProd encQ encUnary) encUnary)
      (by fun_prop : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.2.1 + p.2 - 1)
        (encProd encQ encUnary) encUnary)).of_enc_eq fun p => by by_cases h : p.2 = 0 <;> simp [h])
  have htb : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.2.testBit p.2)
      (encProd encQ encUnary) encBool :=
    binary_testBit (unary_to_binary.comp (by fun_prop)) (snd _ _)
  have hlit : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        rwInLit p.1.1.1.1 (p.1.1.2.2 + p.2) (p.1.2.testBit p.2))
      (encProd encQ encUnary) encNat := by
    unfold rwInLit
    exact unary_to_binary.comp (ite' htb
      (by fun_prop : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.2.2 + p.2)
        (encProd encQ encUnary) encUnary)
      (by fun_prop : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => p.1.1.1.1 + 2 + (p.1.1.2.2 + p.2))
        (encProd encQ encUnary) encUnary))
  exact ((const Op.and).prod (cons' hprev (cons' hlit (const [])))).of_enc_eq fun _ => rfl

private theorem rwSelectGates_pt :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        rwSelectGates q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        (encProd encUnary encUnary))
      (encList encGate) := by
  let encQ := encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
    (encProd encUnary encUnary)
  unfold rwSelectGates
  refine flatMapWithInput (range.comp (rwNumWires_pt.comp (fst _ _).fst')) ?_
  have hc1 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => decide (p.2 < p.1.2.1))
      (encProd encQ encUnary) encBool := by fun_prop
  have hvw := rwValWire_pt.comp
    ((((fst _ _).fst'.fst'.prod (fst _ _).fst'.snd'.fst').prod (snd _ _)) :
      ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        (((p.1.1.1.1, p.1.1.1.2), p.1.1.2.1), p.2)) (encProd encQ encUnary) _)
  have hwVal : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        if p.2 < p.1.2.1 then rwValWire p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.2
        else rwConstFalse p.1.1.1.2)
      (encProd encQ encUnary) encNat := by
    unfold rwConstFalse
    exact unary_to_binary.comp ((ite' hc1 hvw
      (by fun_prop : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => p.1.1.1.2)
        (encProd encQ encUnary) encUnary)).of_enc_eq
        fun p => by by_cases h : p.2 < p.1.2.1 <;> simp [h])
  have heqW : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        rwEqWire p.1.1.1.1 p.1.1.1.2 p.1.1.2.2 p.2)
      (encProd encQ encUnary) encNat :=
    unary_to_binary.comp (rwEqWire_pt.comp
      (((fst _ _).fst'.fst'.prod (fst _ _).fst'.snd'.snd').prod (snd _ _)))
  have handW : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => p.1.2.2 + 2 * p.2)
      (encProd encQ encUnary) encNat := unary_to_binary.comp (by fun_prop)
  have hc0 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => decide (p.2 ≤ 0))
      (encProd encQ encUnary) encBool := unary_le' (snd _ _) (const 0)
  have hprevO : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        if p.2 = 0 then rwConstFalse p.1.1.1.2 else p.1.2.2 + 2 * (p.2 - 1) + 1)
      (encProd encQ encUnary) encNat := by
    unfold rwConstFalse
    exact unary_to_binary.comp ((ite' hc0
      (by fun_prop : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => p.1.1.1.2)
        (encProd encQ encUnary) encUnary)
      (by fun_prop : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => p.1.2.2 + 2 * (p.2 - 1) + 1)
        (encProd encQ encUnary) encUnary)).of_enc_eq fun p => by by_cases h : p.2 = 0 <;> simp [h])
  exact cons' (((const Op.and).prod (cons' heqW (cons' hwVal (const [])))).of_enc_eq fun _ => rfl)
    (cons' (((const Op.or).prod (cons' hprevO (cons' handW (const [])))).of_enc_eq fun _ => rfl)
      (const []))

private theorem rwOpGates_pt {α : Type} {encIn : α ↪ List Bool}
    {st op0 op1 op2 vA vB : α → ℕ}
    (hst : ComputableInPolyTime st encIn encNat) (h0 : ComputableInPolyTime op0 encIn encNat)
    (h1 : ComputableInPolyTime op1 encIn encNat) (h2 : ComputableInPolyTime op2 encIn encNat)
    (hvA : ComputableInPolyTime vA encIn encNat) (hvB : ComputableInPolyTime vB encIn encNat) :
    ComputableInPolyTime (fun a => rwOpGates (st a) (op0 a) (op1 a) (op2 a) (vA a) (vB a))
      encIn (encList encGate) := by
  have mkG (op : Op) {xs : α → List ℕ} (hxs : ComputableInPolyTime xs encIn (encList encNat)) :
      ComputableInPolyTime (fun a => (op, xs a)) encIn encGate :=
    ((const op).prod hxs).of_enc_eq fun _ => rfl
  have mk1 (op : Op) {x : α → ℕ} (hx : ComputableInPolyTime x encIn encNat) :=
    mkG op (cons' hx (const []))
  have mk2 (op : Op) {x y : α → ℕ} (hx : ComputableInPolyTime x encIn encNat)
      (hy : ComputableInPolyTime y encIn encNat) :=
    mkG op (cons' hx (cons' hy (const [])))
  have mkMux {s sel lo hi : α → ℕ}
      (hs : ComputableInPolyTime s encIn encNat) (hsel : ComputableInPolyTime sel encIn encNat)
      (hlo : ComputableInPolyTime lo encIn encNat) (hhi : ComputableInPolyTime hi encIn encNat) :
      ComputableInPolyTime (fun a => rwMuxGates (s a) (sel a) (lo a) (hi a))
        encIn (encList encGate) := by
    unfold rwMuxGates
    exact cons' (mk1 .not hsel) (cons' (mk2 .and hs hlo)
      (cons' (mk2 .and hsel hhi)
        (cons' (mk2 .or (binary_add' hs (const 1)) (binary_add' hs (const 2))) (const []))))
  unfold rwOpGates
  exact listAppend' (listAppend' (listAppend'
    (cons' (mk1 .not hvA) (cons' (mk2 .and hvA hvB) (cons' (mk2 .or hvA hvB) (const []))))
    (mkMux (binary_add' hst (const 3)) h0 hst (binary_add' hst (const 1))))
    (mkMux (binary_add' hst (const 7)) h1 h0 (binary_add' hst (const 6))))
    (mkMux (binary_add' hst (const 11)) h2 (binary_add' hst (const 10)) (binary_add' hst (const 2)))

theorem computableInPolyTime_rwGenCode :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwGenCode p.1 p.2)
      (encProd encUnary encUnary) encCode := by
  let encP := encProd encUnary encUnary
  have hconst : ComputableInPolyTime (fun _ : ℕ × ℕ => rwConstBlock)
      encP (encList encGate) := const _
  have hneg : ComputableInPolyTime (fun p : ℕ × ℕ => rwNegBlock p.2) encP (encList encGate) :=
    mapWithInput (range.comp (snd _ _))
      (((const Op.not).prod (cons' (unary_to_binary.comp (snd _ _)) (const []))).of_enc_eq
        fun _ => rfl)
  have heqG : ComputableInPolyTime (fun p : ℕ × ℕ => rwEqBlock p.1 p.2) encP (encList encGate) := by
    unfold rwEqBlock
    refine flatMapWithInput (range.comp rwNumEqSlots_pt) ?_
    refine flatMapWithInput (range.comp (rwNumWires_pt.comp (fst _ _))) ?_
    let encE := encProd (encProd encP encUnary) encUnary
    have hW : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ => rwNumWires p.1.1.1 p.1.1.2) encE encUnary :=
      rwNumWires_pt.comp (fst (encProd encP encUnary) encUnary).fst'
    have hst : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        rwEqBase p.1.1.2 + (p.1.2 * rwNumWires p.1.1.1 p.1.1.2 + p.2) * p.1.1.1) encE encUnary := by
      unfold rwEqBase
      exact unary_add' (unary_add' (unary_mul' (const 2) (by fun_prop)) (const 2))
        (unary_mul' (unary_add' (unary_mul' (by fun_prop) hW) (snd _ _)) (by fun_prop))
    have hsb := rwSlotBitBase_pt.comp
      ((by fun_prop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.1.1, p.1.2)) encE _))
    exact rwEqGates_pt.comp
      ((((by fun_prop : ComputableInPolyTime
          (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.1.2, p.1.1.1)) encE _).prod
        (hst.prod hsb)).prod (snd _ _)))
  have hsimG : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => rwSimGateGates q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd encP encUnary) encUnary) (encList encGate) := by
    let encS := encProd (encProd encP encUnary) encUnary
    have hW : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ => rwNumWires q.1.1.1 q.1.1.2) encS encUnary :=
      rwNumWires_pt.comp (fst (encProd encP encUnary) encUnary).fst'
    have hgb : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ => rwGateBlockLen q.1.1.1 q.1.1.2) encS encUnary :=
      rwGateBlockLen_pt.comp (fst (encProd encP encUnary) encUnary).fst'
    have hst : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        rwIdxStart q.1.1.1 q.1.1.2 q.1.2 + q.1.1.1 + q.2 * rwGateBlockLen q.1.1.1 q.1.1.2)
        encS encUnary :=
      unary_add' (unary_add' (rwIdxStart_pt.comp (fst _ _)) (by fun_prop))
        (unary_mul' (snd _ _) hgb)
    have hlim : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 + q.2)
        encS encUnary := by
      fun_prop
    have hselA := rwSelectGates_pt.comp
      ((((fst _ _).fst'.prod ((fst _ _).snd'.prod (by fun_prop :
        ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => 1 + 2 * q.2) encS encUnary))).prod
        (hlim.prod hst)))
    have hselB := rwSelectGates_pt.comp
      ((((fst _ _).fst'.prod ((fst _ _).snd'.prod (by fun_prop :
        ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 + 2 * q.2) encS encUnary))).prod
        (hlim.prod (unary_add' hst (unary_mul' (const 2) hW)))))
    have hop := rwOpGates_pt
      (unary_to_binary.comp (unary_add' hst (unary_mul' (const 4) hW)))
      (unary_to_binary.comp (by fun_prop : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 + q.2 * (3 + 2 * q.1.1.1)) encS encUnary))
      (unary_to_binary.comp (by fun_prop : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 + q.2 * (3 + 2 * q.1.1.1) + 1) encS encUnary))
      (unary_to_binary.comp (by fun_prop : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 + q.2 * (3 + 2 * q.1.1.1) + 2) encS encUnary))
      (unary_to_binary.comp (unary_sub' (unary_add' hst (unary_mul' (const 2) hW)) (const 1)))
      (unary_to_binary.comp (unary_sub' (unary_add' hst (unary_mul' (const 4) hW)) (const 1)))
    unfold rwSimGateGates
    exact listAppend' (listAppend' hselA hselB) hop
  have hidxG : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => rwIdxGates q.1.1 q.1.2 q.2)
      (encProd encP encUnary) (encList encGate) := by
    let encI := encProd encP encUnary
    have hinit : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
        (List.range q.1.1).map fun r => (Op.const (q.2.testBit r), ([] : List ℕ)))
        encI (encList encGate) := by
      refine mapWithInput (range.comp (by fun_prop)) ?_
      have htb := binary_testBit (unary_to_binary.comp (by fun_prop :
        ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.2) (encProd encI encUnary) encUnary))
        (snd _ _)
      have hop : ComputableInPolyTime
          (fun r : ((ℕ × ℕ) × ℕ) × ℕ => Op.const (r.1.2.testBit r.2))
          (encProd encI encUnary) encOp :=
        (ite' (encMid := encOp) htb (const (Op.const true)) (const (Op.const false))).of_enc_eq
          fun r => by cases h : r.1.2.testBit r.2 <;> simp [h]
      exact (hop.prod (const [])).of_enc_eq fun _ => rfl
    have hsim : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
        (List.range (rwGateBudget q.1.1 q.1.2)).flatMap fun t => rwSimGateGates q.1.1 q.1.2 q.2 t)
        encI (encList encGate) :=
      flatMapWithInput (range.comp (rwGateBudget_pt.comp (fst _ _))) hsimG
    have hstO := unary_add'
      (unary_add' rwIdxStart_pt (by fun_prop : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => q.1.1) encI encUnary))
      (unary_mul' (rwGateBudget_pt.comp (fst _ _)) (rwGateBlockLen_pt.comp (fst _ _)))
    have houtS := rwSelectGates_pt.comp
      ((((fst _ _).prod ((snd _ _).prod (const 0))).prod
        ((rwNumWires_pt.comp (fst _ _)).prod hstO)))
    unfold rwIdxGates
    exact listAppend' (listAppend' hinit hsim) houtS
  have hevalG : ComputableInPolyTime (fun p : ℕ × ℕ => rwEvalBlock p.1 p.2)
      encP (encList encGate) :=
    flatMapWithInput (range.comp (by fun_prop)) hidxG
  have houts : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (2 * p.2)).map fun idx => rwOutWire p.1 p.2 idx)
      encP (encList encNat) :=
    mapWithInput (range.comp (by fun_prop)) (unary_to_binary.comp
      (show ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rwOutWire p.1.1 p.1.2 p.2)
          (encProd encP encUnary) encUnary by
        unfold rwOutWire
        exact unary_sub' (unary_add' rwIdxStart_pt (rwIdxBlockLen_pt.comp (fst _ _))) (const 1)))
  unfold rwGenCode
  exact ((listAppend' (listAppend' (listAppend' hconst hneg) heqG) hevalG).prod houts).of_enc_eq
    fun _ => rfl

end PolyTimeGen

/-! ### 5. Mux tree, trivial synthesis, and Korten GGM compression circuit -/

/-- Single-bit 2-to-1 De Morgan multiplexer circuit (`size = 4`). -/
@[expose] def rwBitMux : Circuit signature (1 + (1 + 1)) 1 :=
  let notSel : Circuit signature (1 + (1 + 1)) 1 :=
    (Circuit.oneGate (σ := signature) Op.not fun _ => (0 : Fin 1)).comp
      (Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (1 + 1) (0 : Fin 1))
  let loBranch : Circuit signature (1 + (1 + 1)) 1 :=
    (Circuit.oneGate (σ := signature) Op.and fun i : Fin 2 => i).comp
      (notSel.append (Circuit.wiring signature fun _ : Fin 1 =>
        Fin.natAdd 1 (Fin.castAdd 1 (0 : Fin 1))))
  let hiBranch : Circuit signature (1 + (1 + 1)) 1 :=
    (Circuit.oneGate (σ := signature) Op.and fun i : Fin 2 => i).comp
      ((Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (1 + 1) (0 : Fin 1)).append
        (Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1))))
  (Circuit.oneGate (σ := signature) Op.or fun i : Fin 2 => i).comp (loBranch.append hiBranch)

private theorem size_rwBitMux : rwBitMux.size = 4 := by
  simp [rwBitMux, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, Circuit.size_oneGate]

private theorem eval_rwBitMux (sel lo hi : Bool) :
    rwBitMux.eval interpretation
      (Fin.append (fun _ : Fin 1 => sel)
        (Fin.append (fun _ : Fin 1 => lo) (fun _ : Fin 1 => hi))) 0 =
      if sel then hi else lo := by
  cases sel <;> cases lo <;> cases hi <;> decide

/-- `k`-bit parallel 2-to-1 multiplexer circuit (`size = 4 * k`). -/
@[expose] def rwMuxVecCircuit (k : ℕ) : Circuit signature (1 + (k + k)) k :=
  Circuit.pi fun j : Fin k =>
    rwBitMux.comp
      ((Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (k + k) (0 : Fin 1)).append
        ((Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd 1 (Fin.castAdd k j)).append
          (Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd 1 (Fin.natAdd k j))))

theorem size_rwMuxVecCircuit (k : ℕ) : (rwMuxVecCircuit k).size = 4 * k := by
  unfold rwMuxVecCircuit
  rw [Circuit.size_pi]
  simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, size_rwBitMux,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

theorem eval_rwMuxVecCircuit {k : ℕ} (sel : Bool) (lo hi : BitString k) :
    (rwMuxVecCircuit k).eval interpretation
      (Fin.append (fun _ : Fin 1 => sel) (Fin.append lo hi)) =
      if sel then hi else lo := by
  funext j
  unfold rwMuxVecCircuit
  rw [Circuit.eval_pi]
  dsimp only
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_wiring, Circuit.eval_wiring, Circuit.eval_wiring]
  have h1 : (Fin.append (fun _ : Fin 1 => sel) (Fin.append lo hi) ∘
      fun _ : Fin 1 => Fin.castAdd (k + k) 0) = fun _ => sel := by
    funext _; simp [Fin.append_left]
  have h2 : (Fin.append (fun _ : Fin 1 => sel) (Fin.append lo hi) ∘
      fun _ : Fin 1 => Fin.natAdd 1 (Fin.castAdd k j)) = fun _ => lo j := by
    funext _; simp [Fin.append_right, Fin.append_left]
  have h3 : (Fin.append (fun _ : Fin 1 => sel) (Fin.append lo hi) ∘
      fun _ : Fin 1 => Fin.natAdd 1 (Fin.natAdd k j)) = fun _ => hi j := by
    funext _; simp only [Function.comp_apply, Fin.append_right]
  rw [h1, h2, h3, eval_rwBitMux]
  cases sel <;> rfl

/-- Depth-`p` multiplexer lookup tree selecting entry `x` from a `2 ^ p`-bit table. -/
@[expose] def rwMuxTreeCircuit : (p : ℕ) → Circuit signature (p + 2 ^ p) 1
  | 0 => Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd 0 (0 : Fin 1)
  | p + 1 =>
    let sel : Circuit signature ((p + 1) + 2 ^ (p + 1)) 1 :=
      Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (2 ^ (p + 1)) (0 : Fin (p + 1))
    let loIn : Circuit signature ((p + 1) + 2 ^ (p + 1)) (p + 2 ^ p) :=
      (Circuit.wiring signature fun i : Fin p => Fin.castAdd (2 ^ (p + 1)) i.succ).append
        (Circuit.wiring signature fun j : Fin (2 ^ p) =>
          Fin.natAdd (p + 1) ⟨2 * j.val, by rw [pow_succ']; omega⟩)
    let hiIn : Circuit signature ((p + 1) + 2 ^ (p + 1)) (p + 2 ^ p) :=
      (Circuit.wiring signature fun i : Fin p => Fin.castAdd (2 ^ (p + 1)) i.succ).append
        (Circuit.wiring signature fun j : Fin (2 ^ p) =>
          Fin.natAdd (p + 1) ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩)
    rwBitMux.comp (sel.append (((rwMuxTreeCircuit p).comp loIn).append
      ((rwMuxTreeCircuit p).comp hiIn)))

theorem size_rwMuxTreeCircuit_le (p : ℕ) : (rwMuxTreeCircuit p).size + 4 ≤ 4 * 2 ^ p := by
  induction p with
  | zero => simp [rwMuxTreeCircuit]
  | succ p ih =>
    unfold rwMuxTreeCircuit
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, size_rwBitMux,
      add_zero, zero_add]
    rw [pow_succ']
    omega

theorem eval_rwMuxTreeCircuit : ∀ (p : ℕ) (x : BitString p) (tbl : BitString (2 ^ p)),
    (rwMuxTreeCircuit p).eval interpretation (Fin.append x tbl) 0 = tbl (BitString.equivFin p x)
  | 0, x, tbl => by
    unfold rwMuxTreeCircuit; simp only [Circuit.eval_wiring]
    have h0 : BitString.equivFin 0 x = 0 :=
      Fin.ext (Nat.lt_one_iff.mp (BitString.equivFin 0 x).isLt)
    rw [h0]; rfl
  | p + 1, x, tbl => by
    unfold rwMuxTreeCircuit
    simp only [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
    have hsel : (Fin.append x tbl ∘ fun _ : Fin 1 => Fin.castAdd (2 ^ (p + 1)) 0) =
        fun _ : Fin 1 => x 0 := by funext _; simp [Fin.append_left]
    have h1 : (Fin.append x tbl ∘ fun i : Fin p => Fin.castAdd (2 ^ (p + 1)) i.succ) =
        fun i : Fin p => x i.succ := by funext i; simp [Fin.append_left]
    have h2 : (Fin.append x tbl ∘ fun j : Fin (2 ^ p) =>
        Fin.natAdd (p + 1) ⟨2 * j.val, by rw [pow_succ']; omega⟩) =
        fun j : Fin (2 ^ p) => tbl ⟨2 * j.val, by rw [pow_succ']; omega⟩ := by
      funext j; simp only [Function.comp_apply, Fin.append_right]
    have h3 : (Fin.append x tbl ∘ fun j : Fin (2 ^ p) =>
        Fin.natAdd (p + 1) ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩) =
        fun j : Fin (2 ^ p) => tbl ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ := by
      funext j; simp only [Function.comp_apply, Fin.append_right]
    rw [hsel, h1, h2, h3]
    have hlo := eval_rwMuxTreeCircuit p (Fin.tail x)
      (fun j : Fin (2 ^ p) => tbl ⟨2 * j.val, by rw [pow_succ']; omega⟩)
    have hhi := eval_rwMuxTreeCircuit p (Fin.tail x)
      (fun j : Fin (2 ^ p) => tbl ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩)
    have hA : (rwMuxTreeCircuit p).eval interpretation
        (Fin.append (fun i : Fin p => x i.succ)
          (fun j : Fin (2 ^ p) => tbl ⟨2 * j.val, by rw [pow_succ']; omega⟩)) =
        fun _ => tbl ⟨2 * (BitString.equivFin p (Fin.tail x)).val, by
          have := (BitString.equivFin p (Fin.tail x)).isLt; rw [pow_succ']; omega⟩ := by
      funext i; rw [Subsingleton.elim i 0]; exact hlo
    have hB : (rwMuxTreeCircuit p).eval interpretation
        (Fin.append (fun i : Fin p => x i.succ)
          (fun j : Fin (2 ^ p) => tbl ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩)) =
        fun _ => tbl ⟨2 * (BitString.equivFin p (Fin.tail x)).val + 1, by
          have := (BitString.equivFin p (Fin.tail x)).isLt; rw [pow_succ']; omega⟩ := by
      funext i; rw [Subsingleton.elim i 0]; exact hhi
    rw [hA, hB, eval_rwBitMux]
    have hval := BitString.val_equivFin_cons (x 0) (Fin.tail x)
    rw [Fin.cons_self_tail] at hval
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg tbl (Fin.ext (by rw [hval, hx0]; simp))
    · simp only [↓reduceIte]
      exact congrArg tbl (Fin.ext (by rw [hval, hx0]; simp; ring))

theorem exists_circuit_trivial_of_truthTable {k : ℕ} (f : BitString k → Bool) :
    ∃ C : Circuit signature k 1, C.size ≤ 4 * 2 ^ k + 2 ∧
      ∀ x, C.eval interpretation x 0 = f x := by
  let tbl : BitString (2 ^ k) := fun j => f ((BitString.equivFin k).symm j)
  let C : Circuit signature k 1 :=
    (rwMuxTreeCircuit k).comp ((Circuit.id signature k).append (wordConstCircuit k tbl))
  refine ⟨C, ?_, fun x => ?_⟩
  · simp only [C, Circuit.id, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
      size_wordConstCircuit, zero_add]
    have := size_rwMuxTreeCircuit_le k; omega
  · simp only [C, Circuit.id, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
      eval_wordConstCircuit]
    change (rwMuxTreeCircuit k).eval interpretation (Fin.append x tbl) 0 = f x
    rw [eval_rwMuxTreeCircuit]; simp [tbl]

/-- GGM tree circuit evaluating `t` rounds of length-doubling generator `G` from `root`. -/
@[expose] def rwGGMTreeCircuit {n' : ℕ} (G : Circuit signature n' (n' + n')) (root : BitString n') :
    (t : ℕ) → Circuit signature t n'
  | 0 => wordConstCircuit 0 root
  | t + 1 =>
    let sel : Circuit signature (t + 1) 1 := Circuit.wiring signature fun _ => (0 : Fin (t + 1))
    let tail : Circuit signature (t + 1) t := Circuit.wiring signature fun i : Fin t => i.succ
    (rwMuxVecCircuit n').comp (sel.append (G.comp ((rwGGMTreeCircuit G root t).comp tail)))

theorem size_rwGGMTreeCircuit {n' : ℕ} (G : Circuit signature n' (n' + n')) (root : BitString n') :
    ∀ t : ℕ, (rwGGMTreeCircuit G root t).size = 2 + t * (G.size + 4 * n')
  | 0 => by simp [rwGGMTreeCircuit]
  | t + 1 => by
    unfold rwGGMTreeCircuit
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, size_rwMuxVecCircuit,
      size_rwGGMTreeCircuit G root t, zero_add]
    ring

theorem exists_circuit_of_ggm_layers {p t : ℕ}
    (G : Circuit signature (2 ^ p) (2 ^ p + 2 ^ p))
    (blocks : (ℓ : ℕ) → ℕ → BitString (2 ^ p))
    (hstep : ∀ ℓ < t, ∀ k < 2 ^ (t - (ℓ + 1)),
      G.eval interpretation (blocks (ℓ + 1) k) =
        Fin.append (blocks ℓ (2 * k)) (blocks ℓ (2 * k + 1))) :
    ∃ C : Circuit signature (p + t) 1,
      C.size ≤ 2 + t * (G.size + 4 * 2 ^ p) + 4 * 2 ^ p ∧
      ∀ (xLow : BitString p) (xHigh : BitString t),
        C.eval interpretation (Fin.append xLow xHigh) 0 =
          blocks 0 (BitString.equivFin t xHigh).val (BitString.equivFin p xLow) := by
  let root : BitString (2 ^ p) := blocks t 0
  have hleaf : ∀ r ≤ t, ∀ xH : BitString r,
      (rwGGMTreeCircuit G root r).eval interpretation xH =
        blocks (t - r) (BitString.equivFin r xH).val := by
    intro r
    induction r with
    | zero =>
      intro _ xH
      simp only [rwGGMTreeCircuit, eval_wordConstCircuit, Nat.sub_zero, root]
      exact congrArg (blocks t) (Nat.lt_one_iff.mp (BitString.equivFin 0 xH).isLt).symm
    | succ r ih =>
      intro hr xH
      unfold rwGGMTreeCircuit
      rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_comp,
        Circuit.eval_wiring, Circuit.eval_wiring]
      change (rwMuxVecCircuit (2 ^ p)).eval interpretation
        (Fin.append (fun _ => xH 0) (G.eval interpretation
          ((rwGGMTreeCircuit G root r).eval interpretation (Fin.tail xH)))) = _
      rw [ih (by omega) (Fin.tail xH),
        show t - r = (t - (r + 1)) + 1 by omega,
        hstep (t - (r + 1)) (by omega) (BitString.equivFin r (Fin.tail xH)).val
          (by rw [show t - (t - (r + 1) + 1) = r by omega]; exact (BitString.equivFin r _).isLt),
        eval_rwMuxVecCircuit]
      have hval := BitString.val_equivFin_cons (xH 0) (Fin.tail xH)
      rw [Fin.cons_self_tail] at hval
      cases hx0 : xH 0
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval, hx0]; simp
      · simp only [↓reduceIte]; rw [hval, hx0]; simp [Nat.add_comm]
  let lowW : Circuit signature (p + t) p := Circuit.wiring signature (Fin.castAdd t)
  let highW : Circuit signature (p + t) t := Circuit.wiring signature (Fin.natAdd p)
  let C : Circuit signature (p + t) 1 :=
    (rwMuxTreeCircuit p).comp (lowW.append ((rwGGMTreeCircuit G root t).comp highW))
  refine ⟨C, ?_, fun xLow xHigh => ?_⟩
  · simp only [C, lowW, highW, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
      size_rwGGMTreeCircuit, zero_add]
    have := size_rwMuxTreeCircuit_le p; omega
  · simp only [C, lowW, highW, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
    have hlow : Fin.append xLow xHigh ∘ Fin.castAdd t = xLow :=
      funext (Fin.append_left xLow xHigh)
    have hhigh : Fin.append xLow xHigh ∘ Fin.natAdd p = xHigh :=
      funext (Fin.append_right xLow xHigh)
    rw [hlow, hhigh, eval_rwMuxTreeCircuit, hleaf t le_rfl xHigh, Nat.sub_self]

end Cslib.Complexity.RenWilliams
