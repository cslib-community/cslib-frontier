/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Code
public import CslibFrontier.Computability.MCSP.NP
-- `import all` to reuse private layout-arithmetic (`two_mul_two_pow_sub_one`,
-- `rwSlotBitBase_{zero,left,right,add_le}`) and indexed gate-lookup
-- (`rwGenCode_getElem?_*`, `rwSelectGates_getElem?_*`, `rwSimGateGates_getElem?_*`)
-- lemmas of `rwGenCode` without expanding the public API surface.
import all CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Code
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import Mathlib.Data.List.GetD

/-!
# Semantic Completeness of the Universal De Morgan Truth-Table Generator

This module proves that for every `n ≥ 6`, the universal circuit `rwGenCircuit n hn` hits the
`2 ^ n`-bit truth table of every `n`-input De Morgan circuit of size at most
`2 ^ n / (5 * (n + 1))`.

## Main results

* `Cslib.Complexity.RenWilliams.rwGenCircuit_hits_of_size_le`: every `n`-input De Morgan circuit
  (`n ≥ 6`) of size at most `2 ^ n / (5 * (n + 1))` has its truth table in the range of
  `rwGenCircuit n hn`.

## Implementation notes

The proof factors cleanly along the sub-gadgets of `rwGenCode`:

1. Single-gate `evalCode` evaluation rules (`getD_evalCode_const`, `getD_evalCode_not`,
   `getD_evalCode_and`, `getD_evalCode_or`) eliminate boilerplate `interpretation` unfolding.
2. Gadget semantic lemmas verify the 4-gate multiplexer (`eval_rwMuxGates`), the 15-gate universal
   De Morgan opcode evaluator (`eval_rwOpGates`), the `n`-bit equality decoders (`eval_rwEqWire`),
   and the `rwNumWires`-way one-hot wire selector (`eval_rwSelectGates`).
3. Compact description lemmas (`rwCompactGateRow`, `rwCompactInput`) encode an arbitrary small
   circuit `D` into `2 ^ (n - 1)` bits and expose each output/opcode/argument bit slice, reducing
   `rwGenCircuit_hits_of_size_le` to a strong induction matching the simulated trace against `D`.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Single-gate and multiplexer/opcode gadget evaluation in `evalCode` -/

section TraceGadgets

variable {xList : List Bool} {gates : List (Op × List ℕ)}
variable (hcode : Program.IsCodeFrom signature xList.length 0 gates)
include hcode

private theorem getD_evalCode_const {j : ℕ} {b : Bool}
    (hg : gates[j]? = some (Op.const b, [])) :
    (evalCode interpretation false xList gates).getD (xList.length + j) false = b := by
  simpa [interpretation] using getD_evalCode interpretation false xList hcode hg

private theorem getD_evalCode_not {j a : ℕ} (hg : gates[j]? = some (Op.not, [a])) :
    (evalCode interpretation false xList gates).getD (xList.length + j) false =
      !((evalCode interpretation false xList gates).getD a false) := by
  simpa [interpretation, Fin.val_zero] using getD_evalCode interpretation false xList hcode hg

private theorem getD_evalCode_and {j a b : ℕ} (hg : gates[j]? = some (Op.and, [a, b])) :
    (evalCode interpretation false xList gates).getD (xList.length + j) false =
      ((evalCode interpretation false xList gates).getD a false &&
        (evalCode interpretation false xList gates).getD b false) := by
  simpa [interpretation, Fin.val_zero, Fin.val_one] using
    getD_evalCode interpretation false xList hcode hg

private theorem getD_evalCode_or {j a b : ℕ} (hg : gates[j]? = some (Op.or, [a, b])) :
    (evalCode interpretation false xList gates).getD (xList.length + j) false =
      ((evalCode interpretation false xList gates).getD a false ||
        (evalCode interpretation false xList gates).getD b false) := by
  simpa [interpretation, Fin.val_zero, Fin.val_one] using
    getD_evalCode interpretation false xList hcode hg

private theorem eval_rwMuxGates {start sel lo hi : ℕ} (hle : xList.length ≤ start)
    (hmux : ∀ k < 4, gates[start - xList.length + k]? = (rwMuxGates start sel lo hi)[k]?) :
    (evalCode interpretation false xList gates).getD (start + 3) false =
      if (evalCode interpretation false xList gates).getD sel false
      then (evalCode interpretation false xList gates).getD hi false
      else (evalCode interpretation false xList gates).getD lo false := by
  have h0 := getD_evalCode_not hcode (hmux 0 (by omega))
  have h1 := getD_evalCode_and hcode (hmux 1 (by omega))
  have h2 := getD_evalCode_and hcode (hmux 2 (by omega))
  have h3 := getD_evalCode_or hcode (hmux 3 (by omega))
  have ha0 : xList.length + (start - xList.length + 0) = start := by omega
  have ha1 : xList.length + (start - xList.length + 1) = start + 1 := by omega
  have ha2 : xList.length + (start - xList.length + 2) = start + 2 := by omega
  have ha3 : xList.length + (start - xList.length + 3) = start + 3 := by omega
  rw [ha0] at h0
  rw [ha1] at h1
  rw [ha2] at h2
  rw [ha3] at h3
  rw [h3, h1, h2, h0]
  cases (evalCode interpretation false xList gates).getD sel false <;>
    cases (evalCode interpretation false xList gates).getD lo false <;>
    cases (evalCode interpretation false xList gates).getD hi false <;>
    rfl

private def rwEvalOp (op : Op) (a b : Bool) : Bool :=
  match op with
  | .const c => c
  | .not => !a
  | .and => a && b
  | .or => a || b

private theorem eval_rwOpGates {start op0 op1 op2 valA valB : ℕ} (hle : xList.length ≤ start)
    (hop : ∀ k < 15,
      gates[start - xList.length + k]? = (rwOpGates start op0 op1 op2 valA valB)[k]?)
    (op : Op)
    (hb0 : (evalCode interpretation false xList gates).getD op0 false = op.bits.getD 0 false)
    (hb1 : (evalCode interpretation false xList gates).getD op1 false = op.bits.getD 1 false)
    (hb2 : (evalCode interpretation false xList gates).getD op2 false = op.bits.getD 2 false) :
    (evalCode interpretation false xList gates).getD (start + 14) false =
      rwEvalOp op
        ((evalCode interpretation false xList gates).getD valA false)
        ((evalCode interpretation false xList gates).getD valB false) := by
  -- Evaluate the three candidate De Morgan operations (`not`, `and`, `or`).
  have hg0 := getD_evalCode_not hcode (hop 0 (by omega))
  have hg1 := getD_evalCode_and hcode (hop 1 (by omega))
  have hg2 := getD_evalCode_or hcode (hop 2 (by omega))
  have ha0 : xList.length + (start - xList.length + 0) = start := by omega
  have ha1 : xList.length + (start - xList.length + 1) = start + 1 := by omega
  have ha2 : xList.length + (start - xList.length + 2) = start + 2 := by omega
  rw [ha0] at hg0
  rw [ha1] at hg1
  rw [ha2] at hg2
  -- Evaluate the three 4-gate multiplexers selecting according to `(op0, op1, op2)`.
  have hm1 := eval_rwMuxGates hcode (start := start + 3) (sel := op0) (lo := start)
    (hi := start + 1) (by omega) fun k hk => by
      have hidx : start + 3 - xList.length + k = start - xList.length + (3 + k) := by omega
      rw [hidx, hop (3 + k) (by omega)]
      rcases k with _ | _ | _ | _ | k <;> first | rfl | omega
  have hm2 := eval_rwMuxGates hcode (start := start + 7) (sel := op1) (lo := op0)
    (hi := start + 6) (by omega) fun k hk => by
      have hidx : start + 7 - xList.length + k = start - xList.length + (7 + k) := by omega
      rw [hidx, hop (7 + k) (by omega)]
      rcases k with _ | _ | _ | _ | k <;> first | rfl | omega
  have hm3 := eval_rwMuxGates hcode (start := start + 11) (sel := op2) (lo := start + 10)
    (hi := start + 2) (by omega) fun k hk => by
      have hidx : start + 11 - xList.length + k = start - xList.length + (11 + k) := by omega
      rw [hidx, hop (11 + k) (by omega)]
      rcases k with _ | _ | _ | _ | k <;> first | rfl | omega
  -- Match each opcode's 3-bit pattern (`Op.bits`) to the selected branch.
  have h14 : start + 11 + 3 = start + 14 := by omega
  have h10 : start + 7 + 3 = start + 10 := by omega
  have h6 : start + 3 + 3 = start + 6 := by omega
  rw [h14] at hm3
  rw [h10] at hm2
  rw [h6] at hm1
  rw [hm3, hm2, hm1, hg0, hg1, hg2, hb0, hb1, hb2]
  cases op with
  | const b => cases b <;> rfl
  | not => rfl
  | and => rfl
  | or => rfl

end TraceGadgets

/-! ### 2. Equality-decoder and wire-selector semantics for `rwGenCode` -/

section GenTrace

variable {n : ℕ} (hn : 6 ≤ n) {xList : List Bool} (hx_len : xList.length = 2 ^ (n - 1))
include hn hx_len

private theorem isCodeFrom_rwGenCode_xList :
    Program.IsCodeFrom signature xList.length 0 (rwGenCode n (2 ^ (n - 1))).1 :=
  hx_len.symm ▸ (Circuit.isSome_ofCode_iff.mp (isSome_ofCode_rwGenCode hn)).1

private theorem eval_rwConstFalse :
    (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
      (rwConstFalse (2 ^ (n - 1))) false = false := by
  have h := getD_evalCode_const (isCodeFrom_rwGenCode_xList hn hx_len)
    (rwGenCode_getElem?_const0 n (2 ^ (n - 1)))
  simpa [hx_len, rwConstFalse] using h

private theorem eval_rwConstTrue :
    (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
      (rwConstTrue (2 ^ (n - 1))) false = true := by
  have h := getD_evalCode_const (isCodeFrom_rwGenCode_xList hn hx_len)
    (rwGenCode_getElem?_const1 n (2 ^ (n - 1)))
  simpa [hx_len, rwConstTrue] using h

private theorem eval_rwInLit {i : ℕ} (hi : i < 2 ^ (n - 1)) (b : Bool) :
    (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
      (rwInLit (2 ^ (n - 1)) i b) false = (xList.getD i false == b) := by
  set N := 2 ^ (n - 1)
  have hin : (evalCode interpretation false xList (rwGenCode n N).1).getD i false =
      xList.getD i false :=
    getD_evalCode_of_lt interpretation false xList _ (by omega)
  unfold rwInLit
  cases b with
  | false =>
    have hneg := getD_evalCode_not (isCodeFrom_rwGenCode_xList hn hx_len)
      (rwGenCode_getElem?_neg n N i hi)
    have haddr : xList.length + (2 + i) = N + 2 + i := by omega
    rw [haddr, hin] at hneg
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hneg]
    cases xList.getD i false <;> rfl
  | true =>
    simp only [↓reduceIte, hin, beq_true]

private theorem eval_rwEqWire {slot u : ℕ}
    (hslot : slot < rwNumEqSlots n (2 ^ (n - 1))) (hu : u < rwNumWires n (2 ^ (n - 1))) :
    (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
      (rwEqWire n (2 ^ (n - 1)) slot u) false =
      decide (∀ r < n, xList.getD (rwSlotBitBase n slot + r) false = u.testBit r) := by
  set N := 2 ^ (n - 1)
  set W := rwNumWires n N
  set trace := evalCode interpretation false xList (rwGenCode n N).1
  have hcode := isCodeFrom_rwGenCode_xList hn hx_len
  have hsbl := rwSlotBitBase_add_le hn hslot
  -- Induct along the `n`-gate AND-chain computing bit equality on `0 .. r`.
  have hstep : ∀ r < n,
      trace.getD (rwEqBase N + (slot * W + u) * n + r) false =
        decide (∀ k ≤ r, xList.getD (rwSlotBitBase n slot + k) false = u.testBit k) := by
    intro r hr
    induction r with
    | zero =>
      have h := getD_evalCode_and hcode (rwGenCode_getElem?_eq n N slot u 0 hslot hu hr)
      have haddr : xList.length + (2 + N + (slot * W + u) * n + 0) =
          rwEqBase N + (slot * W + u) * n + 0 := by
        unfold rwEqBase
        omega
      have hct := eval_rwConstTrue hn hx_len
      have hb0 := eval_rwInLit hn hx_len (i := rwSlotBitBase n slot + 0) (by omega) (u.testBit 0)
      rw [haddr] at h
      simp only [↓reduceIte] at h
      change trace.getD _ false = (trace.getD (rwConstTrue N) false &&
        trace.getD (rwInLit N (rwSlotBitBase n slot + 0) (u.testBit 0)) false) at h
      rw [h, hct, hb0, Bool.true_and, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq, Nat.le_zero, forall_eq]
    | succ r ih =>
      have h := getD_evalCode_and hcode (rwGenCode_getElem?_eq n N slot u (r + 1) hslot hu hr)
      have haddr : xList.length + (2 + N + (slot * rwNumWires n N + u) * n + (r + 1)) =
          rwEqBase N + (slot * W + u) * n + (r + 1) := by
        unfold rwEqBase
        dsimp only [W]
        omega
      have hsub : rwEqBase N + (slot * rwNumWires n N + u) * n + (r + 1) - 1 =
          rwEqBase N + (slot * W + u) * n + r := by
        dsimp only [W]
        omega
      have hbr := eval_rwInLit hn hx_len (i := rwSlotBitBase n slot + (r + 1)) (by omega)
        (u.testBit (r + 1))
      rw [haddr] at h
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hsub] at h
      change trace.getD _ false = (trace.getD (rwEqBase N + (slot * W + u) * n + r) false &&
        trace.getD (rwInLit N (rwSlotBitBase n slot + (r + 1)) (u.testBit (r + 1))) false) at h
      rw [h, ih (by omega), hbr, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨hp, hc⟩ k hk
        rcases Nat.eq_or_lt_of_le hk with rfl | hl
        · exact hc
        · exact hp k (by omega)
      · intro ha
        exact ⟨fun k hk => ha k (by omega), ha (r + 1) le_rfl⟩
  unfold rwEqWire
  rw [hstep (n - 1) (by omega), Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h k hk => h k (by omega), fun h k hk => h k (by omega)⟩

private theorem eval_rwSelectGates {idx slot limit start uT : ℕ}
    (hlim : limit ≤ rwNumWires n (2 ^ (n - 1))) (hNst : 2 ^ (n - 1) ≤ start)
    (hmatch : ∀ off < 2 * rwNumWires n (2 ^ (n - 1)),
      (rwGenCode n (2 ^ (n - 1))).1[start - 2 ^ (n - 1) + off]? =
        (rwSelectGates n (2 ^ (n - 1)) idx slot limit start)[off]?)
    (huT : uT < limit)
    (heq_u : ∀ u < rwNumWires n (2 ^ (n - 1)),
      (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
        (rwEqWire n (2 ^ (n - 1)) slot u) false = decide (u = uT)) :
    (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
      (start + 2 * rwNumWires n (2 ^ (n - 1)) - 1) false =
      (evalCode interpretation false xList (rwGenCode n (2 ^ (n - 1))).1).getD
        (rwValWire n (2 ^ (n - 1)) idx uT) false := by
  set N := 2 ^ (n - 1)
  set W := rwNumWires n N
  set trace := evalCode interpretation false xList (rwGenCode n N).1
  have hcode := isCodeFrom_rwGenCode_xList hn hx_len
  have hcf := eval_rwConstFalse hn hx_len
  -- Induct along the OR-prefix accumulator for wire indices `0 .. k`.
  have hloop : ∀ k < W,
      trace.getD (start + 2 * k + 1) false =
        if uT ≤ k then trace.getD (rwValWire n N idx uT) false else false := by
    intro k hk
    induction k with
    | zero =>
      have h0 := getD_evalCode_and hcode ((hmatch 0 (by omega)).trans
        (rwSelectGates_getElem?_even n N idx slot limit start 0 hk))
      have h1 := getD_evalCode_or hcode ((hmatch 1 (by omega)).trans
        (rwSelectGates_getElem?_odd n N idx slot limit start 0 hk))
      have ha0 : xList.length + (start - N + 0) = start := by omega
      have ha1 : xList.length + (start - N + 1) = start + 2 * 0 + 1 := by omega
      have hs0 : start + 2 * 0 = start := by omega
      rw [ha0] at h0
      rw [ha1, hs0] at h1
      simp only [↓reduceIte] at h1
      change trace.getD (start + 2 * 0 + 1) false =
        (trace.getD (rwConstFalse N) false || trace.getD start false) at h1
      rw [h1, hcf, Bool.false_or, h0, heq_u 0 hk]
      dsimp only [trace, N]
      by_cases hz : uT = 0
      · subst hz
        simp [huT]
      · have hnot : ¬ uT ≤ 0 := by omega
        simp [Ne.symm hz, hnot]
    | succ k ih =>
      have h0 := getD_evalCode_and hcode ((hmatch (2 * (k + 1)) (by omega)).trans
        (rwSelectGates_getElem?_even n N idx slot limit start (k + 1) hk))
      have h1 := getD_evalCode_or hcode ((hmatch (2 * (k + 1) + 1) (by omega)).trans
        (rwSelectGates_getElem?_odd n N idx slot limit start (k + 1) hk))
      have ha0 : xList.length + (start - N + 2 * (k + 1)) = start + 2 * (k + 1) := by omega
      have ha1 : xList.length + (start - N + (2 * (k + 1) + 1)) =
          start + 2 * (k + 1) + 1 := by omega
      rw [ha0] at h0
      rw [ha1] at h1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h1
      rw [h1, h0, ih (by omega), heq_u (k + 1) hk]
      dsimp only [trace, N]
      by_cases heqk : uT = k + 1
      · subst heqk
        simp [huT, Nat.not_le.mpr (Nat.lt_succ_self k)]
      · by_cases hle : uT ≤ k
        · have hle' : uT ≤ k + 1 := by omega
          simp [hle, hle', Ne.symm heqk]
        · have hnot' : ¬ uT ≤ k + 1 := by omega
          simp [hle, hnot', Ne.symm heqk]
  have hWpos : 0 < W := by
    dsimp only [W, rwNumWires]
    omega
  have hlast := hloop (W - 1) (by omega)
  have haddr : start + 2 * (W - 1) + 1 = start + 2 * W - 1 := by omega
  rw [haddr] at hlast
  rw [hlast, ite_eq_left (by omega)]

end GenTrace

/-! ### 3. Compact circuit encoding and completeness of `rwGenCircuit` -/

private def rwCompactGateRow (n : ℕ) (g : Op × List ℕ) : List Bool :=
  g.1.bits ++ BitString.lowBits n (g.2.getD 0 0) ++ BitString.lowBits n (g.2.getD 1 0)

private theorem length_rwCompactGateRow (n : ℕ) (g : Op × List ℕ) :
    (rwCompactGateRow n g).length = 3 + 2 * n := by
  simp [rwCompactGateRow]
  omega

private theorem decide_forall_testBit_eq {n u v : ℕ} {f : ℕ → Bool}
    (hu : u < 2 ^ n) (hv : v < 2 ^ n) (hf : ∀ r < n, f r = v.testBit r) :
    decide (∀ r < n, f r = u.testBit r) = decide (u = v) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  refine ⟨fun h => BitString.lowBits_injective_of_lt hu hv ?_, fun e r hr => e ▸ hf r hr⟩
  simp only [BitString.lowBits, List.map_inj_left, List.mem_range]
  exact fun r hr => (h r hr).symm.trans (hf r hr)

private theorem getD_rwCompactGateRow_op {n : ℕ} (g : Op × List ℕ) {k : ℕ} (hk : k < 3) :
    (rwCompactGateRow n g).getD k false = g.1.bits.getD k false := by
  unfold rwCompactGateRow
  rw [List.append_assoc, List.getD_append _ _ _ _ (by simp [hk])]

private theorem getD_rwCompactGateRow_arg0 {n : ℕ} (g : Op × List ℕ) {r : ℕ} (hr : r < n) :
    (rwCompactGateRow n g).getD (3 + r) false = (g.2.getD 0 0).testBit r := by
  unfold rwCompactGateRow
  have hsub : 3 + r - 3 = r := by omega
  have hlen : r < (BitString.lowBits n (g.2.getD 0 0)).length :=
    (BitString.length_lowBits n _).symm ▸ hr
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp), Op.length_bits, hsub,
    List.getD_append _ _ _ _ hlen, List.getD_eq_getElem _ _ hlen]
  simp only [BitString.lowBits, List.getElem_map, List.getElem_range]

private theorem getD_rwCompactGateRow_arg1 {n : ℕ} (g : Op × List ℕ) {r : ℕ} (hr : r < n) :
    (rwCompactGateRow n g).getD (3 + n + r) false = (g.2.getD 1 0).testBit r := by
  unfold rwCompactGateRow
  have hlen3n : (g.1.bits ++ BitString.lowBits n (g.2.getD 0 0)).length = 3 + n := by
    rw [List.length_append, Op.length_bits, BitString.length_lowBits]
  have hge : (g.1.bits ++ BitString.lowBits n (g.2.getD 0 0)).length ≤ 3 + n + r := by
    rw [hlen3n]
    omega
  have hsub : 3 + n + r - (3 + n) = r := by omega
  have hlen : r < (BitString.lowBits n (g.2.getD 1 0)).length :=
    (BitString.length_lowBits n _).symm ▸ hr
  rw [List.getD_append_right _ _ _ _ hge, hlen3n, hsub, List.getD_eq_getElem _ _ hlen]
  simp only [BitString.lowBits, List.getElem_map, List.getElem_range]

private def rwCompactInput (n : ℕ) (D : Circuit signature n 1) : List Bool :=
  let N := 2 ^ (n - 1)
  let s := rwGateBudget n N
  BitString.lowBits n (D.outputs 0).toNat ++
    D.code.1.flatMap (rwCompactGateRow n) ++
    List.replicate ((s - D.size) * (3 + 2 * n)) false ++
    List.replicate (N - (n + s * (3 + 2 * n))) false

private theorem length_flatMap_rwCompactGateRow {n : ℕ} (D : Circuit signature n 1) :
    (D.code.1.flatMap (rwCompactGateRow n)).length = D.size * (3 + 2 * n) := by
  rw [List.length_flatMap, List.map_congr_left fun g _ => length_rwCompactGateRow n g,
    List.map_const', Circuit.length_code_fst D, List.sum_replicate, smul_eq_mul]

private theorem length_rwCompactInput {n : ℕ} (hn : 6 ≤ n) (D : Circuit signature n 1)
    (hD : D.size ≤ rwGateBudget n (2 ^ (n - 1))) :
    (rwCompactInput n D).length = 2 ^ (n - 1) := by
  have hbud := rwCompactBudgetLe hn
  unfold rwCompactInput
  simp only [List.length_append, BitString.length_lowBits, length_flatMap_rwCompactGateRow,
    List.length_replicate]
  have hsum : D.size * (3 + 2 * n) + (rwGateBudget n (2 ^ (n - 1)) - D.size) * (3 + 2 * n) =
      rwGateBudget n (2 ^ (n - 1)) * (3 + 2 * n) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hD]
  omega

private theorem getD_rwCompactInput_output {n : ℕ} (D : Circuit signature n 1) {r : ℕ}
    (hr : r < n) :
    (rwCompactInput n D).getD r false = (D.outputs 0).toNat.testBit r := by
  unfold rwCompactInput
  simp only [List.append_assoc]
  have hlen : r < (BitString.lowBits n (D.outputs 0).toNat).length :=
    (BitString.length_lowBits n _).symm ▸ hr
  rw [List.getD_append _ _ _ _ hlen, List.getD_eq_getElem _ _ hlen]
  simp [BitString.lowBits]

private theorem getD_rwCompactInput_gateRow {n : ℕ} (D : Circuit signature n 1) {t k : ℕ}
    (ht : t < D.size) (hk : k < 3 + 2 * n) :
    (rwCompactInput n D).getD (n + t * (3 + 2 * n) + k) false =
      (rwCompactGateRow n (D.code.1[t]'(Circuit.length_code_fst D ▸ ht))).getD k false := by
  have htk : t * (3 + 2 * n) + k < (D.code.1.flatMap (rwCompactGateRow n)).length := by
    rw [length_flatMap_rwCompactGateRow]
    have hmul := Nat.mul_le_mul_right (3 + 2 * n) ht
    rw [Nat.add_one_mul] at hmul
    omega
  have hge : (BitString.lowBits n (D.outputs 0).toNat).length ≤ n + t * (3 + 2 * n) + k := by
    rw [BitString.length_lowBits]
    omega
  have hsub : n + t * (3 + 2 * n) + k - (BitString.lowBits n (D.outputs 0).toNat).length =
      t * (3 + 2 * n) + k := by
    rw [BitString.length_lowBits]
    omega
  unfold rwCompactInput
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ hge, hsub,
    List.getD_append _ _ _ _ htk, List.getD_eq_getElem?_getD,
    List.getElem?_flatMap_mul_add D.code.1 (rwCompactGateRow n) (3 + 2 * n)
      (fun g _ => length_rwCompactGateRow n g) (Circuit.length_code_fst D ▸ ht) hk,
    ← List.getD_eq_getElem?_getD]

private theorem rwNumWires_lt_two_pow {n : ℕ} (hn : 6 ≤ n) :
    rwNumWires n (2 ^ (n - 1)) < 2 ^ n := by
  set N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := two_mul_two_pow_sub_one (by omega)
  have hbud : n + rwGateBudget n N * (3 + 2 * n) ≤ N := rwCompactBudgetLe hn
  have hs_le : rwGateBudget n N ≤ N := by
    have hmul := Nat.mul_le_mul_left (rwGateBudget n N) (by omega : 1 ≤ 3 + 2 * n)
    omega
  have hlt_pow : ∀ m, 5 ≤ m → m + 1 < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm5 : 5 ≤ m
      · have hih := ih hm5
        rw [pow_succ]
        omega
      · have hm4 : m = 4 := by omega
        subst hm4
        decide
  have hn_lt : n < N := by
    have h := hlt_pow (n - 1) (by omega)
    dsimp only [N]
    omega
  unfold rwNumWires
  omega

/-- Single-gate simulation soundness: if all earlier wires `u < n + t` of `rwGenCode` match the
trace of `D` on input `idx`, then the simulated wire `n + t` agrees as well. -/
private theorem eval_rwValWire_gate {n : ℕ} (hn : 6 ≤ n) (D : Circuit signature n 1)
    (hD : D.size ≤ rwGateBudget n (2 ^ (n - 1))) {idx t : ℕ}
    (hidx : idx < 2 * 2 ^ (n - 1)) (ht_lt : t < D.size)
    (hprev : ∀ u < n + t,
      (evalCode interpretation false (rwCompactInput n D) (rwGenCode n (2 ^ (n - 1))).1).getD
        (rwValWire n (2 ^ (n - 1)) idx u) false =
        (evalCode interpretation false (BitString.lowBits n idx) D.code.1).getD u false) :
    (evalCode interpretation false (rwCompactInput n D) (rwGenCode n (2 ^ (n - 1))).1).getD
      (rwValWire n (2 ^ (n - 1)) idx (n + t)) false =
      (evalCode interpretation false (BitString.lowBits n idx) D.code.1).getD (n + t) false := by
  set N := 2 ^ (n - 1)
  set s := rwGateBudget n N
  set W := rwNumWires n N
  set xList := rwCompactInput n D
  have hx_len : xList.length = N := length_rwCompactInput hn D hD
  set trace := evalCode interpretation false xList (rwGenCode n N).1
  have hcode := isCodeFrom_rwGenCode_xList hn hx_len
  have hW_lt : W < 2 ^ n := rwNumWires_lt_two_pow hn
  have ht_s : t < s := ht_lt.trans_le hD
  set xIdx := BitString.lowBits n idx
  have hxIdx_len : xIdx.length = n := BitString.length_lowBits n idx
  set dTrace := evalCode interpretation false xIdx D.code.1
  have hD_code : Program.IsCodeFrom signature n 0 D.code.1 :=
    (Circuit.isSome_ofCode_iff.mp (by rw [Circuit.ofCode_code]; rfl)).1
  set g := D.code.1[t]'(Circuit.length_code_fst D ▸ ht_lt)
  have hga := (hD_code.getElem t (Circuit.length_code_fst D ▸ ht_lt)).1
  have hgw := (hD_code.getElem t (Circuit.length_code_fst D ▸ ht_lt)).2
  have harg_lt (pos : ℕ) : g.2.getD pos 0 < n + t := by
    by_cases hpos : pos < g.2.length
    · rw [List.getD_eq_getElem _ _ hpos]
      exact hgw _ (List.getElem_mem hpos)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hpos)]
      omega
  have harg_2n (pos : ℕ) : g.2.getD pos 0 < 2 ^ n := by
    have hnt : n + t < W := by
      dsimp only [W, rwNumWires, s] at ht_s ⊢
      omega
    exact (harg_lt pos).trans (hnt.trans hW_lt)
  set st := rwIdxStart n N idx + n + t * rwGateBlockLen n N
  have hN_le_st : N ≤ st := by
    dsimp only [st, rwIdxStart, rwEvalBase, rwEqBase]
    omega
  -- Equality decoders for the two argument pointer slots.
  have heq_slot (slot argPos : ℕ) (hslot : slot < rwNumEqSlots n N)
      (hbits : ∀ r < n, xList.getD (rwSlotBitBase n slot + r) false =
        (g.2.getD argPos 0).testBit r) :
      ∀ u' < W, trace.getD (rwEqWire n N slot u') false = decide (u' = g.2.getD argPos 0) :=
    fun u' hu' => by
      rw [eval_rwEqWire hn hx_len hslot hu']
      exact decide_forall_testBit_eq (hu'.trans hW_lt) (harg_2n argPos) hbits
  have heqA := heq_slot (1 + 2 * t) 0
    (by
      unfold rwNumEqSlots
      dsimp only [s] at ht_s
      omega)
    fun r hr => by
      rw [rwSlotBitBase_left]
      have hadd : n + t * (3 + 2 * n) + 3 + r = n + t * (3 + 2 * n) + (3 + r) := by omega
      rw [hadd, getD_rwCompactInput_gateRow D ht_lt (by omega), getD_rwCompactGateRow_arg0 _ hr]
  have heqB := heq_slot (2 + 2 * t) 1
    (by
      unfold rwNumEqSlots
      dsimp only [s] at ht_s
      omega)
    fun r hr => by
      rw [rwSlotBitBase_right]
      have hadd : n + t * (3 + 2 * n) + 3 + n + r =
          n + t * (3 + 2 * n) + (3 + n + r) := by omega
      rw [hadd, getD_rwCompactInput_gateRow D ht_lt (by omega), getD_rwCompactGateRow_arg1 _ hr]
  -- Both selectors recover the recursively simulated argument values.
  have hlim_le : n + t ≤ W := by
    dsimp only [W, rwNumWires, s] at ht_s ⊢
    omega
  have hvalA : trace.getD (st + 2 * W - 1) false = dTrace.getD (g.2.getD 0 0) false := by
    have hsA := eval_rwSelectGates hn hx_len (idx := idx) (slot := 1 + 2 * t)
      (limit := n + t) (start := st) (uT := g.2.getD 0 0) hlim_le hN_le_st
      (fun off hoff => by
        have hoff_gb : off < rwGateBlockLen n N := by
          unfold rwGateBlockLen
          dsimp only [N]
          omega
        rw [rwGenCode_getElem?_simGate n N idx t off hidx ht_s hoff_gb,
          rwSimGateGates_getElem?_selA n N idx t off hoff])
      (harg_lt 0) heqA
    rw [hsA, hprev (g.2.getD 0 0) (harg_lt 0)]
  have hvalB : trace.getD (st + 4 * W - 1) false = dTrace.getD (g.2.getD 1 0) false := by
    have hsB := eval_rwSelectGates hn hx_len (idx := idx) (slot := 2 + 2 * t)
      (limit := n + t) (start := st + 2 * W) (uT := g.2.getD 1 0) hlim_le (by omega)
      (fun off hoff => by
        have hidx' : st + 2 * W - N + off = st - N + (2 * W + off) := by omega
        have hoff_gb : 2 * W + off < rwGateBlockLen n N := by
          unfold rwGateBlockLen
          dsimp only [W, N]
          omega
        rw [hidx', rwGenCode_getElem?_simGate n N idx t (2 * W + off) hidx ht_s hoff_gb,
          rwSimGateGates_getElem?_selB n N idx t off hoff])
      (harg_lt 1) heqB
    have h4W : st + 2 * W + 2 * W - 1 = st + 4 * W - 1 := by omega
    rw [h4W] at hsB
    rw [hsB, hprev (g.2.getD 1 0) (harg_lt 1)]
  -- Evaluate the 15-gate universal De Morgan opcode block.
  set opS := st + 4 * W
  set baseOp := n + t * (3 + 2 * n)
  have hbud : n + rwGateBudget n N * (3 + 2 * n) ≤ N := rwCompactBudgetLe hn
  have hbaseOp_lt : baseOp + 2 < N := by
    have hmul := Nat.mul_le_mul_right (3 + 2 * n) (Nat.succ_le_of_lt ht_s)
    rw [Nat.add_one_mul] at hmul
    dsimp only [baseOp, s] at hmul ⊢
    omega
  have hop_bit (k : ℕ) (hk : k < 3) :
      trace.getD (baseOp + k) false = g.1.bits.getD k false := by
    rw [getD_evalCode_of_lt interpretation false xList _ (by omega),
      getD_rwCompactInput_gateRow D ht_lt (by omega), getD_rwCompactGateRow_op _ hk]
  have hop_match : ∀ k < 15, (rwGenCode n N).1[opS - xList.length + k]? =
      (rwOpGates opS baseOp (baseOp + 1) (baseOp + 2)
        (st + 2 * W - 1) (st + 4 * W - 1))[k]? := by
    intro k hk
    have hidx' : opS - xList.length + k = st - N + (4 * W + k) := by
      dsimp only [opS]
      omega
    have hoff_gb : 4 * W + k < rwGateBlockLen n N := by
      unfold rwGateBlockLen
      dsimp only [W]
      omega
    rw [hidx', rwGenCode_getElem?_simGate n N idx t (4 * W + k) hidx ht_s hoff_gb,
      rwSimGateGates_getElem?_op n N idx t k]
  have hle_opS : xList.length ≤ opS := by
    dsimp only [opS]
    omega
  have hop_res := eval_rwOpGates hcode hle_opS hop_match g.1
    (by simpa only [add_zero] using hop_bit 0 (by omega))
    (hop_bit 1 (by omega)) (hop_bit 2 (by omega))
  have hval_addr : rwValWire n N idx (n + t) = opS + 14 := by
    unfold rwValWire
    have hnot : ¬ n + t < n := by omega
    rw [ite_eq_right hnot, Nat.add_sub_cancel_left]
    dsimp only [opS, st, W]
    unfold rwGateBlockLen
    omega
  have hd_step := getD_evalCode interpretation false xIdx (hxIdx_len.symm ▸ hD_code)
    (List.getElem?_eq_getElem (Circuit.length_code_fst D ▸ ht_lt))
  rw [hxIdx_len] at hd_step
  rw [hval_addr, hop_res, hd_step]
  change _ = interpretation g.1 fun a => g.2[a.val]?.elim false (dTrace.getD · false)
  rw [hvalA, hvalB]
  cases hgop : g.1 with
  | const b => rfl
  | not =>
    have h0 : 0 < g.2.length := by
      rw [hga, hgop]
      decide
    rw [List.getD_eq_getElem _ _ h0]
    simp [rwEvalOp, interpretation, List.getElem?_eq_getElem h0]
  | and | or =>
    have h0 : 0 < g.2.length := by
      rw [hga, hgop]
      decide
    have h1' : 1 < g.2.length := by
      rw [hga, hgop]
      decide
    rw [List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ h1']
    simp [rwEvalOp, interpretation, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1']

/-- **Completeness of `rwGenCircuit`**: every `n`-input De Morgan circuit (`n ≥ 6`) of size at most
`2 ^ n / (5 * (n + 1))` has its `2 ^ n`-bit truth table in the range of `rwGenCircuit n hn`. -/
theorem rwGenCircuit_hits_of_size_le {n : ℕ} (hn : 6 ≤ n)
    (D : Circuit signature n 1) (hD : D.size ≤ 2 ^ n / (5 * (n + 1))) :
    ∃ w : BitString (2 ^ (n - 1)),
      List.ofFn ((rwGenCircuit n hn).eval interpretation w) =
        List.ofFn (MCSP.truthTable n (fun x => D.eval interpretation x 0)) := by
  set N := 2 ^ (n - 1)
  have h2N : 2 * N = 2 ^ n := two_mul_two_pow_sub_one (by omega)
  set s := rwGateBudget n N
  have hs_eq : s = 2 ^ n / (5 * (n + 1)) := by
    dsimp only [s, rwGateBudget]
    rw [h2N]
  have hD' : D.size ≤ s := hs_eq ▸ hD
  set W := rwNumWires n N
  have hW_lt : W < 2 ^ n := rwNumWires_lt_two_pow hn
  have hout_lt : (D.outputs 0).toNat < n + D.size := (D.outputs 0).toNat_lt
  have hout_W : (D.outputs 0).toNat < W := by
    dsimp only [W, rwNumWires]
    omega
  have hout_2n : (D.outputs 0).toNat < 2 ^ n := hout_W.trans hW_lt
  -- Package the compact description `rwCompactInput n D` as the generator input word `w`.
  set xList := rwCompactInput n D
  have hx_len : xList.length = N := length_rwCompactInput hn D hD'
  let w : BitString N := BitString.ofList N xList
  have hw_ofFn : List.ofFn w = xList := BitString.ofFn_ofList hx_len
  refine ⟨w, ?_⟩
  set trace := evalCode interpretation false xList (rwGenCode n N).1
  have hcode := isCodeFrom_rwGenCode_xList hn hx_len
  -- Output-pointer equality decoder matches `(D.outputs 0).toNat`.
  have heq_out : ∀ u < W,
      trace.getD (rwEqWire n N 0 u) false = decide (u = (D.outputs 0).toNat) := by
    intro u hu
    have hslot0 : 0 < rwNumEqSlots n N := by
      unfold rwNumEqSlots
      omega
    rw [eval_rwEqWire hn hx_len hslot0 hu, rwSlotBitBase_zero]
    exact decide_forall_testBit_eq (hu.trans hW_lt) hout_2n fun r hr => by
      simpa only [zero_add] using getD_rwCompactInput_output D hr
  -- Verify output equality at every truth-table index `idx < 2 ^ n`.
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
    have hlen_snd : idx < (rwGenCode n N).2.length := (length_rwGenCode_snd n N).symm ▸ hidx_2N
    rw [← hco, code_rwGenCircuit, List.getD_eq_getElem _ _ hlen_snd]
    simp only [rwGenCode, List.getElem_map, List.getElem_range]
  rw [hcode_out]
  let xIdx := BitString.lowBits n idx
  have hxIdx_len : xIdx.length = n := BitString.length_lowBits n idx
  let dTrace := evalCode interpretation false xIdx D.code.1
  -- Strong induction: every simulated wire `u < n + D.size` matches `dTrace.getD u false`.
  have hval_agree : ∀ u < n + D.size,
      trace.getD (rwValWire n N idx u) false = dTrace.getD u false := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      by_cases hun : u < n
      · -- Input wire `u < n`: read the constant gate encoding `idx.testBit u`.
        have hev := getD_evalCode_const hcode (rwGenCode_getElem?_idxInput n N idx u hidx_2N hun)
        have haddr : xList.length + (rwIdxStart n N idx - N + u) = rwValWire n N idx u := by
          unfold rwValWire rwIdxStart rwEvalBase rwEqBase
          rw [ite_eq_left hun]
          omega
        rw [haddr] at hev
        rw [hev, getD_evalCode_of_lt interpretation false xIdx _ (by omega)]
        simp [xIdx, BitString.lowBits, hun]
      · -- Simulated gate `t = u - n`: delegate to single-gate simulation soundness.
        have hu_eq : u = n + (u - n) := by omega
        rw [hu_eq]
        exact eval_rwValWire_gate hn D hD' hidx_2N (by omega) fun m hm => ih m (by omega) (by omega)
  -- Final output selector picks `(D.outputs 0).toNat` from the simulated trace.
  set stO := rwIdxStart n N idx + n + s * rwGateBlockLen n N
  have hstO_out : stO + 2 * W - 1 = rwOutWire n N idx := by
    unfold rwOutWire rwIdxBlockLen
    dsimp only [stO, s, W]
    omega
  have hN_le_stO : N ≤ stO := by
    dsimp only [stO, rwIdxStart, rwEvalBase, rwEqBase]
    omega
  rw [← hstO_out, eval_rwSelectGates hn hx_len (idx := idx) (slot := 0) (limit := W)
    (start := stO) (uT := (D.outputs 0).toNat) le_rfl hN_le_stO
    (fun off hoff => rwGenCode_getElem?_outSelect n N idx off hidx_2N hoff) hout_W heq_out,
    hval_agree (D.outputs 0).toNat hout_lt, Circuit.eval_eq_evalOutput]
  unfold evalOutput
  dsimp only [dTrace, xIdx]
  rw [BitString.lowBits_eq_ofFn_equivFin_symm n ⟨idx, h1⟩]

end Cslib.Complexity.RenWilliams
