/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Resources
import CslibFrontier.Computability.Circuit.Quantum.WidthCompaction
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Complexity.Classes.BQP.Time
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Non-uniform bounded-error quantum circuits (`BQPSIZE` and `BQP/poly`)

This module defines non-uniform bounded-error quantum circuit classes over the library's native
finite Hadamard–Toffoli gate set `Cslib.Quantum.GateCode` (`{H, NOT, CNOT, Toffoli}`) with
**unconstrained ancilla width** (`max n 1 ≤ w`):

* `Cslib.Complexity.BQPSIZE s`: bitstring languages `L` such that at each length `n`, some
  well-formed `GateCode` circuit of length `≤ s n` on arbitrary width `w ≥ max n 1` decides `L`
  with acceptance probability `≥ 2 / 3` on members and `≤ 1 / 3` on non-members.
* `Cslib.Complexity.BQPPoly`: polynomial-size non-uniform quantum circuits (`∃ s` polynomially
  bounded with `L ∈ BQPSIZE s`, equivalently `⋃ c, BQPSIZE (fun n => c * (n + 1) ^ c)`).
* `Cslib.Complexity.BQPPolyOn enc`: decision problems on an arbitrary encoded type agreeing with a
  language in `BQPPoly` along `enc`.

## Main results

* `Cslib.Complexity.SIZE_subset_BQPSIZE`: `SIZE s ⊆ BQPSIZE (fun n => 3 * s n + 3)` via exact
  reversible compilation (`Cslib.Quantum.Reversible.circuitCodes`).
* `Cslib.Complexity.PPoly_subset_BQPPoly`, `Cslib.Complexity.PPolyOn_subset_BQPPolyOn`,
  `Cslib.Complexity.BQP_subset_BQPPoly`: classical and uniform quantum inclusions.
* `Cslib.Complexity.BQPSIZE_compl`, `Cslib.Complexity.BQPPoly.compl`,
  `Cslib.Complexity.BQPPolyOn.compl`: complement closure.
* `Cslib.Complexity.exists_compact_gateCodes_of_mem_BQPSIZE`: width compaction to
  `w ≤ max n 1 + 3 * s n` via `Cslib.Quantum.compactGateCodes_exists`.
* `Cslib.Complexity.PWithOracle_subset_BQPPoly`,
  `Cslib.Complexity.PWithOracle_subset_BQPPolyOn_of_mem_BQPPolyOn`: **Turing closure of
  `BQP/poly`**: if `A ∈ BQP/poly`, then `P^A ⊆ BQP/poly`.

## References

* [S. Aaronson, *Oracles Are Subtle But Not Malicious*][Aaronson2006Oracles]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 10][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Finset Quantum Quantum.GateCode Turing.MultiTapeTM

/-! ### 1. `BQPSIZE`, `BQPPoly`, and `BQPPolyOn` -/

/-- **Non-uniform bounded-error quantum circuit size `BQPSIZE(s)`** over native `GateCode`
(`{H, NOT, CNOT, Toffoli}`) with unconstrained ancilla width `w ≥ max n 1`: at each input length
`n`, some well-formed circuit of at most `s n` gates accepts every `n`-bit member of `L` with
probability at least `2 / 3` and every `n`-bit non-member with probability at most `1 / 3`
[Aaronson2006Oracles]. -/
@[expose] def BQPSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ n, ∃ (w : ℕ) (gs : List GateCode),
    max n 1 ≤ w ∧ gs.length ≤ s n ∧ (∀ g ∈ gs, g.WellFormed w) ∧
    ∀ x : List Bool, x.length = n →
      (x ∈ L → 2 / 3 ≤ Quantum.acceptProb w gs x) ∧
      (x ∉ L → Quantum.acceptProb w gs x ≤ 1 / 3)}

/-- `BQPSIZE` is monotone in the gate-count bound. -/
theorem BQPSIZE_mono : Monotone BQPSIZE := fun _ _ h _ hL n =>
  let ⟨w, gs, hw, hlen, hwf, hdec⟩ := hL n
  ⟨w, gs, hw, hlen.trans (h n), hwf, hdec⟩

/-- **Non-uniform polynomial-size quantum circuits (`BQP/poly`)**: bitstring languages belonging to
`BQPSIZE s` for some polynomially bounded function `s`. -/
@[expose] def BQPPoly : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ L ∈ BQPSIZE s}

/-- `BQP/poly` is the union of `BQPSIZE (fun n => c * (n + 1) ^ c)`. -/
theorem mem_BQPPoly_iff_exists_mem_BQPSIZE {L : Language Bool} :
    L ∈ BQPPoly ↔ ∃ c, L ∈ BQPSIZE fun n => c * (n + 1) ^ c := by
  constructor
  · rintro ⟨s, hs, hL⟩
    obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hs
    refine ⟨max c d, BQPSIZE_mono (fun n => (hcd n).trans ?_) hL⟩
    exact Nat.mul_le_mul (le_max_left c d)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right c d))
  · rintro ⟨c, hL⟩
    exact ⟨fun n => c * (n + 1) ^ c, by fun_prop, hL⟩

/-- **Encoded problems with polynomial-size quantum circuits**: `A ∈ BQPPolyOn enc` when some
language `L ∈ BQPPoly` agrees with `A` along `enc`. -/
@[expose] def BQPPolyOn {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ L ∈ BQPPoly, ∀ a, a ∈ A ↔ enc a ∈ L}

/-- Over bitstrings (`encBits`), membership in `BQPPolyOn encBits` is membership in `BQPPoly`. -/
@[simp] theorem mem_BQPPolyOn_encBits_iff {A : Language Bool} :
    (A : Set (List Bool)) ∈ BQPPolyOn encBits ↔ A ∈ BQPPoly :=
  ⟨fun ⟨L, hL, h⟩ => (Language.ext fun w => h w : A = L) ▸ hL,
    fun hA => ⟨A, hA, fun _ => Iff.rfl⟩⟩

/-- Complementing a `BQPSIZE s` circuit costs one NOT gate on qubit `0`. -/
theorem BQPSIZE_compl {s : ℕ → ℕ} {L : Language Bool} (hL : L ∈ BQPSIZE s) :
    Lᶜ ∈ BQPSIZE fun n => s n + 1 := by
  intro n
  obtain ⟨w, gs, hw, hlen, hwf, hdec⟩ := hL n
  have hw0 : 0 < w := lt_of_lt_of_le (by omega) hw
  refine ⟨w, gs ++ [(false, 0, [])], hw, by simp; omega, fun g hg => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact hwf g hg
    · rw [List.mem_singleton.mp hg]
      simp [WellFormed, hw0]
  · rw [acceptProb_append_not hw0 gs x]
    constructor
    · intro hxc
      linarith [(hdec x hx).2 hxc]
    · intro hxnc
      linarith [(hdec x hx).1 (Set.notMem_compl_iff.mp hxnc)]

/-- `BQPPoly` is closed under complement. -/
theorem BQPPoly.compl {L : Language Bool} (hL : L ∈ BQPPoly) : Lᶜ ∈ BQPPoly := by
  obtain ⟨s, hs, hLs⟩ := hL
  exact ⟨fun n => s n + 1, hs.add (.const 1), BQPSIZE_compl hLs⟩

/-- `BQPPolyOn` is closed under complement. -/
theorem BQPPolyOn.compl {α : Type*} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ BQPPolyOn enc) : Aᶜ ∈ BQPPolyOn enc := by
  obtain ⟨L, hL, h⟩ := hA
  exact ⟨Lᶜ, BQPPoly.compl hL, fun a => not_congr (h a)⟩

@[simp] theorem compl_mem_BQPPolyOn_iff {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    Aᶜ ∈ BQPPolyOn enc ↔ A ∈ BQPPolyOn enc :=
  ⟨fun h => by simpa using BQPPolyOn.compl h, BQPPolyOn.compl⟩

/-- **Classical circuits embed into quantum circuits**: `SIZE s ⊆ BQPSIZE (fun n => 3 * s n + 3)`
via exact reversible compilation (`Cslib.Quantum.Reversible.circuitCodes`). -/
theorem SIZE_subset_BQPSIZE (s : ℕ → ℕ) : SIZE s ⊆ BQPSIZE fun n => 3 * s n + 3 := by
  intro L hL n
  obtain ⟨C, hCcomp, hCsize⟩ := exists_computes_size_eq_complexity
    (I := Boolean.interpretation) (f := single (L.slice n))
  have hsz_le : C.code.1.length ≤ s n := by
    rw [Circuits.Circuit.length_code_fst, hCsize]
    exact hL n
  refine ⟨n + C.code.1.length + 1, Reversible.circuitCodes n C.code, by omega,
    (Reversible.length_circuitCodes_le n C.code).trans (by dsimp only; omega),
    fun g hg => (Reversible.isClassical_circuitCodes n C.code g hg).2, fun x hx => ?_⟩
  rw [Reversible.acceptProb_circuitCodes C.code hx]
  have heval : evalOutput x C.code.1 (C.code.2.getD 0 0) =
      C.eval Boolean.interpretation (fun i : Fin n => x[i.val]'(hx.symm ▸ i.isLt)) 0 := by
    rw [Circuits.Circuit.eval_eq_evalOutput]
    congr 1
    exact List.ext_getElem (by simp [hx]) fun _ _ _ => by simp
  rw [heval, hCcomp]
  have hmem :
      single (L.slice n) (fun i : Fin n => x[i.val]'(hx.symm ▸ i.isLt)) 0 = true ↔ x ∈ L := by
    simp only [single, Language.slice_eq_true_iff]
    have hof : (List.ofFn fun i : Fin n => x[i.val]'(hx.symm ▸ i.isLt)) = x :=
      List.ext_getElem (by simp [hx]) fun _ _ _ => by simp
    rw [hof]
  constructor
  · intro hxL
    rw [hmem.2 hxL]
    norm_num
  · intro hxL
    rw [Bool.eq_false_iff.mpr (mt hmem.1 hxL)]
    norm_num

/-- **`P/poly ⊆ BQP/poly`**. -/
theorem PPoly_subset_BQPPoly : PPoly ⊆ BQPPoly := by
  intro L hL
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hL
  exact ⟨fun n => 3 * (c * (n + 1) ^ c) + 3, by fun_prop, SIZE_subset_BQPSIZE _ hc⟩

/-- **`PPolyOn enc ⊆ BQPPolyOn enc`** for every encoding `enc`. -/
theorem PPolyOn_subset_BQPPolyOn {α : Type*} (enc : α ↪ List Bool) :
    PPolyOn enc ⊆ BQPPolyOn enc := fun _ ⟨L, hL, h⟩ => ⟨L, PPoly_subset_BQPPoly hL, h⟩

/-- **`BQP encBits ⊆ BQPPoly`**: uniform polynomial-time quantum circuits are non-uniform. -/
theorem BQP_subset_BQPPoly : BQP encBits ⊆ BQPPoly := by
  rintro L ⟨F, hF⟩
  obtain ⟨d, c₁, c₂, hbound⟩ := F.exists_polynomial_gate_bound
  refine ⟨fun n => c₁ * n ^ d + c₂, by fun_prop, fun n =>
    ⟨F.width n, F.gates n, max_le (F.le_width n) (F.width_pos n), hbound n, F.wellFormed n,
      fun x hx => ?_⟩⟩
  have h := hF x
  simp only [UniformCircuitFamily.acceptProb, encBits_apply, hx] at h
  exact h

/-! ### 2. Width compaction -/

/-- **Active-qubit width compaction for `BQPSIZE`**: every circuit of size `≤ s n` on unconstrained
width compresses to width `w ≤ max n 1 + 3 * s n` with the same gate count and acceptance
probabilities. -/
theorem exists_compact_gateCodes_of_mem_BQPSIZE {s : ℕ → ℕ} {L : Language Bool}
    (hL : L ∈ BQPSIZE s) (n : ℕ) :
    ∃ (w : ℕ) (gs : List GateCode),
      max n 1 ≤ w ∧ w ≤ max n 1 + 3 * s n ∧ gs.length ≤ s n ∧
      (∀ g ∈ gs, g.WellFormed w) ∧
      ∀ x : List Bool, x.length = n →
        (x ∈ L → 2 / 3 ≤ Quantum.acceptProb w gs x) ∧
        (x ∉ L → Quantum.acceptProb w gs x ≤ 1 / 3) := by
  obtain ⟨w, gs, hw, hlen, hwf, hdec⟩ := hL n
  obtain ⟨w', gs', hw'1, hw'2, hglen, hwf', hprob⟩ :=
    Quantum.compactGateCodes_exists (le_trans (le_max_right n 1) hw) hwf
  refine ⟨w', gs', hw'1, hw'2.trans (by omega), hglen.symm ▸ hlen, hwf', fun x hx => ?_⟩
  have heq : Quantum.acceptProb w' gs' x = Quantum.acceptProb w gs x := hprob x hx
  rw [heq]
  exact hdec x hx

/-! ### 3. Turing closure `P^{BQP/poly} ⊆ BQP/poly` -/

/-- Fixed-length `10*`-delimited padded language of `A`: bitstrings whose canonical query
decoding `Cslib.Quantum.decodeQueryWord` yields `some w` with `w ∈ A`. -/
private def paddedLang (A : Language Bool) : Language Bool :=
  {u | ∃ w ∈ A, decodeQueryWord u = some w}

private theorem encodeQueryWord_mem_paddedLang_iff {A : Language Bool} {a : ℕ} {w : List Bool}
    (hw : w.length < a) :
    encodeQueryWord a w ∈ paddedLang A ↔ w ∈ A := by
  change (∃ w' ∈ A, decodeQueryWord (encodeQueryWord a w) = some w') ↔ w ∈ A
  simp [decodeQueryWord_encodeQueryWord hw]

private theorem decodeQueryWord_eq_iff_pad (u : List Bool) :
    match decodeQueryWord u with
    | none => u = List.replicate u.length false
    | some w => ∃ k, u = w ++ true :: List.replicate k false := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    cases h : decodeQueryWord bs with
    | none =>
      rw [h] at ih
      cases b
      · simp only [decodeQueryWord_cons, decodeQueryStep, h, Option.elim_none,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ]
        exact congrArg (false :: ·) ih
      · simp only [decodeQueryWord_cons, decodeQueryStep, h, Option.elim_none, ↓reduceIte]
        exact ⟨bs.length, by simpa using congrArg (true :: ·) ih⟩
    | some w =>
      rw [h] at ih
      simp only [decodeQueryWord_cons, decodeQueryStep, h, Option.elim_some]
      obtain ⟨k, hk⟩ := ih
      exact ⟨k, by rw [hk]; rfl⟩

private theorem decodeQueryWord_some_spec {u w : List Bool} (h : decodeQueryWord u = some w) :
    w.length < u.length ∧ u.take w.length = w ∧ u.getD w.length false = true ∧
    ∀ r, w.length < r → r < u.length → u.getD r false = false := by
  have hpad := decodeQueryWord_eq_iff_pad u
  rw [h] at hpad
  obtain ⟨k, hu_eq⟩ := hpad
  have hlen : u.length = w.length + 1 + k := by
    rw [hu_eq]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  refine ⟨by omega, by rw [hu_eq, List.take_left], ?_, fun r hr1 hr2 => ?_⟩
  · rw [List.getD_eq_getElem _ _ (by omega)]
    simp [hu_eq]
  · rw [List.getD_eq_getElem _ _ hr2]
    simp only [hu_eq, List.getElem_append_right (by omega : w.length ≤ r), List.getElem_cons,
      show r - w.length ≠ 0 by omega, ↓reduceDIte, List.getElem_replicate]

private theorem toffoli_branch_step {N raw : ℕ} (dst ctrl : ℕ) (hdst : dst < N) (hctrl : ctrl < N)
    (hraw : raw < N) (h1 : dst ≠ ctrl) (h2 : dst ≠ raw) (h3 : ctrl ≠ raw)
    (rest : List GateCode) (X1 : Fin N → Bool) (hX1_raw : X1 ⟨raw, hraw⟩ = false) (b : Bool) :
    let Xb := if b then Function.update X1 ⟨raw, hraw⟩ true else X1
    let Yb := classicalRun [(false, dst, [ctrl, raw])] Xb
    Circuit.eval (Circuit.ofCodes N ((false, dst, [ctrl, raw]) :: rest)) (ket Xb) =
      Circuit.eval (Circuit.ofCodes N rest) (ket Yb) ∧
    readBit Yb dst = (readBit X1 dst ^^ (readBit X1 ctrl && b)) ∧
    (∀ p, p ≠ dst → p ≠ raw → readBit Yb p = readBit X1 p) := by
  dsimp only
  set Xb := if b then Function.update X1 ⟨raw, hraw⟩ true else X1
  have hcl : IsClassical N [(false, dst, [ctrl, raw])] := fun g hg => by
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, wellFormed_toffoli hdst hctrl hraw h1 h2 h3⟩
  have hXb (p : ℕ) : readBit Xb p = if p = raw then b else readBit X1 p := by
    cases b
    · change readBit X1 p = if p = raw then false else readBit X1 p
      split_ifs with hp
      · rw [hp, readBit_of_lt X1 hraw, hX1_raw]
      · rfl
    · change readBit (Function.update X1 ⟨raw, hraw⟩ true) p = _
      simp [readBit_update]
  refine ⟨?_, ?_, fun p hp1 hp2 => ?_⟩
  · rw [show (false, dst, [ctrl, raw]) :: rest = [(false, dst, [ctrl, raw])] ++ rest from rfl,
      Circuit.ofCodes_append, Quantum.Circuit.eval_append, Circuit.eval_ofCodes_ket hcl]
  · simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, hdst, and_true, decide_true, Bool.true_and, hXb,
      h2, h3, ↓reduceIte]
  · simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
      hp1, false_and, decide_false, Bool.false_and, Bool.xor_false, hXb, hp2, ↓reduceIte]

private theorem range_map_add_cons (m ℓ : ℕ) :
    (List.range (m + 1)).map (· + ℓ) = ℓ :: (List.range m).map (· + (ℓ + 1)) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    omega

private theorem length_flatMap_range_le {α : Type*} (k c : ℕ) (f : ℕ → List α)
    (hf : ∀ i < k, (f i).length ≤ c) :
    ((List.range k).flatMap f).length ≤ k * c := by
  rw [List.length_flatMap]
  calc ((List.range k).map fun i => (f i).length).sum
      ≤ ((List.range k).map fun _ => c).sum :=
        List.sum_le_sum fun i hi => hf i (List.mem_range.mp hi)
    _ = k * c := by simp [List.map_const', List.sum_replicate]

private theorem comp_blockEmb_eq_inputState {N o W : ℕ} (ho : o + W ≤ N)
    {X : Fin N → Bool} {w : List Bool} (hw : w.length ≤ W)
    (hblk : ∀ r < W, readBit X (o + r) = w.getD r false) :
    X ∘ blockEmb o ho = inputState W w := by
  refine funext_readBit fun r => ?_
  by_cases hr : r < W
  · rw [readBit_of_lt _ hr, Function.comp_apply,
      ← readBit_fin X (blockEmb o ho ⟨r, hr⟩), blockEmb_apply_val, Nat.add_comm,
      hblk r hr, readBit_inputState hw]
  · rw [readBit_of_le _ (not_lt.mp hr), readBit_of_le _ (not_lt.mp hr)]

private theorem qubits_disj_map_shift {gs : List GateCode} {o base W : ℕ} (h : base + W ≤ o) :
    ∀ g ∈ gs.map (shift o), ∀ q ∈ GateCode.qubits g, q < base ∨ base + W ≤ q := by
  intro g hg q hq
  obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
  rw [qubits_shift] at hq
  obtain ⟨q₀, _, rfl⟩ := List.mem_map.mp hq
  omega

private theorem qubits_disj_swapCodes {a base W : ℕ} (h0 : 0 < base)
    (ha : a < base ∨ base + W ≤ a) :
    ∀ g ∈ swapCodes a, ∀ q ∈ GateCode.qubits g, q < base ∨ base + W ≤ q := by
  intro g hg q hq
  simp only [swapCodes, swapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    (simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq; omega)

/-! #### Direct `4n`-gate backward last-`true` mask and `paddedLang_mem_BQPPoly` -/

/-- Four classical gates updating the backward last-`true` scan at position `ℓ < n`:
with `seen` at wire `2 * n` and `flag[ℓ]` at wire `n + ℓ`, sets `flag[ℓ] := u[ℓ] ∧ ¬seen`
and then `seen := seen ∨ u[ℓ]`. -/
private def padMaskStep (n ℓ : ℕ) : List GateCode :=
  [(false, 2 * n, []), (false, n + ℓ, [ℓ, 2 * n]), (false, 2 * n, []), (false, 2 * n, [n + ℓ])]

/-- `4 * n`-gate classical circuit computing the one-hot indicator `flag[ℓ]` (at wire `n + ℓ`) of
the last `true` bit in wires `0 .. n - 1`, using scratch wire `2 * n`. -/
private def padMaskCodes (n : ℕ) : List GateCode :=
  (List.range n).flatMap fun k => padMaskStep n (n - 1 - k)

private theorem isClassical_padMaskCodes {N n : ℕ} (hN : 2 * n < N) :
    IsClassical N (padMaskCodes n) := by
  refine IsClassical.flatMap fun k hk g hg => ?_
  have hℓ : n - 1 - k < n := by
    have := List.mem_range.mp hk
    omega
  simp only [padMaskStep, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨rfl, by simp [WellFormed, hN]⟩
  · exact ⟨rfl, wellFormed_toffoli (by omega) (by omega) hN (by omega) (by omega) (by omega)⟩
  · exact ⟨rfl, by simp [WellFormed, hN]⟩
  · exact ⟨rfl, wellFormed_cnot hN (by omega) (by omega)⟩

private theorem readBit_classicalRun_padMaskCodes {N n : ℕ} (hN : 2 * n < N) {u : List Bool}
    (hu : u.length = n) :
    let Y := classicalRun (padMaskCodes n) (inputState N u)
    (∀ i < n, readBit Y i = u.getD i false) ∧
    (∀ p, 2 * n < p → readBit Y p = false) ∧
    (∀ ℓ < n, readBit Y (n + ℓ) = decide ((decodeQueryWord u).map List.length = some ℓ)) := by
  have hstep_sem (ℓ : ℕ) (hℓ : ℓ < n) (X : Fin N → Bool) (hfl : readBit X (n + ℓ) = false)
      (p : ℕ) :
      readBit (classicalRun (padMaskStep n ℓ) X) p =
        if p = n + ℓ then readBit X ℓ && !readBit X (2 * n)
        else if p = 2 * n then readBit X (2 * n) || readBit X ℓ
        else readBit X p := by
    simp only [padMaskStep, classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
      controls_mk, List.all_nil, List.all_cons, Bool.and_true, hN, show n + ℓ < N by omega,
      and_true, show n + ℓ ≠ 2 * n by omega, show ℓ ≠ 2 * n by omega,
      decide_true, decide_false, Bool.true_and, Bool.xor_false, Bool.xor_true,
      hfl, Bool.false_xor]
    split_ifs with h1 h2
    · subst h1
      simp [show n + ℓ ≠ 2 * n by omega, hfl]
    · subst h2
      have hne : 2 * n ≠ n + ℓ := by omega
      cases readBit X (2 * n) <;> cases readBit X ℓ <;> simp [hne]
    · simp [h1, h2]
  have hpref (k : ℕ) (hk : k ≤ n) :
      let Y := classicalRun ((List.range k).flatMap fun r => padMaskStep n (n - 1 - r))
        (inputState N u)
      (∀ i < n, readBit Y i = u.getD i false) ∧
      (∀ p, 2 * n < p → readBit Y p = false) ∧
      (∀ ℓ < n - k, readBit Y (n + ℓ) = false) ∧
      readBit Y (2 * n) = decide (∃ r < n, n - k ≤ r ∧ u.getD r false = true) ∧
      (∀ ℓ, n - k ≤ ℓ → ℓ < n → readBit Y (n + ℓ) =
        decide (u.getD ℓ false = true ∧ ∀ r < n, ℓ < r → u.getD r false = false)) := by
    induction k with
    | zero =>
      refine ⟨fun i _ => readBit_inputState (by omega) i,
        fun p hp => readBit_inputState_of_le (by omega),
        fun ℓ _ => readBit_inputState_of_le (by omega), ?_, fun _ h1 h2 => by omega⟩
      rw [List.range_zero, List.flatMap_nil, classicalRun_nil,
        readBit_inputState_of_le (by omega : u.length ≤ 2 * n)]
      exact (decide_eq_false (by rintro ⟨r, hr1, hr2, _⟩; omega)).symm
    | succ k ih =>
      obtain ⟨hXu, hXhi, hXfl, hXseen, hXdone⟩ := ih (by omega)
      set ℓ := n - 1 - k
      have hℓn : ℓ < n := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      have hstep := hstep_sem ℓ hℓn _ (hXfl ℓ (by omega))
      refine ⟨fun i hi => by rw [hstep, ite_eq_right (by omega), ite_eq_right (by omega), hXu i hi],
        fun p hp => by rw [hstep, ite_eq_right (by omega), ite_eq_right (by omega), hXhi p hp],
        fun j hj => by
          rw [hstep, ite_eq_right (by omega), ite_eq_right (by omega), hXfl j (by omega)],
        ?_, fun j hj1 hj2 => ?_⟩
      · rw [hstep, ite_eq_right (by omega), ite_eq_left rfl, hXseen, hXu ℓ hℓn]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨fun h => h.elim (fun ⟨r, hr1, hr2, hr3⟩ => ⟨r, hr1, by omega, hr3⟩)
            (fun h => ⟨ℓ, hℓn, by omega, h⟩),
          fun ⟨r, hr1, hr2, hr3⟩ => if hEq : r = ℓ then Or.inr (hEq ▸ hr3)
            else Or.inl ⟨r, hr1, by omega, hr3⟩⟩
      · by_cases hEq : j = ℓ
        · subst hEq
          rw [hstep, ite_eq_left rfl, hXu ℓ hℓn, hXseen]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq, not_exists, not_and, Bool.not_eq_true]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun r hr1 hr2 => h2 r hr1 (by omega)⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun r hr1 hr2 => h2 r hr1 (by omega)⟩⟩
        · rw [hstep, ite_eq_right (by omega), ite_eq_right (by omega), hXdone j (by omega) hj2]
  obtain ⟨h1, h2, _, _, h5⟩ := hpref n le_rfl
  refine ⟨h1, h2, fun ℓ hℓ => ?_⟩
  dsimp only [padMaskCodes]
  rw [h5 ℓ (by omega) hℓ, decide_eq_decide]
  have hpad := decodeQueryWord_eq_iff_pad u
  cases hdec : decodeQueryWord u with
  | none =>
    rw [hdec] at hpad
    simp only [Option.map_none, reduceCtorEq, iff_false, not_and]
    intro ht
    rw [hpad, List.getD_eq_getElem _ _ (by simp [hu, hℓ]), List.getElem_replicate] at ht
    exact (Bool.false_ne_true ht).elim
  | some w =>
    obtain ⟨hw_lt, _, heq, hgt⟩ := decodeQueryWord_some_spec hdec
    simp only [Option.map_some, Option.some.injEq]
    refine ⟨fun ⟨ht, hall⟩ => ?_, fun h => h ▸ ⟨heq, fun _ hr2 hr1 => hgt _ hr1 (hu ▸ hr2)⟩⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · exact Bool.false_ne_true ((hgt _ hlt (hu ▸ hℓ)).symm.trans ht)
    · exact Bool.false_ne_true ((hall w.length (hu ▸ hw_lt) hgt').symm.trans heq)

/-- **Fixed-length prefix-padded closure of `BQP/poly`**: if `A ∈ BQP/poly`, then
`paddedLang A ∈ BQP/poly`. -/
private theorem paddedLang_mem_BQPPoly {A : Language Bool} (hA : A ∈ BQPPoly) :
    paddedLang A ∈ BQPPoly := by
  obtain ⟨c, hc⟩ := mem_BQPPoly_iff_exists_mem_BQPSIZE.mp hA
  set s : ℕ → ℕ := fun n => c * (n + 1) ^ c
  have hs_mono : Monotone s := fun a b hab =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hab) c)
  have hpb : PolynomiallyBounded fun n => 4 * n + n * (n + s n + 2) + 3 := by
    dsimp only [s]
    fun_prop
  refine ⟨fun n => 4 * n + n * (n + s n + 2) + 3, hpb, fun n => ?_⟩
  rcases n with _ | n'
  · refine ⟨1, [], by omega, by simp, fun _ hg => by simp at hg, fun x hx => ?_⟩
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
    refine ⟨fun ⟨_, _, hdec⟩ => by simp at hdec, fun _ => ?_⟩
    simp [Quantum.acceptProb, Circuit.run, measureProb_ket, mem_accepting, inputState]
  set n := n' + 1
  choose wB gB hcirc using exists_compact_gateCodes_of_mem_BQPSIZE hc
  set W : ℕ := n + 3 * s n + 2
  set outW : ℕ := 2 * n + 1
  let off : ℕ → ℕ := fun ℓ => 2 * n + 2 + ℓ * W
  set N : ℕ := 2 * n + 2 + n * W
  have hoff_ge (ℓ : ℕ) : 2 * n + 2 ≤ off ℓ := Nat.le_add_right _ _
  have hoff_step (ℓ : ℕ) : off (ℓ + 1) = off ℓ + W := by
    dsimp only [off]
    rw [Nat.add_mul, one_mul]
    omega
  have hoff_le (ℓ : ℕ) (hℓ : ℓ ≤ n) : off ℓ ≤ N :=
    Nat.add_le_add_left (Nat.mul_le_mul_right W hℓ) _
  have hoff_end (ℓ : ℕ) (hℓ : ℓ < n) : off ℓ + wB ℓ < off (ℓ + 1) := by
    have := (hcirc ℓ).2.1
    have := hs_mono hℓ.le
    have := hoff_step ℓ
    omega
  let stepCodes (ℓ : ℕ) : List GateCode :=
    ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) ++
      (gB ℓ).map (shift (off ℓ)) ++
      [(false, off ℓ + wB ℓ, [off ℓ]), (false, outW, [n + ℓ, off ℓ + wB ℓ])]
  let suffixCodes (k : ℕ) : List GateCode :=
    ((List.range (n - k)).map (· + k)).flatMap stepCodes ++ swapCodes outW
  let allCodes : List GateCode := padMaskCodes n ++ suffixCodes 0
  have hlen_all : allCodes.length ≤ 4 * n + n * (n + s n + 2) + 3 := by
    have hmask : (padMaskCodes n).length = 4 * n := by
      rw [padMaskCodes, List.length_flatMap]
      simp [padMaskStep, List.map_const', List.sum_replicate, Nat.mul_comm]
    have hflat := length_flatMap_range_le n (n + s n + 2) stepCodes fun ℓ hℓ => by
      have := (hcirc ℓ).2.2.1
      have := hs_mono hℓ.le
      simp only [stepCodes, List.length_append, List.length_map, List.length_range,
        List.length_cons, List.length_nil]
      omega
    simp only [allCodes, suffixCodes, Nat.sub_zero, List.length_append, hmask, swapCodes,
      length_swapWireCodes]
    rw [show (List.range n).map (· + 0) = List.range n by simp]
    omega
  have hwf_all : ∀ g ∈ allCodes, g.WellFormed N := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_padMaskCodes (by omega) g hg).2
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hℓ
        have hr' : r + 0 < n := by
          have := List.mem_range.mp hr
          omega
        have hend := (hoff_end (r + 0) hr').trans_le (hoff_le (r + 0 + 1) hr')
        have hw0 : max (r + 0) 1 ≤ wB (r + 0) := (hcirc (r + 0)).1
        have hge0 := hoff_ge (r + 0)
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact (isClassical_cnotCopy (fun i => off (r + 0) + i) (fun i => i)
              (fun _ hi => by omega) (fun _ hi => by omega) (fun _ hi => by omega) g hg).2
          · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
            exact ((hcirc _).2.2.2.1 g₀ hg₀).shift (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact wellFormed_cnot hend (by omega) (by omega)
          · exact wellFormed_toffoli (by omega) (by omega) hend (by omega) (by omega) (by omega)
      · exact (isClassical_swapCodes (by omega) (by omega) g hg).2
  refine ⟨N, allCodes, by omega, hlen_all, hwf_all, fun u hu => ?_⟩
  have hsuf_disj (ℓ : ℕ) (hℓn : ℓ < n) :
      ∀ g ∈ (false, outW, [n + ℓ, off ℓ + wB ℓ]) :: suffixCodes (ℓ + 1),
        ∀ q ∈ GateCode.qubits g, q < off ℓ ∨ off ℓ + wB ℓ ≤ q := by
    have hbw := hoff_end ℓ hℓn
    have hgeℓ := hoff_ge ℓ
    intro g hg q hq
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
        have hr' := List.mem_range.mp hr
        have hle : off (ℓ + 1) ≤ off (r + (ℓ + 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) _
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
            have := List.mem_range.mp hi
            simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
            omega
          · exact qubits_disj_map_shift (by omega) g hg q hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;>
            (simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
             omega)
      · exact qubits_disj_swapCodes (by omega) (Or.inl (by omega)) g hg q hq
  have hmain : ∀ (m : ℕ) (hm : m ≤ n) (X : Fin N → Bool),
      (∀ i < n, readBit X i = u.getD i false) →
      (∀ ℓ < n, readBit X (n + ℓ) = decide ((decodeQueryWord u).map List.length = some ℓ)) →
      (∀ w, decodeQueryWord u = some w → n - m ≤ w.length → readBit X outW = false) →
      (∀ p, off (n - m) ≤ p → p < N → readBit X p = false) →
      measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (n - m))) (ket X))
          (accepting N) =
        match decodeQueryWord u with
        | none => if readBit X outW then 1 else 0
        | some w =>
          if n - m ≤ w.length then Quantum.acceptProb (wB w.length) (gB w.length) w
          else if readBit X outW then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro _ X _ _ _ _
      have h0 : suffixCodes (n - 0) = swapCodes outW := by simp [suffixCodes]
      have hswap : IsClassical N (swapCodes outW) := isClassical_swapCodes (by omega) (by omega)
      have hacc : classicalRun (swapCodes outW) X ∈ accepting N ↔ readBit X outW = true := by
        rw [mem_accepting (by omega),
          ← readBit_fin (classicalRun (swapCodes outW) X) ⟨0, by omega⟩,
          readBit_classicalRun_swapCodes (by omega) (by omega)]
      rw [h0, Circuit.eval_ofCodes_ket hswap, measureProb_ket, if_congr hacc rfl rfl]
      cases hdec : decodeQueryWord u with
      | none => rfl
      | some w =>
        have := (decodeQueryWord_some_spec hdec).1
        simp only [Nat.sub_zero, show ¬n ≤ w.length by omega, ↓reduceIte]
    | succ m ih =>
      intro hm X hXu hXfl hXout hXoff
      set ℓ := n - (m + 1)
      have hℓn : ℓ < n := by omega
      have hsucc : n - m = ℓ + 1 := by omega
      have hbw := hoff_end ℓ hℓn
      have hgeℓ := hoff_ge ℓ
      have hwℓ : max ℓ 1 ≤ wB ℓ := (hcirc ℓ).1
      have hend : off ℓ + wB ℓ < N := hbw.trans_le (hoff_le (ℓ + 1) hℓn)
      have hsplit : suffixCodes ℓ =
          ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) ++
          ((gB ℓ).map (shift (off ℓ)) ++ (false, off ℓ + wB ℓ, [off ℓ]) ::
            (false, outW, [n + ℓ, off ℓ + wB ℓ]) :: suffixCodes (ℓ + 1)) := by
        simp only [suffixCodes, show n - ℓ = m + 1 by omega, show n - (ℓ + 1) = m by omega,
          range_map_add_cons, List.flatMap_cons, stepCodes, List.append_assoc, List.cons_append,
          List.nil_append]
      have hcopy_cl := isClassical_cnotCopy (m := N) (k := ℓ) (fun i => off ℓ + i) (fun i => i)
        (fun _ hi => by omega) (fun _ hi => by omega) (fun _ hi => by omega)
      have hcopy := readBit_classicalRun_cnotCopy (m := N) (k := ℓ) (fun i => off ℓ + i)
        (fun i => i) (fun _ hi => by omega) (fun _ _ _ _ h => by omega) (fun _ _ _ hi => by omega) X
      rw [hsplit, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.eval_ofCodes_ket hcopy_cl]
      set X1 := classicalRun ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) X
      have hX1 (p : ℕ) : readBit X1 p =
          if off ℓ ≤ p ∧ p < off ℓ + ℓ then u.getD (p - off ℓ) false else readBit X p := by
        split_ifs with hp
        · have h := hcopy.1 (p - off ℓ) (by omega)
          rw [show off ℓ + (p - off ℓ) = p by omega, hXoff p hp.1 (by omega),
            Bool.false_xor, hXu _ (by omega)] at h
          exact h
        · exact hcopy.2 p fun i hi => by omega
      have hX1_raw : X1 ⟨off ℓ + wB ℓ, hend⟩ = false := by
        rw [← readBit_of_lt X1 hend, hX1, ite_eq_right (by omega), hXoff _ (by omega) hend]
      rw [measureProb_disjoint_oracle_step (lt_of_lt_of_le (by omega) hwℓ)
        (by omega) hend.le hend (hcirc ℓ).2.2.2.1 (hsuf_disj ℓ hℓn) X1 hX1_raw]
      have htk : (u.take ℓ).length = ℓ := by rw [List.length_take, hu, min_eq_left hℓn.le]
      have hX1_in : X1 ∘ blockEmb (off ℓ) hend.le = inputState (wB ℓ) (u.take ℓ) :=
        comp_blockEmb_eq_inputState hend.le (by omega) fun r hr => by
          rw [hX1]
          by_cases hrℓ : r < ℓ
          · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left,
              List.getD_eq_getElem (u.take ℓ) false (by omega),
              List.getElem_take, List.getD_eq_getElem u false (by omega)]
          · rw [ite_eq_right (by omega), hXoff _ (by omega) (by omega),
              List.getD_eq_default _ _ (by omega)]
      have hstep_ih (b : Bool) :
          let Xb := if b then Function.update X1 ⟨off ℓ + wB ℓ, hend⟩ true else X1
          measureProb (Circuit.eval (Circuit.ofCodes N
              ((false, outW, [n + ℓ, off ℓ + wB ℓ]) :: suffixCodes (ℓ + 1))) (ket Xb))
              (accepting N) =
            match decodeQueryWord u with
            | none => if readBit X outW then 1 else 0
            | some w =>
              if ℓ + 1 ≤ w.length then Quantum.acceptProb (wB w.length) (gB w.length) w
              else if (readBit X outW ^^ (decide (w.length = ℓ) && b)) then 1 else 0 := by
        obtain ⟨heval, hYout, hYother⟩ := toffoli_branch_step outW (n + ℓ) (by omega) (by omega)
          hend (by omega) (by omega) (by omega) (suffixCodes (ℓ + 1)) X1 hX1_raw b
        dsimp only at heval hYout hYother ⊢
        set Yb := classicalRun [(false, outW, [n + ℓ, off ℓ + wB ℓ])]
          (if b then Function.update X1 ⟨off ℓ + wB ℓ, hend⟩ true else X1)
        have hYout' : readBit Yb outW =
            (readBit X outW ^^ (decide ((decodeQueryWord u).map List.length = some ℓ) && b)) := by
          rw [hYout, hX1 outW, ite_eq_right (by omega), hX1 (n + ℓ), ite_eq_right (by omega),
            hXfl ℓ hℓn]
        have hYold (p : ℕ) (hp1 : p ≠ outW) (hp2 : p < off ℓ ∨ off ℓ + wB ℓ < p) :
            readBit Yb p = readBit X p := by
          rw [hYother p hp1 (by omega), hX1, ite_eq_right (by omega)]
        have h := ih (by omega) Yb
          (fun i hi => by rw [hYold i (by omega) (Or.inl (by omega)), hXu i hi])
          (fun j hj => by rw [hYold (n + j) (by omega) (Or.inl (by omega)), hXfl j hj])
          (fun w hw hle => by
            rw [hYout', hXout w hw (by omega), hw]
            simp [show w.length ≠ ℓ by omega])
          (fun p hp1 hp2 => by
            rw [hsucc] at hp1
            rw [hYold p (by omega) (Or.inr (by omega)), hXoff p (by omega) hp2])
        rw [heval]
        rw [hsucc, hYout'] at h
        cases hdec : decodeQueryWord u <;> simpa [hdec] using h
      have hT := hstep_ih true
      have hF := hstep_ih false
      simp only [↓reduceIte, Bool.false_eq_true] at hT hF
      rw [hX1_in, hT, hF]
      cases hdec : decodeQueryWord u with
      | none => ring
      | some w =>
        by_cases hℓw : ℓ = w.length
        · have htake : u.take w.length = w := (decodeQueryWord_some_spec hdec).2.1
          have hout0 : readBit X outW = false := hXout w hdec (by omega)
          rw [hℓw]
          simp only [htake, le_rfl, show ¬w.length + 1 ≤ w.length by omega, hout0, ↓reduceIte,
            Bool.false_xor, decide_true, Bool.true_and, Bool.and_false, Bool.false_eq_true,
            mul_one, mul_zero, add_zero, Quantum.acceptProb]
        · simp only [show w.length ≠ ℓ by omega, decide_false, Bool.false_and, Bool.xor_false,
            show (ℓ ≤ w.length) ↔ (ℓ + 1 ≤ w.length) by omega]
          ring
  obtain ⟨hYu, hYhi, hYfl⟩ := readBit_classicalRun_padMaskCodes (N := N) (by omega) hu
  have hoff0 := hoff_ge (n - n)
  have h0 := hmain n le_rfl _ hYu hYfl (fun _ _ _ => hYhi outW (by omega))
    (fun p hp _ => hYhi p (by omega))
  rw [Nat.sub_self, hYhi outW (by omega)] at h0
  rw [Quantum.acceptProb, Circuit.run, show allCodes = padMaskCodes n ++ suffixCodes 0 from rfl,
    Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Circuit.eval_ofCodes_ket (isClassical_padMaskCodes (by omega)), h0]
  cases hdec : decodeQueryWord u with
  | none =>
    exact ⟨fun ⟨_, _, hd⟩ => by simp [hdec] at hd, fun _ => by norm_num⟩
  | some w =>
    simp only [Nat.zero_le, ↓reduceIte]
    have hmem : u ∈ paddedLang A ↔ w ∈ A :=
      ⟨fun ⟨w', hw', h'⟩ => Option.some.inj (hdec.symm.trans h') ▸ hw', fun hw => ⟨w, hw, hdec⟩⟩
    rw [hmem]
    exact (hcirc w.length).2.2.2.2 w rfl

/-! #### Shifted reversible circuit evaluation on wires `0 .. M - 1` -/

/-- Shifted multi-output reversible compilation of a De Morgan circuit reading inputs `0 .. M - 1`,
using workspace `ws .. ws + M + code.1.length`, and XORing outputs into `outWires`. -/
private def evalRevCodes (M : ℕ) (outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let z := M + code.1.length
  ((List.range M).map fun i => (false, ws + i, [i])) ++
    (Reversible.codes M z code.1).map (shift ws) ++
    ((List.range outWires.length).map fun j =>
      (false, outWires.getD j 0, [ws + Reversible.outQubit z (code.2.getD j 0)]))

private theorem length_evalRevCodes_le (M : ℕ) (outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ) :
    (evalRevCodes M outWires ws code).length ≤ M + 3 * code.1.length + outWires.length := by
  unfold evalRevCodes
  have := Reversible.length_codes_le M (M + code.1.length) code.1
  simp only [List.length_append, List.length_map, List.length_range]
  omega

private theorem isClassical_evalRevCodes {N M : ℕ} (outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ)
    (hM_ws : M ≤ ws) (hws : ws + M + code.1.length < N)
    (hout : ∀ a ∈ outWires, a < N ∧ (a < ws ∨ ws + M + code.1.length < a)) :
    IsClassical N (evalRevCodes M outWires ws code) := by
  unfold evalRevCodes
  have hmem {j : ℕ} (hj : j < outWires.length) : outWires.getD j 0 ∈ outWires := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
  · exact isClassical_cnotCopy (fun i => ws + i) (fun i => i) (fun _ hi => by omega)
      (fun _ hi => by omega) (fun _ hi => by omega)
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    have hcl := Reversible.isClassical_codes (W := M + code.1.length + 1) le_rfl (by omega) g₀ hg₀
    exact ⟨by rcases g₀ with ⟨_, _, _⟩; exact hcl.1, hcl.2.shift (by omega)⟩
  · exact isClassical_cnotCopy _ _ (fun j hj => (hout _ (hmem hj)).1)
      (fun j _ => by
        have : Reversible.outQubit (M + code.1.length) (code.2.getD j 0) ≤
          M + code.1.length := Nat.min_le_left _ _
        omega)
      (fun j hj => by
        have h1 := (hout _ (hmem hj)).2
        have : Reversible.outQubit (M + code.1.length) (code.2.getD j 0) ≤
          M + code.1.length := Nat.min_le_left _ _
        omega)

private theorem qubits_disj_evalRevCodes {M ws base W : ℕ} {outWires : List ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hM : M ≤ base) (hws : base + W ≤ ws) (hout : ∀ a ∈ outWires, base + W ≤ a) :
    ∀ g ∈ evalRevCodes M outWires ws code, ∀ q ∈ GateCode.qubits g, q < base ∨ base + W ≤ q := by
  intro g hg q hq
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hi
      simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    · exact qubits_disj_map_shift hws g hg q hq
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    have hge := hout (outWires.getD j 0) (by
      rw [List.getD_eq_getElem _ _ hj']
      exact List.getElem_mem hj')
    simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
    omega

private theorem readBit_classicalRun_evalRevCodes {N M outW ws : ℕ}
    (C : Circuits.Circuit signature M outW) (outWires : List ℕ)
    (hlen : outWires.length = outW) (hnd : outWires.Nodup)
    (hM_ws : M ≤ ws) (hws : ws + M + C.code.1.length < N)
    (hout : ∀ a ∈ outWires, a < N ∧ (a < ws ∨ ws + M + C.code.1.length < a))
    (X : Fin N → Bool)
    (hXws : ∀ k ≤ M + C.code.1.length, readBit X (ws + k) = false)
    (hXout : ∀ a ∈ outWires, readBit X a = false) :
    let Y := classicalRun (evalRevCodes M outWires ws C.code) X
    (∀ j : Fin outW, readBit Y (outWires.getD j.val 0) =
      C.eval interpretation (fun i : Fin M => readBit X i.val) j) ∧
    (∀ p, p ∉ outWires → (p < ws ∨ ws + M + C.code.1.length < p) →
      readBit Y p = readBit X p) := by
  set z := M + C.code.1.length
  have hmem {j : ℕ} (hj : j < outWires.length) : outWires.getD j 0 ∈ outWires := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  have hcopyIn := readBit_classicalRun_cnotCopy (m := N) (k := M) (fun i => ws + i) (fun i => i)
    (fun _ hi => by omega) (fun _ _ _ _ h => by omega) (fun _ _ _ hi => by omega) X
  set X1 := classicalRun ((List.range M).map fun i => (false, ws + i, [i])) X
  set X2 := classicalRun ((Reversible.codes M z C.code.1).map (shift ws)) X1
  have hX1 (p : ℕ) : readBit X1 p =
      if ws ≤ p ∧ p < ws + M then readBit X (p - ws) else readBit X p := by
    split_ifs with hp
    · have h := hcopyIn.1 (p - ws) (by omega)
      have hXp : readBit X p = false := by
        simpa [show ws + (p - ws) = p by omega] using hXws (p - ws) (by omega)
      rw [show ws + (p - ws) = p by omega, hXp, Bool.false_xor] at h
      exact h
    · exact hcopyIn.2 p fun i hi => by omega
  have hws' : ws + (z + 1) ≤ N := by omega
  have hX2_eq : X2 = glue (blockEmb ws hws')
      (classicalRun (Reversible.codes M z C.code.1) (X1 ∘ blockEmb ws hws')) X1 :=
    classicalRun_map_shift hws' (Reversible.isClassical_codes le_rfl (Nat.lt_succ_self z)) X1
  let w : List Bool := List.ofFn fun i : Fin M => readBit X i.val
  have hX1_blk (q : ℕ) : readBit (X1 ∘ blockEmb ws hws') q = w.getD q false := by
    by_cases hq : q < z + 1
    · rw [readBit_of_lt _ hq, Function.comp_apply,
        ← readBit_fin X1 (blockEmb ws hws' ⟨q, hq⟩), blockEmb_apply_val, hX1]
      dsimp only
      by_cases hqm : q < M
      · rw [ite_eq_left (by omega), show q + ws - ws = q by omega,
          List.getD_eq_getElem w false (by simp [w, hqm]), List.getElem_ofFn]
      · rw [ite_eq_right (by omega), show q + ws = ws + q by omega, hXws q (by omega),
          List.getD_eq_default w false (by simp [w]; omega)]
    · rw [readBit_of_le _ (not_lt.mp hq), List.getD_eq_default w false (by simp [w]; omega)]
  have hX2_blk (q : ℕ) (hq : q < z + 1) :
      readBit X2 (ws + q) = (evalCode interpretation false w C.code.1).getD q false := by
    rw [hX2_eq, readBit_of_lt _ (by omega), glue_blockEmb_apply hws']
    dsimp only
    rw [dite_eq_left (by omega)]
    have hfin : (⟨ws + q - ws, by omega⟩ : Fin (z + 1)) = ⟨q, hq⟩ :=
      Fin.ext (Nat.add_sub_cancel_left ws q)
    rw [hfin, ← readBit_fin (classicalRun (Reversible.codes M z C.code.1) (X1 ∘ blockEmb ws hws'))
        ⟨q, hq⟩,
      Reversible.readBit_classicalRun_codes le_rfl (Nat.lt_succ_self z) (by simp [w]) hX1_blk q]
  have hX2_out (p : ℕ) (hp : p < ws ∨ ws + M + C.code.1.length < p) :
      readBit X2 p = readBit X p := by
    by_cases hpN : p < N
    · rw [hX2_eq, readBit_of_lt _ hpN, glue_blockEmb_apply hws']
      dsimp only
      rw [dite_eq_right (by omega), ← readBit_of_lt X1 hpN, hX1, ite_eq_right (by omega)]
    · rw [readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]
  have hcopyOut := readBit_classicalRun_cnotCopy (m := N) (k := outWires.length)
    (fun j => outWires.getD j 0) (fun j => ws + Reversible.outQubit z (C.code.2.getD j 0))
    (fun j hj => (hout _ (hmem hj)).1)
    (fun i hi j hj heq => by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
      exact (List.Nodup.getElem_inj_iff hnd).mp heq)
    (fun i hi j _ => by
      have h1 := (hout _ (hmem hi)).2
      have : Reversible.outQubit z (C.code.2.getD j 0) ≤ z := Nat.min_le_left _ _
      omega) X2
  dsimp only
  rw [evalRevCodes, classicalRun_append, classicalRun_append]
  refine ⟨fun j => ?_, fun p hp_out hp_ws => ?_⟩
  · have hmj := hmem (show j.val < outWires.length by omega)
    have hout_le : (C.outputs j).toNat ≤ z := by
      dsimp only [z]
      rw [Circuits.Circuit.length_code_fst]
      exact (C.outputs j).toNat_lt.le
    have hj_c2 : C.code.2.getD j.val 0 = (C.outputs j).toNat := by
      simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD, j.isLt]
    rw [hcopyOut.1 j.val (by omega), hX2_out _ (hout _ hmj).2, hXout _ hmj, Bool.false_xor,
      hj_c2, Reversible.outQubit, min_eq_right hout_le, hX2_blk _ (by omega),
      Circuits.Circuit.eval_eq_evalOutput]
    rfl
  · rw [hcopyOut.2 p fun j hj heq => hp_out (heq ▸ hmem hj), hX2_out p hp_ws]

private theorem eval_evalRevCodes_swap {N M ws outW : ℕ}
    (C : Circuits.Circuit signature M 1)
    (hM_ws : M ≤ ws) (hws_out : ws + M + C.code.1.length < outW) (hout_N : outW < N)
    (X : Fin N → Bool) (hXws : ∀ p, ws ≤ p → p < N → readBit X p = false) :
    measureProb (Circuit.eval (Circuit.ofCodes N
        (evalRevCodes M [outW] ws C.code ++ swapCodes outW)) (ket X)) (accepting N) =
      if C.eval interpretation (fun i : Fin M => readBit X i.val) 0 then 1 else 0 := by
  have hcl : IsClassical N (evalRevCodes M [outW] ws C.code ++ swapCodes outW) :=
    IsClassical.append.mpr ⟨isClassical_evalRevCodes [outW] ws C.code hM_ws (by omega)
      (by simp; omega), isClassical_swapCodes (by omega) hout_N⟩
  rw [Circuit.eval_ofCodes_ket hcl, measureProb_ket]
  refine if_congr ?_ rfl rfl
  have hrev := readBit_classicalRun_evalRevCodes C [outW] rfl (List.nodup_singleton outW) hM_ws
    (by omega) (by simp; omega) X (fun k hk => hXws _ (by omega) (by omega))
    (by simp [hXws outW (by omega) hout_N])
  rw [mem_accepting (by omega),
    ← readBit_fin (classicalRun (evalRevCodes M [outW] ws C.code ++ swapCodes outW) X)
      ⟨0, by omega⟩,
    classicalRun_append, readBit_classicalRun_swapCodes (by omega) hout_N]
  exact iff_of_eq (congrArg (· = true) (hrev.1 0))

/-! #### Oracle-replay simulation for `P^{BQP/poly} ⊆ BQP/poly` -/

/-- Single-step Bernoulli error accumulation unifying non-query and `req ∈ A`/`req ∉ A` steps. -/
private theorem abs_bernoulli_sub_le {p At Af target ε : ℝ} {m : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hAt_bd : |At - target| ≤ 1) (hAf_bd : |Af - target| ≤ 1)
    (hstep :
      (|At - target| ≤ (m : ℝ) * ε ∧ |Af - target| ≤ (m : ℝ) * ε) ∨
      (∃ b : Bool, (if b then |At - target| else |Af - target|) ≤ (m : ℝ) * ε ∧
        (if b then 1 - p else p) ≤ ε)) :
    |p * At + (1 - p) * Af - target| ≤ ((m + 1 : ℕ) : ℝ) * ε := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have htri : |p * At + (1 - p) * Af - target| ≤
      p * |At - target| + (1 - p) * |Af - target| := by
    calc |p * At + (1 - p) * Af - target|
        = |p * (At - target) + (1 - p) * (Af - target)| := by ring_nf
      _ ≤ |p * (At - target)| + |(1 - p) * (Af - target)| := abs_add_le _ _
      _ = p * |At - target| + (1 - p) * |Af - target| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg h1p]
  rcases hstep with ⟨ht, hf⟩ | ⟨_ | _, hgood, herr⟩
  · have h1 : p * |At - target| + (1 - p) * |Af - target| ≤ (m : ℝ) * ε := by
      calc p * |At - target| + (1 - p) * |Af - target|
          ≤ p * ((m : ℝ) * ε) + (1 - p) * ((m : ℝ) * ε) :=
            add_le_add (mul_le_mul_of_nonneg_left ht hp0) (mul_le_mul_of_nonneg_left hf h1p)
        _ = (m : ℝ) * ε := by ring
    cast_linarith [htri, h1, hε]
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgood herr
    have h1 := mul_le_mul herr hAt_bd (abs_nonneg _) hε
    have h2 := mul_le_mul (by linarith : 1 - p ≤ 1) hgood (abs_nonneg _) zero_le_one
    cast_linarith [htri, h1, h2]
  · simp only [↓reduceIte] at hgood herr
    have h1 := mul_le_mul hp1 hgood (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul herr hAf_bd (abs_nonneg _) hε
    cast_linarith [htri, h1, h2]

/-- Per-length quantum circuit construction simulating a deterministic polynomial-time oracle
machine `M` making at most `T n` queries against `A`. -/
private theorem pWithOracle_circuit_at_length {k : ℕ} {Control : Type}
    (M : Turing.MultiTapePTM k Bool Control Unit) (A L : Set (List Bool))
    (T Gp sA : ℕ → ℕ)
    (g : List Bool → Bool) (hg_def : ∀ w, g w = @decide (w ∈ A) (Classical.propDecidable _))
    (hL_iff : ∀ x : List Bool,
      x ∈ L ↔ M.replayOutput x (M.oracleReplies g (T x.length) x) = [true])
    (prepC : (p : ℕ × ℕ) → Circuits.Circuit signature (p.1 + T p.1) (T p.1 + 2))
    (hprepC_sem : ∀ (p : ℕ × ℕ) (x : Fin (p.1 + T p.1) → Bool) (j : Fin (T p.1 + 2)),
      (prepC p).eval interpretation x j =
        (let n := p.1
         let i := p.2
         let xs := (List.ofFn x).take n
         let ans := ((List.ofFn x).drop n).take (T n)
         let cfg := M.replayPrefix xs (ans.take i) i
         encodeQueryWord (T n + 1) (M.pendingRequest cfg) ++
           [(M.pendingQuery cfg).isSome]).getD j.val false)
    (finC : (n : ℕ) → Circuits.Circuit signature (n + T n) 1)
    (hfinC_sem : ∀ (n : ℕ) (x : Fin (n + T n) → Bool) (j : Fin 1),
      (finC n).eval interpretation x j =
        [decide (M.replayOutput ((List.ofFn x).take n)
          (((List.ofFn x).drop n).take (T n)) = [true])].getD j.val false)
    (hprep_le : ∀ n i, i < T n → (prepC (n, i)).code.1.length ≤ Gp n)
    (hfin_le : ∀ n, (finC n).code.1.length ≤ Gp n)
    (hpadA : paddedLang A ∈ BQPSIZE sA) (n : ℕ) :
    let sAmp := 12 * (T n + 3) * (T n + 1) + 12 * (T n + 3) * sA (T n + 1) +
      36 * (T n + 3) * (6 * (T n + 3) + 1) + 4
    ∃ (N : ℕ) (allCodes : List GateCode),
      max n 1 ≤ N ∧
      allCodes.length ≤ T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2) +
        (n + T n + 3 * Gp n + 1 + 3) ∧
      (∀ g ∈ allCodes, g.WellFormed N) ∧
      ∀ x : List Bool, x.length = n →
        (x ∈ L → 2 / 3 ≤ Quantum.acceptProb N allCodes x) ∧
        (x ∉ L → Quantum.acceptProb N allCodes x ≤ 1 / 3) := by
  classical
  dsimp only
  set sAmp := 12 * (T n + 3) * (T n + 1) + 12 * (T n + 3) * sA (T n + 1) +
    36 * (T n + 3) * (6 * (T n + 3) + 1) + 4
  obtain ⟨w0, gs0, hw0_lo, _, hgs0_len, hgs0_wf, hgs0_dec⟩ :=
    exists_compact_gateCodes_of_mem_BQPSIZE hpadA (T n + 1)
  have hw0_pos : 0 < w0 := lt_of_lt_of_le (by omega) hw0_lo
  have hTn1_le : T n + 1 ≤ w0 := le_trans (le_max_left _ _) hw0_lo
  set rAmp := 6 * (T n + 3)
  set Wq := Amplify.width w0 (2 * rAmp) rAmp
  set gsq := Amplify.codes (T n + 1) w0 (2 * rAmp) rAmp gs0
  have hWq_ge : T n + 1 ≤ Wq := by
    have : w0 ≤ Amplify.base w0 (2 * rAmp) := Amplify.le_base
    have : Amplify.base w0 (2 * rAmp) < Wq := Amplify.base_lt_width
    omega
  have hgsq_wf : ∀ g ∈ gsq, g.WellFormed Wq := Amplify.wellFormed_codes hw0_pos hTn1_le hgs0_wf
  have hgsq_le : gsq.length ≤ sAmp := by
    have hlen := Amplify.length_codes (T n + 1) w0 (2 * rAmp) rAmp gs0
    have h2r : 2 * rAmp = 12 * (T n + 3) := by
      dsimp only [rAmp]
      omega
    have h3r : 3 * (12 * (T n + 3)) = 36 * (T n + 3) := by omega
    have := Nat.mul_le_mul_left (12 * (T n + 3)) hgs0_len
    dsimp only [gsq, sAmp]
    rw [hlen, h2r, h3r]
    dsimp only [rAmp]
    omega
  set Wp := n + T n + Gp n + 1
  set Sstep := Wp + Wq + 2
  let base (i : ℕ) : ℕ := n + T n + i * Sstep
  set finBase : ℕ := n + T n + T n * Sstep
  set finOut : ℕ := finBase + Wp
  set N : ℕ := finOut + 1
  have hbase_step (i : ℕ) : base (i + 1) = base i + Sstep := by
    dsimp only [base]
    rw [Nat.add_mul, one_mul]
    omega
  have hbase_le (i : ℕ) (hi : i ≤ T n) : base i ≤ finBase :=
    Nat.add_le_add_left (Nat.mul_le_mul_right Sstep hi) _
  let outL (i : ℕ) : List ℕ := (List.range (T n + 1)).map (· + (base i + Wp)) ++ [base i + Wp + Wq]
  let stepPrep (i : ℕ) : List GateCode :=
    evalRevCodes (n + T n) (outL i) (base i) (prepC (n, i)).code
  let stepCodes (i : ℕ) : List GateCode :=
    stepPrep i ++ gsq.map (shift (base i + Wp)) ++
      [(false, base i + Wp + Wq + 1, [base i + Wp]),
        (false, n + i, [base i + Wp + Wq, base i + Wp + Wq + 1])]
  let finCodes : List GateCode :=
    evalRevCodes (n + T n) [finOut] finBase (finC n).code ++ swapCodes finOut
  let suffixCodes (i : ℕ) : List GateCode :=
    ((List.range (T n - i)).map (· + i)).flatMap stepCodes ++ finCodes
  let allCodes : List GateCode := (List.range (T n)).flatMap stepCodes ++ finCodes
  have houtL_mem (i : ℕ) {a : ℕ} (ha : a ∈ outL i) :
      base i + Wp ≤ a ∧ a ≤ base i + Wp + Wq := by
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      have := List.mem_range.mp hr
      omega
    · rw [List.mem_singleton.mp ha]
      omega
  have hprep_cl (i : ℕ) (hi : i < T n) : IsClassical N (stepPrep i) := by
    have hbi1 : base i + Sstep ≤ finBase := hbase_step i ▸ hbase_le (i + 1) hi
    have := hprep_le n i hi
    exact isClassical_evalRevCodes (outL i) (base i) (prepC (n, i)).code
      (Nat.le_add_right _ _) (by omega) fun a ha => by
        have := houtL_mem i ha
        exact ⟨by omega, Or.inr (by omega)⟩
  have hwf_all : ∀ g ∈ allCodes, g.WellFormed N := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      have hin := List.mem_range.mp hi
      have hbi1 : base i + Sstep ≤ finBase := hbase_step i ▸ hbase_le (i + 1) hin
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact (hprep_cl i hin g hg).2
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          exact (hgsq_wf g₀ hg₀).shift (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact wellFormed_cnot (by omega) (by omega) (by omega)
        · exact wellFormed_toffoli (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have := hfin_le n
      have hfin_cl : IsClassical N finCodes := IsClassical.append.mpr
        ⟨isClassical_evalRevCodes [finOut] finBase (finC n).code (Nat.le_add_right _ _)
          (by omega) (fun a ha => by
            rw [List.mem_singleton.mp ha]
            exact ⟨by omega, Or.inr (by omega)⟩),
         isClassical_swapCodes (by omega) (by omega)⟩
      exact (hfin_cl g hg).2
  have hlen_all : allCodes.length ≤
      T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2) + (n + T n + 3 * Gp n + 1 + 3) := by
    have hflat := length_flatMap_range_le (T n) ((n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2)
      stepCodes fun i hi => by
        have h1 := length_evalRevCodes_le (n + T n) (outL i) (base i) (prepC (n, i)).code
        have := hprep_le n i hi
        simp only [stepCodes, stepPrep, outL, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil] at h1 ⊢
        omega
    have hfin_len := length_evalRevCodes_le (n + T n) [finOut] finBase (finC n).code
    have := hfin_le n
    simp only [allCodes, finCodes, List.length_append, List.length_singleton, swapCodes,
      length_swapWireCodes] at hfin_len ⊢
    omega
  refine ⟨N, allCodes, by omega, hlen_all, hwf_all, fun x hx => ?_⟩
  set canon := M.oracleReplies g (T n) x
  have hcanon_len : canon.length = T n := M.length_oracleReplies g (T n) x
  set goalVal : ℝ := if x ∈ L then 1 else 0
  set ε : ℝ := ((2 : ℝ) ^ (T n + 3))⁻¹
  have hrest_disj (i : ℕ) (hi : i < T n) :
      ∀ g ∈ (false, n + i, [base i + Wp + Wq, base i + Wp + Wq + 1]) :: suffixCodes (i + 1),
        ∀ q ∈ GateCode.qubits g, q < base i + Wp ∨ base i + Wp + Wq ≤ q := by
    have hbi_ge : n + T n ≤ base i := Nat.le_add_right _ _
    have hbi1 : base i + Sstep ≤ finBase := hbase_step i ▸ hbase_le (i + 1) hi
    intro g hg q hq
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
        have hr' := List.mem_range.mp hr
        have hlt : base i + Wp + Wq ≤ base (r + (i + 1)) := by
          have := hbase_step i
          have : base (i + 1) ≤ base (r + (i + 1)) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right Sstep (by omega)) _
          omega
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact qubits_disj_evalRevCodes (by omega) hlt
              (fun a ha => by
                have := houtL_mem _ ha
                omega) g hg q hq
          · exact qubits_disj_map_shift (by omega) g hg q hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;>
            (simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
             omega)
      · rcases List.mem_append.mp hg with hg | hg
        · exact qubits_disj_evalRevCodes (by omega) (by omega)
            (List.forall_mem_singleton.mpr (by omega)) g hg q hq
        · exact qubits_disj_swapCodes (by omega) (Or.inr (by omega)) g hg q hq
  have hof_state (i : ℕ) (hi : i ≤ T n) (X : Fin N → Bool)
      (hXx : ∀ j < n, readBit X j = x.getD j false)
      (hXc : ∀ j < i, readBit X (n + j) = canon.getD j false)
      (hXrem : ∀ j, i ≤ j → j < T n → readBit X (n + j) = false) :
      List.ofFn (fun a : Fin (n + T n) => readBit X a.val) =
        x ++ (canon.take i ++ List.replicate (T n - i) false) := by
    have htk : (canon.take i).length = i := by rw [List.length_take, hcanon_len, min_eq_left hi]
    have hlen : (canon.take i ++ List.replicate (T n - i) false).length = T n := by
      rw [List.length_append, htk, List.length_replicate]
      omega
    refine List.ext_getElem (by simp [hx, hlen]) fun j hj _ => ?_
    simp only [List.length_ofFn] at hj
    rw [List.getElem_ofFn]
    by_cases h1 : j < n
    · rw [List.getElem_append_left (by omega), hXx j h1, List.getD_eq_getElem _ _ (by omega)]
    · rw [List.getElem_append_right (by omega)]
      by_cases h2 : j - n < i
      · have hXc' : readBit X j = canon.getD (j - n) false := by
          simpa only [show n + (j - n) = j by omega] using hXc (j - n) h2
        rw [hXc', List.getElem_append_left (by omega), List.getElem_take,
          List.getD_eq_getElem canon false (by omega)]
        congr 1
        omega
      · have hXr' : readBit X j = false := by
          simpa only [show n + (j - n) = j by omega] using hXrem (j - n) (by omega) (by omega)
        rw [hXr', List.getElem_append_right (by omega), List.getElem_replicate]
  have hind : ∀ (m : ℕ) (hm : m ≤ T n) (X : Fin N → Bool),
      (∀ j < n, readBit X j = x.getD j false) →
      (∀ j < T n - m, readBit X (n + j) = canon.getD j false) →
      (∀ j, T n - m ≤ j → j < T n → readBit X (n + j) = false) →
      (∀ p, base (T n - m) ≤ p → p < N → readBit X p = false) →
      |measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (T n - m))) (ket X))
          (accepting N) - goalVal| ≤ (m : ℝ) * ε := by
    intro m
    induction m with
    | zero =>
      intro _ X hXx hXc hXrem hXbase
      have hsuf0 : suffixCodes (T n - 0) = finCodes := by simp [suffixCodes]
      have hof := hof_state (T n) le_rfl X hXx hXc (by simpa using hXrem)
      have := hfin_le n
      rw [hsuf0, eval_evalRevCodes_swap (finC n) (Nat.le_add_right _ _) (by omega) (by omega) X
          (fun p hp1 hp2 => hXbase p (by simpa [base, finBase] using hp1) hp2),
        hfinC_sem n _ 0, hof]
      simp only [Nat.sub_self, List.replicate_zero, List.append_nil,
        List.take_of_length_le hcanon_len.le, List.take_left' hx, List.drop_left' hx,
        hL_iff x, hx, show ((0 : Fin 1) : ℕ) = 0 from rfl, List.getD_cons_zero,
        decide_eq_true_eq, canon, goalVal]
      split_ifs <;> simp
    | succ m ih =>
      intro hm X hXx hXc hXrem hXbase
      set i := T n - (m + 1)
      have hin : i < T n := by omega
      have hsucc : T n - m = i + 1 := by omega
      have hbi_ge : n + T n ≤ base i := Nat.le_add_right _ _
      have hbi1 : base i + Sstep ≤ finBase := hbase_step i ▸ hbase_le (i + 1) hin
      have hgp := hprep_le n i hin
      have hsplit : suffixCodes i = stepPrep i ++ (gsq.map (shift (base i + Wp)) ++
          (false, base i + Wp + Wq + 1, [base i + Wp]) ::
          (false, n + i, [base i + Wp + Wq, base i + Wp + Wq + 1]) :: suffixCodes (i + 1)) := by
        simp only [suffixCodes, show T n - i = m + 1 by omega, show T n - (i + 1) = m by omega,
          range_map_add_cons, List.flatMap_cons, stepCodes, List.append_assoc, List.cons_append,
          List.nil_append]
      rw [hsplit, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.eval_ofCodes_ket (hprep_cl i hin)]
      set X1 := classicalRun (stepPrep i) X
      have houtL_nd : (outL i).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_range.map (fun _ _ h => Nat.add_right_cancel h),
          List.nodup_singleton _, fun a ha b hb => ?_⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_singleton.mp hb]
        have := List.mem_range.mp hr
        omega
      have hrev := readBit_classicalRun_evalRevCodes (M := n + T n) (ws := base i)
        (prepC (n, i)) (outL i) (by simp [outL]) houtL_nd hbi_ge (by omega)
        (fun a ha => by
          have := houtL_mem i ha
          exact ⟨by omega, Or.inr (by omega)⟩) X
        (fun r hr => hXbase _ (by omega) (by omega))
        (fun a ha => by
          have := houtL_mem i ha
          exact hXbase _ (by omega) (by omega))
      set cfg := M.replayPrefix x (canon.take i) i
      set req := M.pendingRequest cfg
      set isQ := (M.pendingQuery cfg).isSome
      have hprep_out (j : ℕ) (hj : j < T n + 2) :
          readBit X1 ((outL i).getD j 0) =
            (encodeQueryWord (T n + 1) req ++ [isQ]).getD j false := by
        have htk : (canon.take i).length = i := by
          rw [List.length_take, hcanon_len, min_eq_left hin.le]
        have hans_len : (canon.take i ++ List.replicate (T n - i) false).length = T n := by
          rw [List.length_append, htk, List.length_replicate]
          omega
        rw [hrev.1 ⟨j, hj⟩, hprepC_sem (n, i) _ ⟨j, hj⟩, hof_state i hin.le X hXx hXc hXrem]
        simp only [List.take_left' hx, List.drop_left' hx, List.take_of_length_le hans_len.le,
          List.take_append_of_le_length (by omega : i ≤ (canon.take i).length),
          List.take_take, min_self, cfg, req, isQ]
      have houtL_len : (outL i).length = T n + 2 := by simp [outL]
      have houtL_get (j : ℕ) (hj : j < T n + 2) :
          (outL i).getD j 0 = if j < T n + 1 then j + (base i + Wp) else base i + Wp + Wq := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        dsimp only [outL]
        split_ifs with h1
        · rw [List.getElem_append_left (by simp [h1]), List.getElem_map, List.getElem_range]
        · obtain rfl : j = T n + 1 := by omega
          rw [List.getElem_append_right (by simp)]
          simp
      have hX1_isQ : readBit X1 (base i + Wp + Wq) = isQ := by
        have h := hprep_out (T n + 1) (by omega)
        rw [houtL_get (T n + 1) (by omega), ite_eq_right (by omega),
          List.getD_eq_getElem _ _ (by simp [length_encodeQueryWord]),
          List.getElem_append_right (by rw [length_encodeQueryWord])] at h
        simpa [length_encodeQueryWord] using h
      have hX1_off (p : ℕ) (hp : p < base i ∨ base i + Wp + Wq + 1 ≤ p ∨
          (base i + Wp + (T n + 1) ≤ p ∧ p < base i + Wp + Wq)) : readBit X1 p = readBit X p := by
        refine hrev.2 p (fun hmem => ?_) (by omega)
        rcases List.mem_append.mp hmem with hmem | hmem
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
          have := List.mem_range.mp hr
          omega
        · rw [List.mem_singleton.mp hmem] at hp
          omega
      have hraw_lt : base i + Wp + Wq + 1 < N := by omega
      have hX1_raw : X1 ⟨base i + Wp + Wq + 1, hraw_lt⟩ = false := by
        rw [← readBit_of_lt X1 hraw_lt, hX1_off _ (Or.inr (Or.inl le_rfl)),
          hXbase _ (by omega) hraw_lt]
      have hqOff_end : base i + Wp + Wq ≤ N := by omega
      rw [measureProb_disjoint_oracle_step (by omega) (by omega) hqOff_end hraw_lt hgsq_wf
        (hrest_disj i hin) X1 hX1_raw]
      have hqlen : (encodeQueryWord (T n + 1) req).length = T n + 1 :=
        length_encodeQueryWord (T n + 1) req
      have hq1 : (encodeQueryWord (T n + 1) req ++ [isQ]).length = T n + 2 := by
        rw [List.length_append, hqlen, List.length_singleton]
      have hX1_qIn : X1 ∘ blockEmb (base i + Wp) hqOff_end =
          inputState Wq (encodeQueryWord (T n + 1) req) :=
        comp_blockEmb_eq_inputState hqOff_end (by omega) fun r hr => by
          by_cases hr1 : r < T n + 1
          · have h := hprep_out r (by omega)
            rw [houtL_get r (by omega), ite_eq_left hr1, Nat.add_comm r,
              List.getD_eq_getElem _ _ (by omega),
              List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ _ (by omega)] at h
            exact h
          · rw [hX1_off _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), hXbase _ (by omega) (by omega),
              List.getD_eq_default _ _ (by omega)]
      rw [hX1_qIn]
      have hbranch (b : Bool) :
          let Xb := if b then Function.update X1 ⟨base i + Wp + Wq + 1, hraw_lt⟩ true else X1
          let Yb := classicalRun [(false, n + i, [base i + Wp + Wq, base i + Wp + Wq + 1])] Xb
          measureProb (Circuit.eval (Circuit.ofCodes N
              ((false, n + i, [base i + Wp + Wq, base i + Wp + Wq + 1]) :: suffixCodes (i + 1)))
              (ket Xb)) (accepting N) =
            measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1))) (ket Yb))
              (accepting N) ∧
          ((isQ && b) = canon.getD i false →
            |measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1))) (ket Yb))
              (accepting N) - goalVal| ≤ (m : ℝ) * ε) := by
        obtain ⟨heval, hYi, hYother⟩ := toffoli_branch_step (n + i) (base i + Wp + Wq)
          (by omega) (by omega) hraw_lt (by omega) (by omega) (by omega)
          (suffixCodes (i + 1)) X1 hX1_raw b
        dsimp only at heval hYi hYother ⊢
        set Yb := classicalRun [(false, n + i, [base i + Wp + Wq, base i + Wp + Wq + 1])]
          (if b then Function.update X1 ⟨base i + Wp + Wq + 1, hraw_lt⟩ true else X1)
        have hYold (p : ℕ) (hp1 : p ≠ n + i)
            (hp2 : p < base i ∨ base i + Wp + Wq + 1 < p) : readBit Yb p = readBit X p := by
          rw [hYother p hp1 (by omega), hX1_off p (by omega)]
        have hYi' : readBit Yb (n + i) = (isQ && b) := by
          rw [hYi, hX1_off (n + i) (Or.inl (by omega)), hXrem i le_rfl hin, Bool.false_xor,
            hX1_isQ]
        refine ⟨congrArg (measureProb · (accepting N)) heval, fun hmatch => ?_⟩
        have h := ih (by omega) Yb
          (fun j hj => by rw [hYold j (by omega) (Or.inl (by omega)), hXx j hj])
          (fun j hj => by
            rw [hsucc] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rw [hYold (n + j) (by omega) (Or.inl (by omega)), hXc j hlt]
            · rw [hYi', hmatch])
          (fun j hj1 hj2 => by
            rw [hsucc] at hj1
            rw [hYold (n + j) (by omega) (Or.inl (by omega)), hXrem j (by omega) hj2])
          (fun p hp1 hp2 => by
            rw [hsucc, hbase_step] at hp1
            rw [hYold p (by omega) (Or.inr (by omega)), hXbase p (by omega) hp2])
        rwa [hsucc] at h
      obtain ⟨hbt_eq, hbt_ih⟩ := hbranch true
      obtain ⟨hbf_eq, hbf_ih⟩ := hbranch false
      simp only [↓reduceIte, Bool.false_eq_true] at hbt_eq hbf_eq hbt_ih hbf_ih
      rw [hbt_eq, hbf_eq]
      have hprob_bd (Y : Fin N → Bool) :
          |measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1))) (ket Y))
            (accepting N) - goalVal| ≤ 1 := by
        have h0 := measureProb_nonneg
          (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1))) (ket Y)) (accepting N)
        have h1 : measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1))) (ket Y))
            (accepting N) ≤ 1 := (measureProb_le_measureProb_univ _ _).trans_eq (by
          rw [measureProb_univ, LinearIsometryEquiv.norm_map, norm_ket, one_pow])
        have hgv : 0 ≤ goalVal ∧ goalVal ≤ 1 := by
          dsimp only [goalVal]
          split_ifs <;> norm_num
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hcanon_i : canon.getD i false = if isQ then g req else false := by
        have hcfg : cfg = M.replayPrefix x canon i := by
          dsimp only [cfg]
          rw [Turing.MultiTapePTM.replayPrefix, Turing.MultiTapePTM.replayPrefix, List.take_take,
            min_self]
        simpa only [canon, isQ, req, hcfg] using M.getD_oracleReplies g (T n) x i hin
      refine abs_bernoulli_sub_le (acceptProb_nonneg _ _ _) (acceptProb_le_one _ _ _)
        (by positivity) (hprob_bd _) (hprob_bd _) ?_
      cases hisQ : isQ
      · exact Or.inl
          ⟨hbt_ih (by simp only [hcanon_i, hisQ, Bool.false_eq_true, ↓reduceIte, Bool.false_and]),
           hbf_ih (by simp only [hcanon_i, hisQ, Bool.false_eq_true, ↓reduceIte, Bool.false_and])⟩
      · have hreq_lt : req.length < T n + 1 := by
          have : req.length ≤ min i (min i (T n)) := by
            simpa only [req, cfg, List.length_take, hcanon_len] using
              M.length_pendingRequest_replayPrefix_le x (canon.take i) i
          omega
        have hdec := hgs0_dec (encodeQueryWord (T n + 1) req) (length_encodeQueryWord (T n + 1) req)
        refine Or.inr ⟨g req, ?_, ?_⟩
        · cases hgr : g req
          · exact hbf_ih (by simp only [hcanon_i, hisQ, hgr, ↓reduceIte, Bool.true_and])
          · exact hbt_ih (by simp only [hcanon_i, hisQ, hgr, ↓reduceIte, Bool.true_and])
        · by_cases hreqA : req ∈ A
          · have hgt : g req = true := by rw [hg_def, decide_eq_true hreqA]
            have hp_ge := one_sub_le_acceptProb_amplify_codes (r := rAmp) hw0_pos hTn1_le hgs0_wf
              (length_encodeQueryWord (T n + 1) req)
              (hdec.1 ((encodeQueryWord_mem_paddedLang_iff hreq_lt).mpr hreqA))
            have h8 := eight_ninths_pow_le (T n + 3)
            change 1 - (8 / 9) ^ (6 * (T n + 3)) ≤
              measureProb ((Circuit.ofCodes Wq gsq).run
                (inputState Wq (encodeQueryWord (T n + 1) req))) (accepting Wq) at hp_ge
            simp only [hgt, ↓reduceIte]
            linarith
          · have hgf : g req = false := by rw [hg_def, decide_eq_false hreqA]
            have hp_le := acceptProb_amplify_codes_le (r := rAmp) hw0_pos hTn1_le hgs0_wf
              (length_encodeQueryWord (T n + 1) req)
              (hdec.2 (mt (encodeQueryWord_mem_paddedLang_iff hreq_lt).mp hreqA))
            have h8 := eight_ninths_pow_le (T n + 3)
            simp only [hgf, Bool.false_eq_true, ↓reduceIte]
            exact hp_le.trans h8
  have hbase0 : n + T n ≤ base (T n - T n) := Nat.le_add_right _ _
  have h0 := hind (T n) le_rfl (inputState N x)
    (fun j hj => by rw [readBit_inputState (by omega)]) (fun _ hj => by omega)
    (fun _ _ hj => readBit_inputState_of_le (by omega))
    (fun p hp1 _ => readBit_inputState_of_le (by omega))
  have hfull : suffixCodes (T n - T n) = allCodes := by simp [suffixCodes, allCodes]
  rw [hfull] at h0
  have herr_le : (T n : ℝ) * ε ≤ 1 / 3 := by
    have hpow : 3 * T n ≤ 2 ^ (T n + 3) := by
      have : T n < 2 ^ T n := Nat.lt_two_pow_self
      rw [pow_add]
      norm_num
      omega
    dsimp only [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    cast_linarith [hpow]
  have habs := abs_le.mp (h0.trans herr_le)
  exact ⟨fun hxL => by
      rw [show goalVal = 1 from ite_eq_left hxL] at habs
      change 2 / 3 ≤ measureProb (Circuit.eval (Circuit.ofCodes N allCodes)
        (ket (inputState N x))) (accepting N)
      linarith,
    fun hxL => by
      rw [show goalVal = 0 from ite_eq_right hxL] at habs
      change measureProb (Circuit.eval (Circuit.ofCodes N allCodes)
        (ket (inputState N x))) (accepting N) ≤ 1 / 3
      linarith⟩

/-- Polynomial-time uniform Boolean circuit families `(prepC, finC)` and uniform size upper bound
`Gp` for replaying an oracle machine `M` for `T n` steps. -/
private theorem exists_oracleReplay_circuits {k : ℕ} {Control : Type} [Finite Control]
    (M : Turing.MultiTapePTM k Bool Control Unit) {T : ℕ → ℕ}
    (hT_pt : ComputableInPolyTime T encUnary encUnary) :
    ∃ (prepC : (p : ℕ × ℕ) → Circuits.Circuit signature (p.1 + T p.1) (T p.1 + 2))
      (finC : (n : ℕ) → Circuits.Circuit signature (n + T n) 1)
      (Gp : ℕ → ℕ),
      ComputableInPolyTime (fun p => (prepC p).code) (encProd encUnary encUnary) encCode ∧
      (∀ (p : ℕ × ℕ) (x : Fin (p.1 + T p.1) → Bool) (j : Fin (T p.1 + 2)),
        (prepC p).eval interpretation x j =
          (let n := p.1
           let i := p.2
           let xs := (List.ofFn x).take n
           let ans := ((List.ofFn x).drop n).take (T n)
           let cfg := M.replayPrefix xs (ans.take i) i
           encodeQueryWord (T n + 1) (M.pendingRequest cfg) ++
             [(M.pendingQuery cfg).isSome]).getD j.val false) ∧
      ComputableInPolyTime (fun n => (finC n).code) encUnary encCode ∧
      (∀ (n : ℕ) (x : Fin (n + T n) → Bool) (j : Fin 1),
        (finC n).eval interpretation x j =
          [decide (M.replayOutput ((List.ofFn x).take n)
            (((List.ofFn x).drop n).take (T n)) = [true])].getD j.val false) ∧
      ComputableInPolyTime Gp encUnary encUnary ∧
      (∀ n i, i < T n → (prepC (n, i)).code.1.length ≤ Gp n) ∧
      (∀ n, (finC n).code.1.length ≤ Gp n) := by
  have hprep_F : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        let n := p.1.1
        let i := p.1.2
        let x := p.2.take n
        let ans := (p.2.drop n).take (T n)
        let cfg := M.replayPrefix x (ans.take i) i
        encodeQueryWord (T n + 1) (M.pendingRequest cfg) ++ [(M.pendingQuery cfg).isSome])
      (encProd (encProd encUnary encUnary) encBits) encBits := by
    have hargs : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List Bool =>
          ((p.2.take p.1.1, ((p.2.drop p.1.1).take (T p.1.1)).take p.1.2), p.1.2))
        (encProd (encProd encUnary encUnary) encBits) Turing.MultiTapePTM.encReplayArgs := by
      polytime
    have hreq := M.replayPrefix_pendingRequest_pt.comp hargs
    have hisQ := M.replayPrefix_isQuery_pt.comp hargs
    have hpad := computableInPolyTime_encodeQueryWord (by polytime) hreq
    polytime
  obtain ⟨prepC, hprepC_pt, hprepC_sem⟩ := CircuitValue.exists_uniformCircuitFamily
    (enc := encProd encUnary encUnary)
    (n := fun p : ℕ × ℕ => p.1 + T p.1) (m := fun p : ℕ × ℕ => T p.1 + 2)
    (by fun_prop) (by fun_prop) hprep_F
  have hfin_F : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        [decide (M.replayOutput (p.2.take p.1) ((p.2.drop p.1).take (T p.1)) = [true])])
      (encProd encUnary encBits) encBits := by
    have hfin_args : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.2.take p.1, (p.2.drop p.1).take (T p.1)))
        (encProd encUnary encBits) (encProd encBits encBits) := by
      polytime
    have hout := M.computableInPolyTime_replayOutput.comp hfin_args
    polytime
  obtain ⟨finC, hfinC_pt, hfinC_sem⟩ := CircuitValue.exists_uniformCircuitFamily
    (enc := encUnary) (n := fun n => n + T n) (m := fun _ => 1)
    (by fun_prop) (by fun_prop) hfin_F
  obtain ⟨cp, dp, hprep_bd⟩ :=
    (show ComputableInPolyTime (fun p : ℕ × ℕ => (prepC p).code.1.length)
      (encProd encUnary encUnary) encUnary by fun_prop).polyBounded_length.exists_le
  obtain ⟨cf, df, hfin_bd⟩ :=
    (show ComputableInPolyTime (fun n => (finC n).code.1.length)
      encUnary encUnary by fun_prop).polyBounded_length.exists_le
  let Gp : ℕ → ℕ := fun n => cp * (2 * n + T n + 2) ^ dp + cf * (n + 1) ^ df
  refine ⟨prepC, finC, Gp, hprepC_pt, hprepC_sem, hfinC_pt, hfinC_sem, by dsimp only [Gp]; fun_prop,
    fun n i hi => ?_, fun n => ?_⟩
  · have h1 := hprep_bd (n, i)
    simp only [length_encProd, encUnary_apply, List.length_replicate] at h1
    calc (prepC (n, i)).code.1.length
        ≤ cp * (2 * n + 1 + i + 1) ^ dp := h1
      _ ≤ cp * (2 * n + T n + 2) ^ dp :=
          Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp)
      _ ≤ Gp n := Nat.le_add_right _ _
  · exact (by simpa [encUnary_apply] using hfin_bd n : (finC n).code.1.length ≤
      cf * (n + 1) ^ df).trans (Nat.le_add_left _ _)

/-- **Turing closure of `BQP/poly` on bitstrings (`A ∈ BQP/poly → P^A ⊆ BQP/poly`)**:
a deterministic polynomial-time oracle machine making up to `T(n)` adaptive queries to `A` is
simulated by chaining `T(n)` copies of an error-amplified quantum circuit for `paddedLang A`
(error `≤ 2 ^ (-(T(n) + 3))`) interleaved with reversible replay steps. -/
theorem PWithOracle_subset_BQPPoly {A : Set (List Bool)} (hA : A ∈ BQPPoly) :
    PWithOracle A encBits ⊆ BQPPoly := by
  classical
  rintro L ⟨f, ⟨prog, hcert, hprog⟩, hfL⟩
  obtain ⟨k, Control, hfin, M, c, d, hM⟩ := hcert.exists_run_pure_false
  set T : ℕ → ℕ := fun n => c * (n + 1) ^ d
  have hT_pt : ComputableInPolyTime T encUnary encUnary := by dsimp only [T]; fun_prop
  set g : List Bool → Bool := fun w => decide (w ∈ A)
  have hL_iff (x : List Bool) :
      x ∈ L ↔ M.replayOutput x (M.oracleReplies g (T x.length) x) = [true] := by
    have hMx := hM x (languageOracle A)
    simp only [encBits_apply] at hMx
    rw [hfL x, M.replayOutput_oracleReplies,
      show (fun q : Unit × List Bool => [g q.2]) = languageOracle A from funext fun _ => rfl,
      show T x.length = c * (x.length + 1) ^ d from rfl, hMx, hprog x]
    cases f x <;> simp [encBool_apply]
  obtain ⟨prepC, finC, Gp, _, hprepC_sem, _, hfinC_sem, hGp_pt, hprep_le, hfin_le⟩ :=
    exists_oracleReplay_circuits M hT_pt
  obtain ⟨sA, hsA_pb, hpadA⟩ := paddedLang_mem_BQPPoly hA
  have hT_pb : PolynomiallyBounded T := by dsimp only [T]; fun_prop
  have hGp_pb : PolynomiallyBounded Gp := by
    obtain ⟨cg, dg, hbd⟩ := hGp_pt.polyBounded_length.exists_le
    exact PolynomiallyBounded.mono_of_le (g := fun n => cg * (n + 1) ^ dg) (by fun_prop) fun n => by
      simpa [encUnary_apply] using hbd n
  set sAmp : ℕ → ℕ := fun n =>
    12 * (T n + 3) * (T n + 1) + 12 * (T n + 3) * sA (T n + 1) +
      36 * (T n + 3) * (6 * (T n + 3) + 1) + 4
  have hsAmp_pb : PolynomiallyBounded sAmp := by dsimp only [sAmp]; fun_prop
  refine ⟨fun n => T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp n + 2) +
      (n + T n + 3 * Gp n + 1 + 3),
    by fun_prop,
    fun n => pWithOracle_circuit_at_length M A L T Gp sA g (fun _ => rfl) hL_iff prepC
      hprepC_sem finC hfinC_sem hprep_le hfin_le hpadA n⟩

/-- **Encoded Turing closure of `BQP/poly`**: if `A ∈ BQPPolyOn encBits`, then
`PWithOracle A enc ⊆ BQPPolyOn enc` for every encoding `enc`. -/
theorem PWithOracle_subset_BQPPolyOn_of_mem_BQPPolyOn {α : Type} {A : Set (List Bool)}
    (hA : A ∈ BQPPolyOn encBits) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ BQPPolyOn enc := by
  rintro B ⟨f, hf, hBf⟩
  obtain ⟨g, hg, hgf⟩ := hf.exists_bool_extension
  refine ⟨{w | g w = true},
    PWithOracle_subset_BQPPoly (mem_BQPPolyOn_encBits_iff.mp hA) ⟨g, hg, fun _ => Iff.rfl⟩,
    fun a => ?_⟩
  rw [hBf a, ← hgf a]
  rfl

end Cslib.Complexity
