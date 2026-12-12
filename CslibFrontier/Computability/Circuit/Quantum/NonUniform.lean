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
* `Cslib.Complexity.exists_amplified_gateCodes_of_mem_BQPSIZE`: exponential error amplification to
  two-sided error `≤ (2 ^ k)⁻¹` via majority-vote repetition.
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
probability at least `2 / 3` and every `n`-bit non-member with probability at most `1 / 3`. -/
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
  have heq : Quantum.acceptProb w' gs' x = Quantum.acceptProb w gs x := hprob x hx.le
  rw [heq]
  exact hdec x hx

/-- **Exponential error amplification for `BQPSIZE`**: for any error parameter `k : ℕ`, a
`BQPSIZE s` language admits at length `n` a well-formed circuit of size at most
`12 * k * n + 12 * k * s n + 36 * k * (6 * k + 1) + 4` achieving two-sided error at most
`(2 ^ k : ℝ)⁻¹`. -/
theorem exists_amplified_gateCodes_of_mem_BQPSIZE {s : ℕ → ℕ} {L : Language Bool}
    (hL : L ∈ BQPSIZE s) (n k : ℕ) :
    ∃ (w : ℕ) (gs : List GateCode),
      max n 1 ≤ w ∧
      gs.length ≤ 12 * k * n + 12 * k * s n + 36 * k * (6 * k + 1) + 4 ∧
      (∀ g ∈ gs, g.WellFormed w) ∧
      ∀ x : List Bool, x.length = n →
        (x ∈ L → 1 - ((2 : ℝ) ^ k)⁻¹ ≤ Quantum.acceptProb w gs x) ∧
        (x ∉ L → Quantum.acceptProb w gs x ≤ ((2 : ℝ) ^ k)⁻¹) := by
  obtain ⟨w0, gs0, hw0, hlen0, hwf0, hdec0⟩ := hL n
  have hw0_pos : 0 < w0 := lt_of_lt_of_le (by omega) hw0
  have hn_le : n ≤ w0 := le_trans (le_max_left n 1) hw0
  set r := 6 * k
  have hW_ge : max n 1 ≤ Amplify.width w0 (2 * r) r := by
    have : w0 ≤ Amplify.base w0 (2 * r) := Amplify.le_base
    have : Amplify.base w0 (2 * r) < Amplify.width w0 (2 * r) r := Amplify.base_lt_width
    omega
  have hlen : (Amplify.codes n w0 (2 * r) r gs0).length ≤
      12 * k * n + 12 * k * s n + 36 * k * (6 * k + 1) + 4 := by
    rw [Amplify.length_codes]
    have := Nat.mul_le_mul_left (12 * k) hlen0
    have h2r : 2 * r = 12 * k := by dsimp only [r]; omega
    have h3r : 3 * (12 * k) = 36 * k := by omega
    rw [h2r, h3r]
    dsimp only [r]
    omega
  refine ⟨Amplify.width w0 (2 * r) r, Amplify.codes n w0 (2 * r) r gs0, hW_ge, hlen,
    Amplify.wellFormed_codes hw0_pos hn_le hwf0, fun x hx => ⟨fun hxL => ?_, fun hxL => ?_⟩⟩
  · have h1 := one_sub_le_acceptProb_amplify_codes (r := r) hw0_pos hn_le hwf0 hx
      ((hdec0 x hx).1 hxL)
    have h8 := eight_ninths_pow_le k
    linarith
  · exact (acceptProb_amplify_codes_le (r := r) hw0_pos hn_le hwf0 hx
      ((hdec0 x hx).2 hxL)).trans (eight_ninths_pow_le k)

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

private abbrev DisjBlock (base W : ℕ) (gs : List GateCode) : Prop :=
  ∀ g ∈ gs, ∀ q ∈ GateCode.qubits g, q < base ∨ base + W ≤ q

private theorem disjBlock_append {base W : ℕ} {gs₁ gs₂ : List GateCode}
    (h₁ : DisjBlock base W gs₁) (h₂ : DisjBlock base W gs₂) :
    DisjBlock base W (gs₁ ++ gs₂) := fun g hg =>
  (List.mem_append.mp hg).elim (h₁ g) (h₂ g)

private theorem disjBlock_suffix {base W k start : ℕ} {step : ℕ → List GateCode}
    {tail : List GateCode} (hstep : ∀ j, start ≤ j → j < start + k → DisjBlock base W (step j))
    (htail : DisjBlock base W tail) :
    DisjBlock base W (((List.range k).map (· + start)).flatMap step ++ tail) :=
  disjBlock_append (fun g hg => by
    obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.mp hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
    have := List.mem_range.mp hr
    exact hstep _ (by omega) (by omega) g hgj) htail

private theorem qubits_disj_map_shift {gs : List GateCode} {o base W : ℕ} (h : base + W ≤ o) :
    DisjBlock base W (gs.map (shift o)) := by
  intro g hg q hq
  obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
  rw [qubits_shift] at hq
  obtain ⟨q₀, _, rfl⟩ := List.mem_map.mp hq
  omega

private theorem qubits_disj_cnotCopy {k base W : ℕ} {dst src : ℕ → ℕ}
    (hdst : ∀ i < k, dst i < base ∨ base + W ≤ dst i)
    (hsrc : ∀ i < k, src i < base ∨ base + W ≤ src i) :
    DisjBlock base W ((List.range k).map fun i => (false, dst i, [src i])) := by
  intro g hg q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' := List.mem_range.mp hi
  simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hdst i hi'
  · exact hsrc i hi'

private theorem qubits_disj_swapCodes {a base W : ℕ} (h0 : 0 < base)
    (ha : a < base ∨ base + W ≤ a) :
    DisjBlock base W (swapCodes a) := by
  intro g hg q hq
  simp only [swapCodes, swapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;>
    · simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega

private theorem mem_accepting_classicalRun_swapCodes {N a : ℕ} (ha0 : 0 < a) (ha : a < N)
    (X : Fin N → Bool) :
    classicalRun (swapCodes a) X ∈ accepting N ↔ readBit X a = true := by
  rw [mem_accepting (by omega), ← readBit_fin (classicalRun (swapCodes a) X) ⟨0, by omega⟩,
    readBit_classicalRun_swapCodes ha0 ha]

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
      set X0 := classicalRun ((List.range k).flatMap fun r => padMaskStep n (n - 1 - r))
        (inputState N u)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      have hstep := hstep_sem ℓ hℓn X0 (hXfl ℓ (by omega))
      have hother {p : ℕ} (h1 : p ≠ n + ℓ) (h2 : p ≠ 2 * n) :
          readBit (classicalRun (padMaskStep n ℓ) X0) p = readBit X0 p := by
        rw [hstep, ite_eq_right h1, ite_eq_right h2]
      refine ⟨fun i hi => (hother (by omega) (by omega)).trans (hXu i hi),
        fun p hp => (hother (by omega) (by omega)).trans (hXhi p hp),
        fun j hj => (hother (by omega) (by omega)).trans (hXfl j (by omega)), ?_,
        fun j hj1 hj2 => ?_⟩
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
        · exact (hother (by omega) (by omega)).trans (hXdone j (by omega) hj2)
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
  have hoff_step (ℓ : ℕ) : off (ℓ + 1) = off ℓ + W :=
    (congrArg (2 * n + 2 + ·) (Nat.succ_mul ℓ W)).trans (Nat.add_assoc _ _ _).symm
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
  have hsuf0 : suffixCodes 0 = (List.range n).flatMap stepCodes ++ swapCodes outW := by
    simp [suffixCodes]
  have hcopy_cl (ℓ : ℕ) (hℓ : ℓ < n) :
      IsClassical N ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) := by
    have hge := hoff_ge ℓ
    have hend := (hoff_end ℓ hℓ).trans_le (hoff_le (ℓ + 1) hℓ)
    have hw0 : max ℓ 1 ≤ wB ℓ := (hcirc ℓ).1
    exact isClassical_cnotCopy (fun i => off ℓ + i) (fun i => i)
      (fun _ hi => by omega) (fun _ hi => by omega) (fun _ hi => by omega)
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
    simp only [allCodes, hsuf0, List.length_append, hmask, swapCodes, length_swapWireCodes]
    omega
  have hwf_all : ∀ g ∈ allCodes, g.WellFormed N := by
    intro g hg
    dsimp only [allCodes] at hg
    rw [hsuf0] at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_padMaskCodes (by omega) g hg).2
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.mp hg
        have hℓn : ℓ < n := List.mem_range.mp hℓ
        have hend := (hoff_end ℓ hℓn).trans_le (hoff_le (ℓ + 1) hℓn)
        have hw0 : max ℓ 1 ≤ wB ℓ := (hcirc ℓ).1
        have hge0 := hoff_ge ℓ
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact (hcopy_cl ℓ hℓn g hg).2
          · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
            exact ((hcirc ℓ).2.2.2.1 g₀ hg₀).shift (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact wellFormed_cnot hend (by omega) (by omega)
          · exact wellFormed_toffoli (by omega) (by omega) hend (by omega) (by omega) (by omega)
      · exact (isClassical_swapCodes (by omega) (by omega) g hg).2
  refine ⟨N, allCodes, by omega, hlen_all, hwf_all, fun u hu => ?_⟩
  have hsuf_disj (ℓ : ℕ) (hℓn : ℓ < n) :
      DisjBlock (off ℓ) (wB ℓ) ((false, outW, [n + ℓ, off ℓ + wB ℓ]) :: suffixCodes (ℓ + 1)) := by
    have hbw := hoff_end ℓ hℓn
    have hgeℓ := hoff_ge ℓ
    intro g hg q hq
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    · refine disjBlock_suffix (fun j hj1 hj2 => ?_)
        (qubits_disj_swapCodes (by omega) (Or.inl (by omega))) g hg q hq
      have hle : off (ℓ + 1) ≤ off j :=
        Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) _
      exact disjBlock_append
        (disjBlock_append
          (qubits_disj_cnotCopy (fun _ _ => Or.inr (by omega)) (fun _ hi => Or.inl (by omega)))
          (qubits_disj_map_shift (by omega)))
        fun g hg q hq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;>
            · simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
              omega
  let target (k : ℕ) (outBit : Bool) : ℝ :=
    match decodeQueryWord u with
    | none => if outBit then 1 else 0
    | some w =>
      if k ≤ w.length then Quantum.acceptProb (wB w.length) (gB w.length) w
      else if outBit then 1 else 0
  have hmain : ∀ (m : ℕ) (hm : m ≤ n) (X : Fin N → Bool),
      (∀ i < n, readBit X i = u.getD i false) →
      (∀ ℓ < n, readBit X (n + ℓ) = decide ((decodeQueryWord u).map List.length = some ℓ)) →
      (∀ w, decodeQueryWord u = some w → n - m ≤ w.length → readBit X outW = false) →
      (∀ p, off (n - m) ≤ p → p < N → readBit X p = false) →
      measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (n - m))) (ket X)) (accepting N) =
        target (n - m) (readBit X outW) := by
    intro m
    induction m with
    | zero =>
      intro _ X _ _ _ _
      rw [show suffixCodes (n - 0) = swapCodes outW by simp [suffixCodes],
        Circuit.eval_ofCodes_ket (isClassical_swapCodes (by omega) (by omega)), measureProb_ket,
        if_congr (mem_accepting_classicalRun_swapCodes (by omega) (by omega) X) rfl rfl]
      dsimp only [target]
      cases hdec : decodeQueryWord u with
      | none => rfl
      | some w =>
        have := (decodeQueryWord_some_spec hdec).1
        simp only [Nat.sub_zero, show ¬n ≤ w.length by omega, ↓reduceIte]
    | succ m ih =>
      intro hm X hXu hXfl hXout hXhi
      set ℓ := n - (m + 1)
      have hℓn : ℓ < n := by omega
      have hsucc : n - m = ℓ + 1 := by omega
      have hbw := hoff_end ℓ hℓn
      have hgeℓ := hoff_ge ℓ
      have hwℓ : max ℓ 1 ≤ wB ℓ := (hcirc ℓ).1
      have hend : off ℓ + wB ℓ < N := hbw.trans_le (hoff_le (ℓ + 1) hℓn)
      let copyℓ : List GateCode := (List.range ℓ).map fun i => (false, off ℓ + i, [i])
      have hsplit : suffixCodes ℓ = copyℓ ++ ((gB ℓ).map (shift (off ℓ)) ++
          (false, off ℓ + wB ℓ, [off ℓ]) ::
          (false, outW, [n + ℓ, off ℓ + wB ℓ]) :: suffixCodes (ℓ + 1)) := by
        simp only [suffixCodes, show n - ℓ = m + 1 by omega, show n - (ℓ + 1) = m by omega,
          range_map_add_cons, List.flatMap_cons, stepCodes, copyℓ, List.append_assoc,
          List.cons_append, List.nil_append]
      rw [hsplit, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.eval_ofCodes_ket (hcopy_cl ℓ hℓn)]
      set X1 := classicalRun copyℓ X
      have hcopy := readBit_classicalRun_cnotCopy (m := N) (k := ℓ) (fun i => off ℓ + i)
        (fun i => i) (fun _ hi => by omega) (fun _ _ _ _ h => by omega)
        (fun _ _ _ hi => by omega) X
      have hX1_off (p : ℕ) (hp : p < off ℓ ∨ off ℓ + ℓ ≤ p) : readBit X1 p = readBit X p :=
        hcopy.2 p fun i hi => by omega
      have hX1_raw : X1 ⟨off ℓ + wB ℓ, hend⟩ = false := by
        rw [← readBit_of_lt X1 hend, hX1_off _ (Or.inr (by omega)), hXhi _ (by omega) hend]
      rw [measureProb_disjoint_oracle_step (lt_of_lt_of_le (by omega) hwℓ)
        (by omega) hend.le hend (hcirc ℓ).2.2.2.1 (hsuf_disj ℓ hℓn) X1 hX1_raw]
      have hX1_in : X1 ∘ blockEmb (off ℓ) hend.le = inputState (wB ℓ) (u.take ℓ) :=
        comp_blockEmb_eq_inputState hend.le (by rw [List.length_take, hu]; omega) fun r hr => by
          by_cases hrℓ : r < ℓ
          · rw [hcopy.1 r hrℓ, hXhi _ (by omega) (by omega), Bool.false_xor, hXu r (by omega),
              List.getD_eq_getElem (u.take ℓ) false (by rw [List.length_take, hu]; omega),
              List.getElem_take, List.getD_eq_getElem u false (by omega)]
          · rw [hX1_off _ (Or.inr (by omega)), hXhi _ (by omega) (by omega),
              List.getD_eq_default _ _ (by rw [List.length_take, hu]; omega)]
      have hstep_ih (b : Bool) :
          measureProb (Circuit.eval (Circuit.ofCodes N
              ((false, outW, [n + ℓ, off ℓ + wB ℓ]) :: suffixCodes (ℓ + 1)))
              (ket (if b then Function.update X1 ⟨off ℓ + wB ℓ, hend⟩ true else X1)))
              (accepting N) =
            target (ℓ + 1)
              (readBit X outW ^^ (decide ((decodeQueryWord u).map List.length = some ℓ) && b)) := by
        obtain ⟨heval, hYout, hYother⟩ := toffoli_branch_step outW (n + ℓ) (by omega) (by omega)
          hend (by omega) (by omega) (by omega) (suffixCodes (ℓ + 1)) X1 hX1_raw b
        rw [hX1_off outW (Or.inl (by omega)), hX1_off (n + ℓ) (Or.inl (by omega)),
          hXfl ℓ hℓn] at hYout
        rw [heval, ← hYout, ← hsucc]
        exact ih (by omega) _
          (fun i hi => (hYother i (by omega) (by omega)).trans
            ((hX1_off i (Or.inl (by omega))).trans (hXu i hi)))
          (fun j hj => (hYother (n + j) (by omega) (by omega)).trans
            ((hX1_off (n + j) (Or.inl (by omega))).trans (hXfl j hj)))
          (fun w hw hle => by
            rw [hYout, hXout w hw (by omega), hw]
            simp [show w.length ≠ ℓ by omega])
          (fun p hp1 hp2 => by
            rw [hsucc] at hp1
            have := hoff_step ℓ
            exact (hYother p (by omega) (by omega)).trans
              ((hX1_off p (Or.inr (by omega))).trans (hXhi p (by omega) hp2)))
      have hT := hstep_ih true
      have hF := hstep_ih false
      simp only [↓reduceIte, Bool.false_eq_true] at hT hF
      rw [hX1_in, hT, hF]
      dsimp only [target]
      cases hdec : decodeQueryWord u with
      | none =>
        simp only [Option.map_none, reduceCtorEq, decide_false, Bool.false_and, Bool.xor_false]
        ring
      | some w =>
        by_cases hℓw : ℓ = w.length
        · have htake : u.take w.length = w := (decodeQueryWord_some_spec hdec).2.1
          have hout0 : readBit X outW = false := hXout w hdec (by omega)
          rw [hℓw]
          simp only [htake, le_rfl, show ¬w.length + 1 ≤ w.length by omega, hout0, ↓reduceIte,
            Option.map_some, Bool.false_xor, decide_true, Bool.true_and, Bool.and_false,
            Bool.false_eq_true, mul_one, mul_zero, add_zero, Quantum.acceptProb]
        · simp only [Option.map_some, Option.some.injEq, show w.length ≠ ℓ by omega, decide_false,
            Bool.false_and, Bool.xor_false, show (ℓ ≤ w.length) ↔ (ℓ + 1 ≤ w.length) by omega]
          ring
  obtain ⟨hYu, hYhi, hYfl⟩ := readBit_classicalRun_padMaskCodes (N := N) (by omega) hu
  have h0 := hmain n le_rfl (classicalRun (padMaskCodes n) (inputState N u)) hYu hYfl
    (fun _ _ _ => hYhi outW (by omega))
    (fun p hp _ => hYhi p (Nat.le_of_succ_le ((hoff_ge _).trans hp)))
  rw [Nat.sub_self, hYhi outW (by omega)] at h0
  rw [Quantum.acceptProb, Circuit.run, show allCodes = padMaskCodes n ++ suffixCodes 0 from rfl,
    Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Circuit.eval_ofCodes_ket (isClassical_padMaskCodes (by omega)), h0]
  dsimp only [target]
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
    DisjBlock base W (evalRevCodes M outWires ws code) :=
  disjBlock_append
    (disjBlock_append
      (qubits_disj_cnotCopy (fun _ _ => Or.inr (by omega)) (fun _ hi => Or.inl (by omega)))
      (qubits_disj_map_shift hws))
    (qubits_disj_cnotCopy
      (fun j hj => Or.inr (hout _ (List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj)))
      (fun _ _ => Or.inr (by omega)))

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
  have hX1 (p : ℕ) : readBit X1 p =
      if ws ≤ p ∧ p < ws + M then readBit X (p - ws) else readBit X p := by
    split_ifs with hp
    · have h := hcopyIn.1 (p - ws) (by omega)
      have hXp : readBit X p = false := by
        simpa [show ws + (p - ws) = p by omega] using hXws (p - ws) (by omega)
      rw [show ws + (p - ws) = p by omega, hXp, Bool.false_xor] at h
      exact h
    · exact hcopyIn.2 p fun i hi => by omega
  let w : List Bool := List.ofFn fun i : Fin M => readBit X i.val
  have hX1_blk (p : ℕ) (hp1 : ws ≤ p) (hp2 : p < ws + (M + C.code.1.length + 1)) :
      readBit X1 p = w.getD (p - ws) false := by
    rw [hX1]
    by_cases hpm : p < ws + M
    · rw [ite_eq_left ⟨hp1, hpm⟩, List.getD_eq_getElem w false (by simp [w]; omega),
        List.getElem_ofFn]
    · rw [ite_eq_right (by omega),
        show readBit X p = false by
          simpa [show ws + (p - ws) = p by omega] using hXws (p - ws) (by omega),
        List.getD_eq_default w false (by simp [w]; omega)]
  obtain ⟨hX2_out, hX2_fin⟩ :=
    Reversible.readBit_shiftedCodes_outQubit C (by omega) (by simp [w]) hX1_blk
  set X2 := classicalRun ((Reversible.codes M z C.code.1).map (shift ws)) X1
  have hX2_ext (p : ℕ) (hp : p < ws ∨ ws + M + C.code.1.length < p) :
      readBit X2 p = readBit X p := by
    rw [hX2_out p (by dsimp only [z]; omega), hX1, ite_eq_right (by omega)]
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
    rw [hcopyOut.1 j.val (by omega), hX2_ext _ (hout _ hmj).2, hXout _ hmj, Bool.false_xor,
      hX2_fin j]
    congr 1
    funext i
    simp [w]
  · rw [hcopyOut.2 p fun j hj heq => hp_out (heq ▸ hmem hj), hX2_ext p hp_ws]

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
  rw [classicalRun_append, mem_accepting_classicalRun_swapCodes (by omega) hout_N]
  exact iff_of_eq (congrArg (· = true) (hrev.1 0))

/-! #### Oracle-replay simulation for `P^{BQP/poly} ⊆ BQP/poly` -/

/-- Single-step Bernoulli error accumulation for a query step with target reply bit `b`. -/
private theorem abs_bernoulli_sub_le {p At Af target ε : ℝ} {m : ℕ} (b : Bool)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hAt0 : 0 ≤ At) (hAt1 : At ≤ 1) (hAf0 : 0 ≤ Af) (hAf1 : Af ≤ 1)
    (ht0 : 0 ≤ target) (ht1 : target ≤ 1)
    (hgood : (if b then |At - target| else |Af - target|) ≤ (m : ℝ) * ε)
    (herr : (if b then 1 - p else p) ≤ ε) :
    |p * At + (1 - p) * Af - target| ≤ ((m + 1 : ℕ) : ℝ) * ε := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have htri : |p * At + (1 - p) * Af - target| ≤
      p * |At - target| + (1 - p) * |Af - target| := by
    calc |p * At + (1 - p) * Af - target|
        = |p * (At - target) + (1 - p) * (Af - target)| := by ring_nf
      _ ≤ |p * (At - target)| + |(1 - p) * (Af - target)| := abs_add_le _ _
      _ = p * |At - target| + (1 - p) * |Af - target| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg h1p]
  have hAt_bd : |At - target| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hAf_bd : |Af - target| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgood herr
    have h1 := mul_le_mul herr hAt_bd (abs_nonneg _) hε
    have h2 := mul_le_mul (by linarith : 1 - p ≤ 1) hgood (abs_nonneg _) zero_le_one
    cast_linarith [htri, h1, h2]
  · simp only [↓reduceIte] at hgood herr
    have h1 := mul_le_mul hp1 hgood (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul herr hAf_bd (abs_nonneg _) hε
    cast_linarith [htri, h1, h2]

/-- Per-step query preparation function for replaying `M` on `x ++ ans`: returns the
`10*`-delimited query word when `M` is at a query state, or all-`false` otherwise. -/
private def replayStepFn {k : ℕ} {Control : Type} (M : Turing.MultiTapePTM k Bool Control Unit)
    (T : ℕ → ℕ) : (ℕ × ℕ) × List Bool → List Bool := fun ⟨⟨n, i⟩, w⟩ =>
  let cfg := M.replayPrefix (w.take n) (((w.drop n).take (T n)).take i) i
  if (M.pendingQuery cfg).isSome then encodeQueryWord (T n + 1) (M.pendingRequest cfg)
  else List.replicate (T n + 1) false

/-- Final acceptance output function for replaying `M` on `x ++ ans`. -/
private def replayFinFn {k : ℕ} {Control : Type} (M : Turing.MultiTapePTM k Bool Control Unit)
    (T : ℕ → ℕ) : ℕ × List Bool → List Bool := fun ⟨n, w⟩ =>
  [decide (M.replayOutput (w.take n) ((w.drop n).take (T n)) = [true])]

/-- Per-length quantum circuit construction simulating a deterministic polynomial-time oracle
machine `M` making at most `T n` queries against `A`. -/
private theorem pWithOracle_circuit_at_length {k : ℕ} {Control : Type}
    (M : Turing.MultiTapePTM k Bool Control Unit) (A L : Set (List Bool))
    (T Gp sA : ℕ → ℕ)
    (g : List Bool → Bool) (hg_def : ∀ w, g w = @decide (w ∈ A) (Classical.propDecidable _))
    (hL_iff : ∀ x : List Bool,
      x ∈ L ↔ M.replayOutput x (M.oracleReplies g (T x.length) x) = [true])
    (prepC : (p : ℕ × ℕ) → Circuits.Circuit signature (p.1 + T p.1) (T p.1 + 1))
    (hprepC_sem : ∀ (p : ℕ × ℕ) (x : Fin (p.1 + T p.1) → Bool) (j : Fin (T p.1 + 1)),
      (prepC p).eval interpretation x j = (replayStepFn M T (p, List.ofFn x)).getD j.val false)
    (finC : (n : ℕ) → Circuits.Circuit signature (n + T n) 1)
    (hfinC_sem : ∀ (n : ℕ) (x : Fin (n + T n) → Bool) (j : Fin 1),
      (finC n).eval interpretation x j = (replayFinFn M T (n, List.ofFn x)).getD j.val false)
    (hprep_le : ∀ n i, i < T n → (prepC (n, i)).code.1.length ≤ Gp n)
    (hfin_le : ∀ n, (finC n).code.1.length ≤ Gp n)
    (hpadA : paddedLang A ∈ BQPSIZE sA) (n : ℕ) :
    let sAmp := 12 * (T n + 3) * (T n + 1) + 12 * (T n + 3) * sA (T n + 1) +
      36 * (T n + 3) * (6 * (T n + 3) + 1) + 4
    ∃ (N : ℕ) (allCodes : List GateCode),
      max n 1 ≤ N ∧
      allCodes.length ≤ T n * ((n + T n + 3 * Gp n + (T n + 1)) + sAmp + 1) +
        (n + T n + 3 * Gp n + 1 + 3) ∧
      (∀ g ∈ allCodes, g.WellFormed N) ∧
      ∀ x : List Bool, x.length = n →
        (x ∈ L → 2 / 3 ≤ Quantum.acceptProb N allCodes x) ∧
        (x ∉ L → Quantum.acceptProb N allCodes x ≤ 1 / 3) := by
  classical
  dsimp only
  set sAmp := 12 * (T n + 3) * (T n + 1) + 12 * (T n + 3) * sA (T n + 1) +
    36 * (T n + 3) * (6 * (T n + 3) + 1) + 4
  obtain ⟨Wq, gsq, hWq_lo, hgsq_le, hgsq_wf, hgsq_dec⟩ :=
    exists_amplified_gateCodes_of_mem_BQPSIZE hpadA (T n + 1) (T n + 3)
  have hWq_ge : T n + 1 ≤ Wq := le_trans (le_max_left _ _) hWq_lo
  set Wp := n + T n + Gp n + 1
  set Sstep := Wp + Wq
  let base (i : ℕ) : ℕ := n + T n + i * Sstep
  set finBase : ℕ := n + T n + T n * Sstep
  set finOut : ℕ := finBase + Wp
  set N : ℕ := finOut + 1
  have hbase_step (i : ℕ) : base (i + 1) = base i + Sstep :=
    (congrArg (n + T n + ·) (Nat.succ_mul i Sstep)).trans (Nat.add_assoc _ _ _).symm
  have hbase_le (i : ℕ) (hi : i ≤ T n) : base i ≤ finBase :=
    Nat.add_le_add_left (Nat.mul_le_mul_right Sstep hi) _
  let outL (i : ℕ) : List ℕ := (List.range (T n + 1)).map (· + (base i + Wp))
  let stepPrep (i : ℕ) : List GateCode :=
    evalRevCodes (n + T n) (outL i) (base i) (prepC (n, i)).code
  let stepCodes (i : ℕ) : List GateCode :=
    stepPrep i ++ gsq.map (shift (base i + Wp)) ++ [(false, n + i, [base i + Wp])]
  let finCodes : List GateCode :=
    evalRevCodes (n + T n) [finOut] finBase (finC n).code ++ swapCodes finOut
  let suffixCodes (i : ℕ) : List GateCode :=
    ((List.range (T n - i)).map (· + i)).flatMap stepCodes ++ finCodes
  let allCodes : List GateCode := (List.range (T n)).flatMap stepCodes ++ finCodes
  have houtL_mem (i : ℕ) {a : ℕ} (ha : a ∈ outL i) :
      base i + Wp ≤ a ∧ a < base i + Wp + (T n + 1) := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hr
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
      · rw [List.mem_singleton.mp hg]
        exact wellFormed_cnot (by omega) (by omega) (by omega)
    · have := hfin_le n
      exact (IsClassical.append.mpr
        ⟨isClassical_evalRevCodes [finOut] finBase (finC n).code (Nat.le_add_right _ _)
          (by omega) (fun a ha => by
            rw [List.mem_singleton.mp ha]
            exact ⟨by omega, Or.inr (by omega)⟩),
         isClassical_swapCodes (by omega) (by omega)⟩ g hg).2
  have hlen_all : allCodes.length ≤
      T n * ((n + T n + 3 * Gp n + (T n + 1)) + sAmp + 1) + (n + T n + 3 * Gp n + 1 + 3) := by
    have hflat := length_flatMap_range_le (T n) ((n + T n + 3 * Gp n + (T n + 1)) + sAmp + 1)
      stepCodes fun i hi => by
        have h1 := length_evalRevCodes_le (n + T n) (outL i) (base i) (prepC (n, i)).code
        have := hprep_le n i hi
        simp only [stepCodes, stepPrep, outL, List.length_append, List.length_map,
          List.length_range, List.length_singleton] at h1 ⊢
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
      DisjBlock (base i + Wp) Wq (suffixCodes (i + 1)) := by
    have hbi_ge : n + T n ≤ base i := Nat.le_add_right _ _
    have hbi1 : base i + Sstep ≤ finBase := hbase_step i ▸ hbase_le (i + 1) hi
    refine disjBlock_suffix (fun j hj1 hj2 => ?_) (disjBlock_append
      (qubits_disj_evalRevCodes (by omega) (by omega) (List.forall_mem_singleton.mpr (by omega)))
      (qubits_disj_swapCodes (by omega) (Or.inr (by omega))))
    have hlt : base i + Wp + Wq ≤ base j := by
      have := hbase_step i
      have : base (i + 1) ≤ base j :=
        Nat.add_le_add_left (Nat.mul_le_mul_right Sstep (by omega)) _
      omega
    exact disjBlock_append (disjBlock_append
      (qubits_disj_evalRevCodes (by omega) hlt fun a ha => le_trans (by omega) (houtL_mem j ha).1)
      (qubits_disj_map_shift (by omega))) fun g hg q hq => by
        rw [List.mem_singleton.mp hg] at hq
        simp only [GateCode.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
        omega
  have hind : ∀ (m : ℕ) (hm : m ≤ T n) (X : Fin N → Bool),
      List.ofFn (fun a : Fin (n + T n) => readBit X a.val) =
        x ++ (canon.take (T n - m) ++ List.replicate m false) →
      (∀ p, base (T n - m) ≤ p → p < N → readBit X p = false) →
      |measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (T n - m))) (ket X))
          (accepting N) - goalVal| ≤ (m : ℝ) * ε := by
    intro m
    induction m with
    | zero =>
      intro _ X hX_low hXbase
      have := hfin_le n
      rw [show suffixCodes (T n - 0) = finCodes by simp [suffixCodes],
        eval_evalRevCodes_swap (finC n) (Nat.le_add_right _ _) (by omega) (by omega) X
          (fun p hp1 hp2 => hXbase p (by simpa [base, finBase] using hp1) hp2),
        hfinC_sem n _ 0, hX_low]
      simp only [replayFinFn, Nat.sub_zero, List.replicate_zero, List.append_nil,
        List.take_of_length_le hcanon_len.le, List.take_left' hx, List.drop_left' hx,
        hL_iff x, hx, show ((0 : Fin 1) : ℕ) = 0 from rfl, List.getD_cons_zero,
        decide_eq_true_eq, canon, goalVal]
      split_ifs <;> simp
    | succ m ih =>
      intro hm X hX_low hXbase
      set i := T n - (m + 1)
      have hin : i < T n := by omega
      have hsucc : T n - m = i + 1 := by omega
      have htk : (canon.take i).length = i := by
        rw [List.length_take, hcanon_len, min_eq_left hin.le]
      have hbi_ge : n + T n ≤ base i := Nat.le_add_right _ _
      have hbi1 : base i + Sstep ≤ finBase := hbase_step i ▸ hbase_le (i + 1) hin
      have hgp := hprep_le n i hin
      have hsplit : suffixCodes i = stepPrep i ++ (gsq.map (shift (base i + Wp)) ++
          (false, n + i, [base i + Wp]) :: suffixCodes (i + 1)) := by
        simp only [suffixCodes, show T n - i = m + 1 by omega, show T n - (i + 1) = m by omega,
          range_map_add_cons, List.flatMap_cons, stepCodes, List.append_assoc, List.cons_append,
          List.nil_append]
      rw [hsplit, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.eval_ofCodes_ket (hprep_cl i hin)]
      set X1 := classicalRun (stepPrep i) X
      have hrev := readBit_classicalRun_evalRevCodes (M := n + T n) (ws := base i)
        (prepC (n, i)) (outL i) (by simp [outL])
        (List.nodup_range.map fun _ _ h => Nat.add_right_cancel h) hbi_ge (by omega)
        (fun a ha => ⟨lt_of_lt_of_le (houtL_mem i ha).2 (by omega),
          Or.inr (lt_of_lt_of_le (by omega) (houtL_mem i ha).1)⟩) X
        (fun r hr => hXbase _ (by omega) (by omega))
        (fun a ha => hXbase a (le_trans (by omega) (houtL_mem i ha).1)
          (lt_of_lt_of_le (houtL_mem i ha).2 (by omega)))
      set cfg := M.replayPrefix x (canon.take i) i
      set qWord : List Bool :=
        if (M.pendingQuery cfg).isSome then encodeQueryWord (T n + 1) (M.pendingRequest cfg)
        else List.replicate (T n + 1) false
      have hqWord_len : qWord.length = T n + 1 := by
        dsimp only [qWord]
        split_ifs <;> simp [length_encodeQueryWord]
      have hX1_off (p : ℕ) (hp : p < base i ∨ base i + Wp + (T n + 1) ≤ p) :
          readBit X1 p = readBit X p :=
        hrev.2 p (fun hmem =>
          hp.elim (not_lt.mpr (le_trans (by omega) (houtL_mem i hmem).1))
            (not_le.mpr (houtL_mem i hmem).2)) (by omega)
      have hni_lt : n + i < N := by omega
      have hX1_ni : X1 ⟨n + i, hni_lt⟩ = false := by
        have h := congrArg (fun l => l.getD (n + i) false) hX_low
        have hlen2 : n + i < (x ++ (canon.take i ++ List.replicate (m + 1) false)).length := by
          simp only [List.length_append, List.length_replicate, hx, htk]
          omega
        rw [List.getD_eq_getElem _ _ (List.length_ofFn.symm ▸ (by omega)), List.getElem_ofFn,
          List.getD_eq_getElem _ _ hlen2,
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at h
        rw [← readBit_of_lt X1 hni_lt, hX1_off _ (Or.inl (by omega))]
        simpa [hx, htk] using h
      have hqOff_end : base i + Wp + Wq ≤ N := by omega
      rw [measureProb_disjoint_oracle_step (by omega) (by omega) hqOff_end hni_lt hgsq_wf
        (hrest_disj i hin) X1 hX1_ni]
      have hX1_qIn : X1 ∘ blockEmb (base i + Wp) hqOff_end = inputState Wq qWord :=
        comp_blockEmb_eq_inputState hqOff_end (by omega) fun r hr => by
          by_cases hr1 : r < T n + 1
          · have h := hrev.1 ⟨r, hr1⟩
            have hlen_c : (canon.take i ++ List.replicate (m + 1) false).length ≤ T n := by
              rw [List.length_append, List.length_replicate, htk]
              omega
            rw [List.getD_eq_getElem _ _ (by simp [outL, hr1]),
              show (outL i)[r]'(by simp [outL, hr1]) = base i + Wp + r by simp [outL, Nat.add_comm],
              hprepC_sem (n, i) _ ⟨r, hr1⟩, hX_low] at h
            simpa only [replayStepFn, List.take_left' hx, List.drop_left' hx,
              List.take_of_length_le hlen_c,
              List.take_append_of_le_length (by omega : i ≤ (canon.take i).length),
              List.take_take, min_self, cfg, qWord] using h
          · rw [hX1_off _ (Or.inr (by omega)), hXbase _ (by omega) (by omega),
              List.getD_eq_default _ _ (by omega)]
      rw [hX1_qIn]
      have hmem_iff : qWord ∈ paddedLang A ↔ canon.getD i false = true := by
        have hcfg : cfg = M.replayPrefix x canon i := by
          simp only [cfg, Turing.MultiTapePTM.replayPrefix, List.take_take, min_self]
        rw [show canon.getD i false =
            if (M.pendingQuery cfg).isSome then g (M.pendingRequest cfg) else false by
          simpa only [canon, hcfg] using M.getD_oracleReplies g (T n) x i hin]
        dsimp only [qWord]
        cases (M.pendingQuery cfg).isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun ⟨_, _, hd⟩ => by simp at hd, False.elim⟩
        · have hreq_lt : (M.pendingRequest cfg).length < T n + 1 := by
            have hle : (M.pendingRequest cfg).length ≤ i :=
              (M.length_pendingRequest_replayPrefix_le x (canon.take i) i).trans (min_le_left _ _)
            omega
          simp only [↓reduceIte, hg_def, decide_eq_true_eq]
          exact encodeQueryWord_mem_paddedLang_iff (A := A) hreq_lt
      set b := canon.getD i false
      set Yb := Function.update X1 ⟨n + i, hni_lt⟩ b
      have hYb_low : List.ofFn (fun a : Fin (n + T n) => readBit Yb a.val) =
          x ++ (canon.take (i + 1) ++ List.replicate m false) := by
        have hset : (x ++ (canon.take i ++ List.replicate (m + 1) false)).set (n + i) b =
            x ++ (canon.take (i + 1) ++ List.replicate m false) := by
          rw [List.set_append_right _ _ (by omega), show n + i - x.length = i by omega,
            List.set_append_right _ _ (by omega), show i - (canon.take i).length = 0 by omega,
            List.replicate_succ, List.set_cons_zero,
            List.take_succ_eq_append_getElem (by omega : i < canon.length),
            List.append_assoc, List.singleton_append,
            show b = canon[i]'(by omega) from List.getD_eq_getElem canon false (by omega)]
        rw [← hset, ← hX_low]
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        have hj' : j < n + T n := by simpa only [List.length_ofFn] using hj
        rw [List.getElem_ofFn, List.getElem_set, readBit_update]
        by_cases hjeq : j = n + i
        · simp [hjeq]
        · rw [ite_eq_right hjeq, ite_eq_right (Ne.symm hjeq), hX1_off j (Or.inl (by omega)),
            List.getElem_ofFn]
      have hgood := ih (by omega) Yb (hsucc ▸ hYb_low) fun p hp1 hp2 => by
        rw [hsucc, hbase_step] at hp1
        rw [readBit_update, Fin.val_mk, ite_eq_right (by omega), hX1_off _ (Or.inr (by omega)),
          hXbase p (by omega) hp2]
      rw [hsucc] at hgood
      have hmp_le (Y : Fin N → Bool) :
          measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1))) (ket Y))
            (accepting N) ≤ 1 :=
        (measureProb_le_measureProb_univ _ _).trans_eq (by
          rw [measureProb_univ, LinearIsometryEquiv.norm_map, norm_ket, one_pow])
      have hgv : 0 ≤ goalVal ∧ goalVal ≤ 1 := by
        dsimp only [goalVal]
        split_ifs <;> norm_num
      have hupd_f : Function.update X1 ⟨n + i, hni_lt⟩ false = X1 :=
        Function.update_eq_self_iff.mpr hX1_ni.symm
      refine abs_bernoulli_sub_le b (acceptProb_nonneg _ _ _) (acceptProb_le_one _ _ _)
        (by positivity) (measureProb_nonneg _ _) (hmp_le _) (measureProb_nonneg _ _) (hmp_le _)
        hgv.1 hgv.2 ?_ ?_
      · cases hb : b
        · simpa [Yb, hb, hupd_f] using hgood
        · simpa [Yb, hb] using hgood
      have hdec := hgsq_dec qWord hqWord_len
      cases hb : b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hdec.2 fun h => Bool.false_ne_true (hb.symm.trans (hmem_iff.mp h))
      · simp only [↓reduceIte]
        have h1 := hdec.1 (hmem_iff.mpr hb)
        change 1 - ε ≤ measureProb ((Circuit.ofCodes Wq gsq).run (inputState Wq qWord))
          (accepting Wq) at h1
        linarith
  have hbase0 : n + T n ≤ base (T n - T n) := Nat.le_add_right _ _
  have h0 := hind (T n) le_rfl (inputState N x) (by
    rw [show (fun a : Fin (n + T n) => readBit (inputState N x) a.val) = inputState (n + T n) x from
      funext fun a => readBit_inputState (by omega) a.val, ofFn_inputState (by omega)]
    simp only [hx, Nat.add_sub_cancel_left, Nat.sub_self, List.take_zero, List.nil_append])
    fun p hp1 _ => readBit_inputState_of_le (by omega)
  rw [show suffixCodes (T n - T n) = allCodes by simp [suffixCodes, allCodes]] at h0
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
  refine ⟨fun hxL => ?_, fun hxL => ?_⟩
  · rw [show goalVal = 1 from ite_eq_left hxL] at habs
    unfold Quantum.acceptProb Circuit.run
    linarith
  · rw [show goalVal = 0 from ite_eq_right hxL] at habs
    unfold Quantum.acceptProb Circuit.run
    linarith

/-- Polynomial-time uniform Boolean circuit families `(prepC, finC)` and uniform size upper bound
`Gp` for replaying an oracle machine `M` for `T n` steps. -/
private theorem exists_oracleReplay_circuits {k : ℕ} {Control : Type} [Finite Control]
    (M : Turing.MultiTapePTM k Bool Control Unit) {T : ℕ → ℕ}
    (hT_pt : ComputableInPolyTime T encUnary encUnary) :
    ∃ (prepC : (p : ℕ × ℕ) → Circuits.Circuit signature (p.1 + T p.1) (T p.1 + 1))
      (finC : (n : ℕ) → Circuits.Circuit signature (n + T n) 1)
      (Gp : ℕ → ℕ),
      ComputableInPolyTime (fun p => (prepC p).code) (encProd encUnary encUnary) encCode ∧
      (∀ (p : ℕ × ℕ) (x : Fin (p.1 + T p.1) → Bool) (j : Fin (T p.1 + 1)),
        (prepC p).eval interpretation x j = (replayStepFn M T (p, List.ofFn x)).getD j.val false) ∧
      ComputableInPolyTime (fun n => (finC n).code) encUnary encCode ∧
      (∀ (n : ℕ) (x : Fin (n + T n) → Bool) (j : Fin 1),
        (finC n).eval interpretation x j = (replayFinFn M T (n, List.ofFn x)).getD j.val false) ∧
      ComputableInPolyTime Gp encUnary encUnary ∧
      (∀ n i, i < T n → (prepC (n, i)).code.1.length ≤ Gp n) ∧
      (∀ n, (finC n).code.1.length ≤ Gp n) := by
  have hprep_F : ComputableInPolyTime (replayStepFn M T)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
    have _ := M.replayPrefix_pendingRequest_pt
    have _ := M.replayPrefix_isQuery_pt
    have _ := @computableInPolyTime_encodeQueryWord
    polytime [replayStepFn]
  obtain ⟨prepC, hprepC_pt, hprepC_sem⟩ := CircuitValue.exists_uniformCircuitFamily
    (enc := encProd encUnary encUnary)
    (n := fun p : ℕ × ℕ => p.1 + T p.1) (m := fun p : ℕ × ℕ => T p.1 + 1)
    (by fun_prop) (by fun_prop) hprep_F
  have hfin_F : ComputableInPolyTime (replayFinFn M T) (encProd encUnary encBits) encBits := by
    have _ := M.computableInPolyTime_replayOutput
    polytime [replayFinFn]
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
  refine ⟨fun n => T n * ((n + T n + 3 * Gp n + (T n + 1)) + sAmp n + 1) +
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
