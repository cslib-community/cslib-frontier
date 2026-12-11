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
public import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

import CslibFrontier.Computability.Circuit.Quantum.Reversible.Resources
import CslibFrontier.Computability.Circuit.Quantum.WidthCompaction
import CslibFrontier.Computability.Complexity.Classes.BQP.Time
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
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
* `Cslib.Complexity.exists_amplified_gateCodes`: non-uniform error reduction to `≤ 2 ^ (-m)` via
  `Cslib.Quantum.Amplify.codes`.
* `Cslib.Complexity.paddedLang_mem_BQPPoly`: fixed-length prefix-padded union `paddedLang A` lies
  in `BQPPoly` whenever `A ∈ BQPPoly`.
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

/-! ### 2. Width compaction and non-uniform error amplification -/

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
    Quantum.compactGateCodes_exists hw hwf
  refine ⟨w', gs', hw'1, hw'2.trans (by omega), hglen.symm ▸ hlen, hwf', fun x hx => ?_⟩
  have heq : Quantum.acceptProb w' gs' x = Quantum.acceptProb w gs x := hprob x hx
  rw [heq]
  exact hdec x hx

/-- **Non-uniform quantum error reduction**: amplifies any well-formed `(2/3, 1/3)` quantum circuit
`(w, gs)` on length-`n` inputs to error at most `2 ^ (-m)` using `12 * m` parallel copies and a
reversible majority vote (`Cslib.Quantum.Amplify.codes`). -/
theorem exists_amplified_gateCodes {n w m : ℕ} {gs : List GateCode} {L : Language Bool}
    (hw : max n 1 ≤ w) (hwf : ∀ g ∈ gs, g.WellFormed w)
    (hdec : ∀ x : List Bool, x.length = n →
      (x ∈ L → 2 / 3 ≤ Quantum.acceptProb w gs x) ∧
      (x ∉ L → Quantum.acceptProb w gs x ≤ 1 / 3)) :
    let w' := Amplify.width w (12 * m) (6 * m)
    let gs' := Amplify.codes n w (12 * m) (6 * m) gs
    max n 1 ≤ w' ∧
    gs'.length = 12 * m * n + 12 * m * gs.length + 36 * m * (6 * m + 1) + 4 ∧
    (∀ g ∈ gs', g.WellFormed w') ∧
    ∀ x : List Bool, x.length = n →
      (x ∈ L → 1 - ((2 : ℝ) ^ m)⁻¹ ≤ Quantum.acceptProb w' gs' x) ∧
      (x ∉ L → Quantum.acceptProb w' gs' x ≤ ((2 : ℝ) ^ m)⁻¹) := by
  have hn : n ≤ w := le_trans (le_max_left n 1) hw
  have hw0 : 0 < w := lt_of_lt_of_le (by omega) hw
  refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
  · have h1 : w ≤ Amplify.base w (12 * m) := Amplify.le_base
    have h2 : Amplify.base w (12 * m) < Amplify.width w (12 * m) (6 * m) := Amplify.base_lt_width
    omega
  · simpa only [show 3 * (12 * m) = 36 * m by ring] using
      Amplify.length_codes n w (12 * m) (6 * m) gs
  · intro g hg
    unfold Amplify.codes at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact (Amplify.isClassical_copyCodes hn Amplify.base_lt_width.le g hg).2
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      exact (hwf g₀ hg₀).shift (Amplify.block_le_width (List.mem_range.mp hj))
    · exact (Amplify.isClassical_counter_swap hw0 g hg).2
  · have hprob := acceptProb_threshold_codes (t := 6 * m) (k := 2 * (6 * m)) hw0 hn hwf x hx
    have hsum_bern (p : ℝ) : ∑ c : Bool, (if c then p else 1 - p) = 1 := by simp
    set p := Quantum.acceptProb w gs x
    have hp0 : 0 ≤ p := acceptProb_nonneg w gs x
    have hp1 : p ≤ 1 := acceptProb_le_one w gs x
    have hq : ∀ c : Bool, 0 ≤ if c then p else 1 - p := fun c => by cases c <;> simp <;> linarith
    have he8 := eight_ninths_pow_le m
    have h12 : 12 * m = 2 * (6 * m) := by ring
    constructor
    · intro hxL
      have hge : 2 / 3 ≤ p := (hdec x hx).1 hxL
      have hbad := sum_prod_le_of_card_filter_le (fun c : Bool => if c then p else 1 - p) hq
        (hsum_bern p) {true} (by simpa using (by linarith : (2 : ℝ) ≤ 3 * p)) (6 * m)
      simp only [Finset.mem_singleton] at hbad
      have htotal := (Fintype.sum_pow (fun c : Bool => if c then p else 1 - p) (2 * (6 * m))).symm
      rw [hsum_bern, one_pow, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun b : Fin (2 * (6 * m)) → Bool => 6 * m < (Finset.univ.filter fun j => b j = true).card)]
        at htotal
      simp only [not_lt] at htotal
      rw [h12, hprob]
      linarith
    · intro hxL
      have hle : p ≤ 1 / 3 := (hdec x hx).2 hxL
      have hbad := sum_prod_le_of_card_filter_le (fun c : Bool => if c then p else 1 - p) hq
        (hsum_bern p) {false} (by simpa using (by linarith : (2 : ℝ) ≤ 3 * (1 - p))) (6 * m)
      simp only [Finset.mem_singleton] at hbad
      rw [h12, hprob]
      refine (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_)
        fun b _ _ => Finset.prod_nonneg fun j _ => hq _) hbad).trans he8
      rw [Finset.mem_filter] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * (6 * m))))) (fun j => b j = true)
      have he : (Finset.univ.filter fun j => ¬b j = true) =
          Finset.univ.filter fun j => b j = false := by ext j; simp
      rw [he, Finset.card_univ, Fintype.card_fin] at hsum
      omega

/-! ### 3. Fixed-length `10*`-delimited padding `paddedLang` and `P^A ⊆ BQP/poly` -/

/-- Fixed-length `10*`-delimited padded language of `A`: bitstrings whose canonical query
decoding `Cslib.Quantum.decodeQueryWord` yields `some w` with `w ∈ A`. -/
@[expose] def paddedLang (A : Language Bool) : Language Bool :=
  {u | ∃ w ∈ A, decodeQueryWord u = some w}

theorem encodeQueryWord_mem_paddedLang_iff {A : Language Bool} {a : ℕ} {w : List Bool}
    (hw : w.length < a) :
    encodeQueryWord a w ∈ paddedLang A ↔ w ∈ A := by
  change (∃ w' ∈ A, decodeQueryWord (encodeQueryWord a w) = some w') ↔ w ∈ A
  simp [decodeQueryWord_encodeQueryWord hw]

/-! #### Internal reversible-circuit and padding plumbing -/

private theorem range_map_add_cons (m ℓ : ℕ) :
    (List.range (m + 1)).map (· + ℓ) = ℓ :: (List.range m).map (· + (ℓ + 1)) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    omega

/-- Shifted multi-output reversible compilation of a De Morgan circuit code. -/
private def shiftRevCodes (inWires outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let m := inWires.length
  let z := m + code.1.length
  ((List.range m).map fun i => (false, ws + i, [inWires.getD i 0])) ++
    (Reversible.codes m z code.1).map (shift ws) ++
    ((List.range outWires.length).map fun j =>
      (false, outWires.getD j 0, [ws + Reversible.outQubit z (code.2.getD j 0)]))

private theorem length_shiftRevCodes_le (inWires outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ) :
    (shiftRevCodes inWires outWires ws code).length ≤
      inWires.length + 3 * code.1.length + outWires.length := by
  unfold shiftRevCodes
  have h := Reversible.length_codes_le inWires.length (inWires.length + code.1.length) code.1
  simp only [List.length_append, List.length_map, List.length_range]
  omega

private theorem isClassical_shiftRevCodes {N : ℕ} (inWires outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ)
    (hws : ws + inWires.length + code.1.length < N)
    (hin : ∀ i < inWires.length, inWires.getD i 0 < N ∧
      ∀ k ≤ inWires.length + code.1.length, inWires.getD i 0 ≠ ws + k)
    (hout : ∀ j < outWires.length, outWires.getD j 0 < N ∧
      ∀ k ≤ inWires.length + code.1.length, outWires.getD j 0 ≠ ws + k) :
    IsClassical N (shiftRevCodes inWires outWires ws code) := by
  unfold shiftRevCodes
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    obtain ⟨h1, h2⟩ := hin i hi'
    exact ⟨rfl, wellFormed_cnot (by omega) h1 (h2 i (by omega)).symm⟩
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    have hcl := Reversible.isClassical_codes (W := inWires.length + code.1.length + 1) le_rfl
      (by omega) g₀ hg₀
    refine ⟨by rcases g₀ with ⟨b, t, cs⟩; exact hcl.1, ?_⟩
    exact hcl.2.shift (by omega : ws + (inWires.length + code.1.length + 1) ≤ N)
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    obtain ⟨h1, h2⟩ := hout j (List.mem_range.mp hj)
    have hle : Reversible.outQubit (inWires.length + code.1.length) (code.2.getD j 0) ≤
        inWires.length + code.1.length := Nat.min_le_left _ _
    exact ⟨rfl, wellFormed_cnot h1 (by omega) (h2 _ hle)⟩

private theorem readBit_classicalRun_shiftRevCodes {N : ℕ} (inWires outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ)
    (hws : ws + inWires.length + code.1.length < N)
    (hin : ∀ i < inWires.length, inWires.getD i 0 < N ∧
      ∀ k ≤ inWires.length + code.1.length, inWires.getD i 0 ≠ ws + k)
    (hout : ∀ j < outWires.length, outWires.getD j 0 < N ∧
      ∀ k ≤ inWires.length + code.1.length, outWires.getD j 0 ≠ ws + k)
    (hout_nd : outWires.Nodup) (X : Fin N → Bool)
    (hXws : ∀ k ≤ inWires.length + code.1.length, readBit X (ws + k) = false)
    (hXout : ∀ j < outWires.length, readBit X (outWires.getD j 0) = false) :
    let Y := classicalRun (shiftRevCodes inWires outWires ws code) X
    (∀ j < outWires.length, readBit Y (outWires.getD j 0) =
      evalOutput (inWires.map (readBit X)) code.1 (code.2.getD j 0)) ∧
    (∀ p, p ∉ outWires → (p < ws ∨ ws + inWires.length + code.1.length < p) →
      readBit Y p = readBit X p) := by
  set m := inWires.length
  set z := m + code.1.length
  have hcopyIn := readBit_classicalRun_cnotCopy (m := N) (k := m)
    (fun i => ws + i) (fun i => inWires.getD i 0) (fun i hi => by omega)
    (fun i hi => (hin i hi).1) (fun _ _ _ _ h => by omega)
    (fun i hi j hj => ((hin j hj).2 i (by omega)).symm) X
  set X1 := classicalRun ((List.range m).map fun i => (false, ws + i, [inWires.getD i 0])) X
  set X2 := classicalRun ((Reversible.codes m z code.1).map (shift ws)) X1
  have hX1 (p : ℕ) : readBit X1 p =
      if ws ≤ p ∧ p < ws + m then readBit X (inWires.getD (p - ws) 0) else readBit X p := by
    split_ifs with hp
    · have h := hcopyIn.2.1 (p - ws) (by omega)
      have hXp : readBit X p = false := by
        simpa [show ws + (p - ws) = p by omega] using hXws (p - ws) (by omega)
      rw [show ws + (p - ws) = p by omega, hXp, Bool.false_xor] at h
      exact h
    · exact hcopyIn.2.2 p fun i hi => by omega
  have hX2 (p : ℕ) : readBit X2 p =
      if ws ≤ p ∧ p < ws + (z + 1) then
        (evalCode interpretation false (inWires.map (readBit X)) code.1).getD (p - ws) false
      else readBit X p := by
    rw [readBit_classicalRun_map_shift (m := z + 1) (o := ws) (by omega)
      (Reversible.isClassical_codes le_rfl (by omega)) X1 p]
    split_ifs with hp
    · refine Reversible.readBit_classicalRun_codes (n := m) (z := z) (W := z + 1) le_rfl
        (by omega) (xs := inWires.map (readBit X)) (by simp [m]) (fun q => ?_) (p - ws)
      by_cases hqW : q < z + 1
      · rw [readBit_of_lt _ hqW, Function.comp_apply,
          ← readBit_fin X1 (blockEmb ws (by omega) ⟨q, hqW⟩), blockEmb_apply_val, hX1]
        simp only
        by_cases hqm : q < m
        · rw [ite_eq_left (by omega), show q + ws - ws = q by omega,
            List.getD_eq_getElem (inWires.map (readBit X)) false (by simp [m, hqm]),
            List.getElem_map, List.getD_eq_getElem inWires 0 hqm]
        · rw [ite_eq_right (by omega), show q + ws = ws + q by omega, hXws q (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
          rfl
      · rw [readBit_of_le _ (not_lt.mp hqW), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega)]
        rfl
    · rw [hX1 p, ite_eq_right (by omega)]
  have hcopyOut := readBit_classicalRun_cnotCopy (m := N) (k := outWires.length)
    (fun j => outWires.getD j 0) (fun j => ws + Reversible.outQubit z (code.2.getD j 0))
    (fun j hj => (hout j hj).1)
    (fun j _ => by
      have : Reversible.outQubit z (code.2.getD j 0) ≤ z := Nat.min_le_left z _
      omega)
    (fun i hi j hj heq => by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
      exact (List.Nodup.getElem_inj_iff hout_nd).mp heq)
    (fun i hi j _ => (hout i hi).2 _ (Nat.min_le_left _ _)) X2
  dsimp only
  rw [shiftRevCodes, classicalRun_append, classicalRun_append]
  refine ⟨fun j hj => ?_, fun p hp_out hp_ws => ?_⟩
  · have hX2_oj : readBit X2 (outWires.getD j 0) = false := by
      rw [hX2, ite_eq_right (fun ⟨h1, h2⟩ =>
        (hout j hj).2 (outWires.getD j 0 - ws) (by omega) (by omega))]
      exact hXout j hj
    have hle : Reversible.outQubit z (code.2.getD j 0) ≤ z := Nat.min_le_left _ _
    have hlen_eval : (evalCode interpretation false (inWires.map (readBit X)) code.1).length = z :=
      by simp [z, m]
    rw [hcopyOut.2.1 j hj, hX2_oj, Bool.false_xor, hX2, ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    unfold evalOutput Reversible.outQubit
    rcases le_or_gt z (code.2.getD j 0) with h | h
    · rw [min_eq_left h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [min_eq_right h.le]
  · rw [hcopyOut.2.2 p fun j hj heq =>
      hp_out (by rw [heq, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj),
      hX2 p, ite_eq_right (by omega)]

private theorem shiftRevCodes_disj {inWires outWires : List ℕ} {ws base W : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hin_lt : ∀ a ∈ inWires, a < base) (hws_ge : base + W ≤ ws)
    (hout_ge : ∀ a ∈ outWires, base + W ≤ a) :
    ∀ g ∈ shiftRevCodes inWires outWires ws code,
      (∀ r < W, target g ≠ base + r) ∧ ∀ c ∈ controls g, ∀ r < W, c ≠ base + r := by
  intro g hg
  unfold shiftRevCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      have ha' := List.mem_range.mp ha
      have hlt : inWires.getD a 0 < base := by
        rw [List.getD_eq_getElem _ _ ha']
        exact hin_lt _ (List.getElem_mem ha')
      exact ⟨fun r hr => by dsimp only [target_mk]; omega,
        fun c hc r hr => by rw [List.mem_singleton.mp hc]; omega⟩
    · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
      rcases g₀ with ⟨b, t, cs⟩
      exact ⟨fun r hr => by simp [shift, GateCode.relabel]; omega, fun c hc r hr => by
        simp only [shift, GateCode.relabel, controls_mk, List.mem_map] at hc
        obtain ⟨c', _, rfl⟩ := hc
        omega⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    have ha' := List.mem_range.mp ha
    have hge : base + W ≤ outWires.getD a 0 := by
      rw [List.getD_eq_getElem _ _ ha']
      exact hout_ge _ (List.getElem_mem ha')
    exact ⟨fun r hr => by dsimp only [target_mk]; omega,
      fun c hc r hr => by rw [List.mem_singleton.mp hc]; omega⟩

private theorem shiftRevCodes_swapCodes_disj {inWires : List ℕ} {ws outW base W : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hin_lt : ∀ a ∈ inWires, a < base) (hws_ge : base + W ≤ ws) (hout_ge : base + W ≤ outW)
    (hbase_pos : 1 ≤ base) :
    ∀ g ∈ shiftRevCodes inWires [outW] ws code ++ swapCodes outW,
      (∀ r < W, target g ≠ base + r) ∧ ∀ c ∈ controls g, ∀ r < W, c ≠ base + r := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact shiftRevCodes_disj hin_lt hws_ge (by simpa using hout_ge) g hg
  · simp only [swapCodes, swapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact ⟨fun r hr => by dsimp only [target_mk]; omega,
        fun c hc r hr => by rw [List.mem_singleton.mp hc]; omega⟩

private theorem isClassical_shiftRevCodes_range_swap {N M ws outW : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hM_ws : M ≤ ws) (hws_out : ws + M + code.1.length < outW) (hout_N : outW < N) :
    IsClassical N (shiftRevCodes (List.range M) [outW] ws code ++ swapCodes outW) := by
  refine IsClassical.append.mpr ⟨isClassical_shiftRevCodes _ _ _ _ (by simp; omega)
    (fun i hi => by
      simp only [List.length_range] at hi
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]
      exact ⟨by omega, fun k _ => by omega⟩)
    (fun j hj => by
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [List.getD_cons_zero]
      exact ⟨by omega, fun k hk => by simp only [List.length_range] at hk; omega⟩),
    isClassical_swapCodes (by omega) hout_N⟩

private theorem eval_shiftRevCodes_range_swap {N M ws outW : ℕ}
    (C : Circuits.Circuit signature M 1)
    (hM_ws : M ≤ ws) (hws_out : ws + M + C.code.1.length < outW) (hout_N : outW < N)
    (X : Fin N → Bool) (hXws : ∀ p, ws ≤ p → p < N → readBit X p = false)
    (xFin : Fin M → Bool) (hxFin : (List.range M).map (readBit X) = List.ofFn xFin) :
    measureProb (Circuit.eval (Circuit.ofCodes N
        (shiftRevCodes (List.range M) [outW] ws C.code ++ swapCodes outW)) (ket X)) (accepting N) =
      if C.eval interpretation xFin 0 then 1 else 0 := by
  have hcl := isClassical_shiftRevCodes_range_swap hM_ws hws_out hout_N
  rw [Circuit.eval_ofCodes_ket hcl, measureProb_ket]
  refine if_congr ?_ rfl rfl
  have hN0 : 0 < N := by omega
  rw [mem_accepting hN0, ← readBit_fin (classicalRun _ X) ⟨0, hN0⟩, classicalRun_append,
    readBit_classicalRun_swapCodes (by omega) hout_N]
  have hrev := readBit_classicalRun_shiftRevCodes (N := N) (List.range M) [outW] ws C.code
    (by simp; omega)
    (fun i hi => by
      simp only [List.length_range] at hi
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]
      exact ⟨by omega, fun k _ => by omega⟩)
    (fun j hj => by
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [List.getD_cons_zero]
      exact ⟨by omega, fun k hk => by simp only [List.length_range] at hk; omega⟩)
    (List.nodup_singleton outW) X
    (fun k hk => hXws _ (by omega) (by simp only [List.length_range] at hk; omega))
    (fun j hj => by
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [List.getD_cons_zero]
      exact hXws outW (by omega) hout_N)
  have hout := hrev.1 0 (by simp)
  simp only [List.getD_cons_zero] at hout
  rw [hout, hxFin, show C.code.2.getD 0 0 = (C.outputs 0).toNat by simp [Circuits.Circuit.code],
    ← Circuits.Circuit.eval_eq_evalOutput]

/-- Classical selector for `paddedLang`: finds the unique index `ℓ < n` of the last `true` bit in
the first `n` bits of `ur` and returns bit `n + ℓ` (`false` if none exists). -/
private def padSelect (n : ℕ) (ur : List Bool) : Bool :=
  ((List.range n).find? fun ℓ =>
    ur.getD ℓ false && ((List.range n).all fun j => decide (j ≤ ℓ) || !ur.getD j false)).elim
    false fun ℓ => ur.getD (n + ℓ) false

private theorem computableInPolyTime_padSelect :
    ComputableInPolyTime (fun p : ℕ × List Bool => [padSelect p.1 p.2])
      (encProd encUnary encBits) encBits := by
  polytime [padSelect]

private theorem padSelect_eq_of_padWord {n : ℕ} {w res : List Bool} {k : ℕ}
    (hu : (w ++ true :: List.replicate k false).length = n) :
    padSelect n ((w ++ true :: List.replicate k false) ++ res) = res.getD w.length false := by
  set u := w ++ true :: List.replicate k false
  have hwlt : w.length < n := by simp [u] at hu; omega
  have hget_u (j : ℕ) (hj : j < n) : (u ++ res).getD j false = u.getD j false := by
    rw [List.getD_eq_getElem _ _ (by simp [hu]; omega),
      List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
  have hgt_false (j : ℕ) (hj1 : w.length < j) (hj2 : j < n) : u.getD j false = false := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [u, List.getElem_append_right (by omega : w.length ≤ j), List.getElem_cons,
      show j - w.length ≠ 0 by omega, ↓reduceDIte, List.getElem_replicate]
  have hpred (ℓ : ℕ) (hℓ : ℓ < n) :
      ((u ++ res).getD ℓ false &&
        ((List.range n).all fun j => decide (j ≤ ℓ) || !(u ++ res).getD j false)) =
      decide (ℓ = w.length) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, hall⟩
      rw [hget_u ℓ hℓ] at h1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have htrue : (u ++ res).getD w.length false = true := by
          rw [hget_u w.length hwlt]
          simp [u, List.getD_eq_getElem?_getD]
        have h := hall w.length (List.mem_range.mpr hwlt)
        rw [htrue, Bool.not_true, Bool.or_false, decide_eq_true_eq] at h
        omega
      · rw [hgt_false ℓ hgt hℓ] at h1
        exact Bool.false_ne_true h1
    · rintro rfl
      refine ⟨by rw [hget_u w.length hwlt]; simp [u, List.getD_eq_getElem?_getD], fun j hj => ?_⟩
      by_cases hle : j ≤ w.length
      · simp [hle]
      · rw [hget_u j (List.mem_range.mp hj), hgt_false j (by omega) (List.mem_range.mp hj)]
        simp
  have hfind : ((List.range n).find? fun ℓ =>
      (u ++ res).getD ℓ false &&
        ((List.range n).all fun j => decide (j ≤ ℓ) || !(u ++ res).getD j false)) =
      some w.length :=
    List.find?_range_eq_some.mpr ⟨by rw [hpred w.length hwlt]; simp, List.mem_range.mpr hwlt,
      fun j hj => by rw [hpred j (by omega), decide_eq_false (by omega)]; rfl⟩
  unfold padSelect
  rw [hfind, Option.elim_some]
  by_cases hwr : w.length < res.length
  · rw [List.getD_eq_getElem _ _ (by simp [hu]; omega),
      List.getElem_append_right (by omega), List.getD_eq_getElem _ _ hwr]
    congr 1
    omega
  · rw [List.getD_eq_default _ _ (by simp [hu]; omega), List.getD_eq_default _ _ (by omega)]

private theorem padSelect_eq_false_of_all_false {n : ℕ} {u res : List Bool}
    (hu : u.length = n) (hfalse : ∀ i < n, u.getD i false = false) :
    padSelect n (u ++ res) = false := by
  have hfind : ((List.range n).find? fun ℓ =>
      (u ++ res).getD ℓ false &&
        ((List.range n).all fun j => decide (j ≤ ℓ) || !(u ++ res).getD j false)) = none := by
    rw [List.find?_eq_none]
    intro ℓ hℓ
    have hℓ' := List.mem_range.mp hℓ
    have hget : (u ++ res).getD ℓ false = false := by
      rw [List.getD_eq_getElem _ _ (by simp [hu]; omega),
        List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
      exact hfalse ℓ hℓ'
    rw [hget]
    simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  unfold padSelect
  rw [hfind]
  rfl

private theorem eq_replicate_false_of_not_padWord {u : List Bool}
    (h : ¬ ∃ (w : List Bool) (k : ℕ), u = w ++ true :: List.replicate k false) :
    (∀ i < u.length, u.getD i false = false) ∧ ∀ (A : Language Bool), u ∉ paddedLang A := by
  have hall_f : ∀ i < u.length, u.getD i false = false := by
    intro i hi
    by_contra hne
    let S := Finset.univ.filter fun j : Fin u.length => u.getD j.val false = true
    have hSne : S.Nonempty := ⟨⟨i, hi⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hne⟩⟩
    let jmax := S.max' hSne
    have hjmax : u.getD jmax.val false = true := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    apply h
    refine ⟨u.take jmax.val, u.length - 1 - jmax.val,
      List.ext_getElem (by simp; omega) fun r hr _ => ?_⟩
    by_cases h1 : r < jmax.val
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left jmax.isLt.le, List.getElem_cons]
      split_ifs with h0
      · have hrj : r = jmax.val := by omega
        subst hrj
        simpa only [List.getD_eq_getElem u false (by omega)] using hjmax
      · rw [List.getElem_replicate]
        by_contra hr_t
        have htr : u.getD r false = true := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact Bool.eq_true_of_not_eq_false hr_t
        have hle := Finset.le_max' S ⟨r, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩)
        exact absurd hle (not_le.mpr (show jmax < ⟨r, by omega⟩ from by simp [Fin.lt_def]; omega))
  have hu_rep : u = List.replicate u.length false :=
    List.ext_getElem (by simp) fun i hi _ => by
      rw [List.getElem_replicate, ← List.getD_eq_getElem u false hi]
      exact hall_f i hi
  refine ⟨hall_f, fun _ ⟨_, _, hdec⟩ => ?_⟩
  rw [hu_rep, decodeQueryWord_replicate_false] at hdec
  simp at hdec

/-- **Fixed-length prefix-padded closure of `BQP/poly`**: if `A ∈ BQP/poly`, then
`paddedLang A ∈ BQP/poly`. -/
theorem paddedLang_mem_BQPPoly {A : Language Bool} (hA : A ∈ BQPPoly) :
    paddedLang A ∈ BQPPoly := by
  obtain ⟨c, hc⟩ := mem_BQPPoly_iff_exists_mem_BQPSIZE.mp hA
  set s : ℕ → ℕ := fun n => c * (n + 1) ^ c
  have hs_mono : Monotone s := fun a b hab =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hab) c)
  obtain ⟨selC, hselC_pt, hselC_sem⟩ := CircuitValue.exists_uniformCircuitFamily
    (n := fun n => 2 * n) (m := fun _ => 1) (F := fun p : ℕ × List Bool => [padSelect p.1 p.2])
    (by fun_prop) (by fun_prop) computableInPolyTime_padSelect
  have hsel_poly : PolynomiallyBounded fun n => (selC n).code.1.length := by
    have hpt : ComputableInPolyTime (fun n => (selC n).code.1.length) encUnary encUnary := by
      fun_prop
    obtain ⟨cs, ds, hbd⟩ := hpt.polyBounded_length.exists_le
    exact PolynomiallyBounded.mono_of_le (g := fun n => cs * (n + 1) ^ ds) (by fun_prop) fun n => by
      simpa [encUnary_apply] using hbd n
  refine ⟨fun n => n * (n + s n + 1) + (2 * n + 3 * (selC n).code.1.length + 1 + 3),
    by
      have hs_pb : PolynomiallyBounded s := by
        dsimp only [s]
        fun_prop
      exact (PolynomiallyBounded.id.mul ((PolynomiallyBounded.id.add hs_pb).add (.const 1))).add
        ((((PolynomiallyBounded.const 2).mul .id).add
          ((PolynomiallyBounded.const 3).mul hsel_poly)).add (.const 4)),
    fun n => ?_⟩
  rcases n with _ | n'
  · refine ⟨1, [], by omega, by simp, fun _ hg => by simp at hg, fun x hx => ?_⟩
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
    refine ⟨fun ⟨_, _, hdec⟩ => by simp at hdec, fun _ => ?_⟩
    simp [Quantum.acceptProb, Circuit.run, measureProb_ket, mem_accepting, inputState]
  set n := n' + 1
  have hex (ℓ : ℕ) : ∃ p : ℕ × List GateCode,
      max ℓ 1 ≤ p.1 ∧ p.1 ≤ max ℓ 1 + 3 * s ℓ ∧ p.2.length ≤ s ℓ ∧
      (∀ g ∈ p.2, g.WellFormed p.1) ∧
      ∀ y : List Bool, y.length = ℓ →
        (y ∈ A → 2 / 3 ≤ Quantum.acceptProb p.1 p.2 y) ∧
        (y ∉ A → Quantum.acceptProb p.1 p.2 y ≤ 1 / 3) := by
    obtain ⟨w, gs, h1, h2, h3, h4, h5⟩ := exists_compact_gateCodes_of_mem_BQPSIZE hc ℓ
    exact ⟨(w, gs), h1, h2, h3, h4, h5⟩
  choose circ hcirc using hex
  let wB : ℕ → ℕ := fun ℓ => (circ ℓ).1
  let gB : ℕ → List GateCode := fun ℓ => (circ ℓ).2
  set W : ℕ := n + 3 * s n + 1
  have hwB_le (ℓ : ℕ) (hℓ : ℓ < n) : wB ℓ ≤ W := by
    have h1 : wB ℓ ≤ max ℓ 1 + 3 * s ℓ := (hcirc ℓ).2.1
    have h2 := hs_mono hℓ.le
    omega
  let off : ℕ → ℕ := fun ℓ => 2 * n + ℓ * W
  set ws : ℕ := 2 * n + n * W
  set outW : ℕ := ws + 2 * n + (selC n).code.1.length + 1
  set N : ℕ := outW + 1
  have hoff_ge (ℓ : ℕ) : 2 * n ≤ off ℓ := Nat.le_add_right _ _
  have hoff_step (ℓ : ℕ) : off (ℓ + 1) = off ℓ + W := by
    dsimp only [off]
    rw [Nat.add_mul, one_mul]
    omega
  have hoff_le_ws (ℓ : ℕ) (hℓ : ℓ ≤ n) : off ℓ ≤ ws :=
    Nat.add_le_add_left (Nat.mul_le_mul_right W hℓ) _
  have hoff_bw (ℓ : ℕ) (hℓ : ℓ < n) : off ℓ + wB ℓ ≤ off (ℓ + 1) := by
    have := hwB_le ℓ hℓ
    have := hoff_step ℓ
    omega
  have hoff_end_ws (ℓ : ℕ) (hℓ : ℓ < n) : off ℓ + wB ℓ ≤ ws :=
    (hoff_bw ℓ hℓ).trans (hoff_le_ws (ℓ + 1) hℓ)
  let stepCodes (ℓ : ℕ) : List GateCode :=
    ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) ++
      (gB ℓ).map (shift (off ℓ)) ++ [(false, n + ℓ, [off ℓ])]
  let postCodes : List GateCode :=
    shiftRevCodes (List.range (2 * n)) [outW] ws (selC n).code ++ swapCodes outW
  let allCodes : List GateCode := (List.range n).flatMap stepCodes ++ postCodes
  have hpost_cl : IsClassical N postCodes :=
    isClassical_shiftRevCodes_range_swap (by omega) (by omega) (by omega)
  have hstep_wf (ℓ : ℕ) (hℓ : ℓ < n) : ∀ g ∈ stepCodes ℓ, g.WellFormed N := by
    have hbw := hoff_end_ws ℓ hℓ
    have hge := hoff_ge ℓ
    have hstep := hoff_step ℓ
    have hle_ws := hoff_le_ws (ℓ + 1) hℓ
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have := List.mem_range.mp hi
        exact wellFormed_cnot (by omega) (by omega) (by omega)
      · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        have hwB_def : wB ℓ = (circ ℓ).1 := rfl
        exact ((hcirc ℓ).2.2.2.1 g₀ hg₀).shift (by omega)
    · rw [List.mem_singleton.mp hg]
      have hw0 : 0 < wB ℓ := lt_of_lt_of_le (by omega) (hcirc ℓ).1
      exact wellFormed_cnot (by omega) (by omega) (by omega)
  have hlen_all : allCodes.length ≤
      n * (n + s n + 1) + (2 * n + 3 * (selC n).code.1.length + 1 + 3) := by
    have hflat : ((List.range n).flatMap stepCodes).length ≤ n * (n + s n + 1) := by
      rw [List.length_flatMap]
      calc ((List.range n).map fun ℓ => (stepCodes ℓ).length).sum
          ≤ ((List.range n).map fun _ => n + s n + 1).sum := List.sum_le_sum fun ℓ hℓ => by
            have hℓ' := List.mem_range.mp hℓ
            have h1 : (gB ℓ).length ≤ s ℓ := (hcirc ℓ).2.2.1
            have := hs_mono hℓ'.le
            simp only [stepCodes, List.length_append, List.length_map, List.length_range,
              List.length_singleton]
            omega
        _ = n * (n + s n + 1) := by simp [List.map_const', List.sum_replicate]
    have hpost_len : postCodes.length ≤ 2 * n + 3 * (selC n).code.1.length + 1 + 3 := by
      have h1 := length_shiftRevCodes_le (List.range (2 * n)) [outW] ws (selC n).code
      simp only [postCodes, List.length_append, List.length_range, List.length_singleton,
        swapCodes, length_swapWireCodes] at h1 ⊢
      omega
    rw [List.length_append]
    omega
  refine ⟨N, allCodes, by omega, hlen_all, fun g hg => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.mp hg
      exact hstep_wf ℓ (List.mem_range.mp hℓ) g hg
    · exact (hpost_cl g hg).2
  -- Unified backward induction over `w? : Option (List Bool)`.
  let suffixCodes (k : ℕ) : List GateCode :=
    ((List.range (n - k)).map (· + k)).flatMap stepCodes ++ postCodes
  have hsuf_disj_at (ℓ : ℕ) (hℓn : ℓ < n) :
      ∀ g ∈ suffixCodes (ℓ + 1),
        (∀ i < wB ℓ, target g ≠ off ℓ + i) ∧ ∀ c ∈ controls g, ∀ i < wB ℓ, c ≠ off ℓ + i := by
    have hge := hoff_ge ℓ
    have hbw := hoff_bw ℓ hℓn
    have hws_bw := hoff_end_ws ℓ hℓn
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
      have hle : off (ℓ + 1) ≤ off (r + (ℓ + 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) _
      have hr_lt := List.mem_range.mp hr
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have := List.mem_range.mp hi
          exact ⟨fun q hq => by simp only [target_mk]; omega, fun c hc q hq => by
            rw [List.mem_singleton.mp hc]
            omega⟩
        · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
          rcases g₀ with ⟨b, t, cs⟩
          exact ⟨fun q hq => by
              simp only [shift, GateCode.relabel, target_mk]
              omega,
            fun c hc q hq => by
              simp only [shift, GateCode.relabel, controls_mk, List.mem_map] at hc
              obtain ⟨c', _, rfl⟩ := hc
              omega⟩
      · rw [List.mem_singleton.mp hg]
        exact ⟨fun q hq => by simp only [target_mk]; omega, fun c hc q hq => by
          rw [List.mem_singleton.mp hc]
          omega⟩
    · exact shiftRevCodes_swapCodes_disj (fun a ha => lt_of_lt_of_le (List.mem_range.mp ha) hge)
        hws_bw (by omega) (by omega) g hg
  have hmain (w? : Option (List Bool))
      (hw_ok : match w? with
        | none => ∀ i < n, u.getD i false = false
        | some w => ∃ k, u = w ++ true :: List.replicate k false) :
      ∀ (m : ℕ) (hm : m ≤ n) (X : Fin N → Bool),
        (∀ i < n, readBit X i = u.getD i false) →
        (∀ ℓ, n - m ≤ ℓ → ℓ < n → readBit X (n + ℓ) = false) →
        (∀ p, off (n - m) ≤ p → p < N → readBit X p = false) →
        measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (n - m))) (ket X))
            (accepting N) =
          match w? with
          | none => 0
          | some w =>
            if n - m ≤ w.length then Quantum.acceptProb (wB w.length) (gB w.length) w
            else if readBit X (n + w.length) then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro _ X hXu _ hXws
      have hsuf0 : suffixCodes (n - 0) = postCodes := by simp [suffixCodes]
      have hlen_u_ofFn :
          (u ++ List.ofFn fun ℓ : Fin n => readBit X (n + ℓ.val)).length = 2 * n := by
        simp only [List.length_append, List.length_ofFn, hu]
        omega
      let xFin : Fin (2 * n) → Bool := fun i =>
        (u ++ List.ofFn fun ℓ : Fin n => readBit X (n + ℓ.val))[i.val]'(by omega)
      have hxFin : (List.range (2 * n)).map (readBit X) = List.ofFn xFin := by
        refine List.ext_getElem (by simp only [List.length_map, List.length_range,
          List.length_ofFn]) fun i hi _ => ?_
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, xFin]
        by_cases h1 : i < n
        · rw [List.getElem_append_left (by omega), hXu i h1, List.getD_eq_getElem _ _ (by omega)]
        · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
          congr 1
          simp only [hu]
          omega
      have hxof : List.ofFn xFin = u ++ List.ofFn fun ℓ : Fin n => readBit X (n + ℓ.val) :=
        List.ext_getElem (by simp only [List.length_ofFn, hlen_u_ofFn]) fun i hi _ => by
          simp only [List.getElem_ofFn, xFin]
      rw [hsuf0, eval_shiftRevCodes_range_swap (selC n) (by omega) (by omega) (by omega) X
        (fun p hp1 hp2 => hXws p (by simpa [ws, off] using hp1) hp2) xFin hxFin,
        hselC_sem n xFin 0, hxof]
      cases w? with
      | none =>
        rw [show ((0 : Fin 1) : ℕ) = 0 from rfl, List.getD_cons_zero,
          padSelect_eq_false_of_all_false hu hw_ok]
        simp
      | some w =>
        dsimp only
        obtain ⟨k, hu_eq⟩ := hw_ok
        have hwlt : w.length < n := by
          rw [hu_eq] at hu
          simp only [List.length_append, List.length_cons, List.length_replicate] at hu
          omega
        have hlen_eq : (w ++ true :: List.replicate k false).length = n := hu_eq ▸ hu
        have hnot : ¬n - 0 ≤ w.length := by omega
        have hlen_ofFn : (List.ofFn fun ℓ : Fin n => readBit X (n + ℓ.val)).length = n :=
          List.length_ofFn
        rw [ite_eq_right hnot, show ((0 : Fin 1) : ℕ) = 0 from rfl,
          List.getD_cons_zero, hu_eq, padSelect_eq_of_padWord hlen_eq,
          List.getD_eq_getElem _ _ (by omega), List.getElem_ofFn]
    | succ m ih =>
      intro hm X hXu hXres hXoff
      set ℓ := n - (m + 1)
      have hℓn : ℓ < n := by omega
      have hsucc : n - m = ℓ + 1 := by omega
      have hge := hoff_ge ℓ
      have hbw := hoff_bw ℓ hℓn
      have hws_bw := hoff_end_ws ℓ hℓn
      have hstep := hoff_step ℓ
      have hsplit : suffixCodes ℓ =
          ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) ++
          ((gB ℓ).map (shift (off ℓ)) ++ (false, n + ℓ, [off ℓ]) :: suffixCodes (ℓ + 1)) := by
        simp only [suffixCodes, show n - ℓ = m + 1 by omega, show n - (ℓ + 1) = m by omega,
          range_map_add_cons, List.flatMap_cons, stepCodes, List.append_assoc, List.cons_append,
          List.nil_append]
      have hle_ws := hoff_le_ws (ℓ + 1) hℓn
      have hcopy := readBit_classicalRun_cnotCopy (m := N) (k := ℓ)
        (fun i => off ℓ + i) (fun i => i) (fun i hi => by omega) (fun i hi => by omega)
        (fun _ _ _ _ h => by omega) (fun i _ j hj => by omega) X
      rw [hsplit, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.eval_ofCodes_ket hcopy.1]
      set X1 := classicalRun ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) X
      have hX1 (p : ℕ) : readBit X1 p =
          if off ℓ ≤ p ∧ p < off ℓ + ℓ then u.getD (p - off ℓ) false else readBit X p := by
        split_ifs with hp
        · have h := hcopy.2.1 (p - off ℓ) (by omega)
          have hle_ws := hoff_le_ws (ℓ + 1) hℓn
          rw [show off ℓ + (p - off ℓ) = p by omega, hXoff p hp.1 (by omega),
            Bool.false_xor, hXu _ (by omega)] at h
          exact h
        · exact hcopy.2.2 p fun i hi => by omega
      have hoff_end : off ℓ + wB ℓ ≤ N := by omega
      have hX1_dst : X1 ⟨n + ℓ, by omega⟩ = false := by
        rw [← readBit_of_lt X1 (by omega), hX1, ite_eq_right (by omega)]
        exact hXres ℓ le_rfl hℓn
      rw [measureProb_disjoint_oracle_step (lt_of_lt_of_le (by omega) (hcirc ℓ).1)
        (by omega) hoff_end (by omega) (fun i _ => by omega) (hcirc ℓ).2.2.2.1
        (hsuf_disj_at ℓ hℓn) X1 hX1_dst]
      have hX1_in : X1 ∘ blockEmb (off ℓ) hoff_end = inputState (wB ℓ) (u.take ℓ) := by
        have hlen_take : (u.take ℓ).length = ℓ := by
          rw [List.length_take]
          omega
        have htake_le : (u.take ℓ).length ≤ wB ℓ :=
          hlen_take.le.trans (le_trans (le_max_left _ _) (hcirc ℓ).1)
        refine funext_readBit fun i => ?_
        by_cases hi : i < wB ℓ
        · rw [readBit_of_lt _ hi, Function.comp_apply,
            ← readBit_fin X1 (blockEmb (off ℓ) hoff_end ⟨i, hi⟩), blockEmb_apply_val,
            hX1, readBit_inputState htake_le]
          simp only
          by_cases hiℓ : i < ℓ
          · rw [ite_eq_left (by omega), show i + off ℓ - off ℓ = i by omega,
              List.getD_eq_getElem (u.take ℓ) false (by omega), List.getElem_take,
              List.getD_eq_getElem u false (by omega)]
          · rw [ite_eq_right (by omega), hXoff (i + off ℓ) (by omega) (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            rfl
        · rw [readBit_of_le _ (not_lt.mp hi), readBit_of_le _ (not_lt.mp hi)]
      have hstep_ih (b : Bool) :
          let Xb := if b then Function.update X1 ⟨n + ℓ, by omega⟩ true else X1
          measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (ℓ + 1))) (ket Xb))
              (accepting N) =
            match w? with
            | none => 0
            | some w =>
              if ℓ + 1 ≤ w.length then Quantum.acceptProb (wB w.length) (gB w.length) w
              else if readBit Xb (n + w.length) then 1 else 0 := by
        dsimp only
        have hread_b (p : ℕ) (hp : p ≠ n + ℓ) :
            readBit (if b then Function.update X1 ⟨n + ℓ, by omega⟩ true else X1) p =
              readBit X1 p := by
          cases b
          · rfl
          · by_cases hpN : p < N
            · have hne : (⟨p, hpN⟩ : Fin N) ≠ ⟨n + ℓ, by omega⟩ := by simp [Fin.ext_iff, hp]
              simp only [↓reduceIte, readBit_of_lt _ hpN, Function.update_of_ne hne]
            · simp only [↓reduceIte, readBit_of_le _ (not_lt.mp hpN)]
        have h := ih (by omega) (if b then Function.update X1 ⟨n + ℓ, by omega⟩ true else X1)
          (fun i hi => by rw [hread_b i (by omega), hX1, ite_eq_right (by omega), hXu i hi])
          (fun j hj1 hj2 => by
            rw [hread_b (n + j) (by omega), hX1, ite_eq_right (by omega), hXres j (by omega) hj2])
          (fun p hp1 hp2 => by
            rw [hsucc] at hp1
            rw [hread_b p (by omega), hX1, ite_eq_right (by omega), hXoff p (by omega) hp2])
        cases w? <;> simpa only [hsucc] using h
      have hT := hstep_ih true
      have hF := hstep_ih false
      simp only [↓reduceIte, Bool.false_eq_true] at hT hF
      rw [hX1_in, hT, hF]
      cases w? with
      | none => ring
      | some w =>
        obtain ⟨k, hu_eq⟩ := hw_ok
        by_cases hℓw : ℓ = w.length
        · have htake : u.take ℓ = w := by rw [hℓw, hu_eq, List.take_left]
          have ht1 : readBit (Function.update X1 ⟨n + ℓ, by omega⟩ true) (n + w.length) = true := by
            rw [← hℓw, readBit_of_lt _ (by omega), Function.update_self]
          have hf0 : readBit X1 (n + w.length) = false := by
            rw [← hℓw, readBit_of_lt _ (by omega)]
            exact hX1_dst
          simp only [htake, show ℓ ≤ w.length by omega, show ¬ℓ + 1 ≤ w.length by omega,
            ↓reduceIte, ht1, hf0, Bool.false_eq_true, mul_one, mul_zero, add_zero]
          rw [hℓw]
          rfl
        · by_cases hlt : ℓ < w.length
          · simp only [show ℓ ≤ w.length by omega, show ℓ + 1 ≤ w.length by omega, ↓reduceIte]
            ring
          · have hne_nw : (⟨n + w.length, by omega⟩ : Fin N) ≠ ⟨n + ℓ, by omega⟩ := by
              simp only [ne_eq, Fin.ext_iff]
              omega
            have hsame : readBit (Function.update X1 ⟨n + ℓ, by omega⟩ true) (n + w.length) =
                readBit X (n + w.length) := by
              rw [readBit_of_lt _ (by omega), Function.update_of_ne hne_nw,
                ← readBit_of_lt X1 (by omega), hX1, ite_eq_right (by omega)]
            have hsame2 : readBit X1 (n + w.length) = readBit X (n + w.length) := by
              rw [hX1, ite_eq_right (by omega)]
            simp only [show ¬ℓ ≤ w.length by omega, show ¬ℓ + 1 ≤ w.length by omega, ↓reduceIte,
              hsame, hsame2]
            ring
  have hinit (w? : Option (List Bool))
      (hw_ok : match w? with
        | none => ∀ i < n, u.getD i false = false
        | some w => ∃ k, u = w ++ true :: List.replicate k false) :
      Quantum.acceptProb N allCodes u =
        match w? with
        | none => 0
        | some w => Quantum.acceptProb (wB w.length) (gB w.length) w := by
    have hge0 := hoff_ge (n - n)
    have h0 := hmain w? hw_ok n le_rfl (inputState N u)
      (fun i hi => by rw [readBit_inputState (by omega)])
      (fun ℓ _ hℓ => readBit_inputState_of_le (by omega))
      (fun p hp1 _ => readBit_inputState_of_le (by omega))
    have hfull : suffixCodes (n - n) = allCodes := by simp [suffixCodes, allCodes]
    rw [hfull, Nat.sub_self] at h0
    cases w? <;> simpa [Quantum.acceptProb, Circuit.run] using h0
  by_cases hex1 : ∃ (w : List Bool) (k : ℕ), u = w ++ true :: List.replicate k false
  · obtain ⟨w, k, hu_eq⟩ := hex1
    have hmem_iff : u ∈ paddedLang A ↔ w ∈ A := by
      rw [hu_eq]
      exact ⟨fun ⟨w', hw'A, hdec⟩ => by
          rw [decodeQueryWord_append_true_replicate] at hdec
          exact Option.some.inj hdec ▸ hw'A,
        fun hwA => ⟨w, hwA, decodeQueryWord_append_true_replicate w k⟩⟩
    rw [hinit (some w) ⟨k, hu_eq⟩, hmem_iff]
    exact (hcirc w.length).2.2.2.2 w rfl
  · obtain ⟨hall_f', hnot_mem⟩ := eq_replicate_false_of_not_padWord hex1
    rw [hinit none (fun i hi => hall_f' i (hu ▸ hi))]
    exact ⟨fun h => absurd h (hnot_mem A), fun _ => by norm_num⟩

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
  obtain ⟨hWq_lo, hgsq_len, hgsq_wf, hgsq_dec⟩ :=
    exists_amplified_gateCodes (m := T n + 3) hw0_lo hgs0_wf hgs0_dec
  set Wq := Amplify.width w0 (12 * (T n + 3)) (6 * (T n + 3))
  set gsq := Amplify.codes (T n + 1) w0 (12 * (T n + 3)) (6 * (T n + 3)) gs0
  have hgsq_le : gsq.length ≤ sAmp := by
    rw [hgsq_len]
    have := Nat.mul_le_mul_left (12 * (T n + 3)) hgs0_len
    omega
  set Wp := n + T n + Gp n + 1
  set Sstep := Wp + Wq + 2
  let base : ℕ → ℕ := fun i => n + T n + i * Sstep
  let qOff : ℕ → ℕ := fun i => base i + Wp
  let isQWire : ℕ → ℕ := fun i => base i + Wp + Wq
  let rawAns : ℕ → ℕ := fun i => base i + Wp + Wq + 1
  set finBase : ℕ := n + T n + T n * Sstep
  set finOut : ℕ := finBase + Wp
  set N : ℕ := finOut + 1
  have hbase_ge (i : ℕ) : n + T n ≤ base i := Nat.le_add_right _ _
  have hWq_ge : T n + 1 ≤ Wq := le_trans (le_max_left _ _) hWq_lo
  have hbase_step (i : ℕ) : base (i + 1) = base i + Sstep := by
    dsimp only [base]
    rw [Nat.add_mul, one_mul]
    omega
  have hbase_le (i : ℕ) (hi : i ≤ T n) : base i ≤ finBase :=
    Nat.add_le_add_left (Nat.mul_le_mul_right Sstep hi) _
  have hqOff_eq (i : ℕ) : qOff i = base i + Wp := rfl
  have hisQ_eq (i : ℕ) : isQWire i = base i + Wp + Wq := rfl
  have hraw_eq (i : ℕ) : rawAns i = base i + Wp + Wq + 1 := rfl
  have hfin_ge : n + T n ≤ finBase := Nat.le_add_right _ _
  let outL (i : ℕ) : List ℕ := (List.range (T n + 1)).map (· + qOff i) ++ [isQWire i]
  let stepPrep (i : ℕ) : List GateCode :=
    shiftRevCodes (List.range (n + T n)) (outL i) (base i) (prepC (n, i)).code
  let stepCodes (i : ℕ) : List GateCode :=
    stepPrep i ++ gsq.map (shift (qOff i)) ++
      [(false, rawAns i, [qOff i]), (false, n + i, [isQWire i, rawAns i])]
  let finCodes : List GateCode :=
    shiftRevCodes (List.range (n + T n)) [finOut] finBase (finC n).code ++ swapCodes finOut
  let allCodes : List GateCode := (List.range (T n)).flatMap stepCodes ++ finCodes
  have hfin_cl : IsClassical N finCodes :=
    isClassical_shiftRevCodes_range_swap hfin_ge
      (by have := hfin_le n; omega) (by omega)
  have houtL_get (i j : ℕ) (hj : j < T n + 2) :
      (outL i).getD j 0 = if j < T n + 1 then j + qOff i else isQWire i := by
    dsimp only [outL]
    split_ifs with h1
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [h1]),
        List.getElem_map, List.getElem_range]
    · obtain rfl : j = T n + 1 := by omega
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
      simp
  have houtL_bounds (i : ℕ) (hi : i < T n) :
      ∀ j < (outL i).length, (outL i).getD j 0 < N ∧
        ∀ r ≤ (List.range (n + T n)).length + (prepC (n, i)).code.1.length,
          (outL i).getD j 0 ≠ base i + r := by
    have hbi1 : base i + Sstep ≤ finBase := by
      rw [← hbase_step]
      exact hbase_le (i + 1) hi
    have hgp := hprep_le n i hi
    have hq := hqOff_eq i
    have hisQ := hisQ_eq i
    intro j hj
    simp only [outL, List.length_append, List.length_map, List.length_range,
      List.length_singleton] at hj
    rw [houtL_get i j hj]
    split_ifs with h1 <;>
      exact ⟨by omega, fun r hr => by
        rw [List.length_range] at hr
        omega⟩
  have hprep_cl (i : ℕ) (hi : i < T n) : IsClassical N (stepPrep i) := by
    have hbi1 : base i + Sstep ≤ finBase := by
      rw [← hbase_step]
      exact hbase_le (i + 1) hi
    have hgp := hprep_le n i hi
    have hbi_ge := hbase_ge i
    have hlen_r : (List.range (n + T n)).length = n + T n := List.length_range
    refine isClassical_shiftRevCodes _ _ _ _ (by omega)
      (fun j hj => by
        simp only [List.length_range] at hj
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_range]
        exact ⟨by omega, fun r _ => by omega⟩)
      (houtL_bounds i hi)
  have hstep_wf (i : ℕ) (hi : i < T n) : ∀ g ∈ stepCodes i, g.WellFormed N := by
    have hbi_ge := hbase_ge i
    have hbi1 : base i + Sstep ≤ finBase := by
      rw [← hbase_step]
      exact hbase_le (i + 1) hi
    have hq := hqOff_eq i
    have hisQ := hisQ_eq i
    have hraw := hraw_eq i
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact (hprep_cl i hi g hg).2
      · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        exact (hgsq_wf g₀ hg₀).shift (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact wellFormed_cnot (by omega) (by omega) (by omega)
      · exact wellFormed_toffoli (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlen_all : allCodes.length ≤
      T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2) + (n + T n + 3 * Gp n + 1 + 3) := by
    have hflat : ((List.range (T n)).flatMap stepCodes).length ≤
        T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2) := by
      rw [List.length_flatMap]
      calc ((List.range (T n)).map fun i => (stepCodes i).length).sum
          ≤ ((List.range (T n)).map fun _ =>
              (n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2).sum := List.sum_le_sum fun i hi => by
            have h1 := length_shiftRevCodes_le (List.range (n + T n)) (outL i) (base i)
              (prepC (n, i)).code
            have := hprep_le n i (List.mem_range.mp hi)
            simp only [stepCodes, stepPrep, outL, List.length_append, List.length_map,
              List.length_range, List.length_cons, List.length_nil] at h1 ⊢
            omega
        _ = T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2) := by
            simp [List.map_const', List.sum_replicate]
    have hfin_len : finCodes.length ≤ n + T n + 3 * Gp n + 1 + 3 := by
      have h1 := length_shiftRevCodes_le (List.range (n + T n)) [finOut] finBase (finC n).code
      have := hfin_le n
      simp only [finCodes, List.length_append, List.length_range, List.length_singleton,
        swapCodes, length_swapWireCodes] at h1 ⊢
      omega
    rw [List.length_append]
    omega
  refine ⟨N, allCodes, by omega, hlen_all, fun g hg => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      exact hstep_wf i (List.mem_range.mp hi) g hg
    · exact (hfin_cl g hg).2
  set canon := M.oracleReplies g (T n) x
  have hcanon_len : canon.length = T n := M.length_oracleReplies g (T n) x
  set goalVal : ℝ := if x ∈ L then 1 else 0
  set ε : ℝ := ((2 : ℝ) ^ (T n + 3))⁻¹
  have hε_nn : 0 ≤ ε := by positivity
  let suffixCodes (i : ℕ) : List GateCode :=
    ((List.range (T n - i)).map (· + i)).flatMap stepCodes ++ finCodes
  have hstep_disj (i : ℕ) (hi : i < T n) (j : ℕ) (hj : i < j) (hjn : j < T n) :
      ∀ g ∈ stepCodes j, (∀ r < Wq, target g ≠ qOff i + r) ∧
        ∀ c ∈ controls g, ∀ r < Wq, c ≠ qOff i + r := by
    have hq_i := hqOff_eq i
    have hq_j := hqOff_eq j
    have hisQ_j := hisQ_eq j
    have hraw_j := hraw_eq j
    have hbi_ge := hbase_ge i
    have hlt : qOff i + Wq ≤ base j := by
      have h1 : base (i + 1) ≤ base j := Nat.add_le_add_left (Nat.mul_le_mul_right Sstep hj) _
      rw [hbase_step] at h1
      omega
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · refine shiftRevCodes_disj (fun a ha => by
            have := List.mem_range.mp ha
            omega) hlt (fun a ha => ?_) g hg
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
          omega
        · rw [List.mem_singleton.mp ha]
          omega
      · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
        rcases g₀ with ⟨b, t, cs⟩
        exact ⟨fun r hr => by
            simp only [shift, GateCode.relabel, target_mk]
            omega,
          fun c hc r hr => by
            simp only [shift, GateCode.relabel, controls_mk, List.mem_map] at hc
            obtain ⟨c', _, rfl⟩ := hc
            omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨fun r hr => by simp only [target_mk]; omega, fun c hc r hr => by
          rw [List.mem_singleton.mp hc]
          omega⟩
      · exact ⟨fun r hr => by simp only [target_mk]; omega, fun c hc r hr => by
          simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> omega⟩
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
      intro _ X hXx hXc _ hXbase
      have hsuf0 : suffixCodes (T n - 0) = finCodes := by simp [suffixCodes]
      have hbase0 : base (T n - 0) = finBase := by simp [base, finBase]
      let xFin : Fin (n + T n) → Bool := fun j => (x ++ canon)[j.val]'(by simp [hx, hcanon_len])
      have hxof : List.ofFn xFin = x ++ canon :=
        List.ext_getElem (by simp [hx, hcanon_len]) fun j hj _ => by
          simp only [List.getElem_ofFn, xFin]
      have hxFin : (List.range (n + T n)).map (readBit X) = List.ofFn xFin := by
        rw [hxof]
        refine List.ext_getElem (by simp [hx, hcanon_len]) fun j hj _ => ?_
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range]
        by_cases h1 : j < n
        · rw [List.getElem_append_left (by omega), hXx j h1, List.getD_eq_getElem _ _ (by omega)]
        · have hXc' : readBit X j = canon.getD (j - n) false := by
            simpa only [show n + (j - n) = j by omega] using hXc (j - n) (by omega)
          rw [List.getElem_append_right (by omega), hXc',
            List.getD_eq_getElem canon false (by omega)]
          congr 1
          simp only [hx]
      have hfin_len := hfin_le n
      rw [hsuf0, eval_shiftRevCodes_range_swap (finC n) hfin_ge (by omega) (by omega) X
        (fun p hp1 hp2 => hXbase p (by rw [hbase0]; exact hp1) hp2) xFin hxFin,
        hfinC_sem n xFin 0, hxof]
      simp only [List.take_left' hx, List.drop_left' hx, List.take_of_length_le hcanon_len.le,
        hL_iff x, hx, show ((0 : Fin 1) : ℕ) = 0 from rfl, List.getD_cons_zero,
        decide_eq_true_eq, canon, goalVal]
      split_ifs <;> simp
    | succ m ih =>
      intro hm X hXx hXc hXrem hXbase
      set i := T n - (m + 1)
      have hin : i < T n := by omega
      have hsucc : T n - m = i + 1 := by omega
      have hbi_ge := hbase_ge i
      have hbi1 : base i + Sstep ≤ finBase := by
        rw [← hbase_step]
        exact hbase_le (i + 1) hin
      have hgp := hprep_le n i hin
      have hq := hqOff_eq i
      have hisQ_w := hisQ_eq i
      have hraw := hraw_eq i
      have hsplit : suffixCodes i = stepPrep i ++ (gsq.map (shift (qOff i)) ++
          (false, rawAns i, [qOff i]) :: (false, n + i, [isQWire i, rawAns i]) ::
          suffixCodes (i + 1)) := by
        simp only [suffixCodes, show T n - i = m + 1 by omega, show T n - (i + 1) = m by omega,
          range_map_add_cons, List.flatMap_cons, stepCodes, List.append_assoc, List.cons_append,
          List.nil_append]
      rw [hsplit, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.eval_ofCodes_ket (hprep_cl i hin)]
      set X1 := classicalRun (stepPrep i) X
      have houtL_len : (outL i).length = T n + 2 := by simp [outL]
      have houtL_nd : (outL i).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_range.map (fun _ _ h => Nat.add_right_cancel h),
          List.nodup_singleton _, fun a ha b hb => ?_⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_singleton.mp hb]
        have := List.mem_range.mp hr
        omega
      have hlen_range : (List.range (n + T n)).length = n + T n := List.length_range
      have hrev := readBit_classicalRun_shiftRevCodes (N := N) (List.range (n + T n)) (outL i)
        (base i) (prepC (n, i)).code (by omega)
        (fun j hj => by
          simp only [List.length_range] at hj
          rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_range]
          exact ⟨by omega, fun r _ => by omega⟩)
        (houtL_bounds i hin) houtL_nd X (fun r hr => hXbase _ (by omega) (by omega))
        (fun j hj => by
          rw [houtL_len] at hj
          rw [houtL_get i j hj]
          split_ifs <;> exact hXbase _ (by omega) (by omega))
      set ansCur : List Bool := canon.take i ++ List.replicate (T n - i) false
      have htake_len : (canon.take i).length = i := by
        rw [List.length_take]
        omega
      have hansCur_len : ansCur.length = T n := by
        simp only [ansCur, List.length_append, htake_len, List.length_replicate]
        omega
      let xFin : Fin (n + T n) → Bool := fun a => (x ++ ansCur)[a.val]'(by simp [hx, hansCur_len])
      have hxof : List.ofFn xFin = x ++ ansCur :=
        List.ext_getElem (by simp [hx, hansCur_len]) fun a ha _ => by simp [xFin]
      have hin_eq : (List.range (n + T n)).map (readBit X) = x ++ ansCur := by
        refine List.ext_getElem (by simp [hx, hansCur_len]) fun j hj _ => ?_
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getElem_map, List.getElem_range]
        by_cases h1 : j < n
        · rw [List.getElem_append_left (by omega), hXx j h1, List.getD_eq_getElem _ _ (by omega)]
        · rw [List.getElem_append_right (by omega)]
          by_cases h2 : j - n < i
          · have hXc' : readBit X j = canon.getD (j - n) false := by
              simpa only [show n + (j - n) = j by omega] using hXc (j - n) h2
            rw [hXc', List.getElem_append_left (by omega),
              List.getElem_take, List.getD_eq_getElem canon false (by omega)]
            congr 1
            omega
          · have hXr' : readBit X j = false := by
              simpa only [show n + (j - n) = j by omega] using hXrem (j - n) (by omega) (by omega)
            rw [hXr', List.getElem_append_right (by omega), List.getElem_replicate]
      have htake_ans : ansCur.take i = canon.take i := by
        rw [List.take_append_of_le_length (by omega), List.take_take, min_self]
      set cfg := M.replayPrefix x (canon.take i) i
      have hcfg_eq : cfg = M.replayPrefix x canon i := by
        dsimp only [cfg]
        rw [Turing.MultiTapePTM.replayPrefix, Turing.MultiTapePTM.replayPrefix, List.take_take,
          min_self]
      set req := M.pendingRequest cfg
      have hreq_len : req.length ≤ T n := by
        have h1 := M.length_pendingRequest_replayPrefix_le x (canon.take i) i
        exact h1.trans (by simp [htake_len]; omega)
      set isQ := (M.pendingQuery cfg).isSome
      have hprep_out (j : ℕ) (hj : j < T n + 2) :
          readBit X1 ((outL i).getD j 0) =
            (encodeQueryWord (T n + 1) req ++ [isQ]).getD j false := by
        have hlen_j : j < (outL i).length := by omega
        rw [hrev.1 j hlen_j, hin_eq,
          show (prepC (n, i)).code.2.getD j 0 = ((prepC (n, i)).outputs ⟨j, hj⟩).toNat from by
            rw [show (prepC (n, i)).code.2 =
                List.ofFn fun a : Fin (T n + 2) => ((prepC (n, i)).outputs a).toNat from rfl,
              List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn],
          ← hxof, ← Circuits.Circuit.eval_eq_evalOutput, hprepC_sem (n, i) xFin ⟨j, hj⟩, hxof]
        simp only [List.take_left' hx, List.drop_left' hx, List.take_of_length_le hansCur_len.le,
          htake_ans, cfg, req, isQ]
      have hX1_isQ : readBit X1 (isQWire i) = isQ := by
        have h := hprep_out (T n + 1) (by omega)
        rw [houtL_get i (T n + 1) (by omega), ite_eq_right (by omega),
          List.getD_eq_getElem _ _ (by simp [length_encodeQueryWord]),
          List.getElem_append_right (by rw [length_encodeQueryWord])] at h
        simpa [length_encodeQueryWord] using h
      have hX1_off (p : ℕ) (hp : p < base i ∨ rawAns i ≤ p ∨
          (qOff i + (T n + 1) ≤ p ∧ p < isQWire i)) : readBit X1 p = readBit X p := by
        refine hrev.2 p (fun hmem => ?_) (by
          rcases hp with h | h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr (by omega)
          · exact Or.inr (by omega))
        rcases List.mem_append.mp hmem with hmem | hmem
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
          have := List.mem_range.mp hr
          omega
        · rw [List.mem_singleton.mp hmem] at hp
          omega
      have hraw_lt : rawAns i < N := by omega
      have hX1_raw : X1 ⟨rawAns i, hraw_lt⟩ = false := by
        rw [← readBit_of_lt X1 hraw_lt, hX1_off _ (Or.inr (Or.inl le_rfl))]
        exact hXbase _ (by omega) hraw_lt
      set restCodes : List GateCode :=
        (false, n + i, [isQWire i, rawAns i]) :: suffixCodes (i + 1)
      have hrest_disj : ∀ g ∈ restCodes,
          (∀ r < Wq, target g ≠ qOff i + r) ∧ ∀ c ∈ controls g, ∀ r < Wq, c ≠ qOff i + r := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨fun r hr => by simp only [target_mk]; omega, fun c hc r hr => by
            simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> omega⟩
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
            have := List.mem_range.mp hr
            exact hstep_disj i hin _ (by omega) (by omega) g hg
          · exact shiftRevCodes_swapCodes_disj (fun a ha => by
                have := List.mem_range.mp ha
                omega)
              (by omega) (by omega) (by omega) g hg
      have hqOff_end : qOff i + Wq ≤ N := by omega
      rw [measureProb_disjoint_oracle_step (lt_of_lt_of_le (by omega) hWq_lo)
        (by omega) hqOff_end hraw_lt (fun r hr => by omega) hgsq_wf hrest_disj X1 hX1_raw]
      have hX1_qIn : X1 ∘ blockEmb (qOff i) hqOff_end =
          inputState Wq (encodeQueryWord (T n + 1) req) := by
        have hlen_enc : (encodeQueryWord (T n + 1) req).length = T n + 1 :=
          length_encodeQueryWord (T n + 1) req
        have hpad_le : (encodeQueryWord (T n + 1) req).length ≤ Wq := hlen_enc.le.trans hWq_ge
        refine funext_readBit fun r => ?_
        by_cases hr : r < Wq
        · rw [readBit_of_lt _ hr, Function.comp_apply,
            ← readBit_fin X1 (blockEmb (qOff i) hqOff_end ⟨r, hr⟩), blockEmb_apply_val,
            readBit_inputState hpad_le]
          dsimp only
          by_cases hr1 : r < T n + 1
          · have h := hprep_out r (by omega)
            have hlen_app : (encodeQueryWord (T n + 1) req ++ [isQ]).length = T n + 2 := by
              rw [List.length_append, hlen_enc, List.length_singleton]
            rw [houtL_get i r (by omega), ite_eq_left hr1,
              List.getD_eq_getElem _ _ (by omega),
              List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ _ (by omega)] at h
            simpa only [Nat.add_comm (qOff i) r] using h
          · rw [hX1_off _ (Or.inr (Or.inr ⟨by omega, by omega⟩)), hXbase _ (by omega) (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            rfl
        · rw [readBit_of_le _ (not_lt.mp hr), readBit_of_le _ (not_lt.mp hr)]
      rw [hX1_qIn]
      set pQ := Quantum.acceptProb Wq gsq (encodeQueryWord (T n + 1) req)
      have htof_cl : IsClassical N [(false, n + i, [isQWire i, rawAns i])] := fun g hg => by
        rw [List.mem_singleton.mp hg]
        exact ⟨rfl, wellFormed_toffoli (by omega) (by omega) hraw_lt (by omega) (by omega)
          (by omega)⟩
      have hbranch (b : Bool) :
          let Xb := if b then Function.update X1 ⟨rawAns i, hraw_lt⟩ true else X1
          let Yb := classicalRun [(false, n + i, [isQWire i, rawAns i])] Xb
          measureProb (Circuit.eval (Circuit.ofCodes N restCodes) (ket Xb)) (accepting N) =
            measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1))) (ket Yb))
              (accepting N) ∧
          ((isQ && b) = canon.getD i false →
            |measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1))) (ket Yb))
              (accepting N) - goalVal| ≤ (m : ℝ) * ε) := by
        dsimp only
        set Xb := if b then Function.update X1 ⟨rawAns i, hraw_lt⟩ true else X1
        set Yb := classicalRun [(false, n + i, [isQWire i, rawAns i])] Xb
        have hXb_ne (p : ℕ) (hp : p ≠ rawAns i) : readBit Xb p = readBit X1 p := by
          cases b
          · rfl
          · by_cases hpN : p < N
            · have hne : (⟨p, hpN⟩ : Fin N) ≠ ⟨rawAns i, hraw_lt⟩ := by simp [Fin.ext_iff, hp]
              simp only [Xb, ↓reduceIte, readBit_of_lt _ hpN, Function.update_of_ne hne]
            · simp only [Xb, ↓reduceIte, readBit_of_le _ (not_lt.mp hpN)]
        have hYb_ne (p : ℕ) (hp : p ≠ n + i) : readBit Yb p = readBit Xb p := by
          simp [Yb, classicalRun_cons, classicalRun_nil, readBit_classicalStep, hp]
        have hYb_i : readBit Yb (n + i) = (isQ && b) := by
          have hXb_raw : readBit Xb (rawAns i) = b := by
            cases b
            · simp only [Xb, Bool.false_eq_true, ↓reduceIte]
              rw [readBit_of_lt X1 hraw_lt]
              exact hX1_raw
            · simp only [Xb, ↓reduceIte]
              rw [readBit_of_lt _ hraw_lt, Function.update_self]
          simp only [Yb, classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
            controls_mk, List.all_cons, List.all_nil, Bool.and_true, show n + i < N by omega,
            and_true, decide_true, Bool.true_and, hXb_ne (isQWire i) (by omega),
            hX1_isQ, hXb_raw, hXb_ne (n + i) (by omega),
            hX1_off (n + i) (Or.inl (by omega)), hXrem i le_rfl hin, Bool.false_xor]
        refine ⟨by rw [show restCodes = [(false, n + i, [isQWire i, rawAns i])] ++
            suffixCodes (i + 1) from rfl, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
            Circuit.eval_ofCodes_ket htof_cl], fun hmatch => ?_⟩
        have h := ih (by omega) Yb
          (fun j hj => by
            rw [hYb_ne j (by omega), hXb_ne j (by omega),
              hX1_off j (Or.inl (by omega)), hXx j hj])
          (fun j hj => by
            rw [hsucc] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rw [hYb_ne (n + j) (by omega), hXb_ne (n + j) (by omega),
                hX1_off (n + j) (Or.inl (by omega)), hXc j hlt]
            · rw [hYb_i, hmatch])
          (fun j hj1 hj2 => by
            rw [hsucc] at hj1
            rw [hYb_ne (n + j) (by omega), hXb_ne (n + j) (by omega),
              hX1_off (n + j) (Or.inl (by omega)), hXrem j (by omega) hj2])
          (fun p hp1 hp2 => by
            rw [hsucc, hbase_step] at hp1
            rw [hYb_ne p (by omega), hXb_ne p (by omega),
              hX1_off p (Or.inr (Or.inl (by omega))), hXbase p (by omega) hp2])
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
        have ht0 : 0 ≤ goalVal := by
          dsimp only [goalVal]
          split_ifs <;> norm_num
        have ht1 : goalVal ≤ 1 := by
          dsimp only [goalVal]
          split_ifs <;> norm_num
        rw [abs_le]
        constructor <;> linarith
      have hcanon_i : canon.getD i false = if isQ then g req else false := by
        simpa only [canon, isQ, req, hcfg_eq] using M.getD_oracleReplies g (T n) x i hin
      change |pQ * _ + (1 - pQ) * _ - goalVal| ≤ _
      refine abs_bernoulli_sub_le (acceptProb_nonneg _ _ _) (acceptProb_le_one _ _ _) hε_nn
        (hprob_bd _) (hprob_bd _) ?_
      cases hisQ : isQ
      · refine Or.inl ⟨hbt_ih ?_, hbf_ih ?_⟩
        · rw [hcanon_i, hisQ]
          rfl
        · rw [hcanon_i, hisQ]
          rfl
      · have hdec := hgsq_dec (encodeQueryWord (T n + 1) req) (length_encodeQueryWord (T n + 1) req)
        have hreq_lt : req.length < T n + 1 := Nat.lt_succ_of_le hreq_len
        refine Or.inr ⟨g req, ?_, ?_⟩
        · cases hg : g req
          · refine hbf_ih ?_
            rw [hcanon_i, hisQ, hg]
            rfl
          · refine hbt_ih ?_
            rw [hcanon_i, hisQ, hg]
            rfl
        · by_cases hreqA : req ∈ A
          · have hgt : g req = true := (hg_def req).trans (decide_eq_true hreqA)
            have hp_ge : 1 - ε ≤ pQ :=
              hdec.1 ((encodeQueryWord_mem_paddedLang_iff hreq_lt).mpr hreqA)
            simp only [hgt, ↓reduceIte]
            linarith
          · have hgf : g req = false := (hg_def req).trans (decide_eq_false hreqA)
            have hp_le : pQ ≤ ε := hdec.2 (mt (encodeQueryWord_mem_paddedLang_iff hreq_lt).mp hreqA)
            simpa only [hgf, Bool.false_eq_true, ↓reduceIte] using hp_le
  have hbase0_ge := hbase_ge (T n - T n)
  have h0 := hind (T n) le_rfl (inputState N x)
    (fun j hj => by rw [readBit_inputState (by omega)]) (fun j hj => by omega)
    (fun j _ hj => readBit_inputState_of_le (by omega))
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
  constructor
  · intro hxL
    rw [show goalVal = 1 from ite_eq_left hxL] at habs
    change 2 / 3 ≤ measureProb (Circuit.eval (Circuit.ofCodes N allCodes)
      (ket (inputState N x))) (accepting N)
    linarith
  · intro hxL
    rw [show goalVal = 0 from ite_eq_right hxL] at habs
    change measureProb (Circuit.eval (Circuit.ofCodes N allCodes)
      (ket (inputState N x))) (accepting N) ≤ 1 / 3
    linarith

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
  have hsAmp_pb : PolynomiallyBounded sAmp := by
    dsimp only [sAmp]
    have hTm := hT_pb.add (.const 3)
    have hT1 := hT_pb.add (.const 1)
    have hsAT := hsA_pb.comp hT1
    exact ((((PolynomiallyBounded.const 12).mul hTm).mul hT1).add
      (((PolynomiallyBounded.const 12).mul hTm).mul hsAT)).add
      ((((PolynomiallyBounded.const 36).mul hTm).mul
        (((PolynomiallyBounded.const 6).mul hTm).add (.const 1))).add (.const 4))
  refine ⟨fun n => T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp n + 2) +
      (n + T n + 3 * Gp n + 1 + 3),
    by
      have hstep_pb := (((PolynomiallyBounded.id.add hT_pb).add
        ((PolynomiallyBounded.const 3).mul hGp_pb)).add (hT_pb.add (.const 2))).add
        (hsAmp_pb.add (.const 2))
      have hfin_pb' := ((PolynomiallyBounded.id.add hT_pb).add
        ((PolynomiallyBounded.const 3).mul hGp_pb)).add (.const 4)
      exact (hT_pb.mul hstep_pb).add hfin_pb',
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
