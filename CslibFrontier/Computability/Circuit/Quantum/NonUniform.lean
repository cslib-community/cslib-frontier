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
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

import CslibFrontier.Computability.Circuit.Quantum.Reversible.Resources
import CslibFrontier.Computability.Circuit.Quantum.WidthCompaction
import CslibFrontier.Computability.Complexity.Classes.BQP.Time
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import Mathlib.Tactic.Linarith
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
    · rw [List.mem_singleton.mp hg]; simp [WellFormed, hw0]
  · rw [acceptProb_append_not hw0 gs x]
    constructor
    · intro hxc; linarith [(hdec x hx).2 hxc]
    · intro hxnc; linarith [(hdec x hx).1 (Set.notMem_compl_iff.mp hxnc)]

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
    rw [Circuits.Circuit.length_code_fst, hCsize]; exact hL n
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
  · intro hxL; rw [hmem.2 hxL]; norm_num
  · intro hxL; rw [Bool.eq_false_iff.mpr (mt hmem.1 hxL)]; norm_num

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

/-- **`BQP encBits ⊆ BQPPolyOn encBits`**. -/
theorem BQP_subset_BQPPolyOn_encBits : BQP encBits ⊆ BQPPolyOn encBits := fun _ hA =>
  mem_BQPPolyOn_encBits_iff.mpr (BQP_subset_BQPPoly hA)

/-! ### 2. Width compaction and non-uniform error amplification -/

/-- Adding unused ancilla wires does not change the acceptance probability of a well-formed
quantum circuit. -/
theorem acceptProb_of_le_width {w w' : ℕ} {gs : List GateCode} (hw : 0 < w) (hle : w ≤ w')
    (hwf : ∀ g ∈ gs, g.WellFormed w) {x : List Bool} (hx : x.length ≤ w) :
    Quantum.acceptProb w' gs x = Quantum.acceptProb w gs x := by
  have hmap : gs = gs.map (shift 0) := (List.map_id'' GateCode.shift_zero gs).symm
  have h0 : 0 + w ≤ w' := by omega
  have heq : Circuit.ofCodes w' gs = (Circuit.ofCodes w gs).mapWires (blockEmb 0 h0) := by
    conv_lhs => rw [hmap]
    exact Circuit.ofCodes_map_shift h0 hwf
  have hin : inputState w' x ∘ blockEmb 0 h0 = inputState w x := by
    refine funext_readBit fun i => ?_
    by_cases hi : i < w
    · rw [readBit_of_lt _ hi, Function.comp_apply,
        ← readBit_fin (inputState w' x) (blockEmb 0 h0 ⟨i, hi⟩), blockEmb_apply_val,
        readBit_inputState (hx.trans hle), readBit_inputState hx]
      simp
    · rw [readBit_of_le _ (not_lt.mp hi), readBit_of_le _ (not_lt.mp hi)]
  unfold Quantum.acceptProb Circuit.run measureProb
  rw [heq]
  have hacc_w' : accepting w' = Finset.univ.filter (· ∈ accepting w') := by ext; simp
  have hacc_w : accepting w = Finset.univ.filter (· ∈ accepting w) := by ext; simp
  conv_lhs => rw [hacc_w', Finset.sum_filter]
  conv_rhs => rw [hacc_w, Finset.sum_filter]
  have hterm (Y : Fin w' → Bool) :
      (if Y ∈ accepting w' then
        ‖(Circuit.eval ((Circuit.ofCodes w gs).mapWires (blockEmb 0 h0))
            (ket (inputState w' x))).ofLp Y‖ ^ 2 else 0) =
      if AgreeOff (blockEmb 0 h0) Y (inputState w' x) then
        if Y ∘ blockEmb 0 h0 ∈ accepting w then
          ‖(Circuit.eval (Circuit.ofCodes w gs) (ket (inputState w x))).ofLp
            (Y ∘ blockEmb 0 h0)‖ ^ 2 else 0
      else 0 := by
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, hin]
    have hacc_iff : Y ∈ accepting w' ↔ Y ∘ blockEmb 0 h0 ∈ accepting w := by
      rw [mem_accepting (lt_of_lt_of_le hw hle), mem_accepting hw]
      rfl
    by_cases hA : AgreeOff (blockEmb 0 h0) Y (inputState w' x)
    · simp only [hA, ↓reduceIte, hacc_iff, Circuit.eval_ket_apply]
    · simp only [hA, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, ite_self]
  simp_rw [hterm]
  exact sum_agreeOff_comp (blockEmb 0 h0) (inputState w' x) fun z =>
    if z ∈ accepting w then
      ‖(Circuit.eval (Circuit.ofCodes w gs) (ket (inputState w x))).ofLp z‖ ^ 2 else 0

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

private theorem length_counter_codes_le (base T : ℕ) (src : ℕ → ℕ) (k : ℕ) :
    (Counter.codes base T src k).length = 1 + k * (3 * T) := by
  unfold Counter.codes Counter.stage
  rw [List.length_cons, List.length_flatMap]
  have hmap : ((List.range k).map fun s =>
      ((List.range T).flatMap fun i =>
        [((false, Counter.level base T (s + 1) i, [Counter.level base T s i]) : GateCode),
          (false, Counter.level base T (s + 1) i, [src s, Counter.below base T s i]),
          (false, Counter.level base T (s + 1) i, [src s, Counter.level base T s i])]).length) =
      List.replicate k (3 * T) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_replicate, List.length_flatMap, List.map_const',
      List.length_range, List.length_cons, List.length_nil, List.sum_replicate, smul_eq_mul]
    ring
  rw [hmap, List.sum_replicate, smul_eq_mul]; omega

/-- Explicit gate-count formula for `Amplify.codes`. -/
theorem length_amplify_codes (n w k t : ℕ) (gs : List GateCode) :
    (Amplify.codes n w k t gs).length = k * n + k * gs.length + 3 * k * (t + 1) + 4 := by
  unfold Amplify.codes Amplify.copyCodes Amplify.copiesCodes
  rw [List.length_append, List.length_append, List.length_append, length_counter_codes_le]
  have hcopy : ((List.range k).flatMap fun j =>
      (List.range n).map fun i => ((false, i + (j + 1) * w, [i]) : GateCode)).length = k * n := by
    rw [List.length_flatMap]
    have hm : ((List.range k).map fun j =>
        ((List.range n).map fun i => ((false, i + (j + 1) * w, [i]) : GateCode)).length) =
        List.replicate k n := by
      refine List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hcopies : ((List.range k).flatMap fun j => gs.map (shift ((j + 1) * w))).length =
      k * gs.length := by
    rw [List.length_flatMap]
    have hm : ((List.range k).map fun j => (gs.map (shift ((j + 1) * w))).length) =
        List.replicate k gs.length := by
      refine List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hswap : (swapCodes (Amplify.answer w k t)).length = 3 := by
    simp [swapCodes, swapWireCodes]
  rw [hcopy, hcopies, hswap]; ring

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
      length_amplify_codes n w (12 * m) (6 * m) gs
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
      have h12 : 12 * m = 2 * (6 * m) := by ring
      rw [h12, hprob]
      linarith
    · intro hxL
      have hle : p ≤ 1 / 3 := (hdec x hx).2 hxL
      have hbad := sum_prod_le_of_card_filter_le (fun c : Bool => if c then p else 1 - p) hq
        (hsum_bern p) {false} (by simpa using (by linarith : (2 : ℝ) ≤ 3 * (1 - p))) (6 * m)
      simp only [Finset.mem_singleton] at hbad
      have h12 : 12 * m = 2 * (6 * m) := by ring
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

/-! ### 3. Deferred-measurement decoherence lemma for disjoint quantum oracle calls -/

/-- Invariance of a circuit `rest` that never touches the block `o .. o + w - 1`. -/
theorem eval_ofCodes_glue_of_disjoint {N o w : ℕ} (ho : o + w ≤ N)
    {rest : List GateCode} (hrest_wf : ∀ g ∈ rest, g.WellFormed N)
    (hrest_disj : ∀ g ∈ rest,
      (∀ i < w, target g ≠ o + i) ∧ ∀ c ∈ controls g, ∀ i < w, c ≠ o + i)
    (u : Fin w → Bool) (Z Y : Fin N → Bool) :
    (Circuit.eval (Circuit.ofCodes N rest) (ket (glue (blockEmb o ho) u Z))).ofLp Y =
      if Y ∘ blockEmb o ho = u then
        (Circuit.eval (Circuit.ofCodes N rest) (ket Z)).ofLp
          (glue (blockEmb o ho) (Z ∘ blockEmb o ho) Y)
      else 0 := by
  have hgate_comm : ∀ (pg : PlacedGate N),
      (∀ (j : Fin pg.arity) (i : Fin w), pg.wires j ≠ blockEmb o ho i) →
      ∀ (u : Fin w → Bool) (Z Y : Fin N → Bool),
        (pg.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) Y (glue (blockEmb o ho) u Z) =
          if Y ∘ blockEmb o ho = u then
            (pg.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
              (glue (blockEmb o ho) (Z ∘ blockEmb o ho) Y) Z
          else 0 := by
    intro pg hpg u Z Y
    rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply]
    have hdisj (i : Fin w) : ¬ ∃ j, pg.wires j = blockEmb o ho i := fun ⟨j, hj⟩ => hpg j i hj
    have hwires_eq (W₁ W₂ : Fin N → Bool) (h : ∀ j, W₁ (pg.wires j) = W₂ (pg.wires j)) :
        W₁ ∘ pg.wires = W₂ ∘ pg.wires := funext h
    have hgl_w (v : Fin w → Bool) (W : Fin N → Bool) (j : Fin pg.arity) :
        glue (blockEmb o ho) v W (pg.wires j) = W (pg.wires j) :=
      glue_of_not _ _ _ fun i hi => hpg j i hi.symm
    by_cases hYu : Y ∘ blockEmb o ho = u
    · rw [ite_eq_left hYu]
      have hcond : (∀ q, (¬∃ j, pg.wires j = q) → Y q = glue (blockEmb o ho) u Z q) ↔
          (∀ q, (¬∃ j, pg.wires j = q) → glue (blockEmb o ho) (Z ∘ blockEmb o ho) Y q = Z q) := by
        refine forall_congr' fun q => imp_congr_right fun _ => ?_
        by_cases hqb : ∃ i, blockEmb o ho i = q
        · obtain ⟨i, rfl⟩ := hqb
          simp only [glue_apply_emb, Function.comp_apply, ← hYu]
        · rw [glue_of_not _ _ _ (forall_not_of_not_exists hqb),
            glue_of_not _ _ _ (forall_not_of_not_exists hqb)]
      refine if_congr hcond ?_ rfl
      rw [hwires_eq (glue (blockEmb o ho) u Z) Z fun j => hgl_w u Z j,
        hwires_eq (glue (blockEmb o ho) (Z ∘ blockEmb o ho) Y) Y fun j =>
          hgl_w (Z ∘ blockEmb o ho) Y j]
    · rw [ite_eq_right hYu, ite_eq_right]
      intro h; apply hYu; funext i
      simpa only [Function.comp_apply, glue_apply_emb] using h (blockEmb o ho i) (hdisj i)
  suffices ∀ (C : Circuit N), (∀ pg ∈ C, ∀ j i, pg.wires j ≠ blockEmb o ho i) →
      ∀ (u : Fin w → Bool) (Z Y : Fin N → Bool),
        (Circuit.matrix C : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) Y (glue (blockEmb o ho) u Z) =
          if Y ∘ blockEmb o ho = u then
            (Circuit.matrix C : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
              (glue (blockEmb o ho) (Z ∘ blockEmb o ho) Y) Z
          else 0 by
    rw [Circuit.eval_ket_apply, Circuit.eval_ket_apply]
    refine this (Circuit.ofCodes N rest) ?_ u Z Y
    intro pg hpg j i hij
    obtain ⟨g, hg, hto⟩ := List.mem_filterMap.mp hpg
    obtain ⟨ht_ne, hcs_ne⟩ := hrest_disj g hg
    have hwf := hrest_wf g hg
    have hval : (pg.wires j).val = o + i.val := by
      simpa [Nat.add_comm] using congrArg Fin.val hij
    match g, hwf, hto with
    | (true, t, []), ⟨ht, _⟩, hto =>
      simp only [toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at hto
      subst hto; fin_cases j
      exact ht_ne i.val i.isLt hval
    | (true, _, _ :: _), ⟨_, hne⟩, _ => exact absurd hne (List.cons_ne_nil _ _)
    | (false, t, []), ⟨_, _, hlt⟩, hto =>
      have ht := hlt t List.mem_cons_self
      simp only [toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at hto
      subst hto; fin_cases j
      exact ht_ne i.val i.isLt hval
    | (false, t, [c]), ⟨_, hnd, hlt⟩, hto =>
      have ht := hlt t (by simp); have hc := hlt c (by simp)
      have hct : c ≠ t := by
        simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
        exact Ne.symm hnd.1
      simp only [toPlacedGate?, dite_eq_left (show c < N ∧ t < N ∧ c ≠ t from ⟨hc, ht, hct⟩),
        Option.some.injEq] at hto
      subst hto; fin_cases j
      · exact hcs_ne c List.mem_cons_self i.val i.isLt hval
      · exact ht_ne i.val i.isLt hval
    | (false, t, [c₁, c₂]), ⟨_, hnd, hlt⟩, hto =>
      have ht := hlt t (by simp); have hc₁ := hlt c₁ (by simp); have hc₂ := hlt c₂ (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or] at hnd
      have hcond : c₁ < N ∧ c₂ < N ∧ t < N ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t :=
        ⟨hc₁, hc₂, ht, hnd.2, Ne.symm hnd.1.1, Ne.symm hnd.1.2⟩
      simp only [toPlacedGate?, dite_eq_left hcond, Option.some.injEq] at hto
      subst hto; fin_cases j
      · exact hcs_ne c₁ (by simp) i.val i.isLt hval
      · exact hcs_ne c₂ (by simp) i.val i.isLt hval
      · exact ht_ne i.val i.isLt hval
    | (false, _, _ :: _ :: _ :: _), ⟨hlen, _, _⟩, _ => simp at hlen
  intro C hC
  induction C with
  | nil =>
    intro u Z Y
    simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    by_cases hYu : Y ∘ blockEmb o ho = u
    · rw [ite_eq_left hYu]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · subst h; funext q
        by_cases hqb : ∃ i, blockEmb o ho i = q
        · obtain ⟨i, rfl⟩ := hqb; simp
        · rw [glue_of_not _ _ _ (forall_not_of_not_exists hqb),
            glue_of_not _ _ _ (forall_not_of_not_exists hqb)]
      · funext q
        by_cases hqb : ∃ i, blockEmb o ho i = q
        · obtain ⟨i, rfl⟩ := hqb; simpa [glue_apply_emb] using congrFun hYu i
        · have hq := congrFun h q
          rw [glue_of_not _ _ _ (forall_not_of_not_exists hqb)] at hq ⊢
          exact hq
    · rw [ite_eq_right hYu, ite_eq_right]
      intro h; exact hYu (by rw [h, glue_comp])
  | cons pg C ih =>
    intro u Z Y
    simp only [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    have hC' := ih fun g hg => hC g (List.mem_cons_of_mem _ hg)
    have hpg' := hgate_comm pg (hC pg List.mem_cons_self)
    simp_rw [hpg' u Z, mul_ite, mul_zero, ← Finset.sum_filter]
    have hgl_glue (v₁ v₂ : Fin w → Bool) (W : Fin N → Bool) :
        glue (blockEmb o ho) v₁ (glue (blockEmb o ho) v₂ W) = glue (blockEmb o ho) v₁ W := by
      funext q
      by_cases hqb : ∃ i, blockEmb o ho i = q
      · obtain ⟨i, rfl⟩ := hqb; simp
      · rw [glue_of_not _ _ _ (forall_not_of_not_exists hqb),
          glue_of_not _ _ _ (forall_not_of_not_exists hqb),
          glue_of_not _ _ _ (forall_not_of_not_exists hqb)]
    have hgl_self (W : Fin N → Bool) : glue (blockEmb o ho) (W ∘ blockEmb o ho) W = W :=
      glue_comp_of_agreeOff (AgreeOff.refl _ _)
    have hbij :
        ∑ V ∈ Finset.univ.filter (fun V : Fin N → Bool => V ∘ blockEmb o ho = u),
          (Circuit.matrix C : Matrix _ _ ℂ) Y V *
            (pg.matrix : Matrix _ _ ℂ) (glue (blockEmb o ho) (Z ∘ blockEmb o ho) V) Z =
        ∑ W ∈ Finset.univ.filter (fun W : Fin N → Bool => W ∘ blockEmb o ho = Z ∘ blockEmb o ho),
          (if Y ∘ blockEmb o ho = u then
            (Circuit.matrix C : Matrix _ _ ℂ) (glue (blockEmb o ho) (Z ∘ blockEmb o ho) Y) W *
              (pg.matrix : Matrix _ _ ℂ) W Z
          else 0) := by
      refine Finset.sum_nbij' (fun V => glue (blockEmb o ho) (Z ∘ blockEmb o ho) V)
        (fun W => glue (blockEmb o ho) u W) (fun V _ => by simp) (fun W _ => by simp)
        (fun V hV => ?_) (fun W hW => ?_) (fun V hV => ?_)
      · rw [hgl_glue, ← (Finset.mem_filter.mp hV).2, hgl_self]
      · rw [hgl_glue, ← (Finset.mem_filter.mp hW).2, hgl_self]
      · have hVu : V = glue (blockEmb o ho) u (glue (blockEmb o ho) (Z ∘ blockEmb o ho) V) := by
          rw [hgl_glue, ← (Finset.mem_filter.mp hV).2, hgl_self]
        conv_lhs => rw [hVu]
        rw [hC' u (glue (blockEmb o ho) (Z ∘ blockEmb o ho) V) Y, glue_comp]
        split_ifs <;> simp [hgl_glue]
    rw [hbij]
    by_cases hYu : Y ∘ blockEmb o ho = u
    · rw [ite_eq_left hYu]
      simp only [hYu, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun W _ => ?_
      by_cases hWZ : W ∘ blockEmb o ho = Z ∘ blockEmb o ho
      · rw [ite_eq_left hWZ]
      · rw [ite_eq_right hWZ]
        have h0 : (pg.matrix : Matrix _ _ ℂ) W Z = 0 := by
          have := hpg' (Z ∘ blockEmb o ho) Z W
          rw [hgl_self, ite_eq_right hWZ] at this
          exact this
        rw [h0, mul_zero]
    · rw [ite_eq_right hYu]
      simp [hYu]

/-- Fiber-sum Bernoulli mixture identity for a state `Ψ` factoring across a disjoint block
`o .. o + w - 1` (`0 < o`) with unit local state `φ` and branch states `ψT`, `ψF`. -/
theorem measureProb_sum_bernoulli_of_disjoint {N o w : ℕ} (hw : 0 < w) (ho0 : 0 < o)
    (ho : o + w ≤ N) (X : Fin N → Bool) (φ : Qubits w) (hφ : ‖φ‖ = 1)
    (Ψ ψT ψF : Qubits N)
    (hamp : ∀ Y : Fin N → Bool,
      Ψ.ofLp Y = φ.ofLp (Y ∘ blockEmb o ho) *
        (if (Y ∘ blockEmb o ho) ⟨0, hw⟩ then ψT else ψF).ofLp
          (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y))
    (hzero : ∀ (b : Bool) (W : Fin N → Bool),
      W ∘ blockEmb o ho ≠ X ∘ blockEmb o ho → (if b then ψT else ψF).ofLp W = 0) :
    measureProb Ψ (accepting N) =
      measureProb φ (accepting w) * measureProb ψT (accepting N) +
        (1 - measureProb φ (accepting w)) * measureProb ψF (accepting N) := by
  unfold measureProb
  simp_rw [hamp, norm_mul, mul_pow]
  have hgl_acc (Y : Fin N → Bool) :
      Y ∈ accepting N ↔ glue (blockEmb o ho) (X ∘ blockEmb o ho) Y ∈ accepting N := by
    have h0N : 0 < N := by omega
    rw [mem_accepting h0N, mem_accepting h0N]
    have hne : ∀ i : Fin w, blockEmb o ho i ≠ ⟨0, h0N⟩ := fun i h => by
      have := congrArg Fin.val h; simp at this; omega
    rw [glue_of_not _ _ _ hne]
  have hacc_f : accepting N = Finset.univ.filter (· ∈ accepting N) := by ext; simp
  conv_lhs => rw [hacc_f, Finset.sum_filter]
  have hsplit_Y :
      (∑ Y : Fin N → Bool, if Y ∈ accepting N then
          ‖φ.ofLp (Y ∘ blockEmb o ho)‖ ^ 2 *
            ‖(if (Y ∘ blockEmb o ho) ⟨0, hw⟩ then ψT else ψF).ofLp
              (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)‖ ^ 2 else 0) =
      ∑ u : Fin w → Bool, ‖φ.ofLp u‖ ^ 2 *
        ∑ Y ∈ Finset.univ.filter (fun Y : Fin N → Bool => Y ∘ blockEmb o ho = u),
          if Y ∈ accepting N then
            ‖(if u ⟨0, hw⟩ then ψT else ψF).ofLp
              (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)‖ ^ 2 else 0 := by
    rw [← Finset.sum_fiberwise Finset.univ (fun Y : Fin N → Bool => Y ∘ blockEmb o ho)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y hY => ?_
    rw [(Finset.mem_filter.mp hY).2]
    split_ifs <;> ring
  have hinner (u : Fin w → Bool) :
      (∑ Y ∈ Finset.univ.filter (fun Y : Fin N → Bool => Y ∘ blockEmb o ho = u),
          if Y ∈ accepting N then
            ‖(if u ⟨0, hw⟩ then ψT else ψF).ofLp
              (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)‖ ^ 2 else 0) =
        ∑ W ∈ accepting N, ‖(if u ⟨0, hw⟩ then ψT else ψF).ofLp W‖ ^ 2 := by
    have hgl_glue (v₁ v₂ : Fin w → Bool) (W : Fin N → Bool) :
        glue (blockEmb o ho) v₁ (glue (blockEmb o ho) v₂ W) = glue (blockEmb o ho) v₁ W := by
      funext q
      by_cases hqb : ∃ i, blockEmb o ho i = q
      · obtain ⟨i, rfl⟩ := hqb; simp
      · rw [glue_of_not _ _ _ (forall_not_of_not_exists hqb),
          glue_of_not _ _ _ (forall_not_of_not_exists hqb),
          glue_of_not _ _ _ (forall_not_of_not_exists hqb)]
    have hgl_self (W : Fin N → Bool) : glue (blockEmb o ho) (W ∘ blockEmb o ho) W = W :=
      glue_comp_of_agreeOff (AgreeOff.refl _ _)
    have hbij :
        (∑ Y ∈ Finset.univ.filter (fun Y : Fin N → Bool => Y ∘ blockEmb o ho = u),
          if Y ∈ accepting N then
            ‖(if u ⟨0, hw⟩ then ψT else ψF).ofLp
              (glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)‖ ^ 2 else 0) =
        ∑ W ∈ Finset.univ.filter (fun W : Fin N → Bool => W ∘ blockEmb o ho = X ∘ blockEmb o ho),
          if W ∈ accepting N then
            ‖(if u ⟨0, hw⟩ then ψT else ψF).ofLp W‖ ^ 2
          else 0 :=
      Finset.sum_nbij'
        (fun Y => glue (blockEmb o ho) (X ∘ blockEmb o ho) Y)
        (fun W => glue (blockEmb o ho) u W) (fun _ _ => by simp) (fun _ _ => by simp)
        (fun Y hY => by rw [hgl_glue, ← (Finset.mem_filter.mp hY).2, hgl_self])
        (fun W hW => by rw [hgl_glue, ← (Finset.mem_filter.mp hW).2, hgl_self])
        (fun Y _ => if_congr (hgl_acc Y) rfl rfl)
    rw [hbij, Finset.sum_filter]
    have hacc_eq : ∑ W ∈ accepting N, ‖(if u ⟨0, hw⟩ then ψT else ψF).ofLp W‖ ^ 2 =
      ∑ W : Fin N → Bool, if W ∈ accepting N then
        ‖(if u ⟨0, hw⟩ then ψT else ψF).ofLp W‖ ^ 2 else 0 := by
      conv_lhs => rw [hacc_f, Finset.sum_filter]
    rw [hacc_eq]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases hWX : W ∘ blockEmb o ho = X ∘ blockEmb o ho
    · simp [hWX]
    · simp [hWX, hzero (u ⟨0, hw⟩) W hWX]
  rw [hsplit_Y]
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin w → Bool => u ⟨0, hw⟩ = true)]
  have htrue_sum : (∑ u ∈ Finset.univ.filter (fun u : Fin w → Bool => u ⟨0, hw⟩ = true),
        ‖φ.ofLp u‖ ^ 2) =
      ∑ u ∈ accepting w, ‖φ.ofLp u‖ ^ 2 := by
    congr 1; ext u; simp [mem_accepting hw]
  have hone : ∑ u : Fin w → Bool, ‖φ.ofLp u‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
  have hfalse_sum : (∑ u ∈ Finset.univ.filter (fun u : Fin w → Bool => ¬u ⟨0, hw⟩ = true),
        ‖φ.ofLp u‖ ^ 2) =
      1 - ∑ u ∈ accepting w, ‖φ.ofLp u‖ ^ 2 := by
    rw [← hone, ← htrue_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin w → Bool => u ⟨0, hw⟩ = true)]
    ring
  have ht_branch : (∑ u ∈ Finset.univ.filter (fun u : Fin w → Bool => u ⟨0, hw⟩ = true),
      ‖φ.ofLp u‖ ^ 2 * ∑ W ∈ accepting N, ‖(if u ⟨0, hw⟩ then ψT else ψF).ofLp W‖ ^ 2) =
      (∑ u ∈ accepting w, ‖φ.ofLp u‖ ^ 2) * ∑ W ∈ accepting N, ‖ψT.ofLp W‖ ^ 2 := by
    rw [← htrue_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]; simp
  have hf_branch : (∑ u ∈ Finset.univ.filter (fun u : Fin w → Bool => ¬u ⟨0, hw⟩ = true),
      ‖φ.ofLp u‖ ^ 2 * ∑ W ∈ accepting N, ‖(if u ⟨0, hw⟩ then ψT else ψF).ofLp W‖ ^ 2) =
      (1 - ∑ u ∈ accepting w, ‖φ.ofLp u‖ ^ 2) * ∑ W ∈ accepting N, ‖ψF.ofLp W‖ ^ 2 := by
    rw [← hfalse_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => by
      rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hu).2]; simp
  rw [ht_branch, hf_branch]

/-- **Single-query deferred-measurement decoherence identity**: running a well-formed circuit `gs`
on a disjoint block `o .. o + w - 1`, copying its answer qubit `o` into a fresh `|0⟩` wire `dst`
via CNOT, and running a subsequent circuit `rest` that never touches `o .. o + w - 1` yields the
exact Bernoulli mixture `p * P(rest | dst = true) + (1 - p) * P(rest | dst = false)`. -/
theorem measureProb_disjoint_oracle_step {N o w dst : ℕ} {gs rest : List GateCode}
    (hw : 0 < w) (ho0 : 0 < o) (ho : o + w ≤ N) (hdst : dst < N) (hdst_off : ∀ i < w, dst ≠ o + i)
    (hgs : ∀ g ∈ gs, g.WellFormed w)
    (hrest_wf : ∀ g ∈ rest, g.WellFormed N)
    (hrest_disj : ∀ g ∈ rest,
      (∀ i < w, target g ≠ o + i) ∧ ∀ c ∈ controls g, ∀ i < w, c ≠ o + i)
    (X : Fin N → Bool) (hXdst : X ⟨dst, hdst⟩ = false) :
    measureProb (Circuit.eval (Circuit.ofCodes N
        (gs.map (shift o) ++ (false, dst, [o]) :: rest)) (ket X)) (accepting N) =
      measureProb (Circuit.run (Circuit.ofCodes w gs) (X ∘ blockEmb o ho)) (accepting w) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest)
          (ket (Function.update X ⟨dst, hdst⟩ true))) (accepting N) +
      (1 - measureProb (Circuit.run (Circuit.ofCodes w gs) (X ∘ blockEmb o ho)) (accepting w)) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket X)) (accepting N) := by
  have hcnot_cl : IsClassical N [(false, dst, [o])] := by
    intro g hg; rw [List.mem_singleton.mp hg]
    have hdo : dst ≠ o := by simpa using hdst_off 0 hw
    exact ⟨rfl, by simp [WellFormed, hdst, show o < N by omega, hdo]⟩
  have hrest_inv := eval_ofCodes_glue_of_disjoint ho hrest_wf hrest_disj
  have hsplit_codes : gs.map (shift o) ++ (false, dst, [o]) :: rest =
      gs.map (shift o) ++ [(false, dst, [o])] ++ rest := by simp
  rw [hsplit_codes, Circuit.ofCodes_append, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
    Quantum.Circuit.eval_append, Circuit.ofCodes_map_shift ho hgs]
  set φ_out : Qubits w := Circuit.run (Circuit.ofCodes w gs) (X ∘ blockEmb o ho)
  have h1 : Circuit.eval ((Circuit.ofCodes w gs).mapWires (blockEmb o ho)) (ket X) =
      ∑ u : Fin w → Bool, φ_out.ofLp u • ket (glue (blockEmb o ho) u X) := by
    ext Y
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hA : AgreeOff (blockEmb o ho) Y X
    · rw [ite_eq_left hA]
      have heq (u : Fin w → Bool) : (Y = glue (blockEmb o ho) u X) ↔ u = Y ∘ blockEmb o ho :=
        ⟨fun h => by rw [h, glue_comp], fun h => by rw [h, glue_comp_of_agreeOff hA]⟩
      simp_rw [heq]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (Circuit.eval_ket_apply _ _ _).symm
    · rw [ite_eq_right hA]
      refine (Finset.sum_eq_zero fun u _ => ?_).symm
      rw [ite_eq_right (fun h : Y = glue (blockEmb o ho) u X => hA (h ▸ agreeOff_glue _ u X)),
        mul_zero]
  let Xb (b : Bool) : Fin N → Bool := if b then Function.update X ⟨dst, hdst⟩ true else X
  have hcnot_u (u : Fin w → Bool) :
      Circuit.eval (Circuit.ofCodes N [(false, dst, [o])]) (ket (glue (blockEmb o ho) u X)) =
        ket (glue (blockEmb o ho) u (Xb (u ⟨0, hw⟩))) := by
    rw [Circuit.eval_ofCodes_ket hcnot_cl]
    congr 1
    refine funext_readBit fun p => ?_
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, hdst, and_true]
    have hoN : o < N := by omega
    have hread_o : readBit (glue (blockEmb o ho) u X) o = u ⟨0, hw⟩ := by
      rw [readBit_of_lt _ hoN, show (⟨o, hoN⟩ : Fin N) = blockEmb o ho ⟨0, hw⟩ from
        Fin.ext (by simp), glue_apply_emb]
    rw [hread_o]
    by_cases hpd : p = dst
    · subst hpd
      have hne_dst : ∀ i : Fin w, blockEmb o ho i ≠ ⟨p, hdst⟩ := fun i h =>
        hdst_off i.val i.isLt (by have := congrArg Fin.val h; simp at this; omega)
      rw [decide_eq_true rfl, Bool.true_and, readBit_of_lt _ hdst, glue_of_not _ _ _ hne_dst,
        hXdst, Bool.false_xor, readBit_of_lt _ hdst, glue_of_not _ _ _ hne_dst]
      cases u ⟨0, hw⟩ <;> simp [Xb, hXdst]
    · rw [decide_eq_false hpd, Bool.false_and, Bool.xor_false]
      by_cases hpN : p < N
      · rw [readBit_of_lt _ hpN, readBit_of_lt _ hpN]
        by_cases hpb : ∃ i, blockEmb o ho i = ⟨p, hpN⟩
        · obtain ⟨i, hi⟩ := hpb; rw [← hi, glue_apply_emb, glue_apply_emb]
        · rw [glue_of_not _ _ _ (forall_not_of_not_exists hpb),
            glue_of_not _ _ _ (forall_not_of_not_exists hpb)]
          cases u ⟨0, hw⟩
          · rfl
          · simp [Xb, Fin.ext_iff, hpd]
      · rw [readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]
  rw [h1, map_sum, map_sum]
  simp only [map_smul, hcnot_u]
  have hXb_emb (b : Bool) : Xb b ∘ blockEmb o ho = X ∘ blockEmb o ho := by
    funext i; cases b
    · rfl
    · dsimp only [Xb, Function.comp_apply]
      have hne : blockEmb o ho i ≠ ⟨dst, hdst⟩ := fun h =>
        hdst_off i.val i.isLt (by have := congrArg Fin.val h; simp at this; omega)
      simp [hne]
  refine measureProb_sum_bernoulli_of_disjoint hw ho0 ho X φ_out (Circuit.norm_run _ _) _
    (Circuit.eval (Circuit.ofCodes N rest) (ket (Function.update X ⟨dst, hdst⟩ true)))
    (Circuit.eval (Circuit.ofCodes N rest) (ket X)) (fun Y => ?_) (fun b W hW => ?_)
  · rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hrest_inv, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (Y ∘ blockEmb o ho), ite_eq_left (Finset.mem_univ _),
      hXb_emb]
    cases (Y ∘ blockEmb o ho) ⟨0, hw⟩ <;> rfl
  · have h := hrest_inv (X ∘ blockEmb o ho) (Xb b) W
    have hgl_self : glue (blockEmb o ho) (Xb b ∘ blockEmb o ho) (Xb b) = Xb b :=
      glue_comp_of_agreeOff (AgreeOff.refl _ _)
    rw [← hXb_emb b, hgl_self, hXb_emb b, ite_eq_right hW] at h
    cases b <;> simpa [Xb] using h

/-! ### 4. Fixed-length `10*`-delimited padding `paddedLang` and `P^A ⊆ BQP/poly` -/

/-- Fixed-length `10*`-delimited padded language of `A`: bitstrings whose canonical query
decoding `Cslib.Quantum.decodeQueryWord` yields `some w` with `w ∈ A`. -/
@[expose] def paddedLang (A : Language Bool) : Language Bool :=
  {u | ∃ w ∈ A, decodeQueryWord u = some w}

theorem encodeQueryWord_mem_paddedLang_iff {A : Language Bool} {a : ℕ} {w : List Bool}
    (hw : w.length < a) :
    encodeQueryWord a w ∈ paddedLang A ↔ w ∈ A := by
  change (∃ w' ∈ A, decodeQueryWord (encodeQueryWord a w) = some w') ↔ w ∈ A
  simp [decodeQueryWord_encodeQueryWord hw]

/-! ### 5. Shifted reversible multi-output Boolean circuits -/

private theorem wellFormed_cnot {N t c : ℕ} (ht : t < N) (hc : c < N) (htc : t ≠ c) :
    WellFormed N ((false, t, [c]) : GateCode) :=
  ⟨by simp, by simp [htc], by simp [ht, hc]⟩

private theorem wellFormed_toffoli {N t c₁ c₂ : ℕ} (ht : t < N) (h1 : c₁ < N) (h2 : c₂ < N)
    (ht1 : t ≠ c₁) (ht2 : t ≠ c₂) (h12 : c₁ ≠ c₂) :
    WellFormed N ((false, t, [c₁, c₂]) : GateCode) :=
  ⟨by simp, by simp [ht1, ht2, h12], by simp [ht, h1, h2]⟩

/-- Classical action of a shifted classical gate list `gs.map (shift ws)` on a larger register. -/
theorem readBit_classicalRun_map_shift {N W ws : ℕ} {gs : List GateCode}
    (ho : ws + W ≤ N) (hgs : IsClassical W gs) (X : Fin N → Bool) (p : ℕ) :
    readBit (classicalRun (gs.map (shift ws)) X) p =
      if ws ≤ p ∧ p < ws + W then
        readBit (classicalRun gs (X ∘ blockEmb ws ho)) (p - ws)
      else readBit X p := by
  induction gs generalizing X with
  | nil =>
    simp only [List.map_nil, classicalRun_nil]
    split_ifs with hp
    · have hsub : p - ws < W := by omega
      rw [readBit_of_lt _ hsub, Function.comp_apply, readBit_of_lt _ (by omega)]
      congr 1; exact Fin.ext (by rw [blockEmb_apply_val]; simp only; omega)
    · rfl
  | cons g gs ih =>
    obtain ⟨⟨hg_cl, hg_wf⟩, hrest⟩ := IsClassical.cons.mp hgs
    have hgw : g.2.1 < W ∧ ∀ c ∈ g.2.2, c < W := by
      match g, hg_cl, hg_wf with
      | (true, _, _), h, _ => exact Bool.noConfusion h
      | (false, t, cs), _, ⟨_, _, hlt⟩ =>
        exact ⟨hlt t List.mem_cons_self, fun c hc => hlt c (List.mem_cons_of_mem _ hc)⟩
    rw [List.map_cons, classicalRun_cons, classicalRun_cons, ih hrest]
    have hstep_emb : classicalStep (shift ws g) X ∘ blockEmb ws ho =
        classicalStep g (X ∘ blockEmb ws ho) := by
      refine funext_readBit fun i => ?_
      by_cases hiW : i < W
      · rw [readBit_of_lt _ hiW, Function.comp_apply,
          ← readBit_fin (classicalStep (shift ws g) X) (blockEmb ws ho ⟨i, hiW⟩),
          blockEmb_apply_val, readBit_classicalStep, readBit_classicalStep]
        have htW : g.2.1 < W := hgw.1
        have hcsW : ∀ c ∈ g.2.2, c < W := hgw.2
        have hread_i : readBit X (i + ws) = readBit (X ∘ blockEmb ws ho) i := by
          rw [readBit_of_lt _ hiW, Function.comp_apply, readBit_of_lt _ (by omega)]; rfl
        have hall : (g.2.2.map (· + ws)).all (readBit X) =
            g.2.2.all (readBit (X ∘ blockEmb ws ho)) := by
          rw [List.all_map]
          refine Bool.eq_iff_iff.mpr (by
            simp only [List.all_eq_true, Function.comp_apply]
            refine forall₂_congr fun c hc => ?_
            have hcW := hcsW c hc
            rw [readBit_of_lt _ hcW, Function.comp_apply, readBit_of_lt _ (by omega)]; rfl)
        have ht_shift : target (shift ws g) = g.2.1 + ws := by
          rcases g with ⟨b, t, cs⟩; rfl
        have hcs_shift : controls (shift ws g) = g.2.2.map (· + ws) := by
          rcases g with ⟨b, t, cs⟩; rfl
        rw [ht_shift, hcs_shift, hread_i, hall]
        change (readBit (X ∘ blockEmb ws ho) i ^^
            decide (i + ws = g.2.1 + ws ∧ g.2.1 + ws < N) &&
              g.2.2.all (readBit (X ∘ blockEmb ws ho))) =
          (readBit (X ∘ blockEmb ws ho) i ^^
            decide (i = g.2.1 ∧ g.2.1 < W) && g.2.2.all (readBit (X ∘ blockEmb ws ho)))
        rw [decide_eq_decide.mpr (show (i + ws = g.2.1 + ws ∧ g.2.1 + ws < N) ↔
          (i = g.2.1 ∧ g.2.1 < W) by omega)]
      · rw [readBit_of_le _ (not_lt.mp hiW), readBit_of_le _ (not_lt.mp hiW)]
    split_ifs with hp
    · rw [hstep_emb]
    · have htW : g.2.1 < W := hgw.1
      have ht_shift : target (shift ws g) = g.2.1 + ws := by rcases g with ⟨b, t, cs⟩; rfl
      rw [readBit_classicalStep, ht_shift,
        decide_eq_false (fun h => hp ⟨by omega, by omega⟩), Bool.false_and, Bool.xor_false]

/-- Shifted multi-output reversible compilation of a De Morgan circuit code: copies `inWires` into
`ws .. ws + m - 1`, evaluates `Reversible.codes` on workspace `ws .. ws + m + G` (zero qubit at
`ws + m + G`), and XORs the `outWires.length` outputs onto `outWires`. -/
@[expose] def shiftRevCodes (inWires outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let m := inWires.length
  let z := m + code.1.length
  ((List.range m).map fun i => (false, ws + i, [inWires.getD i 0])) ++
    (Reversible.codes m z code.1).map (shift ws) ++
    ((List.range outWires.length).map fun j =>
      (false, outWires.getD j 0, [ws + Reversible.outQubit z (code.2.getD j 0)]))

theorem length_shiftRevCodes_le (inWires outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ) :
    (shiftRevCodes inWires outWires ws code).length ≤
      inWires.length + 3 * code.1.length + outWires.length := by
  unfold shiftRevCodes
  have h := Reversible.length_codes_le inWires.length (inWires.length + code.1.length) code.1
  simp only [List.length_append, List.length_map, List.length_range]
  omega

theorem isClassical_shiftRevCodes {N : ℕ} (inWires outWires : List ℕ) (ws : ℕ)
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
    have hj' := List.mem_range.mp hj
    obtain ⟨h1, h2⟩ := hout j hj'
    have hle : Reversible.outQubit (inWires.length + code.1.length) (code.2.getD j 0) ≤
        inWires.length + code.1.length := Nat.min_le_left _ _
    exact ⟨rfl, wellFormed_cnot h1 (by omega) (h2 _ hle)⟩

/-- Operational semantics of `shiftRevCodes`: writes each output `evalOutput` onto `outWires[j]`
and leaves every wire outside `outWires` and `ws .. ws + m + G` completely untouched. -/
theorem readBit_classicalRun_shiftRevCodes {N : ℕ} (inWires outWires : List ℕ) (ws : ℕ)
    (code : List (Op × List ℕ) × List ℕ)
    (hws : ws + inWires.length + code.1.length < N)
    (hin : ∀ i < inWires.length, inWires.getD i 0 < N ∧
      ∀ k ≤ inWires.length + code.1.length, inWires.getD i 0 ≠ ws + k)
    (hout : ∀ j < outWires.length, outWires.getD j 0 < N ∧
      ∀ k ≤ inWires.length + code.1.length, outWires.getD j 0 ≠ ws + k)
    (hout_nd : outWires.Nodup)
    (X : Fin N → Bool)
    (hXws : ∀ k ≤ inWires.length + code.1.length, readBit X (ws + k) = false)
    (hXout : ∀ j < outWires.length, readBit X (outWires.getD j 0) = false) :
    let Y := classicalRun (shiftRevCodes inWires outWires ws code) X
    (∀ j < outWires.length, readBit Y (outWires.getD j 0) =
      evalOutput (inWires.map (readBit X)) code.1 (code.2.getD j 0)) ∧
    (∀ p, p ∉ outWires → (p < ws ∨ ws + inWires.length + code.1.length < p) →
      readBit Y p = readBit X p) := by
  set m := inWires.length
  set z := m + code.1.length
  set copyIn := (List.range m).map fun i => ((false, ws + i, [inWires.getD i 0]) : GateCode)
  set revC := (Reversible.codes m z code.1).map (shift ws)
  set copyOut := (List.range outWires.length).map fun j =>
    ((false, outWires.getD j 0, [ws + Reversible.outQubit z (code.2.getD j 0)]) : GateCode)
  set X1 := classicalRun copyIn X
  set X2 := classicalRun revC X1
  have hcopyIn_cl : IsClassical N copyIn := by
    intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    obtain ⟨h1, h2⟩ := hin i hi'
    exact ⟨rfl, wellFormed_cnot (by omega) h1 (h2 i (by omega)).symm⟩
  have hcopyIn_read : ∀ g ∈ copyIn, ∀ g' ∈ copyIn, target g ∉ controls g' := by
    intro g hg g' hg' hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    have hi' := List.mem_range.mp hi
    simp only [target_mk, controls_mk, List.mem_singleton] at hmem
    exact (hin j (List.mem_range.mp hj)).2 i (by omega) hmem.symm
  have hX1 (p : ℕ) : readBit X1 p =
      if ws ≤ p ∧ p < ws + m then readBit X (inWires.getD (p - ws) 0) else readBit X p := by
    have hfold : ∀ (k : ℕ) (hk : k ≤ m),
        ((List.range k).map fun i => ((false, ws + i, [inWires.getD i 0]) : GateCode)).foldl
          (fun b g => b ^^ (decide (p = target g) && (controls g).all (readBit X)))
          (readBit X p) =
          if ws ≤ p ∧ p < ws + k then readBit X p ^^ readBit X (inWires.getD (p - ws) 0)
          else readBit X p := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
        simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, target_mk, controls_mk,
          List.all_cons, List.all_nil, Bool.and_true]
        by_cases hpk : p = ws + k
        · subst hpk
          have h2 : ws ≤ ws + k ∧ ws + k < ws + (k + 1) := by omega
          simp [h2]
        · have hiff : (ws ≤ p ∧ p < ws + (k + 1)) ↔ (ws ≤ p ∧ p < ws + k) := by omega
          simp [hpk, hiff]
    rw [readBit_classicalRun_of_forall_notMem hcopyIn_cl hcopyIn_read X p, hfold m le_rfl]
    split_ifs with hp
    · have h0 : readBit X p = false := by
        simpa [show ws + (p - ws) = p by omega] using hXws (p - ws) (by omega)
      rw [h0, Bool.false_xor]
    · rfl
  have hX2 (p : ℕ) : readBit X2 p =
      if ws ≤ p ∧ p < ws + (z + 1) then
        (evalCode interpretation false (inWires.map (readBit X)) code.1).getD (p - ws) false
      else readBit X p := by
    have hrev := readBit_classicalRun_map_shift (W := z + 1) (ws := ws) (by omega)
      (Reversible.isClassical_codes (n := m) (z := z) (gates := code.1) le_rfl (by omega)) X1 p
    rw [hrev]
    split_ifs with hp
    · refine Reversible.readBit_classicalRun_codes (n := m) (z := z) (W := z + 1) le_rfl
        (by omega) (xs := inWires.map (readBit X)) (by simp [m]) (fun q => ?_) (p - ws)
      by_cases hqW : q < z + 1
      · rw [readBit_of_lt _ hqW, Function.comp_apply,
          ← readBit_fin X1 (blockEmb ws (by omega) ⟨q, hqW⟩), blockEmb_apply_val, hX1]
        by_cases hqm : q < m
        · rw [ite_eq_left (by omega : ws ≤ q + ws ∧ q + ws < ws + m),
            show q + ws - ws = q by omega,
            List.getD_eq_getElem (inWires.map (readBit X)) false (by simp [m, hqm]),
            List.getElem_map, List.getD_eq_getElem inWires 0 hqm]
        · rw [ite_eq_right (by omega : ¬ (ws ≤ q + ws ∧ q + ws < ws + m)),
            show q + ws = ws + q by omega, hXws q (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
          rfl
      · rw [readBit_of_le _ (not_lt.mp hqW), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega)]
        rfl
    · rw [hX1 p, ite_eq_right (by omega)]
  have hcopyOut_cl : IsClassical N copyOut := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    obtain ⟨h1, h2⟩ := hout j (List.mem_range.mp hj)
    have hle : Reversible.outQubit z (code.2.getD j 0) ≤ z := Nat.min_le_left _ _
    exact ⟨rfl, wellFormed_cnot h1 (by omega) (h2 _ hle)⟩
  have hcopyOut_read : ∀ g ∈ copyOut, ∀ g' ∈ copyOut, target g ∉ controls g' := by
    intro g hg g' hg' hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg'
    simp only [target_mk, controls_mk, List.mem_singleton] at hmem
    exact (hout j (List.mem_range.mp hj)).2 _ (Nat.min_le_left _ _) hmem
  have hY_eq : classicalRun (shiftRevCodes inWires outWires ws code) X =
      classicalRun copyOut X2 := by
    rw [shiftRevCodes, classicalRun_append, classicalRun_append]
  have hout_val (j : ℕ) (hj : j < outWires.length) :
      readBit X2 (ws + Reversible.outQubit z (code.2.getD j 0)) =
        evalOutput (inWires.map (readBit X)) code.1 (code.2.getD j 0) := by
    have hle : Reversible.outQubit z (code.2.getD j 0) ≤ z := Nat.min_le_left _ _
    have hlen_eval : (evalCode interpretation false (inWires.map (readBit X)) code.1).length = z :=
      by simp [z, m]
    rw [hX2, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    unfold evalOutput Reversible.outQubit
    rcases le_or_gt z (code.2.getD j 0) with h | h
    · rw [min_eq_left h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [min_eq_right h.le]
  dsimp only
  rw [hY_eq]
  constructor
  · intro j hj
    rw [readBit_classicalRun_of_forall_notMem hcopyOut_cl hcopyOut_read X2 (outWires.getD j 0)]
    have hX2_oj : readBit X2 (outWires.getD j 0) = false := by
      rw [hX2, ite_eq_right (fun ⟨h1, h2⟩ => (hout j hj).2 (outWires.getD j 0 - ws) (by omega)
        (by omega))]
      exact hXout j hj
    rw [hX2_oj]
    have hfold : ∀ (k : ℕ) (hk : k ≤ outWires.length),
        ((List.range k).map fun j' =>
          ((false, outWires.getD j' 0, [ws + Reversible.outQubit z (code.2.getD j' 0)]) :
            GateCode)).foldl
          (fun b g => b ^^ (decide (outWires.getD j 0 = target g) && (controls g).all (readBit X2)))
          false =
        if j < k then readBit X2 (ws + Reversible.outQubit z (code.2.getD j 0)) else false := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
        simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, target_mk, controls_mk,
          List.all_cons, List.all_nil, Bool.and_true]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : outWires.getD j 0 ≠ outWires.getD k 0 := by
            rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
            exact fun h => hjk ((List.Nodup.getElem_inj_iff hout_nd).mp h)
          rw [decide_eq_false hne, Bool.false_and, Bool.xor_false,
            if_congr (show j < k + 1 ↔ j < k by omega) rfl rfl]
    rw [hfold outWires.length le_rfl, ite_eq_left hj, hout_val j hj]
  · intro p hp_out hp_ws
    rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have hj' := List.mem_range.mp hj
      intro heq; apply hp_out
      rw [← heq, List.getD_eq_getElem _ _ hj']
      exact List.getElem_mem hj')]
    rw [hX2 p, ite_eq_right (by omega)]

/-- Disjointness of `shiftRevCodes inWires [outW] ws code ++ swapCodes outW` from a block
`base .. base + W - 1` lying between `inWires` and `ws`/`outW`. -/
theorem shiftRevCodes_swapCodes_disj {inWires : List ℕ} {ws outW base W : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hin_lt : ∀ a ∈ inWires, a < base) (hws_ge : base + W ≤ ws) (hout_ge : base + W ≤ outW)
    (hbase_pos : 1 ≤ base) :
    ∀ g ∈ shiftRevCodes inWires [outW] ws code ++ swapCodes outW,
      (∀ r < W, target g ≠ base + r) ∧ ∀ c ∈ controls g, ∀ r < W, c ≠ base + r := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · unfold shiftRevCodes at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
        have ha' := List.mem_range.mp ha
        have hlt : inWires.getD a 0 < base := by
          rw [List.getD_eq_getElem _ _ ha']
          exact hin_lt _ (List.getElem_mem ha')
        exact ⟨fun r hr => by dsimp only [target_mk]; omega, fun c hc r hr => by
          rw [List.mem_singleton.mp hc]; omega⟩
      · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
        rcases g₀ with ⟨b, t, cs⟩
        exact ⟨fun r hr => by simp [shift, GateCode.relabel]; omega, fun c hc r hr => by
          simp only [shift, GateCode.relabel, controls_mk, List.mem_map] at hc
          obtain ⟨c', _, rfl⟩ := hc; omega⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      have ha0 : a = 0 := by simpa using List.mem_range.mp ha
      subst ha0
      exact ⟨fun r hr => by simp; omega, fun c hc r hr => by
        rw [List.mem_singleton.mp hc]; omega⟩
  · simp only [swapCodes, swapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      exact ⟨fun r hr => by dsimp only [target_mk]; omega, fun c hc r hr => by
        rw [List.mem_singleton.mp hc]; omega⟩

theorem computableInPolyTime_shiftRevCodes {γ : Type} {enc : γ ↪ List Bool}
    {inWires outWires : γ → List ℕ} {ws : γ → ℕ}
    {code : γ → List (Op × List ℕ) × List ℕ}
    (hin : ComputableInPolyTime inWires enc (encList encUnary))
    (hout : ComputableInPolyTime outWires enc (encList encUnary))
    (hws : ComputableInPolyTime ws enc encUnary)
    (hcode : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun x => shiftRevCodes (inWires x) (outWires x) (ws x) (code x))
      enc (encList encGateCode) := by
  open ComputableInPolyTime in
  have hm : ComputableInPolyTime (fun x => (inWires x).length) enc encUnary := by fun_prop
  have hz : ComputableInPolyTime (fun x => (inWires x).length + (code x).1.length) enc encUnary :=
    by fun_prop
  have hcopyIn : ComputableInPolyTime
      (fun x => (List.range (inWires x).length).map fun i =>
        ((false, ws x + i, [(inWires x).getD i 0]) : GateCode)) enc (encList encGateCode) :=
    mapWithInput (range.comp hm) (by fun_prop)
  have hrev0 : ComputableInPolyTime
      (fun x => Reversible.codes (inWires x).length ((inWires x).length + (code x).1.length)
        (code x).1) enc (encList encGateCode) :=
    Reversible.computableInPolyTime_codes hm hz (by fun_prop)
  have hshift_g : ComputableInPolyTime
      (fun p : γ × GateCode => shift (ws p.1) p.2)
      (encProd enc encGateCode) encGateCode := by
    have h1 : ComputableInPolyTime (fun p : γ × GateCode => p.2.1)
        (encProd enc encGateCode) encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun p : γ × GateCode => p.2.2.1 + ws p.1)
        (encProd enc encGateCode) encUnary := by fun_prop
    have h3 : ComputableInPolyTime (fun p : γ × GateCode => p.2.2.2.map (· + ws p.1))
        (encProd enc encGateCode) (encList encUnary) :=
      mapWithInput (by fun_prop) (by fun_prop)
    exact (h1.prod (h2.prod h3)).of_enc_eq fun ⟨x, ⟨b, t, cs⟩⟩ => rfl
  have hrev : ComputableInPolyTime
      (fun x => (Reversible.codes (inWires x).length ((inWires x).length + (code x).1.length)
        (code x).1).map (shift (ws x))) enc (encList encGateCode) :=
    mapWithInput hrev0 hshift_g
  have houtLen : ComputableInPolyTime (fun x => (outWires x).length) enc encUnary := by fun_prop
  have hcopyOut : ComputableInPolyTime
      (fun x => (List.range (outWires x).length).map fun j =>
        ((false, (outWires x).getD j 0,
          [ws x + Reversible.outQubit ((inWires x).length + (code x).1.length)
            ((code x).2.getD j 0)]) : GateCode)) enc (encList encGateCode) := by
    refine mapWithInput (range.comp houtLen) ?_
    have hcode2 : ComputableInPolyTime (fun p : γ × ℕ => (code p.1).2)
        (encProd enc encUnary) (encList encNat) :=
      (snd (encList encGate) (encList encNat)).comp (hcode.comp (fst enc encUnary))
    have hget2 : ComputableInPolyTime (fun p : γ × ℕ => (code p.1).2.getD p.2 0)
        (encProd enc encUnary) encNat := listGetDWithInput hcode2 (snd enc encUnary) 0
    have hq : ComputableInPolyTime
        (fun p : γ × ℕ => Reversible.outQubit ((inWires p.1).length + (code p.1).1.length)
          ((code p.1).2.getD p.2 0))
        (encProd enc encUnary) encUnary := by
      unfold Reversible.outQubit
      exact binary_min_unary' (hz.comp (fst enc encUnary)) hget2
    fun_prop
  unfold shiftRevCodes
  exact listAppend' (listAppend' hcopyIn hrev) hcopyOut

/-! ### 6. Prefix-padded closure `paddedLang_mem_BQPPoly` and Turing closure `P^A ⊆ BQP/poly` -/

/-- Classical selector for `paddedLang`: finds the unique index `ℓ < n` of the last `true` bit in
the first `n` bits of `ur` and returns bit `n + ℓ` (`false` if none exists). -/
@[expose] def padSelect (n : ℕ) (ur : List Bool) : Bool :=
  ((List.range n).find? fun ℓ =>
    ur.getD ℓ false && ((List.range n).all fun j => decide (j ≤ ℓ) || !ur.getD j false)).elim
    false fun ℓ => ur.getD (n + ℓ) false

theorem computableInPolyTime_padSelect :
    ComputableInPolyTime (fun p : ℕ × List Bool => [padSelect p.1 p.2])
      (encProd encUnary encBits) encBits := by
  open ComputableInPolyTime in
  have hpred : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ =>
        q.1.2.getD q.2 false &&
          ((List.range q.1.1).all fun j => decide (j ≤ q.2) || !q.1.2.getD j false))
      (encProd (encProd encUnary encBits) encUnary) encBool := by
    have hall : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          (List.range q.1.1).all fun j => decide (j ≤ q.2) || !q.1.2.getD j false)
        (encProd (encProd encUnary encBits) encUnary) encBool :=
      allWithInput (range.comp ((fst _ _).fst'))
        (bool_or' (unary_le' (snd _ _) ((fst _ _).snd'))
          (bool_not.comp (bitsGetDWithInput (((fst _ _).fst').snd') (snd _ _) false)))
    exact bool_and' (bitsGetDWithInput ((fst _ _).snd') (snd _ _) false) hall
  have hfind := findWithInput
    (test := fun (x : ℕ × List Bool) (ℓ : ℕ) =>
      x.2.getD ℓ false && ((List.range x.1).all fun j => decide (j ≤ ℓ) || !x.2.getD j false))
    (range.comp (fst encUnary encBits)) hpred
  have hsel : ComputableInPolyTime (fun p : ℕ × List Bool => padSelect p.1 p.2)
      (encProd encUnary encBits) encBool := by
    unfold padSelect
    exact optionElimWithInput hfind (const false)
      (bitsGetDWithInput ((fst _ _).snd') (unary_add' ((fst _ _).fst') (snd _ _)) false)
  exact bitsCons hsel (const [])

theorem padSelect_eq_of_padWord {n : ℕ} {w res : List Bool} {k : ℕ}
    (hu : (w ++ true :: List.replicate k false).length = n) :
    padSelect n ((w ++ true :: List.replicate k false) ++ res) = res.getD w.length false := by
  set u := w ++ true :: List.replicate k false
  have hwlt : w.length < n := by simp [u] at hu; omega
  have hget_u (j : ℕ) (hj : j < n) : (u ++ res).getD j false = u.getD j false := by
    rw [List.getD_eq_getElem _ _ (by simp [hu]; omega),
      List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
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
      · have hfalse : u.getD ℓ false = false := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          simp only [u, List.getElem_append_right (by omega : w.length ≤ ℓ), List.getElem_cons,
            show ℓ - w.length ≠ 0 by omega, ↓reduceDIte, List.getElem_replicate]
        rw [hfalse] at h1; exact Bool.false_ne_true h1
    · rintro rfl
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hget_u w.length hwlt]; simp [u, List.getD_eq_getElem?_getD]
      · have hj' := List.mem_range.mp hj
        by_cases hle : j ≤ w.length
        · simp [hle]
        · have hfalse : u.getD j false = false := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp only [u, List.getElem_append_right (by omega : w.length ≤ j), List.getElem_cons,
              show j - w.length ≠ 0 by omega, ↓reduceDIte, List.getElem_replicate]
          rw [hget_u j hj', hfalse]; simp
  have hfind : ((List.range n).find? fun ℓ =>
      (u ++ res).getD ℓ false &&
        ((List.range n).all fun j => decide (j ≤ ℓ) || !(u ++ res).getD j false)) =
      some w.length := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨hpred w.length hwlt ▸ decide_eq_true rfl, List.range w.length,
      (List.range (n - w.length - 1)).map (· + (w.length + 1)), ?_, fun j hj => ?_⟩
    · refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
      simp only [List.getElem_range]
      by_cases h1 : i < w.length
      · rw [List.getElem_append_left (by simp [h1]), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range, List.getElem_cons]
        split_ifs with h0
        · omega
        · rw [List.getElem_map, List.getElem_range]; omega
    · have hj' := List.mem_range.mp hj
      rw [hpred j (by omega), decide_eq_false (by omega)]; rfl
  unfold padSelect
  rw [hfind, Option.elim_some]
  by_cases hwr : w.length < res.length
  · rw [List.getD_eq_getElem _ _ (by simp [hu]; omega),
      List.getElem_append_right (by omega), List.getD_eq_getElem _ _ hwr]
    congr 1; omega
  · rw [List.getD_eq_default _ _ (by simp [hu]; omega),
      List.getD_eq_default _ _ (by omega)]

theorem padSelect_eq_false_of_all_false {n : ℕ} {u res : List Bool}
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
    rw [hget]; simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true]
  unfold padSelect
  rw [hfind]; rfl

/-- A bitstring `u` with no `10*` decomposition `w ++ true :: 0^k` is all `false` and cannot lie
in `paddedLang A`. -/
theorem eq_replicate_false_of_not_padWord {u : List Bool}
    (h : ¬ ∃ (w : List Bool) (k : ℕ), u = w ++ true :: List.replicate k false) :
    (∀ i < u.length, u.getD i false = false) ∧ u = List.replicate u.length false ∧
      ∀ (A : Language Bool), u ∉ paddedLang A := by
  have hall_f : ∀ i < u.length, u.getD i false = false := by
    intro i hi
    by_contra hne
    have hti : u.getD i false = true := Bool.eq_true_of_not_eq_false hne
    let S := Finset.univ.filter fun j : Fin u.length => u.getD j.val false = true
    have hSne : S.Nonempty := ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩⟩
    let jmax := S.max' hSne
    have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    apply h
    refine ⟨u.take jmax.val, u.length - 1 - jmax.val, List.ext_getElem (by simp; omega)
      fun r hr _ => ?_⟩
    by_cases h1 : r < jmax.val
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, Nat.min_eq_left jmax.isLt.le, List.getElem_cons]
      split_ifs with h0
      · have hrj : r = jmax.val := by omega
        subst hrj
        have hjm : u.getD jmax.val false = true := hjmax_mem.2
        simpa only [List.getD_eq_getElem u false (by omega)] using hjm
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
  refine ⟨hall_f, hu_rep, fun _ ⟨_, _, hdec⟩ => ?_⟩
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
  -- Build the `BQPSIZE` size bound and circuits at each input length `n`.
  refine ⟨fun n => n * (n + s n + 1) + (2 * n + 3 * (selC n).code.1.length + 1 + 3),
    by
      have hs_pb : PolynomiallyBounded s := by dsimp only [s]; fun_prop
      exact (PolynomiallyBounded.id.mul ((PolynomiallyBounded.id.add hs_pb).add (.const 1))).add
        ((((PolynomiallyBounded.const 2).mul .id).add
          ((PolynomiallyBounded.const 3).mul hsel_poly)).add (.const 4)),
    fun n => ?_⟩
  rcases n with _ | n'
  · refine ⟨1, [], by omega, by simp, fun _ hg => by simp at hg, fun x hx => ?_⟩
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · rcases h with ⟨_, _, hdec⟩
      simp at hdec
    · simp [Quantum.acceptProb, Circuit.run, measureProb_ket, mem_accepting, inputState]
  set n := n' + 1
  -- Extract compact `(w_ℓ, gs_ℓ)` for each `ℓ < n`.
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
    have h2 : s ℓ ≤ s n := hs_mono hℓ.le
    omega
  let off : ℕ → ℕ := fun ℓ => 2 * n + ℓ * W
  set ws : ℕ := 2 * n + n * W
  set outW : ℕ := ws + 2 * n + (selC n).code.1.length + 1
  set N : ℕ := outW + 1
  have hoff_ge (ℓ : ℕ) : 2 * n ≤ off ℓ := Nat.le_add_right _ _
  have hoff_step (ℓ : ℕ) : off (ℓ + 1) = off ℓ + W := by
    dsimp only [off]; rw [Nat.add_mul, one_mul]; omega
  have hoff_le_ws (ℓ : ℕ) (hℓ : ℓ ≤ n) : off ℓ ≤ ws :=
    Nat.add_le_add_left (Nat.mul_le_mul_right W hℓ) _
  have hoff_bw (ℓ : ℕ) (hℓ : ℓ < n) : off ℓ + wB ℓ ≤ off (ℓ + 1) := by
    have h1 := hwB_le ℓ hℓ; have h2 := hoff_step ℓ; omega
  have hoff_end_ws (ℓ : ℕ) (hℓ : ℓ < n) : off ℓ + wB ℓ ≤ ws :=
    (hoff_bw ℓ hℓ).trans (hoff_le_ws (ℓ + 1) hℓ)
  have hoff_add_lt (ℓ : ℕ) (hℓ : ℓ < n) (i : ℕ) (hi : i < ℓ) : off ℓ + i < ws := by
    have h1 : off (ℓ + 1) ≤ ws := hoff_le_ws (ℓ + 1) hℓ
    have h2 := hoff_step ℓ; omega
  let stepCodes (ℓ : ℕ) : List GateCode :=
    ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) ++
      (gB ℓ).map (shift (off ℓ)) ++ [(false, n + ℓ, [off ℓ])]
  let postCodes : List GateCode :=
    shiftRevCodes (List.range (2 * n)) [outW] ws (selC n).code ++ swapCodes outW
  let allCodes : List GateCode := (List.range n).flatMap stepCodes ++ postCodes
  have hpost_cl : IsClassical N postCodes := by
    refine IsClassical.append.mpr ⟨isClassical_shiftRevCodes _ _ _ _ (by simp [ws, outW, N])
      (fun i hi => by
        simp only [List.length_range] at hi
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]
        exact ⟨by omega, fun k _ => by omega⟩)
      (fun j hj => by
        simp only [List.length_singleton] at hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [List.getD_cons_zero]
        exact ⟨by omega, fun k hk => by simp only [List.length_range] at hk; omega⟩),
      isClassical_swapCodes (by omega) (by omega)⟩
  have hpost_disj (ℓ : ℕ) (hℓ : ℓ < n) :
      ∀ g ∈ postCodes, (∀ i < wB ℓ, g.2.1 ≠ off ℓ + i) ∧
        ∀ c ∈ g.2.2, ∀ i < wB ℓ, c ≠ off ℓ + i := by
    have hbw := hoff_end_ws ℓ hℓ
    have hge := hoff_ge ℓ
    dsimp only [postCodes]
    exact shiftRevCodes_swapCodes_disj (fun a ha => lt_of_lt_of_le (List.mem_range.mp ha) hge)
      hbw (by dsimp only [outW]; omega) (by omega)
  have hstep_wf (ℓ : ℕ) (hℓ : ℓ < n) : ∀ g ∈ stepCodes ℓ, g.WellFormed N := by
    have hbw := hoff_end_ws ℓ hℓ
    have hge := hoff_ge ℓ
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have hi' := List.mem_range.mp hi
        have hlt := hoff_add_lt ℓ hℓ i hi'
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
      have hle : ∀ ℓ ∈ List.range n, (stepCodes ℓ).length ≤ n + s n + 1 := fun ℓ hℓ => by
        have hℓ' := List.mem_range.mp hℓ
        have h1 : (gB ℓ).length ≤ s ℓ := (hcirc ℓ).2.2.1
        have h2 := hs_mono hℓ'.le
        simp only [stepCodes, List.length_append, List.length_map, List.length_range,
          List.length_singleton]
        omega
      calc ((List.range n).map fun ℓ => (stepCodes ℓ).length).sum
          ≤ ((List.range n).map fun _ => n + s n + 1).sum := List.sum_le_sum hle
        _ = n * (n + s n + 1) := by simp [List.map_const', List.sum_replicate]
    have hpost_len : postCodes.length ≤ 2 * n + 3 * (selC n).code.1.length + 1 + 3 := by
      have h1 := length_shiftRevCodes_le (List.range (2 * n)) [outW] ws (selC n).code
      have h2 : (swapCodes outW).length = 3 := by simp [swapCodes, swapWireCodes]
      simp only [postCodes, List.length_append, List.length_range, List.length_singleton,
        h2] at h1 ⊢
      omega
    rw [List.length_append]; omega
  refine ⟨N, allCodes, by omega, hlen_all, fun g hg => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.mp hg
      exact hstep_wf ℓ (List.mem_range.mp hℓ) g hg
    · exact (hpost_cl g hg).2
  -- Compute exact `acceptProb N allCodes u` via backward induction over `ℓ = n, n - 1, ..., 0`.
  let suffixCodes (k : ℕ) : List GateCode :=
    ((List.range (n - k)).map (· + k)).flatMap stepCodes ++ postCodes
  have hpost_eval (X : Fin N → Bool)
      (hXu : ∀ i < n, readBit X i = u.getD i false)
      (hXws : ∀ p, ws ≤ p → p < N → readBit X p = false) :
      measureProb (Circuit.eval (Circuit.ofCodes N postCodes) (ket X)) (accepting N) =
        if padSelect n (u ++ List.ofFn fun ℓ : Fin n => readBit X (n + ℓ.val)) then 1 else 0 := by
    rw [Circuit.eval_ofCodes_ket hpost_cl, measureProb_ket]
    refine if_congr ?_ rfl rfl
    have hN0 : 0 < N := by omega
    rw [mem_accepting hN0, ← readBit_fin (classicalRun postCodes X) ⟨0, hN0⟩]
    dsimp only [postCodes]
    rw [classicalRun_append, readBit_classicalRun_swapCodes (by omega) (by omega)]
    have hrev := readBit_classicalRun_shiftRevCodes (N := N) (List.range (2 * n)) [outW] ws
      (selC n).code (by simp [ws, outW, N])
      (fun i hi => by
        simp only [List.length_range] at hi
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]
        exact ⟨by omega, fun k _ => by omega⟩)
      (fun j hj => by
        simp only [List.length_singleton] at hj
        obtain rfl : j = 0 := by omega
        simp only [List.getD_cons_zero]
        exact ⟨by omega, fun k hk => by simp only [List.length_range] at hk; omega⟩)
      (List.nodup_singleton outW) X (fun k hk => hXws _ (by omega) (by
        simp only [List.length_range] at hk; omega))
      (fun j hj => by
        simp only [List.length_singleton] at hj
        obtain rfl : j = 0 := by omega
        simp only [List.getD_cons_zero]
        exact hXws outW (by omega) (by omega))
    have hout_bit := hrev.1 0 (by simp)
    simp only [List.getD_cons_zero] at hout_bit
    rw [hout_bit]
    have hin_eq : (List.range (2 * n)).map (readBit X) =
        u ++ List.ofFn fun ℓ : Fin n => readBit X (n + ℓ.val) := by
      refine List.ext_getElem (by simp [hu]; omega) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      by_cases h1 : i < n
      · rw [List.getElem_append_left (by omega), hXu i h1, List.getD_eq_getElem _ _ (by omega)]
      · rw [List.getElem_append_right (by omega), List.getElem_ofFn]
        congr 1; simp only; omega
    rw [hin_eq]
    have hco : (selC n).code.2.getD 0 0 = ((selC n).outputs 0).toNat := by
      simp [Circuits.Circuit.code]
    rw [hco]
    let xFin : Fin (2 * n) → Bool := fun i =>
      (u ++ List.ofFn fun ℓ : Fin n => readBit X (n + ℓ.val))[i.val]'(by simp [hu]; omega)
    have hxof : List.ofFn xFin = u ++ List.ofFn fun ℓ : Fin n => readBit X (n + ℓ.val) :=
      List.ext_getElem (by simp [hu]; omega) fun i hi _ => by
        simp only [xFin, List.getElem_ofFn]
    rw [← hxof, ← Circuits.Circuit.eval_eq_evalOutput, hselC_sem n xFin 0, hxof]
    rfl
  have hsuf_wf_at (ℓ : ℕ) (hℓn : ℓ < n) : ∀ g ∈ suffixCodes (ℓ + 1), g.WellFormed N := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
      exact hstep_wf _ (by have := List.mem_range.mp hr; omega) g hg
    · exact (hpost_cl g hg).2
  have hsuf_disj_at (ℓ : ℕ) (hℓn : ℓ < n) :
      ∀ g ∈ suffixCodes (ℓ + 1),
        (∀ i < wB ℓ, g.2.1 ≠ off ℓ + i) ∧ ∀ c ∈ g.2.2, ∀ i < wB ℓ, c ≠ off ℓ + i := by
    have hge := hoff_ge ℓ
    have hbw := hoff_bw ℓ hℓn
    have hstep_ℓ := hoff_step ℓ
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
      have hle : off (ℓ + 1) ≤ off (r + (ℓ + 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) _
      have hge_r : 2 * n ≤ off (r + (ℓ + 1)) := hoff_ge _
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have hi' := List.mem_range.mp hi
          have hr' := List.mem_range.mp hr
          exact ⟨fun a ha => by dsimp only; omega, fun c hc a ha => by
            rw [List.mem_singleton.mp hc]; omega⟩
        · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
          rcases g₀ with ⟨b, t, cs⟩
          exact ⟨fun a ha => by simp [shift, GateCode.relabel]; omega, fun c hc a ha => by
            simp only [shift, GateCode.relabel, List.mem_map] at hc
            obtain ⟨c', _, rfl⟩ := hc; omega⟩
      · rw [List.mem_singleton.mp hg]
        have hr' := List.mem_range.mp hr
        exact ⟨fun a ha => by dsimp only; omega, fun c hc a ha => by
          rw [List.mem_singleton.mp hc]; omega⟩
    · exact hpost_disj ℓ hℓn g hg
  -- Two clean cases: either `u` has a last `true` bit at `ℓ₀ < n`, or `u` is all `false`.
  by_cases hex1 : ∃ (w : List Bool) (k : ℕ), u = w ++ true :: List.replicate k false
  · obtain ⟨w, k, hu_eq⟩ := hex1
    have hwlt : w.length < n := by have := congrArg List.length hu_eq; simp [hu] at this; omega
    have hmem_iff : u ∈ paddedLang A ↔ w ∈ A := by
      change (∃ w' ∈ A, decodeQueryWord u = some w') ↔ w ∈ A
      simp [hu_eq, decodeQueryWord_append_true_replicate]
    have hsuf_eval : ∀ (m : ℕ) (hm : m ≤ n), ∀ (X : Fin N → Bool),
        (∀ i < n, readBit X i = u.getD i false) →
        (∀ ℓ, n - m ≤ ℓ → ℓ < n → readBit X (n + ℓ) = false) →
        (∀ p, off (n - m) ≤ p → p < N → readBit X p = false) →
        measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (n - m))) (ket X)) (accepting N) =
          if n - m ≤ w.length then Quantum.acceptProb (wB w.length) (gB w.length) w
          else if readBit X (n + w.length) then 1 else 0 := by
      intro m
      induction m with
      | zero =>
        intro _ X hXu _ hXws
        have hsuf0 : suffixCodes (n - 0) = postCodes := by simp [suffixCodes]
        rw [hsuf0, Nat.sub_zero, ite_eq_right (by omega : ¬ n ≤ w.length),
          hpost_eval X hXu (fun p hp1 hp2 => hXws p (by simpa only [Nat.sub_zero] using hp1) hp2)]
        have hps := padSelect_eq_of_padWord (w := w) (k := k)
          (res := List.ofFn fun ℓ : Fin n => readBit X (n + ℓ.val))
          (hu_eq ▸ hu)
        rw [hu_eq, hps, List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hwlt),
          List.getElem_ofFn]
      | succ m ih =>
        intro hm X hXu hXres hXoff
        set ℓ := n - (m + 1)
        have hℓn : ℓ < n := by omega
        have hsucc_eq : n - m = ℓ + 1 := by omega
        have hge := hoff_ge ℓ
        have hbw := hoff_bw ℓ hℓn
        have hws_bw := hoff_end_ws ℓ hℓn
        have hstep_ℓ := hoff_step ℓ
        have hsplit : suffixCodes ℓ =
            ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) ++
            ((gB ℓ).map (shift (off ℓ)) ++ (false, n + ℓ, [off ℓ]) :: suffixCodes (ℓ + 1)) := by
          have hr : (List.range (m + 1)).map (· + ℓ) =
              ℓ :: (List.range m).map (· + (ℓ + 1)) := by
            refine List.ext_getElem (by simp) fun i hi _ => ?_
            cases i with
            | zero => simp
            | succ i => simp; omega
          simp only [suffixCodes, show n - ℓ = m + 1 by omega, show n - (ℓ + 1) = m by omega, hr,
            List.flatMap_cons, stepCodes, List.append_assoc, List.cons_append, List.nil_append]
        rw [hsplit, Circuit.ofCodes_append, Quantum.Circuit.eval_append]
        have hcopy_cl : IsClassical N ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) := by
          intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have hi' := List.mem_range.mp hi
          have hlt := hoff_add_lt ℓ hℓn i hi'
          exact ⟨rfl, wellFormed_cnot (by omega) (by omega) (by omega)⟩
        rw [Circuit.eval_ofCodes_ket hcopy_cl]
        set X1 := classicalRun ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) X
        have hcopy_read : ∀ g ∈ ((List.range ℓ).map fun i => (false, off ℓ + i, [i])),
            ∀ g' ∈ ((List.range ℓ).map fun i => (false, off ℓ + i, [i])),
              target g ∉ controls g' := by
          intro g hg g' hg' hmem
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
          have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
          simp only [target_mk, controls_mk, List.mem_singleton] at hmem; omega
        have hX1 (p : ℕ) : readBit X1 p =
            if off ℓ ≤ p ∧ p < off ℓ + ℓ then u.getD (p - off ℓ) false else readBit X p := by
          have hfold : ∀ (r : ℕ) (hr : r ≤ ℓ),
              ((List.range r).map fun i => ((false, off ℓ + i, [i]) : GateCode)).foldl
                (fun b g => b ^^ (decide (p = target g) && (controls g).all (readBit X)))
                (readBit X p) =
              if off ℓ ≤ p ∧ p < off ℓ + r then readBit X p ^^ readBit X (p - off ℓ)
              else readBit X p := by
            intro r
            induction r with
            | zero => intro _; simp
            | succ r ih' =>
              intro hr
              rw [List.range_succ, List.map_append, List.foldl_append, ih' (by omega)]
              simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, target_mk,
                controls_mk, List.all_cons, List.all_nil, Bool.and_true]
              by_cases hpr : p = off ℓ + r
              · subst hpr
                have h2 : off ℓ ≤ off ℓ + r ∧ off ℓ + r < off ℓ + (r + 1) := by omega
                simp [h2]
              · have hiff : (off ℓ ≤ p ∧ p < off ℓ + (r + 1)) ↔ (off ℓ ≤ p ∧ p < off ℓ + r) := by
                  omega
                simp [hpr, hiff]
          rw [readBit_classicalRun_of_forall_notMem hcopy_cl hcopy_read X p, hfold ℓ le_rfl]
          split_ifs with hp
          · have hlt := hoff_add_lt ℓ hℓn (p - off ℓ) (by omega)
            rw [hXoff p hp.1 (by omega), Bool.false_xor, hXu _ (by omega)]
          · rfl
        have hoff_end : off ℓ + wB ℓ ≤ N := by omega
        have hX1_dst : X1 ⟨n + ℓ, by omega⟩ = false := by
          rw [← readBit_of_lt X1 (by omega), hX1, ite_eq_right (by omega)]
          exact hXres ℓ le_rfl hℓn
        rw [measureProb_disjoint_oracle_step (lt_of_lt_of_le (by omega) (hcirc ℓ).1)
          (by omega) hoff_end (by omega) (fun i _ => by omega) (hcirc ℓ).2.2.2.1
          (hsuf_wf_at ℓ hℓn) (hsuf_disj_at ℓ hℓn) X1 hX1_dst]
        have hX1_in : X1 ∘ blockEmb (off ℓ) hoff_end = inputState (wB ℓ) (u.take ℓ) := by
          have htake_le : (u.take ℓ).length ≤ wB ℓ := by
            rw [List.length_take]
            exact (Nat.min_le_left _ _).trans (le_trans (le_max_left ℓ 1) (hcirc ℓ).1)
          refine funext_readBit fun i => ?_
          by_cases hi : i < wB ℓ
          · rw [readBit_of_lt _ hi, Function.comp_apply,
              ← readBit_fin X1 (blockEmb (off ℓ) hoff_end ⟨i, hi⟩), blockEmb_apply_val,
              hX1, readBit_inputState htake_le]
            simp only
            by_cases hiℓ : i < ℓ
            · rw [ite_eq_left (by omega), show i + off ℓ - off ℓ = i by omega,
                List.getD_eq_getElem (u.take ℓ) false (by simp [hu]; omega), List.getElem_take,
                List.getD_eq_getElem u false (by omega)]
            · rw [ite_eq_right (by omega),
                hXoff (i + off ℓ) (by omega) (by omega),
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hu]; omega)]
              rfl
          · rw [readBit_of_le _ (not_lt.mp hi), readBit_of_le _ (not_lt.mp hi)]
        have hX1_t := ih (by omega) (Function.update X1 ⟨n + ℓ, by omega⟩ true)
          (fun i hi => by
            rw [readBit_of_lt _ (by omega), Function.update_of_ne (by simp [Fin.ext_iff]; omega),
              ← readBit_of_lt X1 (by omega), hX1, ite_eq_right (by omega), hXu i hi])
          (fun j hj1 hj2 => by
            rw [readBit_of_lt _ (by omega), Function.update_of_ne (by simp [Fin.ext_iff]; omega),
              ← readBit_of_lt X1 (by omega), hX1, ite_eq_right (by omega),
              hXres j (by omega) hj2])
          (fun p hp1 hp2 => by
            rw [hsucc_eq] at hp1
            rw [readBit_of_lt _ hp2, Function.update_of_ne (by simp [Fin.ext_iff]; omega),
              ← readBit_of_lt X1 hp2, hX1, ite_eq_right (by omega), hXoff p (by omega) hp2])
        have hX1_f := ih (by omega) X1
          (fun i hi => by rw [hX1, ite_eq_right (by omega), hXu i hi])
          (fun j hj1 hj2 => by rw [hX1, ite_eq_right (by omega), hXres j (by omega) hj2])
          (fun p hp1 hp2 => by
            rw [hsucc_eq] at hp1
            rw [hX1, ite_eq_right (by omega), hXoff p (by omega) hp2])
        rw [hsucc_eq] at hX1_t hX1_f
        rw [hX1_in, hX1_t, hX1_f]
        by_cases hℓw : ℓ = w.length
        · have htake : u.take ℓ = w := by rw [hℓw, hu_eq, List.take_left]
          have ht1 : readBit (Function.update X1 ⟨n + ℓ, by omega⟩ true) (n + w.length) = true := by
            rw [← hℓw, readBit_of_lt _ (by omega), Function.update_self]
          have hf0 : readBit X1 (n + w.length) = false := by
            rw [← hℓw, readBit_of_lt _ (by omega)]; exact hX1_dst
          simp only [htake, show ℓ ≤ w.length by omega, show ¬ ℓ + 1 ≤ w.length by omega,
            ↓reduceIte, ht1, hf0, Bool.false_eq_true, mul_one, mul_zero, add_zero]
          rw [hℓw]; rfl
        · by_cases hlt : ℓ < w.length
          · simp only [show ℓ ≤ w.length by omega, show ℓ + 1 ≤ w.length by omega, ↓reduceIte]
            ring
          · have hgt : w.length < ℓ := by omega
            have hsame : readBit (Function.update X1 ⟨n + ℓ, by omega⟩ true) (n + w.length) =
                readBit X (n + w.length) := by
              rw [readBit_of_lt _ (by omega),
                Function.update_of_ne (by simp [Fin.ext_iff]; omega),
                ← readBit_of_lt X1 (by omega), hX1, ite_eq_right (by omega)]
            have hsame2 : readBit X1 (n + w.length) = readBit X (n + w.length) := by
              rw [hX1, ite_eq_right (by omega)]
            simp only [show ¬ ℓ ≤ w.length by omega, show ¬ ℓ + 1 ≤ w.length by omega, ↓reduceIte,
              hsame, hsame2]
            ring
    have h0 := hsuf_eval n le_rfl (inputState N u)
      (fun i hi => by rw [readBit_inputState (by omega)])
      (fun ℓ _ hℓ => by
        rw [readBit_inputState (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]; rfl)
      (fun p hp1 _ => by
        have hge0 := hoff_ge (n - n)
        rw [readBit_inputState (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]; rfl)
    have hfull : suffixCodes (n - n) = allCodes := by
      simp [suffixCodes, allCodes]
    rw [hfull, Nat.sub_self, ite_eq_left (Nat.zero_le _)] at h0
    change (u ∈ paddedLang A → 2 / 3 ≤ measureProb (Circuit.eval (Circuit.ofCodes N allCodes)
        (ket (inputState N u))) (accepting N)) ∧
      (u ∉ paddedLang A → measureProb (Circuit.eval (Circuit.ofCodes N allCodes)
        (ket (inputState N u))) (accepting N) ≤ 1 / 3)
    rw [h0, hmem_iff]
    exact (hcirc w.length).2.2.2.2 w rfl
  · -- `u` has no `true` bit at all, so `u ∉ paddedLang A` and acceptance probability is `0`.
    obtain ⟨hall_f', _, hnot_mem⟩ := eq_replicate_false_of_not_padWord hex1
    have hall_f : ∀ i < n, u.getD i false = false := fun i hi => hall_f' i (hu ▸ hi)
    have hnot_mem : u ∉ paddedLang A := hnot_mem A
    have hsuf_zero : ∀ (m : ℕ) (hm : m ≤ n), ∀ (X : Fin N → Bool),
        (∀ i < n, readBit X i = u.getD i false) →
        (∀ ℓ, n - m ≤ ℓ → ℓ < n → readBit X (n + ℓ) = false) →
        (∀ p, off (n - m) ≤ p → p < N → readBit X p = false) →
        measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (n - m))) (ket X))
          (accepting N) = 0 := by
      intro m
      induction m with
      | zero =>
        intro _ X hXu _ hXws
        have hsuf0 : suffixCodes (n - 0) = postCodes := by simp [suffixCodes]
        rw [hsuf0, hpost_eval X hXu (fun p hp1 hp2 => hXws p (by simpa [ws, off] using hp1) hp2),
          padSelect_eq_false_of_all_false hu hall_f]
        simp
      | succ m ih =>
        intro hm X hXu hXres hXoff
        set ℓ := n - (m + 1)
        have hℓn : ℓ < n := by omega
        have hsucc_eq : n - m = ℓ + 1 := by omega
        have hge := hoff_ge ℓ
        have hbw := hoff_bw ℓ hℓn
        have hws_bw := hoff_end_ws ℓ hℓn
        have hstep_ℓ := hoff_step ℓ
        have hsplit : suffixCodes ℓ =
            ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) ++
            ((gB ℓ).map (shift (off ℓ)) ++ (false, n + ℓ, [off ℓ]) :: suffixCodes (ℓ + 1)) := by
          have hr : (List.range (m + 1)).map (· + ℓ) =
              ℓ :: (List.range m).map (· + (ℓ + 1)) := by
            refine List.ext_getElem (by simp) fun i hi _ => ?_
            cases i with
            | zero => simp
            | succ i => simp; omega
          simp only [suffixCodes, show n - ℓ = m + 1 by omega, show n - (ℓ + 1) = m by omega, hr,
            List.flatMap_cons, stepCodes, List.append_assoc, List.cons_append, List.nil_append]
        rw [hsplit, Circuit.ofCodes_append, Quantum.Circuit.eval_append]
        have hcopy_cl : IsClassical N ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) := by
          intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have hi' := List.mem_range.mp hi
          have hlt := hoff_add_lt ℓ hℓn i hi'
          exact ⟨rfl, wellFormed_cnot (by omega) (by omega) (by omega)⟩
        rw [Circuit.eval_ofCodes_ket hcopy_cl]
        set X1 := classicalRun ((List.range ℓ).map fun i => (false, off ℓ + i, [i])) X
        have hX1_off (p : ℕ) (hp : p < off ℓ ∨ off ℓ + ℓ ≤ p) : readBit X1 p = readBit X p := by
          refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
          have hi' := List.mem_range.mp hi
          change off ℓ + i ≠ p; omega
        have hoff_end : off ℓ + wB ℓ ≤ N := by omega
        have hX1_dst : X1 ⟨n + ℓ, by omega⟩ = false := by
          rw [← readBit_of_lt X1 (by omega), hX1_off _ (Or.inl (by omega))]
          exact hXres ℓ le_rfl hℓn
        rw [measureProb_disjoint_oracle_step (lt_of_lt_of_le (by omega) (hcirc ℓ).1)
          (by omega) hoff_end (by omega) (fun i _ => by omega) (hcirc ℓ).2.2.2.1
          (hsuf_wf_at ℓ hℓn) (hsuf_disj_at ℓ hℓn) X1 hX1_dst]
        have hX1_t := ih (by omega) (Function.update X1 ⟨n + ℓ, by omega⟩ true)
          (fun i hi => by
            rw [readBit_of_lt _ (by omega), Function.update_of_ne (by simp [Fin.ext_iff]; omega),
              ← readBit_of_lt X1 (by omega), hX1_off _ (Or.inl (by omega)), hXu i hi])
          (fun j hj1 hj2 => by
            rw [readBit_of_lt _ (by omega), Function.update_of_ne (by simp [Fin.ext_iff]; omega),
              ← readBit_of_lt X1 (by omega), hX1_off _ (Or.inl (by omega)),
              hXres j (by omega) hj2])
          (fun p hp1 hp2 => by
            rw [hsucc_eq] at hp1
            rw [readBit_of_lt _ hp2, Function.update_of_ne (by simp [Fin.ext_iff]; omega),
              ← readBit_of_lt X1 hp2, hX1_off _ (Or.inr (by omega)), hXoff p (by omega) hp2])
        have hX1_f := ih (by omega) X1
          (fun i hi => by rw [hX1_off _ (Or.inl (by omega)), hXu i hi])
          (fun j hj1 hj2 => by rw [hX1_off _ (Or.inl (by omega)), hXres j (by omega) hj2])
          (fun p hp1 hp2 => by
            rw [hsucc_eq] at hp1
            rw [hX1_off _ (Or.inr (by omega)), hXoff p (by omega) hp2])
        rw [hsucc_eq] at hX1_t hX1_f
        rw [hX1_t, hX1_f]; ring
    have h0 := hsuf_zero n le_rfl (inputState N u)
      (fun i hi => by rw [readBit_inputState (by omega)])
      (fun ℓ _ hℓ => by
        rw [readBit_inputState (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]; rfl)
      (fun p hp1 _ => by
        have hge0 := hoff_ge (n - n)
        rw [readBit_inputState (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]; rfl)
    have hfull : suffixCodes (n - n) = allCodes := by simp [suffixCodes, allCodes]
    rw [hfull] at h0
    refine ⟨fun h => absurd h hnot_mem, fun _ => ?_⟩
    change measureProb (Circuit.eval (Circuit.ofCodes N allCodes) (ket (inputState N u)))
        (accepting N) ≤ 1 / 3
    rw [h0]; norm_num

/-- Per-length quantum circuit construction simulating a deterministic polynomial-time oracle
machine `M` making at most `T n` queries against `A`, given uniform replay circuits `prepC`/`finC`
and `BQPSIZE sA` circuits for `paddedLang A`. -/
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
  -- Build the amplified quantum oracle circuit `(Wq, gsq)` at padded length `T n + 1`.
  obtain ⟨w0, gs0, hw0_lo, _, hgs0_len, hgs0_wf, hgs0_dec⟩ :=
    exists_compact_gateCodes_of_mem_BQPSIZE hpadA (T n + 1)
  have hamp := exists_amplified_gateCodes (m := T n + 3) hw0_lo hgs0_wf hgs0_dec
  set Wq := Amplify.width w0 (12 * (T n + 3)) (6 * (T n + 3))
  set gsq := Amplify.codes (T n + 1) w0 (12 * (T n + 3)) (6 * (T n + 3)) gs0
  obtain ⟨hWq_lo, hgsq_len, hgsq_wf, hgsq_dec⟩ := hamp
  have hgsq_le : gsq.length ≤ sAmp := by
    rw [hgsq_len]; dsimp only [sAmp]
    have := Nat.mul_le_mul_left (12 * (T n + 3)) hgs0_len; omega
  -- Wire layout at input length `n`.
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
    dsimp only [base]; rw [Nat.add_mul, one_mul]; omega
  have hbase_le (i : ℕ) (hi : i ≤ T n) : base i ≤ finBase :=
    Nat.add_le_add_left (Nat.mul_le_mul_right Sstep hi) _
  let stepPrep (i : ℕ) : List GateCode :=
    shiftRevCodes (List.range (n + T n))
      ((List.range (T n + 1)).map (· + qOff i) ++ [isQWire i]) (base i) (prepC (n, i)).code
  let stepCodes (i : ℕ) : List GateCode :=
    stepPrep i ++ gsq.map (shift (qOff i)) ++
      [(false, rawAns i, [qOff i]), (false, n + i, [isQWire i, rawAns i])]
  let finCodes : List GateCode :=
    shiftRevCodes (List.range (n + T n)) [finOut] finBase (finC n).code ++ swapCodes finOut
  let allCodes : List GateCode := (List.range (T n)).flatMap stepCodes ++ finCodes
  have hfin_cl : IsClassical N finCodes := by
    refine IsClassical.append.mpr ⟨isClassical_shiftRevCodes _ _ _ _ (by
        have := hfin_le n; simp only [List.length_range]; omega)
      (fun j hj => by
        simp only [List.length_range] at hj
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_range]
        exact ⟨by omega, fun r _ => by omega⟩)
      (fun j hj => by
        simp only [List.length_singleton] at hj
        obtain rfl : j = 0 := by omega
        simp only [List.getD_cons_zero]
        exact ⟨by omega, fun r hr => by
          have := hfin_le n; simp only [List.length_range] at hr; omega⟩),
      isClassical_swapCodes (by omega) (by omega)⟩
  have hprep_cl (i : ℕ) (hi : i < T n) : IsClassical N (stepPrep i) := by
    have hbi_ge := hbase_ge i
    have hbi1 : base i + Sstep ≤ finBase := by rw [← hbase_step]; exact hbase_le (i + 1) hi
    have hgp := hprep_le n i hi
    have hq_def : qOff i = base i + Wp := rfl
    have hisQ_def : isQWire i = base i + Wp + Wq := rfl
    refine isClassical_shiftRevCodes _ _ _ _ (by simp only [List.length_range]; omega)
      (fun j hj => by
        simp only [List.length_range] at hj
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_range]
        exact ⟨by omega, fun r _ => by omega⟩)
      (fun j hj => by
        simp only [List.length_append, List.length_map, List.length_range,
          List.length_singleton] at hj
        by_cases h1 : j < T n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp [h1]),
            List.getElem_map, List.getElem_range]
          exact ⟨by omega, fun r hr => by simp only [List.length_range] at hr; omega⟩
        · obtain rfl : j = T n + 1 := by omega
          have hlast :
              ((List.range (T n + 1)).map (· + qOff i) ++ [isQWire i]).getD (T n + 1) 0 =
                isQWire i := by
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
            simp
          rw [hlast]
          exact ⟨by omega, fun r hr => by simp only [List.length_range] at hr; omega⟩)
  have hstep_wf (i : ℕ) (hi : i < T n) : ∀ g ∈ stepCodes i, g.WellFormed N := by
    have hbi_ge := hbase_ge i
    have hbi1 : base i + Sstep ≤ finBase := by rw [← hbase_step]; exact hbase_le (i + 1) hi
    have hq_def : qOff i = base i + Wp := rfl
    have hisQ_def : isQWire i = base i + Wp + Wq := rfl
    have hraw_def : rawAns i = base i + Wp + Wq + 1 := rfl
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
      T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2) +
        (n + T n + 3 * Gp n + 1 + 3) := by
    have hflat : ((List.range (T n)).flatMap stepCodes).length ≤
        T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2) := by
      rw [List.length_flatMap]
      have hle : ∀ i ∈ List.range (T n),
          (stepCodes i).length ≤ (n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2 := fun i hi => by
        have hi' := List.mem_range.mp hi
        have h1 := length_shiftRevCodes_le (List.range (n + T n))
          ((List.range (T n + 1)).map (· + qOff i) ++ [isQWire i]) (base i) (prepC (n, i)).code
        have h2 := hprep_le n i hi'
        simp only [stepCodes, stepPrep, List.length_append, List.length_map, List.length_range,
          List.length_cons, List.length_nil] at h1 ⊢
        omega
      calc ((List.range (T n)).map fun i => (stepCodes i).length).sum
          ≤ ((List.range (T n)).map fun _ =>
              (n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2).sum := List.sum_le_sum hle
        _ = T n * ((n + T n + 3 * Gp n + (T n + 2)) + sAmp + 2) := by
            simp [List.map_const', List.sum_replicate]
    have hfin_len : finCodes.length ≤ n + T n + 3 * Gp n + 1 + 3 := by
      have h1 := length_shiftRevCodes_le (List.range (n + T n)) [finOut] finBase (finC n).code
      have h2 := hfin_le n
      have h3 : (swapCodes finOut).length = 3 := by simp [swapCodes, swapWireCodes]
      simp only [finCodes, List.length_append, List.length_range, List.length_singleton, h3] at h1 ⊢
      omega
    rw [List.length_append]; omega
  refine ⟨N, allCodes, by omega, hlen_all, fun g hg => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      exact hstep_wf i (List.mem_range.mp hi) g hg
    · exact (hfin_cl g hg).2
  -- Backward error-accumulation induction over the `T n` oracle steps!
  set canon := M.oracleReplies g (T n) x
  have hcanon_len : canon.length = T n := M.length_oracleReplies g (T n) x
  set target : ℝ := if x ∈ L then 1 else 0
  set ε : ℝ := ((2 : ℝ) ^ (T n + 3))⁻¹
  have hε_nn : 0 ≤ ε := by positivity
  let suffixCodes (i : ℕ) : List GateCode :=
    ((List.range (T n - i)).map (· + i)).flatMap stepCodes ++ finCodes
  have hstep_disj (i : ℕ) (hi : i < T n) (j : ℕ) (hj : i < j) (hjn : j < T n) :
      ∀ g ∈ stepCodes j, (∀ r < Wq, g.2.1 ≠ qOff i + r) ∧
        ∀ c ∈ g.2.2, ∀ r < Wq, c ≠ qOff i + r := by
    have hbi_ge := hbase_ge i
    have hq_def : qOff i = base i + Wp := rfl
    have hqj_def : qOff j = base j + Wp := rfl
    have hisQj_def : isQWire j = base j + Wp + Wq := rfl
    have hrawj_def : rawAns j = base j + Wp + Wq + 1 := rfl
    have hlt : qOff i + Wq ≤ base j := by
      have h1 : base (i + 1) ≤ base j :=
        Nat.add_le_add_left (Nat.mul_le_mul_right Sstep hj) _
      rw [hbase_step] at h1; omega
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · unfold stepPrep shiftRevCodes at hg
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
            have ha' : a < n + T n := by simpa only [List.length_range] using List.mem_range.mp ha
            rw [List.getD_eq_getElem _ _ (by simp [ha']), List.getElem_range]
            exact ⟨fun r hr => by dsimp only; omega, fun c hc r hr => by
              rw [List.mem_singleton.mp hc]; omega⟩
          · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
            rcases g₀ with ⟨b, t, cs⟩
            exact ⟨fun r hr => by simp [shift, GateCode.relabel]; omega, fun c hc r hr => by
              simp only [shift, GateCode.relabel, List.mem_map] at hc
              obtain ⟨c', _, rfl⟩ := hc; omega⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
          have ha' := List.mem_range.mp ha
          have hout_ge : base j ≤
              ((List.range (T n + 1)).map (· + qOff j) ++ [isQWire j]).getD a 0 := by
            simp only [List.length_append, List.length_map, List.length_range,
              List.length_singleton] at ha'
            by_cases h1 : a < T n + 1
            · rw [List.getD_eq_getElem _ _ (by simp; omega),
                List.getElem_append_left (by simp [h1]), List.getElem_map, List.getElem_range]
              omega
            · obtain rfl : a = T n + 1 := by omega
              rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
              simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
              omega
          exact ⟨fun r hr => by dsimp only; omega, fun c hc r hr => by
            rw [List.mem_singleton.mp hc]; omega⟩
      · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
        rcases g₀ with ⟨b, t, cs⟩
        exact ⟨fun r hr => by simp [shift, GateCode.relabel]; omega, fun c hc r hr => by
          simp only [shift, GateCode.relabel, List.mem_map] at hc
          obtain ⟨c', _, rfl⟩ := hc; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨fun r hr => by dsimp only; omega, fun c hc r hr => by
          rw [List.mem_singleton.mp hc]; omega⟩
      · exact ⟨fun r hr => by dsimp only; omega, fun c hc r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> omega⟩
  have hfin_disj (i : ℕ) (hi : i < T n) :
      ∀ g ∈ finCodes, (∀ r < Wq, g.2.1 ≠ qOff i + r) ∧
        ∀ c ∈ g.2.2, ∀ r < Wq, c ≠ qOff i + r := by
    have hbi_ge := hbase_ge i
    have hq_def : qOff i = base i + Wp := rfl
    have hlt : qOff i + Wq ≤ finBase := by
      have h1 := hbase_le (i + 1) hi; rw [hbase_step] at h1; omega
    dsimp only [finCodes]
    exact shiftRevCodes_swapCodes_disj (fun a ha => by have := List.mem_range.mp ha; omega)
      hlt (by dsimp only [finOut]; omega) (by omega)
  have hind : ∀ (m : ℕ) (hm : m ≤ T n), ∀ (X : Fin N → Bool),
      (∀ j < n, readBit X j = x.getD j false) →
      (∀ j < T n - m, readBit X (n + j) = canon.getD j false) →
      (∀ j, T n - m ≤ j → j < T n → readBit X (n + j) = false) →
      (∀ p, base (T n - m) ≤ p → p < N → readBit X p = false) →
      |measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (T n - m))) (ket X))
          (accepting N) - target| ≤ (m : ℝ) * ε := by
    intro m
    induction m with
    | zero =>
      intro _ X hXx hXc _ hXbase
      have hsuf0 : suffixCodes (T n - 0) = finCodes := by simp [suffixCodes]
      have hbase0 : base (T n - 0) = finBase := by simp [base, finBase]
      rw [hsuf0, Circuit.eval_ofCodes_ket hfin_cl, measureProb_ket]
      have hacc : classicalRun finCodes X ∈ accepting N ↔ x ∈ L := by
        have hN0 : 0 < N := by omega
        rw [mem_accepting hN0, ← readBit_fin (classicalRun finCodes X) ⟨0, hN0⟩]
        dsimp only [finCodes]
        rw [classicalRun_append, readBit_classicalRun_swapCodes (by omega) (by omega)]
        have hrev := readBit_classicalRun_shiftRevCodes (N := N) (List.range (n + T n)) [finOut]
          finBase (finC n).code (by have := hfin_le n; simp only [List.length_range]; omega)
          (fun j hj => by
            simp only [List.length_range] at hj
            rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_range]
            exact ⟨by omega, fun r _ => by omega⟩)
          (fun j hj => by
            simp only [List.length_singleton] at hj
            obtain rfl : j = 0 := by omega
            simp only [List.getD_cons_zero]
            exact ⟨by omega, fun r hr => by
              have := hfin_le n; simp only [List.length_range] at hr; omega⟩)
          (List.nodup_singleton finOut) X
          (fun r hr => hXbase _ (by rw [hbase0]; omega) (by
            have := hfin_le n; simp only [List.length_range] at hr; omega))
          (fun j hj => by
            simp only [List.length_singleton] at hj
            obtain rfl : j = 0 := by omega
            simp only [List.getD_cons_zero]
            exact hXbase finOut (by rw [hbase0]; omega) (by omega))
        have hout_bit := hrev.1 0 (by simp)
        simp only [List.getD_cons_zero] at hout_bit
        rw [hout_bit]
        have hin_eq : (List.range (n + T n)).map (readBit X) = x ++ canon := by
          refine List.ext_getElem (by simp [hx, hcanon_len]) fun j hj _ => ?_
          simp only [List.length_map, List.length_range] at hj
          simp only [List.getElem_map, List.getElem_range]
          by_cases h1 : j < n
          · rw [List.getElem_append_left (by omega), hXx j h1, List.getD_eq_getElem _ _ (by omega)]
          · have hXc' : readBit X j = canon.getD (j - n) false := by
              simpa only [show n + (j - n) = j by omega] using hXc (j - n) (by omega)
            rw [List.getElem_append_right (by omega), hXc',
              List.getD_eq_getElem canon false (by omega)]
            congr 1; omega
        rw [hin_eq, show (finC n).code.2.getD 0 0 = ((finC n).outputs 0).toNat by
          simp [Circuits.Circuit.code]]
        let xFin : Fin (n + T n) → Bool := fun j => (x ++ canon)[j.val]'(by simp [hx, hcanon_len])
        have hxof : List.ofFn xFin = x ++ canon :=
          List.ext_getElem (by simp [hx, hcanon_len]) fun j hj _ => by
            simp only [xFin, List.getElem_ofFn]
        rw [← hxof, ← Circuits.Circuit.eval_eq_evalOutput, hfinC_sem n xFin 0, hxof]
        simp only [List.take_left' hx, List.drop_left' hx,
          List.take_of_length_le hcanon_len.le, hL_iff x, hx]
        simp [canon]
      rw [if_congr hacc rfl rfl]; simp [target]
    | succ m ih =>
      intro hm X hXx hXc hXrem hXbase
      set i := T n - (m + 1)
      have hin : i < T n := by omega
      have hsucc_eq : T n - m = i + 1 := by omega
      have hbi_ge := hbase_ge i
      have hbi1 : base i + Sstep ≤ finBase := by rw [← hbase_step]; exact hbase_le (i + 1) hin
      have hq_def : qOff i = base i + Wp := rfl
      have hisQ_def : isQWire i = base i + Wp + Wq := rfl
      have hraw_def : rawAns i = base i + Wp + Wq + 1 := rfl
      have hgp := hprep_le n i hin
      have hsplit : suffixCodes i = stepPrep i ++ (gsq.map (shift (qOff i)) ++
          (false, rawAns i, [qOff i]) :: (false, n + i, [isQWire i, rawAns i]) ::
          suffixCodes (i + 1)) := by
        have hr : (List.range (m + 1)).map (· + i) = i :: (List.range m).map (· + (i + 1)) := by
          refine List.ext_getElem (by simp) fun a ha _ => ?_
          cases a with
          | zero => simp
          | succ a => simp; omega
        simp only [suffixCodes, show T n - i = m + 1 by omega, show T n - (i + 1) = m by omega,
          hr, List.flatMap_cons, stepCodes, List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.eval_ofCodes_ket (hprep_cl i hin)]
      set X1 := classicalRun (stepPrep i) X
      set outL := (List.range (T n + 1)).map (· + qOff i) ++ [isQWire i]
      have houtL_len : outL.length = T n + 2 := by simp [outL]
      have houtL_last : outL.getD (T n + 1) 0 = isQWire i := by
        dsimp only [outL]
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
        simp
      have houtL_nd : outL.Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_range.map (fun _ _ h => Nat.add_right_cancel h),
          List.nodup_singleton _, fun a ha b hb => ?_⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        rw [List.mem_singleton.mp hb]
        have hr' := List.mem_range.mp hr; omega
      have hrev := readBit_classicalRun_shiftRevCodes (N := N) (List.range (n + T n)) outL
        (base i) (prepC (n, i)).code (by simp only [List.length_range]; omega)
        (fun j hj => by
          simp only [List.length_range] at hj
          rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_range]
          exact ⟨by omega, fun r _ => by omega⟩)
        (fun j hj => by
          rw [houtL_len] at hj
          by_cases h1 : j < T n + 1
          · rw [List.getD_eq_getElem _ _ (by rw [houtL_len]; omega),
              List.getElem_append_left (by simp [h1]), List.getElem_map, List.getElem_range]
            exact ⟨by omega, fun r hr => by simp only [List.length_range] at hr; omega⟩
          · obtain rfl : j = T n + 1 := by omega
            rw [houtL_last]
            exact ⟨by omega, fun r hr => by simp only [List.length_range] at hr; omega⟩)
        houtL_nd X
        (fun r hr => hXbase _ (by omega) (by simp only [List.length_range] at hr; omega))
        (fun j hj => by
          rw [houtL_len] at hj
          by_cases h1 : j < T n + 1
          · rw [List.getD_eq_getElem _ _ (by rw [houtL_len]; omega),
              List.getElem_append_left (by simp [h1]), List.getElem_map, List.getElem_range]
            exact hXbase _ (by omega) (by omega)
          · obtain rfl : j = T n + 1 := by omega
            rw [houtL_last]
            exact hXbase _ (by omega) (by omega))
      -- Identify the input list read by `prepC (n, i)` and its exact outputs.
      set ansCur : List Bool := canon.take i ++ List.replicate (T n - i) false
      have hansCur_len : ansCur.length = T n := by simp [ansCur, hcanon_len]; omega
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
            rw [hXc', List.getElem_append_left (by simp [hcanon_len]; omega),
              List.getElem_take, List.getD_eq_getElem canon false (by omega)]
            congr 1; omega
          · have hXr' : readBit X j = false := by
              simpa only [show n + (j - n) = j by omega] using hXrem (j - n) (by omega) (by omega)
            rw [hXr', List.getElem_append_right (by simp [hcanon_len]; omega),
              List.getElem_replicate]
      have htake_ans : ansCur.take i = canon.take i := by
        rw [List.take_append_of_le_length (by simp [hcanon_len]; omega), List.take_take, min_self]
      set cfg := M.replayPrefix x (canon.take i) i
      have hcfg_eq : cfg = M.replayPrefix x canon i := by
        dsimp only [cfg]
        rw [Turing.MultiTapePTM.replayPrefix, Turing.MultiTapePTM.replayPrefix, List.take_take,
          min_self]
      set req := M.pendingRequest cfg
      have hreq_len : req.length ≤ T n := by
        have h1 := M.length_pendingRequest_replayPrefix_le x (canon.take i) i
        exact h1.trans (by simp; omega)
      set isQ := (M.pendingQuery cfg).isSome
      have hprep_out (j : ℕ) (hj : j < T n + 2) :
          readBit X1 (outL.getD j 0) = (encodeQueryWord (T n + 1) req ++ [isQ]).getD j false := by
        rw [hrev.1 j (by rw [houtL_len]; exact hj), hin_eq]
        have hco : (prepC (n, i)).code.2.getD j 0 = ((prepC (n, i)).outputs ⟨j, hj⟩).toNat := by
          rw [show (prepC (n, i)).code.2 =
              List.ofFn fun a : Fin (T n + 2) => ((prepC (n, i)).outputs a).toNat from rfl,
            List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]
        rw [hco]
        let xFin : Fin (n + T n) → Bool := fun a => (x ++ ansCur)[a.val]'(by simp [hx, hansCur_len])
        have hxof : List.ofFn xFin = x ++ ansCur :=
          List.ext_getElem (by simp [hx, hansCur_len]) fun a ha _ => by
            simp only [xFin, List.getElem_ofFn]
        rw [← hxof, ← Circuits.Circuit.eval_eq_evalOutput, hprepC_sem (n, i) xFin ⟨j, hj⟩, hxof]
        simp only [List.take_left' hx, List.drop_left' hx, List.take_of_length_le hansCur_len.le,
          htake_ans, cfg, req, isQ]
      have hX1_qOff (r : ℕ) (hr : r < T n + 1) :
          readBit X1 (qOff i + r) = (encodeQueryWord (T n + 1) req).getD r false := by
        have h := hprep_out r (by omega)
        rw [List.getD_eq_getElem outL 0 (by rw [houtL_len]; omega),
          List.getElem_append_left (by simp [hr]), List.getElem_map, List.getElem_range,
          Nat.add_comm] at h
        rw [h, List.getD_eq_getElem _ _ (by simp [length_encodeQueryWord]; omega),
          List.getElem_append_left (by rw [length_encodeQueryWord]; exact hr),
          ← List.getD_eq_getElem _ _ (by rw [length_encodeQueryWord]; exact hr)]
      have hX1_isQ : readBit X1 (isQWire i) = isQ := by
        have h := hprep_out (T n + 1) (by omega)
        rw [houtL_last] at h
        have hplen : (encodeQueryWord (T n + 1) req).length = T n + 1 :=
          length_encodeQueryWord (T n + 1) req
        rw [h, List.getD_eq_getElem _ _ (by simp [hplen]),
          List.getElem_append_right (by omega)]
        simp only [hplen, Nat.sub_self, List.getElem_singleton]
      have hX1_off (p : ℕ) (hp_out : p ∉ outL)
          (hp_ws : p < base i ∨ base i + (n + T n) + (prepC (n, i)).code.1.length < p) :
          readBit X1 p = readBit X p :=
        hrev.2 p hp_out (by simp only [List.length_range]; exact hp_ws)
      have hX1_lt_base (p : ℕ) (hp : p < base i) : readBit X1 p = readBit X p := by
        refine hX1_off p (fun hmem => ?_) (Or.inl hp)
        rcases List.mem_append.mp hmem with hmem | hmem
        · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem; omega
        · have := List.mem_singleton.mp hmem; omega
      have hX1_ge_raw (p : ℕ) (hp : rawAns i ≤ p) : readBit X1 p = readBit X p := by
        refine hX1_off p (fun hmem => ?_) (Or.inr (by omega))
        rcases List.mem_append.mp hmem with hmem | hmem
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
          have hr' := List.mem_range.mp hr; omega
        · have := List.mem_singleton.mp hmem; omega
      have hX1_raw : X1 ⟨rawAns i, by omega⟩ = false := by
        rw [← readBit_of_lt X1 (by omega), hX1_ge_raw _ le_rfl]
        exact hXbase _ (by omega) (by omega)
      -- Apply `measureProb_disjoint_oracle_step` to `gsq` on `qOff i .. qOff i + Wq - 1`!
      set restCodes : List GateCode :=
        (false, n + i, [isQWire i, rawAns i]) :: suffixCodes (i + 1)
      have hrest_wf : ∀ g ∈ restCodes, g.WellFormed N := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact wellFormed_toffoli (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
            exact hstep_wf _ (by have := List.mem_range.mp hr; omega) g hg
          · exact (hfin_cl g hg).2
      have hrest_disj : ∀ g ∈ restCodes,
          (∀ r < Wq, g.2.1 ≠ qOff i + r) ∧ ∀ c ∈ g.2.2, ∀ r < Wq, c ≠ qOff i + r := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨fun r hr => by dsimp only; omega, fun c hc r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> omega⟩
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
            exact hstep_disj i hin _ (by omega) (by have := List.mem_range.mp hr; omega) g hg
          · exact hfin_disj i hin g hg
      have hqOff_end : qOff i + Wq ≤ N := by omega
      rw [measureProb_disjoint_oracle_step (lt_of_lt_of_le (by omega) hWq_lo) (by omega)
        hqOff_end (by omega) (fun r hr => by omega) hgsq_wf hrest_wf hrest_disj X1 hX1_raw]
      have hX1_qIn : X1 ∘ blockEmb (qOff i) hqOff_end =
          inputState Wq (encodeQueryWord (T n + 1) req) := by
        have hpad_le : (encodeQueryWord (T n + 1) req).length ≤ Wq :=
          (length_encodeQueryWord (T n + 1) req).le.trans hWq_ge
        refine funext_readBit fun r => ?_
        by_cases hr : r < Wq
        · rw [readBit_of_lt _ hr, Function.comp_apply,
            ← readBit_fin X1 (blockEmb (qOff i) hqOff_end ⟨r, hr⟩), blockEmb_apply_val,
            readBit_inputState hpad_le]
          by_cases hr1 : r < T n + 1
          · rw [Nat.add_comm, hX1_qOff r hr1]
          · have hnot : r + qOff i ∉ outL := by
              intro hmem; rcases List.mem_append.mp hmem with hmem | hmem
              · obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
                have := List.mem_range.mp ha; omega
              · have := List.mem_singleton.mp hmem; omega
            rw [hX1_off _ hnot (Or.inr (by omega)), hXbase _ (by omega) (by omega),
              List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by rw [length_encodeQueryWord]; omega)]
            rfl
        · rw [readBit_of_le _ (not_lt.mp hr), readBit_of_le _ (not_lt.mp hr)]
      rw [hX1_qIn]
      set pQ := Quantum.acceptProb Wq gsq (encodeQueryWord (T n + 1) req)
      have hpQ0 : 0 ≤ pQ := acceptProb_nonneg Wq gsq (encodeQueryWord (T n + 1) req)
      have hpQ1 : pQ ≤ 1 := acceptProb_le_one Wq gsq (encodeQueryWord (T n + 1) req)
      have h1pQ0 : 0 ≤ 1 - pQ := sub_nonneg.mpr hpQ1
      -- Step across the Toffoli `(false, n + i, [isQWire i, rawAns i])` on both branches.
      have htof_cl : IsClassical N [(false, n + i, [isQWire i, rawAns i])] :=
        fun g hg => by rw [List.mem_singleton.mp hg]; exact ⟨rfl, hrest_wf _ List.mem_cons_self⟩
      have hsplit_rest : restCodes = [(false, n + i, [isQWire i, rawAns i])] ++
          suffixCodes (i + 1) := rfl
      have hbranch (b : Bool) :
          let Xb := if b then Function.update X1 ⟨rawAns i, by omega⟩ true else X1
          let Yb := classicalRun [(false, n + i, [isQWire i, rawAns i])] Xb
          measureProb (Circuit.eval (Circuit.ofCodes N restCodes) (ket Xb)) (accepting N) =
            measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1))) (ket Yb))
              (accepting N) ∧
          (∀ j < n, readBit Yb j = x.getD j false) ∧
          (∀ j < i, readBit Yb (n + j) = canon.getD j false) ∧
          readBit Yb (n + i) = (isQ && b) ∧
          (∀ j, i + 1 ≤ j → j < T n → readBit Yb (n + j) = false) ∧
          (∀ p, base (i + 1) ≤ p → p < N → readBit Yb p = false) := by
        dsimp only
        set Xb := if b then Function.update X1 ⟨rawAns i, by omega⟩ true else X1
        have hXb_ne (p : ℕ) (hp : p ≠ rawAns i) : readBit Xb p = readBit X1 p := by
          cases b
          · rfl
          · by_cases hpN : p < N
            · simp only [Xb, ↓reduceIte, readBit_of_lt _ hpN,
                Function.update_of_ne (show (⟨p, hpN⟩ : Fin N) ≠ ⟨rawAns i, by omega⟩ by
                  simp [Fin.ext_iff, hp])]
            · rw [readBit_of_le _ (not_lt.mp hpN), readBit_of_le _ (not_lt.mp hpN)]
        have hXb_raw : readBit Xb (rawAns i) = b := by
          cases b
          · simp only [Xb, Bool.false_eq_true, ↓reduceIte]
            rw [readBit_of_lt X1 (by omega)]; exact hX1_raw
          · simp only [Xb, ↓reduceIte]
            rw [readBit_of_lt _ (by omega), Function.update_self]
        refine ⟨by rw [hsplit_rest, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
            Circuit.eval_ofCodes_ket htof_cl],
          fun j hj => by
            rw [show readBit (classicalRun [(false, n + i, [isQWire i, rawAns i])] Xb) j =
              readBit Xb j from by
              simp [classicalRun_cons, classicalRun_nil, readBit_classicalStep,
                show j ≠ n + i by omega],
              hXb_ne j (by omega), hX1_lt_base j (by omega), hXx j hj],
          fun j hj => by
            rw [show readBit (classicalRun [(false, n + i, [isQWire i, rawAns i])] Xb) (n + j) =
              readBit Xb (n + j) from by
              simp [classicalRun_cons, classicalRun_nil, readBit_classicalStep,
                show j ≠ i by omega],
              hXb_ne (n + j) (by omega), hX1_lt_base (n + j) (by omega), hXc j hj],
          by
            simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
              controls_mk, List.all_cons, List.all_nil, Bool.and_true, show n + i < N by omega,
              and_true, decide_true, Bool.true_and, hXb_ne (isQWire i) (by omega),
              hX1_isQ, hXb_raw, hXb_ne (n + i) (by omega), hX1_lt_base (n + i) (by omega),
              hXrem i le_rfl hin, Bool.false_xor],
          fun j hj1 hj2 => by
            rw [show readBit (classicalRun [(false, n + i, [isQWire i, rawAns i])] Xb) (n + j) =
              readBit Xb (n + j) from by
              simp [classicalRun_cons, classicalRun_nil, readBit_classicalStep,
                show j ≠ i by omega],
              hXb_ne (n + j) (by omega), hX1_lt_base (n + j) (by omega),
              hXrem j (by omega) hj2],
          fun p hp1 hp2 => by
            rw [hbase_step] at hp1
            rw [show readBit (classicalRun [(false, n + i, [isQWire i, rawAns i])] Xb) p =
              readBit Xb p from by
              simp [classicalRun_cons, classicalRun_nil, readBit_classicalStep,
                show p ≠ n + i by omega],
              hXb_ne p (by omega), hX1_ge_raw p (by omega), hXbase p (by omega) hp2]⟩
      obtain ⟨hbt_eq, hbt_x, hbt_c, hbt_i, hbt_rem, hbt_base⟩ := hbranch true
      obtain ⟨hbf_eq, hbf_x, hbf_c, hbf_i, hbf_rem, hbf_base⟩ := hbranch false
      simp only [↓reduceIte, Bool.false_eq_true] at hbt_eq hbf_eq
      set At := measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1)))
        (ket (classicalRun [(false, n + i, [isQWire i, rawAns i])]
          (Function.update X1 ⟨rawAns i, by omega⟩ true)))) (accepting N)
      set Af := measureProb (Circuit.eval (Circuit.ofCodes N (suffixCodes (i + 1)))
        (ket (classicalRun [(false, n + i, [isQWire i, rawAns i])] X1))) (accepting N)
      have hAt_le : |At - target| ≤ 1 := by
        have h0 : 0 ≤ At := measureProb_nonneg _ _
        have h1 : At ≤ 1 := (measureProb_le_measureProb_univ _ _).trans_eq (by
          rw [measureProb_univ, LinearIsometryEquiv.norm_map, norm_ket, one_pow])
        have ht0 : 0 ≤ target := by dsimp only [target]; split_ifs <;> norm_num
        have ht1 : target ≤ 1 := by dsimp only [target]; split_ifs <;> norm_num
        rw [abs_le]; constructor <;> linarith
      have hAf_le : |Af - target| ≤ 1 := by
        have h0 : 0 ≤ Af := measureProb_nonneg _ _
        have h1 : Af ≤ 1 := (measureProb_le_measureProb_univ _ _).trans_eq (by
          rw [measureProb_univ, LinearIsometryEquiv.norm_map, norm_ket, one_pow])
        have ht0 : 0 ≤ target := by dsimp only [target]; split_ifs <;> norm_num
        have ht1 : target ≤ 1 := by dsimp only [target]; split_ifs <;> norm_num
        rw [abs_le]; constructor <;> linarith
      have hcanon_i : canon.getD i false = if isQ then g req else false := by
        have := M.getD_oracleReplies g (T n) x i hin
        simpa only [canon, isQ, req, hcfg_eq] using this
      rw [hbt_eq, hbf_eq]
      change |pQ * At + (1 - pQ) * Af - target| ≤ ((m + 1 : ℕ) : ℝ) * ε
      have hsplit_abs : pQ * At + (1 - pQ) * Af - target =
          pQ * (At - target) + (1 - pQ) * (Af - target) := by ring
      rw [hsplit_abs]
      cases hisQ : isQ
      · -- Not a query step: both branches match `canon[i] = false`!
        have hc_i : canon.getD i false = false := by rw [hcanon_i, hisQ]; rfl
        have hAt_ih : |At - target| ≤ (m : ℝ) * ε := by
          have h := ih (by omega) _ hbt_x (fun j hj => by
            rw [hsucc_eq] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hbt_c j hlt
            · rw [hbt_i, hisQ, hc_i]; rfl)
            (by rw [hsucc_eq]; exact hbt_rem) (by rw [hsucc_eq]; exact hbt_base)
          rw [hsucc_eq] at h; exact h
        have hAf_ih : |Af - target| ≤ (m : ℝ) * ε := by
          have h := ih (by omega) _ hbf_x (fun j hj => by
            rw [hsucc_eq] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hbf_c j hlt
            · rw [hbf_i, hisQ, hc_i]; rfl)
            (by rw [hsucc_eq]; exact hbf_rem) (by rw [hsucc_eq]; exact hbf_base)
          rw [hsucc_eq] at h; exact h
        calc |pQ * (At - target) + (1 - pQ) * (Af - target)|
            ≤ |pQ * (At - target)| + |(1 - pQ) * (Af - target)| := abs_add_le _ _
          _ = pQ * |At - target| + (1 - pQ) * |Af - target| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hpQ0, abs_of_nonneg h1pQ0]
          _ ≤ pQ * ((m : ℝ) * ε) + (1 - pQ) * ((m : ℝ) * ε) :=
              add_le_add (mul_le_mul_of_nonneg_left hAt_ih hpQ0)
                (mul_le_mul_of_nonneg_left hAf_ih h1pQ0)
          _ = (m : ℝ) * ε := by ring
          _ ≤ ((m + 1 : ℕ) : ℝ) * ε := by push_cast; linarith
      · -- Query step: match the oracle answer `g req`!
        have hc_i : canon.getD i false = g req := by rw [hcanon_i, hisQ]; rfl
        have hdec := hgsq_dec (encodeQueryWord (T n + 1) req) (length_encodeQueryWord (T n + 1) req)
        have hreq_lt : req.length < T n + 1 := Nat.lt_succ_of_le hreq_len
        by_cases hreqA : req ∈ A
        · have hmem_pad : encodeQueryWord (T n + 1) req ∈ paddedLang A :=
            (encodeQueryWord_mem_paddedLang_iff hreq_lt).mpr hreqA
          have hp_ge : 1 - ε ≤ pQ := hdec.1 hmem_pad
          have hgt : g req = true := (hg_def req).trans (decide_eq_true hreqA)
          have hAt_ih : |At - target| ≤ (m : ℝ) * ε := by
            have h := ih (by omega) _ hbt_x (fun j hj => by
              rw [hsucc_eq] at hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact hbt_c j hlt
              · rw [hbt_i, hisQ, hc_i, hgt]; rfl)
              (by rw [hsucc_eq]; exact hbt_rem) (by rw [hsucc_eq]; exact hbt_base)
            rw [hsucc_eq] at h; exact h
          calc |pQ * (At - target) + (1 - pQ) * (Af - target)|
              ≤ |pQ * (At - target)| + |(1 - pQ) * (Af - target)| := abs_add_le _ _
            _ = pQ * |At - target| + (1 - pQ) * |Af - target| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hpQ0, abs_of_nonneg h1pQ0]
            _ ≤ 1 * ((m : ℝ) * ε) + ε * 1 := by
                have h1 : pQ * |At - target| ≤ 1 * ((m : ℝ) * ε) :=
                  mul_le_mul hpQ1 hAt_ih (abs_nonneg _) zero_le_one
                have h2 : (1 - pQ) * |Af - target| ≤ ε * 1 :=
                  mul_le_mul (by linarith) hAf_le (abs_nonneg _) hε_nn
                exact add_le_add h1 h2
            _ = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
        · have hnot_pad : encodeQueryWord (T n + 1) req ∉ paddedLang A :=
            mt (encodeQueryWord_mem_paddedLang_iff hreq_lt).mp hreqA
          have hp_le : pQ ≤ ε := hdec.2 hnot_pad
          have hgf : g req = false := (hg_def req).trans (decide_eq_false hreqA)
          have hAf_ih : |Af - target| ≤ (m : ℝ) * ε := by
            have h := ih (by omega) _ hbf_x (fun j hj => by
              rw [hsucc_eq] at hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact hbf_c j hlt
              · rw [hbf_i, hisQ, hc_i, hgf]; rfl)
              (by rw [hsucc_eq]; exact hbf_rem) (by rw [hsucc_eq]; exact hbf_base)
            rw [hsucc_eq] at h; exact h
          calc |pQ * (At - target) + (1 - pQ) * (Af - target)|
              ≤ |pQ * (At - target)| + |(1 - pQ) * (Af - target)| := abs_add_le _ _
            _ = pQ * |At - target| + (1 - pQ) * |Af - target| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hpQ0, abs_of_nonneg h1pQ0]
            _ ≤ ε * 1 + 1 * ((m : ℝ) * ε) := by
                have h1 : pQ * |At - target| ≤ ε * 1 :=
                  mul_le_mul hp_le hAt_le (abs_nonneg _) hε_nn
                have h2 : (1 - pQ) * |Af - target| ≤ 1 * ((m : ℝ) * ε) :=
                  mul_le_mul (by linarith) hAf_ih (abs_nonneg _) zero_le_one
                exact add_le_add h1 h2
            _ = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
  have h0 := hind (T n) le_rfl (inputState N x)
    (fun j hj => by rw [readBit_inputState (by omega)])
    (fun j hj => by omega)
    (fun j _ hj => by
      rw [readBit_inputState (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]; rfl)
    (fun p hp1 _ => by
      have hge0 := hbase_ge (T n - T n)
      rw [readBit_inputState (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]; rfl)
  have hfull : suffixCodes (T n - T n) = allCodes := by simp [suffixCodes, allCodes]
  rw [hfull] at h0
  have herr_le : (T n : ℝ) * ε ≤ 1 / 3 := by
    have hpow : 3 * T n ≤ 2 ^ (T n + 3) := by
      have hlt : T n < 2 ^ T n := Nat.lt_two_pow_self
      rw [pow_add]; norm_num; omega
    have hpos : (0 : ℝ) < 2 ^ (T n + 3) := by positivity
    dsimp only [ε]
    rw [mul_inv_le_iff₀ hpos]
    have hcast : (3 : ℝ) * (T n : ℝ) ≤ (2 : ℝ) ^ (T n + 3) := by exact_mod_cast hpow
    linarith
  have habs := h0.trans herr_le
  rw [abs_le] at habs
  constructor
  · intro hxL
    have ht : target = 1 := ite_eq_left hxL
    rw [ht] at habs
    change 2 / 3 ≤ measureProb (Circuit.eval (Circuit.ofCodes N allCodes)
      (ket (inputState N x))) (accepting N)
    linarith
  · intro hxL
    have ht : target = 0 := ite_eq_right hxL
    rw [ht] at habs
    change measureProb (Circuit.eval (Circuit.ofCodes N allCodes)
      (ket (inputState N x))) (accepting N) ≤ 1 / 3
    linarith

/-- Polynomial-time uniform Boolean circuit families `(prepC, finC)` and uniform size upper bound
`Gp` for replaying an oracle machine `M` for `T n` steps, shared between `BQP/poly` and
`BQP/qpoly` Turing closures. -/
theorem exists_oracleReplay_circuits {k : ℕ} {Control : Type} [Finite Control]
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
    open ComputableInPolyTime in
    have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1)
        (encProd (encProd encUnary encUnary) encBits) encUnary := (fst _ _).fst'
    have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2)
        (encProd (encProd encUnary encUnary) encBits) encUnary := (fst _ _).snd'
    have hTn := hT_pt.comp hn
    have hx := bitsTakeWithInput (snd _ _) hn
    have hans := bitsTakeWithInput (bitsDropWithInput (snd _ _) hn) hTn
    have hansi := bitsTakeWithInput hans hi
    have hargs : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List Bool =>
          ((p.2.take p.1.1, ((p.2.drop p.1.1).take (T p.1.1)).take p.1.2), p.1.2))
        (encProd (encProd encUnary encUnary) encBits) Turing.MultiTapePTM.encReplayArgs :=
      (hx.prod hansi).prod hi
    have hreq := M.replayPrefix_pendingRequest_pt.comp hargs
    have hisQ := M.replayPrefix_isQuery_pt.comp hargs
    have hpad := computableInPolyTime_encodeQueryWord (unary_add' hTn (const 1)) hreq
    exact bitsAppend hpad (bitsCons hisQ (const []))
  obtain ⟨prepC, hprepC_pt, hprepC_sem⟩ := CircuitValue.exists_uniformCircuitFamily
    (enc := encProd encUnary encUnary)
    (n := fun p : ℕ × ℕ => p.1 + T p.1)
    (m := fun p : ℕ × ℕ => T p.1 + 2)
    (by fun_prop) (by fun_prop) hprep_F
  have hfin_F : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let x := p.2.take p.1
        let ans := (p.2.drop p.1).take (T p.1)
        [decide (M.replayOutput x ans = [true])])
      (encProd encUnary encBits) encBits := by
    open ComputableInPolyTime in
    have hn := fst encUnary encBits
    have hx := bitsTakeWithInput (snd _ _) hn
    have hans := bitsTakeWithInput (bitsDropWithInput (snd _ _) hn) (hT_pt.comp hn)
    have hout := M.computableInPolyTime_replayOutput.comp (hx.prod hans)
    exact bitsCons (decide_eq' hout (const [true])) (const [])
  obtain ⟨finC, hfinC_pt, hfinC_sem⟩ := CircuitValue.exists_uniformCircuitFamily
    (enc := encUnary)
    (n := fun n => n + T n) (m := fun _ => 1)
    (by fun_prop) (by fun_prop) hfin_F
  have hprep_len_pt : ComputableInPolyTime (fun p : ℕ × ℕ => (prepC p).code.1.length)
      (encProd encUnary encUnary) encUnary := by fun_prop
  obtain ⟨cp, dp, hprep_bd⟩ := hprep_len_pt.polyBounded_length.exists_le
  have hfin_len_pt : ComputableInPolyTime (fun n => (finC n).code.1.length) encUnary encUnary := by
    fun_prop
  obtain ⟨cf, df, hfin_bd⟩ := hfin_len_pt.polyBounded_length.exists_le
  let Gp : ℕ → ℕ := fun n => cp * (2 * n + T n + 2) ^ dp + cf * (n + 1) ^ df
  refine ⟨prepC, finC, Gp, hprepC_pt, hprepC_sem, hfinC_pt, hfinC_sem, by dsimp only [Gp]; fun_prop,
    fun n i hi => ?_, fun n => ?_⟩
  · have h1 := hprep_bd (n, i)
    simp only [length_encProd, encUnary_apply, List.length_replicate] at h1
    have h2 : 2 * n + 1 + i + 1 ≤ 2 * n + T n + 2 := by omega
    calc (prepC (n, i)).code.1.length
        ≤ cp * (2 * n + 1 + i + 1) ^ dp := h1
      _ ≤ cp * (2 * n + T n + 2) ^ dp := Nat.mul_le_mul_left cp (Nat.pow_le_pow_left h2 dp)
      _ ≤ Gp n := Nat.le_add_right _ _
  · have h1 : (finC n).code.1.length ≤ cf * (n + 1) ^ df := by
      simpa [encUnary_apply] using hfin_bd n
    exact h1.trans (Nat.le_add_left _ _)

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
  rw [hBf a, ← hgf a]; rfl

end Cslib.Complexity
