/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Counter
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.Universal
public import CslibFrontier.Computability.Circuit.Quantum.Verifier
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time uniform universal quantum simulation

This module consumes `Cslib.Quantum.Universal` to construct polynomial-time uniform universal
quantum simulators over the native finite gate set `{H, NOT, CNOT, Toffoli}` (`GateCode`):

1. **Exact single-copy and `Q`-copy threshold / majority-amplified universal circuits**
   (`Cslib.Quantum.UniversalSim.singleCodes`, `thresholdCodes`, `amplifyCodes`), proving exact
   equivalence with `Quantum.acceptProb W (Universal.decodeCircuit W S bits) x` and `(8 / 9) ^ r`
   majority error reduction via `Universal.measureProb_parallel_codes_post`.
2. **Exact quantum-input universal simulation** (`measureProb_codes_embedState_swap`) via
   `Universal.eval_codes_ket_apply`, simulating any `W`-qubit circuit on an arbitrary quantum state
   `ψ : Qubits W`.
3. **Uniform verifier and `BQP` / `PromiseBQP` simulators**:
   * `Cslib.Quantum.UniformVerifierFamily.universalSim` and `.universalSimAmplify`;
   * `Cslib.Complexity.validCircuitSet_mem_P` / `_mem_BQP` via
     `Universal.computableInPolyTime_validCircuit`;
   * `Cslib.Complexity.boundedUniversalPromise_mem_PromiseBQP` for monotone polynomial circuit
     size and width bounds `(W, S)`.

## Main definitions

* `Cslib.Quantum.UniversalSim.singleCodes`, `Cslib.Quantum.UniversalSim.thresholdCodes`,
  `Cslib.Quantum.UniversalSim.amplifyCodes`: universal simulator circuits with `Q`-copy support.
* `Cslib.Quantum.UniformVerifierFamily.universalSim`, `.universalSimAmplify`: uniform quantum
  verifiers simulating circuit encodings from their witness register.
* `Cslib.Complexity.PromiseBQP`, `Cslib.Complexity.BoundedUniversalInput`,
  `Cslib.Complexity.boundedUniversalPromise`: promise problems for `BQP` and bounded-size
  universal quantum circuit evaluation.
-/

public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM

namespace UniversalSim

/-! ### 1. Wire layout and classical input preparation -/

/-- Start of the first simulation block after the `n`-bit input, `S * slotWidth W` witness bits,
and a 1-qubit buffer ensuring every block offset is strictly positive. -/
@[expose] def copyBase (n W S : ℕ) : ℕ :=
  n + S * Universal.slotWidth W + 1

/-- Start of the `W`-qubit data register of simulation copy `q`. -/
@[expose] def regOff (n W S q : ℕ) : ℕ :=
  copyBase n W S + q * (W + S + 5)

/-- Start of the `S`-qubit Hadamard ancilla register of simulation copy `q`. -/
@[expose] def hAncOff (n W S q : ℕ) : ℕ :=
  regOff n W S q + W

/-- Start of the `5`-qubit scratch block of simulation copy `q`. -/
@[expose] def sc0 (n W S q : ℕ) : ℕ :=
  hAncOff n W S q + S

/-- Total wires strictly preceding the threshold counter after `Q` parallel simulation blocks. -/
@[expose] def ctrBase (n W S Q : ℕ) : ℕ :=
  copyBase n W S + Q * (W + S + 5)

/-- Register width of the single-copy universal simulator. -/
@[expose] def singleWidth (n W S : ℕ) : ℕ :=
  ctrBase n W S 1

/-- Register width of the `Q`-copy threshold universal simulator with threshold `t`. -/
@[expose] def thresholdWidth (n W S Q t : ℕ) : ℕ :=
  ctrBase n W S Q + 1 + (Q + 1) * (t + 1)

/-- Register width of the `2 * r`-copy majority-amplified universal simulator. -/
@[expose] def amplifyWidth (n W S r : ℕ) : ℕ :=
  thresholdWidth n W S (2 * r) r

/-- Answer qubit carrying the strict-majority outcome of `thresholdCodes`. -/
@[expose] def thresholdAnswer (n W S Q t : ℕ) : ℕ :=
  Counter.level (ctrBase n W S Q) (t + 1) Q t

/-- CNOT layer copying the `n` input bits `0 .. n - 1` into each simulation block `0 .. Q - 1`. -/
@[expose] def copyInCodes (n W S Q : ℕ) : List GateCode :=
  (List.range Q).flatMap fun q =>
    (List.range n).map fun i => ⟨false, regOff n W S q + i, [i]⟩

/-- Copy the input into `Q` disjoint blocks and run `Q` parallel universal circuit evaluators. -/
@[expose] def parallelSimCodes (n W S Q : ℕ) : List GateCode :=
  copyInCodes n W S Q ++
    (List.range Q).flatMap fun q =>
      Universal.codes n (regOff n W S q) (hAncOff n W S q) (sc0 n W S q) W S

/-- Single-copy universal simulator circuit. -/
@[expose] def singleCodes (n W S : ℕ) : List GateCode :=
  parallelSimCodes n W S 1 ++ swapCodes (regOff n W S 0)

/-- `Q`-copy threshold universal simulator circuit accepting iff strictly more than `t` copies
accept. -/
@[expose] def thresholdCodes (n W S Q t : ℕ) : List GateCode :=
  parallelSimCodes n W S Q ++
    Counter.codes (ctrBase n W S Q) (t + 1) (fun q => regOff n W S q) Q ++
    swapCodes (thresholdAnswer n W S Q t)

/-- `2 * r`-copy majority-amplified universal simulator circuit. -/
@[expose] def amplifyCodes (n W S r : ℕ) : List GateCode :=
  thresholdCodes n W S (2 * r) r

theorem ctrBase_lt_thresholdWidth {n W S Q t : ℕ} :
    ctrBase n W S Q < thresholdWidth n W S Q t := by
  simp only [thresholdWidth]
  omega

theorem thresholdAnswer_lt_width {n W S Q t : ℕ} :
    thresholdAnswer n W S Q t < thresholdWidth n W S Q t := by
  simp only [thresholdAnswer, Counter.level, thresholdWidth]
  have hmul : Q * (t + 1) + t + 1 ≤ (Q + 1) * (t + 1) := by
    rw [Nat.add_mul, one_mul]
    omega
  omega

theorem ctrBase_lt_thresholdAnswer {n W S Q t : ℕ} :
    ctrBase n W S Q < thresholdAnswer n W S Q t := by
  simp only [thresholdAnswer, Counter.level]
  omega

theorem range_flatMap_codes_eq_finRange {witOff : ℕ} {regOff hAncOff sc0 : ℕ → ℕ} (W S Q : ℕ) :
    ((List.range Q).flatMap fun q =>
        Universal.codes witOff (regOff q) (hAncOff q) (sc0 q) W S) =
      (List.finRange Q).flatMap fun q : Fin Q =>
        Universal.codes witOff (regOff q.val) (hAncOff q.val) (sc0 q.val) W S := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

private theorem block_disj {n W S q₁ q₂ a₁ a₂ : ℕ} (hne : q₁ ≠ q₂)
    (h : copyBase n W S + (q₁ * (W + S + 5) + a₁) =
      copyBase n W S + (q₂ * (W + S + 5) + a₂))
    (ha₁ : a₁ < W + S + 5) (ha₂ : a₂ < W + S + 5) : False := by
  have h' := Nat.add_left_cancel h
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith

/-- Valid `Universal.ParallelLayout` for `Q` simulation blocks on any register of width
`N ≥ ctrBase n W S Q`. -/
theorem parallelLayout {N n W S Q : ℕ} (hN : ctrBase n W S Q ≤ N) :
    Universal.ParallelLayout N n W S Q
      (fun q : Fin Q => regOff n W S q.val)
      (fun q : Fin Q => hAncOff n W S q.val)
      (fun q : Fin Q => sc0 n W S q.val) := by
  refine ⟨fun q => ?_,
    fun q₁ q₂ hne i₁ hi₁ i₂ hi₂ h => block_disj (Fin.val_ne_of_ne hne)
      (by simp only [regOff] at h; simpa only [Nat.add_assoc] using h) (by omega) (by omega),
    fun q₁ q₂ hne i hi j hj h => block_disj (Fin.val_ne_of_ne hne)
      (by simp only [regOff, hAncOff] at h; simpa only [Nat.add_assoc] using h) (by omega)
      (by omega),
    fun q₁ q₂ hne i hi k hk h => block_disj (Fin.val_ne_of_ne hne)
      (by simp only [regOff, sc0, hAncOff] at h; simpa only [Nat.add_assoc] using h) (by omega)
      (by omega),
    fun q₁ q₂ hne j₁ hj₁ j₂ hj₂ h => block_disj (Fin.val_ne_of_ne hne)
      (by simp only [hAncOff, regOff] at h; simpa only [Nat.add_assoc] using h) (by omega)
      (by omega),
    fun q₁ q₂ hne j hj k hk h => block_disj (Fin.val_ne_of_ne hne)
      (by simp only [hAncOff, sc0, regOff] at h; simpa only [Nat.add_assoc] using h) (by omega)
      (by omega)⟩
  have hq : (q.val + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ q.isLt
  rw [Nat.add_mul, one_mul] at hq
  dsimp only [ctrBase, regOff, hAncOff, sc0, copyBase] at hN ⊢
  exact
    { wit_end := by omega
      reg_end := by omega
      hAnc_end := by omega
      sc_end := by omega
      wit_disj_reg := fun _ _ _ _ => by omega
      wit_disj_hAnc := fun _ _ _ _ => by omega
      wit_disj_sc := fun _ _ _ _ => by omega
      reg_disj_hAnc := fun _ _ _ _ => by omega
      reg_disj_sc := fun _ _ _ _ => by omega
      hAnc_disj_sc := fun _ _ _ _ => by omega }

/-- The CNOT input-copy array is a well-formed classical circuit whenever `n ≤ W` and
`ctrBase n W S Q ≤ N`. -/
theorem isClassical_copyInCodes {N n W S Q : ℕ} (hnW : n ≤ W) (hN : ctrBase n W S Q ≤ N) :
    IsClassical N (copyInCodes n W S Q) := by
  refine IsClassical.flatMap fun q hq => fun g hg => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hqQ : q < Q := List.mem_range.mp hq
  have hin : i < n := List.mem_range.mp hi
  have hmul : (q + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ hqQ
  rw [Nat.add_mul, one_mul] at hmul
  dsimp only [ctrBase, regOff, copyBase] at hN ⊢
  exact ⟨rfl, wellFormed_cnot (by omega) (by omega) (by omega)⟩

private theorem regOff_add_eq_inj {n W S Q q₁ q₂ i₁ i₂ : ℕ} (_hq₁ : q₁ < Q) (_hq₂ : q₂ < Q)
    (hi₁ : i₁ < W) (hi₂ : i₂ < W) (h : regOff n W S q₁ + i₁ = regOff n W S q₂ + i₂) :
    q₁ = q₂ ∧ i₁ = i₂ := by
  have h' : q₁ * (W + S + 5) + i₁ = q₂ * (W + S + 5) + i₂ :=
    Nat.add_left_cancel (by simpa only [regOff, Nat.add_assoc] using h)
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
  subst hq
  exact ⟨rfl, Nat.add_left_cancel h'⟩

/-- Exact bit-by-bit semantics of `copyInCodes n W S Q` on any basis state `X`. -/
theorem readBit_classicalRun_copyInCodes {N n W S Q : ℕ} (hnW : n ≤ W)
    (hN : ctrBase n W S Q ≤ N) (X : Fin N → Bool) (p : ℕ) :
    readBit (classicalRun (copyInCodes n W S Q) X) p =
      if ∃ q < Q, ∃ i < n, p = regOff n W S q + i then
        readBit X p ^^ readBit X ((p - copyBase n W S) % (W + S + 5))
      else readBit X p := by
  have hread : ∀ g ∈ copyInCodes n W S Q, ∀ g' ∈ copyInCodes n W S Q, g.target ∉ g'.controls := by
    intro g hg g' hg' hmem
    simp only [copyInCodes, List.mem_flatMap, List.mem_map, List.mem_range] at hg hg'
    obtain ⟨q, hq, i, hi, rfl⟩ := hg
    obtain ⟨q', hq', i', hi', rfl⟩ := hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false, regOff, copyBase] at hmem ⊢
    omega
  rw [readBit_classicalRun_of_forall_notMem (isClassical_copyInCodes hnW hN) hread, copyInCodes,
    List.foldl_flatMap]
  have hinner (b : Bool) (q : ℕ) :
      ((List.range n).map fun i => (⟨false, regOff n W S q + i, [i]⟩ : GateCode)).foldl
        (fun b g => b ^^ (decide (p = g.target) && g.controls.all (readBit X))) b =
      (b ^^ (decide (∃ i < n, p = regOff n W S q + i) &&
        readBit X ((p - copyBase n W S) % (W + S + 5)))) := by
    rw [List.foldl_map]
    by_cases hp : ∃ i < n, p = regOff n W S q + i
    · obtain ⟨i₀, hi₀, rfl⟩ := hp
      rw [foldl_xor_range n i₀ _ _ fun i _ hne => by simp [Ne.symm hne]]
      have hsub : regOff n W S q + i₀ - copyBase n W S = q * (W + S + 5) + i₀ := by
        simp only [regOff]; omega
      simp [hi₀, hsub, Nat.mod_eq_of_lt (show i₀ < W + S + 5 by omega)]
    · have hp' : ∀ i < n, p ≠ regOff n W S q + i := fun i hi h => hp ⟨i, hi, h⟩
      rw [foldl_xor_range n n _ _ fun i hi _ => by simp [hp' i hi]]
      simp [hp]
  simp only [hinner]
  by_cases hp : ∃ q < Q, ∃ i < n, p = regOff n W S q + i
  · obtain ⟨q₀, hq₀, i₀, hi₀, rfl⟩ := hp
    rw [ite_eq_left ⟨q₀, hq₀, i₀, hi₀, rfl⟩, foldl_xor_range Q q₀ _ _ fun q hq hne => ?_]
    · simp [hq₀, hi₀]
    · refine Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false fun ⟨i, hi, h⟩ => ?_))
      exact hne (regOff_add_eq_inj hq₀ hq (hi₀.trans_le hnW) (hi.trans_le hnW) h).1.symm
  · rw [ite_eq_right hp, foldl_xor_range Q Q _ _ fun q hq _ => ?_]
    · simp
    · exact Bool.and_eq_false_iff.mpr
        (Or.inl (decide_eq_false fun ⟨i, hi, h⟩ => hp ⟨q, hq, i, hi, h⟩))

private theorem classicalRun_copyInCodes_anc_props {N n W S Q : ℕ} (hnW : n ≤ W)
    (hN : ctrBase n W S Q ≤ N) {x bits : List Bool} (hx : x.length = n)
    (hbits : bits.length ≤ S * Universal.slotWidth W) :
    let X := classicalRun (copyInCodes n W S Q) (inputState N (x ++ bits))
    (∀ i < S * Universal.slotWidth W, readBit X (n + i) = bits.getD i false) ∧
      (∀ q : Fin Q, ∀ j < S, readBit X (hAncOff n W S q.val + j) = false) ∧
      (∀ q : Fin Q, ∀ k < 5, readBit X (sc0 n W S q.val + k) = false) ∧
      (∀ p, ctrBase n W S Q ≤ p → readBit X p = false) := by
  intro X
  have hlen_xb : (x ++ bits).length ≤ N := by
    simp only [List.length_append, hx]
    have : copyBase n W S ≤ N := hN.trans' (Nat.le_add_right _ _)
    dsimp only [copyBase] at this
    omega
  have hnotin (p : ℕ) (hp : ∀ q < Q, ∀ i < n, p ≠ regOff n W S q + i) :
      readBit X p = readBit (inputState N (x ++ bits)) p := by
    dsimp only [X]
    rw [readBit_classicalRun_copyInCodes hnW hN, ite_eq_right]
    rintro ⟨q, hq, i, hi, hpe⟩
    exact hp q hq i hi hpe
  have hsep : ∀ ⦃q₁ q₂ : ℕ⦄, q₁ ≠ q₂ → ∀ a₁ < W + S + 5, ∀ a₂ < W + S + 5,
      regOff n W S q₁ + a₁ ≠ regOff n W S q₂ + a₂ := fun q₁ q₂ hne a₁ ha₁ a₂ ha₂ h =>
    block_disj hne (by simp only [regOff] at h; simpa only [Nat.add_assoc] using h) ha₁ ha₂
  refine ⟨fun i hi => ?_, fun q j hj => ?_, fun q k hk => ?_, fun p hp => ?_⟩
  · rw [hnotin _ fun q _ j _ h => by simp only [regOff, copyBase] at h; omega,
      readBit_inputState hlen_xb, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    simp [hx]
  · rw [hnotin _ fun q' _ i hi h => ?_, readBit_inputState_of_le]
    · simp only [List.length_append, hx, hAncOff, regOff, copyBase]; omega
    · by_cases hqq : q.val = q'
      · subst hqq; simp only [hAncOff] at h; omega
      · exact hsep hqq (W + j) (by omega) i (by omega)
          (by simp only [hAncOff] at h; simpa only [Nat.add_assoc] using h)
  · rw [hnotin _ fun q' _ i hi h => ?_, readBit_inputState_of_le]
    · simp only [List.length_append, hx, sc0, hAncOff, regOff, copyBase]; omega
    · by_cases hqq : q.val = q'
      · subst hqq; simp only [sc0, hAncOff] at h; omega
      · exact hsep hqq (W + S + k) (by omega) i (by omega)
          (by simp only [sc0, hAncOff] at h; simpa only [Nat.add_assoc] using h)
  · rw [hnotin _ fun q hq i hi h => ?_, readBit_inputState_of_le]
    · simp only [List.length_append, hx]
      have : copyBase n W S ≤ p := hp.trans' (by simp [ctrBase])
      simp only [copyBase] at this; omega
    · have : (q + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, one_mul] at this
      simp only [ctrBase, regOff] at hp h; omega

private theorem classicalRun_copyInCodes_inputState_props {N n W S Q : ℕ} (hnW : n ≤ W)
    (hN : ctrBase n W S Q ≤ N) {x bits : List Bool} (hx : x.length = n)
    (hbits : bits.length ≤ S * Universal.slotWidth W) :
    let X := classicalRun (copyInCodes n W S Q) (inputState N (x ++ bits))
    (∀ q : Fin Q, X ∘ blockEmb (regOff n W S q.val)
        ((parallelLayout hN).layout q).reg_end = inputState W x) ∧
      (∀ i < S * Universal.slotWidth W, readBit X (n + i) = bits.getD i false) ∧
      (∀ q : Fin Q, ∀ j < S, readBit X (hAncOff n W S q.val + j) = false) ∧
      (∀ q : Fin Q, ∀ k < 5, readBit X (sc0 n W S q.val + k) = false) ∧
      (∀ p, ctrBase n W S Q ≤ p → readBit X p = false) := by
  intro X
  have hlen_xb : (x ++ bits).length ≤ N := by
    simp only [List.length_append, hx]
    have : copyBase n W S ≤ N := hN.trans' (Nat.le_add_right _ _)
    dsimp only [copyBase] at this; omega
  have hreg : ∀ q : Fin Q, X ∘ blockEmb (regOff n W S q.val)
      ((parallelLayout hN).layout q).reg_end = inputState W x := fun q => funext fun i => by
    rw [Function.comp_apply, ← readBit_fin X, blockEmb_apply_val, Nat.add_comm]
    by_cases hi_n : i.val < n
    · dsimp only [X]
      rw [readBit_classicalRun_copyInCodes hnW hN, ite_eq_left ⟨q.val, q.isLt, i.val, hi_n, rfl⟩]
      have hsub : regOff n W S q.val + i.val - copyBase n W S = q.val * (W + S + 5) + i.val := by
        simp only [regOff]; omega
      rw [hsub, Nat.add_comm (q.val * (W + S + 5)) i.val, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : i.val < W + S + 5),
        readBit_inputState_of_le (by simp only [List.length_append, hx, regOff, copyBase]; omega),
        readBit_inputState hlen_xb, Bool.false_xor,
        ← readBit_fin (inputState W x), readBit_inputState (by omega),
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    · dsimp only [X]
      rw [readBit_classicalRun_copyInCodes hnW hN, ite_eq_right fun ⟨q', hq', j, hj, h⟩ =>
          by have := (regOff_add_eq_inj q.isLt hq' i.isLt (hj.trans_le hnW) h).2; omega,
        readBit_inputState_of_le (by
          simp only [List.length_append, hx, regOff, copyBase]; omega),
        ← readBit_fin (inputState W x), readBit_inputState_of_le (by omega)]
  exact ⟨hreg, classicalRun_copyInCodes_anc_props hnW hN hx hbits⟩

theorem wellFormed_parallelSimCodes {N n W S Q : ℕ} (hnW : n ≤ W) (hN : ctrBase n W S Q ≤ N) :
    ∀ g ∈ parallelSimCodes n W S Q, g.WellFormed N := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact (isClassical_copyInCodes hnW hN g hg).2
  · rw [range_flatMap_codes_eq_finRange] at hg
    obtain ⟨q, -, hgq⟩ := List.mem_flatMap.mp hg
    exact Universal.wellFormed_codes ((parallelLayout hN).layout q) g hgq

theorem wellFormed_singleCodes {n W S : ℕ} (hnW : n ≤ W) :
    ∀ g ∈ singleCodes n W S, g.WellFormed (singleWidth n W S) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact wellFormed_parallelSimCodes hnW le_rfl g hg
  · refine (isClassical_swapCodes ?_ ?_ g hg).2
    · simp only [regOff, copyBase]; omega
    · simp only [regOff, singleWidth, ctrBase]; omega

theorem wellFormed_thresholdCodes {n W S Q t : ℕ} (hnW : n ≤ W) (hW : 0 < W) :
    ∀ g ∈ thresholdCodes n W S Q t, g.WellFormed (thresholdWidth n W S Q t) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · exact wellFormed_parallelSimCodes hnW ctrBase_lt_thresholdWidth.le g hg
    · refine (Counter.isClassical_codes (fun q hq => ?_) le_rfl g hg).2
      have hmul : (q + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, one_mul] at hmul
      dsimp only [ctrBase, regOff]
      omega
  · exact (isClassical_swapCodes
      (lt_of_le_of_lt (Nat.zero_le _) ctrBase_lt_thresholdAnswer) thresholdAnswer_lt_width g hg).2

theorem wellFormed_amplifyCodes {n W S r : ℕ} (hnW : n ≤ W) (hW : 0 < W) :
    ∀ g ∈ amplifyCodes n W S r, g.WellFormed (amplifyWidth n W S r) :=
  wellFormed_thresholdCodes hnW hW

/-! ### 2. Polynomial-time constructibility -/

theorem computableInPolyTime_copyInCodes {γ : Type} {enc : γ ↪ List Bool}
    {n W S Q : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) :
    ComputableInPolyTime (fun c => copyInCodes (n c) (W c) (S c) (Q c)) enc
      (encList encGateCode) := by
  unfold copyInCodes regOff copyBase Universal.slotWidth
  fun_prop

theorem computableInPolyTime_parallelSimCodes {γ : Type} {enc : γ ↪ List Bool}
    {n W S Q : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) :
    ComputableInPolyTime (fun c => parallelSimCodes (n c) (W c) (S c) (Q c)) enc
      (encList encGateCode) := by
  have hcopy := computableInPolyTime_copyInCodes hn hW hS hQ
  have huniv : ComputableInPolyTime
      (fun p : γ × ℕ => Universal.codes (n p.1) (regOff (n p.1) (W p.1) (S p.1) p.2)
        (hAncOff (n p.1) (W p.1) (S p.1) p.2) (sc0 (n p.1) (W p.1) (S p.1) p.2) (W p.1) (S p.1))
      (encProd enc encUnary) (encList encGateCode) := by
    have hfst := ComputableInPolyTime.fst enc encUnary
    have hn' := hn.comp hfst
    have hW' := hW.comp hfst
    have hS' := hS.comp hfst
    refine Universal.computableInPolyTime_codes hn' ?_ ?_ ?_ hW' hS'
    all_goals simp only [sc0, hAncOff, regOff, copyBase, Universal.slotWidth]; fun_prop
  have hflat : ComputableInPolyTime
      (fun c => (List.range (Q c)).flatMap fun q =>
        Universal.codes (n c) (regOff (n c) (W c) (S c) q) (hAncOff (n c) (W c) (S c) q)
          (sc0 (n c) (W c) (S c) q) (W c) (S c))
      enc (encList encGateCode) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hQ) huniv
  exact (ComputableInPolyTime.listAppend encGateCode).comp (hcopy.prod hflat)

theorem computableInPolyTime_singleCodes {γ : Type} {enc : γ ↪ List Bool}
    {n W S : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary) :
    ComputableInPolyTime (fun c => singleCodes (n c) (W c) (S c)) enc
      (encList encGateCode) := by
  have hpar := computableInPolyTime_parallelSimCodes hn hW hS (ComputableInPolyTime.const 1)
  have hsw : ComputableInPolyTime (fun c => swapCodes (regOff (n c) (W c) (S c) 0))
      enc (encList encGateCode) := by
    simp only [swapCodes, swapWireCodes, regOff, copyBase, Universal.slotWidth]
    fun_prop
  exact (ComputableInPolyTime.listAppend encGateCode).comp (hpar.prod hsw)

theorem computableInPolyTime_thresholdCodes {γ : Type} {enc : γ ↪ List Bool}
    {n W S Q t : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun c => thresholdCodes (n c) (W c) (S c) (Q c) (t c)) enc
      (encList encGateCode) := by
  have hpar := computableInPolyTime_parallelSimCodes hn hW hS hQ
  have hctr : ComputableInPolyTime
      (fun c => Counter.codes (ctrBase (n c) (W c) (S c) (Q c)) (t c + 1)
        (fun q => regOff (n c) (W c) (S c) q) (Q c))
      enc (encList encGateCode) := by
    simp only [Counter.codes, Counter.stage, Counter.level, Counter.below, ctrBase, regOff,
      copyBase, Universal.slotWidth]
    fun_prop
  have hsw : ComputableInPolyTime
      (fun c => swapCodes (thresholdAnswer (n c) (W c) (S c) (Q c) (t c)))
      enc (encList encGateCode) := by
    simp only [swapCodes, swapWireCodes, thresholdAnswer, Counter.level, ctrBase, copyBase,
      Universal.slotWidth]
    fun_prop
  exact (ComputableInPolyTime.listAppend encGateCode).comp
    (((ComputableInPolyTime.listAppend encGateCode).comp (hpar.prod hctr)).prod hsw)

theorem computableInPolyTime_amplifyCodes {γ : Type} {enc : γ ↪ List Bool}
    {n W S r : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun c => amplifyCodes (n c) (W c) (S c) (r c)) enc
      (encList encGateCode) :=
  computableInPolyTime_thresholdCodes hn hW hS (by fun_prop) hr

/-! ### 3. Exact classical-input universal simulation and amplification -/

/-- **Exact single-copy universal simulation**: for any valid circuit encoding `bits` of width
`W ≥ max n 1` and gate-slot budget `S`, running `singleCodes n W S` on `x ++ bits` (`|x| = n`,
`bits.length ≤ S * slotWidth W`) yields the exact acceptance probability of `decodeCircuit W S bits`
on `x`. -/
theorem acceptProb_singleCodes {n W S : ℕ} (hW : 0 < W) (hnW : n ≤ W) {bits : List Bool}
    (hv : Universal.validCircuit W S bits = true) (hbits : bits.length ≤ S * Universal.slotWidth W)
    {x : List Bool} (hx : x.length = n) :
    Quantum.acceptProb (singleWidth n W S) (singleCodes n W S) (x ++ bits) =
      Quantum.acceptProb W (Universal.decodeCircuit W S bits) x := by
  set N := singleWidth n W S
  set X := classicalRun (copyInCodes n W S 1) (inputState N (x ++ bits))
  have hN_le : ctrBase n W S 1 ≤ N := le_rfl
  have hXprops := classicalRun_copyInCodes_inputState_props hnW hN_le hx hbits
  have hL := parallelLayout hN_le
  have hsw_cl : IsClassical N (swapCodes (regOff n W S 0)) :=
    isClassical_swapCodes (by simp [regOff, copyBase]) (by simp [N, singleWidth, ctrBase, regOff])
  unfold Quantum.acceptProb
  rw [singleCodes, parallelSimCodes, List.append_assoc, Circuit.ofCodes_append,
    Circuit.run, Circuit.eval_append,
    Circuit.eval_ofCodes_ket (isClassical_copyInCodes (N := N) hnW hN_le),
    range_flatMap_codes_eq_finRange]
  have hP : ∀ Y : Fin N → Bool,
      (∀ p : Fin N, (∀ q : Fin 1, ∀ i < W, p.val ≠ regOff n W S q.val + i) →
        (∀ q : Fin 1, ∀ j < S, p.val ≠ hAncOff n W S q.val + j) → Y p = X p) →
      (classicalRun (swapCodes (regOff n W S 0)) Y ∈ accepting N ↔
        (fun q : Fin 1 => readBit Y (regOff n W S q.val)) ⟨0, by decide⟩ = true) := by
    intro Y _
    have h0 : 0 < N := by simp [N, singleWidth, ctrBase, copyBase]
    rw [mem_accepting h0, ← readBit_fin (classicalRun _ Y) ⟨0, h0⟩,
      readBit_classicalRun_swapCodes (by simp [regOff, copyBase])
        (by simp [N, singleWidth, ctrBase, regOff])]
  rw [Universal.measureProb_parallel_codes_post hW hL hv X hXprops.2.1 hXprops.2.2.1 hXprops.2.2.2.1
      hsw_cl (fun b => b ⟨0, by decide⟩) hP]
  rw [Finset.sum_eq_single (fun _ => true)]
  · rw [Fin.prod_univ_one, hXprops.1 0]
    simp only [↓reduceIte, one_mul]
  · intro b _ hb
    have hb0 : b 0 = false := by
      by_contra h
      exact hb (funext fun q => by fin_cases q; simpa using h)
    simp [hb0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact single-copy universal simulation of `encodeCircuit`**: running `singleCodes n W S` on
`x ++ encodeCircuit W S gs` gives the exact acceptance probability `Quantum.acceptProb W gs x`. -/
theorem acceptProb_singleCodes_encodeCircuit {n W S : ℕ} (hW : 0 < W) (hnW : n ≤ W)
    {gs : List GateCode} (hlen : gs.length ≤ S) (hgs : ∀ g ∈ gs, g.WellFormed W)
    {x : List Bool} (hx : x.length = n) :
    Quantum.acceptProb (singleWidth n W S) (singleCodes n W S)
        (x ++ Universal.encodeCircuit W S gs) =
      Quantum.acceptProb W gs x := by
  rw [acceptProb_singleCodes hW hnW (Universal.validCircuit_encodeCircuit hgs)
    (Universal.length_encodeCircuit W S gs).le hx,
    Universal.decodeCircuit_encodeCircuit hlen hgs]

private theorem thresholdPost_accepting_iff {n W S Q t : ℕ}
    (X Y : Fin (thresholdWidth n W S Q t) → Bool)
    (hXhigh : ∀ p, ctrBase n W S Q ≤ p → readBit X p = false)
    (hsrc_lt : ∀ s < Q, regOff n W S s < ctrBase n W S Q)
    (hYX : ∀ p : Fin (thresholdWidth n W S Q t),
      (∀ q : Fin Q, ∀ i < W, p.val ≠ regOff n W S q.val + i) →
      (∀ q : Fin Q, ∀ j < S, p.val ≠ hAncOff n W S q.val + j) → Y p = X p) :
    classicalRun (Counter.codes (ctrBase n W S Q) (t + 1) (fun q => regOff n W S q) Q ++
        swapCodes (thresholdAnswer n W S Q t)) Y ∈ accepting (thresholdWidth n W S Q t) ↔
      decide (t < (Finset.univ.filter fun q : Fin Q =>
        readBit Y (regOff n W S q.val) = true).card) = true := by
  have hYhigh : ∀ p, ctrBase n W S Q ≤ p → readBit Y p = false := fun p hp => by
    by_cases hpN : p < thresholdWidth n W S Q t
    · rw [readBit_of_lt Y hpN, hYX ⟨p, hpN⟩ _ _, ← readBit_of_lt X hpN]
      · exact hXhigh p hp
      · intro q i hi h
        have hmul : (q.val + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ q.isLt
        rw [Nat.add_mul, one_mul] at hmul
        dsimp only [ctrBase, regOff] at hp h; omega
      · intro q j hj h
        have hmul : (q.val + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ q.isLt
        rw [Nat.add_mul, one_mul] at hmul
        dsimp only [ctrBase, hAncOff, regOff] at hp h; omega
    · exact readBit_of_le Y (not_lt.mp hpN)
  have hcnt : Counter.count Y (fun q => regOff n W S q) Q =
      (Finset.univ.filter fun q : Fin Q => readBit Y (regOff n W S q.val) = true).card := by
    unfold Counter.count
    rw [← Finset.card_map Fin.valEmbedding]
    exact congrArg Finset.card (Finset.ext fun s => by simp [Fin.exists_iff, and_comm])
  have h0 : 0 < thresholdWidth n W S Q t :=
    lt_of_le_of_lt (Nat.zero_le _) ctrBase_lt_thresholdWidth
  rw [mem_accepting h0, ← readBit_fin (classicalRun _ Y) ⟨0, h0⟩]
  change readBit (classicalRun _ Y) 0 = true ↔ _
  rw [classicalRun_append,
    readBit_classicalRun_swapCodes (lt_of_le_of_lt (Nat.zero_le _) ctrBase_lt_thresholdAnswer)
      thresholdAnswer_lt_width]
  dsimp only [thresholdAnswer]
  have hN : ctrBase n W S Q + 1 + (Q + 1) * (t + 1) ≤ thresholdWidth n W S Q t := le_rfl
  rw [(Counter.readBit_classicalRun_codes (src := fun q => regOff n W S q)
    hsrc_lt hN Y hYhigh).2 t (by omega), hcnt]

/-- **Exact `Q`-copy threshold universal simulation**: running `thresholdCodes n W S Q t` on
`x ++ bits` yields the probability that strictly more than `t` of `Q` independent runs of
`decodeCircuit W S bits` accept `x`. -/
theorem acceptProb_thresholdCodes {n W S Q t : ℕ} (hW : 0 < W) (hnW : n ≤ W) {bits : List Bool}
    (hv : Universal.validCircuit W S bits = true) (hbits : bits.length ≤ S * Universal.slotWidth W)
    {x : List Bool} (hx : x.length = n) :
    Quantum.acceptProb (thresholdWidth n W S Q t) (thresholdCodes n W S Q t) (x ++ bits) =
      ∑ b : Fin Q → Bool with t < (Finset.univ.filter fun q => b q = true).card,
        ∏ q : Fin Q,
          if b q then Quantum.acceptProb W (Universal.decodeCircuit W S bits) x
          else 1 - Quantum.acceptProb W (Universal.decodeCircuit W S bits) x := by
  set N := thresholdWidth n W S Q t
  have hN_le : ctrBase n W S Q ≤ N := ctrBase_lt_thresholdWidth.le
  set X := classicalRun (copyInCodes n W S Q) (inputState N (x ++ bits))
  have hXprops := classicalRun_copyInCodes_inputState_props hnW hN_le hx hbits
  have hL := parallelLayout hN_le
  have hsrc_lt : ∀ s < Q, regOff n W S s < ctrBase n W S Q := fun s hs => by
    have hmul : (s + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, one_mul] at hmul
    dsimp only [regOff, ctrBase]; omega
  have hpost_cl : IsClassical N
      (Counter.codes (ctrBase n W S Q) (t + 1) (fun q => regOff n W S q) Q ++
        swapCodes (thresholdAnswer n W S Q t)) :=
    IsClassical.append.mpr ⟨Counter.isClassical_codes hsrc_lt le_rfl,
      isClassical_swapCodes (lt_of_le_of_lt (Nat.zero_le _) ctrBase_lt_thresholdAnswer)
        thresholdAnswer_lt_width⟩
  unfold Quantum.acceptProb
  rw [thresholdCodes, parallelSimCodes, List.append_assoc, List.append_assoc,
    Circuit.ofCodes_append, Circuit.run, Circuit.eval_append,
    Circuit.eval_ofCodes_ket (isClassical_copyInCodes (N := N) hnW hN_le),
    range_flatMap_codes_eq_finRange]
  rw [Universal.measureProb_parallel_codes_post hW hL hv X hXprops.2.1 hXprops.2.2.1 hXprops.2.2.2.1
      hpost_cl (fun b => decide (t < (Finset.univ.filter fun q : Fin Q => b q = true).card))
      (fun Y hYX => thresholdPost_accepting_iff X Y hXprops.2.2.2.2 hsrc_lt hYX)]
  simp only [decide_eq_true_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : t < (Finset.univ.filter fun q : Fin Q => b q = true).card
  · simp only [hb, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [hXprops.1 q]
  · simp only [hb, ↓reduceIte, zero_mul]

private theorem trial_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Bool) :
    0 ≤ if c then p else 1 - p := by
  cases c
  · exact sub_nonneg.mpr hp1
  · exact hp0

private theorem sum_bernoulli (p : ℝ) : ∑ c : Bool, (if c then p else 1 - p) = 1 := by
  simp

/-- **Universal majority completeness amplification**: if `decodeCircuit W S bits` accepts `x` with
probability at least `2 / 3`, then `amplifyCodes n W S r` accepts `x ++ bits` with probability at
least `1 - (8 / 9) ^ r`. -/
theorem one_sub_le_acceptProb_amplifyCodes {n W S r : ℕ} (hW : 0 < W) (hnW : n ≤ W)
    {bits : List Bool} (hv : Universal.validCircuit W S bits = true)
    (hbits : bits.length ≤ S * Universal.slotWidth W) {x : List Bool} (hx : x.length = n)
    (hacc : 2 / 3 ≤ Quantum.acceptProb W (Universal.decodeCircuit W S bits) x) :
    1 - (8 / 9) ^ r ≤
      Quantum.acceptProb (amplifyWidth n W S r) (amplifyCodes n W S r) (x ++ bits) := by
  set p := Quantum.acceptProb W (Universal.decodeCircuit W S bits) x
  have hq := trial_nonneg (acceptProb_nonneg W (Universal.decodeCircuit W S bits) x)
    (acceptProb_le_one W (Universal.decodeCircuit W S bits) x)
  have hbad := sum_prod_le_of_card_filter_le (fun c : Bool => if c then p else 1 - p) hq
    (sum_bernoulli p) {true} (by simpa using (by linarith : (2 : ℝ) ≤ 3 * p)) r
  simp only [Finset.mem_singleton] at hbad
  have htotal := (Fintype.sum_pow (fun c : Bool => if c then p else 1 - p) (2 * r)).symm
  rw [sum_bernoulli, one_pow, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun b : Fin (2 * r) → Bool => r < (Finset.univ.filter fun j => b j = true).card)] at htotal
  simp only [not_lt] at htotal
  rw [amplifyWidth, amplifyCodes, acceptProb_thresholdCodes hW hnW hv hbits hx]
  linarith

/-- **Universal majority soundness amplification**: if `decodeCircuit W S bits` accepts `x` with
probability at most `1 / 3`, then `amplifyCodes n W S r` accepts `x ++ bits` with probability at
most `(8 / 9) ^ r`. -/
theorem acceptProb_amplifyCodes_le {n W S r : ℕ} (hW : 0 < W) (hnW : n ≤ W)
    {bits : List Bool} (hv : Universal.validCircuit W S bits = true)
    (hbits : bits.length ≤ S * Universal.slotWidth W) {x : List Bool} (hx : x.length = n)
    (hacc : Quantum.acceptProb W (Universal.decodeCircuit W S bits) x ≤ 1 / 3) :
    Quantum.acceptProb (amplifyWidth n W S r) (amplifyCodes n W S r) (x ++ bits) ≤
      (8 / 9) ^ r := by
  set p := Quantum.acceptProb W (Universal.decodeCircuit W S bits) x
  have hq := trial_nonneg (acceptProb_nonneg W (Universal.decodeCircuit W S bits) x)
    (acceptProb_le_one W (Universal.decodeCircuit W S bits) x)
  have hbad := sum_prod_le_of_card_filter_le (fun c : Bool => if c then p else 1 - p) hq
    (sum_bernoulli p) {false} (by simpa using (by linarith : (2 : ℝ) ≤ 3 * (1 - p))) r
  simp only [Finset.mem_singleton] at hbad
  rw [amplifyWidth, amplifyCodes, acceptProb_thresholdCodes hW hnW hv hbits hx]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_)
    fun b _ _ => Finset.prod_nonneg fun j _ => hq _) hbad
  rw [Finset.mem_filter] at hb ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * r)))) (fun j => b j = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-! ### 4. Exact quantum-input universal simulation via `eval_codes_ket_apply` -/

private def singleDomEmb {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Universal.Layout N witOff regOff hAncOff sc0 W S) (freeS : Finset (Fin S)) :
    Fin W ⊕ {j : Fin S // j ∈ freeS} ↪ Fin N where
  toFun
    | .inl i => ⟨regOff + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt regOff) L.reg_end⟩
    | .inr j => ⟨hAncOff + j.val.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.val.isLt hAncOff) L.hAnc_end⟩
  inj' a b h := by
    rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
    · exact congrArg Sum.inl (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    · exact absurd (congrArg Fin.val h) (L.reg_disj_hAnc i₁.val i₁.isLt j₂.val.val j₂.val.isLt)
    · exact absurd (congrArg Fin.val h).symm
        (L.reg_disj_hAnc i₂.val i₂.isLt j₁.val.val j₁.val.isLt)
    · exact congrArg Sum.inr
        (Subtype.ext (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))))

private theorem agreeOff_singleDomEmb_iff {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Universal.Layout N witOff regOff hAncOff sc0 W S)
    (bits : List Bool) (X Y : Fin N → Bool)
    (hXhAnc : ∀ j < S, readBit X (hAncOff + j) = false) :
    ((∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) → (∀ j < S, q.val ≠ hAncOff + j) →
        Y q = X q) ∧
      (∀ j < S, Universal.isActiveH W bits j = true → readBit Y (hAncOff + j) = false)) ↔
      AgreeOff (singleDomEmb L (Finset.univ.filter fun j : Fin S =>
        !Universal.isActiveH W bits j.val)) Y X := by
  constructor
  · rintro ⟨hoff, hact⟩ q hq
    by_cases hh : ∃ j < S, q.val = hAncOff + j
    · obtain ⟨j, hj, hqj⟩ := hh
      have hact_j : Universal.isActiveH W bits j = true := by
        by_contra hf
        exact hq (.inr ⟨⟨j, hj⟩, by simp [Bool.eq_false_iff.mpr hf]⟩) (Fin.ext hqj.symm)
      rw [← readBit_fin Y, ← readBit_fin X, hqj, hact j hj hact_j, hXhAnc j hj]
    · push Not at hh
      exact hoff q (fun i hi h => hq (.inl ⟨i, hi⟩) (Fin.ext h.symm)) hh
  · intro hA
    refine ⟨fun q hr hh => hA q fun x hx => ?_, fun j hj ha => ?_⟩
    · rcases x with i | j
      · exact hr i.val i.isLt (congrArg Fin.val hx).symm
      · exact hh j.val.val j.val.isLt (congrArg Fin.val hx).symm
    · have hjN : hAncOff + j < N := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj hAncOff) L.hAnc_end
      rw [readBit_of_lt Y hjN, hA ⟨hAncOff + j, hjN⟩ fun x hx => ?_, ← readBit_of_lt X hjN,
        hXhAnc j hj]
      rcases x with i | ⟨j', hj'⟩
      · exact L.reg_disj_hAnc i.val i.isLt j hj (congrArg Fin.val hx)
      · have hjj : j'.val = j := Nat.add_left_cancel (congrArg Fin.val hx)
        simp [hjj, ha] at hj'

/-- Exact amplitude action of `Universal.codes` when a `W`-qubit quantum state `ψ` is embedded at
`regOff .. regOff + W - 1`. -/
theorem eval_codes_embedState_apply {N witOff regOff hAncOff sc0 W S : ℕ}
    (L : Universal.Layout N witOff regOff hAncOff sc0 W S)
    {bits : List Bool} (hv : Universal.validCircuit W S bits = true)
    (X0 : Fin N → Bool)
    (hXwit : ∀ i < S * Universal.slotWidth W, readBit X0 (witOff + i) = bits.getD i false)
    (hXhAnc : ∀ j < S, readBit X0 (hAncOff + j) = false)
    (hXsc : ∀ k < 5, readBit X0 (sc0 + k) = false)
    (ψ : Qubits W) (Y : Fin N → Bool) :
    (Circuit.eval (Circuit.ofCodes N (Universal.codes witOff regOff hAncOff sc0 W S))
        (embedState (blockEmb regOff L.reg_end) X0 ψ)).ofLp Y =
      if (∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) → (∀ j < S, q.val ≠ hAncOff + j) →
          Y q = X0 q) ∧
        (∀ j < S, Universal.isActiveH W bits j = true → readBit Y (hAncOff + j) = false) then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Universal.plusCount W bits S *
          (Circuit.eval (Circuit.ofCodes W (Universal.decodeCircuit W S bits)) ψ).ofLp
            (Y ∘ blockEmb regOff L.reg_end)
      else 0 := by
  let emb := blockEmb regOff L.reg_end
  let C := Circuit.ofCodes W (Universal.decodeCircuit W S bits)
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  rw [embedState_eq_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm (z : Fin W → Bool) :
      (Circuit.eval (Circuit.ofCodes N (Universal.codes witOff regOff hAncOff sc0 W S))
        (ψ.ofLp z • ket (glue emb z X0))).ofLp Y =
        if (∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) → (∀ j < S, q.val ≠ hAncOff + j) →
            Y q = X0 q) ∧
          (∀ j < S, Universal.isActiveH W bits j = true → readBit Y (hAncOff + j) = false) then
          s ^ Universal.plusCount W bits S * (ψ.ofLp z * (Circuit.run C z).ofLp (Y ∘ emb))
        else 0 := by
    have hz_wit : ∀ i < S * Universal.slotWidth W,
        readBit (glue emb z X0) (witOff + i) = bits.getD i false := fun i hi => by
      have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi witOff) L.wit_end
      rw [readBit_of_lt (glue emb z X0) hlt, glue_of_not _ _ _ fun r hr =>
          L.wit_disj_reg i hi r.val r.isLt (by
            have := congrArg Fin.val hr
            simp only [emb, blockEmb_apply_val] at this; omega),
        ← readBit_of_lt X0 hlt, hXwit i hi]
    have hz_hAnc : ∀ j < S, readBit (glue emb z X0) (hAncOff + j) = false := fun j hj => by
      have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj hAncOff) L.hAnc_end
      rw [readBit_of_lt (glue emb z X0) hlt, glue_of_not _ _ _ fun r hr =>
          L.reg_disj_hAnc r.val r.isLt j hj (by
            have := congrArg Fin.val hr
            simp only [emb, blockEmb_apply_val] at this; omega),
        ← readBit_of_lt X0 hlt, hXhAnc j hj]
    have hz_sc : ∀ k < 5, readBit (glue emb z X0) (sc0 + k) = false := fun k hk => by
      have hlt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk sc0) L.sc_end
      rw [readBit_of_lt (glue emb z X0) hlt, glue_of_not _ _ _ fun r hr =>
          L.reg_disj_sc r.val r.isLt k hk (by
            have := congrArg Fin.val hr
            simp only [emb, blockEmb_apply_val] at this; omega),
        ← readBit_of_lt X0 hlt, hXsc k hk]
    have hoff_eq : (∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) →
        (∀ j < S, q.val ≠ hAncOff + j) → Y q = (glue emb z X0) q) ↔
        (∀ q : Fin N, (∀ i < W, q.val ≠ regOff + i) →
          (∀ j < S, q.val ≠ hAncOff + j) → Y q = X0 q) :=
      forall_congr' fun q => imp_congr_right fun hqr => imp_congr_right fun _ => by
        rw [glue_of_not _ _ _ fun r hr =>
          hqr r.val r.isLt (by
            have := congrArg Fin.val hr
            simp only [emb, blockEmb_apply_val] at this; omega)]
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Universal.eval_codes_ket_apply L hv (glue emb z X0) hz_wit hz_hAnc hz_sc Y,
      if_congr (and_congr hoff_eq Iff.rfl) rfl rfl, glue_comp]
    split_ifs <;> ring
  refine Eq.trans (Finset.sum_congr rfl fun z _ => hterm z) ?_
  split_ifs with hc
  · rw [← Finset.mul_sum]
    congr 1
    conv_rhs => rw [← sum_smul_ket ψ, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  · simp only [Finset.sum_const_zero]

/-- **Exact quantum-input universal simulation**: under any `Layout` with `0 < W` and `0 < regOff`,
embedding `ψ : Qubits W` on `regOff` against `X0` and running `Universal.codes ++ swapCodes regOff`
preserves the exact acceptance probability of `decodeCircuit W S bits` on `ψ`. -/
theorem measureProb_codes_embedState_swap {N witOff regOff hAncOff sc0 W S : ℕ}
    (hW : 0 < W) (hreg0 : 0 < regOff)
    (L : Universal.Layout N witOff regOff hAncOff sc0 W S)
    {bits : List Bool} (hv : Universal.validCircuit W S bits = true)
    (X0 : Fin N → Bool)
    (hXwit : ∀ i < S * Universal.slotWidth W, readBit X0 (witOff + i) = bits.getD i false)
    (hXhAnc : ∀ j < S, readBit X0 (hAncOff + j) = false)
    (hXsc : ∀ k < 5, readBit X0 (sc0 + k) = false)
    (ψ : Qubits W) :
    measureProb (Circuit.eval (Circuit.ofCodes N
        (Universal.codes witOff regOff hAncOff sc0 W S ++ swapCodes regOff))
        (embedState (blockEmb regOff L.reg_end) X0 ψ)) (accepting N) =
      measureProb (Circuit.eval (Circuit.ofCodes W (Universal.decodeCircuit W S bits)) ψ)
        (accepting W) := by
  classical
  let freeS : Finset (Fin S) := Finset.univ.filter fun j => !Universal.isActiveH W bits j.val
  let domEmb := singleDomEmb L freeS
  have hfreeS_card : freeS.card = Universal.plusCount W bits S := by
    rw [Universal.plusCount, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      ← Finset.card_map Fin.valEmbedding]
    exact congrArg Finset.card (Finset.ext fun a => by simp [freeS, Fin.exists_iff, and_comm])
  have hnorm_sC : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Universal.plusCount W bits S‖ ^ 2 =
      ((2 : ℝ) ^ Universal.plusCount W bits S)⁻¹ := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2),
      ← pow_mul, mul_comm _ 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
  have hreg_lt : regOff < N := Nat.lt_of_lt_of_le (by omega) L.reg_end
  have hsw_cl : IsClassical N (swapCodes regOff) := isClassical_swapCodes hreg0 hreg_lt
  rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.measureProb_eval_ofCodes hsw_cl]
  let C := Circuit.ofCodes W (Universal.decodeCircuit W S bits)
  let F (z : Fin W ⊕ {j : Fin S // j ∈ freeS} → Bool) : ℝ :=
    ((2 : ℝ) ^ Universal.plusCount W bits S)⁻¹ *
      cond (z (.inl ⟨0, hW⟩)) (‖(C.eval ψ).ofLp (fun i => z (.inl i))‖ ^ 2) 0
  have hterm_Y (Y : Fin N → Bool) :
      (if classicalRun (swapCodes regOff) Y ∈ accepting N then
        ‖(Circuit.eval (Circuit.ofCodes N (Universal.codes witOff regOff hAncOff sc0 W S))
          (embedState (blockEmb regOff L.reg_end) X0 ψ)).ofLp Y‖ ^ 2 else 0) =
      if AgreeOff domEmb Y X0 then F (Y ∘ domEmb) else 0 := by
    have hcond := agreeOff_singleDomEmb_iff L bits X0 Y hXhAnc
    rw [eval_codes_embedState_apply L hv X0 hXwit hXhAnc hXsc ψ Y]
    by_cases hA : AgreeOff domEmb Y X0
    · have h0N : 0 < N := by omega
      have hswap : classicalRun (swapCodes regOff) Y ∈ accepting N ↔
          (Y ∘ domEmb) (.inl ⟨0, hW⟩) = true := by
        rw [mem_accepting h0N, ← readBit_fin (classicalRun _ Y) ⟨0, h0N⟩,
          readBit_classicalRun_swapCodes hreg0 hreg_lt, readBit_of_lt Y hreg_lt]
        rfl
      have hreg_eq : Y ∘ blockEmb regOff L.reg_end = fun i => (Y ∘ domEmb) (.inl i) :=
        funext fun i => congrArg Y (Fin.ext (Nat.add_comm i.val regOff))
      rw [ite_eq_left (hcond.2 hA), ite_eq_left hA, if_congr hswap rfl rfl, hreg_eq, norm_mul,
        mul_pow, hnorm_sC]
      dsimp only [F]
      cases (Y ∘ domEmb) (.inl ⟨0, hW⟩) <;> simp [C]
    · simp [ite_eq_right (mt hcond.1 hA), ite_eq_right hA]
  rw [Finset.sum_congr rfl fun Y _ => hterm_Y Y, sum_agreeOff_comp domEmb X0 F]
  rw [← (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.sum_comp, Fintype.sum_prod_type]
  have hcard_anc : (Fintype.card ({j : Fin S // j ∈ freeS} → Bool) : ℝ) =
      (2 : ℝ) ^ Universal.plusCount W bits S := by
    simp [hfreeS_card]
  simp only [F, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard_anc, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ Universal.plusCount W bits S ≠ 0), one_mul]
  rw [measureProb, show accepting W = Finset.univ.filter (fun u : Fin W → Bool =>
      u ⟨0, hW⟩ = true) from Finset.ext fun u => by simp [mem_accepting hW],
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases u ⟨0, hW⟩ <;> simp [C]

/-- Specialization of `measureProb_codes_embedState_swap` to `encodeCircuit W S gs`. -/
theorem measureProb_codes_embedState_swap_encodeCircuit {N witOff regOff hAncOff sc0 W S : ℕ}
    (hW : 0 < W) (hreg0 : 0 < regOff)
    (L : Universal.Layout N witOff regOff hAncOff sc0 W S)
    {gs : List GateCode} (hlen : gs.length ≤ S) (hgs : ∀ g ∈ gs, g.WellFormed W)
    (X0 : Fin N → Bool)
    (hXwit : ∀ i < S * Universal.slotWidth W,
      readBit X0 (witOff + i) = (Universal.encodeCircuit W S gs).getD i false)
    (hXhAnc : ∀ j < S, readBit X0 (hAncOff + j) = false)
    (hXsc : ∀ k < 5, readBit X0 (sc0 + k) = false)
    (ψ : Qubits W) :
    measureProb (Circuit.eval (Circuit.ofCodes N
        (Universal.codes witOff regOff hAncOff sc0 W S ++ swapCodes regOff))
        (embedState (blockEmb regOff L.reg_end) X0 ψ)) (accepting N) =
      measureProb (Circuit.eval (Circuit.ofCodes W gs) ψ) (accepting W) := by
  rw [measureProb_codes_embedState_swap hW hreg0 L (Universal.validCircuit_encodeCircuit hgs)
    X0 hXwit hXhAnc hXsc ψ, Universal.decodeCircuit_encodeCircuit hlen hgs]

/-- Congruence lemma for `measureProb (Circuit.eval (Circuit.ofCodes m gs) ...)` under
definitional equalities of register width, gate list, witness length, witness embedding, and
witness state, avoiding `Qubits` / `PiLp` typeclass unfolding during rewriting. -/
theorem measureProb_eval_eq_of_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {gs₁ gs₂ : List GateCode} (hg : gs₁ = gs₂) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (e₁ : Fin k₁ ↪ Fin m₁) (e₂ : Fin k₂ ↪ Fin m₂)
    (he : ∀ (i : Fin k₁) (hi : i.val < k₂), (e₁ i).val = (e₂ ⟨i.val, hi⟩).val)
    (x : List Bool) (ψ₁ : Qubits k₁) (ψ₂ : Qubits k₂) (hψ : HEq ψ₁ ψ₂) :
    measureProb (Circuit.eval (Circuit.ofCodes m₁ gs₁) (embedState e₁ (inputState m₁ x) ψ₁))
        (accepting m₁) =
      measureProb (Circuit.eval (Circuit.ofCodes m₂ gs₂) (embedState e₂ (inputState m₂ x) ψ₂))
        (accepting m₂) := by
  subst hm hg hk
  have he_eq : e₁ = e₂ := DFunLike.ext e₁ e₂ fun i => Fin.ext (he i i.isLt)
  rw [he_eq, eq_of_heq hψ]

end UniversalSim

/-! ### 5. Uniform universal verifier families -/

namespace UniformVerifierFamily

open UniversalSim

/-- Append a final NOT gate on qubit `0` to a uniform verifier family. -/
@[expose] def appendNot (V : UniformVerifierFamily) : UniformVerifierFamily where
  toUniformCircuitFamily := V.toUniformCircuitFamily.appendNot
  witnessLength := V.witnessLength
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  add_witnessLength_le := V.add_witnessLength_le

private theorem measureProb_append_not {m : ℕ} (hm : 0 < m) (C : Circuit m) (ψ₀ : Qubits m) :
    measureProb (Circuit.eval (C ++ Circuit.ofCodes m [⟨false, 0, []⟩]) ψ₀) (accepting m) =
      ‖ψ₀‖ ^ 2 - measureProb (Circuit.eval C ψ₀) (accepting m) := by
  obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? m ⟨false, 0, []⟩ = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr (by simp [WellFormed, hm]))
  let flip : (Fin m → Bool) → Fin m → Bool := fun y => Function.update y ⟨0, hm⟩ (!y ⟨0, hm⟩)
  have hflip : Function.Involutive flip := fun y => funext fun j => by
    by_cases hj : j = ⟨0, hm⟩ <;> simp [flip, hj]
  have hket (z : Fin m → Bool) : g.eval (ket z) = ket (flip z) := by
    simpa only [List.all_nil, Bool.xor_true] using GateCode.eval_toPlacedGate_ket hg hm z
  have hg1 : Circuit.ofCodes m [⟨false, 0, []⟩] = [g] := by simp [Circuit.ofCodes, hg]
  rw [Circuit.eval_append, hg1, Circuit.eval_cons, Circuit.eval_nil]
  set φ := Circuit.eval C ψ₀
  have happly := g.eval_apply_of_involutive hflip hket φ
  have hnorm : ‖φ‖ = ‖ψ₀‖ := LinearIsometryEquiv.norm_map _ _
  have hcompl := measureProb_compl φ (accepting m)
  rw [hnorm] at hcompl
  rw [← hcompl]
  simp only [measureProb, happly]
  refine Finset.sum_nbij' flip flip (fun y hy => ?_) (fun y hy => ?_) (fun y _ => hflip y)
    (fun y _ => hflip y) (fun y _ => rfl)
  · rw [mem_accepting hm] at hy
    simp [mem_accepting hm, flip, hy]
  · rw [Finset.mem_compl, mem_accepting hm] at hy
    simpa [mem_accepting hm, flip] using hy

/-- Appending a final NOT gate on qubit `0` complements the acceptance probability relative to
`‖ψ‖ ^ 2`. -/
theorem acceptProb_appendNot (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    V.appendNot.acceptProb x ψ = ‖ψ‖ ^ 2 - V.acceptProb x ψ := by
  have hsame := measureProb_eval_eq_of_eq
    (rfl : V.appendNot.width x.length = V.width x.length)
    (rfl : V.gates x.length = V.gates x.length)
    (rfl : V.appendNot.witnessLength x.length = V.witnessLength x.length)
    (V.appendNot.witnessQubits x.length) (V.witnessQubits x.length)
    (fun _ _ => rfl) x ψ ψ HEq.rfl
  have hnorm :
      ‖embedState (V.appendNot.witnessQubits x.length)
          (inputState (V.appendNot.width x.length) x) ψ‖ = ‖ψ‖ :=
    LinearIsometry.norm_map _ ψ
  have hgates : V.appendNot.gates x.length = V.gates x.length ++ [⟨false, 0, []⟩] := rfl
  unfold UniformVerifierFamily.acceptProb
  rw [hgates, Circuit.ofCodes_append,
    measureProb_append_not (V.appendNot.width_pos x.length)]
  exact congrArg₂ (· - ·) (congrArg (· ^ 2) hnorm) hsame

/-- **Uniform universal quantum verifier** for polynomial-time unary parameters `(W, S)`:
on input `x` of length `n`, it expects `S n * slotWidth (W n)` witness bits encoding a `W n`-qubit
circuit of at most `S n` gates and simulates it with exact acceptance probability. -/
@[expose] def universalSim (W S : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hW_le : ∀ n, n ≤ W n) : UniformVerifierFamily where
  width n := singleWidth n (W n) (S n)
  gates n := singleCodes n (W n) (S n)
  computableInPolyTime_width := by
    simp only [singleWidth, ctrBase, copyBase, Universal.slotWidth]
    fun_prop
  computableInPolyTime_gates := computableInPolyTime_singleCodes
    ComputableInPolyTime.id' hW_pt hS_pt
  le_width n := by simp only [singleWidth, ctrBase, copyBase]; omega
  width_pos n := by simp only [singleWidth, ctrBase, copyBase]; omega
  wellFormed n := wellFormed_singleCodes (hW_le n)
  witnessLength n := S n * Universal.slotWidth (W n)
  computableInPolyTime_witnessLength := by
    simp only [Universal.slotWidth]
    fun_prop
  add_witnessLength_le n := by simp only [singleWidth, ctrBase, copyBase]; omega

/-- Basis witness encoding a circuit `gs` for `UniformVerifierFamily.universalSim`. -/
@[expose] def circuitWitness (W S : ℕ) (gs : List GateCode) :
    Fin (S * Universal.slotWidth W) → Bool :=
  fun i => (Universal.encodeCircuit W S gs).getD i.val false

theorem ofFn_circuitWitness (W S : ℕ) (gs : List GateCode) :
    List.ofFn (circuitWitness W S gs) = Universal.encodeCircuit W S gs :=
  List.ext_getElem (by simp [Universal.length_encodeCircuit]) fun i _ hi' => by
    simp [circuitWitness, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

theorem acceptProb_universalSim_encodeCircuit (W S : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hW_le : ∀ n, n ≤ W n) (hW_pos : ∀ n, 0 < W n)
    {x : List Bool} {gs : List GateCode}
    (hlen : gs.length ≤ S x.length) (hgs : ∀ g ∈ gs, g.WellFormed (W x.length)) :
    (universalSim W S hW_pt hS_pt hW_le).acceptProb x
        (ket (circuitWitness (W x.length) (S x.length) gs)) =
      Quantum.acceptProb (W x.length) gs x := by
  rw [@UniformVerifierFamily.acceptProb_ket (universalSim W S hW_pt hS_pt hW_le) x
    (circuitWitness (W x.length) (S x.length) gs)]
  dsimp only [universalSim]
  rw [ofFn_circuitWitness]
  exact acceptProb_singleCodes_encodeCircuit (hW_pos x.length) (hW_le x.length) hlen hgs rfl

/-- **Majority-amplified uniform universal quantum verifier**: runs `2 * r n` copies of
`universalSim` side by side on the same encoded circuit witness. -/
@[expose] def universalSimAmplify (W S r : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hr_pt : ComputableInPolyTime r encUnary encUnary)
    (hW_le : ∀ n, n ≤ W n) (hW_pos : ∀ n, 0 < W n) : UniformVerifierFamily where
  width n := amplifyWidth n (W n) (S n) (r n)
  gates n := amplifyCodes n (W n) (S n) (r n)
  computableInPolyTime_width := by
    simp only [amplifyWidth, thresholdWidth, ctrBase, copyBase, Universal.slotWidth]
    fun_prop
  computableInPolyTime_gates := computableInPolyTime_amplifyCodes
    ComputableInPolyTime.id' hW_pt hS_pt hr_pt
  le_width n := by
    simp only [amplifyWidth, thresholdWidth, ctrBase, copyBase]
    omega
  width_pos n := by
    simp only [amplifyWidth, thresholdWidth, ctrBase, copyBase]
    omega
  wellFormed n := wellFormed_amplifyCodes (hW_le n) (hW_pos n)
  witnessLength n := S n * Universal.slotWidth (W n)
  computableInPolyTime_witnessLength := by
    simp only [Universal.slotWidth]
    fun_prop
  add_witnessLength_le n := by
    simp only [amplifyWidth, thresholdWidth, ctrBase, copyBase]
    omega

theorem one_sub_le_acceptProb_universalSimAmplify (W S r : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hr_pt : ComputableInPolyTime r encUnary encUnary)
    (hW_le : ∀ n, n ≤ W n) (hW_pos : ∀ n, 0 < W n)
    {x : List Bool} {gs : List GateCode}
    (hlen : gs.length ≤ S x.length) (hgs : ∀ g ∈ gs, g.WellFormed (W x.length))
    (hacc : 2 / 3 ≤ Quantum.acceptProb (W x.length) gs x) :
    1 - (8 / 9) ^ r x.length ≤
      (universalSimAmplify W S r hW_pt hS_pt hr_pt hW_le hW_pos).acceptProb x
        (ket (circuitWitness (W x.length) (S x.length) gs)) := by
  rw [@UniformVerifierFamily.acceptProb_ket
    (universalSimAmplify W S r hW_pt hS_pt hr_pt hW_le hW_pos)
    x (circuitWitness (W x.length) (S x.length) gs)]
  dsimp only [universalSimAmplify]
  rw [ofFn_circuitWitness]
  refine one_sub_le_acceptProb_amplifyCodes (hW_pos x.length) (hW_le x.length)
    (Universal.validCircuit_encodeCircuit hgs) (Universal.length_encodeCircuit _ _ _).le rfl ?_
  rwa [Universal.decodeCircuit_encodeCircuit hlen hgs]

theorem acceptProb_universalSimAmplify_le (W S r : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hr_pt : ComputableInPolyTime r encUnary encUnary)
    (hW_le : ∀ n, n ≤ W n) (hW_pos : ∀ n, 0 < W n)
    {x : List Bool} {gs : List GateCode}
    (hlen : gs.length ≤ S x.length) (hgs : ∀ g ∈ gs, g.WellFormed (W x.length))
    (hacc : Quantum.acceptProb (W x.length) gs x ≤ 1 / 3) :
    (universalSimAmplify W S r hW_pt hS_pt hr_pt hW_le hW_pos).acceptProb x
        (ket (circuitWitness (W x.length) (S x.length) gs)) ≤
      (8 / 9) ^ r x.length := by
  rw [@UniformVerifierFamily.acceptProb_ket
    (universalSimAmplify W S r hW_pt hS_pt hr_pt hW_le hW_pos)
    x (circuitWitness (W x.length) (S x.length) gs)]
  dsimp only [universalSimAmplify]
  rw [ofFn_circuitWitness]
  refine acceptProb_amplifyCodes_le (hW_pos x.length) (hW_le x.length)
    (Universal.validCircuit_encodeCircuit hgs) (Universal.length_encodeCircuit _ _ _).le rfl ?_
  rwa [Universal.decodeCircuit_encodeCircuit hlen hgs]

end UniformVerifierFamily

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Quantum.UniversalSim Turing.MultiTapeTM

/-! ### 6. Uniform `P` / `BQP` / `PromiseBQP` universal simulation theorems -/

/-- The language of well-formed circuit encodings accepted by `Universal.validCircuit`. -/
@[expose] def validCircuitSet : Set ((ℕ × ℕ) × List Bool) :=
  {p | match p with | ((W, S), bits) => Quantum.Universal.validCircuit W S bits = true}

/-- Checking `Universal.validCircuit` is in `P`. -/
theorem validCircuitSet_mem_P :
    validCircuitSet ∈ P (encProd (encProd encUnary encUnary) encBits) := by
  refine ⟨fun p => Quantum.Universal.validCircuit p.1.1 p.1.2 p.2, ?_,
    fun ⟨⟨_, _⟩, _⟩ => Iff.rfl⟩
  exact Quantum.Universal.computableInPolyTime_validCircuit (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- Checking `Universal.validCircuit` is in `BQP`. -/
theorem validCircuitSet_mem_BQP :
    validCircuitSet ∈ BQP (encProd (encProd encUnary encUnary) encBits) :=
  P_subset_BQP validCircuitSet_mem_P

/-- **`PromiseBQP`**: promise problems decided with two-sided error `(2 / 3, 1 / 3)` by a
polynomial-time uniform family of quantum circuits. -/
@[expose] def PromiseBQP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ F : UniformCircuitFamily, ∀ a,
    (a ∈ Q.yes → 2 / 3 ≤ F.acceptProb (enc a)) ∧
    (a ∈ Q.no → F.acceptProb (enc a) ≤ 1 / 3)}

@[simp] theorem ofSet_mem_PromiseBQP {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseBQP enc ↔ A ∈ BQP enc :=
  Iff.rfl

theorem PromiseBQP_subset_PromiseQMA {α : Type} (enc : α ↪ List Bool) :
    PromiseBQP enc ⊆ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc := by
  rintro Q ⟨F, hF⟩
  refine ⟨UniformVerifierFamily.ofCircuitFamily F, fun a => ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩⟩
  · refine ⟨ket default, norm_ket _, ?_⟩
    rw [UniformVerifierFamily.acceptProb_ofCircuitFamily, norm_ket, one_pow, one_mul]
    exact (hF a).1 ha
  · rw [UniformVerifierFamily.acceptProb_ofCircuitFamily, hψ, one_pow, one_mul]
    exact (hF a).2 ha

/-- Valid bounded-size circuit evaluation input for monotone resource bounds `(W, S)`. -/
structure BoundedUniversalInput (W S : ℕ → ℕ) where
  /-- Length of the classical input bitstring. -/
  inputLen : ℕ
  /-- Classical input bitstring. -/
  input : List Bool
  /-- Encoded `W inputLen`-qubit quantum circuit of at most `S inputLen` gate slots. -/
  circuitBits : List Bool
  /-- Input length invariant. -/
  input_length : input.length = inputLen
  /-- Circuit encoding length invariant. -/
  circuitBits_length : circuitBits.length = S inputLen * Quantum.Universal.slotWidth (W inputLen)
  /-- Circuit encoding validity invariant. -/
  valid : Quantum.Universal.validCircuit (W inputLen) (S inputLen) circuitBits = true

/-- Total bitlength `n + S n * slotWidth (W n)` of a `BoundedUniversalInput W S` at input length
`n`. -/
@[expose] def boundedUniversalLen (W S : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + S n * Quantum.Universal.slotWidth (W n)

theorem boundedUniversalLen_strictMono {W S : ℕ → ℕ} (hW : Monotone W) (hS : Monotone S) :
    StrictMono (boundedUniversalLen W S) := by
  intro a b hab
  have hslot : Quantum.Universal.slotWidth (W a) ≤ Quantum.Universal.slotWidth (W b) := by
    simp only [Quantum.Universal.slotWidth]
    have := hW hab.le
    omega
  have hmul : S a * Quantum.Universal.slotWidth (W a) ≤
      S b * Quantum.Universal.slotWidth (W b) :=
    Nat.mul_le_mul (hS hab.le) hslot
  dsimp only [boundedUniversalLen]
  omega

/-- Canonical injective encoding of `BoundedUniversalInput W S` as `input ++ circuitBits`. -/
@[expose] def BoundedUniversalInput.enc {W S : ℕ → ℕ} (hW : Monotone W) (hS : Monotone S) :
    BoundedUniversalInput W S ↪ List Bool where
  toFun u := u.input ++ u.circuitBits
  inj' u v huv := by
    have hlen : boundedUniversalLen W S u.inputLen = boundedUniversalLen W S v.inputLen := by
      simpa only [boundedUniversalLen, List.length_append, u.input_length, u.circuitBits_length,
        v.input_length, v.circuitBits_length] using congrArg List.length huv
    have hneq : u.inputLen = v.inputLen := (boundedUniversalLen_strictMono hW hS).injective hlen
    have happ := List.append_inj huv (by simp [u.input_length, v.input_length, hneq])
    rcases u with ⟨nu, xu, bu, hxu, hbu, hvu⟩
    rcases v with ⟨nv, xv, bv, hxv, hbv, hvv⟩
    dsimp only at hneq happ
    subst hneq
    rcases happ with ⟨rfl, rfl⟩
    rfl

/-- Recover the original input length `n` from a total padded length
`m = boundedUniversalLen W S n` (defaulting to `0` if none exists). -/
@[expose] def recoverUniversalLen (W S : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((List.range (m + 1)).find? fun n => boundedUniversalLen W S n == m).getD 0

private theorem recoverUniversalLen_eq {W S : ℕ → ℕ} (hW : Monotone W) (hS : Monotone S)
    (n : ℕ) : recoverUniversalLen W S (boundedUniversalLen W S n) = n := by
  unfold recoverUniversalLen
  set m := boundedUniversalLen W S n
  have hmem : n ∈ List.range (m + 1) :=
    List.mem_range.mpr (by dsimp [m, boundedUniversalLen]; omega)
  cases hfind : (List.range (m + 1)).find? fun k => boundedUniversalLen W S k == m with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind n hmem
    simp only [beq_iff_eq] at hfalse
    exact absurd rfl hfalse
  | some k =>
    have htrue : boundedUniversalLen W S k = m := by simpa using List.find?_some hfind
    simpa using (boundedUniversalLen_strictMono hW hS).injective htrue

private theorem computableInPolyTime_recoverUniversalLen {W S : ℕ → ℕ}
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary) :
    ComputableInPolyTime (recoverUniversalLen W S) encUnary encUnary := by
  have hlen : ComputableInPolyTime (fun p : ℕ × ℕ => boundedUniversalLen W S p.2)
      (encProd encUnary encUnary) encUnary := by
    simp only [boundedUniversalLen, Quantum.Universal.slotWidth]
    fun_prop
  have hpred : ComputableInPolyTime (fun p : ℕ × ℕ => boundedUniversalLen W S p.2 == p.1)
      (encProd encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.fst encUnary encUnary)
  have hlist : ComputableInPolyTime (fun m : ℕ => List.range (m + 1))
      encUnary (encList encUnary) := by
    fun_prop
  exact (ComputableInPolyTime.findWithInput hlist hpred).optionGetDWithInput
    (ComputableInPolyTime.const 0)

/-- **Uniform universal `BQP` circuit family** for monotone resource bounds `(W, S)`: on total
encoded input length `m`, it recovers `n` when `m = n + S n * slotWidth (W n)` and runs
`UniversalSim.singleCodes n (W n) (S n)`. -/
@[expose] def UniformCircuitFamily.universalSim (W S : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hW_le : ∀ n, n ≤ W n) : UniformCircuitFamily where
  width m := max m (singleWidth (recoverUniversalLen W S m) (W (recoverUniversalLen W S m))
    (S (recoverUniversalLen W S m)))
  gates m := singleCodes (recoverUniversalLen W S m) (W (recoverUniversalLen W S m))
    (S (recoverUniversalLen W S m))
  computableInPolyTime_width := by
    have hrec := computableInPolyTime_recoverUniversalLen hW_pt hS_pt
    have hw : ComputableInPolyTime (fun m => singleWidth (recoverUniversalLen W S m)
        (W (recoverUniversalLen W S m)) (S (recoverUniversalLen W S m))) encUnary encUnary := by
      simp only [singleWidth, ctrBase, copyBase, Quantum.Universal.slotWidth]
      fun_prop
    exact ComputableInPolyTime.unary_max.comp (ComputableInPolyTime.id'.prod hw)
  computableInPolyTime_gates := by
    have hrec := computableInPolyTime_recoverUniversalLen hW_pt hS_pt
    exact computableInPolyTime_singleCodes hrec (hW_pt.comp hrec) (hS_pt.comp hrec)
  le_width _ := le_max_left _ _
  width_pos m := lt_of_lt_of_le (by simp only [singleWidth, ctrBase, copyBase]; omega)
    (le_max_right _ _)
  wellFormed m g hg := (wellFormed_singleCodes (hW_le _) g hg).mono (le_max_right _ _)

/-- Exact universal acceptance probability of `UniformCircuitFamily.universalSim` on any
`BoundedUniversalInput W S`. -/
theorem acceptProb_universalSim {W S : ℕ → ℕ}
    (hW_mono : Monotone W) (hS_mono : Monotone S)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hW_le : ∀ n, n ≤ W n) (hW_pos : ∀ n, 0 < W n) (u : BoundedUniversalInput W S) :
    (UniformCircuitFamily.universalSim W S hW_pt hS_pt hW_le).acceptProb
        (BoundedUniversalInput.enc hW_mono hS_mono u) =
      Quantum.acceptProb (W u.inputLen)
        (Quantum.Universal.decodeCircuit (W u.inputLen) (S u.inputLen) u.circuitBits) u.input := by
  have henc : BoundedUniversalInput.enc hW_mono hS_mono u = u.input ++ u.circuitBits := rfl
  have hlen : (BoundedUniversalInput.enc hW_mono hS_mono u).length =
      boundedUniversalLen W S u.inputLen := by
    rw [henc, List.length_append, u.input_length, u.circuitBits_length]
    rfl
  have hrec : recoverUniversalLen W S (BoundedUniversalInput.enc hW_mono hS_mono u).length =
      u.inputLen := by
    rw [hlen]
    exact recoverUniversalLen_eq hW_mono hS_mono u.inputLen
  have hw_le : singleWidth u.inputLen (W u.inputLen) (S u.inputLen) ≤
      max (BoundedUniversalInput.enc hW_mono hS_mono u).length
        (singleWidth u.inputLen (W u.inputLen) (S u.inputLen)) :=
    le_max_right _ _
  have hw_pos : 0 < singleWidth u.inputLen (W u.inputLen) (S u.inputLen) := by
    simp only [singleWidth, ctrBase, copyBase]; omega
  unfold UniformCircuitFamily.acceptProb
  dsimp only [UniformCircuitFamily.universalSim]
  rw [hrec]
  have hres := (acceptProb_of_width_le hw_pos hw_le (wellFormed_singleCodes (hW_le u.inputLen))
    (u.input ++ u.circuitBits)).trans (acceptProb_singleCodes (hW_pos u.inputLen)
    (hW_le u.inputLen) u.valid u.circuitBits_length.le u.input_length)
  simpa only [henc] using hres

/-- **Bounded universal quantum circuit promise problem** for resource bounds `(W, S)`. -/
@[expose] def boundedUniversalPromise (W S : ℕ → ℕ) :
    PromiseProblem (BoundedUniversalInput W S) where
  yes := {u | 2 / 3 ≤ Quantum.acceptProb (W u.inputLen)
    (Quantum.Universal.decodeCircuit (W u.inputLen) (S u.inputLen) u.circuitBits) u.input}
  no := {u | Quantum.acceptProb (W u.inputLen)
    (Quantum.Universal.decodeCircuit (W u.inputLen) (S u.inputLen) u.circuitBits) u.input ≤ 1 / 3}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => by dsimp at h1 h2; linarith

/-- **Bounded universal quantum circuit evaluation is in `PromiseBQP`**: for any monotone
polynomial-time resource bounds `(W, S)` with `n ≤ W n` and `0 < W n`, the bounded universal
circuit promise problem lies in `PromiseBQP`. -/
theorem boundedUniversalPromise_mem_PromiseBQP {W S : ℕ → ℕ}
    (hW_mono : Monotone W) (hS_mono : Monotone S)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hW_le : ∀ n, n ≤ W n) (hW_pos : ∀ n, 0 < W n) :
    boundedUniversalPromise W S ∈ PromiseBQP (BoundedUniversalInput.enc hW_mono hS_mono) := by
  refine ⟨UniformCircuitFamily.universalSim W S hW_pt hS_pt hW_le,
    fun u => ⟨fun hy => ?_, fun hn => ?_⟩⟩
  · rw [acceptProb_universalSim (hW_pos := hW_pos)]; exact hy
  · rw [acceptProb_universalSim (hW_pos := hW_pos)]; exact hn

end Cslib.Complexity
