/-
Copyright (c) 2026 Samuel Schlesinger, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Universal
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.Promise.BQP
public import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Circuit.Quantum.Counter
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Polynomial-time uniform universal quantum simulation

This module consumes `Cslib.Quantum.Universal` to construct polynomial-time uniform universal
quantum simulators over the native finite gate set `{H, NOT, CNOT, Toffoli}` (`GateCode`):

1. **Exact single-copy and `Q`-copy threshold / majority-amplified universal circuits**
   (`Cslib.Quantum.UniversalSim.singleCodes`, `thresholdCodes`, `amplifyCodes`), proving exact
   equivalence with `Quantum.acceptProb W (Universal.decodeCircuit W S bits) x` and `(8 / 9) ^ r`
   majority error reduction via `Universal.measureProb_parallel_codes_post`.
2. **Uniform `BQP` / `PromiseBQP` universal simulation**:
   * `Cslib.Complexity.UniformCircuitFamily.universalSim`;
   * `Cslib.Complexity.PromiseBQP_subset_PromiseQMA`;
   * `Cslib.Complexity.boundedUniversalPromise_mem_PromiseBQP` for monotone polynomial circuit
     size and width bounds `(W, S)` (using `Cslib.Complexity.PromiseBQP` from
     `CslibFrontier.Computability.Complexity.Classes.Promise.BQP`).

Coherent quantum-input universal simulation, non-uniform quantum advice interfaces (`BQP/qpoly`,
`QMA/qpoly`), and circuit upper bounds / gate-slot counting remain tracked in follow-up work for
`#15216`.

## Main definitions

* `Cslib.Quantum.UniversalSim.singleCodes`, `Cslib.Quantum.UniversalSim.thresholdCodes`,
  `Cslib.Quantum.UniversalSim.amplifyCodes`: universal simulator circuits with `Q`-copy support.
* `Cslib.Complexity.BoundedUniversalInput`, `Cslib.Complexity.boundedUniversalPromise`:
  bounded-size universal circuit inputs and promise problems over the native gate set.

## Main results

* `Cslib.Quantum.UniversalSim.acceptProb_singleCodes`,
  `Cslib.Quantum.UniversalSim.acceptProb_thresholdCodes`,
  `Cslib.Quantum.UniversalSim.one_sub_le_acceptProb_amplifyCodes`,
  `Cslib.Quantum.UniversalSim.acceptProb_amplifyCodes_le`: exact classical-input universal
  simulation and `(8 / 9) ^ r` majority-vote error reduction.
* `Cslib.Complexity.PromiseBQP_subset_PromiseQMA`,
  `Cslib.Complexity.boundedUniversalPromise_mem_PromiseBQP`: `PromiseBQP ⊆ PromiseQMA` and
  `PromiseBQP` membership of bounded universal quantum circuit evaluation.
-/

public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM

namespace UniversalSim

/-! ### 1. Wire layout and classical input preparation -/

/-- Start of the first simulation block after the `n`-bit input, `S * slotWidth W` witness bits,
and a 1-qubit buffer ensuring every block offset is strictly positive. -/
private def copyBase (n W S : ℕ) : ℕ :=
  n + S * Universal.slotWidth W + 1

/-- Start of the `W`-qubit data register of simulation copy `q`. -/
private def regOff (n W S q : ℕ) : ℕ :=
  copyBase n W S + q * (W + S + 5)

/-- Start of the `S`-qubit Hadamard ancilla register of simulation copy `q`. -/
private def hAncOff (n W S q : ℕ) : ℕ :=
  regOff n W S q + W

/-- Start of the `5`-qubit scratch block of simulation copy `q`. -/
private def sc0 (n W S q : ℕ) : ℕ :=
  hAncOff n W S q + S

/-- Total wires strictly preceding the threshold counter after `Q` parallel simulation blocks. -/
private def ctrBase (n W S Q : ℕ) : ℕ :=
  copyBase n W S + Q * (W + S + 5)

/-- Register width of the single-copy universal simulator. -/
def singleWidth (n W S : ℕ) : ℕ :=
  ctrBase n W S 1

/-- Register width of the `Q`-copy threshold universal simulator with threshold `t`. -/
def thresholdWidth (n W S Q t : ℕ) : ℕ :=
  ctrBase n W S Q + 1 + (Q + 1) * (t + 1)

/-- Register width of the `2 * r`-copy majority-amplified universal simulator. -/
def amplifyWidth (n W S r : ℕ) : ℕ :=
  thresholdWidth n W S (2 * r) r

/-- Answer qubit carrying the strict-majority outcome of `thresholdCodes`. -/
private def thresholdAnswer (n W S Q t : ℕ) : ℕ :=
  Counter.level (ctrBase n W S Q) (t + 1) Q t

/-- CNOT layer copying the `n` input bits `0 .. n - 1` into each simulation block `0 .. Q - 1`. -/
private def copyInCodes (n W S Q : ℕ) : List GateCode :=
  (List.range Q).flatMap fun q =>
    (List.range n).map fun i => ⟨false, regOff n W S q + i, [i]⟩

/-- Copy the input into `Q` disjoint blocks and run `Q` parallel universal circuit evaluators. -/
private def parallelSimCodes (n W S Q : ℕ) : List GateCode :=
  copyInCodes n W S Q ++
    (List.range Q).flatMap fun q =>
      Universal.codes n (regOff n W S q) (hAncOff n W S q) (sc0 n W S q) W S

/-- Single-copy universal simulator circuit. -/
def singleCodes (n W S : ℕ) : List GateCode :=
  parallelSimCodes n W S 1 ++ swapCodes (regOff n W S 0)

/-- `Q`-copy threshold universal simulator circuit accepting iff strictly more than `t` copies
accept. -/
def thresholdCodes (n W S Q t : ℕ) : List GateCode :=
  parallelSimCodes n W S Q ++
    Counter.codes (ctrBase n W S Q) (t + 1) (fun q => regOff n W S q) Q ++
    swapCodes (thresholdAnswer n W S Q t)

/-- `2 * r`-copy majority-amplified universal simulator circuit. -/
def amplifyCodes (n W S r : ℕ) : List GateCode :=
  thresholdCodes n W S (2 * r) r

private theorem ctrBase_lt_thresholdWidth {n W S Q t : ℕ} :
    ctrBase n W S Q < thresholdWidth n W S Q t := by
  simp only [thresholdWidth]
  omega

private theorem thresholdAnswer_lt_width {n W S Q t : ℕ} :
    thresholdAnswer n W S Q t < thresholdWidth n W S Q t := by
  simp only [thresholdAnswer, Counter.level, thresholdWidth]
  have hmul : Q * (t + 1) + t + 1 ≤ (Q + 1) * (t + 1) := by
    rw [Nat.add_mul, one_mul]
    omega
  omega

private theorem ctrBase_lt_thresholdAnswer {n W S Q t : ℕ} :
    ctrBase n W S Q < thresholdAnswer n W S Q t := by
  simp only [thresholdAnswer, Counter.level]
  omega

private theorem range_flatMap_codes_eq_finRange {witOff : ℕ} {regOff hAncOff sc0 : ℕ → ℕ}
    (W S Q : ℕ) :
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
private theorem parallelLayout {N n W S Q : ℕ} (hN : ctrBase n W S Q ≤ N) :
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
private theorem isClassical_copyInCodes {N n W S Q : ℕ} (hnW : n ≤ W)
    (hN : ctrBase n W S Q ≤ N) :
    IsClassical N (copyInCodes n W S Q) := by
  refine IsClassical.flatMap fun q hq => fun g hg => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hqQ : q < Q := List.mem_range.mp hq
  have hin : i < n := List.mem_range.mp hi
  have hmul : (q + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ hqQ
  rw [Nat.add_mul, one_mul] at hmul
  dsimp only [ctrBase, regOff, copyBase] at hN ⊢
  exact ⟨rfl, wellFormed_cnot (by omega) (by omega) (by omega)⟩

private theorem regOff_add_eq_inj {n W S q₁ q₂ i₁ i₂ : ℕ}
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
private theorem readBit_classicalRun_copyInCodes {N n W S Q : ℕ} (hnW : n ≤ W)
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
    rw [ite_eq_left ⟨q₀, hq₀, i₀, hi₀, rfl⟩, foldl_xor_range Q q₀ _ _ fun q _ hne => ?_]
    · simp [hq₀, hi₀]
    · refine Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false fun ⟨i, hi, h⟩ => ?_))
      exact hne (regOff_add_eq_inj (hi₀.trans_le hnW) (hi.trans_le hnW) h).1.symm
  · rw [ite_eq_right hp, foldl_xor_range Q Q _ _ fun q hq _ => ?_]
    · simp
    · exact Bool.and_eq_false_iff.mpr
        (Or.inl (decide_eq_false fun ⟨i, hi, h⟩ => hp ⟨q, hq, i, hi, h⟩))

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
  have hlen_cb : (x ++ bits).length ≤ copyBase n W S := by
    simp only [List.length_append, hx, copyBase]
    omega
  have hcb_N : copyBase n W S ≤ N := hN.trans' (Nat.le_add_right _ _)
  have hlen_xb : (x ++ bits).length ≤ N := hlen_cb.trans hcb_N
  have hnotin (p : ℕ) (hp : ∀ q < Q, ∀ i < n, p ≠ regOff n W S q + i) :
      readBit X p = readBit (inputState N (x ++ bits)) p := by
    rw [readBit_classicalRun_copyInCodes hnW hN, ite_eq_right]
    exact fun ⟨q, hq, i, hi, hpe⟩ => hp q hq i hi hpe
  have hnonreg (q : Fin Q) (a : ℕ) (ha_lo : W ≤ a) (ha_hi : a < W + S + 5) :
      readBit X (regOff n W S q.val + a) = false := by
    rw [hnotin _ fun q' _ i hi h => ?_, readBit_inputState_of_le]
    · simp only [regOff] at *; omega
    · by_cases hqq : q.val = q'
      · subst hqq; omega
      · exact block_disj hqq (by simpa only [regOff, Nat.add_assoc] using h) ha_hi (by omega)
  refine ⟨fun q => funext fun i => ?_, fun i hi => ?_,
    fun q j hj => by
      simpa only [hAncOff, Nat.add_assoc] using hnonreg q (W + j) (by omega) (by omega),
    fun q k hk => by
      simpa only [sc0, hAncOff, Nat.add_assoc] using hnonreg q (W + S + k) (by omega) (by omega),
    fun p hp => ?_⟩
  · rw [Function.comp_apply, ← readBit_fin X, blockEmb_apply_val, Nat.add_comm,
      ← readBit_fin (inputState W x)]
    by_cases hi_n : i.val < n
    · dsimp only [X]
      rw [readBit_classicalRun_copyInCodes hnW hN, ite_eq_left ⟨q.val, q.isLt, i.val, hi_n, rfl⟩]
      have hsub : regOff n W S q.val + i.val - copyBase n W S = q.val * (W + S + 5) + i.val := by
        simp only [regOff]; omega
      rw [hsub, Nat.add_comm (q.val * (W + S + 5)) i.val, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : i.val < W + S + 5),
        readBit_inputState_of_le (by simp only [regOff]; omega), Bool.false_xor]
      exact readBit_inputState_append_left (by omega) (by unfold copyBase at hcb_N; omega) i.isLt
    · rw [hnotin _ fun _ _ j hj h => by
          have := (regOff_add_eq_inj i.isLt (hj.trans_le hnW) h).2; omega,
        readBit_inputState_of_le (by simp only [regOff]; omega),
        readBit_inputState_of_le (by omega)]
  · rw [hnotin _ fun q _ j _ h => by simp only [regOff, copyBase] at h; omega,
      readBit_inputState hlen_xb, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    simp [hx]
  · rw [hnotin _ fun q hq i hi h => ?_, readBit_inputState_of_le]
    · simp only [ctrBase] at hp; omega
    · have : (q + 1) * (W + S + 5) ≤ Q * (W + S + 5) := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, one_mul] at this
      simp only [ctrBase, regOff] at hp h
      omega

private theorem wellFormed_parallelSimCodes {N n W S Q : ℕ} (hnW : n ≤ W)
    (hN : ctrBase n W S Q ≤ N) :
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

theorem wellFormed_thresholdCodes {n W S Q t : ℕ} (hnW : n ≤ W) :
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

theorem wellFormed_amplifyCodes {n W S r : ℕ} (hnW : n ≤ W) :
    ∀ g ∈ amplifyCodes n W S r, g.WellFormed (amplifyWidth n W S r) :=
  wellFormed_thresholdCodes hnW

/-! ### 2. Polynomial-time constructibility -/

private theorem computableInPolyTime_copyInCodes {γ : Type} {enc : γ ↪ List Bool}
    {n W S Q : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) :
    ComputableInPolyTime (fun c => copyInCodes (n c) (W c) (S c) (Q c)) enc
      (encList encGateCode) := by
  unfold copyInCodes regOff copyBase Universal.slotWidth
  fun_prop

private theorem computableInPolyTime_parallelSimCodes {γ : Type} {enc : γ ↪ List Bool}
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
    refine Universal.computableInPolyTime_codes (by polytime) ?_ ?_ ?_ (by polytime) (by polytime)
    all_goals simp only [sc0, hAncOff, regOff, copyBase, Universal.slotWidth]
    all_goals polytime
  polytime [parallelSimCodes]

theorem computableInPolyTime_singleCodes {γ : Type} {enc : γ ↪ List Bool}
    {n W S : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary) :
    ComputableInPolyTime (fun c => singleCodes (n c) (W c) (S c)) enc
      (encList encGateCode) := by
  have hpar := computableInPolyTime_parallelSimCodes hn hW hS (Q := fun _ => 1) (by polytime)
  polytime [singleCodes, swapCodes, swapWireCodes, regOff, copyBase, Universal.slotWidth]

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
  unfold thresholdCodes
  polytime

theorem computableInPolyTime_amplifyCodes {γ : Type} {enc : γ ↪ List Bool}
    {n W S r : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun c => amplifyCodes (n c) (W c) (S c) (r c)) enc
      (encList encGateCode) :=
  computableInPolyTime_thresholdCodes hn hW hS (by polytime) hr

/-! ### 3. Exact classical-input universal simulation and amplification -/

/-- **Exact single-copy universal simulation**: for any valid circuit encoding `bits` of width
`W ≥ max n 1` and gate-slot budget `S`, running `singleCodes n W S` on `x ++ bits` (`|x| = n`)
yields the exact acceptance probability of `decodeCircuit W S bits` on `x`. -/
theorem acceptProb_singleCodes {n W S : ℕ} (hW : 0 < W) (hnW : n ≤ W) {bits : List Bool}
    (hv : Universal.validCircuit W S bits = true) {x : List Bool} (hx : x.length = n) :
    Quantum.acceptProb (singleWidth n W S) (singleCodes n W S) (x ++ bits) =
      Quantum.acceptProb W (Universal.decodeCircuit W S bits) x := by
  set N := singleWidth n W S
  set X := classicalRun (copyInCodes n W S 1) (inputState N (x ++ bits))
  have hN_le : ctrBase n W S 1 ≤ N := le_rfl
  have hXprops := classicalRun_copyInCodes_inputState_props hnW hN_le hx
    (Universal.length_eq_of_validCircuit hv).le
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
  rw [acceptProb_singleCodes hW hnW (Universal.validCircuit_encodeCircuit hgs) hx,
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
    (hv : Universal.validCircuit W S bits = true) {x : List Bool} (hx : x.length = n) :
    Quantum.acceptProb (thresholdWidth n W S Q t) (thresholdCodes n W S Q t) (x ++ bits) =
      ∑ b : Fin Q → Bool with t < (Finset.univ.filter fun q => b q = true).card,
        ∏ q : Fin Q,
          if b q then Quantum.acceptProb W (Universal.decodeCircuit W S bits) x
          else 1 - Quantum.acceptProb W (Universal.decodeCircuit W S bits) x := by
  set N := thresholdWidth n W S Q t
  have hN_le : ctrBase n W S Q ≤ N := ctrBase_lt_thresholdWidth.le
  set X := classicalRun (copyInCodes n W S Q) (inputState N (x ++ bits))
  have hXprops := classicalRun_copyInCodes_inputState_props hnW hN_le hx
    (Universal.length_eq_of_validCircuit hv).le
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

/-- **Universal majority completeness amplification**: if `decodeCircuit W S bits` accepts `x` with
probability at least `2 / 3`, then `amplifyCodes n W S r` accepts `x ++ bits` with probability at
least `1 - (8 / 9) ^ r`. -/
theorem one_sub_le_acceptProb_amplifyCodes {n W S r : ℕ} (hW : 0 < W) (hnW : n ≤ W)
    {bits : List Bool} (hv : Universal.validCircuit W S bits = true)
    {x : List Bool} (hx : x.length = n)
    (hacc : 2 / 3 ≤ Quantum.acceptProb W (Universal.decodeCircuit W S bits) x) :
    1 - (8 / 9) ^ r ≤
      Quantum.acceptProb (amplifyWidth n W S r) (amplifyCodes n W S r) (x ++ bits) := by
  rw [amplifyWidth, amplifyCodes, acceptProb_thresholdCodes hW hnW hv hx]
  exact one_sub_le_sum_bernoulli_majority (acceptProb_le_one _ _ _) hacc r

/-- **Universal majority soundness amplification**: if `decodeCircuit W S bits` accepts `x` with
probability at most `1 / 3`, then `amplifyCodes n W S r` accepts `x ++ bits` with probability at
most `(8 / 9) ^ r`. -/
theorem acceptProb_amplifyCodes_le {n W S r : ℕ} (hW : 0 < W) (hnW : n ≤ W)
    {bits : List Bool} (hv : Universal.validCircuit W S bits = true)
    {x : List Bool} (hx : x.length = n)
    (hacc : Quantum.acceptProb W (Universal.decodeCircuit W S bits) x ≤ 1 / 3) :
    Quantum.acceptProb (amplifyWidth n W S r) (amplifyCodes n W S r) (x ++ bits) ≤
      (8 / 9) ^ r := by
  rw [amplifyWidth, amplifyCodes, acceptProb_thresholdCodes hW hnW hv hx]
  exact sum_bernoulli_majority_le (acceptProb_nonneg _ _ _) hacc r

end UniversalSim

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Quantum.UniversalSim Turing.MultiTapeTM

/-! ### 4. Uniform `PromiseBQP` universal simulation theorems -/

theorem PromiseBQP_subset_PromiseQMA {α : Type} (enc : α ↪ List Bool) :
    PromiseBQP enc ⊆ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc := by
  rintro Q hQ
  obtain ⟨F, hF⟩ := mem_PromiseBQP.mp hQ
  refine ⟨UniformVerifierFamily.ofCircuitFamily F, fun a => ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩⟩
  · refine ⟨ket default, norm_ket _, ?_⟩
    rw [UniformVerifierFamily.acceptProb_ofCircuitFamily, norm_ket, one_pow, one_mul]
    exact (hF a).1 ha
  · rw [UniformVerifierFamily.acceptProb_ofCircuitFamily, hψ, one_pow, one_mul]
    exact (hF a).2 ha

/-- Valid bounded-size circuit evaluation input for monotone resource bounds `(W, S)`. -/
structure BoundedUniversalInput (W S : ℕ → ℕ) where
  /-- Classical input bitstring. -/
  input : List Bool
  /-- Encoded `W input.length`-qubit quantum circuit of at most `S input.length` gate slots. -/
  circuitBits : List Bool
  /-- Circuit encoding validity invariant. -/
  valid : Quantum.Universal.validCircuit (W input.length) (S input.length) circuitBits = true

/-- Every valid `BoundedUniversalInput` has circuit encoding length
`S u.input.length * slotWidth (W u.input.length)`. -/
theorem BoundedUniversalInput.circuitBits_length {W S : ℕ → ℕ} (u : BoundedUniversalInput W S) :
    u.circuitBits.length = S u.input.length * Quantum.Universal.slotWidth (W u.input.length) :=
  Quantum.Universal.length_eq_of_validCircuit u.valid

/-- Total bitlength `n + S n * slotWidth (W n)` of a `BoundedUniversalInput W S` at input length
`n`. -/
private def boundedUniversalLen (W S : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + S n * Quantum.Universal.slotWidth (W n)

private theorem boundedUniversalLen_strictMono {W S : ℕ → ℕ} (hW : Monotone W) (hS : Monotone S) :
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
    have hlen :
        boundedUniversalLen W S u.input.length = boundedUniversalLen W S v.input.length := by
      simpa only [boundedUniversalLen, List.length_append, u.circuitBits_length,
        v.circuitBits_length] using congrArg List.length huv
    have hneq : u.input.length = v.input.length :=
      (boundedUniversalLen_strictMono hW hS).injective hlen
    have happ := List.append_inj huv hneq
    rcases u with ⟨xu, bu, hvu⟩
    rcases v with ⟨xv, bv, hvv⟩
    dsimp only at happ
    rcases happ with ⟨rfl, rfl⟩
    rfl

/-- Recover the original input length `n` from a total padded length
`m = boundedUniversalLen W S n` (defaulting to `0` if none exists). -/
private def recoverUniversalLen (W S : ℕ → ℕ) (m : ℕ) : ℕ :=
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
  polytime [recoverUniversalLen, boundedUniversalLen, Quantum.Universal.slotWidth]

/-- **Uniform universal `BQP` circuit family** for monotone resource bounds `(W, S)`: on total
encoded input length `m`, it recovers `n` when `m = n + S n * slotWidth (W n)` and runs
`UniversalSim.singleCodes n (W n) (S n)`. -/
def UniformCircuitFamily.universalSim (W S : ℕ → ℕ)
    (hW_pt : ComputableInPolyTime W encUnary encUnary)
    (hS_pt : ComputableInPolyTime S encUnary encUnary)
    (hW_le : ∀ n, n ≤ W n) : UniformCircuitFamily where
  width m := max m (singleWidth (recoverUniversalLen W S m) (W (recoverUniversalLen W S m))
    (S (recoverUniversalLen W S m)))
  gates m := singleCodes (recoverUniversalLen W S m) (W (recoverUniversalLen W S m))
    (S (recoverUniversalLen W S m))
  computableInPolyTime_width := by
    have hrec := computableInPolyTime_recoverUniversalLen hW_pt hS_pt
    polytime [singleWidth, ctrBase, copyBase, Quantum.Universal.slotWidth]
  computableInPolyTime_gates := by
    have hrec := computableInPolyTime_recoverUniversalLen hW_pt hS_pt
    exact computableInPolyTime_singleCodes hrec (by polytime) (by polytime)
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
    (hW_le : ∀ n, n ≤ W n) (u : BoundedUniversalInput W S) (hW_pos : 0 < W u.input.length) :
    (UniformCircuitFamily.universalSim W S hW_pt hS_pt hW_le).acceptProb
        (BoundedUniversalInput.enc hW_mono hS_mono u) =
      Quantum.acceptProb (W u.input.length)
        (Quantum.Universal.decodeCircuit (W u.input.length) (S u.input.length) u.circuitBits)
        u.input := by
  have henc : BoundedUniversalInput.enc hW_mono hS_mono u = u.input ++ u.circuitBits := rfl
  have hlen : (BoundedUniversalInput.enc hW_mono hS_mono u).length =
      boundedUniversalLen W S u.input.length := by
    rw [henc, List.length_append, u.circuitBits_length]
    rfl
  have hrec : recoverUniversalLen W S (BoundedUniversalInput.enc hW_mono hS_mono u).length =
      u.input.length := by
    rw [hlen]
    exact recoverUniversalLen_eq hW_mono hS_mono u.input.length
  have hw_le : singleWidth u.input.length (W u.input.length) (S u.input.length) ≤
      max (BoundedUniversalInput.enc hW_mono hS_mono u).length
        (singleWidth u.input.length (W u.input.length) (S u.input.length)) :=
    le_max_right _ _
  have hw_pos : 0 < singleWidth u.input.length (W u.input.length) (S u.input.length) := by
    simp only [singleWidth, ctrBase, copyBase]; omega
  unfold UniformCircuitFamily.acceptProb
  dsimp only [UniformCircuitFamily.universalSim]
  rw [hrec]
  have hres := (acceptProb_of_width_le hw_pos hw_le
    (wellFormed_singleCodes (hW_le u.input.length))
    (u.input ++ u.circuitBits)).trans (acceptProb_singleCodes hW_pos
    (hW_le u.input.length) u.valid rfl)
  simpa only [henc] using hres

/-- **Bounded universal quantum circuit promise problem** for resource bounds `(W, S)`. -/
@[expose] def boundedUniversalPromise (W S : ℕ → ℕ) :
    PromiseProblem (BoundedUniversalInput W S) where
  yes := {u | 2 / 3 ≤ Quantum.acceptProb (W u.input.length)
    (Quantum.Universal.decodeCircuit (W u.input.length) (S u.input.length) u.circuitBits)
    u.input}
  no := {u | Quantum.acceptProb (W u.input.length)
    (Quantum.Universal.decodeCircuit (W u.input.length) (S u.input.length) u.circuitBits)
    u.input ≤ 1 / 3}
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
  refine mem_PromiseBQP.mpr ⟨UniformCircuitFamily.universalSim W S hW_pt hS_pt hW_le,
    fun u => ⟨fun hy => ?_, fun hn => ?_⟩⟩
  · rw [acceptProb_universalSim (hW_pos := hW_pos _)]
    exact hy
  · rw [acceptProb_universalSim (hW_pos := hW_pos _)]
    exact hn

end Cslib.Complexity
