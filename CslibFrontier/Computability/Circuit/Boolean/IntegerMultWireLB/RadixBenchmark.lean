/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntegerMultWireLB.RadixConstruction
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tightness benchmark: radix-`R` shifting circuits for `SHIFT_n^{one-hot}`

This module proves functional correctness of the explicit depth-`(d + 1)` radix-`R` arbitrary-gate
shifting circuit `buildRadixCircuit` and derives Proposition 5.1 (cf. Pippenger and Valiant
(1976)): for all `n ≥ 2` and `d ≥ 2`, setting `R = ⌈n ^ (1 / d)⌉₊`, there exists a depth-`(d + 1)`
arbitrary-gate circuit computing `SHIFT_n^{one-hot}` with strictly fewer than
`(2 * d * R + 3 * d * Nat.clog 2 R + 3) * n` wires.

## Main results

* `Cslib.Circuits.Boolean.IntegerMultWireLB.buildRadixCircuit_evalM_vnz`: layer-1 non-zero
  detector gate characterization.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.buildRadixCircuit_evalM_selWire`,
  `Cslib.Circuits.Boolean.IntegerMultWireLB.buildRadixCircuit_evalDigit`: layer-1 base-`R` digit
  decoding via `Cslib.BitString.equivFin`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.buildRadixCircuit_evalM_stageGate`: stage-`r` partial
  shift invariant `s % R ^ (r + 1)`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.buildRadixCircuit_computes`: functional correctness of
  `buildRadixCircuit` on `SHIFT_n^{one-hot}`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.exists_radix_oneHotShift_circuit`: Proposition 5.1,
  depth-`(d + 1)` radix-`R` upper bound matching the superlinear wire lower bound up to depth shift.
-/

public section

namespace Cslib.Circuits.Boolean.IntegerMultWireLB

open Finset Cslib

/-! ## Radix-`R` Shift Composition and Functional Correctness -/

/-- Single radix-`R` shift composition step: shifting an already `prev`-shifted signal by
`dig * step` produces the `(prev + dig * step)`-shifted signal. -/
private theorem radix_shift_step_eq {n R dig step prev target : ℕ}
    (a : BitString n) (evalPrev : Fin (radixM n) → Bool) (k : Fin (radixM n))
    (hdig : dig < R) (hrec : target = prev + dig * step)
    (heval : ∀ k' : Fin (radixM n),
      evalPrev k' =
        if h : prev ≤ k'.val ∧ k'.val < prev + n then a ⟨k'.val - prev, by omega⟩ else false) :
    (if _hok : dig < R ∧ dig * step ≤ k.val then
        evalPrev ⟨k.val - dig * step, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      else false) =
    if h : target ≤ k.val ∧ k.val < target + n then a ⟨k.val - target, by omega⟩ else false := by
  by_cases hstep : dig * step ≤ k.val
  · have hok : dig < R ∧ dig * step ≤ k.val := ⟨hdig, hstep⟩
    rw [dite_eq_left hok, heval]
    have hiff : (prev ≤ k.val - dig * step ∧ k.val - dig * step < prev + n) ↔
        (target ≤ k.val ∧ k.val < target + n) := by omega
    by_cases hc : target ≤ k.val ∧ k.val < target + n
    · rw [dite_eq_left (hiff.mpr hc), dite_eq_left hc]
      congr 1
      exact Fin.ext (by dsimp only []; omega)
    · rw [dite_eq_right (fun h => hc (hiff.mp h)), dite_eq_right (fun h => hc h)]
  · have hnok : ¬ (dig < R ∧ dig * step ≤ k.val) := by omega
    have hnc : ¬ (target ≤ k.val ∧ k.val < target + n) := by omega
    rw [dite_eq_right (fun h => hnok h), dite_eq_right (fun h => hnc h)]

/-- The layer-1 non-zero detector gate `radixVnz` outputs `true` iff `b` has a `true` bit. -/
theorem buildRadixCircuit_evalM_vnz (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (a b : BitString n) :
    (buildRadixCircuit n d R t hn hd).evalM a b (radixVnz n d t) =
      decide (∃ s : Fin n, b s = true) := by
  rw [ArbCircuit.evalM_def]
  dsimp only [buildRadixCircuit]
  unfold radixGateM
  have h1 : (radixVnz n d t).val < radixL1 d t := by dsimp only [radixVnz, radixL1]; omega
  have h2 : ¬ (radixVnz n d t).val < d * t := by dsimp only [radixVnz]; omega
  simp only [h1, h2, ↓reduceDIte, ↓reduceIte]

/-- On one-hot shift `Pi.single s true`, layer-1 selector gate `(r, b)` outputs bit `b` of
the `r`-th base-`R` digit `(s / R ^ r) % R`. -/
theorem buildRadixCircuit_evalM_selWire (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (a : BitString n) (s : Fin n) (r : ℕ) (hr : r < d) (b : Fin t) :
    (buildRadixCircuit n d R t hn hd).evalM a (Pi.single s true) (radixSelWire n d t r hr b) =
      ((s.val / R ^ r) % R).testBit b.val := by
  rw [ArbCircuit.evalM_def]
  dsimp only [buildRadixCircuit]
  unfold radixGateM
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hlt1 : (radixSelWire n d t r hr b).val < d * t := by
    dsimp only [radixSelWire]; have := b.isLt; nlinarith
  have hlt2 : (radixSelWire n d t r hr b).val < radixL1 d t := by
    dsimp only [radixL1]; omega
  simp only [hlt2, hlt1, ↓reduceDIte, ↓reduceIte]
  have hdiv : (radixSelWire n d t r hr b).val / t = r := by
    dsimp only [radixSelWire]
    rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt b.isLt, add_zero]
  have hmod : (radixSelWire n d t r hr b).val % t = b.val := by
    dsimp only [radixSelWire]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  rw [hdiv, hmod]
  cases hbit : ((s.val / R ^ r) % R).testBit b.val
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro s' hs'
    have heq : s' = s := by
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at hs'
      exact Bool.false_ne_true hs'
    subst heq
    simp [hbit]
  · simp only [decide_eq_true_eq]
    exact ⟨s, by simp [Pi.single_eq_same], hbit⟩

/-- On one-hot shift `Pi.single s true`, the `t` layer-1 selector wires for stage `r` decode via
`BitString.equivFin` to the `r`-th base-`R` digit `(s / R ^ r) % R`. -/
theorem buildRadixCircuit_evalDigit (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hR : 2 ≤ R) (hRt : R ≤ 2 ^ t) (a : BitString n) (s : Fin n) (r : ℕ) (hr : r < d) :
    (BitString.equivFin t (fun b : Fin t =>
      (buildRadixCircuit n d R t hn hd).evalM a (Pi.single s true)
        (radixSelWire n d t r hr b)) : ℕ) = (s.val / R ^ r) % R := by
  have hfn : (fun b : Fin t =>
      (buildRadixCircuit n d R t hn hd).evalM a (Pi.single s true)
        (radixSelWire n d t r hr b)) =
      (fun b : Fin t => ((s.val / R ^ r) % R).testBit b.val) := by
    funext b
    exact buildRadixCircuit_evalM_selWire n d R t hn hd a s r hr b
  rw [hfn]
  exact val_equivFin_testBit_eq (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hRt)

/-- Stage-`r` invariant on one-hot shift `Pi.single s true`: internal gate `(r, k)` computes
the `a`-vector shifted by the partial residue `s % R ^ (r + 1)`. -/
theorem buildRadixCircuit_evalM_stageGate (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hR : 2 ≤ R) (hRt : R ≤ 2 ^ t) (a : BitString n) (s : Fin n)
    (r : ℕ) (hr : r < d - 1) (k : Fin (radixM n)) :
    (buildRadixCircuit n d R t hn hd).evalM a (Pi.single s true) (radixStageGate n d t r hr k) =
      if h : s.val % R ^ (r + 1) ≤ k.val ∧ k.val < s.val % R ^ (r + 1) + n then
        a ⟨k.val - s.val % R ^ (r + 1), by omega⟩
      else false := by
  let C := buildRadixCircuit n d R t hn hd
  have hMpos : 0 < radixM n := by dsimp only [radixM]; omega
  induction r generalizing k with
  | zero =>
    rw [ArbCircuit.evalM_def]
    dsimp only [C, buildRadixCircuit]
    conv_lhs => unfold radixGateM
    have hnot1 : ¬ (radixStageGate n d t 0 hr k).val < radixL1 d t := by
      dsimp only [radixStageGate]; omega
    have hidx : (radixStageGate n d t 0 hr k).val - radixL1 d t = k.val := by
      dsimp only [radixStageGate]; omega
    have hdiv0 : ((radixStageGate n d t 0 hr k).val - radixL1 d t) / radixM n = 0 := by
      rw [hidx, Nat.div_eq_of_lt k.isLt]
    have hmod0 : ((radixStageGate n d t 0 hr k).val - radixL1 d t) % radixM n = k.val := by
      rw [hidx, Nat.mod_eq_of_lt k.isLt]
    simp only [hnot1, ↓reduceDIte, hdiv0, hmod0]
    have hd0 : (BitString.equivFin t (fun b : Fin t =>
        C.evalM a (Pi.single s true) (radixSelWire n d t 0 (by omega) b)) : ℕ) = s.val % R := by
      simpa using buildRadixCircuit_evalDigit n d R t hn hd hR hRt a s 0 (by omega)
    change (if hok : (BitString.equivFin t (fun b : Fin t =>
        C.evalM a (Pi.single s true) (radixSelWire n d t 0 (by omega) b)) : ℕ) < R ∧
        (BitString.equivFin t (fun b : Fin t =>
          C.evalM a (Pi.single s true) (radixSelWire n d t 0 (by omega) b)) : ℕ) ≤ k.val ∧
        k.val - (BitString.equivFin t (fun b : Fin t =>
          C.evalM a (Pi.single s true) (radixSelWire n d t 0 (by omega) b)) : ℕ) < n then
        a ⟨k.val - (BitString.equivFin t (fun b : Fin t =>
          C.evalM a (Pi.single s true) (radixSelWire n d t 0 (by omega) b)) : ℕ), hok.right.right⟩
      else false) = _
    simp only [hd0, zero_add, pow_one]
    have hltR : s.val % R < R := Nat.mod_lt _ (by omega)
    by_cases hc : s.val % R ≤ k.val ∧ k.val < s.val % R + n
    · have hc' : s.val % R < R ∧ s.val % R ≤ k.val ∧ k.val - s.val % R < n := by omega
      rw [dite_eq_left hc', dite_eq_left hc]
    · have hc' : ¬ (s.val % R < R ∧ s.val % R ≤ k.val ∧ k.val - s.val % R < n) := by omega
      rw [dite_eq_right (fun h => hc' h), dite_eq_right (fun h => hc h)]
  | succ r ih =>
    rw [ArbCircuit.evalM_def]
    dsimp only [C, buildRadixCircuit]
    conv_lhs => unfold radixGateM
    have hnot1 : ¬ (radixStageGate n d t (r + 1) hr k).val < radixL1 d t := by
      dsimp only [radixStageGate]; omega
    have hidx : (radixStageGate n d t (r + 1) hr k).val - radixL1 d t =
        (r + 1) * radixM n + k.val := by
      dsimp only [radixStageGate]; omega
    have hdiv : ((radixStageGate n d t (r + 1) hr k).val - radixL1 d t) / radixM n = r + 1 := by
      rw [hidx, Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod : ((radixStageGate n d t (r + 1) hr k).val - radixL1 d t) % radixM n = k.val := by
      rw [hidx, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    simp only [hnot1, ↓reduceDIte, hdiv, hmod, Nat.add_sub_cancel]
    have hdr : (BitString.equivFin t (fun b : Fin t =>
        C.evalM a (Pi.single s true) (radixSelWire n d t (r + 1) (by omega) b)) : ℕ) =
        (s.val / R ^ (r + 1)) % R :=
      buildRadixCircuit_evalDigit n d R t hn hd hR hRt a s (r + 1) (by omega)
    change (if hok : (BitString.equivFin t (fun b : Fin t =>
        C.evalM a (Pi.single s true) (radixSelWire n d t (r + 1) (by omega) b)) : ℕ) < R ∧
        (BitString.equivFin t (fun b : Fin t =>
          C.evalM a (Pi.single s true) (radixSelWire n d t (r + 1) (by omega) b)) : ℕ) *
          R ^ (r + 1) ≤ k.val then
        C.evalM a (Pi.single s true) (radixStageGate n d t r (by omega)
          ⟨k.val - (BitString.equivFin t (fun b : Fin t =>
            C.evalM a (Pi.single s true) (radixSelWire n d t (r + 1) (by omega) b)) : ℕ) *
            R ^ (r + 1), by omega⟩)
      else false) = _
    simp only [hdr]
    exact radix_shift_step_eq a
      (fun k' => C.evalM a (Pi.single s true) (radixStageGate n d t r (by omega) k'))
      k (Nat.mod_lt _ (by omega)) (mod_pow_succ_eq s.val R (r + 1) (by omega)) (ih (by omega))

/-- Functional correctness: whenever `2 ≤ R ≤ 2 ^ t` and `n ≤ R ^ d`, the radix-`R` shifting
circuit `buildRadixCircuit` computes `SHIFT_n^{one-hot}`. -/
theorem buildRadixCircuit_computes (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (hR : 2 ≤ R)
    (hRt : R ≤ 2 ^ t) (hnRd : n ≤ R ^ d) :
    (buildRadixCircuit n d R t hn hd).ComputesOneHotShift := by
  let C := buildRadixCircuit n d R t hn hd
  refine ⟨le_rfl, ?_, ?_⟩
  · intro a j
    have hvnz : C.evalM a (fun _ => false) (radixVnz n d t) = false := by
      rw [buildRadixCircuit_evalM_vnz]
      simp
    unfold ArbCircuit.evalY
    dsimp only [C, buildRadixCircuit]
    unfold radixGateY
    change (if C.evalM a (fun _ => false) (radixVnz n d t) = false then false else _) = false
    rw [hvnz]
    rfl
  · intro a s j
    have hvnz : C.evalM a (Pi.single s true) (radixVnz n d t) = true := by
      rw [buildRadixCircuit_evalM_vnz]
      simp only [decide_eq_true_eq]
      exact ⟨s, by simp [Pi.single_eq_same]⟩
    unfold ArbCircuit.evalY
    dsimp only [C, buildRadixCircuit]
    conv_lhs => unfold radixGateY
    change (if C.evalM a (Pi.single s true) (radixVnz n d t) = false then false
      else
        if hok : (BitString.equivFin t (fun b : Fin t =>
            C.evalM a (Pi.single s true) (radixSelWire n d t (d - 1) (by omega) b)) : ℕ) < R ∧
            (BitString.equivFin t (fun b : Fin t =>
              C.evalM a (Pi.single s true) (radixSelWire n d t (d - 1) (by omega) b)) : ℕ) *
              R ^ (d - 1) ≤ j.val
        then C.evalM a (Pi.single s true) (radixStageGate n d t (d - 2) (by omega)
          ⟨j.val - (BitString.equivFin t (fun b : Fin t =>
            C.evalM a (Pi.single s true) (radixSelWire n d t (d - 1) (by omega) b)) : ℕ) *
            R ^ (d - 1), by dsimp only [radixM]; omega⟩)
        else false) = _
    rw [hvnz]
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hdlast : (BitString.equivFin t (fun b : Fin t =>
        C.evalM a (Pi.single s true) (radixSelWire n d t (d - 1) (by omega) b)) : ℕ) =
        (s.val / R ^ (d - 1)) % R :=
      buildRadixCircuit_evalDigit n d R t hn hd hR hRt a s (d - 1) (by omega)
    simp only [hdlast]
    have hpow_eq : R ^ (d - 2 + 1) = R ^ (d - 1) := by congr 1; omega
    have hrec : s.val = s.val % R ^ (d - 2 + 1) + ((s.val / R ^ (d - 1)) % R) * R ^ (d - 1) := by
      have h1 := mod_pow_succ_eq s.val R (d - 1) (by omega)
      have h2 : d - 1 + 1 = d := by omega
      rw [h2, Nat.mod_eq_of_lt (lt_of_lt_of_le s.isLt hnRd)] at h1
      rw [hpow_eq]
      exact h1
    exact radix_shift_step_eq a
      (fun j' => C.evalM a (Pi.single s true) (radixStageGate n d t (d - 2) (by omega) j'))
      j (Nat.mod_lt _ (by omega)) hrec
      (buildRadixCircuit_evalM_stageGate n d R t hn hd hR hRt a s (d - 2) (by omega))

/-! ## Proposition 5.1: Radix-`R` Shifting Upper Bound -/

/-- Proposition 5.1 (tightness benchmark, cf. Pippenger and Valiant (1976)): for every `n ≥ 2` and
`d ≥ 2`, setting `R = ⌈n ^ (1 / d)⌉₊`, there exists a depth-`(d + 1)` arbitrary-gate circuit
computing `SHIFT_n^{one-hot}` with strictly fewer than
`(2 * d * R + 3 * d * Nat.clog 2 R + 3) * n` wires. -/
theorem exists_radix_oneHotShift_circuit
    {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    let R : ℕ := ⌈(n : ℝ) ^ ((1 : ℝ) / d)⌉₊
    ∃ C : ArbCircuit n (2 * n - 1),
      C.depth ≤ d + 1 ∧
      C.ComputesOneHotShift ∧
      C.wireCount < (2 * d * R + 3 * d * Nat.clog 2 R + 3) * n := by
  intro R
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have h1lt : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / d) := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact Real.one_lt_rpow hn1 (by positivity)
  have hR2 : 2 ≤ R := by
    have h1 : (1 : ℝ) < (R : ℝ) := lt_of_lt_of_le h1lt (Nat.le_ceil _)
    have : 1 < R := by exact_mod_cast h1
    omega
  have hRt : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by norm_num) R
  have hnRd : n ≤ R ^ d := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) / d) ≤ (R : ℝ) := Nat.le_ceil _
    have hpow : ((n : ℝ) ^ ((1 : ℝ) / d)) ^ d ≤ (R : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) h1 d
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / d)) d,
        ← Real.rpow_mul (le_of_lt hn_pos)] at hpow
    have hexp : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp
    rw [hexp, Real.rpow_one] at hpow
    exact_mod_cast hpow
  refine ⟨buildRadixCircuit n d R (Nat.clog 2 R) hn hd,
    buildRadixCircuit_depth_le n d R (Nat.clog 2 R) hn hd,
    buildRadixCircuit_computes n d R (Nat.clog 2 R) hn hd hR2 hRt hnRd,
    buildRadixCircuit_wireCount_lt n d R (Nat.clog 2 R) hn hd⟩

end Cslib.Circuits.Boolean.IntegerMultWireLB
