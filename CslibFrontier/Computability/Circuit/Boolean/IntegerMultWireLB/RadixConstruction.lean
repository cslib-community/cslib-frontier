/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntegerMultWireLB.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radix-`R` shifting circuit construction, depth, and wire count

This module constructs the explicit depth-`(d + 1)` radix-`R` arbitrary-gate shifting circuit
`buildRadixCircuit` achieving the tightness benchmark of Pippenger and Valiant (1976), and proves
its depth bound (`depth ≤ d + 1`) and total wire-count upper bound
(`wireCount < (2 * d * R + 3 * d * t + 3) * n`).

## Main definitions

* `Cslib.Circuits.Boolean.IntegerMultWireLB.radixM`,
  `Cslib.Circuits.Boolean.IntegerMultWireLB.radixL1`,
  `Cslib.Circuits.Boolean.IntegerMultWireLB.radixN`: dimensions of the radix-`R` circuit.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.radixSelWire`,
  `Cslib.Circuits.Boolean.IntegerMultWireLB.radixSelSet`,
  `Cslib.Circuits.Boolean.IntegerMultWireLB.radixVnz`,
  `Cslib.Circuits.Boolean.IntegerMultWireLB.radixStageGate`: layer-1 digit-encoding wires,
  non-zero detector gate, and stage-`r` partial-shift gates.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.buildRadixCircuit`: explicit `ArbCircuit n (2 * n - 1)`
  implementing `d` sequential base-`R` shifting stages controlled by `d * t + 1` layer-1 gates.

## Main results

* `Cslib.Circuits.Boolean.IntegerMultWireLB.mod_pow_succ_eq`: base-`R` partial-shift recurrence.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.val_equivFin_testBit_eq`: binary reconstruction of an
  integer `< 2 ^ t` from its first `t` bits via `Cslib.BitString.equivFin`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.buildRadixCircuit_depth_le`:
  `(buildRadixCircuit n d R t hn hd).depth ≤ d + 1`.
* `Cslib.Circuits.Boolean.IntegerMultWireLB.buildRadixCircuit_wireCount_lt`:
  `(buildRadixCircuit n d R t hn hd).wireCount < (2 * d * R + 3 * d * t + 3) * n`.
-/

public section

namespace Cslib.Circuits.Boolean.IntegerMultWireLB

open Finset Cslib

/-! ## Base-`R` and Binary Reconstruction Helpers -/

/-- Base-`R` partial-shift recurrence for `R ≥ 1`:
`s % R ^ (r + 1) = s % R ^ r + ((s / R ^ r) % R) * R ^ r`. -/
theorem mod_pow_succ_eq (s R r : ℕ) (hR : 1 ≤ R) :
    s % R ^ (r + 1) = s % R ^ r + ((s / R ^ r) % R) * R ^ r := by
  have hRr_pos : 0 < R ^ r := Nat.pow_pos (by omega)
  have hR_pos : 0 < R := by omega
  set q := s / R ^ r
  set rem := s % R ^ r
  have hrem_lt : rem < R ^ r := Nat.mod_lt s hRr_pos
  have hb_lt : q % R < R := Nat.mod_lt q hR_pos
  have h1 : R ^ r * q + rem = s := Nat.div_add_mod s (R ^ r)
  have h2 : R * (q / R) + q % R = q := Nat.div_add_mod q R
  have hs_eq : (rem + q % R * R ^ r) + (q / R) * R ^ (r + 1) = s := by
    rw [pow_succ]
    calc (rem + q % R * R ^ r) + q / R * (R ^ r * R)
        = R ^ r * (R * (q / R) + q % R) + rem := by ring
      _ = R ^ r * q + rem := by rw [h2]
      _ = s := h1
  have hlt : rem + q % R * R ^ r < R ^ (r + 1) := by
    rw [pow_succ]
    have hmul : (q % R + 1) * R ^ r ≤ R * R ^ r := Nat.mul_le_mul_right _ hb_lt
    rw [Nat.add_mul, one_mul] at hmul
    nlinarith
  rw [← hs_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Binary reconstruction of an integer `< 2 ^ t` from its first `t` bits via canonical
`Cslib.BitString.equivFin`. -/
theorem val_equivFin_testBit_eq {x t : ℕ} (hx : x < 2 ^ t) :
    (BitString.equivFin t (fun b : Fin t => x.testBit b.val) : ℕ) = x := by
  induction t generalizing x with
  | zero =>
    have hlt := (BitString.equivFin 0 (fun b : Fin 0 => x.testBit b.val)).isLt
    simp only [pow_zero] at hx hlt
    omega
  | succ k ih =>
    rw [BitString.val_equivFin_succ]
    have hlow_lt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (by positivity)
    have hlow_bits : Fin.init (fun b : Fin (k + 1) => x.testBit b.val) =
        (fun b : Fin k => (x % 2 ^ k).testBit b.val) := by
      funext b
      simp only [Fin.init, Fin.val_castSucc, Nat.testBit_mod_two_pow, b.isLt, decide_true,
        Bool.true_and]
    rw [hlow_bits, ih hlow_lt]
    have hdiv_lt : x / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hx
    have hdm := Nat.div_add_mod x (2 ^ k)
    simp only [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
    cases hq : x / 2 ^ k with
    | zero =>
      rw [hq] at hdm
      simp only [Nat.zero_mod, Nat.zero_ne_one, decide_false, Bool.toNat_false, zero_mul, add_zero]
      omega
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0
      rw [hq] at hdm
      have h1 : decide (1 % 2 = 1) = true := rfl
      rw [h1]
      simp only [Bool.toNat_true, one_mul]
      omega

/-! ## Radix-`R` Circuit Components -/

/-- Number of outputs `2 * n - 1` of the `n`-bit one-hot shifting circuit. -/
abbrev radixM (n : ℕ) : ℕ := 2 * n - 1

/-- Number of layer-1 control gates `d * t + 1`: `t` binary digit wires for each of the `d`
base-`R` digits of `s`, plus one non-zero detector gate. -/
abbrev radixL1 (d t : ℕ) : ℕ := d * t + 1

/-- Total number of internal gates: `d * t + 1` layer-1 gates plus `d - 1` shifting stages of
width `2 * n - 1`. -/
abbrev radixN (n d t : ℕ) : ℕ := radixL1 d t + (d - 1) * radixM n

/-- Layer-1 internal gate encoding bit `b` of the `r`-th base-`R` digit of the shift `s`. -/
@[expose] def radixSelWire (n d t r : ℕ) (hr : r < d) (b : Fin t) : Fin (radixN n d t) :=
  ⟨r * t + b.val, by
    have hb : b.val < t := b.isLt
    have hmul : (r + 1) * t ≤ d * t := Nat.mul_le_mul_right t hr
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [radixN, radixL1]
    omega⟩

/-- Set of all `t` layer-1 digit wires for base-`R` stage `r`. -/
@[expose] def radixSelSet (n d t r : ℕ) (hr : r < d) : Finset (Fin (radixN n d t)) :=
  Finset.univ.image (radixSelWire n d t r hr)

/-- Layer-1 non-zero detector gate (`v_nz`), outputting `true` iff some `B`-input bit is `true`. -/
@[expose] def radixVnz (n d t : ℕ) : Fin (radixN n d t) :=
  ⟨d * t, by dsimp only [radixN, radixL1]; omega⟩

/-- Internal gate `(r, j)` in shifting stage `r < d - 1` at output position `j < 2 * n - 1`. -/
@[expose] def radixStageGate (n d t r : ℕ) (hr : r < d - 1) (j : Fin (radixM n)) :
    Fin (radixN n d t) :=
  ⟨radixL1 d t + r * radixM n + j.val, by
    have hj : j.val < radixM n := j.isLt
    have hmul : (r + 1) * radixM n ≤ (d - 1) * radixM n := Nat.mul_le_mul_right (radixM n) hr
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [radixN]
    omega⟩

/-- Direct `A`-input data wires feeding stage-`0` gate `(0, j)`:
`{j - c | c < R, 0 ≤ j - c < n}`. -/
@[expose] def radixDataA (n R j : ℕ) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin R)).filter (fun c => c.val ≤ j ∧ j - c.val < n)).attach.image
    (fun c => ⟨j - c.val.val, (Finset.mem_filter.mp c.property).right.right⟩)

/-- Previous-stage internal wires feeding stage-`(r + 1)` gate `(r + 1, j)` (or output gate `j` when
`r = d - 2`): `{stage(r, j - c * R ^ (r + 1)) | c < R, c * R ^ (r + 1) ≤ j}`. -/
@[expose] def radixPrevM (n d R t r : ℕ) (hr : r < d - 1) (j : ℕ) (hj : j < radixM n) :
    Finset (Fin (radixN n d t)) :=
  ((Finset.univ : Finset (Fin R)).filter (fun c => c.val * R ^ (r + 1) ≤ j)).attach.image
    (fun c => radixStageGate n d t r hr ⟨j - c.val.val * R ^ (r + 1), by omega⟩)

/-- Every internal gate past layer 1 has stage index `< d - 1`. -/
theorem radix_div_lt {n d t : ℕ} (v : Fin (radixN n d t)) (hge : ¬ v.val < radixL1 d t) :
    (v.val - radixL1 d t) / radixM n < d - 1 := by
  have hv := v.isLt
  have hbound : v.val - radixL1 d t < (d - 1) * radixM n := by dsimp only [radixN] at hv; omega
  have hcomm : (d - 1) * radixM n = radixM n * (d - 1) := Nat.mul_comm _ _
  exact Nat.div_lt_of_lt_mul (hcomm ▸ hbound)

/-- Incoming `A`-input wires for internal gate `v` of the radix-`R` shifting circuit. -/
@[expose] def radixInA (n d R t : ℕ) (v : Fin (radixN n d t)) : Finset (Fin n) :=
  if v.val < radixL1 d t then ∅
  else if (v.val - radixL1 d t) / radixM n = 0 then
    radixDataA n R ((v.val - radixL1 d t) % radixM n)
  else ∅

/-- Incoming `B`-input wires for internal gate `v` of the radix-`R` shifting circuit. -/
@[expose] def radixInB (n d t : ℕ) (v : Fin (radixN n d t)) : Finset (Fin n) :=
  if v.val < radixL1 d t then Finset.univ else ∅

/-- Incoming internal wires for internal gate `v` of the radix-`R` shifting circuit. -/
@[expose] def radixInM (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (v : Fin (radixN n d t)) :
    Finset (Fin (radixN n d t)) :=
  if h1 : v.val < radixL1 d t then ∅
  else
    let idx := v.val - radixL1 d t
    let r := idx / radixM n
    let j := idx % radixM n
    have hMpos : 0 < radixM n := by dsimp only [radixM]; omega
    have hj : j < radixM n := Nat.mod_lt idx hMpos
    have hr : r < d - 1 := radix_div_lt v h1
    if r = 0 then radixSelSet n d t 0 (by omega)
    else radixSelSet n d t r (by omega) ∪ radixPrevM n d R t (r - 1) (by omega) j hj

/-- Internal edges of the radix-`R` shifting circuit strictly respect the topological gate order. -/
theorem radixAcyclic (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∀ v u : Fin (radixN n d t), u ∈ radixInM n d R t hn hd v → u.val < v.val := by
  intro v u hu
  unfold radixInM at hu
  dsimp only [] at hu
  split_ifs at hu with h1 hr0
  · exact absurd hu (Finset.notMem_empty u)
  · rcases Finset.mem_image.mp hu with ⟨b, _, rfl⟩
    dsimp only [radixSelWire, radixL1] at h1 ⊢
    have hb := b.isLt
    have hbt : b.val < d * t := by
      have : 1 * t ≤ d * t := Nat.mul_le_mul_right t (by omega)
      omega
    omega
  · rcases Finset.mem_union.mp hu with hu1 | hu2
    · rcases Finset.mem_image.mp hu1 with ⟨b, _, rfl⟩
      have hr : (v.val - radixL1 d t) / radixM n < d - 1 := radix_div_lt v h1
      dsimp only [radixSelWire, radixL1] at h1 hr ⊢
      have hb := b.isLt
      have hmul : ((v.val - (d * t + 1)) / radixM n + 1) * t ≤ d * t :=
        Nat.mul_le_mul_right t (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      omega
    · rcases Finset.mem_image.mp hu2 with ⟨c, _, rfl⟩
      dsimp only [radixStageGate]
      have hMpos : 0 < radixM n := by dsimp only [radixM]; omega
      have hdm := Nat.div_add_mod (v.val - radixL1 d t) (radixM n)
      have hmod := Nat.mod_lt (v.val - radixL1 d t) hMpos
      have hr1 : 1 ≤ (v.val - radixL1 d t) / radixM n := Nat.pos_of_ne_zero hr0
      have hmul : ((v.val - radixL1 d t) / radixM n - 1) * radixM n + radixM n =
          (v.val - radixL1 d t) / radixM n * radixM n := by
        have : ((v.val - radixL1 d t) / radixM n - 1 + 1) * radixM n =
            (v.val - radixL1 d t) / radixM n * radixM n := by rw [Nat.sub_add_cancel hr1]
        rw [Nat.add_mul, one_mul] at this
        exact this
      have hcomm : radixM n * ((v.val - radixL1 d t) / radixM n) =
          (v.val - radixL1 d t) / radixM n * radixM n := Nat.mul_comm _ _
      omega

/-- Gate truth table for every internal gate of the radix-`R` shifting circuit. -/
@[expose] def radixGateM (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) (v : Fin (radixN n d t))
    (fA : radixInA n d R t v → Bool)
    (fB : radixInB n d t v → Bool)
    (fM : radixInM n d R t hn hd v → Bool) : Bool :=
  if h1 : v.val < radixL1 d t then
    if v.val < d * t then
      let r := v.val / t
      let b := v.val % t
      decide (∃ s : Fin n,
        fB ⟨s, by unfold radixInB; simp only [h1, ↓reduceIte]; exact Finset.mem_univ s⟩ = true ∧
        ((s.val / R ^ r) % R).testBit b = true)
    else
      decide (∃ s : Fin n,
        fB ⟨s, by unfold radixInB; simp only [h1, ↓reduceIte]; exact Finset.mem_univ s⟩ = true)
  else
    let idx := v.val - radixL1 d t
    let r := idx / radixM n
    let j := idx % radixM n
    have hMpos : 0 < radixM n := by dsimp only [radixM]; omega
    have hj : j < radixM n := Nat.mod_lt idx hMpos
    have hr : r < d - 1 := radix_div_lt v h1
    let dig : ℕ := (BitString.equivFin t (fun b : Fin t =>
      fM ⟨radixSelWire n d t r (by omega) b, by
        unfold radixInM
        simp only [h1, ↓reduceDIte]
        change radixSelWire n d t r (by omega) b ∈ if r = 0 then _ else _
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
        · simp only [hr0, ↓reduceIte]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)⟩) : ℕ)
    if hr0 : r = 0 then
      if hok : dig < R ∧ dig ≤ j ∧ j - dig < n then
        fA ⟨⟨j - dig, hok.right.right⟩, by
          unfold radixInA
          simp only [h1, ↓reduceIte]
          change (⟨j - dig, hok.right.right⟩ : Fin n) ∈ if r = 0 then radixDataA n R j else ∅
          simp only [hr0, ↓reduceIte]
          exact Finset.mem_image.mpr ⟨⟨⟨dig, hok.left⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok.right.left, hok.right.right⟩⟩,
            Finset.mem_attach _ _, rfl⟩⟩
      else false
    else
      if hok : dig < R ∧ dig * R ^ r ≤ j then
        let u := radixStageGate n d t (r - 1) (by omega) ⟨j - dig * R ^ r, by omega⟩
        fM ⟨u, by
          unfold radixInM
          simp only [h1, ↓reduceDIte]
          change u ∈ if r = 0 then _ else _
          simp only [hr0, ↓reduceIte]
          apply Finset.mem_union_right
          have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)
          refine Finset.mem_image.mpr ⟨⟨⟨dig, hok.left⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change dig * R ^ ((r - 1) + 1) ≤ j
              rw [hr_eq]
              exact hok.right⟩⟩,
            Finset.mem_attach _ _, ?_⟩
          apply Fin.ext
          dsimp only [u, radixStageGate]
          change radixL1 d t + (r - 1) * radixM n + (j - dig * R ^ ((r - 1) + 1)) =
            radixL1 d t + (r - 1) * radixM n + (j - dig * R ^ r)
          rw [hr_eq]⟩
      else false

/-- Incoming internal wires for output gate `j` of the radix-`R` shifting circuit. -/
abbrev radixInMY (n d R t : ℕ) (hd : 2 ≤ d) (j : Fin (radixM n)) :
    Finset (Fin (radixN n d t)) :=
  insert (radixVnz n d t)
    (radixSelSet n d t (d - 1) (by omega) ∪ radixPrevM n d R t (d - 2) (by omega) j.val j.isLt)

/-- Output gate truth table for the radix-`R` shifting circuit: outputs `false` when `radixVnz`
is `false`, and otherwise shifts stage `d - 2` by the top base-`R` digit `dig * R ^ (d - 1)`. -/
@[expose] def radixGateY (n d R t : ℕ) (hd : 2 ≤ d) (j : Fin (radixM n))
    (fM : radixInMY n d R t hd j → Bool) : Bool :=
  if fM ⟨radixVnz n d t, Finset.mem_insert_self _ _⟩ = false then false
  else
    let dig : ℕ := (BitString.equivFin t (fun b : Fin t =>
      fM ⟨radixSelWire n d t (d - 1) (by omega) b,
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩))⟩) : ℕ)
    if hok : dig < R ∧ dig * R ^ (d - 1) ≤ j.val then
      let u := radixStageGate n d t (d - 2) (by omega)
        ⟨j.val - dig * R ^ (d - 1), by have := j.isLt; omega⟩
      fM ⟨u, Finset.mem_insert_of_mem (Finset.mem_union_right _ (by
        have hr_eq : (d - 2) + 1 = d - 1 := by omega
        refine Finset.mem_image.mpr ⟨⟨⟨dig, hok.left⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change dig * R ^ ((d - 2) + 1) ≤ j.val
            rw [hr_eq]
            exact hok.right⟩⟩,
          Finset.mem_attach _ _, ?_⟩
        apply Fin.ext
        dsimp only [u, radixStageGate]
        rw [hr_eq]))⟩
    else false

/-- Explicit depth-`(d + 1)` radix-`R` arbitrary-gate shifting circuit computing `SHIFT_n^{one-hot}`
with `d * t + 1` layer-1 gates and `d - 1` internal shifting stages of width `2 * n - 1`. -/
abbrev buildRadixCircuit (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ArbCircuit n (2 * n - 1) where
  numInternal := radixN n d t
  inAM := radixInA n d R t
  inBM := radixInB n d t
  inMM := radixInM n d R t hn hd
  acyclic := radixAcyclic n d R t hn hd
  gateM := radixGateM n d R t hn hd
  inAY := fun _ => ∅
  inBY := fun _ => ∅
  inMY := radixInMY n d R t hd
  gateY := fun j _ _ fM => radixGateY n d R t hd j fM

/-! ## Depth and Wire-Count Bounds -/

/-- Every internal gate of `buildRadixCircuit` has input depth at most `1` on layer 1 and at most
`r + 2` in shifting stage `r`. -/
theorem buildRadixCircuit_inputDepth_le (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (v : Fin (radixN n d t)) :
    (buildRadixCircuit n d R t hn hd).inputDepth v ≤
      if v.val < radixL1 d t then 1 else (v.val - radixL1 d t) / radixM n + 2 := by
  let C := buildRadixCircuit n d R t hn hd
  change C.inputDepth v ≤ _
  have hMpos : 0 < radixM n := by dsimp only [radixM]; omega
  induction hk : v.val using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [ArbCircuit.inputDepth_def]
    by_cases h1 : v.val < radixL1 d t
    · have h1k : k < radixL1 d t := hk ▸ h1
      simp only [h1k, ↓reduceIte]
      have hM_empty : C.inMM v = ∅ := by
        change radixInM n d R t hn hd v = ∅
        unfold radixInM
        simp only [h1, ↓reduceDIte]
      rw [hM_empty, Finset.sup_empty, Nat.bot_eq_zero]
      split_ifs <;> omega
    · have h1k : ¬ k < radixL1 d t := hk ▸ h1
      simp only [h1k, ↓reduceIte]
      have hsup_le : (C.inMM v).sup (fun u =>
          if _h : u ∈ C.inMM v then
            let du := C.inputDepth u
            if du = 0 then 0 else du + 1
          else 0) ≤ (k - radixL1 d t) / radixM n + 2 := by
        apply Finset.sup_le
        intro u hu
        simp only [hu, ↓reduceDIte]
        have hlt := C.acyclic v u hu
        have huih := ih u.val (by omega) u rfl
        have hu' : u ∈ radixInM n d R t hn hd v := hu
        unfold radixInM at hu'
        simp only [h1, ↓reduceDIte] at hu'
        split_ifs at hu' with hr0
        · rcases Finset.mem_image.mp hu' with ⟨b, _, rfl⟩
          have hu1 : (radixSelWire n d t 0 (by omega) b).val < radixL1 d t := by
            dsimp only [radixSelWire, radixL1]; have := b.isLt; nlinarith
          simp only [hu1, ↓reduceIte] at huih
          have hle2 : 2 ≤ (k - radixL1 d t) / radixM n + 2 := Nat.le_add_left _ _
          split_ifs <;> omega
        · rcases Finset.mem_union.mp hu' with hu1 | hu2
          · rcases Finset.mem_image.mp hu1 with ⟨b, _, rfl⟩
            have hr_lt : (v.val - radixL1 d t) / radixM n < d - 1 := radix_div_lt v h1
            have huL1 : (radixSelWire n d t ((v.val - radixL1 d t) / radixM n) (by omega) b).val <
                radixL1 d t := by
              dsimp only [radixSelWire, radixL1]
              have hb := b.isLt
              have hr_lt' : (v.val - (d * t + 1)) / radixM n < d - 1 := hr_lt
              have hmul : ((v.val - (d * t + 1)) / radixM n + 1) * t ≤ d * t :=
                Nat.mul_le_mul_right t (by omega)
              rw [Nat.add_mul, one_mul] at hmul
              omega
            simp only [huL1, ↓reduceIte] at huih
            have hle2 : 2 ≤ (k - radixL1 d t) / radixM n + 2 := Nat.le_add_left _ _
            split_ifs <;> omega
          · rcases Finset.mem_image.mp hu2 with ⟨c, _, rfl⟩
            let r_v := (v.val - radixL1 d t) / radixM n
            let rem_v := (v.val - radixL1 d t) % radixM n - c.val.val * R ^ ((r_v - 1) + 1)
            let u0 : Fin (radixN n d t) :=
              radixStageGate n d t (r_v - 1) (by have := radix_div_lt v h1; omega)
                ⟨rem_v, by have := Nat.mod_lt (v.val - radixL1 d t) hMpos; omega⟩
            have hrem_lt : rem_v < radixM n := by
              have := Nat.mod_lt (v.val - radixL1 d t) hMpos; omega
            have hu_val : u0.val = radixL1 d t + (r_v - 1) * radixM n + rem_v := rfl
            have hu_not : ¬ u0.val < radixL1 d t := by rw [hu_val]; omega
            have hsub_val : u0.val - radixL1 d t = (r_v - 1) * radixM n + rem_v := by
              rw [hu_val]; omega
            have hdiv_u : (u0.val - radixL1 d t) / radixM n = r_v - 1 := by
              rw [hsub_val, Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hrem_lt, add_zero]
            have hdep_u : C.inputDepth u0 ≤ (r_v - 1) + 2 := by
              change C.inputDepth u0 ≤
                if u0.val < radixL1 d t then 1 else (u0.val - radixL1 d t) / radixM n + 2 at huih
              simp only [hu_not, ↓reduceIte, hdiv_u] at huih
              exact huih
            have hqv_eq : r_v = (k - radixL1 d t) / radixM n := by dsimp only [r_v]; rw [hk]
            have hqv_pos : 1 ≤ r_v := Nat.pos_of_ne_zero hr0
            change (if C.inputDepth u0 = 0 then 0 else C.inputDepth u0 + 1) ≤
              (k - radixL1 d t) / radixM n + 2
            split_ifs <;> omega
      have h1le : 1 ≤ (k - radixL1 d t) / radixM n + 2 := Nat.le_add_left 1 _
      split_ifs
      · exact max_le h1le hsup_le
      · exact hsup_le

/-- The radix-`R` shifting circuit has depth at most `d + 1`. -/
theorem buildRadixCircuit_depth_le (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (buildRadixCircuit n d R t hn hd).depth ≤ d + 1 := by
  set C := buildRadixCircuit n d R t hn hd
  unfold ArbCircuit.depth
  apply Finset.sup_le
  intro j _
  unfold ArbCircuit.outDepth
  have hsupY : (C.inMY j).sup (fun u =>
      let du := C.inputDepth u
      if du = 0 then 0 else du + 1) ≤ d + 1 := by
    apply Finset.sup_le
    intro u _
    have hui : C.inputDepth u ≤
        if u.val < radixL1 d t then 1 else (u.val - radixL1 d t) / radixM n + 2 :=
      buildRadixCircuit_inputDepth_le n d R t hn hd u
    have hu_le : C.inputDepth u ≤ d := by
      by_cases h1 : u.val < radixL1 d t
      · simp only [h1, ↓reduceIte] at hui; omega
      · simp only [h1, ↓reduceIte] at hui
        have hdiv : (u.val - radixL1 d t) / radixM n < d - 1 := radix_div_lt u h1
        omega
    dsimp only []
    split_ifs <;> omega
  dsimp only []
  split_ifs
  · exact max_le (by omega) hsupY
  · exact hsupY

private theorem card_attach_filter_image_le {β : Type*} [DecidableEq β]
    {R : ℕ} {p : Fin R → Prop} [DecidablePred p]
    (f : {c : Fin R // c ∈ (Finset.univ : Finset (Fin R)).filter p} → β) :
    (((Finset.univ : Finset (Fin R)).filter p).attach.image f).card ≤ R := by
  calc _ ≤ ((Finset.univ : Finset (Fin R)).filter p).attach.card := Finset.card_image_le
    _ = ((Finset.univ : Finset (Fin R)).filter p).card := Finset.card_attach
    _ ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_filter_le _ _
    _ = R := by simp

/-- Each stage-`0` gate receives at most `R` data wires from `A`. -/
theorem card_radixDataA_le (n R j : ℕ) : (radixDataA n R j).card ≤ R :=
  card_attach_filter_image_le _

/-- Each stage receives at most `t` digit-selector wires from layer 1. -/
theorem card_radixSelSet_le (n d t r : ℕ) (hr : r < d) : (radixSelSet n d t r hr).card ≤ t := by
  unfold radixSelSet
  calc _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
    _ = t := by simp

/-- Each stage-`(r + 1)` gate or output gate receives at most `R` data wires from stage `r`. -/
theorem card_radixPrevM_le (n d R t r : ℕ) (hr : r < d - 1) (j : ℕ) (hj : j < radixM n) :
    (radixPrevM n d R t r hr j hj).card ≤ R :=
  card_attach_filter_image_le _

/-- Per-gate fan-in bound on internal gates of `buildRadixCircuit`: at most `n` on layer 1 and
at most `R + t` on shifting stages. -/
theorem radix_internal_degree_le (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (v : Fin (radixN n d t)) :
    (radixInA n d R t v).card + (radixInB n d t v).card + (radixInM n d R t hn hd v).card ≤
      if v.val < radixL1 d t then n else R + t := by
  by_cases h1 : v.val < radixL1 d t
  · simp only [h1, ↓reduceIte]
    have hA : radixInA n d R t v = ∅ := by unfold radixInA; simp only [h1, ↓reduceIte]
    have hB : radixInB n d t v = Finset.univ := by unfold radixInB; simp only [h1, ↓reduceIte]
    have hM : radixInM n d R t hn hd v = ∅ := by unfold radixInM; simp only [h1, ↓reduceDIte]
    rw [hA, hB, hM]
    simp
  · simp only [h1, ↓reduceIte]
    have hB : radixInB n d t v = ∅ := by unfold radixInB; simp only [h1, ↓reduceIte]
    rw [hB, Finset.card_empty, add_zero]
    unfold radixInA radixInM
    simp only [h1, ↓reduceIte, ↓reduceDIte]
    by_cases hr0 : (v.val - radixL1 d t) / radixM n = 0
    · simp only [hr0, ↓reduceIte]
      have := card_radixDataA_le n R ((v.val - radixL1 d t) % radixM n)
      have := card_radixSelSet_le n d t 0 (by omega)
      omega
    · simp only [hr0, ↓reduceIte, Finset.card_empty, zero_add]
      have hr : (v.val - radixL1 d t) / radixM n < d - 1 := radix_div_lt v h1
      have hMpos : 0 < radixM n := by dsimp only [radixM]; omega
      have hj : (v.val - radixL1 d t) % radixM n < radixM n := Nat.mod_lt _ hMpos
      have hun := Finset.card_union_le
        (radixSelSet n d t ((v.val - radixL1 d t) / radixM n) (by omega))
        (radixPrevM n d R t ((v.val - radixL1 d t) / radixM n - 1) (by omega)
          ((v.val - radixL1 d t) % radixM n) hj)
      have := card_radixSelSet_le n d t ((v.val - radixL1 d t) / radixM n) (by omega)
      have := card_radixPrevM_le n d R t ((v.val - radixL1 d t) / radixM n - 1) (by omega)
        ((v.val - radixL1 d t) % radixM n) hj
      omega

/-- Total wire-count upper bound for the radix-`R` shifting circuit:
`wireCount < (2 * d * R + 3 * d * t + 3) * n`. -/
theorem buildRadixCircuit_wireCount_lt (n d R t : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (buildRadixCircuit n d R t hn hd).wireCount < (2 * d * R + 3 * d * t + 3) * n := by
  have hc1 : (Finset.univ.filter (fun v : Fin (radixN n d t) => v.val < radixL1 d t)).card =
      radixL1 d t := by
    trans (Finset.univ : Finset (Fin (radixL1 d t))).card
    · apply Finset.card_bij (fun (v : Fin (radixN n d t)) hv =>
        (⟨v.val, (Finset.mem_filter.mp hv).right⟩ : Fin (radixL1 d t)))
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ _ v₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro i _
        refine ⟨⟨i.val, by dsimp only [radixN]; omega⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · simp
  have hc2 : (Finset.univ.filter (fun v : Fin (radixN n d t) => ¬ v.val < radixL1 d t)).card =
      (d - 1) * radixM n := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (radixN n d t))))
      (p := fun v => v.val < radixL1 d t)
    rw [Finset.card_univ, Fintype.card_fin, hc1] at htot
    change radixL1 d t +
        (Finset.univ.filter (fun v : Fin (radixN n d t) => ¬ v.val < radixL1 d t)).card =
      radixL1 d t + (d - 1) * radixM n at htot
    omega
  have hM_sum : ∑ v : Fin (radixN n d t),
      ((radixInA n d R t v).card + (radixInB n d t v).card + (radixInM n d R t hn hd v).card) ≤
      radixL1 d t * n + (d - 1) * radixM n * (R + t) := by
    calc ∑ v : Fin (radixN n d t),
            ((radixInA n d R t v).card + (radixInB n d t v).card +
              (radixInM n d R t hn hd v).card)
        ≤ ∑ v : Fin (radixN n d t), (if v.val < radixL1 d t then n else R + t) :=
          Finset.sum_le_sum (fun v _ => radix_internal_degree_le n d R t hn hd v)
      _ = (Finset.univ.filter (fun v : Fin (radixN n d t) => v.val < radixL1 d t)).card * n +
          (Finset.univ.filter (fun v : Fin (radixN n d t) => ¬ v.val < radixL1 d t)).card *
            (R + t) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      _ = radixL1 d t * n + (d - 1) * radixM n * (R + t) := by rw [hc1, hc2]
  have hY_sum : ∑ j : Fin (radixM n), (radixInMY n d R t hd j).card ≤
      radixM n * (R + t + 1) := by
    calc ∑ j : Fin (radixM n), (radixInMY n d R t hd j).card
        ≤ ∑ _j : Fin (radixM n), (R + t + 1) := by
          apply Finset.sum_le_sum
          intro j _
          unfold radixInMY
          have hci := Finset.card_insert_le (radixVnz n d t)
            (radixSelSet n d t (d - 1) (by omega) ∪
              radixPrevM n d R t (d - 2) (by omega) j.val j.isLt)
          have hun := Finset.card_union_le
            (radixSelSet n d t (d - 1) (by omega))
            (radixPrevM n d R t (d - 2) (by omega) j.val j.isLt)
          have := card_radixSelSet_le n d t (d - 1) (by omega)
          have := card_radixPrevM_le n d R t (d - 2) (by omega) j.val j.isLt
          omega
      _ = radixM n * (R + t + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hW_eq : (buildRadixCircuit n d R t hn hd).wireCount =
      (∑ v : Fin (radixN n d t),
        ((radixInA n d R t v).card + (radixInB n d t v).card + (radixInM n d R t hn hd v).card)) +
      (∑ j : Fin (radixM n), (radixInMY n d R t hd j).card) := by
    unfold ArbCircuit.wireCount
    dsimp only [buildRadixCircuit, radixM]
    simp only [Finset.card_empty, zero_add]
  have hcomb : (d - 1) * radixM n * (R + t) + radixM n * (R + t + 1) =
      d * radixM n * (R + t) + radixM n := by
    have : (d - 1 + 1) * (radixM n * (R + t)) = d * (radixM n * (R + t)) := by
      rw [Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul, one_mul] at this
    nlinarith
  have hlt : radixL1 d t * n + d * radixM n * (R + t) + radixM n <
      (2 * d * R + 3 * d * t + 3) * n := by
    dsimp only [radixL1, radixM]
    have hMlt : 2 * n - 1 < 2 * n := by omega
    have hpos : 0 < d * (R + t) + 1 := by positivity
    have h1 : (2 * n - 1) * (d * (R + t) + 1) < (2 * n) * (d * (R + t) + 1) :=
      Nat.mul_lt_mul_of_pos_right hMlt hpos
    nlinarith
  omega

end Cslib.Circuits.Boolean.IntegerMultWireLB
