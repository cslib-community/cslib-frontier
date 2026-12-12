/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.BlockTiling
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Init
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Russians Edit-Distance Parameters, Instances, Memory Layout, and Width Certificates

Defines the Masek–Paterson Four-Russians parameter choices (`alphabetBits`, `blockSize`,
`tableSize`, `workspaceBound`, `subquadraticEditDistSteps`), finite-alphabet Word-RAM input
instances (`FinAlphabetInstance`, `FinAlphabetPair`), memory-layout addresses, `FitsWidth`
arithmetic bounds, packed substring codes (`blockWordCode`), and table invariants (`TablesLoaded`).

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.alphabetBits`, `blockSize`, `workspaceBound`,
  `subquadraticEditDistSteps`: Four-Russians parameters and instruction-count bound.
* `Cslib.Algorithms.WordRAM.EditDistance.FinAlphabetInstance`, `FinAlphabetPair`: Word-RAM
  instance representations, encodings, and logarithmic word-width certificates.
* `Cslib.Algorithms.WordRAM.EditDistance.blockWordCode`, `srcBlockCode`, `tgtBlockCode`,
  `TablesLoaded`: packed block-word encodings and table invariant.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.FinAlphabetInstance.FitsWidth.inputFits`,
  `fitsWidth_of_logWidth`, `inputAdmissible`: general finite-alphabet width admissibility.
* `Cslib.Algorithms.WordRAM.EditDistance.FinAlphabetPair.fitsWidth_of_fixedLogWidth`,
  `inputAdmissible_fixed`: fixed-alphabet `O(log (|x| + |y|))` width admissibility.
* `Cslib.Algorithms.WordRAM.EditDistance.tableSize_mul_sq_le`: core precomputation budget
  `S · t² ≤ m + n + 2 + 9σ²`.
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.BitString
open Cslib.WordRAM
open FourRussiansTiling

/-! ## Parameters and Finite-Alphabet Instances -/

/-- Bit width `⌊log₂(3σ)⌋ + 1` satisfying `3σ < 2 ^ alphabetBits σ`. -/
@[expose] def alphabetBits (σ : ℕ) : ℕ :=
  Nat.log 2 (3 * σ) + 1

/-- Masek–Paterson Four-Russians block size
`t = max 1 (⌊log₂(m + n + 2)⌋ / (4 · alphabetBits σ))`. -/
@[expose] def blockSize (σ m n : ℕ) : ℕ :=
  max 1 (Nat.log 2 (m + n + 2) / (4 * alphabetBits σ))

/-- Number of lookup-table entries `S = (3^t · σ^t)² = (3σ)^{2t}`. -/
@[expose] def tableSize (σ m n : ℕ) : ℕ :=
  let t := blockSize σ m n
  (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t)

/-- Memory address ceiling bounding all input cells, lookup tables, block arrays, and register
arithmetic values during execution of `fourRussiansEditDistProgram`. -/
@[expose] def workspaceBound (σ m n : ℕ) : ℕ :=
  8 * (m + n) + 18 * σ ^ 2 + 20

/-- Complete end-to-end Word-RAM instruction count bound (including table precomputation, block
packing, Four-Russians lookup sweep, remainder rows, final sum, and `halt`) for
`fourRussiansEditDistProgram` on alphabet `Fin σ` and string lengths `m, n`. -/
@[expose] def subquadraticEditDistSteps (σ m n : ℕ) : ℕ :=
  let t := blockSize σ m n
  19 * (m / t) * ((n + t - 1) / t) + 21 * t * n + 220 * (m + n) + 920 * σ ^ 2 + 460

/-- A unit-cost Levenshtein edit-distance instance over an arbitrary non-empty finite alphabet
`Fin sigma`. -/
structure FinAlphabetInstance where
  /-- Finite alphabet size `σ ≥ 1`. -/
  sigma : ℕ
  /-- Witness that the alphabet is non-empty. -/
  sigma_pos : 1 ≤ sigma
  /-- Source word `x`. -/
  src : List (Fin sigma)
  /-- Target word `y`. -/
  tgt : List (Fin sigma)

namespace FinAlphabetInstance

/-- Word-RAM input layout `[σ, |src|, |tgt|] ++ src ++ tgt` of length `3 + |src| + |tgt|`. -/
@[expose] def encode (I : FinAlphabetInstance) : List ℕ :=
  [I.sigma, I.src.length, I.tgt.length] ++ I.src.map Fin.val ++ I.tgt.map Fin.val

/-- Length of the encoded Word-RAM input. -/
@[simp] theorem length_encode (I : FinAlphabetInstance) :
    I.encode.length = 3 + I.src.length + I.tgt.length := by
  simp [encode]
  omega

/-- Decidable word-width predicate guaranteeing all addresses, lookup tables, and arithmetic
intermediates fit in `w`-bit words. -/
abbrev FitsWidth (I : FinAlphabetInstance) (w : ℕ) : Prop :=
  Fits w (workspaceBound I.sigma I.src.length I.tgt.length)

/-- Expanded `workspaceBound` form of `I.FitsWidth w` for `fits` and `omega`. -/
theorem FitsWidth.unfold {I : FinAlphabetInstance} {w : ℕ} (hw : I.FitsWidth w) :
    Fits w (8 * (I.src.length + I.tgt.length) + 18 * I.sigma ^ 2 + 20) :=
  hw

/-- `FitsWidth` implies `InputFits` for `I.encode`. -/
theorem FitsWidth.inputFits {I : FinAlphabetInstance} {w : ℕ} (hw : I.FitsWidth w) :
    InputFits w I.encode := by
  refine ⟨hw.of_le (by
    rw [length_encode]
    unfold workspaceBound
    omega), fun v hv => ?_⟩
  simp only [encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hv
  refine hw.of_le ?_
  unfold workspaceBound
  have hsig : I.sigma ≤ I.sigma ^ 2 := by nlinarith [I.sigma_pos]
  rcases hv with ((rfl | rfl | rfl) | ⟨a, _, rfl⟩) | ⟨b, _, rfl⟩
  · omega
  · omega
  · omega
  · have := a.isLt
    omega
  · have := b.isLt
    omega

/-- Logarithmic word width `logWidth 3 (|src| + |tgt| + σ + 4)` suffices for `FitsWidth`. -/
theorem fitsWidth_of_logWidth (I : FinAlphabetInstance) {w : ℕ}
    (hw : logWidth 3 (I.src.length + I.tgt.length + I.sigma + 4) ≤ w) :
    I.FitsWidth w := by
  have hlt : workspaceBound I.sigma I.src.length I.tgt.length <
      (I.src.length + I.tgt.length + I.sigma + 4 + 1) ^ 3 := by
    unfold workspaceBound
    set s := I.src.length + I.tgt.length
    set σ := I.sigma
    have hcube : (s + σ + 4 + 1) ^ 3 =
        s ^ 3 + 3 * s ^ 2 * (σ + 5) + 3 * s * (σ + 5) ^ 2 +
          (σ ^ 3 + 15 * σ ^ 2 + 75 * σ + 125) := by
      ring
    have hsig : 18 * σ ^ 2 + 20 < σ ^ 3 + 15 * σ ^ 2 + 75 * σ + 125 := by
      by_cases h3 : 3 ≤ σ
      · nlinarith
      · rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2) with h | h | h
        · rw [h]
          omega
        · rw [h]
          omega
        · rw [h]
          omega
    rw [hcube]
    nlinarith
  exact (fits_of_lt_pow hlt).mono hw

/-- Every `FinAlphabetInstance` admits a fitting logarithmic word width. -/
theorem inputAdmissible : InputAdmissible (fun _ => encode) FitsWidth := by
  intro I
  let w := logWidth 3 (I.src.length + I.tgt.length + I.sigma + 4)
  have hw := fitsWidth_of_logWidth I (w := w) le_rfl
  exact ⟨w, hw, hw.inputFits⟩

end FinAlphabetInstance

/-- A unit-cost edit-distance instance over a fixed finite alphabet `Fin σ`. -/
structure FinAlphabetPair (σ : ℕ) where
  /-- Source word `x`. -/
  src : List (Fin σ)
  /-- Target word `y`. -/
  tgt : List (Fin σ)

namespace FinAlphabetPair

/-- Word-RAM input layout `[σ, |src|, |tgt|] ++ src ++ tgt` matching
`FinAlphabetInstance.encode`. -/
@[expose] def encode {σ : ℕ} (I : FinAlphabetPair σ) : List ℕ :=
  [σ, I.src.length, I.tgt.length] ++ I.src.map Fin.val ++ I.tgt.map Fin.val

/-- Convert a fixed-alphabet pair into a `FinAlphabetInstance`. -/
@[expose] def toInstance {σ : ℕ} (hσ : 1 ≤ σ) (I : FinAlphabetPair σ) : FinAlphabetInstance :=
  ⟨σ, hσ, I.src, I.tgt⟩

/-- Logarithmic word width depending only on `|src| + |tgt|` for fixed alphabet size `σ`. -/
@[expose] def fixedLogWidth (σ m n : ℕ) : ℕ :=
  logWidth (σ + 4) (m + n + 2)

/-- For fixed `σ ≥ 1`, `fixedLogWidth σ |src| |tgt| ≤ w` implies `FitsWidth` of the instance. -/
theorem fitsWidth_of_fixedLogWidth {σ : ℕ} (hσ : 1 ≤ σ) (I : FinAlphabetPair σ) {w : ℕ}
    (hw : fixedLogWidth σ I.src.length I.tgt.length ≤ w) :
    (I.toInstance hσ).FitsWidth w := by
  have hpow3 : ∀ k : ℕ, 27 + 18 * k ^ 2 ≤ 3 ^ (k + 3) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hstep : 3 ^ (k + 1 + 3) = 3 * 3 ^ (k + 3) := by
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ, mul_comm]
      have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      rw [hstep, hsq]
      nlinarith
  have hlt : workspaceBound σ I.src.length I.tgt.length <
      (I.src.length + I.tgt.length + 2 + 1) ^ (σ + 4) := by
    unfold workspaceBound
    set s := I.src.length + I.tgt.length
    have hbase : 3 ^ (σ + 3) ≤ (s + 3) ^ (σ + 3) := Nat.pow_le_pow_left (by omega) (σ + 3)
    have hmul : (s + 3) * (27 + 18 * σ ^ 2) ≤ (s + 3) ^ (σ + 4) := by
      have hp : (s + 3) ^ (σ + 4) = (s + 3) * (s + 3) ^ (σ + 3) := by
        rw [show σ + 4 = (σ + 3) + 1 by omega, pow_succ, mul_comm]
      rw [hp]
      exact Nat.mul_le_mul_left (s + 3) ((hpow3 σ).trans hbase)
    rw [show s + 2 + 1 = s + 3 by omega]
    nlinarith
  exact (fits_of_lt_pow hlt).mono hw

/-- Every fixed-alphabet pair admits a fitting logarithmic word width. -/
theorem inputAdmissible_fixed {σ : ℕ} :
    InputAdmissible (fun _ (I : FinAlphabetPair σ) => I.encode)
      (fun I w => fixedLogWidth σ I.src.length I.tgt.length ≤ w) := by
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · intro ⟨src, tgt⟩
    cases src with
    | cons a _ => exact Fin.elim0 a
    | nil =>
      cases tgt with
      | cons a _ => exact Fin.elim0 a
      | nil =>
        refine ⟨fixedLogWidth 0 0 0, le_rfl, ?_⟩
        have h3 : Fits (fixedLogWidth 0 0 0) 3 :=
          fits_of_lt_pow (by decide : 3 < (0 + 0 + 2 + 1) ^ (0 + 4))
        refine ⟨h3, fun v hv => ?_⟩
        simp only [encode, List.length_nil, List.map_nil, List.append_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> exact h3.of_le (Nat.zero_le 3)
  · intro I
    let w := fixedLogWidth σ I.src.length I.tgt.length
    have hw := fitsWidth_of_fixedLogWidth hσ I (w := w) le_rfl
    exact ⟨w, le_rfl, hw.inputFits⟩

end FinAlphabetPair

/-! ## Key Parameter Bounds and Memory Layout -/

/-- `alphabetBits σ ≥ 2` for every non-empty alphabet `σ ≥ 1`. -/
private theorem alphabetBits_ge_two {σ : ℕ} (hσ : 1 ≤ σ) : 2 ≤ alphabetBits σ := by
  unfold alphabetBits
  have h1 : 1 ≤ Nat.log 2 (3 * σ) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  omega

/-- `3σ ≤ 2 ^ alphabetBits σ`. -/
private theorem three_mul_sigma_le_two_pow_bits (σ : ℕ) : 3 * σ ≤ 2 ^ alphabetBits σ := by
  unfold alphabetBits
  exact (Nat.lt_pow_succ_log_self Nat.one_lt_two (3 * σ)).le

/-- `blockSize σ m n` is always at least `1`. -/
theorem blockSize_pos (σ m n : ℕ) : 1 ≤ blockSize σ m n :=
  le_max_left 1 _

/-- `blockSize σ m n ≤ ⌊log₂(m + n + 2)⌋`. -/
theorem blockSize_le_log (σ m n : ℕ) :
    blockSize σ m n ≤ Nat.log 2 (m + n + 2) := by
  unfold blockSize
  have h1 : 1 ≤ Nat.log 2 (m + n + 2) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  exact max_le h1 (Nat.div_le_self _ _)

/-- `blockSize σ m n ≤ m + n + 2`. -/
theorem blockSize_le_add (σ m n : ℕ) : blockSize σ m n ≤ m + n + 2 :=
  (blockSize_le_log σ m n).trans (Nat.log_le_self 2 _)

/-- Core Four-Russians precomputation budget: `S · t² ≤ m + n + 2 + 9σ²`, where `S = (3σ)^{2t}`
and `t = blockSize σ m n`. -/
theorem tableSize_mul_sq_le (σ m n : ℕ) :
    tableSize σ m n * (blockSize σ m n) ^ 2 ≤ m + n + 2 + 9 * σ ^ 2 := by
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · have h0 : (0 : ℕ) ^ blockSize 0 m n = 0 := Nat.zero_pow (blockSize_pos 0 m n)
    simp [tableSize, h0]
  set t := blockSize σ m n
  set b := alphabetBits σ
  set lg := Nat.log 2 (m + n + 2)
  have hb2 : 2 ≤ b := alphabetBits_ge_two hσ
  have h3s : 3 * σ ≤ 2 ^ b := three_mul_sigma_le_two_pow_bits σ
  have hts : tableSize σ m n = (3 * σ) ^ (2 * t) := by
    unfold tableSize
    change (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) = (3 * σ) ^ (2 * t)
    rw [← mul_pow, ← pow_add, ← two_mul]
  rw [hts]
  by_cases hsmall : lg < 4 * b
  · have ht1 : t = 1 := by
      change max 1 (lg / (4 * b)) = 1
      rw [Nat.div_eq_of_lt hsmall]
      rfl
    rw [ht1]
    have : (3 * σ) ^ (2 * 1) * 1 ^ 2 = 9 * σ ^ 2 := by ring
    omega
  · have hdiv_pos : 1 ≤ lg / (4 * b) := Nat.div_pos (by omega) (by omega)
    have ht_eq : t = lg / (4 * b) := max_eq_right hdiv_pos
    have h4bt : 4 * b * t ≤ lg := by
      rw [ht_eq, Nat.mul_comm]
      exact Nat.div_mul_le_self lg (4 * b)
    have hpow_base : (3 * σ) ^ (2 * t) ≤ 2 ^ (2 * b * t) := by
      calc (3 * σ) ^ (2 * t) ≤ (2 ^ b) ^ (2 * t) := Nat.pow_le_pow_left h3s _
        _ = 2 ^ (b * (2 * t)) := (pow_mul 2 b (2 * t)).symm
        _ = 2 ^ (2 * b * t) := by
          congr 1
          ring
    have ht_sq : t ^ 2 ≤ 2 ^ (b * t) := by
      have ht2 : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
      calc t ^ 2 ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left ht2 2
        _ = 2 ^ (2 * t) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (b * t) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right t hb2)
    have hprod : (3 * σ) ^ (2 * t) * t ^ 2 ≤ 2 ^ (3 * b * t) := by
      calc (3 * σ) ^ (2 * t) * t ^ 2
          ≤ 2 ^ (2 * b * t) * 2 ^ (b * t) := Nat.mul_le_mul hpow_base ht_sq
        _ = 2 ^ (2 * b * t + b * t) := (pow_add 2 _ _).symm
        _ = 2 ^ (3 * b * t) := by
          congr 1
          ring
    have hle_lg : 2 ^ (3 * b * t) ≤ 2 ^ lg :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hpow_lg : 2 ^ lg ≤ m + n + 2 := Nat.pow_log_le_self 2 (by omega)
    omega

/-- Lookup-table size `tableSize σ m n` is bounded by `m + n + 2 + 9σ²`. -/
theorem tableSize_le (σ m n : ℕ) :
    tableSize σ m n ≤ m + n + 2 + 9 * σ ^ 2 := by
  have h1 : 1 ≤ (blockSize σ m n) ^ 2 := by
    have := blockSize_pos σ m n
    nlinarith
  have hmul : tableSize σ m n ≤ tableSize σ m n * (blockSize σ m n) ^ 2 :=
    Nat.le_mul_of_pos_right _ h1
  exact hmul.trans (tableSize_mul_sq_le σ m n)

/-- Base address of the `t`-word horizontal difference scratch buffer. -/
abbrev baseBufHAddr (m n : ℕ) : ℕ := 4 + m + n
/-- Base address of the `tableH` lookup table. -/
abbrev baseTHAddr (σ m n : ℕ) : ℕ := baseBufHAddr m n + blockSize σ m n
/-- Base address of the `tableV` lookup table. -/
abbrev baseTVAddr (σ m n : ℕ) : ℕ := baseTHAddr σ m n + tableSize σ m n
/-- Base address of the packed source-block array `U`. -/
abbrev baseUAddr (σ m n : ℕ) : ℕ := baseTVAddr σ m n + tableSize σ m n
/-- Base address of the packed target-block array `V`. -/
abbrev baseVAddr (σ m n : ℕ) : ℕ := baseUAddr σ m n + m / blockSize σ m n
/-- Base address of the packed horizontal-difference block row `H`. -/
abbrev baseHAddr (σ m n : ℕ) : ℕ :=
  baseVAddr σ m n + colBlocks (blockSize σ m n) n
/-- Base address of the unpacked horizontal-difference row buffer `HRow`. -/
abbrev baseHRowAddr (σ m n : ℕ) : ℕ :=
  baseHAddr σ m n + colBlocks (blockSize σ m n) n
/-- One-past-end address of the entire Word-RAM workspace. -/
abbrev memEndAddr (σ m n : ℕ) : ℕ :=
  baseHRowAddr σ m n + colBlocks (blockSize σ m n) n * blockSize σ m n

attribute [local wram_arith] baseBufHAddr baseTHAddr baseTVAddr baseUAddr baseVAddr baseHAddr
  baseHRowAddr memEndAddr workspaceBound

/-- Total workspace end address plus one lies within `workspaceBound σ m n`. -/
private theorem memEndAddr_add_one_le (σ m n : ℕ) :
    memEndAddr σ m n + 1 ≤ workspaceBound σ m n := by
  have ht_pos : 1 ≤ blockSize σ m n := blockSize_pos σ m n
  have ht_le : blockSize σ m n ≤ m + n + 2 := blockSize_le_add σ m n
  have hS_le : tableSize σ m n ≤ m + n + 2 + 9 * σ ^ 2 := tableSize_le σ m n
  have hP_le : m / blockSize σ m n ≤ m := Nat.div_le_self m _
  have hQ_le : colBlocks (blockSize σ m n) n ≤ n := colBlocks_le ht_pos
  have hQt_le : colBlocks (blockSize σ m n) n * blockSize σ m n ≤ n + blockSize σ m n :=
    colBlocks_mul_le
  wram_omega

/-- End of `bufH` fits inside `workspaceBound`. -/
theorem baseBufHAddr_add_t_le (σ m n : ℕ) :
    baseBufHAddr m n + blockSize σ m n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le σ m n
  wram_omega [Nat.zero_le (m / blockSize σ m n)]

/-- End of `tableH` fits inside `workspaceBound`. -/
theorem baseTHAddr_add_S_le (σ m n : ℕ) :
    baseTHAddr σ m n + tableSize σ m n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le σ m n
  wram_omega [Nat.zero_le (m / blockSize σ m n)]

/-- End of `tableV` fits inside `workspaceBound`. -/
theorem baseTVAddr_add_S_le (σ m n : ℕ) :
    baseTVAddr σ m n + tableSize σ m n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le σ m n
  wram_omega [Nat.zero_le (m / blockSize σ m n)]

/-- End of `U` fits inside `workspaceBound`. -/
theorem baseUAddr_add_P_le (σ m n : ℕ) :
    baseUAddr σ m n + m / blockSize σ m n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le σ m n
  wram_omega

/-- End of `V` fits inside `workspaceBound`. -/
theorem baseVAddr_add_Q_le (σ m n : ℕ) :
    baseVAddr σ m n + colBlocks (blockSize σ m n) n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le σ m n
  wram_omega

/-- End of `H` fits inside `workspaceBound`. -/
theorem baseHAddr_add_Q_le (σ m n : ℕ) :
    baseHAddr σ m n + colBlocks (blockSize σ m n) n ≤ workspaceBound σ m n := by
  have := memEndAddr_add_one_le σ m n
  wram_omega

/-- End of `HRow` fits inside `workspaceBound`. -/
theorem baseHRowAddr_add_Qt_le (σ m n : ℕ) :
    baseHRowAddr σ m n + colBlocks (blockSize σ m n) n * blockSize σ m n ≤
      workspaceBound σ m n := by
  have := memEndAddr_add_one_le σ m n
  wram_omega

/-- `3 ^ t ≤ tableSize σ m n`. -/
private theorem pow_three_le_tableSize {σ : ℕ} (hσ : 1 ≤ σ) (m n : ℕ) :
    3 ^ blockSize σ m n ≤ tableSize σ m n := by
  dsimp only [tableSize]
  have h1 : 1 ≤ σ ^ blockSize σ m n := Nat.one_le_pow _ _ hσ
  have h2 : 1 ≤ 3 ^ blockSize σ m n * σ ^ blockSize σ m n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hσ)
  exact (Nat.le_mul_of_pos_right _ h1).trans (Nat.le_mul_of_pos_right _ h2)

/-- `σ ^ t ≤ tableSize σ m n`. -/
private theorem pow_sigma_le_tableSize (σ m n : ℕ) :
    σ ^ blockSize σ m n ≤ tableSize σ m n := by
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · rw [Nat.zero_pow (blockSize_pos 0 m n)]
    exact Nat.zero_le _
  dsimp only [tableSize]
  have h1 : 1 ≤ 3 ^ blockSize σ m n := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 3 ^ blockSize σ m n * σ ^ blockSize σ m n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hσ)
  exact (Nat.le_mul_of_pos_left _ h1).trans (Nat.le_mul_of_pos_right _ h2)

/-- `3 ^ t * σ ^ t ≤ tableSize σ m n`. -/
theorem prod_pow_le_tableSize (σ m n : ℕ) :
    3 ^ blockSize σ m n * σ ^ blockSize σ m n ≤ tableSize σ m n :=
  Nat.le_mul_self _

/-! ## Word-Width Bounds, Packed Block Codes, and Table Invariants -/

/-- `tableSize σ m n` fits in `w` bits under `workspaceBound`. -/
theorem fits_tableSize {σ m n w : ℕ} (hw : Fits w (workspaceBound σ m n)) :
    Fits w (tableSize σ m n) :=
  hw.of_le (by
    have := tableSize_le σ m n
    unfold workspaceBound
    omega)

/-- `3 ^ blockSize σ m n` fits in `w` bits under `workspaceBound`. -/
theorem fits_pow_three {σ m n w : ℕ} (hw : Fits w (workspaceBound σ m n)) :
    Fits w (3 ^ blockSize σ m n) := by
  rcases Nat.eq_zero_or_pos σ with rfl | hσ
  · set t := blockSize 0 m n
    refine hw.of_le ?_
    have hlg := Nat.pow_log_le_self 2 (show m + n + 2 ≠ 0 by omega)
    by_cases h4 : Nat.log 2 (m + n + 2) < 4
    · have ht1 : t = 1 := by
        change max 1 (Nat.log 2 (m + n + 2) / (4 * alphabetBits 0)) = 1
        rw [show alphabetBits 0 = 1 by decide, Nat.div_eq_of_lt (by omega)]
        rfl
      rw [ht1]
      unfold workspaceBound
      omega
    · have ht : t = Nat.log 2 (m + n + 2) / 4 := by
        change max 1 (Nat.log 2 (m + n + 2) / (4 * alphabetBits 0)) = _
        rw [show alphabetBits 0 = 1 by decide, mul_one]
        exact max_eq_right (Nat.div_pos (by omega) (by decide))
      have h4t : 4 * t ≤ Nat.log 2 (m + n + 2) := by
        rw [ht, Nat.mul_comm]
        exact Nat.div_mul_le_self _ 4
      have h3 : 3 ^ t ≤ 2 ^ (2 * t) := by
        calc 3 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by decide) t
          _ = (2 ^ 2) ^ t := rfl
          _ = 2 ^ (2 * t) := (pow_mul 2 2 t).symm
      have h2 : 2 ^ (2 * t) ≤ 2 ^ Nat.log 2 (m + n + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      unfold workspaceBound
      omega
  · exact (fits_tableSize hw).of_le (pow_three_le_tableSize hσ m n)

/-- `σ ^ blockSize σ m n` fits in `w` bits under `workspaceBound`. -/
theorem fits_pow_sigma {σ m n w : ℕ} (hw : Fits w (workspaceBound σ m n)) :
    Fits w (σ ^ blockSize σ m n) :=
  (fits_tableSize hw).of_le (pow_sigma_le_tableSize σ m n)

/-- `blockSize σ m n` fits in `w` bits under `workspaceBound`. -/
theorem fits_blockSize {σ m n w : ℕ} (hw : Fits w (workspaceBound σ m n)) :
    Fits w (blockSize σ m n) :=
  hw.of_le ((blockSize_le_add σ m n).trans (by
    unfold workspaceBound
    omega))

/-- `colBlocks t n * t` fits in `w` bits under `workspaceBound`. -/
theorem fits_colBlocks_mul {σ m n w : ℕ} (hw : Fits w (workspaceBound σ m n)) :
    Fits w (colBlocks (blockSize σ m n) n * blockSize σ m n) :=
  hw.of_le (colBlocks_mul_le.trans (by
    have := blockSize_le_add σ m n
    unfold workspaceBound
    omega))

/-- Word-width bounds for one step of base-`b` radix packing up to `t` digits. -/
theorem fits_packRadix_step {w b t k : ℕ} (hfit : Fits w (b ^ t))
    (f : ℕ → ℕ) (hf : ∀ i < t, f i < b) (hk : k < t) :
    Fits w (f k * b ^ k) ∧ Fits w (packRadix b k f + f k * b ^ k) ∧ Fits w (b ^ k * b) := by
  have hfk := hf k hk
  have hb : 1 ≤ b := by omega
  have hpow : b ^ (k + 1) ≤ b ^ t := Nat.pow_le_pow_right hb (by omega)
  have hlt : packRadix b (k + 1) f < b ^ (k + 1) := packRadix_lt f fun i hi => hf i (by omega)
  refine ⟨hfit.of_le (((Nat.mul_le_mul_right (b ^ k) hfk.le).trans
      (by rw [mul_comm, ← pow_succ])).trans hpow), ?_,
    hfit.of_le (by rwa [← pow_succ])⟩
  rw [packRadix_step]
  exact hfit.of_le (hlt.le.trans hpow)

/-- Linear upper bound for a `colBlocks t n`-iteration loop costing `a * t + b` per block. -/
theorem colBlocks_loop_steps_le {σ m n a b : ℕ} :
    1 + (colBlocks (blockSize σ m n) n * (a * blockSize σ m n + b) + 2) ≤
      a * m + (2 * a + b) * n + (2 * a + 3) := by
  have hQt : a * (colBlocks (blockSize σ m n) n * blockSize σ m n) ≤
      a * (n + blockSize σ m n) := Nat.mul_le_mul_left a colBlocks_mul_le
  have hQ : b * colBlocks (blockSize σ m n) n ≤ b * n :=
    Nat.mul_le_mul_left b (colBlocks_le (blockSize_pos σ m n))
  have ht_le : a * blockSize σ m n ≤ a * (m + n + 2) :=
    Nat.mul_le_mul_left a (blockSize_le_add σ m n)
  have hexp : colBlocks (blockSize σ m n) n * (a * blockSize σ m n + b) =
      a * (colBlocks (blockSize σ m n) n * blockSize σ m n) +
        b * colBlocks (blockSize σ m n) n := by ring
  have hrhs : a * (n + blockSize σ m n) = a * n + a * blockSize σ m n := by ring
  have hrhs2 : a * (m + n + 2) = a * m + a * n + 2 * a := by ring
  have hrhs3 : (2 * a + b) * n = a * n + a * n + b * n := by ring
  omega

/-- Packed base-`σ` word for block `idx` of length `t` from `xs : List (Fin σ)`, zero-padded
past `xs.length`. -/
@[expose] def blockWordCode {σ : ℕ} (t : ℕ) (xs : List (Fin σ)) (idx : ℕ) : ℕ :=
  packRadix σ t fun r => if h : idx * t + r < xs.length then (xs[idx * t + r]'h).val else 0

/-- Every `blockWordCode` lies strictly below `σ ^ t`. -/
private theorem blockWordCode_lt {σ : ℕ} (hσ : 1 ≤ σ) (t : ℕ) (xs : List (Fin σ)) (idx : ℕ) :
    blockWordCode t xs idx < σ ^ t := by
  refine packRadix_lt _ fun r _ => ?_
  split_ifs with h
  · exact (xs[idx * t + r]'h).isLt
  · exact hσ

/-- Packed base-`σ` source block `p` of `I`. -/
abbrev srcBlockCode (I : FinAlphabetInstance) (p : ℕ) : ℕ :=
  blockWordCode (blockSize I.sigma I.src.length I.tgt.length) I.src p

/-- Packed base-`σ` target block `q` of `I` (zero-padded past `|I.tgt|`). -/
abbrev tgtBlockCode (I : FinAlphabetInstance) (q : ℕ) : ℕ :=
  blockWordCode (blockSize I.sigma I.src.length I.tgt.length) I.tgt q

/-- Every source block code lies strictly below `I.sigma ^ t`. -/
theorem srcBlockCode_lt (I : FinAlphabetInstance) (p : ℕ) :
    srcBlockCode I p < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length :=
  blockWordCode_lt I.sigma_pos _ I.src p

/-- Every target block code lies strictly below `I.sigma ^ t`. -/
theorem tgtBlockCode_lt (I : FinAlphabetInstance) (q : ℕ) :
    tgtBlockCode I q < I.sigma ^ blockSize I.sigma I.src.length I.tgt.length :=
  blockWordCode_lt I.sigma_pos _ I.tgt q

/-- Both precomputed block lookup tables `tableH` and `tableV` hold the exact encoded
`blockTransition` outputs for all valid input quadruples `(uCode, vCode, hInCode, vInCode)`. -/
@[expose] def TablesLoaded (σ : ℕ) (hσ : 1 ≤ σ) (m n : ℕ) (mem : ℕ → ℕ) : Prop :=
  let t := blockSize σ m n
  ∀ uCode vCode hInCode vInCode,
    uCode < σ ^ t → vCode < σ ^ t → hInCode < 3 ^ t → vInCode < 3 ^ t →
    mem (baseTHAddr σ m n + flatBlockIdx σ t uCode vCode hInCode vInCode) =
      encodedBlockHOut σ hσ t uCode vCode hInCode vInCode ∧
    mem (baseTVAddr σ m n + flatBlockIdx σ t uCode vCode hInCode vInCode) =
      encodedBlockVOut σ hσ t uCode vCode hInCode vInCode

end Cslib.Algorithms.WordRAM.EditDistance
