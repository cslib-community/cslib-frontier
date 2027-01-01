/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.NatLog
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryIrreducible
import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.Freivalds.SmallBias
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.Freivalds
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import CslibFrontier.Probability.SmallBias.Powering

/-!
# Derandomized Freivalds' Verifier on the Randomized Word RAM

`Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram` implements the small-bias
derandomization of Freivalds' matrix-product verifier over `𝔽₂` (`ZMod 2`) using `O(log n)` random
bits, false-acceptance probability at most `2 / 3`, and worst-case `O(n²)` running time
([ODonnell2014, §6.6, Exercise 6.25(b), p. 166]; [AlonGoldreichHastadPeralta1992, §5, Construction 3
and Proposition 3, p. 10]; [NaorNaor1993, §7.1]).

On input `encode A B C`, storing the dimension `n` followed by the row-major `0`/`1` entries of
`A, B, C : Matrix (Fin n) (Fin n) (ZMod 2)` (with no caller-supplied advice or field modulus):

1. `setupCode` reads `n`, computes `k₀ = Nat.log 2 (3 * n)` via
   `Cslib.WordRAM.NatLog.shiftLoop_exec`, steps `r = 3 ^ j` until `2 * r ≥ k₀ + 1` to obtain the
   explicit irreducible binary trinomial modulus
   `trinomialPolyCode (3 ^ trinomialExp n) = 2 ^ (2 * 3 ^ t) + 2 ^ (3 ^ t) + 1` of degree
   `degree n = 2 * 3 ^ trinomialExp n` for `Cslib.TrinomialField (trinomialExp n)` in `O(log n)`
   instructions, and lays out disjoint scratch buffers for `x, y, z, w` and the `2 * degree n`
   seed bits;
2. `sampleSeedCode` samples `randomBits n = 2 * degree n = O(log n)` independent uniform bits via
   `rand one` (`Cslib.WordRAM.sampleBits`);
3. `genPoweringVecCode` unpacks the seed into `r, s ∈ TrinomialField (trinomialExp n)` and computes
   the AGHP powering probe vector `x_i = ⟨bits (r ^ i), bits s⟩` (`i < n`) iteratively in
   `O(n log n)` instructions using shift-and-XOR field multiplication modulo the trinomial;
4. `checkVecCode` reuses `Cslib.Algorithms.WordRAM.Freivalds.mulVecCode` three times to evaluate
   `y = B *ᵥ x`, `z = A *ᵥ y`, and `w = C *ᵥ x` over `ZMod 2`, and compares `z = w` via
   `Cslib.Algorithms.WordRAM.Freivalds.vecEqCode` in `O(n²)` instructions.

Whenever `Fits w (wordBound n)` holds (`wordBound n = O(n³)` by `wordBound_le`, so `O(log n)` word
bits suffice), `verifyProgram_spec` proves:

* **Worst-case `O(n²)` instruction bound:** every execution path halts cleanly within
  `verifyTime n` instructions, with explicit quadratic upper bound `verifyTime_le`;
* **`O(log n)` randomness budget:** every path executes at most `randomBits n = 2 * degree n`
  `rand` instructions (`rand one`, consuming at most `6 * Nat.log 2 n + 16` entropy bits under
  `RandBitsBounded` by `randomBits_le`);
* **Exact distributional bridge:** `RandCfg.accepts` has exact law
  `(PMF.uniformOfFintype (BitString (2 * degree n))).map (fun σ => check A B C (bit ∘
  poweringBits (TrinomialField.equivBits (trinomialExp n)) n σ))`, yielding perfect completeness
  (`1` when `A * B = C`) and false-acceptance probability at most `2 / 3` when `A * B ≠ C`.

## Main definitions

* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.trinomialExp`,
  `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.degree`,
  `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.randomBits`: trinomial exponent `t`, binary-field
  degree `2 * 3 ^ t`, and random-bit count `2 * degree n`.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.encode`: input word layout for `n × n` matrices over
  `ZMod 2`.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.wordBound`: `O(n³)` word-value bound (`O(log n)`
  word bits).
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyCode`,
  `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram`: structured and compiled randomized
  word-RAM verifier.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyTime`: explicit worst-case instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.randomBits_le`: explicit `O(log n)` random-bit
  bound `randomBits n ≤ 6 * Nat.log 2 n + 16`.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.wordBound_le`: explicit `O(n³)` word-value bound.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyTime_le`: explicit quadratic bound `O(n²)` on
  `verifyTime n`.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram_law`: worst-case halting,
  `randomBits n` `rand`-call and entropy-bit bounds, and exact distributional equality with the
  AGHP powering verifier over `TrinomialField (trinomialExp n)`.
* `Cslib.Algorithms.WordRAM.FreivaldsSmallBias.verifyProgram_spec`: end-to-end O'Donnell Exercise
  6.25(b) specification (halting in `O(n²)` time, `O(log n)` random bits, completeness `1`, and
  false-acceptance probability at most `2 / 3`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.6, Exercise 6.25(b), p. 166][ODonnell2014]
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*, §5, Construction 3 & Proposition 3,
  p. 10][AlonGoldreichHastadPeralta1992]
* [J. Naor, M. Naor, *Small-bias probability spaces: efficient constructions and applications*,
  §7.1][NaorNaor1993]
-/

public section

namespace Cslib.Algorithms.WordRAM.FreivaldsSmallBias

open scoped Matrix ENNReal Polynomial
open Cslib Cslib.BitString Cslib.WordRAM Cslib.WordRAM.Block Cslib.Probability Polynomial
open Cslib.Algorithms.Lean.Freivalds (check check_eq_decide)
open Cslib.Algorithms.WordRAM.Freivalds (encodeMatrix length_encodeMatrix mem_encodeMatrix_lt
  MatrixAt matrixAt_of_holdsList VecAt readVec readVec_of_vecAt readVec_eq_bit_comp_bitsAt
  mulVecCode mulVecCode_spec vecEqCode vecEqCode_spec)
open Cslib.Algorithms.WordRAM.Freivalds.Reg (zero one qReg allOk matPtr vecPtr outPtr rowsReg
  colsReg)

/-! ### Parameters, input encoding, and word bounds -/

/-- Trinomial exponent `t` chosen so `2 * 3 ^ t ≥ Nat.log 2 (3 * n) + 1` with `t` minimal. -/
@[expose, wram_arith]
def trinomialExp (n : ℕ) : ℕ :=
  if Nat.log 2 (3 * n) ≤ 1 then 0 else Nat.log 3 (Nat.log 2 (3 * n) / 2) + 1

/-- Explicit trinomial binary-field degree `2 * 3 ^ trinomialExp n` for `n × n` verification. -/
@[wram_arith]
abbrev degree (n : ℕ) : ℕ := 2 * 3 ^ trinomialExp n

/-- Number of uniform random bits drawn by the verifier: `2 * degree n = O(log n)`. -/
@[expose, wram_arith]
def randomBits (n : ℕ) : ℕ := 2 * degree n

private theorem log_succ_le_degree (n : ℕ) : Nat.log 2 (3 * n) + 1 ≤ degree n := by
  unfold degree trinomialExp
  split_ifs with h
  · omega
  · have hlt : Nat.log 2 (3 * n) / 2 < 3 ^ (Nat.log 3 (Nat.log 2 (3 * n) / 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
    omega

private theorem two_mul_three_pow_lt_of_lt {n j : ℕ} (hj : j < trinomialExp n) :
    2 * 3 ^ j < Nat.log 2 (3 * n) + 1 := by
  unfold trinomialExp at hj
  split_ifs at hj with h
  · omega
  · have hle : 3 ^ j ≤ 3 ^ Nat.log 3 (Nat.log 2 (3 * n) / 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hlog : 3 ^ Nat.log 3 (Nat.log 2 (3 * n) / 2) ≤ Nat.log 2 (3 * n) / 2 :=
      Nat.pow_log_le_self 3 (by omega)
    omega

private theorem degree_le_three_mul_log (n : ℕ) :
    degree n ≤ 3 * Nat.log 2 (3 * n) + 2 := by
  unfold degree trinomialExp
  split_ifs with h
  · omega
  · have hlog : 3 ^ Nat.log 3 (Nat.log 2 (3 * n) / 2) ≤ Nat.log 2 (3 * n) / 2 :=
      Nat.pow_log_le_self 3 (by omega)
    rw [pow_succ']
    omega

private theorem three_mul_lt_two_pow_degree (n : ℕ) : 3 * n < 2 ^ degree n :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 * n))
    (Nat.pow_le_pow_right (by decide) (log_succ_le_degree n))

private theorem two_pow_degree_le (n : ℕ) : 2 ^ degree n ≤ 27 * n ^ 3 + 4 := by
  by_cases h : Nat.log 2 (3 * n) ≤ 1
  · have hd : degree n = 2 := by simp [degree, trinomialExp, h]
    rw [hd]; omega
  · have hn : 3 * n ≠ 0 := by
      intro h0; simp [h0] at h
    have hd : degree n ≤ 3 * Nat.log 2 (3 * n) := by
      unfold degree trinomialExp
      rw [ite_eq_right h, pow_succ']
      have hlog : 3 ^ Nat.log 3 (Nat.log 2 (3 * n) / 2) ≤ Nat.log 2 (3 * n) / 2 :=
        Nat.pow_log_le_self 3 (by omega)
      omega
    have hpow : 2 ^ degree n ≤ (2 ^ Nat.log 2 (3 * n)) ^ 3 := by
      rw [← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by decide) hd
    have hlog : 2 ^ Nat.log 2 (3 * n) ≤ 3 * n := Nat.pow_log_le_self 2 hn
    have hcube : (2 ^ Nat.log 2 (3 * n)) ^ 3 ≤ (3 * n) ^ 3 := Nat.pow_le_pow_left hlog 3
    have h27 : (3 * n) ^ 3 = 27 * n ^ 3 := by ring
    omega

private theorem log_three_mul_le (n : ℕ) : Nat.log 2 (3 * n) ≤ n + 1 := by
  have hlt : 3 * n < 2 ^ (n + 2) := by
    induction n with
    | zero => decide
    | succ k ih =>
      have h4 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [pow_succ']
      omega
  have hle : Nat.log 2 (3 * n) < n + 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · decide
    · exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt
  omega

/-- Explicit `O(log n)` bound on the number of random bits drawn by `verifyProgram`. -/
theorem randomBits_le (n : ℕ) : randomBits n ≤ 6 * Nat.log 2 n + 16 := by
  have hd := degree_le_three_mul_log n
  unfold randomBits
  rcases eq_or_ne n 0 with rfl | hn
  · decide
  · have h1 : Nat.log 2 (3 * n) ≤ Nat.log 2 (4 * n) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (4 * n) = Nat.log 2 n + 2 := by
      have h4 : 4 * n = n * 2 * 2 := by omega
      rw [h4, Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) hn]
    omega

/-- Input word list `n :: (encodeMatrix A ++ encodeMatrix B ++ encodeMatrix C)` for square
`n × n` matrices over `ZMod 2`. -/
@[expose]
def encode {n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2)) : List ℕ :=
  n :: (encodeMatrix A ++ encodeMatrix B ++ encodeMatrix C)

/-- Length of the encoded triple of `n × n` matrices: `1 + 3 * n ^ 2`. -/
@[simp]
theorem length_encode {n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (encode A B C).length = 1 + 3 * (n * n) := by
  simp only [encode, List.length_cons, List.length_append, length_encodeMatrix]
  omega

/-- Sufficient `O(n³)` upper bound on every constant, counter, memory address, and intermediate
value computed by `verifyProgram` (so `O(log n)` word bits suffice). -/
@[expose, wram_arith]
def wordBound (n : ℕ) : ℕ :=
  3 * n * n + 4 * n + 2 * degree n + 2 ^ (degree n + 1) + 16

/-- Explicit `O(n³)` upper bound on `wordBound n`, showing `O(log n)` word bits suffice. -/
theorem wordBound_le (n : ℕ) : wordBound n ≤ 54 * n ^ 3 + 3 * n ^ 2 + 10 * n + 34 := by
  have h2 := two_pow_degree_le n
  have hdeg := degree_le_three_mul_log n
  have hlog := log_three_mul_le n
  unfold wordBound
  rw [pow_succ']
  nlinarith

/-- Fitting `wordBound n` in `w` bits guarantees `InputFits w (encode A B C)`. -/
theorem inputFits_encode {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) :
    InputFits w (encode A B C) := by
  unfold wordBound at hw
  refine ⟨by rw [length_encode]; fits, fun v hv => ?_⟩
  simp only [encode, List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | ((hA | hB) | hC)
  · fits
  · have := mem_encodeMatrix_lt A hA; fits
  · have := mem_encodeMatrix_lt B hB; fits
  · have := mem_encodeMatrix_lt C hC; fits

/-! ### Private registers and structured subroutines -/

private abbrev nReg : Fin 28 := 3
private abbrev lDegReg : Fin 28 := 4
private abbrev twoPowL : Fin 28 := 5
private abbrev modReg : Fin 28 := 6
private abbrev aBase : Fin 28 := 7
private abbrev bBase : Fin 28 := 8
private abbrev cBase : Fin 28 := 9
private abbrev xBase : Fin 28 := 10
private abbrev yBase : Fin 28 := 11
private abbrev zBase : Fin 28 := 12
private abbrev wBase : Fin 28 := 13
private abbrev seedBase : Fin 28 := 14

private abbrev s0 : Fin 28 := 16
private abbrev s1 : Fin 28 := 17
private abbrev s2 : Fin 28 := 18
private abbrev s3 : Fin 28 := 19
private abbrev s4 : Fin 28 := 20
private abbrev s5 : Fin 28 := 21
private abbrev s6 : Fin 28 := 22
private abbrev s7 : Fin 28 := 23
private abbrev s8 : Fin 28 := 24

private def trinomialLoop : Code .standard 28 :=
  .loop (.lt s1 lDegReg) ram[s0 ← s0 + s1; s1 ← s0 + s0]

private def setupCode : Code .standard 28 := ram[
  zero ← #0;
  one ← #1;
  qReg ← #2;
  nReg ← *one;
  s0 ← #3;
  s0 ← s0 * nReg;
  lDegReg ← zero;
  ⟪.loop (.lt one s0) ram[s0 ← s0 >>> one; lDegReg ← lDegReg + one]⟫;
  lDegReg ← lDegReg + one;
  s0 ← one;
  s1 ← s0 + s0;
  ⟪trinomialLoop⟫;
  lDegReg ← s1;
  twoPowL ← one <<< lDegReg;
  s2 ← one <<< s0;
  modReg ← twoPowL + s2;
  modReg ← modReg + one;
  aBase ← #2;
  s0 ← nReg * nReg;
  bBase ← aBase + s0;
  cBase ← bBase + s0;
  xBase ← cBase + s0;
  yBase ← xBase + nReg;
  zBase ← yBase + nReg;
  wBase ← zBase + nReg;
  seedBase ← wBase + nReg ]

private def sampleSeedCode : Code .standard 28 := ram[
  s0 ← lDegReg + lDegReg;
  ⟪sampleBits zero one seedBase s0 s1 s2 s3⟫ ]

private def unpackBitsBody (baseReg valReg : Fin 28) : Code .standard 28 := ram[
  s6 ← baseReg + s5;
  s7 ← *s6;
  if s7 = one then [ valReg ← valReg ^^^ s4 ] else [ valReg ← valReg ];
  s4 ← s4 + s4;
  s5 ← s5 + one ]

private def unpackBitsCode (baseReg valReg : Fin 28) : Code .standard 28 := ram[
  valReg ← zero;
  s4 ← one;
  s5 ← zero;
  ⟪.loop (.lt s5 lDegReg) (unpackBitsBody baseReg valReg)⟫ ]

private def dotBitsBody : Code .standard 28 := ram[
  s7 ← s4 &&& one;
  s5 ← s5 ^^^ s7;
  s4 ← s4 >>> one;
  s6 ← s6 + one ]

private def dotBitsCode : Code .standard 28 := ram[
  s4 ← s2 &&& s1;
  s5 ← zero;
  s6 ← zero;
  ⟪.loop (.lt s6 lDegReg) dotBitsBody⟫;
  s7 ← xBase + s3;
  *s7 ← s5 ]

private def fieldMulBody : Code .standard 28 := ram[
  s8 ← s6 &&& one;
  if s8 = one then [ s4 ← s4 ^^^ s5 ] else [ s4 ← s4 ];
  s5 ← s5 + s5;
  if s5 < twoPowL then [ s5 ← s5 ] else [ s5 ← s5 ^^^ modReg ];
  s6 ← s6 >>> one;
  s7 ← s7 + one ]

private def fieldMulCode : Code .standard 28 := ram[
  s4 ← zero;
  s5 ← s2;
  s6 ← s0;
  s7 ← zero;
  ⟪.loop (.lt s7 lDegReg) fieldMulBody⟫;
  s2 ← s4 ]

private def genPoweringBody : Code .standard 28 := ram[
  ⟪dotBitsCode⟫;
  ⟪fieldMulCode⟫;
  s3 ← s3 + one ]

private def genPoweringVecCode : Code .standard 28 := ram[
  ⟪unpackBitsCode seedBase s0⟫;
  s8 ← seedBase + lDegReg;
  ⟪unpackBitsCode s8 s1⟫;
  s2 ← one;
  s3 ← zero;
  ⟪.loop (.lt s3 nReg) genPoweringBody⟫ ]

private def checkVecCode : Code .standard 28 := ram[
  matPtr ← bBase; vecPtr ← xBase; outPtr ← yBase; rowsReg ← nReg; colsReg ← nReg;
  ⟪mulVecCode⟫;
  matPtr ← aBase; vecPtr ← yBase; outPtr ← zBase; rowsReg ← nReg; colsReg ← nReg;
  ⟪mulVecCode⟫;
  matPtr ← cBase; vecPtr ← xBase; outPtr ← wBase; rowsReg ← nReg; colsReg ← nReg;
  ⟪mulVecCode⟫;
  ⟪vecEqCode nReg zBase wBase allOk⟫ ]

/-- Complete structured small-bias Freivalds verifier over `ZMod 2`. -/
def verifyCode : Code .standard 28 := ram[
  ⟪setupCode⟫;
  ⟪sampleSeedCode⟫;
  ⟪genPoweringVecCode⟫;
  ⟪checkVecCode⟫ ]

/-- Compiled flat randomized word-RAM program returning `allOk` (`1` accept, `0` reject). -/
def verifyProgram : Program .standard 28 := verifyCode.program allOk

/-- Worst-case instruction bound of `verifyProgram` on `n × n` matrices over `ZMod 2`. -/
@[expose]
def verifyTime (n : ℕ) : ℕ :=
  let d := degree n
  (10 * d + 30) +
  (12 * d + 4) +
  (n * (22 * d + 19) + 20 * d + 18) +
  (36 * n ^ 2 + 40 * n + 34) + 4

/-- Explicit quadratic bound `O(n²)` on `verifyTime n` for every `n : ℕ`. -/
theorem verifyTime_le (n : ℕ) : verifyTime n ≤ 102 * n ^ 2 + 295 * n + 300 := by
  have hdeg : degree n ≤ 3 * n + 5 := by
    have := degree_le_three_mul_log n
    have := log_three_mul_le n
    omega
  unfold verifyTime
  dsimp only
  nlinarith

/-! ### Persistent frame and Phase 1 specification (`setupCode`) -/

private structure Frame {n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Data 28) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  qReg_eq : x.regs qReg = 2
  nReg_eq : x.regs nReg = n
  lDegReg_eq : x.regs lDegReg = degree n
  twoPowL_eq : x.regs twoPowL = 2 ^ degree n
  modReg_eq : x.regs modReg = trinomialPolyCode (3 ^ trinomialExp n)
  aBase_eq : x.regs aBase = 2
  bBase_eq : x.regs bBase = 2 + n * n
  cBase_eq : x.regs cBase = 2 + 2 * (n * n)
  xBase_eq : x.regs xBase = 2 + 3 * (n * n)
  yBase_eq : x.regs yBase = 2 + 3 * (n * n) + n
  zBase_eq : x.regs zBase = 2 + 3 * (n * n) + 2 * n
  wBase_eq : x.regs wBase = 2 + 3 * (n * n) + 3 * n
  seedBase_eq : x.regs seedBase = 2 + 3 * (n * n) + 4 * n
  hA : HoldsList 2 (encodeMatrix A) x.mem
  hB : HoldsList (2 + n * n) (encodeMatrix B) x.mem
  hC : HoldsList (2 + 2 * (n * n)) (encodeMatrix C) x.mem

private theorem trinomialLoop_spec {w n : ℕ} (hw : Fits w (wordBound n)) (x : Data 28)
    (hl : x.regs lDegReg = Nat.log 2 (3 * n) + 1) (hs0 : x.regs s0 = 1) (hs1 : x.regs s1 = 2) :
    ∃ y, ExecWithin w trinomialLoop x y (4 * trinomialExp n + 2) ∧
      y.mem = x.mem ∧ y.regs s0 = 3 ^ trinomialExp n ∧ y.regs s1 = degree n ∧
      ∀ r : Fin 28, r ≠ s0 → r ≠ s1 → y.regs r = x.regs r := by
  have hfit_deg : Fits w (degree n) := by unfold wordBound at hw; fits
  let I (y : Data 28) : Prop :=
    y.mem = x.mem ∧ (∀ r : Fin 28, r ≠ s0 → r ≠ s1 → y.regs r = x.regs r) ∧
      ∃ j ≤ trinomialExp n, y.regs s0 = 3 ^ j ∧ y.regs s1 = 2 * 3 ^ j
  let φ (y : Data 28) : ℕ := trinomialExp n - Nat.log 3 (y.regs s0)
  have hloop := ExecWithin.loop_invariant (B := .standard) (w := w) (T := 2)
    (cond := Cond.lt s1 lDegReg) (body := ram[s0 ← s0 + s1; s1 ← s0 + s0]) I φ
    (fun y ⟨hym, hpres, j, hj, hys0, hys1⟩ hc => by
      have hyl : y.regs lDegReg = Nat.log 2 (3 * n) + 1 :=
        (hpres lDegReg (by decide) (by decide)).trans hl
      have hlt : 2 * 3 ^ j < Nat.log 2 (3 * n) + 1 := by simpa [Cond.holds_lt, hyl, hys1] using hc
      have hjlt : j < trinomialExp n := by
        by_contra hge
        have : j = trinomialExp n := by omega
        subst this
        have := log_succ_le_degree n
        wram_omega
      have h3j : 3 ^ j + 2 * 3 ^ j = 3 ^ (j + 1) := by rw [pow_succ']; omega
      have h3j1 : 2 * 3 ^ (j + 1) ≤ degree n :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨(y.set s0 (3 ^ (j + 1))).set s1 (2 * 3 ^ (j + 1)),
        WP.execWithin (B := .standard) (by
          wram_exec * [hys0, hys1, h3j, hfit_deg.of_le (by omega : 3 ^ (j + 1) ≤ degree n),
            hfit_deg.of_le (by omega : 3 ^ (j + 1) + 3 ^ (j + 1) ≤ degree n)]
          congr 1; omega),
        ⟨hym, fun r hr0 hr1 => by update_simp [Data.set_regs, hr0, hr1]; exact hpres r hr0 hr1,
          j + 1, by omega, by update_simp [Data.set_regs], by update_simp [Data.set_regs]⟩, ?_⟩
      simp only [φ, hys0, Data.set_regs, Function.update_of_ne (by decide : s0 ≠ s1),
        Function.update_self, Nat.log_pow (by decide : 1 < 3)]
      omega)
    (x := x) ⟨rfl, fun _ _ _ => rfl, 0, Nat.zero_le _, by simpa using hs0, by simpa using hs1⟩
  obtain ⟨y, hy_exec, ⟨hym, hpres, j, hj, hys0, hys1⟩, hdone⟩ := hloop
  have hyl : y.regs lDegReg = Nat.log 2 (3 * n) + 1 :=
    (hpres lDegReg (by decide) (by decide)).trans hl
  have hge : Nat.log 2 (3 * n) + 1 ≤ 2 * 3 ^ j := by simpa [Cond.holds_lt, hyl, hys1] using hdone
  have hj_eq : j = trinomialExp n := by
    by_contra hne
    have := two_mul_three_pow_lt_of_lt (n := n) (j := j) (by omega)
    omega
  subst hj_eq
  refine ⟨y, hy_exec.mono ?_, hym, hys0, hys1, hpres⟩
  have hphi0 : φ x = trinomialExp n := by simp [φ, hs0]
  rw [hphi0]; omega

private theorem trinomialPolyCode_lt (t : ℕ) :
    trinomialPolyCode (3 ^ t) < 2 ^ (2 * 3 ^ t + 1) := by
  have hm : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
  have h2m : 2 ≤ 2 ^ (3 ^ t) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
  have hsq : 2 ^ (2 * 3 ^ t) = 2 ^ (3 ^ t) * 2 ^ (3 ^ t) := by
    rw [two_mul, pow_add]
  have h2 : 2 ^ (3 ^ t) + 1 < 2 ^ (2 * 3 ^ t) := by nlinarith
  rw [trinomialPolyCode, pow_succ']
  omega

private theorem setupCode_spec {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) :
    ∃ y, ExecWithin w setupCode (Data.init (encode A B C)) y (10 * degree n + 30) ∧
      Frame A B C y := by
  let mem0 := (Data.init (encode A B C) : Data 28).mem
  have hin : HoldsList 1 (n :: (encodeMatrix A ++ encodeMatrix B ++ encodeMatrix C)) mem0 :=
    Block.holdsList_init (encode A B C)
  simp only [holdsList_cons_iff, holdsList_append_iff, List.length_append,
    length_encodeMatrix] at hin
  obtain ⟨-, ⟨hA, hB⟩, hC⟩ := hin
  have hlog_le : Nat.log 2 (3 * n) + 1 ≤ degree n := log_succ_le_degree n
  have hexp_le : trinomialExp n ≤ degree n := by
    have := Nat.lt_pow_self (n := trinomialExp n) (by decide : 1 < 3)
    wram_omega
  have h3n_lt : 3 * n < 2 ^ degree n := three_mul_lt_two_pow_degree n
  have h2pow_half : 2 ^ (3 ^ trinomialExp n) < 2 ^ degree n :=
    Nat.pow_lt_pow_right (by decide)
      (by have := Nat.one_le_pow (trinomialExp n) 3 (by decide); wram_omega)
  have hmod_lt : trinomialPolyCode (3 ^ trinomialExp n) < 2 ^ (degree n + 1) :=
    trinomialPolyCode_lt (trinomialExp n)
  have hm1 : (Data.init (encode A B C) : Data 28).mem 1 = n := rfl
  have hw_full : Fits w (wordBound n) := hw
  unfold wordBound at hw
  unfold setupCode
  wram_exec * [hm1]
  wram_call (NatLog.shiftLoop_exec (r := 28) (w := w) (n := 3 * n)
      (one := one) (rem := s0) (idx := lDegReg) (by decide) (by decide) (by decide)
      (by wram_simp) (by wram_simp) (by wram_simp) (by fits))
    with y₁ ⟨hy₁_mem, hy₁_idx, hy₁_regs⟩
  have hy₁_1 : y₁.regs one = 1 :=
    (hy₁_regs one (by decide) (by decide)).trans (by wram_simp)
  wram_exec * [hy₁_idx, hy₁_1]
  wram_call (trinomialLoop_spec (w := w) (n := n) hw_full _)
    with y₂ ⟨hy₂_mem, hy₂_s0, hy₂_s1, hy₂_regs⟩
  have hy₂_r (r : Fin 28) (hr : r.val < 4) : y₂.regs r =
      (((((Data.init (encode A B C)).set zero 0).set one 1).set qReg 2).set nReg n).regs r := by
    have hne (k : Fin 28) (hk : 4 ≤ k.val) : r ≠ k := Fin.ne_of_val_ne (by omega)
    rw [hy₂_regs r (hne s0 (by decide)) (hne s1 (by decide))]
    update_simp [Data.set_regs, hne lDegReg (by decide), hne s0 (by decide), hne s1 (by decide)]
    rw [hy₁_regs r (hne s0 (by decide)) (hne lDegReg (by decide))]
    update_simp [Data.set_regs, hne lDegReg (by decide), hne s0 (by decide)]
  have hy₂_0 : y₂.regs zero = 0 := (hy₂_r zero (by decide)).trans (by wram_simp)
  have hy₂_1 : y₂.regs one = 1 := (hy₂_r one (by decide)).trans (by wram_simp)
  have hy₂_q : y₂.regs qReg = 2 := (hy₂_r qReg (by decide)).trans (by wram_simp)
  have hy₂_n : y₂.regs nReg = n := (hy₂_r nReg (by decide)).trans (by wram_simp)
  have hmod_eq : 2 ^ degree n + 2 ^ (3 ^ trinomialExp n) + 1 =
      trinomialPolyCode (3 ^ trinomialExp n) := rfl
  wram_exec * [hy₂_s0, hy₂_s1, hy₂_1, hy₂_n,
    (by simp [Nat.shiftLeft_eq] : 1 <<< degree n = 2 ^ degree n),
    (by simp [Nat.shiftLeft_eq] : 1 <<< (3 ^ trinomialExp n) = 2 ^ (3 ^ trinomialExp n)), hmod_eq]
  refine ⟨by wram_simp [hy₂_0], by wram_simp [hy₂_1], by wram_simp [hy₂_q],
    by wram_simp [hy₂_n], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp; ring, by wram_simp; ring,
    by wram_simp; ring, by wram_simp; ring, by wram_simp; ring, by wram_simp; ring,
    by simpa [hy₂_mem, hy₁_mem, mem0] using hA,
    by simpa [hy₂_mem, hy₁_mem, mem0] using hB, ?_⟩
  rw [show 1 + 1 + (n * n + n * n) = 2 + 2 * (n * n) by omega] at hC
  simpa [hy₂_mem, hy₁_mem, mem0] using hC

/-! ### Phase 2 proof: `sampleSeedCode_law` -/

private theorem sampleSeedCode_law {w n : ℕ} {A B C : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hw : Fits w (wordBound n)) {x : Data 28} (hx : Frame A B C x) :
    ExecRandLaw w sampleSeedCode x
      (fun y => Frame A B C y ∧
        (∀ i < 2 * degree n, y.mem (2 + 3 * (n * n) + 4 * n + i) ≤ 1))
      (12 * degree n + 4) (2 * degree n)
      (fun y => bitsAt y.mem (2 + 3 * (n * n) + 4 * n) (2 * degree n))
      (PMF.uniformOfFintype (BitString (2 * degree n))) := by
  unfold wordBound at hw
  have hstep1 : ExecWithin (B := .standard) w (ram[s0 ← lDegReg + lDegReg]) x
      (x.set s0 (2 * degree n)) 1 :=
    WP.execWithin (B := .standard) (by wram_exec * [hx.lDegReg_eq]; congr 1; omega)
  have hsb := sampleBits_law (r := 28) (w := w)
    (base := 2 + 3 * (n * n) + 4 * n) (n := 2 * degree n)
    (zero := zero) (one := one) (baseReg := seedBase) (nReg := s0)
    (cnt := s1) (val := s2) (addr := s3) (by decide) (by fits) (by fits)
    (x := x.set s0 (2 * degree n))
    (by update_simp [Data.set_regs]; exact hx.zero_eq)
    (by update_simp [Data.set_regs]; exact hx.one_eq)
    (by update_simp [Data.set_regs]; exact hx.seedBase_eq)
    (by update_simp [Data.set_regs])
  have hseq := ExecRandLaw.seq_det hstep1 hsb
  change ExecRandLaw w sampleSeedCode x _ _ _ _ _ at hseq
  refine hseq.mono (fun y ⟨hyb, hym, hyr⟩ => ⟨?_, hyb⟩) (by omega) le_rfl
  have hmem_pre : ∀ a < 2 + 3 * (n * n), y.mem a = x.mem a := fun a ha => hym a (by omega)
  have hlenA := length_encodeMatrix A
  have hlenB := length_encodeMatrix B
  have hlenC := length_encodeMatrix C
  have hpres : ∀ i : Fin 28, i.val < 16 → y.regs i = x.regs i := fun i hi => by
    have h0 : i ≠ s0 := Fin.ne_of_val_ne (by dsimp [s0]; omega)
    have h1 : i ≠ s1 := Fin.ne_of_val_ne (by dsimp [s1]; omega)
    have h2 : i ≠ s2 := Fin.ne_of_val_ne (by dsimp [s2]; omega)
    have h3 : i ≠ s3 := Fin.ne_of_val_ne (by dsimp [s3]; omega)
    rw [hyr i h1 h2 h3]
    update_simp [Data.set_regs, h0]
  struct_frame hx

/-! ### Phase 3 proof: `genPoweringVecCode_spec` -/

private theorem unpackBitsCode_spec {w ℓ base : ℕ} {baseReg valReg : Fin 28}
    (hbv : baseReg ≠ valReg)
    (hbr : baseReg = seedBase ∨ baseReg = s8) (hvr : valReg = s0 ∨ valReg = s1)
    (hw_base : Fits w (base + ℓ)) (hw_pow : Fits w (2 ^ ℓ))
    (x : Data 28) (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hl : x.regs lDegReg = ℓ) (hb : x.regs baseReg = base) :
    ∃ y, ExecWithin w (unpackBitsCode baseReg valReg) x y (10 * ℓ + 6) ∧
      y.mem = x.mem ∧ y.regs valReg = (BitString.equivFin ℓ (bitsAt x.mem base ℓ)).val ∧
      ∀ i : Fin 28, i.val < 20 → i ≠ valReg → y.regs i = x.regs i := by
  have ⟨hb4, hb5, hb6, hb7⟩ : baseReg ≠ s4 ∧ baseReg ≠ s5 ∧ baseReg ≠ s6 ∧ baseReg ≠ s7 := by
    rcases hbr with rfl | rfl <;> decide
  have ⟨hv0, hv1, hvl, hv4, hv5, hv6, hv7⟩ :
      valReg ≠ zero ∧ valReg ≠ one ∧ valReg ≠ lDegReg ∧ valReg ≠ s4 ∧ valReg ≠ s5 ∧
      valReg ≠ s6 ∧ valReg ≠ s7 := by rcases hvr with rfl | rfl <;> decide
  have hpres_body : ∀ r : Fin 28, r ≠ valReg → r ≠ s4 → r ≠ s5 → r ≠ s6 → r ≠ s7 →
      Code.Preserves r (unpackBitsBody baseReg valReg) := fun r hv h4 h5 h6 h7 => by
    simp [unpackBitsBody, Code.Preserves, Op.bin, Op.dest, hv.symm, h4.symm, h5.symm, h6.symm,
      h7.symm]
  let P (j : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs s4 = 2 ^ j ∧ y.regs valReg < 2 ^ j ∧
    ∀ t < j, (y.regs valReg).testBit t = decide (x.mem (base + t) = 1)
  unfold unpackBitsCode
  wram_exec * [hz, ho]
  wram_loop_count P limit ℓ cost 8 [hl, Nat.zero_le, pow_zero, Nat.zero_lt_one, hv4, hv5, hvl.symm]
  · exact hpres_body lDegReg hvl.symm (by decide) (by decide) (by decide) (by decide)
  · intro j hj v_r m_r hj_eq ⟨hym, hbp, hvl_lt, htb⟩
    set y0 := Data.havoc (unpackBitsBody baseReg valReg)
      (((x.set valReg 0).set s4 1).set s5 0) v_r m_r
    have hyb : y0.regs baseReg = base := by
      rw [Data.havoc_regs_of_preserves (hpres_body baseReg hbv hb4 hb5 hb6 hb7)]
      update_simp [Data.set_regs, hbv, hb4, hb5]; exact hb
    have hy1 : y0.regs one = 1 := by
      rw [Data.havoc_regs_of_preserves
        (hpres_body one hv1.symm (by decide) (by decide) (by decide) (by decide))]
      update_simp [Data.set_regs, hv1.symm]; exact ho
    have hmem0 : y0.mem = m_r := Data.havoc_mem _ _ _ _
    have hy0_v : y0.regs valReg = v_r valReg := Data.havoc_regs_of_not_preserves
      (by simp [unpackBitsBody, Code.Preserves, Op.bin, Op.dest]) _ _ _
    rw [hy0_v] at hvl_lt htb
    dsimp only [y0, unpackBitsBody] at hy0_v
    have hxor_lt : v_r valReg ^^^ 2 ^ j < 2 ^ (j + 1) :=
      Nat.xor_lt_two_pow (lt_of_lt_of_le hvl_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))
    by_cases h1 : m_r (base + j) = 1 <;>
      wram_exec * [unpackBitsBody, hj_eq, hyb, hy1, hbp, hmem0, hy0_v, h1, hv4, hv5, hv6,
        hv7, (by fits : Fits w (base + j)), (by fits : Fits w (j + 1)),
        hw_pow.of_le (Nat.pow_le_pow_right (by decide) hj),
        hw_pow.of_le (le_trans hxor_lt.le (Nat.pow_le_pow_right (by decide) hj))]
    · refine ⟨by wram_simp [hj_eq], by wram_simp [hmem0, hym],
        by wram_simp [hbp, pow_succ']; omega, by wram_simp [hv4, hv5, hxor_lt], fun t ht => ?_⟩
      wram_simp [hv4, hv5, Nat.testBit_xor, Nat.testBit_two_pow]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt'
      · simp [Nat.testBit_lt_two_pow hvl_lt, hym ▸ h1]
      · simp [htb t hlt', Nat.ne_of_gt hlt']
    · refine ⟨by wram_simp [hj_eq], by wram_simp [hmem0, hym],
        by wram_simp [hbp, pow_succ']; omega,
        by wram_simp [hv4, hv5,
          lt_of_lt_of_le hvl_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))],
        fun t ht => ?_⟩
      wram_simp [hv4, hv5]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt'
      · simp [Nat.testBit_lt_two_pow hvl_lt, hym ▸ h1]
      · exact htb t hlt'
  · intro v_r m_r _ ⟨hym, _, hval_lt, htb⟩
    have hbits_eq : (BitString.equivFin ℓ).symm ⟨_, hval_lt⟩ = bitsAt x.mem base ℓ :=
      funext fun t => (BitString.equivFin_symm_apply _ _).trans (htb t.val t.isLt)
    refine ⟨by omega, hym,
      by simpa using congrArg (fun u => (BitString.equivFin ℓ u).val) hbits_eq, fun i hi hiv => ?_⟩
    have hne (k : Fin 28) (hk : 20 ≤ k.val) : i ≠ k := Fin.ne_of_val_ne (by omega)
    rw [Data.havoc_regs_of_preserves (hpres_body i hiv (hne s4 (by decide)) (hne s5 (by decide))
      (hne s6 (by decide)) (hne s7 (by decide)))]
    update_simp [Data.set_regs, hiv, hne s4 (by decide), hne s5 (by decide)]

private theorem dotBitsCode_spec {w n ℓ uCode sCode i : ℕ}
    (hu : uCode < 2 ^ ℓ) (hs : sCode < 2 ^ ℓ) (hi : i < n)
    (hw_x : Fits w (2 + 3 * (n * n) + n)) (hw_pow : Fits w (2 ^ ℓ)) (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hl : x.regs lDegReg = ℓ)
    (hxBase : x.regs xBase = 2 + 3 * (n * n))
    (hs1 : x.regs s1 = sCode) (hs2 : x.regs s2 = uCode) (hs3 : x.regs s3 = i) :
    ∃ y, ExecWithin w dotBitsCode x y (8 * ℓ + 8) ∧
      y.mem = Function.update x.mem (2 + 3 * (n * n) + i)
        (((BitString.equivFin ℓ).symm ⟨uCode, hu⟩ ⬝ᵥ
          (BitString.equivFin ℓ).symm ⟨sCode, hs⟩).toNat) ∧
      ∀ r : Fin 28, r.val < 20 → y.regs r = x.regs r := by
  let uVec : BitString ℓ := (BitString.equivFin ℓ).symm ⟨uCode, hu⟩
  let sVec : BitString ℓ := (BitString.equivFin ℓ).symm ⟨sCode, hs⟩
  let partDot (j : ℕ) : Bool :=
    (Finset.univ.filter fun t : Fin ℓ => t.val < j).sum fun t => uVec t && sVec t
  let P (j : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs s4 = (uCode &&& sCode) / 2 ^ j ∧ y.regs s5 = (partDot j).toNat
  unfold dotBitsCode
  wram_exec * [hz, hs1, hs2, hw_pow.of_le (le_trans Nat.and_le_left hu.le)]
  wram_loop_count P limit ℓ cost 6 [hl, Nat.zero_le,
    show (partDot 0).toNat = 0 by simp [partDot, Bool.zero_eq_false]]
  · intro j hj v_r m_r hj_eq ⟨hym, hs4_eq, hs5_eq⟩
    have hbit : ((uCode &&& sCode) / 2 ^ j) &&& 1 = (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩).toNat := by
      have htb : (uCode &&& sCode).testBit j = (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩) := by
        simp [uVec, sVec, Nat.testBit_and]
      rw [Nat.and_one_is_mod, ← htb, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one ((uCode &&& sCode) / 2 ^ j) with hm | hm <;> simp [hm]
    have hshr : ((uCode &&& sCode) / 2 ^ j) >>> 1 = (uCode &&& sCode) / 2 ^ (j + 1) := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul, ← pow_succ]
    have hxor : (partDot j).toNat ^^^ (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩).toNat =
        (partDot (j + 1)).toNat := by
      have hfilt : (Finset.univ.filter fun t : Fin ℓ => t.val < j + 1) =
          insert ⟨j, hj⟩ (Finset.univ.filter fun t : Fin ℓ => t.val < j) := by
        ext t; simp [Fin.ext_iff]; omega
      have hnotmem : (⟨j, hj⟩ : Fin ℓ) ∉ Finset.univ.filter (fun t : Fin ℓ => t.val < j) := by simp
      simp only [partDot, hfilt, Finset.sum_insert hnotmem, Bool.add_eq_xor, Bool.xor_comm]
      cases (Finset.univ.filter fun t : Fin ℓ => t.val < j).sum (fun t => uVec t && sVec t) <;>
        cases (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩) <;> rfl
    wram_exec * [dotBitsBody, ho, hj_eq, hs4_eq, hs5_eq, hbit, hshr,
      show Fits w ((partDot j).toNat ^^^ (uVec ⟨j, hj⟩ && sVec ⟨j, hj⟩).toNat) by
        rw [hxor]; exact hw_pow.of_le (le_trans (Bool.toNat_le _) Nat.one_le_two_pow)]
    exact ⟨by wram_simp [hj_eq], by wram_simp [hym], by wram_simp, by wram_simp [hxor]⟩
  · intro v_r m_r _ ⟨hym, _, hs5_eq⟩
    wram_exec * [hxBase, hs3, hs5_eq, hw_x]
    exact ⟨by simp [Data.havoc_mem, hym, partDot, dotProduct, Bool.mul_eq_and, uVec, sVec],
      fun r hr => by fin_cases r <;> first | exact absurd hr (by decide) | wram_simp⟩

private theorem polyOfCode_mod_two_pow_succ (a j : ℕ) :
    polyOfCode (a % 2 ^ (j + 1)) =
      polyOfCode (a % 2 ^ j) + if (a / 2 ^ j) % 2 = 1 then X ^ j else 0 := by
  ext i
  rw [Polynomial.coeff_add, coeff_polyOfCode, coeff_polyOfCode, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow]
  by_cases hi : i < j
  · have hne : i ≠ j := by omega
    split_ifs <;> simp [hi, Nat.lt_succ_of_lt hi, Polynomial.coeff_X_pow, hne]
  · rcases eq_or_lt_of_le (Nat.le_of_not_lt hi) with rfl | hgt
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ j) with hm | hm <;>
        simp [hm, Polynomial.coeff_X_pow]
    · have hne : i ≠ j := by omega
      split_ifs <;>
        simp [show ¬ i < j + 1 by omega, show ¬ i < j by omega, Polynomial.coeff_X_pow, hne]

private theorem xor_lt_two_pow_of_ge {d a g : ℕ} (ha_lo : 2 ^ d ≤ a) (ha_hi : a < 2 ^ (d + 1))
    (hg_lo : 2 ^ d ≤ g) (hg_hi : g < 2 ^ (d + 1)) : a ^^^ g < 2 ^ d := by
  have ha0 : a ≠ 0 := by have := Nat.two_pow_pos d; omega
  have hg0 : g ≠ 0 := by have := Nat.two_pow_pos d; omega
  have hlog_a : a.log2 = d := (Nat.log2_eq_iff ha0).2 ⟨ha_lo, ha_hi⟩
  have hlog_g : g.log2 = d := (Nat.log2_eq_iff hg0).2 ⟨hg_lo, hg_hi⟩
  simpa [hlog_a, hlog_g] using
    Cslib.xor_shiftLeft_lt (a := a) (p := g) hg0 (by rw [hlog_g]; exact ha_lo)

private theorem fieldMulCode_spec {w t uCode rCode : ℕ}
    (hu : uCode < 2 ^ (2 * 3 ^ t)) (hr : rCode < 2 ^ (2 * 3 ^ t))
    (hw : Fits w (2 ^ (2 * 3 ^ t + 1))) (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hl : x.regs lDegReg = 2 * 3 ^ t)
    (htwo : x.regs twoPowL = 2 ^ (2 * 3 ^ t))
    (hmod : x.regs modReg = trinomialPolyCode (3 ^ t))
    (hs0 : x.regs s0 = rCode) (hs2 : x.regs s2 = uCode) :
    ∃ y, ExecWithin w fieldMulCode x y (14 * (2 * 3 ^ t) + 8) ∧
      y.mem = x.mem ∧ y.regs s2 < 2 ^ (2 * 3 ^ t) ∧
      AdjoinRoot.mk (trinomial t) (polyOfCode (y.regs s2)) =
        AdjoinRoot.mk (trinomial t) (polyOfCode uCode) *
          AdjoinRoot.mk (trinomial t) (polyOfCode rCode) ∧
      ∀ r : Fin 28, r.val < 20 → r ≠ s2 → y.regs r = x.regs r := by
  let P (j : ℕ) (y : Data 28) : Prop :=
    y.mem = x.mem ∧ y.regs s4 < 2 ^ (2 * 3 ^ t) ∧ y.regs s5 < 2 ^ (2 * 3 ^ t) ∧
    y.regs s6 = rCode / 2 ^ j ∧
    AdjoinRoot.mk (trinomial t) (polyOfCode (y.regs s5)) =
      AdjoinRoot.mk (trinomial t) (polyOfCode uCode) * (AdjoinRoot.root (trinomial t)) ^ j ∧
    AdjoinRoot.mk (trinomial t) (polyOfCode (y.regs s4)) =
      AdjoinRoot.mk (trinomial t) (polyOfCode uCode) *
        AdjoinRoot.mk (trinomial t) (polyOfCode (rCode % 2 ^ j))
  unfold fieldMulCode
  wram_exec * [hz, hs0, hs2]
  wram_loop_count P limit (2 * 3 ^ t) cost 12 [hl, Nat.zero_le, Nat.two_pow_pos _, hu,
    polyOfCode_zero, map_zero, mul_zero, mul_one, pow_zero, Nat.div_one, Nat.mod_one]
  · intro j hj v_r m_r hj_eq ⟨hym, hs4_lt, hs5_lt, hs6_eq, hcur_mk, hres_mk⟩
    have hshr : (rCode / 2 ^ j) >>> 1 = rCode / 2 ^ (j + 1) := by
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.div_div_eq_div_mul, ← pow_succ]
    have hdoub_lt : v_r s5 + v_r s5 < 2 ^ (2 * 3 ^ t + 1) := by
      rw [pow_succ']
      omega
    have hdoub_mk : AdjoinRoot.mk (trinomial t) (polyOfCode (v_r s5 + v_r s5)) =
        AdjoinRoot.mk (trinomial t) (polyOfCode uCode) *
          (AdjoinRoot.root (trinomial t)) ^ (j + 1) := by
      rw [show v_r s5 + v_r s5 = 2 * v_r s5 by omega, polyOfCode_two_mul, map_mul,
        AdjoinRoot.mk_X, hcur_mk]
      ring
    have hxor_lt : v_r s4 ^^^ v_r s5 < 2 ^ (2 * 3 ^ t) := Nat.xor_lt_two_pow hs4_lt hs5_lt
    have hfit_lt (v : ℕ) (hv : v < 2 ^ (2 * 3 ^ t)) : Fits w v :=
      hw.of_le (le_trans hv.le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    have hacc : AdjoinRoot.mk (trinomial t)
        (polyOfCode (if (rCode / 2 ^ j) % 2 = 1 then v_r s4 ^^^ v_r s5 else v_r s4)) =
        AdjoinRoot.mk (trinomial t) (polyOfCode uCode) *
          AdjoinRoot.mk (trinomial t) (polyOfCode (rCode % 2 ^ (j + 1))) := by
      rw [polyOfCode_mod_two_pow_succ]
      split_ifs
      · rw [map_add, mul_add, polyOfCode_xor, map_add, hres_mk, hcur_mk, map_pow, AdjoinRoot.mk_X]
      · simp only [add_zero, hres_mk]
    by_cases hlt : v_r s5 + v_r s5 < 2 ^ (2 * 3 ^ t)
    · by_cases h1 : (rCode / 2 ^ j) % 2 = 1 <;> (
        simp only [h1, ↓reduceIte] at hacc
        wram_exec * [fieldMulBody, ho, htwo, hj_eq, hs6_eq, Nat.and_one_is_mod, h1, hlt, hshr,
          hw.of_le (le_trans (by omega : j + 1 ≤ 2 * 3 ^ t + 1) Nat.lt_two_pow_self.le),
          hfit_lt _ (lt_of_le_of_lt (Nat.div_le_self _ _) hr),
          hfit_lt _ hxor_lt, hw.of_le hdoub_lt.le]
        exact ⟨by wram_simp, by wram_simp [hym], by wram_simp [hs4_lt, hxor_lt],
          by wram_simp [hlt], by wram_simp, by wram_simp [hdoub_mk], by wram_simp [hacc]⟩)
    · have hred_lt : (v_r s5 + v_r s5) ^^^ trinomialPolyCode (3 ^ t) < 2 ^ (2 * 3 ^ t) :=
        xor_lt_two_pow_of_ge (Nat.le_of_not_lt hlt) hdoub_lt
          (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (trinomialPolyCode_lt t)
      have hred_mk := show AdjoinRoot.mk (trinomial t)
          (polyOfCode ((v_r s5 + v_r s5) ^^^ trinomialPolyCode (3 ^ t))) = _ by
        rw [polyOfCode_xor, map_add, hdoub_mk, polyOfCode_trinomialPolyCode_three_pow,
          AdjoinRoot.mk_self, add_zero]
      by_cases h1 : (rCode / 2 ^ j) % 2 = 1 <;> (
        simp only [h1, ↓reduceIte] at hacc
        wram_exec * [fieldMulBody, ho, htwo, hmod, hj_eq, hs6_eq, Nat.and_one_is_mod, h1, hlt,
          hshr, hw.of_le (le_trans (by omega : j + 1 ≤ 2 * 3 ^ t + 1) Nat.lt_two_pow_self.le),
          hfit_lt _ (lt_of_le_of_lt (Nat.div_le_self _ _) hr),
          hfit_lt _ hxor_lt, hw.of_le hdoub_lt.le, hfit_lt _ hred_lt]
        exact ⟨by wram_simp, by wram_simp [hym], by wram_simp [hs4_lt, hxor_lt],
          by wram_simp [hred_lt], by wram_simp, by wram_simp [hred_mk], by wram_simp [hacc]⟩)
  · intro v_r m_r _ ⟨hym, hs4_lt, _, _, _, hres_mk⟩
    wram_exec
    refine ⟨by wram_simp [hym], by wram_simp [hs4_lt], by wram_simp [Nat.mod_eq_of_lt hr, hres_mk],
      fun r hr hne => by
        fin_cases r <;> first | exact absurd hr (by decide) | exact absurd rfl hne | wram_simp⟩

private theorem poweringSeedEquiv_bitsAt (t : ℕ) (mem : ℕ → ℕ) (sAddr : ℕ) :
    let d := 2 * 3 ^ t
    poweringSeedEquiv (TrinomialField.equivBits t) (bitsAt mem sAddr (2 * d)) =
      (AdjoinRoot.mk (trinomial t) (polyOfCode (BitString.equivFin d (bitsAt mem sAddr d)).val),
       AdjoinRoot.mk (trinomial t)
        (polyOfCode (BitString.equivFin d (bitsAt mem (sAddr + d) d)).val)) := by
  simp only [poweringSeedEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
  have hf (off : ℕ) (v : BitString (2 * 3 ^ t)) (hv : v = bitsAt mem off (2 * 3 ^ t)) :
      (TrinomialField.equivBits t).symm v = AdjoinRoot.mk (trinomial t)
        (polyOfCode (BitString.equivFin (2 * 3 ^ t) (bitsAt mem off (2 * 3 ^ t))).val) := by
    rw [hv, ← TrinomialField.equivFin_symm_eq_mk_polyOfCode t, TrinomialField.equivFin,
      Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    rfl
  exact Prod.ext (hf sAddr _ (by ext j; simp [bitsAt]))
    (hf (sAddr + 2 * 3 ^ t) _ (by
      ext j
      simp only [bitsAt, Fin.natAdd_eq_addNat, Equiv.arrowCongr_apply, Equiv.coe_refl,
        finCongr_symm, Function.comp_apply, finCongr_apply, id_eq, Fin.val_cast, Fin.val_addNat,
        show sAddr + (j.val + 2 * 3 ^ t) = sAddr + 2 * 3 ^ t + j.val by omega]))

private theorem equivFin_symm_eq_equivBits {t c : ℕ} (hc : c < 2 ^ (2 * 3 ^ t)) :
    (BitString.equivFin (2 * 3 ^ t)).symm ⟨c, hc⟩ =
      TrinomialField.equivBits t (AdjoinRoot.mk (trinomial t) (polyOfCode c)) := by
  rw [← TrinomialField.equivFin_symm_eq_mk_polyOfCode t ⟨c, hc⟩, TrinomialField.equivFin,
    Equiv.symm_trans_apply]
  exact ((TrinomialField.equivBits t).apply_symm_apply _).symm

private theorem genPoweringVecCode_spec {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Data 28) (hx : Frame A B C x) (hw : Fits w (wordBound n)) :
    let σ := bitsAt x.mem (2 + 3 * (n * n) + 4 * n) (2 * degree n)
    let xVec := poweringBits (TrinomialField.equivBits (trinomialExp n)) n σ
    ∃ y, ExecWithin w genPoweringVecCode x y (n * (22 * degree n + 19) + 20 * degree n + 18) ∧
      Frame A B C y ∧
      (∀ i < n, y.mem (2 + 3 * (n * n) + i) ≤ 1) ∧
      bitsAt y.mem (2 + 3 * (n * n)) n = xVec := by
  let t := trinomialExp n
  let d := degree n
  let xAddr := 2 + 3 * (n * n)
  let sAddr := xAddr + 4 * n
  let rCode := (BitString.equivFin d (bitsAt x.mem sAddr d)).val
  let sCode := (BitString.equivFin d (bitsAt x.mem (sAddr + d) d)).val
  let rField : TrinomialField t := AdjoinRoot.mk (trinomial t) (polyOfCode rCode)
  let xVec : BitString n := poweringBits (TrinomialField.equivBits t) n (bitsAt x.mem sAddr (2 * d))
  have hlenA := length_encodeMatrix A
  have hlenB := length_encodeMatrix B
  have hlenC := length_encodeMatrix C
  unfold wordBound at hw
  have h2pow_fit : Fits w (2 ^ d) :=
    hw.of_le (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)) (by dsimp [d]; omega))
  unfold genPoweringVecCode
  wram_exec
  wram_call (unpackBitsCode_spec (w := w) (ℓ := d) (base := sAddr) (by decide) (Or.inl rfl)
      (Or.inl rfl) (by fits) h2pow_fit x hx.zero_eq hx.one_eq hx.lDegReg_eq hx.seedBase_eq)
    with y₁ ⟨hy₁_mem, hy₁_r, hy₁_regs⟩
  wram_exec * [hy₁_regs seedBase (by decide) (by decide), hy₁_regs lDegReg (by decide) (by decide),
    hx.seedBase_eq, hx.lDegReg_eq]
  have hy₁s (r : Fin 28) (hr : r.val < 16) : (y₁.set s8 (sAddr + d)).regs r = x.regs r := by
    update_simp [Data.set_regs, (Fin.ne_of_val_ne (by dsimp [s8]; omega) : r ≠ s8)]
    exact hy₁_regs r (by omega) (Fin.ne_of_val_ne (by dsimp [s0]; omega))
  wram_call (unpackBitsCode_spec (w := w) (ℓ := d) (base := sAddr + d) (by decide) (Or.inr rfl)
      (Or.inr rfl) (by fits) h2pow_fit _
      ((hy₁s zero (by decide)).trans hx.zero_eq) ((hy₁s one (by decide)).trans hx.one_eq)
      ((hy₁s lDegReg (by decide)).trans hx.lDegReg_eq) (by update_simp [Data.set_regs]))
    with y₂ ⟨hy₂_mem, hy₂_s, hy₂_regs⟩
  have hy₂_xmem : y₂.mem = x.mem := by simpa [hy₁_mem] using hy₂_mem
  have hy₂_pres : ∀ i : Fin 28, i.val < 16 → y₂.regs i = x.regs i := fun i hi =>
    (hy₂_regs i (by omega) (Fin.ne_of_val_ne (by dsimp [s1]; omega))).trans (hy₁s i hi)
  have hy₂_frame : Frame A B C y₂ := by
    have : ∀ a < xAddr, y₂.mem a = x.mem a := fun a _ => congrFun hy₂_xmem a
    struct_frame hx
  have hy₂_r : y₂.regs s0 = rCode :=
    (hy₂_regs s0 (by decide) (by decide)).trans (by wram_simp [hy₁_r, rCode])
  have hy₂_s' : y₂.regs s1 = sCode := by simpa [hy₁_mem] using hy₂_s
  have hpres_gen (r : Fin 28) (hr : r.val < 18) : Code.Preserves r genPoweringBody := by
    have hne (k : Fin 28) (hk : 18 ≤ k.val) : k ≠ r := Fin.ne_of_val_ne (by omega)
    simp [genPoweringBody, dotBitsCode, dotBitsBody, fieldMulCode, fieldMulBody, Code.Preserves,
      Op.bin, Op.dest, hne s2 (by decide), hne s3 (by decide), hne s4 (by decide),
      hne s5 (by decide), hne s6 (by decide), hne s7 (by decide), hne s8 (by decide)]
  wram_exec * [hy₂_frame.zero_eq, hy₂_frame.one_eq]
  let P (i : ℕ) (y : Data 28) : Prop :=
    y.regs s2 < 2 ^ d ∧ AdjoinRoot.mk (trinomial t) (polyOfCode (y.regs s2)) = rField ^ i ∧
    (∀ a, ¬(xAddr ≤ a ∧ a < xAddr + i) → y.mem a = x.mem a) ∧
    (∀ (j : ℕ) (hj : j < n), j < i → y.mem (xAddr + j) = (xVec ⟨j, hj⟩).toNat)
  wram_loop_count P limit n cost (22 * d + 17) [hy₂_frame.nReg_eq, Nat.zero_le,
    polyOfCode_one, map_one, pow_zero]
  · exact ⟨Nat.one_lt_two_pow (TrinomialField.deg_ne_zero t), fun a _ => congrFun hy₂_xmem a⟩
  · intro i hi v_r m_r hi_eq ⟨hu_lt, hu_mk, hout, hpre⟩
    set y0 := Data.havoc genPoweringBody ((y₂.set s2 1).set s3 0) v_r m_r
    have h0 {r : Fin 28} {v : ℕ} (h : y₂.regs r = v) (hr : r.val < 18 := by decide) :
        y0.regs r = v := by
      rw [Data.havoc_regs_of_preserves (hpres_gen r hr)]
      update_simp [Data.set_regs, (Fin.ne_of_val_ne (by dsimp [s2]; omega) : r ≠ s2),
        (Fin.ne_of_val_ne (by dsimp [s3]; omega) : r ≠ s3)]
      exact h
    have hy0_s2 : y0.regs s2 = v_r s2 := Data.havoc_regs_of_not_preserves
      (by simp [genPoweringBody, fieldMulCode, Code.Preserves, Op.dest]) _ _ _
    have hy0_s3 : y0.regs s3 = i := (Data.havoc_regs_of_not_preserves
      (by simp [genPoweringBody, Code.Preserves, Op.bin, Op.dest]) _ _ _).trans hi_eq
    unfold genPoweringBody
    wram_call (dotBitsCode_spec hu_lt (BitString.equivFin d _).isLt hi (by fits) h2pow_fit y0
        (h0 hy₂_frame.zero_eq) (h0 hy₂_frame.one_eq) (h0 hy₂_frame.lDegReg_eq)
        (h0 hy₂_frame.xBase_eq) (h0 hy₂_s') hy0_s2 hy0_s3)
      with z₁ ⟨hz₁_mem, hz₁_regs⟩
    have h1 {r : Fin 28} {v : ℕ} (h : y₂.regs r = v) (hr : r.val < 18 := by decide) :
        z₁.regs r = v := (hz₁_regs r (by omega)).trans (h0 h hr)
    wram_call (fieldMulCode_spec (t := t) hu_lt (BitString.equivFin d _).isLt (by fits) z₁
        (h1 hy₂_frame.zero_eq) (h1 hy₂_frame.one_eq) (h1 hy₂_frame.lDegReg_eq)
        (h1 hy₂_frame.twoPowL_eq) (h1 hy₂_frame.modReg_eq) (h1 hy₂_r)
        ((hz₁_regs s2 (by decide)).trans hy0_s2))
      with z₂ ⟨hz₂_mem, hz₂_u_lt, hz₂_u_mk, hz₂_regs⟩
    wram_exec * [(hz₂_regs one (by decide) (by decide)).trans (h1 hy₂_frame.one_eq),
      (hz₂_regs s3 (by decide) (by decide)).trans ((hz₁_regs s3 (by decide)).trans hy0_s3)]
    have hdot_eq : (BitString.equivFin d).symm ⟨v_r s2, hu_lt⟩ ⬝ᵥ bitsAt x.mem (sAddr + d) d =
        xVec ⟨i, hi⟩ := by
      rw [← (BitString.equivFin d).symm_apply_apply (bitsAt x.mem (sAddr + d) d),
        equivFin_symm_eq_equivBits hu_lt, equivFin_symm_eq_equivBits, hu_mk]
      simp only [xVec, poweringBits, powering]
      rw [show bitsAt x.mem sAddr (2 * d) = bitsAt x.mem sAddr (2 * (2 * 3 ^ t)) from rfl,
        poweringSeedEquiv_bitsAt t x.mem sAddr]
    refine ⟨by wram_omega, by wram_simp, by wram_simp [hz₂_u_lt, d, degree, t],
      by wram_simp [pow_succ, hu_mk, hz₂_u_mk, rField, rCode], fun a ha => ?_, fun j hj hji => ?_⟩
    · rw [Data.set_mem, hz₂_mem, hz₁_mem, Data.havoc_mem, Function.update_of_ne (by omega)]
      exact hout a (by omega)
    · rw [Data.set_mem, hz₂_mem, hz₁_mem, Data.havoc_mem]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hji) with rfl | hlt'
      · rw [show xAddr = 2 + 3 * (n * n) from rfl, Function.update_self,
          (BitString.equivFin d).symm_apply_apply, hdot_eq]
      · rw [Function.update_of_ne (by omega)]
        exact hpre j hj hlt'
  · intro v_r m_r _ ⟨_, _, hout, hpre⟩
    have hmem_pre : ∀ a < xAddr, m_r a = x.mem a := fun a ha => hout a (by omega)
    refine ⟨by dsimp [d]; linarith, by struct_frame hy₂_frame,
      fun i hi => (hpre i hi hi) ▸ Bool.toNat_le _, funext fun i => ?_⟩
    change decide (m_r (xAddr + i.val) = 1) = xVec i
    rw [hpre i.val i.isLt i.isLt]
    cases xVec i <;> rfl

/-! ### Phase 4 proof: `checkVecCode_spec` -/

private theorem checkVecCode_spec {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Data 28) (hx : Frame A B C x)
    (hbits : ∀ j < n, x.mem (2 + 3 * (n * n) + j) ≤ 1)
    (hw : Fits w (wordBound n)) :
    let σ := bitsAt x.mem (2 + 3 * (n * n)) n
    ∃ y, ExecWithin w checkVecCode x y (36 * n ^ 2 + 40 * n + 34) ∧
      y.regs allOk = (check A B C (bit ∘ σ)).toNat := by
  intro σ
  unfold wordBound at hw
  have hlenA := length_encodeMatrix A
  have hlenB := length_encodeMatrix B
  have hlenC := length_encodeMatrix C
  set xAddr := 2 + 3 * (n * n)
  set yAddr := xAddr + n
  set zAddr := xAddr + 2 * n
  set wAddr := xAddr + 3 * n
  have hxvec : readVec 2 x.mem xAddr n = bit ∘ σ := readVec_eq_bit_comp_bitsAt hbits
  have hx_fit : ∀ j < n, Fits w (x.mem (xAddr + j)) := fun j hj =>
    (by fits : Fits w 1).of_le (hbits j hj)
  unfold checkVecCode
  wram_exec * [hx.bBase_eq, hx.xBase_eq, hx.yBase_eq, hx.nReg_eq]
  wram_call (mulVecCode_spec (w := w) (q := 2) (mBase := 2 + n * n) (vBase := xAddr)
      (oBase := yAddr) B _)
    [hx.zero_eq, hx.one_eq, hx.qReg_eq, matrixAt_of_holdsList hx.hB, hx_fit]
    with y₁ ⟨hy₁_vec, hy₁_out, _⟩
  wram_simp [hxvec] at hy₁_vec hy₁_out
  have hy₁_frame : Frame A B C y₁ := by
    have : ∀ a < xAddr, y₁.mem a = x.mem a := fun a ha => hy₁_out a (by omega)
    struct_frame hx
  wram_exec * [hy₁_frame.aBase_eq, hy₁_frame.yBase_eq, hy₁_frame.zBase_eq, hy₁_frame.nReg_eq]
  wram_call (mulVecCode_spec (w := w) (q := 2) (mBase := 2) (vBase := yAddr) (oBase := zAddr) A _)
    [hy₁_frame.zero_eq, hy₁_frame.one_eq, hy₁_frame.qReg_eq, matrixAt_of_holdsList hy₁_frame.hA,
      fun j hj => (by fits : Fits w 2).of_le (le_of_lt (hy₁_vec ⟨j, hj⟩ ▸ ZMod.val_lt _))]
    with y₂ ⟨hy₂_vec, hy₂_out, _⟩
  wram_simp [readVec_of_vecAt hy₁_vec] at hy₂_vec hy₂_out
  have hy₂_frame : Frame A B C y₂ := by
    have : ∀ a < xAddr, y₂.mem a = y₁.mem a := fun a ha => hy₂_out a (by omega)
    struct_frame hy₁_frame
  have hy₂_xvec : readVec 2 y₂.mem xAddr n = bit ∘ σ := by
    funext i; simp only [readVec]; rw [hy₂_out _ (by omega), hy₁_out _ (by omega)]
    exact congrFun hxvec i
  have hy₂_xfit : ∀ j < n, Fits w (y₂.mem (xAddr + j)) := fun j hj => by
    rw [hy₂_out _ (by omega), hy₁_out _ (by omega)]; exact hx_fit j hj
  wram_exec * [hy₂_frame.cBase_eq, hy₂_frame.xBase_eq, hy₂_frame.wBase_eq, hy₂_frame.nReg_eq]
  wram_call (mulVecCode_spec (w := w) (q := 2) (mBase := 2 + 2 * (n * n)) (vBase := xAddr)
      (oBase := wAddr) C _)
    [hy₂_frame.zero_eq, hy₂_frame.one_eq, hy₂_frame.qReg_eq, matrixAt_of_holdsList hy₂_frame.hC,
      hy₂_xfit]
    with y₃ ⟨hy₃_vec, hy₃_out, _⟩
  wram_simp [hy₂_xvec] at hy₃_vec hy₃_out
  have hy₃_frame : Frame A B C y₃ := by
    have : ∀ a < xAddr, y₃.mem a = y₂.mem a := fun a ha => hy₃_out a (by omega)
    struct_frame hy₂_frame
  have hy₃_zvec : VecAt y₃.mem zAddr (A *ᵥ (B *ᵥ (bit ∘ σ))) := fun i => by
    rw [hy₃_out _ (by omega)]; exact hy₂_vec i
  wram_call (vecEqCode_spec (w := w) (by decide) (by decide) (by decide) (by decide)
      (A *ᵥ (B *ᵥ (bit ∘ σ))) (C *ᵥ (bit ∘ σ)) _
      hy₃_frame.zero_eq hy₃_frame.one_eq hy₃_frame.nReg_eq hy₃_frame.zBase_eq hy₃_frame.wBase_eq
      hy₃_zvec hy₃_vec (by fits) (by fits))
    with y₄ ⟨_, hy₄_ok, _⟩
  exact ⟨by ring_nf; omega, by rw [hy₄_ok, check]⟩

/-! ### Small-bias soundness over `ZMod 2` -/

private theorem powering_accept_le_two_thirds {n : ℕ}
    {A B C : Matrix (Fin n) (Fin n) (ZMod 2)} (h : A * B ≠ C) :
    (((PMF.uniformOfFintype (BitString (2 * degree n))).map fun σ =>
      check A B C (bit ∘ poweringBits (TrinomialField.equivBits (trinomialExp n)) n σ)) true) ≤
      (2 / 3 : ℝ≥0∞) := by
  let e : Unit × Fin n ≃ Fin n := Equiv.punitProd (Fin n)
  let g : BitString (2 * degree n) → Unit × Fin n → Bool :=
    fun σ p => poweringBits (TrinomialField.equivBits (trinomialExp n)) n σ (e p)
  have hε : ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ degree n ≤ 1 / 3 := by
    have hlt : 3 * (n - 1) ≤ 2 ^ degree n := le_trans (by omega) (three_mul_lt_two_pow_degree n).le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by simpa [mul_comm] using hlt : (n - 1) * 3 ≤ 1 * 2 ^ degree n)
  have hbias : IsSmallBias (1 / 3 : ℝ) ((PMF.uniformOfFintype _).map g) := fun S hS => by
    have hb := (isSmallBias_poweringBits (TrinomialField.equivBits (trinomialExp n)) n).mono
      hε (S.map e.toEmbedding) hS.map
    simpa only [g, bias_uniformOfFintype_map, chi_eq_prod_signVal,
      Finset.prod_map, Equiv.coe_toEmbedding] using hb
  have hprob := Cslib.Probability.prob_forall_mulVec_eq_le_of_smallBias hbias (A * B) C
  rw [Fintype.card_unique, one_mul, PMF.toOuterMeasure_map_apply] at hprob
  have hrank : 1 ≤ (A * B - C).rank :=
    Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp (sub_ne_zero.mpr h))
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (A * B - C).rank := by
    exact_mod_cast (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hrank :
      2 ≤ 2 ^ (A * B - C).rank)
  have hbound : (1 + ((2 : ℝ) ^ (A * B - C).rank - 1) * (1 / 3)) /
      (2 : ℝ) ^ (A * B - C).rank ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have heq : ((PMF.uniformOfFintype (BitString (2 * degree n))).map fun σ =>
      check A B C (bit ∘ poweringBits (TrinomialField.equivBits (trinomialExp n)) n σ)) true =
      (PMF.uniformOfFintype (BitString (2 * degree n))).toOuterMeasure
        (g ⁻¹' {x | ∀ t : Unit, (A * B) *ᵥ (fun j => bit (x (t, j))) =
          C *ᵥ (fun j => bit (x (t, j)))}) := by
    rw [Probability.PMF.map_apply_eq_toOuterMeasure]
    congr 1; ext σ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, check_eq_decide, decide_eq_true_eq,
      Unique.forall_iff]
    rfl
  rw [heq]
  have h23 : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h23, ← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hprob.trans hbound)

/-! ### End-to-end compiled program specifications -/

/-- Structured execution law of `verifyCode` from `Data.init (encode A B C)`. -/
theorem verifyCode_law {w n : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) :
    ExecRandLaw w verifyCode (Data.init (encode A B C))
      (fun y => y.regs Freivalds.Reg.allOk = (decide (y.regs Freivalds.Reg.allOk = 1)).toNat)
      (verifyTime n - 2) (randomBits n)
      (fun y => decide (y.regs Freivalds.Reg.allOk = 1))
      ((PMF.uniformOfFintype (BitString (2 * degree n))).map fun σ =>
        check A B C (bit ∘ poweringBits (TrinomialField.equivBits (trinomialExp n)) n σ)) := by
  obtain ⟨y₁, hy₁, hframe₁⟩ := setupCode_spec A B C hw
  have hsample := sampleSeedCode_law hw hframe₁
  have hcomb := ExecRandLaw.seq
    (c₁ := sampleSeedCode)
    (c₂ := ram[⟪genPoweringVecCode⟫; ⟪checkVecCode⟫])
    (Q := fun y => y.regs allOk = (decide (y.regs allOk = 1)).toNat)
    (f := fun y => decide (y.regs allOk = 1))
    (κ := fun σ => PMF.pure
      (check A B C (bit ∘ poweringBits (TrinomialField.equivBits (trinomialExp n)) n σ)))
    (T₂ := (n * (22 * degree n + 19) + 20 * degree n + 18) + (36 * n ^ 2 + 40 * n + 34))
    (R₂ := 0) hsample
    (fun y ⟨hyf, _⟩ => by
      obtain ⟨z₁, hz₁, hz₁_frame, hz₁_bits, hz₁_vec⟩ := genPoweringVecCode_spec A B C y hyf hw
      obtain ⟨z₂, hz₂, hz₂_ok⟩ := checkVecCode_spec A B C z₁ hz₁_frame hz₁_bits hw
      have hobs : decide (z₂.regs allOk = 1) =
          check A B C (bit ∘ poweringBits (TrinomialField.equivBits (trinomialExp n)) n
            (bitsAt y.mem (2 + 3 * (n * n) + 4 * n) (2 * degree n))) := by
        rw [hz₂_ok, hz₁_vec]; cases check A B C _ <;> rfl
      have hpost : z₂.regs allOk = (decide (z₂.regs allOk = 1)).toNat := by
        rw [hobs, hz₂_ok, hz₁_vec]
      exact (ExecRandLaw.of_execWithin (f := fun z => decide (z.regs allOk = 1))
        (hz₁.seq hz₂) hpost).congr_law (by rw [hobs]))
  have hfull := ExecRandLaw.seq_det hy₁ hcomb
  change ExecRandLaw w verifyCode (Data.init (encode A B C)) _ _ _ _ _ at hfull
  refine (hfull.congr_law ?_).mono (fun _ h => h) ?_ (by wram_omega)
  · rw [← PMF.bind_pure_comp]; rfl
  · unfold verifyTime; dsimp only; omega

private theorem randBitsBounded_verifyProgram {w n T : ℕ}
    (A B C : Matrix (Fin n) (Fin n) (ZMod 2)) (hw : Fits w (wordBound n))
    (hT : verifyTime n ≤ T) :
    RandBitsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) := by
  obtain ⟨y₁, ⟨t₁, ht₁, he₁⟩, hframe₁⟩ := setupCode_spec A B C hw
  obtain ⟨ms, hms, hqs, hsups, -⟩ := sampleSeedCode_law hw hframe₁
  let tailCode : Code .standard 28 := ram[⟪genPoweringVecCode⟫; ⟪checkVecCode⟫]
  have htail (z₁ : Data 28 × ℕ) (hz₁ : z₁ ∈ ms.support) :
      ExecRand w tailCode z₁.1 (codeComp w tailCode z₁.1) ∧
        ∃ z₂ t_tail, t_tail ≤ (n * (22 * degree n + 19) + 20 * degree n + 18) +
            (36 * n ^ 2 + 40 * n + 34) ∧ codeComp w tailCode z₁.1 = pure (z₂, t_tail) := by
    obtain ⟨⟨hfr₁, -⟩, -⟩ := hsups z₁ hz₁
    obtain ⟨w₁, hw₁, hw₁_frame, hw₁_bits, _⟩ := genPoweringVecCode_spec A B C z₁.1 hfr₁ hw
    obtain ⟨w₂, hw₂, _⟩ := checkVecCode_spec A B C w₁ hw₁_frame hw₁_bits hw
    obtain ⟨t_tail, ht_tail, he_tail⟩ := hw₁.seq hw₂
    have hrand : ExecRand w tailCode z₁.1 (pure (w₂, t_tail)) := he_tail.execRand
    exact ⟨hrand.codeComp_eq ▸ hrand, w₂, t_tail, ht_tail, hrand.codeComp_eq⟩
  let cont (z₁ : Data 28 × ℕ) : ProbComp (Data 28 × ℕ) := do
    let z₂ ← codeComp w tailCode z₁.1
    pure (z₂.1, z₁.2 + z₂.2)
  let ml : ProbComp (Data 28 × ℕ) := ms >>= cont
  have hml : ExecRand w (ram[⟪sampleSeedCode⟫; ⟪tailCode⟫]) y₁ ml :=
    ExecRand.seq hms fun z₁ hz₁ => (htail z₁ hz₁).1
  have hseq : ExecRand w verifyCode (Data.init (encode A B C))
      ((fun z => (z.1, t₁ + z.2)) <$> ml) := by
    simpa only [verifyCode, Functor.map_map] using he₁.seqRand hml
  have hrun := hseq.runRand_program allOk (T := T) fun z hz => by
    supp_cases hz [ml, cont]
    rename_i z₁ hz₁ z₂ hz₂_mem
    have ht_s := (hsups z₁ hz₁).2
    obtain ⟨w₂, t_tail, ht_tail, hcode⟩ := (htail z₁ hz₁).2
    rw [hcode] at hz₂_mem
    supp_cases hz₂_mem
    unfold verifyTime at hT; dsimp only at hT; omega
  have hsat_ms : Cslib.OracleComp.QueriesSatisfy (· = 1) ms :=
    hms.queriesSatisfy_eq_of_usesRandSrc hframe₁.one_eq (by decide) (by decide)
  have hcost_ms : Cslib.OracleComp.IsCostBounded unifBitCost ms (randomBits n) := by
    have hmul := Cslib.OracleComp.IsQueryBounded.isCostBounded_mul
      (cost := unifBitCost) (c := 1) (p := (· = 1)) hqs hsat_ms
      fun u hu => by subst hu; decide
    simpa only [Nat.mul_one, randomBits] using hmul
  have hcost_ml : Cslib.OracleComp.IsCostBounded unifBitCost ml (randomBits n) := by
    have hbind := Cslib.OracleComp.IsCostBounded.bind_on_support (next := cont) hcost_ms
      fun z₁ hz₁ => by
        obtain ⟨w₂, t_tail, _, hcode⟩ := (htail z₁ hz₁).2
        change Cslib.OracleComp.IsCostBounded unifBitCost
          (do let z₂ ← codeComp w tailCode z₁.1; pure (z₂.1, z₁.2 + z₂.2)) 0
        rw [hcode]
        exact (Cslib.OracleComp.IsCostBounded.pure _ 0).bind fun _ => .pure _ 0
    simpa only [Nat.add_zero] using hbind
  rw [RandBitsBounded, verifyProgram, State.init, hrun, Functor.map_map,
    Cslib.OracleComp.isCostBounded_map_iff]
  exact hcost_ml

/-- **Exact distributional law of `verifyProgram`:** at any word width `w` with
`Fits w (wordBound n)` and fuel `T ≥ verifyTime n`, `verifyProgram` halts cleanly on every path,
makes at most `randomBits n = 2 * degree n` `rand` calls (`2 * degree n` entropy bits), and its
halting acceptance bit has the exact distribution of the AGHP powering Freivalds check over
`TrinomialField (trinomialExp n)`. -/
theorem verifyProgram_law {w n T : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) (hT : verifyTime n ≤ T) :
    RandHaltsWithin w verifyProgram (State.init (encode A B C)) T ∧
      RandCallsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) ∧
      RandBitsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) ∧
      (evalRand w verifyProgram T (State.init (encode A B C))).map RandCfg.accepts =
        (PMF.uniformOfFintype (BitString (2 * degree n))).map fun σ =>
          check A B C (bit ∘ poweringBits (TrinomialField.equivBits (trinomialExp n)) n σ) := by
  have hT' : verifyTime n - 2 + 1 ≤ T := by
    unfold verifyTime at hT ⊢; dsimp only at hT ⊢; omega
  have hbits := randBitsBounded_verifyProgram A B C hw hT
  rw [show verifyProgram = verifyCode.program allOk from rfl] at hbits ⊢
  obtain ⟨hhalt, hcalls, -, hlaw⟩ :=
    (verifyCode_law A B C hw).program allOk (T' := T) hT' RandCfg.accepts (fun _ _ => rfl)
  exact ⟨hhalt, hcalls, hbits, hlaw⟩

/-- **Derandomized Freivalds' verifier on the randomized Word RAM**
([ODonnell2014, §6.6, Exercise 6.25(b), p. 166]): on `n × n` matrices `A, B, C` over `ZMod 2`,
at any word width `w` with `Fits w (wordBound n)` (`O(log n)` word bits by `wordBound_le`) and
fuel `T ≥ verifyTime n` (`O(n²)` instructions by `verifyTime_le`), `verifyProgram`:

1. halts cleanly within `T` instructions on every path;
2. uses at most `randomBits n = 4 * 3 ^ trinomialExp n = O(log n)` (`≤ 6 * Nat.log 2 n + 16` by
   `randomBits_le`) `rand` calls and entropy bits;
3. accepts with probability `1` when `A * B = C`;
4. accepts with probability at most `2 / 3` when `A * B ≠ C`. -/
theorem verifyProgram_spec {w n T : ℕ} (A B C : Matrix (Fin n) (Fin n) (ZMod 2))
    (hw : Fits w (wordBound n)) (hT : verifyTime n ≤ T) :
    RandHaltsWithin w verifyProgram (State.init (encode A B C)) T ∧
      RandCallsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) ∧
      RandBitsBounded w verifyProgram (State.init (encode A B C)) T (randomBits n) ∧
      (A * B = C →
        (evalRand w verifyProgram T (State.init (encode A B C))).map RandCfg.accepts =
          PMF.pure true) ∧
      (A * B ≠ C →
        ((evalRand w verifyProgram T (State.init (encode A B C))).map RandCfg.accepts) true ≤
          2 / 3) := by
  obtain ⟨hhalt, hcalls, hbits, hlaw⟩ := verifyProgram_law A B C hw hT
  refine ⟨hhalt, hcalls, hbits, fun heq => ?_, fun hne => ?_⟩
  · rw [hlaw]
    simp only [check_eq_decide, heq, decide_true]
    exact PMF.map_const _ _
  · rw [hlaw]
    exact powering_accept_le_two_thirds hne

end Cslib.Algorithms.WordRAM.FreivaldsSmallBias
